module

public import JordanCore.Exterior
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import TauCeti.RepresentationTheory.Spin.Polarization.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

set_option linter.style.header false

/-! # Cayley Transform, Orthogonal Unipotent Normal Form, and Exterior Parity Bridge
Complementary submodule helpers, canonical exterior parity equivalences (`evenOddZeroEquivExtEven`,
`evenOddZeroEquivExtOdd`), Cayley transform (`cayleyNilpotent`), and Proposition 2.1
(`solve_prop21_lagrangian_normalForm`, `even_blockCount_of_orthogonal_veryEven`). -/

namespace OddPJordan

open Module JordanCore CliffordAlgebra TauCeti
open scoped TensorProduct

section PrivateHelpers

variable {K M N V : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup V] [Module K V]

private lemma blockCount_add_of_isCompl_aux [FiniteDimensional K V] {f : Module.End K V} {U W : Submodule K V}
    (hcompl : IsCompl U W) (hU : U.map f ≤ U) (hW : W.map f ≤ W) (d : ℕ) :
    blockCount f d = blockCount (f.restrict fun u hu ↦ hU ⟨u, hu, rfl⟩) d + blockCount (f.restrict fun w hw ↦ hW ⟨w, hw, rfl⟩) d := by
  let e := Submodule.prodEquivOfIsCompl U W hcompl
  rw [← blockCount_conj _ f e (fun ⟨u, w⟩ ↦ by simp only [e, LinearMap.prodMap_apply, Submodule.coe_prodEquivOfIsCompl', map_add]; rfl) d, blockCount_prodMap]

private lemma restrict_pow_coe {A : Module.End K V} {U : Submodule K V} (hU : U.map A ≤ U) (k : ℕ) (u : U) :
    (((A.restrict fun v hv ↦ hU ⟨v, hv, rfl⟩) ^ k) u : V) = (A ^ k) u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]; exact congrArg A ih

private lemma rankSeq_one_add_pos [FiniteDimensional K V] {T : Module.End K V} {k : ℕ} (hk : T ^ k ≠ 0) :
    0 < rankSeq (1 + T) k := by
  rw [rankSeq, add_sub_cancel_left]
  obtain ⟨v, hv⟩ : ∃ v, (T ^ k) v ≠ 0 := by by_contra h; push Not at h; exact hk (LinearMap.ext h)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨(T ^ k) v, LinearMap.mem_range_self _ v⟩, fun h ↦ hv (congrArg Subtype.val h)⟩

private lemma commute_one_sub_inv {g : Module.End K V} (hu : IsUnit (1 + g)) :
    Commute (1 - g) (↑hu.unit⁻¹ : Module.End K V) :=
  (show Commute (1 - g) (↑hu.unit : Module.End K V) by change (1 - g) * (1 + g) = (1 + g) * (1 - g); noncomm_ring).units_inv_right

private noncomputable def supProdEquiv {A B : Submodule K V} (hdisj : Disjoint A B) : (A × B) ≃ₗ[K] ↥(A ⊔ B) :=
  LinearEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨(p.1 : V) + p.2, Submodule.add_mem_sup p.1.2 p.2.2⟩
       map_add' := fun _ _ ↦ Subtype.ext (by simp; abel)
       map_smul' := fun _ _ ↦ Subtype.ext (by simp) } : A × B →ₗ[K] ↥(A ⊔ B))
    ⟨fun p q hpq ↦ by
      have hsub : (p.1 : V) - q.1 = (q.2 : V) - p.2 := eq_sub_of_add_eq (by have h := congrArg Subtype.val hpq; dsimp at h; rw [sub_add_eq_add_sub, h]; abel)
      have h0 : (p.1 : V) - q.1 = 0 := (Submodule.mem_bot K).mp (disjoint_iff.mp hdisj ▸ ⟨A.sub_mem p.1.2 q.1.2, hsub ▸ B.sub_mem q.2.2 p.2.2⟩)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0)) (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm),
     fun w ↦ by obtain ⟨a, ha, b, hb, hEq⟩ := Submodule.mem_sup.mp w.2; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hEq⟩⟩

private lemma exteriorAlgebra_map_mem_evenOdd_aux (f : M →ₗ[K] N) {i : ZMod 2}
    {s : ExteriorAlgebra K M} (hs : s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm K M) i) :
    ExteriorAlgebra.map f s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm K N) i := by
  have htwice : ∀ c : ZMod 2, (1 : ZMod 2) + (1 + c) = c := by decide
  induction s, hs using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) i with rfl | rfl
    · obtain ⟨c, rfl⟩ := CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero hv
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c (SetLike.one_mem_graded _)
    · obtain ⟨a, rfl⟩ := CliffordAlgebra.exists_ι_of_mem_range_ι_pow_one hv
      rw [ExteriorAlgebra.map_apply_ι]; exact CliffordAlgebra.ι_mem_evenOdd_one _ (f a)
  | add _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ _ _ ih =>
    rw [map_mul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, mul_assoc]
    have hmul := SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ (f m₁)) (SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ (f m₂)) ih)
    rwa [htwice i] at hmul

private noncomputable def extParityToEvenOdd (K M : Type*) [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (P : ℕ → Prop) (i : ZMod 2) (hP : ∀ r, P r → (r : ZMod 2) = i) :
    (∀ r : {r : Fin (finrank K M + 1) // P r.1}, ⋀[K]^r.1.1 M) →ₗ[K] CliffordAlgebra.evenOdd (0 : QuadraticForm K M) i where
  toFun x := ∑ r : {r : Fin (finrank K M + 1) // P r.1}, ⟨(x r : ExteriorAlgebra K M), by
    have hι : ∀ d (v : Fin d → M), ExteriorAlgebra.ιMulti K d v ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm K M) (d : ZMod 2) := fun d ↦ by
      induction d with
      | zero => intro _; rw [ExteriorAlgebra.ιMulti_apply]; simpa using SetLike.one_mem_graded _
      | succ d ih =>
        intro v; rw [ExteriorAlgebra.ιMulti_succ_apply]
        have hm := SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ (v 0)) (ih (v ∘ Fin.succ))
        rwa [show (1 : ZMod 2) + (d : ZMod 2) = ((d + 1 : ℕ) : ZMod 2) by push_cast; ring] at hm
    have hle : (⋀[K]^r.1.1 M : Submodule K (ExteriorAlgebra K M)) ≤ CliffordAlgebra.evenOdd (0 : QuadraticForm K M) (r.1.1 : ZMod 2) := by
      rw [← exteriorPower.ιMulti_span_fixedDegree K r.1.1, Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact hι r.1.1 v
    rw [hP r.1.1 r.2] at hle; exact hle (x r).2⟩
  map_add' _ _ := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (by simp [Finset.smul_sum])

private lemma extEvenOdd_bijective_pair [FiniteDimensional K M] :
    Function.Bijective (extParityToEvenOdd K M Even 0 fun _ ↦ zmod2_cast_even) ∧
    Function.Bijective (extParityToEvenOdd K M Odd 1 fun _ ↦ zmod2_cast_odd) := by
  classical
  set fE := extParityToEvenOdd K M Even 0 fun _ ↦ zmod2_cast_even
  set fO := extParityToEvenOdd K M Odd 1 fun _ ↦ zmod2_cast_odd
  set Φ := ((CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0).subtype.comp fE).coprod ((CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1).subtype.comp fO)
  have hsingle : ∀ {P : ℕ → Prop} {i : ZMod 2} {hP : ∀ r, P r → (r : ZMod 2) = i} (r0 : {r : Fin (finrank K M + 1) // P r.1}) (z : ⋀[K]^r0.1.1 M),
      (extParityToEvenOdd K M P i hP (Pi.single r0 z) : ExteriorAlgebra K M) = z := fun r0 z ↦ by
    simp only [extParityToEvenOdd, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single r0 (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]; let b := Module.finBasis K M; rw [← b.ExteriorAlgebra.span_eq, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    have hcard : S.card < finrank K M + 1 := by have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle; omega
    let t : Set.powersetCard (Fin (finrank K M)) S.card := ⟨S, rfl⟩
    have hcoe : (b.exteriorPower S.card t : ExteriorAlgebra K M) = b.ExteriorAlgebra S := (ExteriorAlgebra.basis_eq_coe_basis b t).symm
    rcases Nat.even_or_odd S.card with hev | hodd
    · exact ⟨(Pi.single ⟨⟨S.card, hcard⟩, hev⟩ (b.exteriorPower S.card t), 0), by change (fE _ : ExteriorAlgebra K M) + (fO 0 : _) = _; rw [map_zero, ZeroMemClass.coe_zero, add_zero, hsingle, hcoe]⟩
    · exact ⟨(0, Pi.single ⟨⟨S.card, hcard⟩, hodd⟩ (b.exteriorPower S.card t)), by change (fE 0 : ExteriorAlgebra K M) + (fO _ : _) = _; rw [map_zero, ZeroMemClass.coe_zero, zero_add, hsingle, hcoe]⟩
  have hfin : finrank K (ExtEven K M × ExtOdd K M) = finrank K (ExteriorAlgebra K M) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype, TauCeti.ExteriorAlgebra.finrank_eq_two_pow]
    have hsum : ∀ (P : ℕ → Prop) [DecidablePred P], ∑ r : {r : Fin (finrank K M + 1) // P r.1}, finrank K (⋀[K]^r.1.1 M) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ P r.1), (finrank K M).choose r.1 := fun P _ ↦ by
      simp_rw [exteriorPower.finrank_eq K M]
      exact (Finset.sum_subtype (Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ P r.1)) (by intro _; simp) (fun r : Fin (finrank K M + 1) ↦ (finrank K M).choose r.1)).symm
    rw [hsum Even, hsum Odd, show Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ Odd r.1) =
        Finset.univ.filter (fun r : Fin (finrank K M + 1) ↦ ¬ Even r.1) from by ext r; simp [Nat.not_even_iff_odd],
      Finset.sum_filter_add_sum_filter_not, Fin.sum_univ_eq_sum_range, Nat.sum_range_choose]
  have hbij : Function.Bijective Φ := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  have hleft : ∀ {A B : Submodule K (ExteriorAlgebra K M)} {U₁ U₂ : Type*} [AddCommGroup U₁] [Module K U₁] [AddCommGroup U₂] [Module K U₂]
      (hd : Disjoint A B) (f : U₁ →ₗ[K] A) (g : U₂ →ₗ[K] B), Function.Bijective ((A.subtype.comp f).coprod (B.subtype.comp g)) → Function.Bijective f :=
    fun hd f g hb ↦ ⟨fun x y hxy ↦ congrArg Prod.fst <| hb.1 (a₁ := (x, 0)) (a₂ := (y, 0)) (by change (f x : ExteriorAlgebra K M) + (g 0 : _) = (f y : _) + (g 0 : _); rw [hxy]),
      fun z ↦ by
        obtain ⟨⟨x, y⟩, hxy⟩ := hb.2 (z : ExteriorAlgebra K M); change (f x : ExteriorAlgebra K M) + (g y : _) = (z : _) at hxy
        have hy0 : (g y : ExteriorAlgebra K M) = 0 := (Submodule.mem_bot K).mp (disjoint_iff.mp hd ▸ ⟨by rw [show (g y : ExteriorAlgebra K M) = (z : _) - (f x : _) by rw [← hxy]; abel]; exact A.sub_mem z.2 (f x).2, (g y).2⟩)
        exact ⟨x, Subtype.ext (by rw [← hxy, hy0, add_zero])⟩⟩
  refine ⟨hleft (CliffordAlgebra.evenOdd_isCompl (Q := (0 : QuadraticForm K M))).disjoint fE fO hbij,
    hleft (CliffordAlgebra.evenOdd_isCompl (Q := (0 : QuadraticForm K M))).symm.disjoint fO fE ?_⟩
  rw [show ((CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1).subtype.comp fO).coprod ((CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0).subtype.comp fE) =
      Φ.comp (LinearEquiv.prodComm K _ _).toLinearMap from LinearMap.ext fun ⟨y, x⟩ ↦ by change (fO y : ExteriorAlgebra K M) + (fE x : _) = (fE x : _) + (fO y : _); exact add_comm _ _]
  exact hbij.comp (LinearEquiv.prodComm K _ _).bijective

private noncomputable def evenOddMapEquiv (e : M ≃ₗ[K] N) (i : ZMod 2) :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K M) i ≃ₗ[K] CliffordAlgebra.evenOdd (0 : QuadraticForm K N) i where
  toFun x := ⟨ExteriorAlgebra.map e.toLinearMap x, exteriorAlgebra_map_mem_evenOdd_aux e.toLinearMap x.2⟩
  invFun y := ⟨ExteriorAlgebra.map e.symm.toLinearMap y, exteriorAlgebra_map_mem_evenOdd_aux e.symm.toLinearMap y.2⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
  left_inv x := Subtype.ext (by change ExteriorAlgebra.map e.symm.toLinearMap (ExteriorAlgebra.map e.toLinearMap x) = x; rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]; simp)
  right_inv y := Subtype.ext (by change ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map e.symm.toLinearMap y) = y; rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]; simp)

private lemma extParityEquiv_map [FiniteDimensional K M] {P : ℕ → Prop} {i : ZMod 2} (hP : ∀ r, P r → (r : ZMod 2) = i)
    (hbij : Function.Bijective (extParityToEvenOdd K M P i hP)) (f : Module.End K M) (s : CliffordAlgebra.evenOdd (0 : QuadraticForm K M) i) :
    (LinearEquiv.ofBijective _ hbij).symm ⟨ExteriorAlgebra.map f s, exteriorAlgebra_map_mem_evenOdd_aux f s.2⟩ =
      LinearMap.piMap (fun r : {r : Fin (finrank K M + 1) // P r.1} ↦ extMap r.1.1 f) ((LinearEquiv.ofBijective _ hbij).symm s) := by
  let E := (LinearEquiv.ofBijective (extParityToEvenOdd K M P i hP) hbij).symm
  apply E.symm.injective; rw [LinearEquiv.symm_apply_apply]; apply Subtype.ext
  have hs : (s : ExteriorAlgebra K M) = (extParityToEvenOdd K M P i hP (E s) : ExteriorAlgebra K M) := congrArg Subtype.val (E.symm_apply_apply s).symm
  change ExteriorAlgebra.map f (s : ExteriorAlgebra K M) = (extParityToEvenOdd K M P i hP (LinearMap.piMap (fun r ↦ extMap r.1.1 f) (E s)) : _)
  conv_lhs => rw [hs]
  simp only [extParityToEvenOdd, extMap, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum, map_sum, LinearMap.piMap_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ (exteriorPower.coe_map f _).symm

private lemma extParityCongr_map [FiniteDimensional K M] [FiniteDimensional K N] {P : ℕ → Prop} {i : ZMod 2} (hP : ∀ r, P r → (r : ZMod 2) = i)
    (hM : Function.Bijective (extParityToEvenOdd K M P i hP)) (hN : Function.Bijective (extParityToEvenOdd K N P i hP))
    (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N} (hfg : ∀ x, e (f x) = g (e x)) (z : ∀ r : {r : Fin (finrank K M + 1) // P r.1}, ⋀[K]^r.1.1 M) :
    let EM := (LinearEquiv.ofBijective (extParityToEvenOdd K M P i hP) hM).symm
    let EN := (LinearEquiv.ofBijective (extParityToEvenOdd K N P i hP) hN).symm
    let C := EM.symm.trans ((evenOddMapEquiv e i).trans EN)
    C (LinearMap.piMap (fun r ↦ extMap r.1.1 f) z) = LinearMap.piMap (fun r ↦ extMap r.1.1 g) (C z) := by
  dsimp only; let EM := (LinearEquiv.ofBijective (extParityToEvenOdd K M P i hP) hM).symm
  let EN := (LinearEquiv.ofBijective (extParityToEvenOdd K N P i hP) hN).symm; set w := EM.symm z
  have h1 : EM.symm (LinearMap.piMap (fun r ↦ extMap r.1.1 f) z) = ⟨ExteriorAlgebra.map f w, exteriorAlgebra_map_mem_evenOdd_aux f w.2⟩ :=
    EM.injective (by rw [LinearEquiv.apply_symm_apply, extParityEquiv_map hP hM f w, LinearEquiv.apply_symm_apply])
  have hsub : evenOddMapEquiv e i ⟨ExteriorAlgebra.map f w, exteriorAlgebra_map_mem_evenOdd_aux f w.2⟩ =
      ⟨ExteriorAlgebra.map g (evenOddMapEquiv e i w), exteriorAlgebra_map_mem_evenOdd_aux g (evenOddMapEquiv e i w).2⟩ := Subtype.ext <| by
    change ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f w) = ExteriorAlgebra.map g (ExteriorAlgebra.map e.toLinearMap w)
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.ext hfg, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  simp only [LinearEquiv.trans_apply, h1, hsub]; exact extParityEquiv_map hP hN g (evenOddMapEquiv e i w)

private lemma submodule_map_le_of_inv_one_add_nilp {A : Module.End K V} (hA : IsNilpotent A) {U : Submodule K V} (hU : U.map A ≤ U) :
    U.map (↑(hA.isUnit_one_add.unit⁻¹) : Module.End K V) ≤ U := by
  obtain ⟨m, hm⟩ := hA
  have hpow : ∀ k, U.map ((-A) ^ k) ≤ U := fun k ↦ by
    induction k with
    | zero => rw [pow_zero]; exact le_of_eq (Submodule.map_id U)
    | succ k ih => rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]; exact (Submodule.map_mono ih).trans fun _ ⟨u, hu, h⟩ ↦ h ▸ by simpa using U.neg_mem (hU ⟨u, hu, rfl⟩)
  let S : Module.End K V := ∑ j ∈ Finset.range m, (-A) ^ j
  have hgeom : ∀ t, (1 + A) * (∑ j ∈ Finset.range t, (-A) ^ j) = 1 - (-A) ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, show A * (-A) ^ k = -((-A) ^ (k + 1)) by rw [pow_succ', neg_mul, neg_neg]]; abel
  have hS : (↑(hA.isUnit_one_add.unit⁻¹) : Module.End K V) = S := by
    have h1 := congrArg (fun f ↦ (↑(hA.isUnit_one_add.unit⁻¹) : Module.End K V) * f) (by rw [hgeom m, neg_pow, hm, mul_zero, sub_zero] : (1 + A) * S = 1)
    rw [← mul_assoc, hA.isUnit_one_add.unit.inv_mul, one_mul, mul_one] at h1; exact h1.symm
  rw [hS]; rintro _ ⟨u, hu, rfl⟩; simp only [S, LinearMap.sum_apply]; exact Submodule.sum_mem _ fun j _ ↦ hpow j ⟨u, hu, rfl⟩

private lemma skewAdjoint_pow {B : LinearMap.BilinForm K V} {N : Module.End K V} (hskew : ∀ x y, B (N x) y + B x (N y) = 0) (k : ℕ) (x y : V) :
    B ((N ^ k) x) y = (-1 : K) ^ k * B x ((N ^ k) y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ', Module.End.mul_apply]
    rw [eq_neg_of_add_eq_zero_left (hskew _ _), ih x (N y), show (N ^ k) (N y) = (N ^ (k + 1)) y by rw [pow_succ, Module.End.mul_apply], pow_succ]; ring

private lemma skewAdjoint_symm_swap_pow {B : LinearMap.BilinForm K V} (hsym : ∀ x y, B x y = B y x) {N : Module.End K V}
    (hskew : ∀ x y, B (N x) y + B x (N y) = 0) (r s : ℕ) (x y : V) :
    B ((N ^ r) y) ((N ^ s) x) = (-1 : K) ^ s * B x ((N ^ (r + s)) y) := by
  rw [skewAdjoint_pow hskew r y ((N ^ s) x), ← Module.End.mul_apply, ← pow_add, hsym y _, skewAdjoint_pow hskew (r + s) x y, pow_add]
  have hsq : (-1 : K) ^ r * (-1 : K) ^ r = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-1 : K) ^ s * B x ((N ^ (r + s)) y) * hsq

private lemma isotropize_first [Invertible (2 : K)] {B : LinearMap.BilinForm K V} (hsym : ∀ x y, B x y = B y x) {N : Module.End K V}
    (hskew : ∀ x y, B (N x) y + B x (N y) = 0) {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) (hNm : N ^ m = 0) (x y : V) (hxy : B x ((N ^ (m - 1)) y) = 1) :
    ∃ x' : V, B x' ((N ^ (m - 1)) y) = 1 ∧ ∀ s, B x' ((N ^ s) x') = 0 := by
  have hNge : ∀ t, m ≤ t → N ^ t = 0 := fun t ht ↦ by rw [show t = (t - m) + m by omega, pow_add, hNm, mul_zero]
  have hstep : ∀ k, 2 * k ≤ m → ∃ x' : V, B x' ((N ^ (m - 1)) y) = 1 ∧ ∀ s, m - 2 * k ≤ s → B x' ((N ^ s) x') = 0 := by
    intro k; induction k with
    | zero => intro _; exact ⟨x, hxy, fun s hs ↦ by rw [hNge s (by omega), LinearMap.zero_apply, map_zero]⟩
    | succ k ih =>
      intro hk; obtain ⟨x₁, hx₁y, hx₁_iso⟩ := ih (by omega); set s₀ := m - 2 * (k + 1); set r := 2 * k + 1
      have hs₀_ev : Even s₀ := by obtain ⟨t, _⟩ := hm_even; exact ⟨t - (k + 1), by omega⟩
      let x₂ : V := x₁ + (-(⅟(2 : K)) * B x₁ ((N ^ s₀) x₁)) • (N ^ r) y
      refine ⟨x₂, ?_, fun s hs ↦ ?_⟩
      · simp only [x₂, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hx₁y]
        rw [skewAdjoint_pow hskew r y _, ← Module.End.mul_apply, ← pow_add, hNge (r + (m - 1)) (by omega), LinearMap.zero_apply, map_zero, mul_zero, mul_zero, add_zero]
      · rcases Nat.even_or_odd s with hs_ev | hs_odd
        · by_cases hgt : s₀ < s
          · have hge : m - 2 * k ≤ s := by obtain ⟨a, _⟩ := hs_ev; obtain ⟨b, _⟩ := hs₀_ev; omega
            simp only [x₂, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hx₁_iso s hge]
            rw [← Module.End.mul_apply, ← pow_add, hNge (s + r) (by omega), LinearMap.zero_apply, map_zero, map_zero, skewAdjoint_symm_swap_pow hsym hskew r s x₁ y, hNge (r + s) (by omega), LinearMap.zero_apply, map_zero]; ring
          · subst (show s = s₀ by omega)
            simp only [x₂, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
            rw [← Module.End.mul_apply, ← pow_add, show s₀ + r = m - 1 by omega, hx₁y, skewAdjoint_symm_swap_pow hsym hskew r s₀ x₁ y, show r + s₀ = m - 1 by omega, hx₁y,
              hs₀_ev.neg_one_pow, one_mul, skewAdjoint_pow hskew r y _, ← Module.End.mul_apply, ← pow_add, hNge (r + (m - 1)) (by omega), LinearMap.zero_apply, map_zero, mul_zero, mul_zero, add_zero]
            linear_combination -B x₁ ((N ^ s₀) x₁) * (mul_invOf_self (2 : K))
        · have h1 : B x₂ ((N ^ s) x₂) = B ((N ^ s) x₂) x₂ := (hsym _ _).symm
          rw [skewAdjoint_pow hskew s x₂ x₂, hs_odd.neg_one_pow, neg_one_mul] at h1
          simpa [← mul_assoc] using congrArg (⅟(2 : K) * ·) (show (2 : K) * B x₂ ((N ^ s) x₂) = 0 by linear_combination h1)
  obtain ⟨t, _⟩ := hm_even; obtain ⟨x', hx'y, hx'0⟩ := hstep t (by omega); exact ⟨x', hx'y, fun s ↦ hx'0 s (by omega)⟩

private lemma isotropize_pair [Invertible (2 : K)] {B : LinearMap.BilinForm K V} (hsym : ∀ x y, B x y = B y x) {N : Module.End K V}
    (hskew : ∀ x y, B (N x) y + B x (N y) = 0) {m : ℕ} (hm_even : Even m) (hm2 : 2 ≤ m) (hNm : N ^ m = 0) (x y : V) (hxy : B x ((N ^ (m - 1)) y) = 1) :
    ∃ x' y' : V, B x' ((N ^ (m - 1)) y') = 1 ∧ (∀ s, B x' ((N ^ s) x') = 0) ∧ (∀ s, B y' ((N ^ s) y') = 0) := by
  obtain ⟨x', hx'y, hx'0⟩ := isotropize_first hsym hskew hm_even hm2 hNm x y hxy
  have hm1_odd : Odd (m - 1) := by obtain ⟨t, _⟩ := hm_even; exact ⟨t - 1, by omega⟩
  obtain ⟨y', hy'x', hy'0⟩ := isotropize_first hsym hskew hm_even hm2 hNm y (-x')
    (by rw [map_neg, map_neg, hsym y _, skewAdjoint_pow hskew (m - 1) x' y, hm1_odd.neg_one_pow, neg_one_mul, neg_neg, hx'y])
  exact ⟨x', y', by rw [hsym x' _, skewAdjoint_pow hskew (m - 1) y' x', hm1_odd.neg_one_pow, neg_one_mul]; simpa [map_neg] using hy'x', hx'0, hy'0⟩

private lemma blockCount_one_add_of_cyclic_nilp [FiniteDimensional K V] {T : Module.End K V} {m : ℕ} (hm : 1 ≤ m)
    (hfin : finrank K V = m) (hTm : T ^ m = 0) (hTm1 : T ^ (m - 1) ≠ 0) (r : ℕ) :
    blockCount (1 + T) r = if r = m then 1 else 0 := by
  have hpow : ((1 + T) - 1) ^ m = 0 := by simpa only [add_sub_cancel_left] using hTm
  have hz : ∀ k, m ≤ k → rankSeq (1 + T) k = 0 := fun k hk ↦ by rw [rankSeq, ← Nat.sub_add_cancel hk, pow_add, hpow, mul_zero, LinearMap.range_zero, finrank_bot]
  have hr_m1 : 0 < rankSeq (1 + T) (m - 1) := rankSeq_one_add_pos hTm1
  have hbc_pos : 1 ≤ blockCount (1 + T) m := by simp only [blockCount, hz m le_rfl, hz (m + 1) (by omega), Nat.sub_zero]; omega
  have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hpow
  rw [hfin, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)] at hsum
  have hmul_le : m ≤ blockCount (1 + T) m * m := Nat.le_mul_of_pos_left m hbc_pos
  have hbc_m : blockCount (1 + T) m = 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (by omega : blockCount (1 + T) m * m = 1 * m)
  have hrest : ∑ c ∈ (Finset.Icc 1 m).erase m, blockCount (1 + T) c * c = 0 := by rw [hbc_m, one_mul] at hsum; omega
  split_ifs with hr
  · subst hr; exact hbc_m
  · by_cases hmem : r ∈ Finset.Icc 1 m
    · exact (Nat.mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hrest r (Finset.mem_erase.mpr ⟨hr, hmem⟩))).resolve_right (by have := (Finset.mem_Icc.mp hmem).1; omega)
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
      rcases hmem with h0 | hgt
      · rw [show r = 0 by omega]; exact blockCount_zero _
      · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hpow hgt

private def sumPowLin (N : Module.End K V) (m : ℕ) (z : V) : (Fin m → K) →ₗ[K] V where
  toFun c := ∑ i : Fin m, c i • (N ^ i.1) z
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma range_sumPowLin (N : Module.End K V) (m : ℕ) (z : V) :
    LinearMap.range (sumPowLin N m z) = Submodule.span K (Set.range fun i : Fin m ↦ (N ^ i.1) z) := by
  classical
  refine le_antisymm (by rintro _ ⟨c, rfl⟩; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (Submodule.span_le.mpr fun _ ⟨i, rfl⟩ ↦ ⟨Pi.single i 1, by simp only [sumPowLin, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩)

private lemma span_pow_invariant {B : LinearMap.BilinForm K V} {N : Module.End K V} (hskew : ∀ x y, B (N x) y + B x (N y) = 0)
    {m : ℕ} (hNm : N ^ m = 0) (x : V) (hx_iso : ∀ s, B x ((N ^ s) x) = 0) :
    let U := Submodule.span K (Set.range fun i : Fin m ↦ (N ^ i.1) x)
    U.map N ≤ U ∧ ∀ u ∈ U, ∀ v ∈ U, B u v = 0 := by
  dsimp only; set U := Submodule.span K (Set.range fun i : Fin m ↦ (N ^ i.1) x)
  refine ⟨Submodule.map_span_le.mpr fun _ ⟨i, rfl⟩ ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rw [← Module.End.mul_apply, ← pow_succ']
    by_cases hlt : i.1 + 1 < m
    · exact Submodule.subset_span ⟨⟨i.1 + 1, hlt⟩, rfl⟩
    · rw [show i.1 + 1 = (i.1 + 1 - m) + m by omega, pow_add, hNm, mul_zero, LinearMap.zero_apply]; exact U.zero_mem
  · refine Submodule.span_induction (p := fun a _ ↦ ∀ b ∈ U, B a b = 0) ?_ (fun _ _ ↦ by simp) (fun _ _ _ _ ha hb c hc ↦ by simp [ha c hc, hb c hc]) (fun _ _ _ ha b hb ↦ by simp [ha b hb]) hu v hv
    rintro _ ⟨i, rfl⟩ b hb
    refine Submodule.span_induction (p := fun b _ ↦ B ((N ^ i.1) x) b = 0) ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hb
    rintro _ ⟨j, rfl⟩; rw [skewAdjoint_pow hskew i.1 x _, ← Module.End.mul_apply, ← pow_add, hx_iso, mul_zero]

private lemma pair_span_ortho_zero {B : LinearMap.BilinForm K V} (hsym : ∀ x y, B x y = B y x) {N : Module.End K V}
    (hskew : ∀ x y, B (N x) y + B x (N y) = 0) {m : ℕ} (hNm : N ^ m = 0) {x y : V} (hxy : B x ((N ^ (m - 1)) y) = 1)
    (hx_iso : ∀ s, B x ((N ^ s) x) = 0) (hy_iso : ∀ s, B y ((N ^ s) y) = 0) (a b : Fin m → K)
    (hperp : ∀ w ∈ Submodule.span K (Set.range fun i : Fin m ↦ (N ^ i.1) x) ⊔ Submodule.span K (Set.range fun i : Fin m ↦ (N ^ i.1) y),
      B (sumPowLin N m x a + sumPowLin N m y b) w = 0) : (a, b) = 0 := by
  have hNge : ∀ t, m ≤ t → N ^ t = 0 := fun t ht ↦ by rw [show t = (t - m) + m by omega, pow_add, hNm, mul_zero]
  have hU₁_iso := (span_pow_invariant hskew hNm x hx_iso).2; have hU₂_iso := (span_pow_invariant hskew hNm y hy_iso).2
  have hzero : ∀ (c : Fin m → K) (k : ℕ) (hk : k < m) (z w : V) (s : ℕ), (∀ j : Fin m, j.1 < k → c j = 0) →
      (∀ j : Fin m, k < j.1 → B ((N ^ j.1) z) ((N ^ (m - 1 - k)) w) = 0) → B ((N ^ k) z) ((N ^ (m - 1 - k)) w) = (-1 : K) ^ s →
      B (sumPowLin N m z c) ((N ^ (m - 1 - k)) w) = 0 → c ⟨k, hk⟩ = 0 := fun c k hk z w s hlt hgt hdiag h0 ↦ by
    simp only [sumPowLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hjk ↦ by by_cases hj : j.1 < k; · rw [hlt j hj, zero_mul]; · rw [hgt j (by have : j.1 ≠ k := fun h ↦ hjk (Fin.ext h); omega), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), hdiag] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ (by norm_num))
  have hstep : ∀ k ≤ m, ∀ i : Fin m, i.1 < k → a i = 0 ∧ b i = 0 := by
    intro k; induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      by_cases hilt : i.1 < k
      · exact ih (by omega) i hilt
      · subst (show i = ⟨k, by omega⟩ from Fin.ext (by omega))
        have hBy := hperp _ (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨m - 1 - k, by omega⟩, rfl⟩))
        have hBx := hperp _ (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨m - 1 - k, by omega⟩, rfl⟩))
        rw [map_add, LinearMap.add_apply, hU₂_iso _ (range_sumPowLin N m y ▸ ⟨b, rfl⟩) _ (Submodule.subset_span ⟨⟨m - 1 - k, by omega⟩, rfl⟩), add_zero] at hBy
        rw [map_add, LinearMap.add_apply, hU₁_iso _ (range_sumPowLin N m x ▸ ⟨a, rfl⟩) _ (Submodule.subset_span ⟨⟨m - 1 - k, by omega⟩, rfl⟩), zero_add] at hBx
        exact ⟨hzero a k (by omega) x y k (fun j hj ↦ (ih (by omega) j hj).1)
            (fun j hj ↦ by rw [skewAdjoint_pow hskew j.1 x _, ← Module.End.mul_apply, ← pow_add, hNge (j.1 + (m - 1 - k)) (by omega), LinearMap.zero_apply, map_zero, mul_zero])
            (by rw [skewAdjoint_pow hskew k x _, ← Module.End.mul_apply, ← pow_add, show k + (m - 1 - k) = m - 1 by omega, hxy, mul_one]) hBy,
          hzero b k (by omega) y x (m - 1 - k) (fun j hj ↦ (ih (by omega) j hj).2)
            (fun j hj ↦ by rw [skewAdjoint_symm_swap_pow hsym hskew j.1 (m - 1 - k) x y, hNge (j.1 + (m - 1 - k)) (by omega), LinearMap.zero_apply, map_zero, mul_zero])
            (by rw [skewAdjoint_symm_swap_pow hsym hskew k (m - 1 - k) x y, show k + (m - 1 - k) = m - 1 by omega, hxy, mul_one]) hBx⟩
  exact Prod.ext (funext fun i ↦ (hstep m le_rfl i i.2).1) (funext fun i ↦ (hstep m le_rfl i i.2).2)

private lemma extract_hyperbolic_jordan_pair [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hsym : ∀ x y, B x y = B y x) (hndeg : B.Nondegenerate) {N : Module.End K V} (hskew : ∀ x y, B (N x) y + B x (N y) = 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hNm : N ^ m = 0) {x y : V} (hxy : B x ((N ^ (m - 1)) y) = 1)
    (hx_iso : ∀ s, B x ((N ^ s) x) = 0) (hy_iso : ∀ s, B y ((N ^ s) y) = 0) :
    ∃ (U₁ U₂ Wperp : Submodule K V) (hU₁_N : U₁.map N ≤ U₁) (hU₂_N : U₂.map N ≤ U₂) (hWperp_N : Wperp.map N ≤ Wperp),
      (∀ u ∈ U₁, ∀ v ∈ U₁, B u v = 0) ∧ (∀ u ∈ U₂, ∀ v ∈ U₂, B u v = 0) ∧ (∀ w ∈ U₁ ⊔ U₂, ∀ p ∈ Wperp, B w p = 0) ∧
      Disjoint U₁ U₂ ∧ IsCompl (U₁ ⊔ U₂) Wperp ∧ finrank K ↥(U₁ ⊔ U₂) = 2 * m ∧ (B.comp Wperp.subtype Wperp.subtype).Nondegenerate ∧
      (∀ r, blockCount (1 + N.restrict fun u hu ↦ hU₁_N ⟨u, hu, rfl⟩) r = if r = m then 1 else 0) ∧
      (∀ r, blockCount (1 + N.restrict fun u hu ↦ (by rw [Submodule.map_sup]; exact sup_le (hU₁_N.trans le_sup_left) (hU₂_N.trans le_sup_right) : (U₁ ⊔ U₂).map N ≤ U₁ ⊔ U₂) ⟨u, hu, rfl⟩) r = if r = m then 2 else 0) := by
  let U₁ := Submodule.span K (Set.range fun i : Fin m ↦ (N ^ i.1) x)
  let U₂ := Submodule.span K (Set.range fun i : Fin m ↦ (N ^ i.1) y); let W := U₁ ⊔ U₂
  obtain ⟨hU₁_N, hU₁_iso⟩ := span_pow_invariant hskew hNm x hx_iso
  obtain ⟨hU₂_N, hU₂_iso⟩ := span_pow_invariant hskew hNm y hy_iso
  have hW_N : W.map N ≤ W := by rw [Submodule.map_sup]; exact sup_le (hU₁_N.trans le_sup_left) (hU₂_N.trans le_sup_right)
  let φ := (sumPowLin N m x).coprod (sumPowLin N m y)
  have hφ_range : LinearMap.range φ = W := le_antisymm
    (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact Submodule.add_mem_sup (range_sumPowLin N m x ▸ ⟨a, rfl⟩) (range_sumPowLin N m y ▸ ⟨b, rfl⟩))
    (sup_le (by rw [← range_sumPowLin]; rintro _ ⟨a, rfl⟩; exact ⟨(a, 0), by simp [φ]⟩) (by rw [← range_sumPowLin]; rintro _ ⟨b, rfl⟩; exact ⟨(0, b), by simp [φ]⟩))
  have hφ_ortho : ∀ p, (∀ w ∈ W, B (φ p) w = 0) → p = 0 := fun ⟨a, b⟩ ↦ pair_span_ortho_zero hsym hskew hNm hxy hx_iso hy_iso a b
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun p hp ↦ hφ_ortho p fun _ _ ↦ by rw [hp, map_zero, LinearMap.zero_apply]
  have hdisj_U : Disjoint U₁ U₂ := Submodule.disjoint_def.mpr fun v hv1 hv2 ↦ by
    obtain ⟨a, ha⟩ := (range_sumPowLin N m x).symm ▸ hv1; obtain ⟨b, hb⟩ := (range_sumPowLin N m y).symm ▸ hv2
    rw [← ha, show a = 0 from congrArg Prod.fst (hφ_inj (by simp [φ, ha, hb] : φ (a, 0) = φ (0, b))), map_zero]
  let Wperp : Submodule K V :=
    { carrier := {v : V | ∀ w ∈ W, B w v = 0}, add_mem' := fun ha hb w hw ↦ by rw [map_add, ha w hw, hb w hw, add_zero]
      zero_mem' := fun _ _ ↦ by simp, smul_mem' := fun _ _ ha w hw ↦ by rw [map_smul, ha w hw, smul_zero] }
  have hWperp_N : Wperp.map N ≤ Wperp := by rintro _ ⟨v, hv, rfl⟩ w hw; linear_combination hskew w v - hv (N w) (hW_N ⟨w, hw, rfl⟩)
  have hdisj_W : Disjoint W Wperp := Submodule.disjoint_def.mpr fun v hvW hvP ↦ by
    obtain ⟨p, rfl⟩ := hφ_range ▸ hvW; rw [hφ_ortho p fun w hw ↦ by rw [hsym]; exact hvP w hw, map_zero]
  have hfinW : finrank K W = 2 * m := by rw [← hφ_range, LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_prod, Module.finrank_fin_fun, two_mul]
  have hcompl_W : IsCompl W Wperp := by
    let res : V →ₗ[K] Module.Dual K W := { toFun := fun v ↦ (B.flip v).comp W.subtype, map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
    have hker : LinearMap.ker res = Wperp := by ext v; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]; exact ⟨fun h w hw ↦ h ⟨w, hw⟩, fun h w ↦ h w.1 w.2⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker res; rw [hker] at hrk
    have hle1 : finrank K (LinearMap.range res) ≤ finrank K W := by simpa [Subspace.dual_finrank_eq] using Submodule.finrank_le (LinearMap.range res)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wperp; rw [disjoint_iff.mp hdisj_W, finrank_bot, add_zero] at hsup
    have hle2 : finrank K ↥(W ⊔ Wperp) ≤ finrank K V := Submodule.finrank_le _
    exact ⟨hdisj_W, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq (by omega))⟩
  have hbc_of : ∀ {z : V} {U : Submodule K V} (hU : U.map N ≤ U), finrank K U = m → z ∈ U → (N ^ (m - 1)) z ≠ 0 →
      ∀ r, blockCount (1 + N.restrict fun u hu ↦ hU ⟨u, hu, rfl⟩) r = if r = m then 1 else 0 := fun {z U} hU hfin hzU hnz r ↦
    blockCount_one_add_of_cyclic_nilp hm1 hfin (LinearMap.ext fun u ↦ Subtype.ext (by rw [restrict_pow_coe, hNm]; rfl))
      (fun h0 ↦ hnz (by have := congrArg (fun (f : Module.End K U) ↦ (f ⟨z, hzU⟩ : V)) h0; rwa [restrict_pow_coe] at this)) r
  have hbc_U₁ := hbc_of hU₁_N (by rw [← range_sumPowLin, LinearMap.finrank_range_of_inj (fun a b h ↦ congrArg Prod.fst (hφ_inj (by simp [φ, h] : φ (a, 0) = φ (b, 0)))), Module.finrank_fin_fun])
    (Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩) (fun h0 ↦ by
      have := congrArg (B · y) h0; rw [map_zero, LinearMap.zero_apply, skewAdjoint_pow hskew (m - 1) x y, hxy, mul_one] at this
      exact pow_ne_zero (m - 1) (by norm_num : (-1 : K) ≠ 0) this)
  have hbc_U₂ := hbc_of hU₂_N (by rw [← range_sumPowLin, LinearMap.finrank_range_of_inj (fun a b h ↦ congrArg Prod.snd (hφ_inj (by simp [φ, h] : φ (0, a) = φ (0, b)))), Module.finrank_fin_fun])
    (Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩) (fun h0 ↦ zero_ne_one (by rw [h0, map_zero] at hxy; exact hxy))
  have hbc_W : ∀ r, blockCount (1 + N.restrict fun u hu ↦ hW_N ⟨u, hu, rfl⟩) r = if r = m then 2 else 0 := fun r ↦ by
    rw [← blockCount_conj _ _ (supProdEquiv hdisj_U) (fun ⟨u₁, u₂⟩ ↦ Subtype.ext <| by change ((u₁ : V) + N u₁) + ((u₂ : V) + N u₂) = ((u₁ : V) + u₂) + N ((u₁ : V) + u₂); rw [map_add]; abel) r,
      blockCount_prodMap, hbc_U₁ r, hbc_U₂ r]; split_ifs <;> omega
  have hBP_ndeg : (B.comp Wperp.subtype Wperp.subtype).Nondegenerate := by
    have hl : ∀ a : Wperp, (∀ b : Wperp, B a.1 b.1 = 0) → a = 0 := fun a ha ↦ Subtype.ext <| hndeg.1 a.1 fun v ↦ by
      obtain ⟨w, hw, p, hp, rfl⟩ := Submodule.mem_sup.mp (show v ∈ W ⊔ Wperp by rw [codisjoint_iff.mp hcompl_W.codisjoint]; trivial)
      rw [map_add, hsym a.1 w, a.2 w hw, zero_add]; exact ha ⟨p, hp⟩
    exact ⟨hl, fun a ha ↦ hl a fun b ↦ by rw [hsym]; exact ha b⟩
  exact ⟨U₁, U₂, Wperp, hU₁_N, hU₂_N, hWperp_N, hU₁_iso, hU₂_iso, fun _ hw _ hp ↦ hp _ hw, hdisj_U, hcompl_W, hfinW, hBP_ndeg, hbc_U₁, hbc_W⟩

private lemma skewAdjoint_nilpotent_even_hyperbolic_decomp [Invertible (2 : K)] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (_ : finrank K V = n)
      (B : LinearMap.BilinForm K V) (_ : ∀ x y, B x y = B y x) (_ : B.Nondegenerate) (N : Module.End K V)
      (_ : IsNilpotent N) (_ : ∀ x y, B (N x) y + B x (N y) = 0) (_ : ∀ d, Odd d → blockCount (1 + N) d = 0),
    ∃ (L L' : Submodule K V) (hLN : L.map N ≤ L) (_ : L'.map N ≤ L') (k : ℕ) (d : Fin k → ℕ),
      IsCompl L L' ∧ (∀ x ∈ L, ∀ y ∈ L, B x y = 0) ∧ (∀ x ∈ L', ∀ y ∈ L', B x y = 0) ∧ (∀ i, Even (d i) ∧ 0 < d i) ∧
      (∀ m, blockCount (1 + N.restrict fun u hu ↦ hLN ⟨u, hu, rfl⟩) m = ∑ i : Fin k, if m = d i then 1 else 0) ∧
      (∀ m, blockCount (1 + N) m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hfin B hsym hndeg N hNnil hskew heven; classical
    by_cases hn0 : n = 0
    · subst hn0; haveI : Subsingleton V := (Module.finrank_zero_iff (R := K)).mp hfin
      exact ⟨⊥, ⊥, by simp, by simp, 0, Fin.elim0, ⟨by simp, by rw [codisjoint_iff, sup_idem]; ext v; simp [Subsingleton.elim v 0]⟩,
        by simp, by simp, fun i ↦ Fin.elim0 i, fun _ ↦ by simp [blockCount_of_subsingleton], fun _ ↦ by simp [blockCount_of_subsingleton]⟩
    · haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega)
      let m := Nat.find hNnil; have hNm : N ^ m = 0 := Nat.find_spec hNnil
      have hm1 : 1 ≤ m := by by_contra h0; rw [show m = 0 by omega, pow_zero] at hNm; obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (by simpa using LinearMap.congr_fun hNm v)
      have hNm1 : N ^ (m - 1) ≠ 0 := Nat.find_min hNnil (by omega)
      have hm_even : Even m := (Nat.even_or_odd m).resolve_right fun hodd ↦ by
        have hr_m : rankSeq (1 + N) m = 0 := by rw [rankSeq, add_sub_cancel_left, hNm, LinearMap.range_zero, finrank_bot]
        have hr_m1 : 0 < rankSeq (1 + N) (m - 1) := rankSeq_one_add_pos hNm1
        have h0 := heven m hodd; simp only [blockCount, hr_m, Nat.sub_zero] at h0; omega
      have hm2 : 2 ≤ m := by obtain ⟨t, _⟩ := hm_even; omega
      obtain ⟨y₀, hy₀⟩ : ∃ y : V, (N ^ (m - 1)) y ≠ 0 := by by_contra hall; push Not at hall; exact hNm1 (LinearMap.ext hall)
      obtain ⟨x₀, hx₀⟩ : ∃ x : V, B x ((N ^ (m - 1)) y₀) ≠ 0 := by by_contra hall; push Not at hall; exact hy₀ (hndeg.2 _ hall)
      obtain ⟨x, y, hxy, hx_iso, hy_iso⟩ := isotropize_pair hsym hskew hm_even hm2 hNm x₀ ((B x₀ ((N ^ (m - 1)) y₀))⁻¹ • y₀) (by rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ hx₀])
      obtain ⟨U₁, U₂, Wperp, hU₁_N, hU₂_N, hWperp_N, hU₁_iso, hU₂_iso, hW_perp, hdisj_U, hcompl_W, hfinW, hBP_ndeg, hbc_U₁, hbc_W⟩ :=
        extract_hyperbolic_jordan_pair hsym hndeg hskew hm1 hNm hxy hx_iso hy_iso
      set W := U₁ ⊔ U₂; have hW_N : W.map N ≤ W := by rw [Submodule.map_sup]; exact sup_le (hU₁_N.trans le_sup_left) (hU₂_N.trans le_sup_right)
      let NP : Module.End K Wperp := N.restrict fun u hu ↦ hWperp_N ⟨u, hu, rfl⟩
      have hbc_split : ∀ r, blockCount (1 + N) r = blockCount (1 + N.restrict fun u hu ↦ hW_N ⟨u, hu, rfl⟩) r + blockCount (1 + NP) r := fun r ↦ by
        have h1 : W.map (1 + N) ≤ W := by rintro _ ⟨u, hu, rfl⟩; exact W.add_mem hu (hW_N ⟨u, hu, rfl⟩)
        have h2 : Wperp.map (1 + N) ≤ Wperp := by rintro _ ⟨u, hu, rfl⟩; exact Wperp.add_mem hu (hWperp_N ⟨u, hu, rfl⟩)
        have h := blockCount_add_of_isCompl_aux hcompl_W h1 h2 r
        rwa [show (1 + N).restrict (fun u hu ↦ h1 ⟨u, hu, rfl⟩) = 1 + N.restrict fun u hu ↦ hW_N ⟨u, hu, rfl⟩ from LinearMap.ext fun _ ↦ rfl,
          show (1 + N).restrict (fun u hu ↦ h2 ⟨u, hu, rfl⟩) = 1 + NP from LinearMap.ext fun _ ↦ rfl] at h
      have hfinWperp : finrank K Wperp = n - 2 * m := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
        rw [codisjoint_iff.mp hcompl_W.codisjoint, disjoint_iff.mp hcompl_W.disjoint, finrank_top, finrank_bot, add_zero, hfin, hfinW] at hsup; omega
      obtain ⟨Lp, Lp', hLp_N, hLp'_N, kp, dp, hcompl_p, hLp_iso, hLp'_iso, hdp_ev, hdp_bcL, hdp_bc⟩ :=
        ih (n - 2 * m) (by omega) Wperp hfinWperp (B.comp Wperp.subtype Wperp.subtype) (fun a b ↦ hsym a.1 b.1) hBP_ndeg NP
          ⟨m, LinearMap.ext fun u ↦ Subtype.ext (by rw [restrict_pow_coe, hNm]; rfl)⟩ (fun a b ↦ hskew a.1 b.1) (fun r hr ↦ by have h0 := heven r hr; rw [hbc_split r] at h0; omega)
      let L := U₁ ⊔ Lp.map Wperp.subtype; let L' := U₂ ⊔ Lp'.map Wperp.subtype
      have hmap_sup : ∀ {U : Submodule K V} {Mp : Submodule K Wperp}, U.map N ≤ U → Mp.map NP ≤ Mp → (U ⊔ Mp.map Wperp.subtype).map N ≤ U ⊔ Mp.map Wperp.subtype :=
        fun hU hMp ↦ by rw [Submodule.map_sup]; refine sup_le (hU.trans le_sup_left) ?_; rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact Submodule.mem_sup_right ⟨NP a, hMp ⟨a, ha, rfl⟩, rfl⟩
      have hcompl_L : IsCompl L L' := by
        refine ⟨Submodule.disjoint_def.mpr fun v hvL hvL' ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
        · obtain ⟨u₁, hu₁, _, ⟨a, ha, rfl⟩, hEq1⟩ := Submodule.mem_sup.mp hvL
          obtain ⟨u₂, hu₂, _, ⟨b, hb, rfl⟩, hEq2⟩ := Submodule.mem_sup.mp hvL'
          have hW_eq : u₁ - u₂ = (b : V) - a := eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, hEq1.trans hEq2.symm]; abel)
          have hu_zero : u₁ - u₂ = 0 := (Submodule.mem_bot K).mp (disjoint_iff.mp hcompl_W.disjoint ▸ ⟨W.sub_mem (Submodule.mem_sup_left hu₁) (Submodule.mem_sup_right hu₂), hW_eq ▸ Wperp.sub_mem b.2 a.2⟩)
          have hu1_zero : u₁ = 0 := (Submodule.mem_bot K).mp (disjoint_iff.mp hdisj_U ▸ ⟨hu₁, (sub_eq_zero.mp hu_zero) ▸ hu₂⟩)
          have ha0 : a = 0 := (Submodule.mem_bot K).mp (disjoint_iff.mp hcompl_p.disjoint ▸ ⟨ha, (Subtype.ext (sub_eq_zero.mp (hW_eq.symm.trans hu_zero)).symm : a = b) ▸ hb⟩)
          rw [← hEq1, hu1_zero, ha0, map_zero, add_zero]
        · obtain ⟨w, hw, p, hp, rfl⟩ := Submodule.mem_sup.mp (show v ∈ W ⊔ Wperp by rw [codisjoint_iff.mp hcompl_W.codisjoint]; trivial)
          obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hw
          obtain ⟨a, ha, b, hb, hEqp⟩ := Submodule.mem_sup.mp (show (⟨p, hp⟩ : Wperp) ∈ Lp ⊔ Lp' by rw [codisjoint_iff.mp hcompl_p.codisjoint]; trivial)
          rw [show p = (a : V) + b from (congrArg Subtype.val hEqp).symm, show u₁ + u₂ + ((a : V) + b) = (u₁ + a) + (u₂ + b) by abel]
          exact Submodule.add_mem_sup (L.add_mem (Submodule.mem_sup_left hu₁) (Submodule.mem_sup_right ⟨a, ha, rfl⟩)) (L'.add_mem (Submodule.mem_sup_left hu₂) (Submodule.mem_sup_right ⟨b, hb, rfl⟩))
      have hiso_sup : ∀ {U : Submodule K V} {Mp : Submodule K Wperp}, U ≤ W → (∀ u ∈ U, ∀ v ∈ U, B u v = 0) → (∀ a ∈ Mp, ∀ b ∈ Mp, B a.1 b.1 = 0) →
          ∀ u ∈ U ⊔ Mp.map Wperp.subtype, ∀ v ∈ U ⊔ Mp.map Wperp.subtype, B u v = 0 := fun hUW hUiso hMiso u hu v hv ↦ by
        obtain ⟨u₁, hu₁, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu; obtain ⟨v₁, hv₁, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
        simp only [map_add, LinearMap.add_apply, Submodule.coe_subtype]
        rw [hUiso u₁ hu₁ v₁ hv₁, hW_perp u₁ (hUW hu₁) b.1 b.2, hsym a.1 v₁, hW_perp v₁ (hUW hv₁) a.1 a.2, hMiso a ha b hb]; simp
      let d : Fin (kp + 1) → ℕ := Fin.cons m dp
      have hdisj_ULp : Disjoint U₁ (Lp.map Wperp.subtype) := Submodule.disjoint_def.mpr fun _ hv1 ⟨a, _, ha⟩ ↦
        (Submodule.mem_bot K).mp (disjoint_iff.mp hcompl_W.disjoint ▸ ⟨Submodule.mem_sup_left hv1, ha ▸ a.2⟩)
      let eL : (U₁ × Lp) ≃ₗ[K] L := ((LinearEquiv.refl K U₁).prodCongr (Submodule.equivMapOfInjective Wperp.subtype (Submodule.injective_subtype Wperp) Lp)).trans (supProdEquiv hdisj_ULp)
      refine ⟨L, L', hmap_sup hU₁_N hLp_N, hmap_sup hU₂_N hLp'_N, kp + 1, d, hcompl_L, hiso_sup le_sup_left hU₁_iso hLp_iso,
        hiso_sup le_sup_right hU₂_iso hLp'_iso, fun i ↦ Fin.cases ⟨hm_even, by omega⟩ hdp_ev i, fun r ↦ ?_, fun r ↦ ?_⟩
      · rw [← blockCount_conj _ _ eL (fun ⟨u₁, a⟩ ↦ Subtype.ext <| by change ((u₁ : V) + N u₁) + ((a.1 : V) + N a.1) = ((u₁ : V) + a.1) + N ((u₁ : V) + a.1); rw [map_add]; abel) r,
          blockCount_prodMap, hbc_U₁ r, hdp_bcL r, Fin.sum_univ_succ]; simp only [d, Fin.cons_zero, Fin.cons_succ]
      · rw [hbc_split r, hbc_W r, hdp_bc r, Fin.sum_univ_succ]; simp only [d, Fin.cons_zero, Fin.cons_succ]; split_ifs <;> omega

private lemma quad_eq_zero_of_polarBilin_self [Invertible (2 : K)] (Q : QuadraticForm K V) {v : V} (hv : Q.polarBilin v v = 0) : Q v = 0 := by
  rw [show Q.polarBilin v v = Q (v + v) - Q v - Q v from rfl, show v + v = (2 : K) • v by module, QuadraticMap.map_smul, smul_eq_mul] at hv
  simpa [← mul_assoc] using congrArg (⅟(2 : K) * ·) (show (2 : K) * Q v = 0 by linear_combination hv)

private lemma polar_sep_of_isCompl_isotropic (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {A A' : Submodule K V}
    (hc : IsCompl A A') (hA : ∀ x ∈ A, ∀ y ∈ A, Q.polarBilin x y = 0) (x : A) (hx : ∀ y : A', Q.polarBilin x.1 y.1 = 0) : x = 0 := Subtype.ext <|
  (QuadraticMap.nondegenerate_polar_iff.mpr hQ).1 x.1 fun v ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (show v ∈ A ⊔ A' by rw [codisjoint_iff.mp hc.codisjoint]; trivial)
    rw [map_add, hA x.1 x.2 a ha, zero_add]; exact hx ⟨b, hb⟩

private noncomputable def polarizationOfIsComplIsotropic [Invertible (2 : K)] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (L L' : Submodule K V) (hcompl : IsCompl L L')
    (hL_iso : ∀ x ∈ L, ∀ y ∈ L, Q.polarBilin x y = 0) (hL'_iso : ∀ x ∈ L', ∀ y ∈ L', Q.polarBilin x y = 0) : SpinPolarizationData Q where
  W := L; W' := L'; line := ⊥
  decompositionEquiv := LinearEquiv.prodUnique.trans (Submodule.prodEquivOfIsCompl L L' hcompl)
  decompositionEquiv_apply x := by rw [LinearEquiv.trans_apply, LinearEquiv.prodUnique_apply, Submodule.coe_prodEquivOfIsCompl', (Submodule.mem_bot K).mp x.2.2, add_zero]
  isotropic_W x := quad_eq_zero_of_polarBilin_self Q (hL_iso x.1 x.2 x.1 x.2)
  isotropic_W' y := quad_eq_zero_of_polarBilin_self Q (hL'_iso y.1 y.2 y.1 y.2)
  pairingEquiv := by
    let pL : L' →ₗ[K] Module.Dual K L := { toFun := fun y ↦ (Q.polarBilin.flip y.1).comp L.subtype, map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
    let pR : L →ₗ[K] Module.Dual K L' := { toFun := fun x ↦ (Q.polarBilin x.1).comp L'.subtype, map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
    have hpL : Function.Injective pL := (injective_iff_map_eq_zero pL).mpr fun y hy ↦
      polar_sep_of_isCompl_isotropic Q hQ hcompl.symm hL'_iso y fun x ↦ (QuadraticMap.polar_comm Q y.1 x.1).trans (LinearMap.congr_fun hy x)
    have hpR : Function.Injective pR := (injective_iff_map_eq_zero pR).mpr fun x hx ↦
      polar_sep_of_isCompl_isotropic Q hQ hcompl hL_iso x fun y ↦ LinearMap.congr_fun hx y
    have hfin : finrank K L' = finrank K (Module.Dual K L) := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hpL; have h2 := LinearMap.finrank_le_finrank_of_injective hpR
      rw [Subspace.dual_finrank_eq] at h1 h2 ⊢; omega
    exact LinearEquiv.ofBijective pL ⟨hpL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hpL⟩
  pairingEquiv_apply _ _ := rfl
  pairing_separatingLeft x hx := polar_sep_of_isCompl_isotropic Q hQ hcompl hL_iso x hx
  lineCoordinate := 0
  lineCoordinate_injective a b _ := Subtype.ext <| by rw [(Submodule.mem_bot K).mp a.2, (Submodule.mem_bot K).mp b.2]
  lineCoordinate_sq z := by rw [(Submodule.mem_bot K).mp z.2, map_zero, LinearMap.zero_apply, mul_zero]
  line_orthogonal_W z _ := by rw [(Submodule.mem_bot K).mp z.2, QuadraticMap.polar_zero_left]
  line_orthogonal_W' z _ := by rw [(Submodule.mem_bot K).mp z.2, QuadraticMap.polar_zero_left]

end PrivateHelpers

public section

/-! ### 1. Complementary Submodule Utilities & Exterior Parity Grading Bridge -/

section ExteriorParityBridge

variable {K M N V : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup V] [Module K V]

theorem blockCount_add_of_isCompl [FiniteDimensional K V] {f : Module.End K V} {U W : Submodule K V}
    (hcompl : IsCompl U W) (hU : U.map f ≤ U) (hW : W.map f ≤ W) (d : ℕ) :
    blockCount f d = blockCount (f.restrict fun u hu ↦ hU ⟨u, hu, rfl⟩) d + blockCount (f.restrict fun w hw ↦ hW ⟨w, hw, rfl⟩) d :=
  blockCount_add_of_isCompl_aux hcompl hU hW d

theorem isUnipotent_of_isCompl {f : Module.End K V} {U W : Submodule K V} (hcompl : IsCompl U W) (hU : U.map f ≤ U) (hW : W.map f ≤ W)
    (hfU : IsUnipotent (f.restrict fun u hu ↦ hU ⟨u, hu, rfl⟩)) (hfW : IsUnipotent (f.restrict fun w hw ↦ hW ⟨w, hw, rfl⟩)) : IsUnipotent f := by
  let e := Submodule.prodEquivOfIsCompl U W hcompl
  exact isUnipotent_conj e (fun ⟨u, w⟩ ↦ by simp only [e, LinearMap.prodMap_apply, Submodule.coe_prodEquivOfIsCompl', map_add]; rfl) (isUnipotent_prodMap hfU hfW)

theorem exteriorAlgebra_map_mem_evenOdd (f : M →ₗ[K] N) {i : ZMod 2}
    {s : ExteriorAlgebra K M} (hs : s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm K M) i) :
    ExteriorAlgebra.map f s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm K N) i :=
  exteriorAlgebra_map_mem_evenOdd_aux f hs

/-- Canonical even exterior equivalence `evenOdd 0 0 ≃ₗ[K] ExtEven K M`. -/
noncomputable def evenOddZeroEquivExtEven (K M : Type*) [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0 ≃ₗ[K] ExtEven K M :=
  (LinearEquiv.ofBijective _ (extEvenOdd_bijective_pair (K := K) (M := M)).1).symm

/-- Canonical odd exterior equivalence `evenOdd 0 1 ≃ₗ[K] ExtOdd K M`. -/
noncomputable def evenOddZeroEquivExtOdd (K M : Type*) [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1 ≃ₗ[K] ExtOdd K M :=
  (LinearEquiv.ofBijective _ (extEvenOdd_bijective_pair (K := K) (M := M)).2).symm

theorem evenOddZeroEquivExtEven_map [FiniteDimensional K M] (f : Module.End K M) (s : CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 0) :
    evenOddZeroEquivExtEven K M ⟨ExteriorAlgebra.map f s, exteriorAlgebra_map_mem_evenOdd f s.2⟩ = extEven f (evenOddZeroEquivExtEven K M s) :=
  extParityEquiv_map (fun _ ↦ zmod2_cast_even) extEvenOdd_bijective_pair.1 f s

theorem evenOddZeroEquivExtOdd_map [FiniteDimensional K M] (f : Module.End K M) (s : CliffordAlgebra.evenOdd (0 : QuadraticForm K M) 1) :
    evenOddZeroEquivExtOdd K M ⟨ExteriorAlgebra.map f s, exteriorAlgebra_map_mem_evenOdd f s.2⟩ = extOdd f (evenOddZeroEquivExtOdd K M s) :=
  extParityEquiv_map (fun _ ↦ zmod2_cast_odd) extEvenOdd_bijective_pair.2 f s

/-- Transport `ExtEven` along a linear equivalence `e : M ≃ₗ[K] N`. -/
noncomputable def extEvenCongr [FiniteDimensional K M] [FiniteDimensional K N] (e : M ≃ₗ[K] N) : ExtEven K M ≃ₗ[K] ExtEven K N :=
  (evenOddZeroEquivExtEven K M).symm.trans ((evenOddMapEquiv e 0).trans (evenOddZeroEquivExtEven K N))

/-- Transport `ExtOdd` along a linear equivalence `e : M ≃ₗ[K] N`. -/
noncomputable def extOddCongr [FiniteDimensional K M] [FiniteDimensional K N] (e : M ≃ₗ[K] N) : ExtOdd K M ≃ₗ[K] ExtOdd K N :=
  (evenOddZeroEquivExtOdd K M).symm.trans ((evenOddMapEquiv e 1).trans (evenOddZeroEquivExtOdd K N))

theorem extEvenCongr_map [FiniteDimensional K M] [FiniteDimensional K N] (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N}
    (hfg : ∀ x, e (f x) = g (e x)) (z : ExtEven K M) : extEvenCongr e (extEven f z) = extEven g (extEvenCongr e z) :=
  extParityCongr_map (fun _ ↦ zmod2_cast_even) extEvenOdd_bijective_pair.1 extEvenOdd_bijective_pair.1 e hfg z

theorem extOddCongr_map [FiniteDimensional K M] [FiniteDimensional K N] (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N}
    (hfg : ∀ x, e (f x) = g (e x)) (z : ExtOdd K M) : extOddCongr e (extOdd f z) = extOdd g (extOddCongr e z) :=
  extParityCongr_map (fun _ ↦ zmod2_cast_odd) extEvenOdd_bijective_pair.2 extEvenOdd_bijective_pair.2 e hfg z

/-- Characteristic-free unipotence of `ExteriorAlgebra.map f` for any unipotent `f`. -/
theorem isUnipotent_exteriorAlgebra_map [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) :
    IsUnipotent (ExteriorAlgebra.map f).toLinearMap :=
  isUnipotent_of_isCompl (CliffordAlgebra.evenOdd_isCompl (Q := (0 : QuadraticForm K M)))
    (by rintro _ ⟨s, hs, rfl⟩; exact exteriorAlgebra_map_mem_evenOdd f hs)
    (by rintro _ ⟨s, hs, rfl⟩; exact exteriorAlgebra_map_mem_evenOdd f hs)
    (isUnipotent_conj (evenOddZeroEquivExtEven K M).symm (fun _ ↦ (evenOddZeroEquivExtEven K M).injective (by rw [LinearEquiv.apply_symm_apply, evenOddZeroEquivExtEven_map, LinearEquiv.apply_symm_apply])) (isUnipotent_extEven hf))
    (isUnipotent_conj (evenOddZeroEquivExtOdd K M).symm (fun _ ↦ (evenOddZeroEquivExtOdd K M).injective (by rw [LinearEquiv.apply_symm_apply, evenOddZeroEquivExtOdd_map, LinearEquiv.apply_symm_apply])) (isUnipotent_extOdd hf))

end ExteriorParityBridge

/-! ### 2. Cayley Transform and Proposition 2.1 (Orthogonal Unipotent Normal Form) -/

section Prop21LagrangianNormalForm

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]

theorem isUnit_one_add_of_isUnipotent {g : Module.End K V} (hg : IsUnipotent g) : IsUnit (1 + g) := by
  have hnil : IsNilpotent ((⅟(2 : K)) • (g - 1)) := by obtain ⟨n, hn⟩ := hg; exact ⟨n, by rw [smul_pow, hn, smul_zero]⟩
  rw [show (1 + g : Module.End K V) = algebraMap K (Module.End K V) 2 * (1 + (⅟(2 : K)) • (g - 1)) by
    rw [← Algebra.smul_def, smul_add, smul_smul, mul_invOf_self, one_smul]
    ext v; simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.sub_apply]; module]
  exact ((isUnit_of_invertible (2 : K)).map (algebraMap K (Module.End K V))).mul hnil.isUnit_one_add

/-- **Cayley transform** `N = (1 - g)(1 + g)⁻¹` of a unipotent endomorphism `g` in char `≠ 2`. -/
noncomputable def cayleyNilpotent {g : Module.End K V} (hg : IsUnipotent g) : Module.End K V :=
  (1 - g) * (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V)

theorem cayleyNilpotent_mul_one_add {g : Module.End K V} (hg : IsUnipotent g) : cayleyNilpotent hg * (1 + g) = 1 - g := by
  rw [cayleyNilpotent, mul_assoc, show (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) * (1 + g) = 1 from Units.inv_mul _, mul_one]

theorem one_add_mul_cayleyNilpotent {g : Module.End K V} (hg : IsUnipotent g) : (1 + g) * cayleyNilpotent hg = 1 - g := by
  rw [cayleyNilpotent, (commute_one_sub_inv (isUnit_one_add_of_isUnipotent hg)).eq, ← mul_assoc,
    show (1 + g) * (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) = 1 from Units.mul_inv _, one_mul]

theorem isNilpotent_cayleyNilpotent {g : Module.End K V} (hg : IsUnipotent g) : IsNilpotent (cayleyNilpotent hg) := by
  obtain ⟨n, hn⟩ := hg
  exact ⟨n, by rw [cayleyNilpotent, (commute_one_sub_inv (isUnit_one_add_of_isUnipotent hg)).mul_pow, show 1 - g = -(g - 1) by abel, neg_pow, hn, mul_zero, zero_mul]⟩

theorem cayleyNilpotent_pow_eq {g : Module.End K V} (hg : IsUnipotent g) (k : ℕ) :
    cayleyNilpotent hg ^ k = ((-(↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V)) ^ k) * (g - 1) ^ k := by
  set inv : Module.End K V := ↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹)
  have hc1 : (1 - g) * inv = inv * (1 - g) := (commute_one_sub_inv (isUnit_one_add_of_isUnipotent hg)).eq
  have hsub : 1 - g = -(g - 1) := by abel
  have hcomm : Commute (-inv) (g - 1) := by
    change (-inv) * (g - 1) = (g - 1) * (-inv); rw [neg_mul, mul_neg]; congr 1
    have h1 : -(g - 1) * inv = inv * -(g - 1) := by rwa [← hsub]
    rw [neg_mul, mul_neg] at h1; exact (neg_inj.mp h1).symm
  rw [cayleyNilpotent, show (1 - g) * inv = (-inv) * (g - 1) by rw [hc1, hsub, mul_neg, neg_mul], hcomm.mul_pow k]

theorem blockCount_one_add_cayleyNilpotent [FiniteDimensional K V] {g : Module.End K V} (hg : IsUnipotent g) (d : ℕ) :
    blockCount (1 + cayleyNilpotent hg) d = blockCount g d := by
  have hrank : ∀ k, rankSeq (1 + cayleyNilpotent hg) k = rankSeq g k := fun k ↦ by
    rw [rankSeq, rankSeq, add_sub_cancel_left, cayleyNilpotent_pow_eq hg k]
    have hunit : IsUnit ((-(↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V)) ^ k) := (((isUnit_one_add_of_isUnipotent hg).unit⁻¹).isUnit.neg).pow k
    let e := LinearMap.GeneralLinearGroup.generalLinearEquiv K V hunit.unit
    change finrank K (LinearMap.range (e.toLinearMap.comp ((g - 1) ^ k))) = _; rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  simp only [blockCount, hrank]

theorem submodule_map_le_iff_cayley {g : Module.End K V} (hg : IsUnipotent g) (U : Submodule K V) :
    U.map g ≤ U ↔ U.map (cayleyNilpotent hg) ≤ U := by
  constructor
  · intro hgU
    have hnil : IsNilpotent ((⅟(2 : K)) • (g - 1)) := by obtain ⟨m, hm⟩ := hg; exact ⟨m, by rw [smul_pow, hm, smul_zero]⟩
    have hinv_eq : (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) = (⅟(2 : K)) • (↑(hnil.isUnit_one_add.unit⁻¹) : Module.End K V) := by
      have h2 : (1 + g : Module.End K V) = (2 : K) • (1 + (⅟(2 : K)) • (g - 1)) := by
        rw [smul_add, smul_smul, mul_invOf_self, one_smul]; ext v; simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.sub_apply]; module
      apply (isUnit_one_add_of_isUnipotent hg).mul_left_cancel
      change (1 + g) * (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) = (1 + g) * ((⅟(2 : K)) • (↑(hnil.isUnit_one_add.unit⁻¹) : Module.End K V))
      rw [(isUnit_one_add_of_isUnipotent hg).unit.mul_inv, h2, mul_smul_comm, smul_mul_assoc, smul_smul, invOf_mul_self, one_smul]; exact (hnil.isUnit_one_add.unit.mul_inv).symm
    have hinvU : U.map (↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹) : Module.End K V) ≤ U := by
      rw [hinv_eq]; rintro _ ⟨u, hu, rfl⟩
      exact U.smul_mem _ (submodule_map_le_of_inv_one_add_nilp hnil (by rintro _ ⟨w, hw, rfl⟩; exact U.smul_mem _ (by simpa using U.sub_mem (hgU ⟨w, hw, rfl⟩) hw)) ⟨u, hu, rfl⟩)
    rw [cayleyNilpotent, Module.End.mul_eq_comp, Submodule.map_comp]
    exact (Submodule.map_mono hinvU).trans fun _ ⟨u, hu, h⟩ ↦ h ▸ by simpa using U.sub_mem hu (hgU ⟨u, hu, rfl⟩)
  · intro hNU; have hnilN := isNilpotent_cayleyNilpotent hg
    have hg_eq : g = (1 - cayleyNilpotent hg) * (↑(hnilN.isUnit_one_add.unit⁻¹) : Module.End K V) := by
      have hmul : g * (1 + cayleyNilpotent hg) = 1 - cayleyNilpotent hg := by
        have h1 := one_add_mul_cayleyNilpotent hg; rw [add_mul, one_mul] at h1; rw [mul_add, mul_one]
        rw [show g * cayleyNilpotent hg = (1 - g) - cayleyNilpotent hg by rw [← h1]; abel]; abel
      calc g = g * ((1 + cayleyNilpotent hg) * (↑(hnilN.isUnit_one_add.unit⁻¹) : Module.End K V)) := by rw [hnilN.isUnit_one_add.unit.mul_inv, mul_one]
        _ = (1 - cayleyNilpotent hg) * (↑(hnilN.isUnit_one_add.unit⁻¹) : Module.End K V) := by rw [← mul_assoc, hmul]
    rw [hg_eq, Module.End.mul_eq_comp, Submodule.map_comp]
    exact (Submodule.map_mono (submodule_map_le_of_inv_one_add_nilp hnilN hNU)).trans fun _ ⟨u, hu, h⟩ ↦ h ▸ by simpa using U.sub_mem hu (hNU ⟨u, hu, rfl⟩)

theorem cayleyNilpotent_skewAdjoint (B : LinearMap.BilinForm K V) {g : Module.End K V}
    (hg : IsUnipotent g) (hB : ∀ x y, B (g x) (g y) = B x y) (x y : V) :
    B (cayleyNilpotent hg x) y + B x (cayleyNilpotent hg y) = 0 := by
  let inv : Module.End K V := ↑((isUnit_one_add_of_isUnipotent hg).unit⁻¹)
  have hmul : (1 + g) * inv = 1 := (isUnit_one_add_of_isUnipotent hg).unit.mul_inv
  change B (inv x - g (inv x)) y + B x (inv y - g (inv y)) = 0
  rw [(LinearMap.congr_fun hmul x).symm, (LinearMap.congr_fun hmul y).symm]
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply, hB (inv x) (inv y)]; ring

/-- **Proposition 2.1 (`solve_prop21_lagrangian_normalForm`)**: over any field `K` with `[Invertible (2 : K)]`,
any orthogonal unipotent `g` with all Jordan blocks even admits a `g`-invariant hyperbolic polarization `P` (`P.line = ⊥`)
with `g|_{P.W} ≃ ⨁ J_{d_i}` (`d_i` positive even), `2 * ∑ i, d i = finrank K V`, and even block multiplicities. -/
theorem solve_prop21_lagrangian_normalForm [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (g : V ≃ₗ[K] V)
    (hQg : ∀ v, Q (g v) = Q v) (hg_unip : IsUnipotent g.toLinearMap) (hg_even : ∀ d, Odd d → blockCount g.toLinearMap d = 0) :
    ∃ (P : SpinPolarizationData Q) (hW : P.W.map g.toLinearMap ≤ P.W) (_ : P.W'.map g.toLinearMap ≤ P.W') (k : ℕ) (d : Fin k → ℕ),
      P.line = ⊥ ∧ (∀ i, Even (d i) ∧ 0 < d i) ∧ 2 * (∑ i : Fin k, d i) = finrank K V ∧
      (∀ m, blockCount g.toLinearMap m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) ∧
      ∃ eL : P.W ≃ₗ[K] (∀ i : Fin k, Fin (d i) → K),
        ∀ u : P.W, eL ⟨g u, hW ⟨u, u.2, rfl⟩⟩ = (LinearMap.piMap fun i ↦ jordanBlock K (d i)) (eL u) := by
  let N := cayleyNilpotent hg_unip
  obtain ⟨L, L', hLN, hL'N, k, d, hcompl, hL_iso, hL'_iso, hd_ev, hd_bcL, hd_bc⟩ :=
    skewAdjoint_nilpotent_even_hyperbolic_decomp (finrank K V) V rfl Q.polarBilin
      (fun x y ↦ QuadraticMap.polar_comm Q x y) (QuadraticMap.nondegenerate_polar_iff.mpr hQ) N (isNilpotent_cayleyNilpotent hg_unip)
      (cayleyNilpotent_skewAdjoint Q.polarBilin hg_unip fun x y ↦ by simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hQg])
      (fun r hr ↦ by rw [blockCount_one_add_cayleyNilpotent hg_unip r]; exact hg_even r hr)
  have hLg : L.map g.toLinearMap ≤ L := (submodule_map_le_iff_cayley hg_unip L).mpr hLN
  have hL'g : L'.map g.toLinearMap ≤ L' := (submodule_map_le_iff_cayley hg_unip L').mpr hL'N
  let P := polarizationOfIsComplIsotropic Q hQ L L' hcompl hL_iso hL'_iso
  let gL : Module.End K L := g.toLinearMap.restrict fun u hu ↦ hLg ⟨u, hu, rfl⟩
  let NL : Module.End K L := N.restrict fun u hu ↦ hLN ⟨u, hu, rfl⟩
  have hgL_unip : IsUnipotent gL := by
    obtain ⟨r, hr⟩ := hg_unip; have hsub : L.map (g.toLinearMap - 1) ≤ L := by rintro _ ⟨u, hu, rfl⟩; simpa using L.sub_mem (hLg ⟨u, hu, rfl⟩) hu
    refine ⟨r, LinearMap.ext fun u ↦ Subtype.ext ?_⟩
    rw [show gL - 1 = (g.toLinearMap - 1).restrict fun v hv ↦ hsub ⟨v, hv, rfl⟩ from LinearMap.ext fun _ ↦ rfl, restrict_pow_coe, hr]; rfl
  have hNL_eq : NL = cayleyNilpotent hgL_unip := by
    apply (isUnit_one_add_of_isUnipotent hgL_unip).mul_left_cancel; rw [one_add_mul_cayleyNilpotent hgL_unip]; ext ⟨u, hu⟩
    simpa [gL, NL, N, Module.End.mul_apply] using LinearMap.congr_fun (one_add_mul_cayleyNilpotent hg_unip) u
  obtain ⟨eL, heL⟩ := exists_linearEquiv_of_blockCount_eq hgL_unip (isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (d i)) fun m ↦ by
    rw [← blockCount_one_add_cayleyNilpotent hgL_unip m, ← hNL_eq, hd_bcL m, blockCount_piMap]
    exact Finset.sum_congr rfl fun i _ ↦ (blockCount_jordanBlock K (hd_ev i).2 m).symm
  have hfinV : 2 * (∑ i : Fin k, d i) = finrank K V := by
    have hdim := P.finrank_eq_two_mul_finrank_W_add_finrank_line
    have hfinL : finrank K L = ∑ i : Fin k, d i := by rw [eL.finrank_eq, Module.finrank_pi_fintype]; exact Finset.sum_congr rfl fun _ _ ↦ Module.finrank_fin_fun K
    change finrank K V = 2 * finrank K L + finrank K (⊥ : Submodule K V) at hdim; rw [hfinL, finrank_bot, add_zero] at hdim; exact hdim.symm
  exact ⟨P, hLg, hL'g, k, d, rfl, hd_ev, hfinV, fun m ↦ by rw [← blockCount_one_add_cayleyNilpotent hg_unip m]; exact hd_bc m, eL, heL⟩

/-- Every Jordan block of an orthogonal unipotent element with all blocks even has even multiplicity. -/
theorem even_blockCount_of_orthogonal_veryEven [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (g : V ≃ₗ[K] V)
    (hQg : ∀ v, Q (g v) = Q v) (hg_unip : IsUnipotent g.toLinearMap) (hg_even : ∀ d, Odd d → blockCount g.toLinearMap d = 0) (m : ℕ) :
    Even (blockCount g.toLinearMap m) := by
  obtain ⟨_, _, _, _, _, _, _, _, hbc, _⟩ := solve_prop21_lagrangian_normalForm Q hQ g hQg hg_unip hg_even
  rw [hbc m]; exact even_two_mul _

end Prop21LagrangianNormalForm

end

end OddPJordan
