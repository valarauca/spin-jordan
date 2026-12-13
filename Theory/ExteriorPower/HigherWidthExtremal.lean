/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExteriorSubOneLayer
import Core.GreenRingCongr
import Core.SymondsDuality
import ForMathlib.LinearAlgebra.End.AdjoinRootConjugation
import ForMathlib.LinearAlgebra.End.FreeSubmoduleQuotient
import ForMathlib.LinearAlgebra.End.JordanBlockLieTensor
import ForMathlib.LinearAlgebra.SymmetricAlgebra.Comul

/-!
# Theorem 8 Step 5b: Extremal `dim V = p - 1` `Core.exteriorHSl` Block Classification

Establishes the extremal `w = p - 1` `c = 2` layer parity for odd primes `p ≠ 2`:
* `exists_endTensorSym_cyclic_witness`: ring-level `1/2`-free symmetric witness `z ∈ E_+` with
  `(endTensorConj g - 1) z = endTensorSymId R V (v 0)` and `b.coord 0 (endTensorEv R V z) = -m`
  for any finite free `V` with a cyclic zero-sum `(m + 1)`-frame `v : Fin (m + 1) → V`.
* `sameModIp_exteriorHSlMap_unip_sub_one`: model-independent identification
  `SameModIp p (Core.exteriorHSlMap K g - 1) (JordanBlock.shift K 2)` for any finite-dimensional
  `V` equipped with `e : V ≃ₗ[K] (Fin (p - 1) → K)` intertwining `g` with `JordanBlock.unip`.
* `hasLayerParity_exteriorF_tensor_two_of_le_sub_one`: unified `c = 2` layer parity of
  `exteriorF K (J_m ⊗ J_2) p` across all `m ≤ p - 1` (combining `m < p - 1` and `m = p - 1`).
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Theory.ExteriorPower

/-- Ring-level `1/2`-free symmetric witness: for any `[CommRing R]`, `1 ≤ m`, finite free `V`
with basis `b : Fin m → V`, and cyclic zero-sum frame `v : Fin (m + 1) → V` extending `b`, there
exists `z ∈ endTensorSwapKer R V 1` with `(endTensorConj g - 1) z = endTensorSymId R V (v 0)`
and `b.coord ⟨0, hm⟩ (endTensorEv R V z) = -(m : R)`. -/
theorem exists_endTensorSym_cyclic_witness {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.Free R V] [Module.Finite R V] {m : ℕ} (hm : 1 ≤ m)
    (g : V ≃ₗ[R] V) (b : Module.Basis (Fin m) R V) (v : Fin (m + 1) → V)
    (hv_b : ∀ i : Fin m, v i.castSucc = b i) (hv_sum : ∑ i : Fin (m + 1), v i = 0)
    (hv_cast : ∀ i : Fin m, g (v i.castSucc) = v i.succ) (hv_last : g (v (Fin.last m)) = v 0) :
    ∃ z ∈ endTensorSwapKer R V 1,
      (endTensorConj g - 1) z = endTensorSymId R V (v 0) ∧
        b.coord ⟨0, hm⟩ (endTensorEv R V z) = -(m : R) := by
  let Φ (i : Fin (m + 1)) : V ⊗[R] V :=
    -(v i ⊗ₜ[R] v i) -
      ∑ j ∈ Finset.univ.filter (· < i), (v i ⊗ₜ[R] v j + v j ⊗ₜ[R] v i)
  have hf_cast : ∀ k : Fin m, Finset.univ.filter (· < k.castSucc) =
      (Finset.univ.filter (· < k)).image Fin.castSucc := fun k => Finset.ext fun j => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj => ⟨⟨j.1, lt_trans hj k.isLt⟩, hj, rfl⟩, fun ⟨a, ha, h⟩ => h ▸ ha⟩
  have hΦ_sum : ∑ i : Fin (m + 1), Φ i = 0 := by
    have hsplit : ∀ i : Fin (m + 1), Φ i =
        -(v i ⊗ₜ[R] v i) - (∑ j, if j < i then v i ⊗ₜ[R] v j else 0) -
          (∑ j, if j < i then v j ⊗ₜ[R] v i else 0) := fun i => by
      simp only [Φ, Finset.sum_filter, sub_sub]
      rw [← Finset.sum_add_distrib]
      exact congrArg _ <| Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    have hrow : ∀ i : Fin (m + 1),
        (v i ⊗ₜ[R] v i) + ((∑ j, if j < i then v i ⊗ₜ[R] v j else 0) +
          (∑ j, if i < j then v i ⊗ₜ[R] v j else 0)) = ∑ j, v i ⊗ₜ[R] v j := fun i => by
      rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, zero_add]
      exact congrArg _ <| Finset.sum_congr rfl fun j hj => by
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h <;> simp [h, not_lt.mpr h.le]
    simp_rw [hsplit, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then v j ⊗ₜ[R] v i else 0),
      add_assoc, ← neg_add, ← Finset.sum_add_distrib, ← neg_add, ← Finset.sum_add_distrib]
    simp_rw [hrow, ← TensorProduct.tmul_sum, hv_sum, TensorProduct.tmul_zero,
      Finset.sum_const_zero, neg_zero]
  let φ : V →ₗ[R] V ⊗[R] V := b.constr R fun i => Φ i.castSucc
  have hφ_v : ∀ i : Fin (m + 1), φ (v i) = Φ i := Fin.lastCases
    (by
      have hlast : v (Fin.last m) = -∑ i : Fin m, b i := eq_neg_of_add_eq_zero_right <| by
        simp_rw [← hv_b]
        rw [← Fin.sum_univ_castSucc, hv_sum]
      rw [hlast, map_neg, map_sum]
      exact (eq_neg_of_add_eq_zero_right <| by
        rw [show ∑ i : Fin m, φ (b i) = ∑ i : Fin m, Φ i.castSucc from
            Finset.sum_congr rfl fun i _ => b.constr_basis R _ i,
          ← Fin.sum_univ_castSucc, hΦ_sum]).symm)
    (fun i => by rw [hv_b]; exact b.constr_basis R _ i)
  let z : Module.End R V ⊗[R] V := (endTensorEquivHom R V).symm φ
  have hz_sym : z ∈ endTensorSwapKer R V 1 := LinearMap.mem_ker.mpr <|
    (endTensorEquivHom R V).injective <| b.ext fun i => by
      change endTensorEquivHom R V (endTensorSwap R V z - (1 : R) • z) (b i) = 0
      rw [one_smul, map_sub, LinearMap.sub_apply, endTensorEquivHom_swap, LinearMap.comp_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.coe_toLinearMap, ← hv_b, hφ_v]
      simp only [Φ, map_sub, map_neg, map_sum, map_add, TensorProduct.comm_tmul, add_comm, sub_self]
  have hz_diff : (endTensorConj g - 1) z = endTensorSymId R V (v 0) :=
    (endTensorEquivHom R V).injective <| b.ext fun i => by
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply,
        endTensorEquivHom_conj, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.coe_toLinearMap, endTensorEquivHom_symId]
      rcases Fin.eq_zero_or_eq_succ i.castSucc with hi0 | ⟨k, hk⟩
      · have hbi : b i = v 0 := (hv_b i).symm.trans (congrArg v hi0)
        rw [show g.symm (b i) = v (Fin.last m) from
            g.injective (by rw [g.apply_symm_apply, hv_last, hbi]), hbi, hφ_v, hφ_v]
        have hfilt : Finset.univ.filter (· < Fin.last m) = Finset.univ.image Fin.castSucc :=
          Finset.ext fun j => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, h⟩ => h ▸ k.isLt⟩
        have hsucc : ∑ j : Fin m, v j.succ = -v 0 :=
          eq_neg_of_add_eq_zero_right (by rw [← Fin.sum_univ_succ, hv_sum])
        simp only [Φ, hfilt, Finset.filter_eq_empty_iff.mpr fun j _ => not_lt.mpr (Fin.zero_le j),
          Finset.sum_empty, map_sub, map_neg, map_sum, map_add, TensorProduct.map_tmul,
          LinearEquiv.coe_toLinearMap, hv_last,
          Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h), hv_cast,
          Finset.sum_add_distrib, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, hsucc,
          TensorProduct.tmul_neg, TensorProduct.neg_tmul, TensorProduct.tmul_zero,
          TensorProduct.zero_tmul]
        abel
      · have hbi : b i = v k.succ := (hv_b i).symm.trans (congrArg v hk)
        rw [show g.symm (b i) = v k.castSucc from
            g.injective (by rw [g.apply_symm_apply, hv_cast, hbi]), hbi, hφ_v, hφ_v]
        have hf2 : Finset.univ.filter (· < k.succ) =
            insert 0 ((Finset.univ.filter (· < k)).image Fin.succ) := Finset.ext fun j => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          exact Fin.cases (by simp [Fin.succ_pos])
            (fun _ => by simp [Fin.succ_ne_zero, Fin.succ_lt_succ_iff]) j
        have h0_not : (0 : Fin (m + 1)) ∉ (Finset.univ.filter (· < k)).image Fin.succ :=
          fun h => (Finset.mem_image.mp h).elim fun _ h' => Fin.succ_ne_zero _ h'.2
        simp only [Φ, hf_cast k, hf2, Finset.sum_insert h0_not, map_sub, map_neg, map_sum,
          map_add, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, hv_cast,
          Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h),
          Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
        abel
  have hcoord : b.coord ⟨0, hm⟩ (endTensorEv R V z) = -(m : R) := by
    have hsw : endTensorSwap R V z = z := sub_eq_zero.mp (by simpa [endTensorSwapKer] using hz_sym)
    rw [show endTensorEv R V z = endTensorTrId R V z by
      rw [← endTensorEv_comp_swap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsw],
      endTensorTrId_eq_sum_coord R V b z, map_sum]
    have hterm : ∀ i : Fin m, b.coord ⟨0, hm⟩ ((TensorProduct.lid R V)
        (((b.coord i).rTensor V) (endTensorEquivHom R V z (b i)))) = -1 := fun i => by
      rw [LinearEquiv.apply_symm_apply, ← hv_b, hφ_v]
      simp only [Φ, hf_cast i, hv_b, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h),
        map_sub, map_neg, map_sum, map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
      rw [Finset.sum_congr rfl fun j hj => by
        rw [Finsupp.single_eq_of_ne (ne_of_lt (Finset.mem_filter.mp hj).2).symm,
          zero_smul, map_zero, Finsupp.zero_apply, add_zero, Finsupp.single_apply],
        Finset.sum_ite_eq']
      rcases eq_or_ne i ⟨0, hm⟩ with rfl | hi0
      · simp
      · simp [Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)),
          Finsupp.single_eq_of_ne hi0.symm]
    simp [hterm]
  exact ⟨z, hz_sym, hz_diff, hcoord⟩

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

section Step5bModel

variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
  (hp2 : p ≠ 2) (g : V ≃ₗ[K] V) (e : V ≃ₗ[K] (Fin (p - 1) → K))
  (he : e.toLinearMap ∘ₗ g.toLinearMap = JordanBlock.unip K (p - 1) ∘ₗ e.toLinearMap)
include hp2 e he

private theorem isFreeNilpotent_endTensorConjSym_unip_sub_one
    (hgs : e.toLinearMap ∘ₗ (g.toLinearMap - 1) = JordanBlock.shift K (p - 1) ∘ₗ e.toLinearMap)
    (h2 : IsUnit (2 : K)) :
    IsFreeNilpotent (endTensorConjSwapKer K V 1 g - 1) p := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  let eSym2 : _ ≃ₗ[K] _ := LinearEquiv.ofLinearMap (SymmetricAlgebra.mapDeg K e.toLinearMap 2)
    (SymmetricAlgebra.mapDeg K e.symm.toLinearMap 2)
    (by rw [← SymmetricAlgebra.mapDeg_comp, show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id
      from LinearMap.ext e.apply_symm_apply, SymmetricAlgebra.mapDeg_id])
    (by rw [← SymmetricAlgebra.mapDeg_comp, show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id
      from LinearMap.ext e.symm_apply_apply, SymmetricAlgebra.mapDeg_id])
  let e1 := endTensorSwapKerEquivDualTensor K V (1 : K)
  let e2 := TensorProduct.congr (LinearEquiv.refl K (Module.Dual K V))
    ((LinearEquiv.ofEq _ _ (show ker ((TensorProduct.comm K V V).toLinearMap - (1 : K) • 1) =
      ker ((TensorProduct.comm K V V).toLinearMap - 1) by simp)).trans
      ((SymmetricAlgebra.tensorSymEquivSymTwo K V h2).trans eSym2))
  have he_tot : (e1.trans e2).toLinearMap ∘ₗ (endTensorConjSwapKer K V 1 g - 1) =
      groupTensor (g.symm.toLinearMap.dualMap - 1)
        (SymmetricAlgebra.mapDeg K (JordanBlock.unip K (p - 1)) 2 - 1) ∘ₗ
        (e1.trans e2).toLinearMap := by
    rw [← tensorMap_sub_one, intertwine_sub_one_iff]
    refine trans_intertwine (endTensorSwapKerEquivDualTensor_intertwine K V 1 g)
      (TensorProduct.ext' fun α t => ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e2, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.map_tmul, LinearEquiv.trans_apply]
    have hnat := LinearMap.congr_fun
      (SymmetricAlgebra.tensorSymEquivSymTwo_natural (R := K) h2 g.toLinearMap)
      ⟨t.1, mem_ker.mpr (by have ht := mem_ker.mp t.2; simpa [one_smul] using ht)⟩
    have he2 : eSym2.toLinearMap ∘ₗ SymmetricAlgebra.mapDeg K g.toLinearMap 2 =
        SymmetricAlgebra.mapDeg K (JordanBlock.unip K (p - 1)) 2 ∘ₗ eSym2.toLinearMap := by
      simpa [eSym2, ← SymmetricAlgebra.mapDeg_comp] using
        congrArg (SymmetricAlgebra.mapDeg K · 2) he
    exact congrArg (_ ⊗ₜ[K] ·) ((congrArg eSym2 hnat).trans (LinearMap.congr_fun he2 _))
  have hdual_pow : (g.symm.toLinearMap.dualMap - 1) ^ p = 0 := by
    have hsp : (g.symm.toLinearMap - 1) ^ p = 0 := symm_sub_one_pow_eq_zero g <|
      pow_eq_zero_of_equiv e.symm (symm_comp_eq_comp_symm hgs)
        (JordanBlock.shift_pow_eq_zero_of_le K (Nat.sub_le p 1))
    have hdp : g.symm.toLinearMap.dualMap - 1 = (g.symm.toLinearMap - 1).dualMap :=
      LinearMap.ext fun _ => LinearMap.ext fun _ => by simp
    rw [hdp, LinearMap.dualMap_pow, hsp]
    exact LinearMap.ext fun _ => LinearMap.ext fun _ => by simp
  have hsym2 := Core.isFreeNilpotent_symJordan_of_lt_add (R := K) hp (CharP.cast_eq_zero K p)
    (N := 1) (w := p - 1) (k := 2) le_rfl (by simp) (by omega) (by simp; omega)
  rw [pow_one] at hsym2
  exact (isFreeNilpotent_iff_of_equiv (e1.trans e2) he_tot).mpr
    (hsym2.groupTensor_right hp.one_le
      (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)) hdual_pow)

private theorem isFreeNilpotent_endTensorConjKerEvAlt_unip_sub_one
    (hgs : e.toLinearMap ∘ₗ (g.toLinearMap - 1) = JordanBlock.shift K (p - 1) ∘ₗ e.toLinearMap)
    (h2 : IsUnit (2 : K)) (htr : LinearMap.trace K V LinearMap.id = -1) :
    IsFreeNilpotent (endTensorConjKerEvSwapKer K V (-1) g - 1) p := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have hu : IsUnit (1 - LinearMap.trace K V LinearMap.id) := by
    rwa [htr, sub_neg_eq_add, one_add_one_eq_two]
  let eB : V ≃ₗ[K] Module.Dual K V := e.trans ((LinearEquiv.ofBijective
    (JordanBlock.bilinForm K (p - 1)) (JordanBlock.bilinForm_bijective K _)).trans e.dualMap)
  have heB_symm : eB.toLinearMap ∘ₗ g.symm.toLinearMap =
      g.symm.toLinearMap.dualMap ∘ₗ eB.toLinearMap := ext fun u => ext fun v => by
    have hge : ∀ x, e (g x) = e x + JordanBlock.shift K (p - 1) (e x) := fun x => by
      simpa [JordanBlock.unip] using LinearMap.congr_fun he x
    have hself : eB (g (g.symm u)) (g.symm v) = eB (g.symm u) (g (g.symm v)) := by
      simp only [eB, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
        LinearEquiv.dualMap_apply, hge, map_add, LinearMap.add_apply]
      exact congrArg (_ + ·) (JordanBlock.bilinForm_isSelfAdjoint_shift K (p - 1) _ _)
    simpa [LinearMap.comp_apply, LinearMap.dualMap_apply] using hself.symm
  let eAmb := (TensorProduct.congr (dualTensorHomEquiv K V V).symm (.refl K V)).trans
    (TensorProduct.congr (TensorProduct.congr eB.symm (.refl K V)) (.refl K V))
  have heAmb : eAmb.toLinearMap ∘ₗ (endTensorConj g - 1) =
      groupTensor (groupTensor (g.symm.toLinearMap - 1) (g.toLinearMap - 1))
        (g.toLinearMap - 1) ∘ₗ eAmb.toLinearMap := by
    rw [← tensorMap_sub_one, ← tensorMap_sub_one, intertwine_sub_one_iff]
    refine endTensor_ext_smulRight K V fun α w v => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eAmb, LinearEquiv.trans_apply,
      endTensorConj, TensorProduct.map_tmul]
    rw [show g.conj (α.smulRight w) = dualTensorHomEquiv K V V (g.symm.toLinearMap.dualMap α ⊗ₜ g w)
        from LinearMap.ext fun u => by simp [LinearEquiv.conj_apply],
      show α.smulRight w = dualTensorHomEquiv K V V (α ⊗ₜ[K] w) from LinearMap.ext fun _ => rfl]
    simp only [TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply,
      TensorProduct.map_tmul]
    exact congrArg (· ⊗ₜ[K] g w ⊗ₜ[K] g v) (LinearMap.congr_fun (symm_comp_eq_comp_symm heB_symm) α)
  have hgp : (g.toLinearMap - 1) ^ (p - 1) = 0 :=
    pow_eq_zero_of_equiv e.symm (symm_comp_eq_comp_symm hgs) (JordanBlock.shift_pow_self K _)
  have hNS : IsNilpotent (g.toLinearMap - 1) := ⟨p - 1, hgp⟩
  have hNS₀ : IsNilpotent (JordanBlock.shift K (p - 1)) := ⟨p - 1, JordanBlock.shift_pow_self K _⟩
  have hpow_g : (g.toLinearMap - 1) ^ p = 0 := pow_eq_zero_of_le (Nat.sub_le p 1) hgp
  have hpow_inner : (groupTensor (g.symm.toLinearMap - 1) (g.toLinearMap - 1)) ^ p = 0 := by
    rw [groupTensor_pow_of_choose_eq_zero hp.one_le (fun _ =>
          choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)),
      symm_sub_one_pow_eq_zero g hpow_g, hpow_g, groupTensor_zero_zero]
  have hSameAmb : SameModIp p (endTensorConj g - 1) (g.toLinearMap - 1) :=
    (SameModIp.of_equiv eAmb heAmb).trans <|
      (SameModIp.groupTensor_congr ⟨p, hpow_inner⟩ ⟨1, JordanBlock.shift_pow_self K 1⟩ hNS hNS
        ((SameModIp.groupTensor_congr ⟨p - 1, symm_sub_one_pow_eq_zero g hgp⟩ hNS₀ hNS hNS₀
          ((SameModIp.symm_sub_one p g).trans (SameModIp.of_equiv e hgs))
          (SameModIp.of_equiv e hgs)).trans fun c hc => by
            rw [← blockCount_lieTensor_eq_groupTensor hNS₀ hNS₀.isUnit_one_add c]
            have hsub := sameModIp_lieTensor_shift_sub_one (K := K) (p := p) (N := 1) (c := p - 1)
              le_rfl (by omega) (by simp; omega) c hc
            rw [pow_one, Nat.sub_sub_self hp.one_le] at hsub
            exact hsub) (.refl p _)).trans fun c _ => by
          rw [← blockCount_lieTensor_eq_groupTensor ⟨1, JordanBlock.shift_pow_self K 1⟩
            hNS.isUnit_one_add c, blockCount_lieTensor_shift_one]
  let eSplit := (involutionSplitEquiv (endTensorSwap K V).toLinearMap (endTensorSwap_swap K V) h2)
    |>.trans ((LinearEquiv.ofEq _ _ (by simp [endTensorSwapKer] :
        ker ((endTensorSwap K V).toLinearMap - 1) = endTensorSwapKer K V 1)).prodCongr
      ((LinearEquiv.ofEq _ _ (by simp [endTensorSwapKer, sub_eq_add_neg] :
          ker ((endTensorSwap K V).toLinearMap + 1) = endTensorSwapKer K V (-1))).trans
        (endTensorAltSplitEquiv K V hu)))
  have heSplit : eSplit.toLinearMap ∘ₗ (endTensorConj g - 1) =
      ((endTensorConjSwapKer K V 1 g - 1).prodMap
        ((endTensorConjKerEvSwapKer K V (-1) g - 1).prodMap (g.toLinearMap - 1))) ∘ₗ
        eSplit.toLinearMap := by
    rw [show (endTensorConjSwapKer K V 1 g - 1).prodMap
        ((endTensorConjKerEvSwapKer K V (-1) g - 1).prodMap (g.toLinearMap - 1)) =
        (endTensorConjSwapKer K V 1 g).prodMap
          ((endTensorConjKerEvSwapKer K V (-1) g).prodMap g.toLinearMap) - 1 from
        by ext <;> rfl, intertwine_sub_one_iff]
    refine trans_intertwine (involutionSplitEquiv_natural
      (τM := (endTensorSwap K V).toLinearMap) (endTensorSwap_swap K V)
      (τN := (endTensorSwap K V).toLinearMap) (endTensorSwap_swap K V) h2
      (f := endTensorConj g) (ext (endTensorConj_swap K V g)))
      (ext fun ⟨_, y⟩ => Prod.ext (Subtype.ext rfl) <|
        LinearMap.congr_fun (endTensorAltSplitEquiv_intertwine K V hu g)
          ⟨y.1, mem_ker.mpr (by rw [neg_one_smul, sub_neg_eq_add]; exact mem_ker.mp y.2)⟩)
  have hpow_alt : (endTensorConjKerEvSwapKer K V (-1) g - 1) ^ p = 0 :=
    LinearMap.ext fun y => congrArg Prod.fst <| congrArg Prod.snd <| by
      simpa only [prodMap_pow] using LinearMap.congr_fun (pow_eq_zero_of_equiv eSplit heSplit <|
        pow_eq_zero_of_equiv eAmb.symm (symm_comp_eq_comp_symm heAmb) <| by
          rw [groupTensor_pow_of_choose_eq_zero hp.one_le (fun _ =>
                choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)),
            hpow_inner, hpow_g, groupTensor_zero_zero]) (0, y, 0)
  refine isFreeNilpotent_of_blockCount_eq_zero hpow_alt fun k hk => ?_
  have hEq := (hSameAmb (k + 1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm.trans
    (blockCount_eq_of_equiv eSplit heSplit (k + 1))
  rw [blockCount_prodMap, blockCount_prodMap] at hEq
  omega

private theorem not_range_symId_le_range_kerEvSym_sub_one
    (hgs : e.toLinearMap ∘ₗ (g.toLinearMap - 1) = JordanBlock.shift K (p - 1) ∘ₗ e.toLinearMap)
    (hfree : IsFreeNilpotent (endTensorConjSwapKer K V 1 g - 1) p) :
    ∃ v₀ : V, ∀ y : ↥(LinearMap.ker (endTensorEvSwapKer K V 1)),
      (endTensorConj g - 1) y.1.1 ≠ endTensorSymId K V v₀ := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have : NeZero p := ⟨hp.ne_zero⟩
  have hch : ∀ k, 0 < k → k < p → (p.choose k : K) = 0 := fun _ =>
    choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)
  let eReg : (Fin p → K) ≃ₗ[K] (ZMod p → K) := regularShiftEquivJordanBlock K p hch
  let π : (ZMod p → K) →ₗ[K] V :=
    e.symm.toLinearMap ∘ₗ JordanBlock.proj K (Nat.sub_le p 1) ∘ₗ eReg.symm.toLinearMap
  let v : Fin (p - 1 + 1) → V := fun i => π (Pi.single (i.1 : ZMod p) 1)
  have hv_g : ∀ a : ZMod p, g (π (Pi.single a 1)) = π (Pi.single (a + 1) 1) := fun a => by
    have h1 : JordanBlock.unip K p (eReg.symm (Pi.single a 1)) = eReg.symm (Pi.single (a + 1) 1) :=
      by simpa [regularShift_single] using (LinearMap.congr_fun
        (symm_comp_eq_comp_symm (regularShiftEquivJordanBlock_intertwine_unip K p hch))
        (Pi.single a 1)).symm
    have h2 := LinearMap.congr_fun (JordanBlock.unipShortExact K (Nat.sub_le p 1)).intertwine_q
      (eReg.symm (Pi.single a 1))
    have h3 := LinearMap.congr_fun (symm_comp_eq_comp_symm he)
      (JordanBlock.proj K (Nat.sub_le p 1) (eReg.symm (Pi.single a 1)))
    simpa [π, JordanBlock.unipShortExact, h1] using h3.symm.trans (congrArg e.symm h2.symm)
  have hv_sum : ∑ i : Fin (p - 1 + 1), v i = 0 := by
    have hsum_zmod : ∑ a : ZMod p, π (Pi.single a 1) = 0 := by
      rw [← map_sum, show ∑ a : ZMod p, Pi.single a (1 : K) = fun _ => 1 from
        funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]]
      have hker_sh : JordanBlock.shift K p (eReg.symm (fun _ => 1)) = 0 := by
        simpa [show (regularShift K p - 1) (fun _ : ZMod p => (1 : K)) = 0 from
          funext fun _ => by simp [LinearMap.sub_apply, regularShift_apply]] using
          (LinearMap.congr_fun (symm_comp_eq_comp_symm
            (regularShiftEquivJordanBlock_intertwine_shift K p hch)) (fun _ => 1)).symm
      have hproj0 : JordanBlock.proj K (Nat.sub_le p 1) (eReg.symm (fun _ => 1)) = 0 := by
        ext i
        have hi := congrFun hker_sh ⟨i.1 + 1, by omega⟩
        rw [JordanBlock.shift_apply] at hi
        exact hi
      simp [π, hproj0]
    exact (Fintype.sum_equiv
      (Equiv.ofBijective (fun a : ZMod p => (⟨a.val, by have := a.val_lt; omega⟩ : Fin (p - 1 + 1)))
        ⟨fun _ _ h => ZMod.val_injective p (congrArg Fin.val h),
         fun i => ⟨(i.1 : ZMod p), Fin.ext (ZMod.val_natCast_of_lt (by omega))⟩⟩)
      (fun a => π (Pi.single a 1)) v (fun a =>
        congrArg (fun x => π (Pi.single x 1)) (ZMod.natCast_zmod_val a).symm)).symm.trans hsum_zmod
  let L : (Fin (p - 1) → K) →ₗ[K] V :=
    (Pi.basisFun K (Fin (p - 1))).constr K fun i => v i.castSucc
  have hv_mem : ∀ i : Fin (p - 1), v i.castSucc ∈ range L := fun i => ⟨Pi.single i 1, by simp [L]⟩
  have hL_surj : Function.Surjective L := fun w => by
    change w ∈ LinearMap.range L
    obtain ⟨x, rfl⟩ : ∃ x, π x = w := ⟨eReg (JordanBlock.«section» K (Nat.sub_le p 1) (e w)), by
      simpa [π] using congrArg e.symm
        (LinearMap.congr_fun (JordanBlock.proj_comp_section K (Nat.sub_le p 1)) (e w))⟩
    rw [show x = ∑ a : ZMod p, x a • Pi.single a 1 from funext fun _ => by
      simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [show π (Pi.single a 1) = v ⟨a.val, by have := a.val_lt; omega⟩ by simp [v]]
    refine Fin.lastCases ?_ hv_mem (⟨a.val, by have := a.val_lt; omega⟩ : Fin (p - 1 + 1))
    rw [show v (Fin.last (p - 1)) = -∑ i : Fin (p - 1), v i.castSucc from
      eq_neg_of_add_eq_zero_right (by rw [← Fin.sum_univ_castSucc, hv_sum])]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => hv_mem i)
  have hL_inj : Function.Injective L := ker_eq_bot.mp <| Submodule.finrank_eq_zero.mp <| by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, e.finrank_eq, Module.finrank_fin_fun] at h1
    omega
  let b : Module.Basis (Fin (p - 1)) K V :=
    (Pi.basisFun K (Fin (p - 1))).map (LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩)
  obtain ⟨z, hz_sym, hz_diff, hcoord⟩ := exists_endTensorSym_cyclic_witness (by omega : 1 ≤ p - 1)
    g b v (fun i => ((Pi.basisFun K (Fin (p - 1))).constr_basis K (fun j => v j.castSucc) i).symm)
    hv_sum (fun i => by simpa [v] using hv_g (i.1 : ZMod p)) <| by
      simpa [v, show ((p - 1 : ℕ) : ZMod p) + 1 = 0 by
        rw [← (Nat.cast_one : ((1 : ℕ) : ZMod p) = 1), ← Nat.cast_add,
          Nat.sub_add_cancel hp.one_le, ZMod.natCast_self]] using hv_g ((p - 1 : ℕ) : ZMod p)
  have hev_nz : endTensorEv K V z ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hcoord
    exact zero_ne_one (hcoord.trans <| neg_eq_iff_add_eq_zero.mpr <| by
      rw [← (Nat.cast_one : ((1 : ℕ) : K) = 1), ← Nat.cast_add, Nat.sub_add_cancel hp.one_le,
        CharP.cast_eq_zero])
  refine ⟨v 0, fun y hy => ?_⟩
  have hker_mem : (⟨z, hz_sym⟩ : ↥(endTensorSwapKer K V 1)) - y.1 ∈
      LinearMap.ker ((endTensorConjSwapKer K V 1 g - 1) ^ 1) := by
    rw [pow_one, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (Subtype.ext (hz_diff.trans hy.symm))
  obtain ⟨w, hw⟩ := (hfree 1 hp.one_le) ▸ hker_mem
  have hev_pow := LinearMap.congr_fun
    (comp_pow_eq_pow_comp (Core.endTensorEvSymShortExact K V g).intertwine_q (p - 1)) w
  change endTensorEvSwapKer K V 1 (((endTensorConjSwapKer K V 1 g - 1) ^ (p - 1)) w) =
    ((g.toLinearMap - 1) ^ (p - 1)) (endTensorEvSwapKer K V 1 w) at hev_pow
  rw [hw, map_sub, LinearMap.mem_ker.mp y.2, sub_zero,
    pow_eq_zero_of_equiv e.symm (symm_comp_eq_comp_symm hgs) (JordanBlock.shift_pow_self K _),
    LinearMap.zero_apply] at hev_pow
  exact hev_nz hev_pow

/-- **Theorem 8 Step 5b (Model-Independent):** for any finite-dimensional `V` over `[Field K]`
with `CharP K p`, odd prime `p ≠ 2`, and `e : V ≃ₗ[K] (Fin (p - 1) → K)` intertwining `g` with
`JordanBlock.unip K (p - 1)`, `Core.exteriorHSlMap K g - 1` is `SameModIp p` to `J_2`. -/
theorem sameModIp_exteriorHSlMap_unip_sub_one :
    SameModIp p (Core.exteriorHSlMap K g - 1) (JordanBlock.shift K 2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp3, _⟩ := DistSl2.odd_prime_bounds hp2
  have h2 : IsUnit (2 : K) := Ring.isUnit_natCast_of_not_dvd (R := K) (p := p) (n := 2)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hdimV : Module.finrank K V = p - 1 := e.finrank_eq.trans (Module.finrank_fin_fun _)
  have htr : LinearMap.trace K V LinearMap.id = -1 := by
    rw [LinearMap.trace_id, hdimV]
    exact eq_neg_of_add_eq_zero_left <| by
      rw [← (Nat.cast_one : ((1 : ℕ) : K) = 1), ← Nat.cast_add, Nat.sub_add_cancel hp.one_le,
        CharP.cast_eq_zero]
  have hgs : e.toLinearMap ∘ₗ (g.toLinearMap - 1) =
      JordanBlock.shift K (p - 1) ∘ₗ e.toLinearMap := by
    rw [LinearMap.comp_sub, Module.End.one_eq_id, LinearMap.comp_id, he, JordanBlock.unip,
      LinearMap.add_comp, Module.End.one_eq_id, LinearMap.id_comp, add_sub_cancel_left]
  have hfreeSym := isFreeNilpotent_endTensorConjSym_unip_sub_one (K := K) hp2 g e he hgs h2
  have hfreeAlt := isFreeNilpotent_endTensorConjKerEvAlt_unip_sub_one (K := K) hp2 g e he hgs h2 htr
  let S₁ := Core.endTensorEvSymShortExact K V g
  let S₂ := Core.exteriorHSlSymShortExact K V (by omega) htr g
  have hnf_ker : nonFreeCount K (endTensorConjKerEvSwapKer K V 1 g - 1) p = 1 := by
    rw [← S₁.nonFreeCount_eq_of_isFreeNilpotent hfreeSym, nonFreeCount_eq_of_equiv e hgs,
      nonFreeCount_shift]
    simp [show 1 ≤ p - 1 ∧ p - 1 < p by omega]
  have hpow_ker : (endTensorConjKerEvSwapKer K V 1 g - 1) ^ p = 0 := LinearMap.ext fun x =>
    Subtype.ext <| by simpa [S₁, Core.endTensorEvSymShortExact, hfreeSym.pow_eq_zero] using
      LinearMap.congr_fun (comp_pow_eq_pow_comp S₁.intertwine_i p) x
  have hker_dim : Module.finrank K ↥(LinearMap.ker (g.toLinearMap - 1)) ≤ 1 := by
    have hnf := nonFreeCount_add_finrank_range_pow_sub_one (R := K) (JordanBlock.shift K (p - 1))
      (JordanBlock.shift_pow_eq_zero_of_le K (Nat.sub_le p 1))
      (Module.rank_lt_aleph0 K (Fin (p - 1) → K))
    simp only [nonFreeCount_shift, show 1 ≤ p - 1 ∧ p - 1 < p by omega, and_self, ↓reduceIte] at hnf
    rw [JordanBlock.shift_pow_self K (p - 1), LinearMap.range_zero, finrank_bot, add_zero] at hnf
    exact (kerEquiv e hgs).finrank_eq.le.trans hnf.symm.le
  have hnle : ¬ LinearMap.range S₂.i ≤ LinearMap.range (endTensorConjKerEvSwapKer K V 1 g - 1) := by
    obtain ⟨v, hv⟩ := not_range_symId_le_range_kerEvSym_sub_one (K := K) hp2 g e he hgs hfreeSym
    exact fun hle => (hle ⟨v, rfl⟩).elim fun y hy => hv y (congrArg (fun a => a.1.1) hy)
  have hnf_H : nonFreeCount K (Core.exteriorHSlSymMap K g - 1) p ≤ 1 :=
    (S₂.nonFreeCount_quot_le hpow_ker hker_dim hnle).trans hnf_ker.le
  have hH_mod : Module.finrank K (Core.exteriorHSlSym K V) % p = 2 := by
    have hE_mod : Module.finrank K ↥(endTensorSwapKer K V 1) % p = 0 := by
      rw [finrank_mod_eq_sum_bottomLayer _ hfreeSym.pow_eq_zero (Module.rank_lt_aleph0 K _),
        Finset.sum_eq_zero fun k hk => by
          have := ((isFreeNilpotent_iff_subsingleton_bottomLayer _ p).mp hfreeSym).2 k
            (Finset.mem_range.mp hk)
          rw [Module.finrank_zero_of_subsingleton, mul_zero], Nat.zero_mod]
    have h1 := LinearMap.finrank_range_add_finrank_ker (endTensorEvSwapKer K V 1)
    have h2' := LinearMap.finrank_range_add_finrank_ker S₂.q
    rw [LinearMap.range_eq_top.mpr (endTensorEvSym_surjective K V), finrank_top] at h1
    rw [LinearMap.range_eq_top.mpr S₂.surjective_q, finrank_top,
      LinearMap.exact_iff.mp S₂.exact, LinearMap.finrank_range_of_inj S₂.injective_i] at h2'
    rw [← Nat.add_mul_mod_self_right _ 2 p,
      show Module.finrank K (Core.exteriorHSlSym K V) + 2 * p =
        Module.finrank K ↥(endTensorSwapKer K V 1) + 2 by omega,
      Nat.add_mod, hE_mod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hpow_H : (Core.exteriorHSlSymMap K g - 1) ^ p = 0 :=
    pow_eq_zero_of_surjective S₂.intertwine_q S₂.surjective_q hpow_ker
  have hSameSym : SameModIp p (Core.exteriorHSlSymMap K g - 1) (JordanBlock.shift K 2) :=
    SameModIp.of_bottomLayerEquiv dvd_rfl hpow_H
      (JordanBlock.shift_pow_eq_zero_of_le K (by omega)) fun j hj _ =>
      bottomLayerEquivShiftOfNonFreeCountLeOne _ hpow_H hnf_H hH_mod hj
  have hsplit_inter : (Core.exteriorHSlSplitEquiv K V h2).toLinearMap ∘ₗ
        (Core.exteriorHSlMap K g - 1) = ((Core.exteriorHSlSymMap K g - 1).prodMap
        (endTensorConjKerEvSwapKer K V (-1) g - 1)) ∘ₗ
        (Core.exteriorHSlSplitEquiv K V h2).toLinearMap := by
    rw [show (Core.exteriorHSlSymMap K g - 1).prodMap (endTensorConjKerEvSwapKer K V (-1) g - 1) =
        (Core.exteriorHSlSymMap K g).prodMap (endTensorConjKerEvSwapKer K V (-1) g) - 1 from
        by ext ⟨_, _⟩ <;> rfl, intertwine_sub_one_iff]
    exact Core.exteriorHSlSplitEquiv_intertwine K h2 g
  refine (SameModIp.of_equiv (Core.exteriorHSlSplitEquiv K V h2) hsplit_inter).trans fun c hc => ?_
  simp [blockCount_prodMap, hSameSym c hc, blockCount_eq_zero_of_isFreeNilpotent hfreeAlt hc]

end Step5bModel

/-- Unified `c = 2` layer parity of `exteriorF K (J_m ⊗ J_2) p` for all odd primes `p ≠ 2` and
all `m ≤ p - 1`, subsuming both `m < p - 1` (`Subsingleton ⋀^(p-1) J_m`) and the extremal case
`m = p - 1` (Theorem 8 Step 5b). -/
theorem hasLayerParity_exteriorF_tensor_two_of_le_sub_one
    {m : ℕ} (hp2 : p ≠ 2) (hm : m ≤ p - 1) :
    Core.ExteriorFJordanLayerParity p 2 p (JordanBlock.unip K m) (m + 1) := by
  obtain ⟨_, hodd⟩ := DistSl2.odd_prime_bounds hp2
  rcases lt_or_eq_of_le hm with hlt | rfl
  · have : Subsingleton ↥(⋀[K]^(p - 1) (Fin m → K)) :=
      exteriorPower.subsingleton_of_finrank_lt (by rw [Module.finrank_fin_fun]; omega)
    exact Core.hasLayerParity_exteriorF_tensor_two_of_subsingleton (K := K) (p := p)
      (V := Fin m → K) (D := JordanBlock.shift K m) hp2 ⟨m, JordanBlock.shift_pow_self K m⟩
      (HasParity.shift fun _ => rfl)
  · let hU : IsUnit (JordanBlock.unip K (p - 1)) :=
      IsNilpotent.isUnit_one_add ⟨p - 1, JordanBlock.shift_pow_self K _⟩
    let g₀ : (Fin (p - 1) → K) ≃ₗ[K] (Fin (p - 1) → K) :=
      LinearEquiv.ofLinearMap hU.unit.val hU.unit.inv hU.unit.mul_inv hU.unit.inv_mul
    refine (Core.hasLayerParity_exteriorF_tensor_two_of_finrank_sub_one_iff (K := K) (p := p)
      (V := Fin (p - 1) → K) (D := JordanBlock.shift K (p - 1)) hp2 (Module.finrank_fin_fun _)
      ⟨p - 1, JordanBlock.shift_pow_self K _⟩ (HasParity.shift fun _ => rfl) g₀ hU.unit_spec).mpr ?_
    exact (HasParity.shift (R := K) (p := p) (d := 2) (ε := p - 1) fun _ => by omega).of_sameModIp
      (sameModIp_exteriorHSlMap_unip_sub_one hp2 g₀ (.refl K _)
        ((LinearMap.id_comp _).trans (hU.unit_spec.trans (LinearMap.comp_id _).symm))).symm

end Theory.ExteriorPower
