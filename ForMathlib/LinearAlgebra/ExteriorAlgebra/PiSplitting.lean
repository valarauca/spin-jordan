/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.TensorInd
import ForMathlib.LinearAlgebra.ExteriorAlgebra.Comul
import ForMathlib.RingTheory.GradedAlgebra.PiSplitting

/-!
# Heterogeneous Finite-Product Splitting for `ExteriorAlgebra` and Exterior-Power `cyclicInd` Bridge

Over an arbitrary `[CommRing R]`:
* `ExteriorAlgebra.piLinearEquiv R F` and `piLinearEquiv_symm_tprod`: heterogeneous exponential
  splitting `⋀(∀ i : Fin n, F i) ≃ₗ[R] ⨂[R] i : Fin n, ⋀(F i)`.
* `ExteriorAlgebra.piHomogeneousEquiv R F a` and `piHomogeneousEquiv_naturality`: degree-`a`
  graded direct-sum splitting `⋀^a(∀ i : Fin n, F i) ≃ₗ[R] ⨁_{∑ α = a} ⨂_i ⋀^{α i}(F i)`.
* `Module.End.exteriorPower_cyclicInd_twistedPerm_intertwine`: Koszul-signed `twistedPerm`
  intertwining of `exteriorPower.map a (cyclicInd n g)` for all `1 ≤ n`.
* `Module.End.exteriorPower_cyclicInd_subsingleton_bottomLayer` and
  `Module.End.exteriorPower_cyclicInd_bottomLayerEquiv`: ring-level prime-power `BottomLayer`
  vanishing and `tenOp` bridge for all primes `p` (including `p = 2`) and all `r : ℕ` over
  arbitrary `[CommRing R]` with `(p : R) = 0` and `IsUnit g`.
-/

open LinearMap
open scoped DirectSum TensorProduct

namespace ExteriorAlgebra

section PiSplitting

variable (R : Type*) [CommRing R]

/-- Linear equivalence `⋀M ≃ₗ[R] ⋀N` induced by a linear equivalence `M ≃ₗ[R] N`. -/
noncomputable def mapLinearEquiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    ExteriorAlgebra R M ≃ₗ[R] ExteriorAlgebra R N :=
  LinearEquiv.ofLinearMap (map e.toLinearMap).toLinearMap (map e.symm.toLinearMap).toLinearMap
    (LinearMap.ext fun x => by
      change ((map e.toLinearMap).comp (map e.symm.toLinearMap)) x = x
      rw [map_comp_map, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, map_id]
      rfl)
    (LinearMap.ext fun x => by
      change ((map e.symm.toLinearMap).comp (map e.toLinearMap)) x = x
      rw [map_comp_map, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, map_id]
      rfl)

/-- A product of `k` homogeneous elements of degrees `deg j` lies in `⋀^(∑ j, deg j) M`. -/
theorem list_ofFn_prod_mem_exteriorPower {M : Type*} [AddCommGroup M] [Module R M] :
    ∀ {k : ℕ} (f : Fin k → ExteriorAlgebra R M) (deg : Fin k → ℕ),
      (∀ j, f j ∈ ⋀[R]^(deg j) M) → (List.ofFn f).prod ∈ ⋀[R]^(∑ j, deg j) M
  | 0, _, _, _ => by simp
  | k + 1, f, deg, hf => by
    rw [List.ofFn_succ', List.prod_concat, Fin.sum_univ_castSucc]
    exact SetLike.mul_mem_graded
      (list_ofFn_prod_mem_exteriorPower (fun j => f j.castSucc) (fun j => deg j.castSucc)
        fun j => hf j.castSucc)
      (hf (Fin.last k))

/-- Dependent splitting `(∀ i : Fin (n + 1), F i) ≃ₗ[R] (∀ i : Fin n, F i.castSucc) × F (last)`. -/
private def piSuccLinearEquiv {n : ℕ} (F : Fin (n + 1) → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    (∀ i : Fin (n + 1), F i) ≃ₗ[R] (∀ i : Fin n, F i.castSucc) × F (Fin.last n) where
  toFun v := (fun i => v i.castSucc, v (Fin.last n))
  invFun p := Fin.lastCases p.2 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext <| Fin.lastCases (by simp) (fun _ => by simp)
  right_inv _ := Prod.ext (funext fun _ => by simp) (by simp)

/-- Base equivalence `⋀(∀ i : Fin 0, F i) ≃ₗ[R] R`. -/
private noncomputable def piZeroLinearEquiv (F : Fin 0 → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] :
    ExteriorAlgebra R (∀ i : Fin 0, F i) ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap
    (lift R ⟨(0 : (∀ i : Fin 0, F i) →ₗ[R] R), fun _ => by simp⟩).toLinearMap
    (Algebra.linearMap R (ExteriorAlgebra R (∀ i : Fin 0, F i)))
    (LinearMap.ext fun r => by
      change lift R ⟨(0 : (∀ i : Fin 0, F i) →ₗ[R] R), _⟩
        (algebraMap R (ExteriorAlgebra R (∀ i : Fin 0, F i)) r) = r
      simp)
    (LinearMap.ext fun x => by
      have h : (Algebra.ofId R (ExteriorAlgebra R (∀ i : Fin 0, F i))).comp
          (lift R ⟨(0 : (∀ i : Fin 0, F i) →ₗ[R] R), fun _ => by simp⟩) = AlgHom.id R _ :=
        hom_ext <| LinearMap.ext fun v => by
          rw [Subsingleton.elim v 0]
          simp
      exact AlgHom.congr_fun h x)

/-- Heterogeneous finite-product exponential splitting
`⋀(∀ i : Fin n, F i) ≃ₗ[R] ⨂[R] i : Fin n, ⋀(F i)`. -/
noncomputable def piLinearEquiv : ∀ {n : ℕ} (F : Fin n → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)],
    ExteriorAlgebra R (∀ i : Fin n, F i) ≃ₗ[R] ⨂[R] i : Fin n, ExteriorAlgebra R (F i)
  | 0, F, _, _ => (piZeroLinearEquiv R F).trans (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | n + 1, F, _, _ =>
    let eOpt : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun | none => Fin.last n | some i => i.castSucc
        invFun := Fin.lastCases none some
        left_inv := fun o => by cases o <;> simp
        right_inv := Fin.lastCases (by simp) (fun _ => by simp) }
    (mapLinearEquiv R (piSuccLinearEquiv R F)).trans <|
      (prodLinearEquiv R (∀ i : Fin n, F i.castSucc) (F (Fin.last n))).trans <|
        (TensorProduct.congr (piLinearEquiv fun i : Fin n => F i.castSucc)
          (LinearEquiv.refl R _)).trans <|
          (PiTensorProduct.optionEquiv R
              (fun o => ExteriorAlgebra R (F (eOpt o)))).symm.trans
            (PiTensorProduct.reindex R
              (fun i : Fin (n + 1) => ExteriorAlgebra R (F i)) eOpt.symm).symm

end PiSplitting

theorem piLinearEquiv_symm_tprod {R : Type*} [CommRing R] : ∀ {n : ℕ} {F : Fin n → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] (x : ∀ i : Fin n, ExteriorAlgebra R (F i)),
    (piLinearEquiv R F).symm (PiTensorProduct.tprod R x) =
      (List.ofFn fun i : Fin n => map (LinearMap.single R F i) (x i)).prod
  | 0, F, _, _, _ => by
    simp only [piLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, PiTensorProduct.isEmptyEquiv_apply_tprod, List.ofFn_zero,
      List.prod_nil, piZeroLinearEquiv]
    exact map_one (algebraMap R (ExteriorAlgebra R (∀ i : Fin 0, F i)))
  | n + 1, F, _, _, x => by
    have hstep : (piLinearEquiv R F).symm (PiTensorProduct.tprod R x) =
        map (piSuccLinearEquiv R F).symm.toLinearMap
          (map (LinearMap.inl R _ _)
              ((piLinearEquiv R fun i : Fin n => F i.castSucc).symm
                (PiTensorProduct.tprod R fun i : Fin n => x i.castSucc)) *
            map (LinearMap.inr R _ _) (x (Fin.last n))) := by
      rw [LinearEquiv.symm_apply_eq, piLinearEquiv]
      dsimp only [LinearEquiv.trans_apply]
      rw [show mapLinearEquiv R (piSuccLinearEquiv R F)
            (map (piSuccLinearEquiv R F).symm.toLinearMap _) = _ from
          (mapLinearEquiv R (piSuccLinearEquiv R F)).apply_symm_apply _,
        ← prodLinearEquiv_symm_tmul, LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul,
        LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply, LinearEquiv.eq_symm_apply,
        LinearEquiv.eq_symm_apply, PiTensorProduct.reindex_tprod, PiTensorProduct.optionEquiv_tprod]
      rfl
    rw [hstep, piLinearEquiv_symm_tprod (F := fun i : Fin n => F i.castSucc), map_mul,
      map_list_prod, map_list_prod, List.map_map, List.map_ofFn, List.ofFn_succ', List.prod_concat]
    congr 1
    · refine congrArg List.prod (congrArg List.ofFn (funext fun i : Fin n => ?_))
      change ((map (piSuccLinearEquiv R F).symm.toLinearMap).comp
        ((map (LinearMap.inl R _ _)).comp
          (map (LinearMap.single R (fun j : Fin n => F j.castSucc) i)))) (x i.castSucc) = _
      rw [map_comp_map, map_comp_map]
      refine congrArg (fun f => map f (x i.castSucc)) <|
        LinearMap.ext fun v => funext <| Fin.lastCases
          (by simp [piSuccLinearEquiv, (Fin.castSucc_ne_last i).symm]) fun j => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inl_apply,
        LinearMap.single_apply, piSuccLinearEquiv, LinearEquiv.coe_symm_mk,
        Fin.lastCases_castSucc]
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [hji]
    · change ((map (piSuccLinearEquiv R F).symm.toLinearMap).comp
        (map (LinearMap.inr R _ _))) (x (Fin.last n)) = _
      rw [map_comp_map]
      refine congrArg (fun f => map f (x (Fin.last n))) <|
        LinearMap.ext fun v => funext <| Fin.lastCases (by simp [piSuccLinearEquiv])
          fun _ => by simp [piSuccLinearEquiv, Fin.castSucc_ne_last]

/-- `DirectSum.Decomposition` instance for indexed families of exterior algebras. -/
local instance instDecompExteriorPower {R : Type*} [CommRing R] {n : ℕ} {M : Fin n → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    ∀ i : Fin n, DirectSum.Decomposition (fun d => ⋀[R]^d (M i)) :=
  fun i => (inferInstance : GradedAlgebra (fun d => ⋀[R]^d (M i))).toDecomposition

section Homogeneous

variable (R : Type*) [CommRing R] {n : ℕ} (F : Fin n → Type*)
  [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]

theorem piLinearEquiv_symm_tprod_mem (d : Fin n → ℕ) (x : ∀ i : Fin n, ↥(⋀[R]^(d i) (F i))) :
    (piLinearEquiv R F).symm (PiTensorProduct.tprod R fun i => (x i : ExteriorAlgebra R (F i))) ∈
      ⋀[R]^(∑ i, d i) (∀ i : Fin n, F i) := by
  rw [piLinearEquiv_symm_tprod]
  exact list_ofFn_prod_mem_exteriorPower R _ d fun i =>
    map_mem_exteriorPower R (LinearMap.single R F i) (d i) (x i).2

/-- Heterogeneous degree-`a` graded finite-product splitting
`⋀^a(∀ i : Fin n, F i) ≃ₗ[R] ⨁_{∑ α = a} ⨂_i ⋀^{α i}(F i)`. -/
noncomputable def piHomogeneousEquiv (a : ℕ) :
    ↥(⋀[R]^a (∀ i : Fin n, F i)) ≃ₗ[R]
      ⨁ α : { α : Fin n → ℕ // ∑ i, α i = a }, ⨂[R] i : Fin n, ↥(⋀[R]^(α.1 i) (F i)) :=
  GradedAlgebra.gradedPiTensorEquiv (fun i d => ⋀[R]^d (F i)) (fun d => ⋀[R]^d (∀ i, F i))
    (piLinearEquiv R F) (piLinearEquiv_symm_tprod_mem R F) a

/-- Naturality of `piHomogeneousEquiv` with respect to factorwise linear maps. -/
theorem piHomogeneousEquiv_naturality {G : Fin n → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, Module R (G i)] (f : ∀ i : Fin n, F i →ₗ[R] G i) (a : ℕ) :
    (piHomogeneousEquiv R G a).toLinearMap ∘ₗ exteriorPower.map a (LinearMap.piMap f) =
      DirectSum.lmap (fun α : { α : Fin n → ℕ // ∑ i, α i = a } =>
        PiTensorProduct.map fun i => exteriorPower.map (α.1 i) (f i)) ∘ₗ
        (piHomogeneousEquiv R F a).toLinearMap := by
  have hlin : (piLinearEquiv R G).toLinearMap ∘ₗ (map (LinearMap.piMap f)).toLinearMap =
      PiTensorProduct.map (fun i => (map (f i)).toLinearMap) ∘ₗ
        (piLinearEquiv R F).toLinearMap := by
    have hsymm : (piLinearEquiv R G).symm.toLinearMap ∘ₗ
          PiTensorProduct.map (fun i => (map (f i)).toLinearMap) =
        (map (LinearMap.piMap f)).toLinearMap ∘ₗ (piLinearEquiv R F).symm.toLinearMap :=
      PiTensorProduct.ext <| MultilinearMap.ext fun x => by
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply, PiTensorProduct.map_tprod,
          piLinearEquiv_symm_tprod, map_list_prod, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
        change ((map (LinearMap.single R G i)).comp (map (f i))) (x i) =
          ((map (LinearMap.piMap f)).comp (map (LinearMap.single R F i))) (x i)
        rw [map_comp_map, map_comp_map]
        refine congrArg (fun φ => map φ (x i)) <| LinearMap.ext fun v => funext fun j => ?_
        change Pi.single i (f i v) j = f j (Pi.single i v j)
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [hji]
    refine LinearMap.ext fun c => (piLinearEquiv R G).symm.injective ?_
    have h := LinearMap.congr_fun hsymm (piLinearEquiv R F c)
    simpa using h.symm
  have hnat := GradedAlgebra.gradedPiTensorEquiv_naturality
    (fun i d => ⋀[R]^d (F i)) (fun d => ⋀[R]^d (∀ i, F i))
    (piLinearEquiv R F) (piLinearEquiv_symm_tprod_mem R F)
    (ℳ' := fun i d => ⋀[R]^d (G i)) (𝒬' := fun d => ⋀[R]^d (∀ i, G i))
    (e' := piLinearEquiv R G) (hinv' := piLinearEquiv_symm_tprod_mem R G)
    (F := fun i => (map (f i)).toLinearMap) (H := (map (LinearMap.piMap f)).toLinearMap)
    (hF := fun i d _ hx => map_mem_exteriorPower R (f i) d hx)
    (hH := fun d _ hx => map_mem_exteriorPower R (LinearMap.piMap f) d hx) hlin a
  simpa only [piHomogeneousEquiv, mapDeg_eq_exteriorPower_map] using hnat

end Homogeneous

@[simp]
theorem coe_piHomogeneousEquiv_symm_lof_tprod {R : Type*} [CommRing R] {n a : ℕ}
    {F : Fin n → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (α : { α : Fin n → ℕ // ∑ i, α i = a }) (x : ∀ i : Fin n, ↥(⋀[R]^(α.1 i) (F i))) :
    ((piHomogeneousEquiv R F a).symm
        (DirectSum.lof R _ _ α (PiTensorProduct.tprod R x)) :
      ExteriorAlgebra R (∀ i : Fin n, F i)) =
      (List.ofFn fun i : Fin n => map (LinearMap.single R F i) (x i).1).prod :=
  (GradedAlgebra.coe_gradedPiTensorEquiv_symm_lof_tprod (ℳ := fun i d => ⋀[R]^d (F i))
    _ _ _ a α x).trans (piLinearEquiv_symm_tprod _)

end ExteriorAlgebra

namespace Module.End

section ExteriorCyclicInd

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Cyclic shift permutation on compositions `{ α : Fin n → ℕ // ∑ i, α i = a }`. -/
abbrev extCompPerm (n a : ℕ) : Equiv.Perm { α : Fin n → ℕ // ∑ i, α i = a } where
  toFun α := ⟨α.1 ∘ (finRotate n).symm,
    (Fintype.sum_equiv (finRotate n).symm _ _ fun _ => rfl).trans α.2⟩
  invFun α := ⟨α.1 ∘ finRotate n,
    (Fintype.sum_equiv (finRotate n) _ _ fun _ => rfl).trans α.2⟩
  left_inv _ := Subtype.ext <| funext fun _ => by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  right_inv _ := Subtype.ext <| funext fun _ => by
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

theorem extCompPerm_pow_self (n a : ℕ) : extCompPerm n a ^ n = 1 := by
  have hpow : ∀ (k : ℕ) (α : { α : Fin n → ℕ // ∑ i, α i = a }) (i : Fin n),
      ((extCompPerm n a ^ k) α).1 i = α.1 (((finRotate n) ^ k).symm i) := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro α i
      rw [pow_succ', Equiv.Perm.mul_apply]
      change ((extCompPerm n a ^ k) α).1 ((finRotate n).symm i) = _
      rw [ih, pow_succ', Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  exact Equiv.ext fun α => Subtype.ext <| funext fun i => by
    rw [hpow, finRotate_pow_self]
    rfl

theorem isUnit_exteriorPower_map {g : Module.End R M} (hg : IsUnit g) (d : ℕ) :
    IsUnit (exteriorPower.map d g) := by
  rcases hg with ⟨u, rfl⟩
  refine ⟨⟨exteriorPower.map d (u : Module.End R M),
    exteriorPower.map d (↑u⁻¹ : Module.End R M), ?_, ?_⟩, rfl⟩
  · rw [Module.End.mul_eq_comp, ← exteriorPower.map_comp, ← Module.End.mul_eq_comp,
      Units.mul_inv, Module.End.one_eq_id, exteriorPower.map_id]
    rfl
  · rw [Module.End.mul_eq_comp, ← exteriorPower.map_comp, ← Module.End.mul_eq_comp,
      Units.inv_mul, Module.End.one_eq_id, exteriorPower.map_id]
    rfl

section Fiber

variable (n a : ℕ) (hn : 1 ≤ n) (g : Module.End R M) (α : { α : Fin n → ℕ // ∑ i, α i = a })

/-- Koszul-signed fiber map on `⨂_i ⋀^{α i} M` induced by `exteriorPower.map a (cyclicInd n g)`. -/
noncomputable def extCyclicFiber :
    (⨂[R] i : Fin n, ↥(⋀[R]^(α.1 i) M)) →ₗ[R]
      ⨂[R] i : Fin n, ↥(⋀[R]^((extCompPerm n a α).1 i) M) :=
  (-1 : R) ^ ((a - α.1 ⟨n - 1, by omega⟩) * α.1 ⟨n - 1, by omega⟩) •
    ((PiTensorProduct.reindex R (fun i : Fin n => ↥(⋀[R]^(α.1 i) M)) (finRotate n)).toLinearMap ∘ₗ
      PiTensorProduct.map fun i : Fin n =>
        if i.1 + 1 = n then exteriorPower.map (α.1 i) g else LinearMap.id)

theorem extCyclicFiber_tprod (x : ∀ i : Fin n, ↥(⋀[R]^(α.1 i) M)) :
    extCyclicFiber n a hn g α (PiTensorProduct.tprod R x) =
      (-1 : R) ^ ((a - α.1 ⟨n - 1, by omega⟩) * α.1 ⟨n - 1, by omega⟩) •
        PiTensorProduct.tprod R fun i : Fin n =>
          if i.1 = 0 then
            exteriorPower.map (α.1 ((finRotate n).symm i)) g (x ((finRotate n).symm i))
          else x ((finRotate n).symm i) := by
  change ((-1 : R) ^ ((a - α.1 ⟨n - 1, by omega⟩) * α.1 ⟨n - 1, by omega⟩)) •
    (PiTensorProduct.reindex R (fun i : Fin n => ↥(⋀[R]^(α.1 i) M)) (finRotate n))
      (PiTensorProduct.map (fun i : Fin n =>
        if i.1 + 1 = n then exteriorPower.map (α.1 i) g else LinearMap.id)
        (PiTensorProduct.tprod R x)) = _
  rw [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
  refine congrArg (fun z => ((-1 : R) ^ ((a - α.1 ⟨n - 1, by omega⟩) * α.1 ⟨n - 1, by omega⟩)) • z)
    (congrArg (PiTensorProduct.tprod R) (funext fun i => ?_))
  simp only [finRotate_symm_val_add_one_iff i]
  split_ifs <;> rfl

theorem extCyclicFiber_bijective (hg : IsUnit g) :
    Function.Bijective (extCyclicFiber n a hn g α) :=
  bijective_smul_of_isUnit (R := R) (isUnit_neg_one.pow _) <|
    (PiTensorProduct.reindex R (fun i : Fin n => ↥(⋀[R]^(α.1 i) M)) (finRotate n)).bijective.comp <|
      PiTensorProduct.map_bijective fun i => by
        split_ifs
        · exact bijective_of_isUnit (isUnit_exteriorPower_map hg (α.1 i))
        · exact Function.bijective_id

end Fiber

/-- Koszul-signed `twistedPerm` intertwining of `exteriorPower.map a (cyclicInd n g)` under
`ExteriorAlgebra.piHomogeneousEquiv` for every `1 ≤ n`. -/
theorem exteriorPower_cyclicInd_twistedPerm_intertwine (n a : ℕ) (hn : 1 ≤ n)
    (g : Module.End R M) :
    (ExteriorAlgebra.piHomogeneousEquiv R (fun _ : Fin n => M) a).toLinearMap ∘ₗ
        exteriorPower.map a (cyclicInd n g) =
      twistedPerm (extCompPerm n a) (extCyclicFiber n a hn g) ∘ₗ
        (ExteriorAlgebra.piHomogeneousEquiv R (fun _ : Fin n => M) a).toLinearMap := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let E := ExteriorAlgebra.piHomogeneousEquiv R (fun _ : Fin (m + 1) => M) a
  suffices hsymm : E.symm.toLinearMap ∘ₗ twistedPerm (extCompPerm (m + 1) a)
        (extCyclicFiber (m + 1) a hn g) =
      exteriorPower.map a (cyclicInd (m + 1) g) ∘ₗ E.symm.toLinearMap from
    symm_comp_eq_comp_symm hsymm
  refine DirectSum.linearMap_ext R fun α => PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  apply Subtype.ext
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    twistedPerm_lof, extCyclicFiber_tprod, exteriorPower.coe_map, E]
  rw [map_smul, map_smul, SetLike.val_smul,
    ExteriorAlgebra.coe_piHomogeneousEquiv_symm_lof_tprod,
    ExteriorAlgebra.coe_piHomogeneousEquiv_symm_lof_tprod]
  let single := fun i : Fin (m + 1) => LinearMap.single R (fun _ : Fin (m + 1) => M) i
  have hcomp_cast : ∀ i : Fin m, cyclicInd (m + 1) g ∘ₗ single i.castSucc = single i.succ :=
    fun i => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, single, LinearMap.single_apply, cyclicInd_single,
        Fin.val_castSucc, Nat.add_lt_add_iff_right, i.2, ↓reduceDIte]
      exact congrArg (fun j => Pi.single j v) (Fin.ext rfl)
  have hcomp_last : cyclicInd (m + 1) g ∘ₗ single (Fin.last m) = single 0 ∘ₗ g :=
    LinearMap.ext fun _ => by simp [single, cyclicInd_single]
  have hdeg : ∑ i : Fin m, α.1 i.castSucc = a - α.1 (Fin.last m) := by
    have hsum := α.2
    rw [Fin.sum_univ_castSucc] at hsum
    omega
  have hP : (List.ofFn fun i : Fin m =>
        ExteriorAlgebra.map (single i.succ) (x i.castSucc).1).prod ∈
      ⋀[R]^(a - α.1 (Fin.last m)) (Fin (m + 1) → M) :=
    hdeg ▸ ExteriorAlgebra.list_ofFn_prod_mem_exteriorPower R _ (fun i => α.1 i.castSucc) fun i =>
      ExteriorAlgebra.map_mem_exteriorPower R (single i.succ) _ (x i.castSucc).2
  have hQ : ExteriorAlgebra.map (single 0) (ExteriorAlgebra.map g (x (Fin.last m)).1) ∈
      ⋀[R]^(α.1 (Fin.last m)) (Fin (m + 1) → M) :=
    ExteriorAlgebra.map_mem_exteriorPower R (single 0) _
      (ExteriorAlgebra.map_mem_exteriorPower R g _ (x (Fin.last m)).2)
  have hLHS : ExteriorAlgebra.map (cyclicInd (m + 1) g)
        (List.ofFn fun i : Fin (m + 1) => ExteriorAlgebra.map (single i) (x i).1).prod =
      (List.ofFn fun i : Fin m => ExteriorAlgebra.map (single i.succ) (x i.castSucc).1).prod *
        ExteriorAlgebra.map (single 0) (ExteriorAlgebra.map g (x (Fin.last m)).1) := by
    rw [List.ofFn_succ', List.prod_concat, map_mul, map_list_prod, List.map_ofFn]
    congr 1
    · refine congrArg List.prod (congrArg List.ofFn (funext fun i : Fin m => ?_))
      change ((ExteriorAlgebra.map (cyclicInd (m + 1) g)).comp
        (ExteriorAlgebra.map (single i.castSucc))) (x i.castSucc).1 = _
      rw [ExteriorAlgebra.map_comp_map, hcomp_cast i]
    · change ((ExteriorAlgebra.map (cyclicInd (m + 1) g)).comp
        (ExteriorAlgebra.map (single (Fin.last m)))) (x (Fin.last m)).1 = _
      rw [ExteriorAlgebra.map_comp_map, hcomp_last, ← ExteriorAlgebra.map_comp_map]
      rfl
  have hRHS : (List.ofFn fun i : Fin (m + 1) =>
        ExteriorAlgebra.map (single i)
          (if i.1 = 0 then
            exteriorPower.map (α.1 ((finRotate (m + 1)).symm i)) g (x ((finRotate (m + 1)).symm i))
          else x ((finRotate (m + 1)).symm i)).1).prod =
      ExteriorAlgebra.map (single 0) (ExteriorAlgebra.map g (x (Fin.last m)).1) *
        (List.ofFn fun i : Fin m => ExteriorAlgebra.map (single i.succ) (x i.castSucc).1).prod := by
    rw [List.ofFn_succ, List.prod_cons]
    congr 1
    · have h0 : (finRotate (m + 1)).symm 0 = Fin.last m := by
        rw [finRotate_symm_apply_eq]
        simp [Fin.last]
      simp only [Fin.val_zero, ↓reduceIte, exteriorPower.coe_map]
      rw [h0]
    · refine congrArg List.prod (congrArg List.ofFn (funext fun i : Fin m => ?_))
      have hs : (finRotate (m + 1)).symm i.succ = i.castSucc := Fin.ext <| by
        rw [finRotate_symm_apply_eq]
        simp
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      rw [hs]
  rw [hLHS, hRHS, ExteriorAlgebra.gradedComm R hP hQ]
  rfl

/-- Prime-power vanishing of `twistedPerm (extCompPerm (p ^ r) a) φ - 1` on `BottomLayer _ j`. -/
theorem twistedPerm_extCompPerm_subsingleton_bottomLayer {p r a j : ℕ}
    {G : { α : Fin (p ^ r) → ℕ // ∑ i, α i = a } → Type*}
    [∀ α, AddCommGroup (G α)] [∀ α, Module R (G α)]
    (φ : ∀ α, G α →ₗ[R] G (extCompPerm (p ^ r) a α)) (hp : p.Prime) (hp0 : (p : R) = 0)
    (hφ : ∀ α, Function.Bijective (φ α)) (ha : ¬ p ^ r ∣ a) (hj : ¬ p ∣ (j + 1)) :
    Subsingleton (BottomLayer (twistedPerm (extCompPerm (p ^ r) a) φ - 1) j) :=
  have hpow : ∀ α, (extCompPerm (p ^ r) a ^ (p ^ r)) α = α := fun α =>
    congrArg (fun e : Equiv.Perm _ => e α) (extCompPerm_pow_self (p ^ r) a)
  have hfree : ∀ α, extCompPerm (p ^ r) a α ≠ α := fun α hfix =>
    have hc := eq_const_of_comp_finRotate_symm (Nat.one_le_pow r p hp.pos) fun i =>
      congrFun (congrArg Subtype.val hfix) i
    ha ⟨_, by simpa using α.2.symm.trans (Finset.sum_congr rfl fun i _ => congrFun hc i)⟩
  twistedPerm_sub_one_subsingleton_bottomLayer (extCompPerm (p ^ r) a) φ
    (IsRegularPeriodic.of_pow_prime_pow hp hp0 fun α => ⟨r, hpow α⟩) hfree hφ
    (fun α => not_minimalPeriod_dvd_of_pow_prime_pow hp (hpow α) (hfree α) hj)

/-- Ring-level prime-power vanishing of `exteriorPower.map a (cyclicInd (p ^ r) g) - 1`. -/
theorem exteriorPower_cyclicInd_subsingleton_bottomLayer {p r a j : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) {g : Module.End R M} (hg : IsUnit g)
    (ha : ¬ p ^ r ∣ a) (hj : ¬ p ∣ (j + 1)) :
    Subsingleton (BottomLayer (exteriorPower.map a (cyclicInd (p ^ r) g) - 1) j) :=
  (BottomLayer.equiv (ExteriorAlgebra.piHomogeneousEquiv R (fun _ : Fin (p ^ r) => M) a)
      (intertwine_sub_one_iff.mpr (exteriorPower_cyclicInd_twistedPerm_intertwine (p ^ r) a
        (Nat.one_le_pow r p hp.pos) g)) j).toEquiv.subsingleton_congr.mpr
    (twistedPerm_extCompPerm_subsingleton_bottomLayer _ hp hp0
      (fun α => extCyclicFiber_bijective (p ^ r) a (Nat.one_le_pow r p hp.pos) g α hg) ha hj)

/-- Any fixed point of `extCompPerm n (n * k)` (`1 ≤ n`) is constant (`fun _ => k`). -/
theorem extCompPerm_fixed_eq_const {n k : ℕ} (hn : 1 ≤ n)
    {α : { α : Fin n → ℕ // ∑ i, α i = n * k }}
    (hα : extCompPerm n (n * k) α = α) : α = ⟨fun _ => k, by simp⟩ := by
  have hconst : (α : Fin n → ℕ) = fun _ => α.1 ⟨0, hn⟩ :=
    eq_const_of_comp_finRotate_symm hn fun i => congrFun (congrArg Subtype.val hα) i
  have h := α.2; rw [hconst] at h
  have hmul : n * α.1 ⟨0, hn⟩ = n * k := by simpa using h
  exact Subtype.ext <| hconst.trans (by rw [Nat.eq_of_mul_eq_mul_left hn hmul])

/-- On the constant composition `fun _ => k`, `extCyclicFiber` equals `tenOp (p ^ r) (⋀^k g)`. -/
theorem extCyclicFiber_const {p r k : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) (g : Module.End R M) :
    extCyclicFiber (R := R) (M := M) (p ^ r) (p ^ r * k) (Nat.one_le_pow r p hp.pos) g
        ⟨fun _ => k, by simp⟩ =
      tenOp (p ^ r) (exteriorPower.map k g) := by
  have hsign : (-1 : R) ^ ((p ^ r * k - k) * k) = 1 := by
    rw [show (p ^ r * k - k) * k = (p ^ r - 1) * (k * k) by rw [← Nat.sub_one_mul, mul_assoc],
      pow_mul, neg_one_pow_sub_one_eq_one (Nat.one_le_pow r p hp.pos)
        (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r), one_pow]
  refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  simp only [LinearMap.compMultilinearMap_apply, extCyclicFiber_tprod, tenOp_tprod]
  change (-1 : R) ^ ((p ^ r * k - k) * k) • _ = _
  rw [hsign, one_smul]
  exact congrArg (PiTensorProduct.tprod R) (funext fun i => by rw [cyclicInd_apply])

/-- Ring-level prime-power exterior-power bridge (Proposition 4 at the `BottomLayer` level):
for ALL primes `p` (including `p = 2`), ALL `r k : ℕ`, arbitrary `[CommRing R]` with `(p : R) = 0`,
and `IsUnit g`, `⋀^(p ^ r * k)(cyclicInd (p ^ r) g) - 1` and `tenOp (p ^ r) (⋀^k g) - 1` have
isomorphic `BottomLayer _ j` whenever `¬ p ∣ (j + 1)`. -/
noncomputable def exteriorPower_cyclicInd_bottomLayerEquiv {p r k j : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) {g : Module.End R M} (hg : IsUnit g)
    (hj : ¬ p ∣ (j + 1)) :
    BottomLayer (exteriorPower.map (p ^ r * k) (cyclicInd (p ^ r) g) - 1) j ≃ₗ[R]
      BottomLayer (tenOp (p ^ r) (exteriorPower.map k g) - 1) j := by
  classical
  have hpos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hint := intertwine_sub_one_iff.mpr
    (exteriorPower_cyclicInd_twistedPerm_intertwine (p ^ r) (p ^ r * k) hpos g)
  have hpow : ∀ α, (extCompPerm (p ^ r) (p ^ r * k) ^ (p ^ r)) α = α := fun α => by
    rw [extCompPerm_pow_self, Equiv.Perm.one_apply]
  let α₀ : { α : Fin (p ^ r) → ℕ // ∑ i, α i = p ^ r * k } := ⟨fun _ => k, by simp⟩
  letI : Unique { α : { α : Fin (p ^ r) → ℕ // ∑ i, α i = p ^ r * k } //
      extCompPerm (p ^ r) (p ^ r * k) α = α } :=
    { default := ⟨α₀, Subtype.ext rfl⟩
      uniq := fun ⟨_, hα⟩ => Subtype.ext (extCompPerm_fixed_eq_const hpos hα) }
  let G : { α : Fin (p ^ r) → ℕ // ∑ i, α i = p ^ r * k } → Type _ :=
    fun α => ⨂[R] i : Fin (p ^ r), ↥(⋀[R]^(α.1 i) M)
  exact ((BottomLayer.equiv
      (ExteriorAlgebra.piHomogeneousEquiv R (fun _ : Fin (p ^ r) => M) (p ^ r * k)) hint j).trans
      (twistedPerm_sub_one_bottomLayerEquiv (extCompPerm (p ^ r) (p ^ r * k))
        (extCyclicFiber (p ^ r) (p ^ r * k) hpos g)
        (IsRegularPeriodic.of_pow_prime_pow hp hp0 fun α => ⟨r, hpow α⟩)
        (fun α _ => extCyclicFiber_bijective (p ^ r) (p ^ r * k) hpos g α hg)
        (fun α hne => not_minimalPeriod_dvd_of_pow_prime_pow hp (hpow α) hne hj))).trans
    ((DirectSum.equivUnique (R := R) (G := fun x : { α // extCompPerm (p ^ r) (p ^ r * k) α = α } =>
      BottomLayer (castEnd (R := R) (G := G) x.2
        (extCyclicFiber (p ^ r) (p ^ r * k) hpos g x.1) - 1) j)).trans
      (BottomLayer.equiv (LinearEquiv.refl R _) (intertwine_sub_one_iff.mpr <| by
        change extCyclicFiber (p ^ r) (p ^ r * k) hpos g α₀ = _
        exact extCyclicFiber_const hp hp0 g) j))

end ExteriorCyclicInd

end Module.End
