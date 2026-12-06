module

public import SpinJordan.Defs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import JordanCore.Basic
import JordanCore.Exterior
import SpinJordan.Proof.Clifford
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.QuadraticForm.Dual
import TauCeti.RepresentationTheory.Spin.Polarization.Hyperbolic
import TauCeti.RepresentationTheory.Spin.Representation

set_option linter.style.header false

/-!
# SpinJordan.Bridge.SpinAction

Connects TauCeti's hyperbolic Fock model and symplectic basis theorem to `SpinJordan.Defs`
while keeping TauCeti's polarization internals private behind `extGamma`:

* `polarBilin_dualProd_nondegenerate` : the polar form of `dualProd K M` is nondegenerate.
* `extGamma`, `isSpinModule_extGamma` : the Fock spin module on `Λ(M)` for `dualProd K M`.
* `isSpinAction_extGamma`, `isSpinAction_wPiece` : `Λ(e)` is a spin action of `dualProdIsometry e`;
  in particular `Λ(J_d)` is a spin action of `wPiece K d`.
* `isUnipotent_exteriorMap`, `isUnipotent_exteriorMap_jordanBlock` : unipotence of `Λ(u)` in char 2.
* `exists_linearEquiv_polarBilin_dualProd` : Darboux isometry to `dualProd K (Fin m → K)`.
-/

namespace SpinJordan

open Module TauCeti JordanCore

/-- The polar form of `dualProd`, `b((φ, x), (ψ, y)) = φ y + ψ x`, is nondegenerate on a
finite-dimensional space. -/
public theorem polarBilin_dualProd_nondegenerate {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] :
    (QuadraticForm.dualProd K M).polarBilin.Nondegenerate := by
  have sep : ∀ p : Module.Dual K M × M, (∀ r : Module.Dual K M × M, p.1 r.2 + r.1 p.2 = 0) →
      p = 0 := fun p hp ↦ by
    have h1 : p.1 = 0 := LinearMap.ext fun y ↦ by simpa using hp (0, y)
    have h2 : p.2 = 0 :=
      (Module.forall_dual_apply_eq_zero_iff K p.2).mp fun g ↦ by simpa using hp (g, 0)
    exact Prod.ext h1 h2
  refine ⟨fun p hp ↦ sep p fun r ↦ ?_, fun p hp ↦ sep p fun r ↦ ?_⟩
  · simpa [QuadraticMap.polarBilin_apply_apply] using hp r
  · have := hp r
    rw [QuadraticMap.polarBilin_apply_apply, polar_dualProd] at this
    rwa [add_comm]

section PrivateHyperbolic

variable (K M : Type*) [Field K] [AddCommGroup M] [Module K M]

private noncomputable abbrev hypData : SpinPolarizationData (QuadraticForm.dualProd K M) :=
  SpinPolarizationData.hyperbolic (Module.eval_apply_injective K (V := M))

private noncomputable abbrev hypGamma :
    (Module.Dual K M × M) →ₗ[K] Module.End K (ExteriorAlgebra K (hypData K M).W) :=
  (hypData K M).cliffordOperator

private noncomputable def hypW : (hypData K M).W ≃ₗ[K] M :=
  (LinearEquiv.ofEq _ _ (SpinPolarizationData.hyperbolic_W _)).trans
    (Submodule.sndEquiv K (Module.Dual K M) M)

variable {K M}

private lemma hypW_apply (w : (hypData K M).W) : hypW K M w = (w : Module.Dual K M × M).2 := rfl

private lemma coe_hypW_symm_apply (m : M) :
    ((hypW K M).symm m : Module.Dual K M × M) = (0, m) := rfl

private lemma mem_hypData_W {v : Module.Dual K M × M} : v ∈ (hypData K M).W ↔ v.1 = 0 := by
  rw [SpinPolarizationData.hyperbolic_W, Submodule.mem_snd_iff]

private lemma mem_hypData_W' {v : Module.Dual K M × M} : v ∈ (hypData K M).W' ↔ v.2 = 0 := by
  rw [SpinPolarizationData.hyperbolic_W', Submodule.mem_fst_iff]

private lemma adjoin_range_cliffordOperator {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : SpinPolarizationData Q) :
    Algebra.adjoin K (Set.range P.cliffordOperator) = (spinAction Q P).range := by
  rw [← Algebra.map_top, ← CliffordAlgebra.adjoin_range_ι, ← Algebra.adjoin_image,
    ← Set.range_comp]
  congr 2; funext v; simp

private lemma isSpinModule_hyperbolic [FiniteDimensional K M] :
    IsSpinModule (QuadraticForm.dualProd K M) (hypGamma K M) where
  nondegenerate := polarBilin_dualProd_nondegenerate
  sq_eq := (hypData K M).cliffordOperator_sq
  finrank_eq := by
    rw [TauCeti.ExteriorAlgebra.finrank_eq_two_pow, (hypW K M).finrank_eq, Module.finrank_prod,
      Subspace.dual_finrank_eq, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
  adjoin_eq_top := by
    rw [adjoin_range_cliffordOperator, AlgHom.range_eq_top]
    exact spinAction_surjective _

private noncomputable abbrev hypMap (e : M ≃ₗ[K] M) : (hypData K M).W →ₗ[K] (hypData K M).W :=
  (hypW K M).symm.toLinearMap ∘ₗ e.toLinearMap ∘ₗ (hypW K M).toLinearMap

private noncomputable abbrev dualProdMap (e : M ≃ₗ[K] M) :
    Module.End K (Module.Dual K M × M) :=
  (QuadraticForm.dualProdIsometry e).toLinearEquiv.toLinearMap

private lemma dualProdMap_apply (e : M ≃ₗ[K] M) (v : Module.Dual K M × M) :
    dualProdMap e v = (e.symm.dualMap v.1, e v.2) := rfl

private lemma hypMap_comp_symm (e : M ≃ₗ[K] M) : hypMap e ∘ₗ hypMap e.symm = LinearMap.id :=
  LinearMap.ext fun w ↦ by simp [hypMap]

private lemma isUnit_exteriorMap_hypMap (e : M ≃ₗ[K] M) :
    IsUnit (ExteriorAlgebra.map (hypMap e)).toLinearMap := by
  let A := AlgEquiv.ofAlgHom (ExteriorAlgebra.map (hypMap e)) (ExteriorAlgebra.map (hypMap e.symm))
    (by rw [ExteriorAlgebra.map_comp_map, hypMap_comp_symm, ExteriorAlgebra.map_id])
    (by
      have h := hypMap_comp_symm e.symm
      rw [LinearEquiv.symm_symm] at h
      rw [ExteriorAlgebra.map_comp_map, h, ExteriorAlgebra.map_id])
  exact (Module.End.isUnit_iff _).mpr A.bijective

private lemma exteriorMap_hypMap_contract (e : M ≃ₗ[K] M) {y y' : (hypData K M).W'}
    (hp : (hypData K M).pairingEquiv y = (hypData K M).pairingEquiv y' ∘ₗ hypMap e)
    (t : ExteriorAlgebra K (hypData K M).W) :
    ExteriorAlgebra.map (hypMap e) ((hypData K M).contract y t) =
      (hypData K M).contract y' (ExteriorAlgebra.map (hypMap e) t) := by
  rw [SpinPolarizationData.contract_apply, SpinPolarizationData.contract_apply, hp]
  exact exteriorMap_contractLeft _ _ _

private lemma exteriorMap_hypMap_wedge (e : M ≃ₗ[K] M) (w : (hypData K M).W)
    (t : ExteriorAlgebra K (hypData K M).W) :
    ExteriorAlgebra.map (hypMap e) ((hypData K M).wedge w t) =
      (hypData K M).wedge (hypMap e w) (ExteriorAlgebra.map (hypMap e) t) := by
  rw [SpinPolarizationData.wedge_apply, SpinPolarizationData.wedge_apply, map_mul,
    ExteriorAlgebra.map_apply_ι]

private lemma isSpinAction_hyperbolic (e : M ≃ₗ[K] M) :
    IsSpinAction (hypGamma K M) (dualProdMap e) (ExteriorAlgebra.map (hypMap e)).toLinearMap := by
  refine ⟨isUnit_exteriorMap_hypMap e, 0, fun v ↦ ?_⟩
  simp only [LinearMap.zero_apply, map_zero, add_zero]
  have hW : ∀ m : M, ((hypW K M).symm m : Module.Dual K M × M) = (0, m) := coe_hypW_symm_apply
  have hvW : (0, v.2) ∈ (hypData K M).W := mem_hypData_W.mpr rfl
  have hvW' : (v.1, 0) ∈ (hypData K M).W' := mem_hypData_W'.mpr rfl
  have hfW' : (e.symm.dualMap v.1, (0 : M)) ∈ (hypData K M).W' := mem_hypData_W'.mpr rfl
  have hv : v = ((⟨(0, v.2), hvW⟩ : (hypData K M).W) : Module.Dual K M × M) +
      ((⟨(v.1, 0), hvW'⟩ : (hypData K M).W') : Module.Dual K M × M) := by ext <;> simp
  have hfv : dualProdMap e v =
      ((hypMap e ⟨(0, v.2), hvW⟩ : (hypData K M).W) : Module.Dual K M × M) +
      ((⟨(e.symm.dualMap v.1, 0), hfW'⟩ : (hypData K M).W') : Module.Dual K M × M) := by
    rw [dualProdMap_apply]
    simp only [hypMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hW]
    ext <;> simp [hypW_apply]
  have hpair : ((hypData K M).pairingEquiv ⟨(v.1, 0), hvW'⟩) =
      ((hypData K M).pairingEquiv ⟨(e.symm.dualMap v.1, 0), hfW'⟩) ∘ₗ hypMap e := by
    ext w
    simp only [LinearMap.coe_comp, Function.comp_apply, SpinPolarizationData.pairingEquiv_apply,
      polar_dualProd]
    have hw : (w : Module.Dual K M × M).1 = 0 := mem_hypData_W.mp w.2
    simp [hw, hW, hypW_apply]
  refine LinearMap.ext fun s ↦ ?_
  dsimp only [hypGamma]
  rw [Module.End.mul_apply, Module.End.mul_apply, hfv]
  conv_lhs => rw [hv]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    SpinPolarizationData.cliffordOperator_coe_W, SpinPolarizationData.cliffordOperator_coe_W',
    SpinPolarizationData.cliffordOperator_coe_W, SpinPolarizationData.cliffordOperator_coe_W',
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_add]
  exact congrArg₂ (· + ·) (exteriorMap_hypMap_wedge e _ s) (exteriorMap_hypMap_contract e hpair s)

private noncomputable def hypExterior :
    ExteriorAlgebra K (hypData K M).W ≃ₐ[K] ExteriorAlgebra K M :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map (hypW K M).toLinearMap)
    (ExteriorAlgebra.map (hypW K M).symm.toLinearMap)
    (by
      rw [ExteriorAlgebra.map_comp_map, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id])
    (by
      rw [ExteriorAlgebra.map_comp_map, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id])

private lemma conj_hypExterior_exteriorMap (e : M ≃ₗ[K] M) :
    (hypExterior (K := K) (M := M)).toLinearEquiv.conjAlgEquiv K
        (ExteriorAlgebra.map (hypMap e)).toLinearMap =
      (ExteriorAlgebra.map e.toLinearMap).toLinearMap := by
  rw [LinearEquiv.conjAlgEquiv_apply]
  have h1 : (hypExterior (K := K) (M := M)).toLinearEquiv.toLinearMap =
      (ExteriorAlgebra.map (hypW K M).toLinearMap).toLinearMap := rfl
  have h2 : (hypExterior (K := K) (M := M)).toLinearEquiv.symm.toLinearMap =
      (ExteriorAlgebra.map (hypW K M).symm.toLinearMap).toLinearMap := rfl
  rw [h1, h2, ← AlgHom.comp_toLinearMap, ← AlgHom.comp_toLinearMap, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map]
  congr 2

end PrivateHyperbolic

public section

section WPiece

/-- The spin module `Λ(M)` with `Γ(φ, x) = x∧ + ι_φ`, TauCeti's Fock model transported along
`Λ(W) ≅ Λ(M)`. -/
noncomputable def extGamma (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    (Module.Dual K M × M) →ₗ[K] Module.End K (ExteriorAlgebra K M) :=
  ((hypExterior (K := K) (M := M)).toLinearEquiv.conjAlgEquiv K).toLinearMap ∘ₗ hypGamma K M

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- `Λ(M)` is a spin module for `dualProd K M`. -/
theorem isSpinModule_extGamma [FiniteDimensional K M] :
    IsSpinModule (QuadraticForm.dualProd K M) (extGamma K M) :=
  isSpinModule_hyperbolic.conj (hypExterior (K := K) (M := M)).toLinearEquiv

/-- **The spin action of `dualProdIsometry e` on `Λ(M)` is `Λ(e)`** (extend Prop. 2.1). -/
theorem isSpinAction_extGamma (e : M ≃ₗ[K] M) :
    IsSpinAction (extGamma K M)
      (QuadraticForm.dualProdIsometry e).toLinearEquiv.toLinearMap
      (ExteriorAlgebra.map e.toLinearMap).toLinearMap := by
  have := (isSpinAction_hyperbolic e).conj (hypExterior (K := K) (M := M)).toLinearEquiv
  rwa [conj_hypExterior_exteriorMap] at this

/-- **The spin action of `W(d)` is `Λ(J_d)`** (extend Prop. 2.1). -/
theorem isSpinAction_wPiece (d : ℕ) :
    IsSpinAction (extGamma K (Fin d → K)) (wPiece K d)
      (ExteriorAlgebra.map (jordanBlock K d)).toLinearMap := by
  have hje : (jordanEquiv K d).toLinearMap = jordanBlock K d :=
    LinearMap.ext (jordanEquiv_apply K d)
  have h := isSpinAction_extGamma (jordanEquiv K d)
  rwa [hje] at h

/-- In characteristic 2, `Λ(u)` is unipotent for unipotent `u`. -/
theorem isUnipotent_exteriorMap [CharP K 2] {u : Module.End K M} (hu : IsUnipotent u) :
    IsUnipotent (ExteriorAlgebra.map u).toLinearMap := by
  obtain ⟨n, hn⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one 2).mp hu
  refine (isUnipotent_iff_exists_pow_prime_pow_eq_one 2).mpr ⟨n, ?_⟩
  have hpow : ∀ k, (ExteriorAlgebra.map u).toLinearMap ^ k =
      (ExteriorAlgebra.map (u ^ k)).toLinearMap := fun k ↦ by
    induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, Module.End.mul_eq_comp, ← AlgHom.comp_toLinearMap,
        ExteriorAlgebra.map_comp_map, Module.End.mul_eq_comp]
  rw [hpow, hn, Module.End.one_eq_id, ExteriorAlgebra.map_id]
  rfl

/-- `Λ(J_d)` is unipotent in characteristic 2. -/
theorem isUnipotent_exteriorMap_jordanBlock [CharP K 2] (d : ℕ) :
    IsUnipotent (ExteriorAlgebra.map (jordanBlock K d)).toLinearMap :=
  isUnipotent_exteriorMap (isUnipotent_jordanBlock K d)

end WPiece

section Darboux

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

/-- **A symplectic basis makes `q` hyperbolic up to its polar form** (TauCeti's
`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J`). -/
theorem exists_linearEquiv_polarBilin_dualProd [FiniteDimensional K V] (q : QuadraticForm K V)
    (hq : q.polarBilin.Nondegenerate) :
    ∃ (m : ℕ) (φ : V ≃ₗ[K] Module.Dual K (Fin m → K) × (Fin m → K)),
      ∀ x y, (QuadraticForm.dualProd K (Fin m → K)).polarBilin (φ x) (φ y) =
        q.polarBilin x y := by
  obtain ⟨m, b, hb⟩ := (polarBilin_isAlt q).exists_basis_toMatrix_eq_J hq
  let c : Module.Basis (Fin m ⊕ Fin m) K (Module.Dual K (Fin m → K) × (Fin m → K)) :=
    (Pi.basisFun K (Fin m)).dualBasis.prod (Pi.basisFun K (Fin m))
  let φ := b.equiv c (Equiv.refl _)
  refine ⟨m, φ, fun x y ↦ ?_⟩
  have key : (QuadraticForm.dualProd K (Fin m → K)).polarBilin.compl₁₂ φ.toLinearMap
      φ.toLinearMap = q.polarBilin := by
    refine LinearMap.BilinForm.ext_basis b fun i j ↦ ?_
    have hJ : q.polarBilin (b i) (b j) = Matrix.J (Fin m) K i j := by
      rw [← hb, LinearMap.BilinForm.toMatrix_apply]
    rw [hJ, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, Basis.equiv_apply, Basis.equiv_apply,
      Equiv.refl_apply, Equiv.refl_apply, QuadraticMap.polarBilin_apply_apply, polar_dualProd]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [c, Matrix.J, CharTwo.neg_eq, Matrix.one_apply, Pi.single_apply, eq_comm]
  exact LinearMap.congr_fun₂ key x y

end Darboux

end

end SpinJordan
