module

public import SpinJordan.Proof.Clifford
public import TauCeti.RepresentationTheory.Spin.Polarization.Hyperbolic
public import TauCeti.RepresentationTheory.Spin.Representation
public import TauCeti.LinearAlgebra.QuadraticForm.Dual

set_option linter.style.header false

/-!
# Bridge: TauCeti's Fock model is a spin module in the sense of `SpinJordan/Defs.lean`

TauCeti (`v4.35.0+patch1`, 040e460) builds the exterior model of the spin representation from a
polarization. For the hyperbolic form `QuadraticForm.dualProd K M`, `(φ, x) ↦ φ x`, its split
polarization `TauCeti.SpinPolarizationData.hyperbolic` has `W = 0 × M` and `W' = M* × 0`, and
`TauCeti.SpinPolarizationData.cliffordOperator` acts on `Λ(W)` by `x∧` for `W` and by contraction
for `W'`. This file proves that this is an `IsSpinModule` and that the spin action of the isometry
`QuadraticForm.dualProdIsometry e` is `Λ(e)` (extend Prop. 2.1, organize-archive c2ff495), with
zero shift. It also turns TauCeti's symplectic basis theorem into an isometry of polar forms with
the hyperbolic space, which is how every nondegenerate `q` gets a spin module.

* `isSpinModule_hyperbolic` : `cliffordOperator` of `hyperbolic` is a spin module for
  `dualProd K M`.
* `isSpinAction_hyperbolic` : `Λ(e)`, transported to `Λ(W)`, is a spin action of
  `dualProdIsometry e`.
* `isSpinAction_wPiece` : in particular the piece `W(d) = wPiece K d` has the spin action
  `Λ(J_d)` on `Λ(K^d)`, after conjugating TauCeti's model by `Λ(W) ≅ Λ(K^d)`.
* `exists_linearEquiv_polarBilin_dualProd` : a nondegenerate `q` in characteristic 2 has polar
  form isometric to that of `dualProd K (Fin m → K)` with `2 m = dim V`.

TauCeti's `SpinPolarizationData.cliffordEquivEnd` needs `Invertible 2` at this tag and is not
used. Surjectivity onto `End(Λ W)` comes from `TauCeti.spinAction_surjective`, which holds over
every commutative ring.
-/

@[expose] public section

namespace SpinJordan

open Module TauCeti

section Hyperbolic

variable (K M : Type*) [Field K] [AddCommGroup M] [Module K M]

/-- TauCeti's split polarization of the hyperbolic form `QuadraticForm.dualProd K M`. -/
noncomputable abbrev hypData : SpinPolarizationData (QuadraticForm.dualProd K M) :=
  SpinPolarizationData.hyperbolic (Module.eval_apply_injective K (V := M))

/-- TauCeti's Clifford operator on `Λ(W)` for the hyperbolic polarization. -/
noncomputable abbrev hypGamma :
    (Module.Dual K M × M) →ₗ[K] Module.End K (ExteriorAlgebra K (hypData K M).W) :=
  (hypData K M).cliffordOperator

/-- The exterior summand `W = 0 × M` of the hyperbolic polarization, identified with `M`. -/
noncomputable def hypW : (hypData K M).W ≃ₗ[K] M :=
  (LinearEquiv.ofEq _ _ (SpinPolarizationData.hyperbolic_W _)).trans
    (Submodule.sndEquiv K (Module.Dual K M) M)

variable {K M}

/-- `hypW` is the second coordinate. -/
theorem hypW_apply (w : (hypData K M).W) : hypW K M w = (w : Module.Dual K M × M).2 :=
  rfl

/-- `hypW⁻¹ m` is `(0, m)`. -/
theorem coe_hypW_symm_apply (m : M) :
    ((hypW K M).symm m : Module.Dual K M × M) = (0, m) :=
  rfl

/-- A vector lies in `W` exactly when its first coordinate vanishes. -/
theorem mem_hypData_W {v : Module.Dual K M × M} : v ∈ (hypData K M).W ↔ v.1 = 0 := by
  rw [SpinPolarizationData.hyperbolic_W, Submodule.mem_snd_iff]

/-- A vector lies in `W'` exactly when its second coordinate vanishes. -/
theorem mem_hypData_W' {v : Module.Dual K M × M} : v ∈ (hypData K M).W' ↔ v.2 = 0 := by
  rw [SpinPolarizationData.hyperbolic_W', Submodule.mem_fst_iff]

/-- The polar form of `dualProd`, `b((φ, x), (ψ, y)) = φ y + ψ x`, is nondegenerate on a
finite-dimensional space. -/
theorem polarBilin_dualProd_nondegenerate [FiniteDimensional K M] :
    (QuadraticForm.dualProd K M).polarBilin.Nondegenerate := by
  have sep : ∀ p : Module.Dual K M × M, (∀ r : Module.Dual K M × M, p.1 r.2 + r.1 p.2 = 0) →
      p = 0 := by
    intro p hp
    have h1 : p.1 = 0 := LinearMap.ext fun y ↦ by simpa using hp (0, y)
    have h2 : p.2 = 0 :=
      (Module.forall_dual_apply_eq_zero_iff K p.2).mp fun g ↦ by simpa using hp (g, 0)
    exact Prod.ext h1 h2
  refine ⟨fun p hp ↦ sep p fun r ↦ ?_, fun p hp ↦ sep p fun r ↦ ?_⟩
  · simpa [QuadraticMap.polarBilin_apply_apply] using hp r
  · have := hp r
    rw [QuadraticMap.polarBilin_apply_apply, polar_dualProd] at this
    rw [add_comm]
    exact this

/-- `TauCeti.spinAction` and its Clifford operator generate the same subalgebra. -/
theorem adjoin_range_cliffordOperator {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : SpinPolarizationData Q) :
    Algebra.adjoin K (Set.range P.cliffordOperator) = (spinAction Q P).range := by
  rw [← Algebra.map_top, ← CliffordAlgebra.adjoin_range_ι, ← Algebra.adjoin_image,
    ← Set.range_comp]
  congr 2
  funext v
  simp

/-- **TauCeti's Fock model is a spin module.** For a finite-dimensional `M`, the Clifford
operator of the hyperbolic polarization of `dualProd K M` is a spin module on `Λ(W)`, with
`dim Λ(W) = 2^(dim M)`. -/
theorem isSpinModule_hyperbolic [FiniteDimensional K M] :
    IsSpinModule (QuadraticForm.dualProd K M) (hypGamma K M) where
  nondegenerate := polarBilin_dualProd_nondegenerate
  sq_eq := (hypData K M).cliffordOperator_sq
  finrank_eq := by
    rw [TauCeti.ExteriorAlgebra.finrank_eq_two_pow, (hypW K M).finrank_eq, Module.finrank_prod,
      Subspace.dual_finrank_eq, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
  adjoin_eq_top := by
    rw [adjoin_range_cliffordOperator, AlgHom.range_eq_top]
    exact spinAction_surjective _

end Hyperbolic

section Contraction

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- `Λ(h)` intertwines contractions: `Λ(h) (ι_{d ∘ h} s) = ι_d (Λ(h) s)`. -/
theorem exteriorMap_contractLeft (h : W →ₗ[K] W) (d : Module.Dual K W)
    (s : ExteriorAlgebra K W) :
    ExteriorAlgebra.map h (CliffordAlgebra.contractLeft (d ∘ₗ h) s) =
      CliffordAlgebra.contractLeft d (ExteriorAlgebra.map h s) := by
  induction s using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hx]
    have hι : ExteriorAlgebra.map h (CliffordAlgebra.ι (0 : QuadraticForm K W) m) =
        CliffordAlgebra.ι (0 : QuadraticForm K W) (h m) :=
      ExteriorAlgebra.map_apply_ι h m
    rw [map_mul, hι, CliffordAlgebra.contractLeft_ι_mul]
    rfl

end Contraction

section SpinActionHyperbolic

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- `e` transported to the exterior summand `W` of the hyperbolic polarization. -/
noncomputable abbrev hypMap (e : M ≃ₗ[K] M) : (hypData K M).W →ₗ[K] (hypData K M).W :=
  (hypW K M).symm.toLinearMap ∘ₗ e.toLinearMap ∘ₗ (hypW K M).toLinearMap

/-- The isometry `dualProdIsometry e` as a linear map of `M* × M`. -/
noncomputable abbrev dualProdMap (e : M ≃ₗ[K] M) :
    Module.End K (Module.Dual K M × M) :=
  (QuadraticForm.dualProdIsometry e).toLinearEquiv.toLinearMap

/-- `dualProdIsometry e (φ, x) = (φ ∘ e⁻¹, e x)`. -/
theorem dualProdMap_apply (e : M ≃ₗ[K] M) (v : Module.Dual K M × M) :
    dualProdMap e v = (e.symm.dualMap v.1, e v.2) := by
  rfl

/-- `hypMap e⁻¹` inverts `hypMap e`. -/
theorem hypMap_comp_symm (e : M ≃ₗ[K] M) : hypMap e ∘ₗ hypMap e.symm = LinearMap.id :=
  LinearMap.ext fun w ↦ by simp [hypMap]

/-- `Λ(hypMap e)` is invertible. -/
theorem isUnit_exteriorMap_hypMap (e : M ≃ₗ[K] M) :
    IsUnit (ExteriorAlgebra.map (hypMap e)).toLinearMap := by
  let A := AlgEquiv.ofAlgHom (ExteriorAlgebra.map (hypMap e)) (ExteriorAlgebra.map (hypMap e.symm))
    (by rw [ExteriorAlgebra.map_comp_map, hypMap_comp_symm, ExteriorAlgebra.map_id])
    (by
      have h := hypMap_comp_symm e.symm
      rw [LinearEquiv.symm_symm] at h
      rw [ExteriorAlgebra.map_comp_map, h, ExteriorAlgebra.map_id])
  exact (Module.End.isUnit_iff _).mpr A.bijective

/-- `Λ(hypMap e)` intertwines the contractions by `y` and `y'` when their pairings match. -/
theorem exteriorMap_hypMap_contract (e : M ≃ₗ[K] M) {y y' : (hypData K M).W'}
    (hp : (hypData K M).pairingEquiv y = (hypData K M).pairingEquiv y' ∘ₗ hypMap e)
    (t : ExteriorAlgebra K (hypData K M).W) :
    ExteriorAlgebra.map (hypMap e) ((hypData K M).contract y t) =
      (hypData K M).contract y' (ExteriorAlgebra.map (hypMap e) t) := by
  rw [SpinPolarizationData.contract_apply, SpinPolarizationData.contract_apply, hp]
  exact exteriorMap_contractLeft _ _ _

/-- `Λ(hypMap e)` intertwines creation operators, `Λ(e) (w ∧ t) = e(w) ∧ Λ(e) t`. -/
theorem exteriorMap_hypMap_wedge (e : M ≃ₗ[K] M) (w : (hypData K M).W)
    (t : ExteriorAlgebra K (hypData K M).W) :
    ExteriorAlgebra.map (hypMap e) ((hypData K M).wedge w t) =
      (hypData K M).wedge (hypMap e w) (ExteriorAlgebra.map (hypMap e) t) := by
  rw [SpinPolarizationData.wedge_apply, SpinPolarizationData.wedge_apply, map_mul,
    ExteriorAlgebra.map_apply_ι]

/-- **The spin action of a hyperbolic isometry is the exterior power** (extend Prop. 2.1). For
`e ∈ GL(M)`, the map `Λ(e)` on `Λ(W)`, `W ≅ M`, is a spin action of `dualProdIsometry e`
on TauCeti's model, with zero shift. -/
theorem isSpinAction_hyperbolic (e : M ≃ₗ[K] M) :
    IsSpinAction (hypGamma K M) (dualProdMap e) (ExteriorAlgebra.map (hypMap e)).toLinearMap := by
  have hunit := isUnit_exteriorMap_hypMap e
  refine ⟨hunit, 0, fun v ↦ ?_⟩
  simp only [LinearMap.zero_apply, map_zero, add_zero]
  have hW : ∀ m : M, ((hypW K M).symm m : Module.Dual K M × M) = (0, m) := coe_hypW_symm_apply
  have hvW : (0, v.2) ∈ (hypData K M).W := mem_hypData_W.mpr rfl
  have hvW' : (v.1, 0) ∈ (hypData K M).W' := mem_hypData_W'.mpr rfl
  have hfW' : (e.symm.dualMap v.1, (0 : M)) ∈ (hypData K M).W' := mem_hypData_W'.mpr rfl
  have hv : v = ((⟨(0, v.2), hvW⟩ : (hypData K M).W) : Module.Dual K M × M) +
      ((⟨(v.1, 0), hvW'⟩ : (hypData K M).W') : Module.Dual K M × M) := by
    ext <;> simp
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

end SpinActionHyperbolic

section WPiece

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- `Λ(W) ≅ Λ(M)`, the exterior power of `hypW : W ≅ M`. -/
noncomputable def hypExterior : ExteriorAlgebra K (hypData K M).W ≃ₐ[K] ExteriorAlgebra K M :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map (hypW K M).toLinearMap)
    (ExteriorAlgebra.map (hypW K M).symm.toLinearMap)
    (by
      rw [ExteriorAlgebra.map_comp_map, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id])
    (by
      rw [ExteriorAlgebra.map_comp_map, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, ExteriorAlgebra.map_id])

/-- Conjugating `Λ(hypMap e)` by `hypExterior` gives `Λ(e)` on `Λ(M)`. -/
theorem conj_hypExterior_exteriorMap (e : M ≃ₗ[K] M) :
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

/-- The spin module `Λ(M)` with `Γ(φ, x) = x∧ + ι_φ`, TauCeti's model transported along
`hypExterior`. -/
noncomputable abbrev extGamma (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    (Module.Dual K M × M) →ₗ[K] Module.End K (ExteriorAlgebra K M) :=
  ((hypExterior (K := K) (M := M)).toLinearEquiv.conjAlgEquiv K).toLinearMap ∘ₗ hypGamma K M

/-- `Λ(M)` is a spin module for `dualProd K M`. -/
theorem isSpinModule_extGamma [FiniteDimensional K M] :
    IsSpinModule (QuadraticForm.dualProd K M) (extGamma K M) :=
  isSpinModule_hyperbolic.conj _

/-- **The spin action of `dualProdIsometry e` on `Λ(M)` is `Λ(e)`** (extend Prop. 2.1). -/
theorem isSpinAction_extGamma (e : M ≃ₗ[K] M) :
    IsSpinAction (extGamma K M) (dualProdMap e)
      (ExteriorAlgebra.map e.toLinearMap).toLinearMap := by
  have := (isSpinAction_hyperbolic e).conj (hypExterior (K := K) (M := M)).toLinearEquiv
  rwa [conj_hypExterior_exteriorMap] at this

/-- `wPiece K d` is `dualProdIsometry J_d`. -/
theorem wPiece_eq_dualProdMap (d : ℕ) : wPiece K d = dualProdMap (jordanEquiv K d) :=
  rfl

/-- **The spin action of `W(d)` is `Λ(J_d)`** (extend Prop. 2.1). On the spin module `Λ(K^d)`
of `dualProd K (K^d)`, the operator `ExteriorAlgebra.map (jordanBlock K d)` of
`isSpinAction_hesselink` is a spin action of `wPiece K d`, with zero shift. -/
theorem isSpinAction_wPiece (d : ℕ) :
    IsSpinAction (extGamma K (Fin d → K)) (wPiece K d)
      (ExteriorAlgebra.map (jordanBlock K d)).toLinearMap :=
  isSpinAction_extGamma (jordanEquiv K d)

/-- In characteristic 2, `Λ(u)` is unipotent for unipotent `u`. -/
theorem isUnipotent_exteriorMap [CharP K 2] {u : Module.End K M} (hu : IsUnipotent u) :
    IsUnipotent (ExteriorAlgebra.map u).toLinearMap := by
  obtain ⟨n, hn⟩ := hu.exists_pow_two_pow_eq_one
  refine ⟨2 ^ n, ?_⟩
  have h2 : (2 : Module.End K (ExteriorAlgebra K M)) = 0 := two_eq_zero_of_charP (K := K)
  rw [sub_one_pow_two_pow_of_two_eq_zero h2, sub_eq_zero]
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
    IsUnipotent (ExteriorAlgebra.map (jordanBlock K d)).toLinearMap := by
  refine isUnipotent_exteriorMap ?_
  rw [IsUnipotent, jordanBlock, add_sub_cancel_left]
  exact isNilpotent_shift K d

end WPiece

section Darboux

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

/-- **A symplectic basis makes `q` hyperbolic up to its polar form** (TauCeti's
`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J`). For nondegenerate polar form `b` in
characteristic 2 there are `m` with `2 m = dim V` and `φ : V ≅ (K^m)* × K^m` carrying `b` to the
polar form of `dualProd`. -/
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
      simp [c, Matrix.J, CharTwo.neg_eq, Matrix.one_apply,
        Pi.single_apply, eq_comm]
  exact LinearMap.congr_fun₂ key x y

end Darboux

end SpinJordan
