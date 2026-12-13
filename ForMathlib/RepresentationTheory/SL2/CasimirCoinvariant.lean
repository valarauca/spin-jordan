/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.CasimirSpecht
import ForMathlib.RepresentationTheory.SL2.TensorCoinvariant
import ForMathlib.RepresentationTheory.Symmetric.DefectZeroProjective

/-!
# Ring-Level Arbitrary-`ρU` Casimir–Specht Coinvariant Identification

1. `DistSl2.coinvariantsTensorDistribEquiv` for arbitrary `ρU : Representation R S_n U`,
   intertwining `DistSl2.casimir` and simultaneously natural in `g : V →ₗ[R] V'` and
   `φ : ρU → ρU'`.
2. Untwisted `DistSl2.spechtBlockSubmodule`, `DistSl2.spechtBlockSubrep`,
   `DistSl2.spechtBlockRetract`, and `DistSl2.spechtBlockFreeRetract` over `[CommRing R]`.
3. `DistSl2.aeval_casimir_coinvariants_eq_zero` and explicit canonical
   `DistSl2.coinvariantsCasimirBlockEquiv` with simultaneous naturality in `(g, φ)`.
-/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace DistSl2

section CoinvariantDistrib

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Canonical equivalence `(Trivial V ⊗ L(1))^{⊗ n} ≃ₗ[R] V^{⊗ n} ⊗ L(1)^{⊗ n}`. -/
noncomputable def tensorDistribTrivialEquiv (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] (n : ℕ) :
    (⨂[R] _ : Fin n, Trivial V ⊗[R] StandardModule R 1) ≃ₗ[R]
      (⨂[R] _ : Fin n, V) ⊗[R] (⨂[R] _ : Fin n, StandardModule R 1) :=
  (PiTensorProduct.tensorDistrib R (fun _ : Fin n => Trivial V)
    (fun _ : Fin n => StandardModule R 1)).trans (TensorProduct.congr
      ((Trivial.piTensorProductEquiv R (Fin n) V).trans (Trivial.equiv R _).symm)
      (LinearEquiv.refl R _))

/-- Canonical `R`-linear equivalence
`Coinvariants ((Trivial V ⊗ L(1))^{⊗ n} ⊗ ρU) ≃ₗ[R] Coinvariants (V^{⊗ n} ⊗ (L(1)^{⊗ n} ⊗ ρU))`,
intertwining `DistSl2.casimir`, arbitrary `g : V →ₗ[R] V'`, and arbitrary `φ : ρU → ρU'`. -/
noncomputable def coinvariantsTensorDistribEquiv (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] {n : ℕ} {U : Type*} [AddCommGroup U] [Module R U]
    (ρU : Representation R (Equiv.Perm (Fin n)) U) :
    Representation.Coinvariants
        ((PiTensorProduct.reindexRepresentation R
          (Trivial V ⊗[R] StandardModule R 1) (Fin n)).tprod ρU) ≃ₗ[R]
      Representation.Coinvariants
        ((PiTensorProduct.reindexRepresentation R V (Fin n)).tprod
          ((PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)).tprod ρU)) := by
  let eVW := (TensorProduct.congr (tensorDistribTrivialEquiv R V n) (LinearEquiv.refl R U)).trans
    (TensorProduct.assoc R _ _ _)
  exact Representation.Coinvariants.congr (Representation.Equiv.mk eVW fun σ =>
    TensorProduct.ext' fun z u => LinearMap.congr_fun (PiTensorProduct.tensorDistrib_ext R
      (f := eVW.toLinearMap ∘ₗ (TensorProduct.mk R _ _).flip (ρU σ u) ∘ₗ
        PiTensorProduct.reindexRepresentation R _ (Fin n) σ)
      (g := ((PiTensorProduct.reindexRepresentation R V (Fin n)).tprod
        ((PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)).tprod ρU)) σ ∘ₗ
        eVW.toLinearMap ∘ₗ (TensorProduct.mk R _ _).flip u) fun _ _ => by
        simp [eVW, tensorDistribTrivialEquiv, PiTensorProduct.reindex_tprod,
          Trivial.piTensorProductEquiv]) z)

/-- `DistSl2.casimir` as an untwisted `S_n`-intertwiner on `L(1)^{⊗ n}`. -/
noncomputable def casimirIntertwining (R : Type*) [CommRing R] (n : ℕ) :
    let ρW := PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)
    Representation.IntertwiningMap ρW ρW where
  toLinearMap := casimir R (M := ⨂[R] _ : Fin n, StandardModule R 1)
  isIntertwining' σ := ((PiTensorProduct.reindex_isHom (R := R)
    (M := fun _ : Fin n => StandardModule R 1) σ).map_casimir).symm

/-- `PiTensorProduct.map (Trivial.map g ⊗ id)` as an `S_n`-intertwiner for arbitrary `g : V →ₗ V'`.
-/
noncomputable def trivialMapTensorIntertwining {V' : Type*} [AddCommGroup V'] [Module R V']
    {n : ℕ} (g : V →ₗ[R] V') :
    Representation.IntertwiningMap
      (PiTensorProduct.reindexRepresentation R (Trivial V ⊗[R] StandardModule R 1) (Fin n))
      (PiTensorProduct.reindexRepresentation R (Trivial V' ⊗[R] StandardModule R 1) (Fin n)) where
  toLinearMap := PiTensorProduct.map fun _ : Fin n =>
    (Trivial.map R g).rTensor (StandardModule R 1)
  isIntertwining' σ := LinearMap.ext fun _ => by simp [← PiTensorProduct.map_reindex]

theorem coinvariantsTensorDistribEquiv_casimir {n : ℕ} {U : Type*} [AddCommGroup U] [Module R U]
    (ρU : Representation R (Equiv.Perm (Fin n)) U) :
    (coinvariantsTensorDistribEquiv R V ρU).toLinearMap ∘ₗ
        casimir R (M := Representation.Coinvariants ((PiTensorProduct.reindexRepresentation R
          (Trivial V ⊗[R] StandardModule R 1) (Fin n)).tprod ρU)) =
      Representation.Coinvariants.map _ _
        (((casimirIntertwining R n).rTensor ρU).lTensor
          (PiTensorProduct.reindexRepresentation R V (Fin n))) ∘ₗ
        (coinvariantsTensorDistribEquiv R V ρU).toLinearMap := by
  let ρM := PiTensorProduct.reindexRepresentation R (Trivial V ⊗[R] StandardModule R 1) (Fin n)
  let eTD := PiTensorProduct.tensorDistrib R (fun _ : Fin n => Trivial V)
    (fun _ : Fin n => StandardModule R 1)
  have hcasVW₀ : (tensorDistribTrivialEquiv R V n).toLinearMap ∘ₗ
      casimir R (M := ⨂[R] _ : Fin n, Trivial V ⊗[R] StandardModule R 1) =
      (casimir R (M := ⨂[R] _ : Fin n, StandardModule R 1)).lTensor (⨂[R] _ : Fin n, V) ∘ₗ
        (tensorDistribTrivialEquiv R V n).toLinearMap := by
    have h12 := ((TensorProduct.map_isHom (Trivial.piTensorProductEquiv_isHom R (Fin n) V)
      (IsHom.id (R := R) (M := ⨂[R] _ : Fin n, StandardModule R 1))).comp
      PiTensorProduct.tensorDistrib_isHom).map_casimir
    have heVW₀ : (tensorDistribTrivialEquiv R V n).toLinearMap =
        (trivialTensorIsotypicEquiv R (⨂[R] _ : Fin n, V)
          (⨂[R] _ : Fin n, StandardModule R 1)).toLinearEquiv.toLinearMap ∘ₗ
        (TensorProduct.map (Trivial.piTensorProductEquiv R (Fin n) V).toLinearMap LinearMap.id ∘ₗ
          eTD.toLinearMap) :=
      PiTensorProduct.tensorDistrib_ext R fun _ _ => by
        simp [tensorDistribTrivialEquiv, eTD, trivialTensorIsotypicEquiv]
    rw [heVW₀, LinearMap.comp_assoc, h12, ← LinearMap.comp_assoc,
      (trivialTensorIsotypicEquiv R _ _).map_casimir, LinearMap.comp_assoc]
  let _ := rTensorDistSl2Module (R := R) (⨂[R] _ : Fin n, Trivial V ⊗[R] StandardModule R 1) U
  have hmk_cas := (coinvariantsTprod_mk_isHom ρM (fun σ => PiTensorProduct.reindex_isHom σ)
    ρU).map_casimir
  refine Representation.Coinvariants.hom_ext <| TensorProduct.ext' fun x u => ?_
  let ρV := PiTensorProduct.reindexRepresentation R V (Fin n)
  let ρS := PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)
  have h1 : casimir R (Representation.Coinvariants.mk (ρM.tprod ρU) (x ⊗ₜ[R] u)) =
      Representation.Coinvariants.mk (ρM.tprod ρU) (casimir R x ⊗ₜ[R] u) := by
    have h' := (LinearMap.congr_fun hmk_cas (x ⊗ₜ[R] u)).symm
    have hc := LinearMap.congr_fun ((rTensorDistSl2Module_tmul_isHom (R := R) u).map_casimir) x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at h' hc
    exact h'.trans (congrArg (Representation.Coinvariants.mk (ρM.tprod ρU)) hc.symm)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [h1]
  change Representation.Coinvariants.mk (ρV.tprod (ρS.tprod ρU)) (TensorProduct.assoc R _ _ _
      (tensorDistribTrivialEquiv R V n (casimir R x) ⊗ₜ[R] u)) =
    Representation.Coinvariants.mk (ρV.tprod (ρS.tprod ρU))
      (((casimirIntertwining R n).rTensor ρU).lTensor ρV
        (TensorProduct.assoc R _ _ _ (tensorDistribTrivialEquiv R V n x ⊗ₜ[R] u)))
  rw [show tensorDistribTrivialEquiv R V n (casimir R x) =
      (casimir R).lTensor _ (tensorDistribTrivialEquiv R V n x) from LinearMap.congr_fun hcasVW₀ x]
  refine TensorProduct.inductionOn (tensorDistribTrivialEquiv R V n x) (fun _ _ => rfl)
    fun _ _ ha hb => by
      simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
      exact congrArg₂ (· + ·) ha hb

/-- Simultaneous naturality of `coinvariantsTensorDistribEquiv` in both `g : V →ₗ[R] V'` and
`φ : IntertwiningMap ρU ρU'`. -/
theorem coinvariantsTensorDistribEquiv_natural {V' U U' : Type*} [AddCommGroup V'] [Module R V']
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U'] {n : ℕ}
    {ρU : Representation R (Equiv.Perm (Fin n)) U}
    {ρU' : Representation R (Equiv.Perm (Fin n)) U'}
    (g : V →ₗ[R] V') (φ : Representation.IntertwiningMap ρU ρU') :
    (coinvariantsTensorDistribEquiv R V' ρU').toLinearMap ∘ₗ
        Representation.Coinvariants.map _ _
          (((trivialMapTensorIntertwining g).rTensor ρU').comp (φ.lTensor _)) =
      Representation.Coinvariants.map _ _
        (((PiTensorProduct.mapIntertwining g).rTensor _).comp ((φ.lTensor _).lTensor _)) ∘ₗ
        (coinvariantsTensorDistribEquiv R V ρU).toLinearMap := by
  have h0 : (tensorDistribTrivialEquiv R V' n).toLinearMap ∘ₗ
        (trivialMapTensorIntertwining g).toLinearMap =
      (PiTensorProduct.map fun _ : Fin n => g).rTensor _ ∘ₗ
        (tensorDistribTrivialEquiv R V n).toLinearMap :=
    PiTensorProduct.tensorDistrib_ext R fun _ _ => by
      simp [tensorDistribTrivialEquiv, trivialMapTensorIntertwining,
        Trivial.piTensorProductEquiv, Trivial.map]
  refine Representation.Coinvariants.hom_ext <| TensorProduct.ext' fun z u => ?_
  have hz := LinearMap.congr_fun h0 z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz
  change Representation.Coinvariants.mk _ (TensorProduct.assoc R _ _ _
      (tensorDistribTrivialEquiv R V' n ((trivialMapTensorIntertwining g).toLinearMap z) ⊗ₜ[R]
        φ u)) =
    Representation.Coinvariants.mk _ ((((PiTensorProduct.mapIntertwining g).rTensor _).comp
      ((φ.lTensor _).lTensor _))
      (TensorProduct.assoc R _ _ _ (tensorDistribTrivialEquiv R V n z ⊗ₜ[R] u)))
  rw [hz]
  refine TensorProduct.inductionOn (tensorDistribTrivialEquiv R V n z) (fun _ _ => rfl)
    fun _ _ ha hb => by
      simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
      exact congrArg₂ (· + ·) ha hb

end CoinvariantDistrib

section SpechtCoinvariants

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `S`-indexed Specht block submodule `range (ρ_W.asAlgebraHom (S.idempotent k))` of
`(StandardModule R 1)^{⊗ n}`. -/
noncomputable def spechtBlockSubmodule (R : Type*) [CommRing R] {n : ℕ}
    (S : Nat.Partition.TwoRowDefectZero R n) (k : S.indices) :
    _root_.Submodule R (⨂[R] _ : Fin n, StandardModule R 1) :=
  LinearMap.range
    ((PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)).asAlgebraHom
      (S.idempotent k))

theorem spechtBlock_comm (S : Nat.Partition.TwoRowDefectZero R n)
    (o : Option S.indices) (σ : Equiv.Perm (Fin n)) :
    let ρW := PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)
    let p := o.elim (ρW.asAlgebraHom S.complIdempotent) (fun j => ρW.asAlgebraHom (S.idempotent j))
    ρW σ ∘ₗ p = p ∘ₗ ρW σ := by
  intro ρW p
  have hcen : o.elim S.complIdempotent (fun j => S.idempotent j) ∈
      Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) := by
    cases o with
    | none =>
      exact Subalgebra.sub_mem _ (Subalgebra.one_mem _)
        (Subalgebra.sum_mem _ fun j _ => Nat.Partition.spechtCentralIdempotent_mem_center R _ _)
    | some j => exact Nat.Partition.spechtCentralIdempotent_mem_center R _ _
  have hc := congrArg ρW.asAlgebraHom (Subalgebra.mem_center_iff.mp hcen
    (MonoidAlgebra.single σ (1 : R)))
  simp only [map_mul, Representation.asAlgebraHom_single, one_smul] at hc
  have hp_eq : p = ρW.asAlgebraHom (o.elim S.complIdempotent fun j => S.idempotent j) := by
    cases o <;> rfl
  exact hp_eq.symm ▸ hc

/-- Untwisted `S_n`-subrepresentation on `spechtBlockSubmodule R S k`. -/
noncomputable def spechtBlockSubrep (R : Type*) [CommRing R] {n : ℕ}
    (S : Nat.Partition.TwoRowDefectZero R n) (k : S.indices) :
    Representation R (Equiv.Perm (Fin n)) ↥(spechtBlockSubmodule R S k) :=
  (PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)).subrepresentation
    (spechtBlockSubmodule R S k) fun σ _ ⟨w, hw⟩ =>
    ⟨PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n) σ w,
      hw ▸ LinearMap.congr_fun (spechtBlock_comm S (some k) σ).symm w⟩

/-- Canonical `S_n`-equivariant retract of `spechtBlockSubrep R S k` into `L(1)^{⊗ n}`. -/
noncomputable def spechtBlockRetract (R : Type*) [CommRing R] {n : ℕ}
    (S : Nat.Partition.TwoRowDefectZero R n) (k : S.indices) :
    Representation.Retract (spechtBlockSubrep R S k)
      (PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)) where
  sectionMap := ⟨(spechtBlockSubmodule R S k).subtype, fun _ => rfl⟩
  retractMap :=
    ⟨((PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)).asAlgebraHom
      (S.idempotent k)).codRestrict _ fun w => ⟨w, rfl⟩,
      fun σ => LinearMap.ext fun w =>
        Subtype.ext (LinearMap.congr_fun (spechtBlock_comm S (some k) σ).symm w)⟩
  retract_comp_section := by
    have hid : S.idempotent k * S.idempotent k = S.idempotent k :=
      (Nat.Partition.isIdempotentElem_spechtCentralIdempotent R _ _).eq
    refine Representation.IntertwiningMap.ext <| LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨w, hw⟩ := x.2
    change (PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)).asAlgebraHom
      (S.idempotent k) x.1 = x.1
    rw [← hw, ← Module.End.mul_apply, ← map_mul, hid]

/-- Untwisted `S_n`-equivariant retract of `spechtBlockSubrep R S k` into
`free R S_n (Fin n → Fin 2)`. -/
noncomputable def spechtBlockFreeRetract (S : Nat.Partition.TwoRowDefectZero R n) (k : S.indices) :
    Representation.Retract (spechtBlockSubrep R S k)
      (Representation.free R (Equiv.Perm (Fin n)) (Fin n → Fin 2)) := by
  let μ := Nat.Partition.twoRowPartition n k.1 (S.two_mul_le k.1 k.2)
  have hμ : IsUnit (μ.hookProd : R) := S.isUnit_hookProd k.1 k.2
  let ρW := PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)
  let ρY := Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n))
    (Ideal.span {μ.youngSymmetrizerRing R} : Ideal (MonoidAlgebra R (Equiv.Perm (Fin n))))
  have hact : (spechtBlockSubrep R S k).asAlgebraHom (μ.spechtCentralIdempotent R hμ) = 1 := by
    have hsub : ∀ a (x : ↥(spechtBlockSubmodule R S k)),
        ((spechtBlockSubrep R S k).asAlgebraHom a x : ⨂[R] _ : Fin n, StandardModule R 1) =
          ρW.asAlgebraHom a x.1 := fun a =>
      MonoidAlgebra.induction_linear a (fun _ => by simp)
        (fun _ _ h₁ h₂ x => by
          simp only [map_add, LinearMap.add_apply, _root_.Submodule.coe_add, h₁, h₂])
        (fun _ _ _ => by simp [Representation.asAlgebraHom_single]; rfl)
    refine LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨w, hw⟩ := x.2
    rw [hsub, Module.End.one_apply, ← hw, ← Module.End.mul_apply, ← map_mul,
      Nat.Partition.TwoRowDefectZero.idempotent,
      (Nat.Partition.isIdempotentElem_spechtCentralIdempotent R _ _).eq]
  let rT : Representation.Retract
      (Representation.trivial R (Equiv.Perm (Fin n)) ↥(spechtBlockSubmodule R S k))
      (Representation.trivial R (Equiv.Perm (Fin n)) (⨂[R] _ : Fin n, StandardModule R 1)) :=
    ⟨⟨(spechtBlockRetract R S k).sectionMap.toLinearMap, fun _ => rfl⟩,
     ⟨(spechtBlockRetract R S k).retractMap.toLinearMap, fun _ => rfl⟩,
     Representation.IntertwiningMap.ext <| LinearMap.ext fun x =>
       LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
         (spechtBlockRetract R S k).retract_comp_section) x⟩
  let bW : Module.Basis (Fin n → Fin 2) R (⨂[R] _ : Fin n, StandardModule R 1) :=
    Basis.piTensorProduct fun _ : Fin n =>
      (Pi.basisFun R (Fin 2)).map (StandardModule.equiv R 1).symm
  exact ((Nat.Partition.retract_of_asAlgebraHom_spechtCentralIdempotent hμ hact).comp
    ((Representation.Retract.refl ρY).tensor rT)).comp
    (Representation.Retract.idealSpanOfQuasiIdempotentTprodFree (κ := (μ.hookProd : R))
      (by rw [Nat.cast_smul_eq_nsmul]; exact Nat.Partition.youngSymmetrizerRing_mul_self R μ) hμ
      (Representation.trivial R (Equiv.Perm (Fin n)) _) bW)

section CoinvariantBlock

variable {V U : Type*} [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- The `k`-th Casimir generalized eigenspace of `Coinvariants ((Trivial V ⊗ L(1))^{⊗ n} ⊗ ρU)`. -/
noncomputable abbrev coinvariantsCasimirBlock
    (ρU : Representation R (Equiv.Perm (Fin n)) U) (k : ℕ) :=
  (casimir R (M := Representation.Coinvariants ((PiTensorProduct.reindexRepresentation R
    (Trivial V ⊗[R] StandardModule R 1) (Fin n)).tprod ρU))).maxGenEigenspace
    ((((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : R)

variable (S : Nat.Partition.TwoRowDefectZero R n) {c₀ : R} (hsep : S.ComplSep c₀)
  (ρU : Representation R (Equiv.Perm (Fin n)) U)
include hsep

private theorem spechtOptionProj_sum_and_kill :
    let ρW := PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)
    let casCoinv : Module.End R (Representation.Coinvariants
        ((PiTensorProduct.reindexRepresentation R V (Fin n)).tprod (ρW.tprod ρU))) :=
      Representation.Coinvariants.map _ _ (((casimirIntertwining R n).rTensor ρU).lTensor _)
    let μo : Option S.indices → R := fun o =>
      o.elim c₀ (fun j => ((((n : ℤ) - 2 * (j.1 : ℤ) + 1) ^ 2 : ℤ) : R))
    let q : Option S.indices → Module.End R (Representation.Coinvariants
        ((PiTensorProduct.reindexRepresentation R V (Fin n)).tprod (ρW.tprod ρU))) := fun o =>
      Representation.Coinvariants.map _ _
        ((({ toLinearMap := o.elim (ρW.asAlgebraHom S.complIdempotent)
               (fun j => ρW.asAlgebraHom (S.idempotent j))
             isIntertwining' := fun σ => (spechtBlock_comm S o σ).symm } :
            Representation.IntertwiningMap ρW ρW).rTensor ρU).lTensor _)
    (∑ o : Option S.indices, q o = 1) ∧
    (Pairwise fun i j : Option S.indices => IsUnit (μo i - μo j)) ∧
    ∀ o : Option S.indices,
      ((casCoinv - μo o • 1) ^ ((casimir_specht_option_annihilate S c₀ hsep).choose o)) ∘ₗ
        q o = 0 := by
  classical
  intro ρW casCoinv μo q
  obtain ⟨hp_sum, hunit, hkillW⟩ := (casimir_specht_option_annihilate S c₀ hsep).choose_spec
  let W := ⨂[R] _ : Fin n, StandardModule R 1
  refine ⟨Representation.Coinvariants.tprod_tprod_hom_ext fun v w u => by
      have hpw : ∑ o : Option S.indices,
          o.elim (ρW.asAlgebraHom S.complIdempotent) (fun j => ρW.asAlgebraHom (S.idempotent j)) w =
          w := by simpa [LinearMap.sum_apply] using LinearMap.congr_fun hp_sum w
      have hsum_apply : (∑ o : Option S.indices, q o)
          (Representation.Coinvariants.mk _ (v ⊗ₜ[R] (w ⊗ₜ[R] u))) =
          ∑ o : Option S.indices, Representation.Coinvariants.mk _
            (v ⊗ₜ[R] (o.elim (ρW.asAlgebraHom S.complIdempotent)
              (fun j => ρW.asAlgebraHom (S.idempotent j)) w ⊗ₜ[R] u)) := by
        simp [q, LinearMap.sum_apply, Representation.Coinvariants.map_mk]
      rw [Module.End.one_apply, hsum_apply, ← map_sum, ← TensorProduct.tmul_sum,
        ← TensorProduct.sum_tmul, hpw],
    hunit, fun o => Representation.Coinvariants.tprod_tprod_hom_ext fun v w u => by
      have hpow : ∀ (m : ℕ) (x : W), ((casCoinv - μo o • 1) ^ m)
          (Representation.Coinvariants.mk _ (v ⊗ₜ[R] (x ⊗ₜ[R] u))) =
          Representation.Coinvariants.mk _
            (v ⊗ₜ[R] ((((casimir R (M := W) - μo o • 1) ^ m) x) ⊗ₜ[R] u)) := fun m => by
        induction m with
        | zero => intro x; rfl
        | succ m ihm =>
          intro x
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihm]
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub]
          rw [← map_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          rfl
      have hq_mk : q o (Representation.Coinvariants.mk _ (v ⊗ₜ[R] (w ⊗ₜ[R] u))) =
          Representation.Coinvariants.mk _ (v ⊗ₜ[R] (o.elim (ρW.asAlgebraHom S.complIdempotent)
            (fun j => ρW.asAlgebraHom (S.idempotent j)) w ⊗ₜ[R] u)) := rfl
      rw [LinearMap.comp_apply, LinearMap.zero_apply, hq_mk, hpow]
      have hkw := LinearMap.congr_fun (hkillW o) w
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hkw
      rw [show ((casimir R (M := W) - μo o • 1) ^
            (casimir_specht_option_annihilate S c₀ hsep).choose o)
          (o.elim (ρW.asAlgebraHom S.complIdempotent)
            (fun j => ρW.asAlgebraHom (S.idempotent j)) w) = 0 from hkw,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]⟩

/-- Universal Casimir polynomial annihilation on `Coinvariants ((Trivial V ⊗ L(1))^{⊗ n} ⊗ ρU)`,
with polynomial independent of `V` and `ρU`. -/
theorem aeval_casimir_coinvariants_eq_zero :
    Polynomial.aeval (casimir R (M := Representation.Coinvariants
        ((PiTensorProduct.reindexRepresentation R
          (Trivial V ⊗[R] StandardModule R 1) (Fin n)).tprod ρU)))
      (∏ o : Option S.indices,
        (Polynomial.X - Polynomial.C (o.elim c₀ fun j =>
          ((((n : ℤ) - 2 * (j.1 : ℤ) + 1) ^ 2 : ℤ) : R))) ^
          ((casimir_specht_option_annihilate S c₀ hsep).choose o)) = 0 := by
  obtain ⟨hsum_q, _, hkill_q⟩ := spechtOptionProj_sum_and_kill (V := V) S hsep ρU
  have hzero := Module.End.aeval_prod_pow_eq_zero_of_sum_eq_one _ hsum_q hkill_q
  refine LinearMap.ext fun z => (coinvariantsTensorDistribEquiv R V ρU).injective ?_
  rw [LinearMap.zero_apply, map_zero]
  change ((coinvariantsTensorDistribEquiv R V ρU).toLinearMap ∘ₗ _) z = 0
  rw [Module.End.aeval_comp_of_comm (coinvariantsTensorDistribEquiv_casimir (R := R) (V := V) ρU),
    LinearMap.comp_apply, hzero, LinearMap.zero_apply]

/-- Explicit canonical ring-level Casimir–Specht coinvariant block equivalence
for arbitrary `ρU`. -/
noncomputable def coinvariantsCasimirBlockEquiv (k : S.indices) :
    ↥(coinvariantsCasimirBlock (V := V) ρU k.1) ≃ₗ[R]
      Representation.Coinvariants
        ((PiTensorProduct.reindexRepresentation R V (Fin n)).tprod
          ((spechtBlockSubrep R S k).tprod ρU)) := by
  classical
  let ρV := PiTensorProduct.reindexRepresentation R V (Fin n)
  let ρW := PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)
  let rU := (spechtBlockRetract R S k).tensor (Representation.Retract.refl ρU)
  obtain ⟨hsum_q, hunit, hkill_q⟩ := spechtOptionProj_sum_and_kill (V := V) S hsep ρU
  let qk : Module.End R (Representation.Coinvariants (ρV.tprod (ρW.tprod ρU))) :=
    Representation.Coinvariants.map _ _
      ((({ toLinearMap := (some k).elim (ρW.asAlgebraHom S.complIdempotent)
             (fun j => ρW.asAlgebraHom (S.idempotent j))
           isIntertwining' := fun σ => (spechtBlock_comm S (some k) σ).symm } :
          Representation.IntertwiningMap ρW ρW).rTensor ρU).lTensor ρV)
  have hRI := rU.coinvariantsRetractionOf_comp_sectionOf ρV
  have hIR : rU.coinvariantsSectionOf ρV ∘ₗ rU.coinvariantsRetractionOf ρV = qk :=
    Representation.Coinvariants.tprod_tprod_hom_ext fun _ _ _ => rfl
  let eSub : ↥(coinvariantsCasimirBlock (V := V) ρU k.1) ≃ₗ[R] ↥(LinearMap.range qk) :=
    (maxGenEigenspaceEquivOfSurjective (coinvariantsTensorDistribEquiv R V ρU).surjective
      (coinvariantsTensorDistribEquiv_casimir ρU)
      (c₂ := ((((n : ℤ) - 2 * (k.1 : ℤ) + 1) ^ 2 : ℤ) : R) - 1) (by simp)
      (by rw [LinearEquiv.ker]; exact bot_le)).trans
    (LinearEquiv.ofEq _ _ (maxGenEigenspace_eq_range_of_sum_eq_one _ hsum_q hunit hkill_q (some k)))
  let eRange : ↥(LinearMap.range qk) ≃ₗ[R]
      Representation.Coinvariants (ρV.tprod ((spechtBlockSubrep R S k).tprod ρU)) :=
    LinearEquiv.ofLinearMap (rU.coinvariantsRetractionOf ρV ∘ₗ (LinearMap.range qk).subtype)
      ((rU.coinvariantsSectionOf ρV).codRestrict (LinearMap.range qk) fun z =>
        ⟨rU.coinvariantsSectionOf ρV z, by
          rw [← LinearMap.comp_apply, ← hIR, LinearMap.comp_assoc, hRI, LinearMap.comp_id]⟩)
      (LinearMap.ext fun z => LinearMap.congr_fun hRI z)
      (LinearMap.ext fun x => Subtype.ext <| by
        obtain ⟨w, hw⟩ := x.2
        change rU.coinvariantsSectionOf ρV (rU.coinvariantsRetractionOf ρV x.1) = x.1
        rw [← hw, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← hIR, LinearMap.comp_assoc,
          ← LinearMap.comp_assoc (rU.coinvariantsRetractionOf ρV), hRI, LinearMap.id_comp, hIR])
  exact eSub.trans eRange

@[simp]
theorem coinvariantsCasimirBlockEquiv_apply (k : S.indices)
    (x : ↥(coinvariantsCasimirBlock (V := V) ρU k.1)) :
    coinvariantsCasimirBlockEquiv (V := V) S hsep ρU k x =
      ((spechtBlockRetract R S k).tensor (Representation.Retract.refl ρU)).coinvariantsRetractionOf
        (PiTensorProduct.reindexRepresentation R V (Fin n))
        (coinvariantsTensorDistribEquiv R V ρU x.1) :=
  rfl

end CoinvariantBlock

section Bifunctorial

variable {V V' U U' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
  {ρU : Representation R (Equiv.Perm (Fin n)) U}
  {ρU' : Representation R (Equiv.Perm (Fin n)) U'}

/-- The bifunctorial map on `Coinvariants ((Trivial V ⊗ L(1))^{⊗ n} ⊗ ρU)` induced by
`g : V →ₗ[R] V'` and `φ : IntertwiningMap ρU ρU'` is a `Dist(SL₂)`-homomorphism. -/
theorem coinvariants_trivialMapTensor_isHom
    (g : V →ₗ[R] V') (φ : Representation.IntertwiningMap ρU ρU') :
    IsHom R (Representation.Coinvariants.map _ _
      (((trivialMapTensorIntertwining g).rTensor ρU').comp
        (φ.lTensor (PiTensorProduct.reindexRepresentation R
          (Trivial V ⊗[R] StandardModule R 1) (Fin n))))) :=
  coinvariantsTprod_map_isHom (fun σ => PiTensorProduct.reindex_isHom σ)
    (fun σ => PiTensorProduct.reindex_isHom σ)
    (PiTensorProduct.map_isHom fun _ =>
      TensorProduct.map_isHom (Trivial.map_isHom g) IsHom.id)
    (((trivialMapTensorIntertwining g).rTensor ρU').comp
      (φ.lTensor (PiTensorProduct.reindexRepresentation R
        (Trivial V ⊗[R] StandardModule R 1) (Fin n))))
    (TensorProduct.ext' fun _ _ => rfl)

/-- Simultaneous naturality of `coinvariantsCasimirBlockEquiv` in both `g : V →ₗ[R] V'` and
`φ : IntertwiningMap ρU ρU'`. -/
theorem coinvariantsCasimirBlockEquiv_natural
    (S : Nat.Partition.TwoRowDefectZero R n) {c₀ : R} (hsep : S.ComplSep c₀) (k : S.indices)
    (g : V →ₗ[R] V') (φ : Representation.IntertwiningMap ρU ρU') :
    let T := ((trivialMapTensorIntertwining g).rTensor ρU').comp
      (φ.lTensor (PiTensorProduct.reindexRepresentation R
        (Trivial V ⊗[R] StandardModule R 1) (Fin n)))
    let UMap := ((PiTensorProduct.mapIntertwining g).rTensor
      ((spechtBlockSubrep R S k).tprod ρU')).comp
      ((φ.lTensor (spechtBlockSubrep R S k)).lTensor
        (PiTensorProduct.reindexRepresentation R V (Fin n)))
    (coinvariantsCasimirBlockEquiv (V := V') S hsep ρU' k).toLinearMap ∘ₗ
        (Representation.Coinvariants.map _ _ T).restrict
          (p := coinvariantsCasimirBlock (V := V) ρU k.1)
          (q := coinvariantsCasimirBlock (V := V') ρU' k.1)
          (mapsTo_maxGenEigenspace_of_intertwine
            (coinvariants_trivialMapTensor_isHom g φ).map_casimir _) =
      Representation.Coinvariants.map _ _ UMap ∘ₗ
        (coinvariantsCasimirBlockEquiv (V := V) S hsep ρU k).toLinearMap := by
  intro T UMap
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun (coinvariantsTensorDistribEquiv_natural g φ) x.1
  have h2 : ((spechtBlockRetract R S k).tensor (.refl ρU')).coinvariantsRetractionOf _ ∘ₗ
        Representation.Coinvariants.map _ _
          (((PiTensorProduct.mapIntertwining g).rTensor _).comp ((φ.lTensor _).lTensor _)) =
      Representation.Coinvariants.map _ _ UMap ∘ₗ
        ((spechtBlockRetract R S k).tensor (.refl ρU)).coinvariantsRetractionOf _ :=
    Representation.Coinvariants.tprod_tprod_hom_ext fun _ _ _ => rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    coinvariantsCasimirBlockEquiv_apply, LinearMap.restrict_apply]
  exact (congrArg _ h1).trans (LinearMap.congr_fun h2 (coinvariantsTensorDistribEquiv R V ρU x.1))

end Bifunctorial

end SpechtCoinvariants

/-- Ring-level coinvariant quotient datum `q : Coinvariants ((Trivial V ⊗ L(1))^{⊗ n} ⊗ ρU) →ₗ[R] Q`
whose kernel lies in `maxGenEigenspace c₀` and which intertwines `g` with `T`. -/
structure CoinvariantsQuotDatum {R V U Q : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] [AddCommGroup Q] [Module R Q] [DistSl2Module R Q]
    {n : ℕ} (ρU : Representation R (Equiv.Perm (Fin n)) U) (c₀ : R)
    (g : Module.End R V) (T : Module.End R Q) where
  q : Representation.Coinvariants ((PiTensorProduct.reindexRepresentation R
    (Trivial V ⊗[R] StandardModule R 1) (Fin n)).tprod ρU) →ₗ[R] Q
  surjective : Function.Surjective q
  isHom : IsHom R q
  ker_le : LinearMap.ker q ≤ (casimir R).maxGenEigenspace c₀
  intertwine : q ∘ₗ Representation.Coinvariants.map _ _
    ((trivialMapTensorIntertwining g).rTensor ρU) = T ∘ₗ q

end DistSl2
