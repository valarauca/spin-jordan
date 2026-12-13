/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.Symmetric.TwoRowPCore
import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison

/-!
# Defect-0 Projectivity, Ring Young Symmetrizers, Central Casimir Element, and Central Characters

1. Universal finite-group conjugate-sum retract (`Representation.Retract.ofConjSumIsUnit`),
   basis-free projectivity (`Representation.projective_asModule_of_conjSumIsUnit`), and explicit
   free retract (`Representation.Retract.free_of_conjSumIsUnit`) over arbitrary `[CommSemiring R]`
   and finite group `G`, assuming only invertibility of the conjugate-sum action.
2. Unified `[Ring R]`-parameterized Young symmetrizers (`TauCeti.YoungTableau.youngSymmetrizerRing`,
   `Nat.Partition.youngSymmetrizerRing`), quasi-idempotence, conjugate-sum identity, and defect-0
   Specht retract/projectivity specializations.
3. Order-free central `Nat.Partition.casimirElement` over `[Ring R]` and `[Fintype ι]`
   `[DecidableEq ι]`, plus `Nat.Partition.mul_youngSymmetrizerRing_eq_centralCharacter_smul`.
-/

open scoped MonoidAlgebra TensorProduct

/-! ### Section 1: Universal Conjugate-Sum Retract & Projectivity -/

namespace Representation

section ConjSumRetract

variable {R G M : Type*} [CommSemiring R] [Group G] [Fintype G] [AddCommMonoid M] [Module R M]
  {ρ : Representation R G M} {y : MonoidAlgebra R G}
  (hu : IsUnit (ρ.asAlgebraHom
    (∑ σ : G, MonoidAlgebra.single σ⁻¹ (1 : R) * y * MonoidAlgebra.single σ (1 : R))))

/-- Universal conjugate-sum retract: if `∑ σ : G, [σ⁻¹] * y * [σ]` acts as a unit on `ρ`, then `ρ`
is a `G`-equivariant retract of `R[G] y ⊗_R trivial(M)`. -/
noncomputable def Retract.ofConjSumIsUnit :
    Retract ρ ((ofModule' (k := R) (G := G)
      (Ideal.span {y} : Ideal (MonoidAlgebra R G))).tprod (trivial R G M)) := by
  let z := ∑ σ : G, MonoidAlgebra.single σ⁻¹ (1 : R) * y * MonoidAlgebra.single σ (1 : R)
  let u : (Module.End R M)ˣ := hu.unit
  have hcomm : ∀ g : G, Commute (ρ g) (u : Module.End R M) := fun g => by
    have hz : MonoidAlgebra.single g (1 : R) * z = z * MonoidAlgebra.single g (1 : R) :=
      Subalgebra.mem_center_iff.mp (MonoidAlgebra.sum_conj_mem_center y) _
    have h := congrArg ρ.asAlgebraHom hz
    simpa [u, z, map_mul, map_sum, Representation.asAlgebraHom_single, Commute, SemiconjBy] using h
  have hcomm_inv : ∀ g : G, (↑u⁻¹ : Module.End R M) ∘ₗ ρ g = ρ g ∘ₗ (↑u⁻¹ : Module.End R M) :=
    fun g => by
      have h := congrArg (fun f : Module.End R M => (↑u⁻¹ : Module.End R M) * f * ↑u⁻¹)
        (hcomm g).eq
      simp only [mul_assoc, Units.mul_inv, mul_one] at h
      rw [← mul_assoc (↑u⁻¹ : Module.End R M), Units.inv_mul, one_mul] at h
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp] at h
      exact h
  refine
    { sectionMap :=
        { toLinearMap := ∑ σ : G,
            (TensorProduct.mk R
              (Ideal.span {y} : Ideal (MonoidAlgebra R G)) M
              ⟨MonoidAlgebra.single σ⁻¹ (1 : R) * y, Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩⟩) ∘ₗ
              (ρ σ ∘ₗ (↑u⁻¹ : Module.End R M))
          isIntertwining' := fun g => LinearMap.ext fun m => by
            simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
              TensorProduct.mk_apply, tprod_apply, TensorProduct.map_tmul, trivial_apply,
              TauCeti.Representation.ofModule'_apply]
            have hinv : (↑u⁻¹ : Module.End R M) (ρ g m) = ρ g ((↑u⁻¹ : Module.End R M) m) :=
              LinearMap.congr_fun (hcomm_inv g) m
            rw [hinv]
            refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun σ => ?_
            simp only [Equiv.coe_mulRight, ← Module.End.mul_apply]
            congr 1
            · apply Subtype.ext
              simp only [SetLike.val_smul, smul_eq_mul, mul_inv_rev, ← mul_assoc,
                MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel, one_mul]
            · rw [map_mul, mul_assoc] }
      retractMap :=
        { toLinearMap := TensorProduct.lift
            { toFun := fun a => ρ.asAlgebraHom a.1
              map_add' := fun a b => map_add ρ.asAlgebraHom a.1 b.1
              map_smul' := fun r a => map_smul ρ.asAlgebraHom r a.1 }
          isIntertwining' := fun g => TensorProduct.ext' fun a m => by
            simp only [LinearMap.comp_apply, tprod_apply, TensorProduct.map_tmul, trivial_apply,
              TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
              TauCeti.Representation.ofModule'_apply]
            change ρ.asAlgebraHom (MonoidAlgebra.single g (1 : R) * a.1) m =
              ρ g (ρ.asAlgebraHom a.1 m)
            rw [map_mul, Representation.asAlgebraHom_single, one_smul, Module.End.mul_apply] }
      retract_comp_section := IntertwiningMap.ext <| LinearMap.ext fun m => by
        rw [IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        simp_rw [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.lift.tmul,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hsum : ∑ σ : G, ρ.asAlgebraHom (MonoidAlgebra.single σ⁻¹ (1 : R) * y)
            (ρ σ ((↑u⁻¹ : Module.End R M) m)) = ρ.asAlgebraHom z ((↑u⁻¹ : Module.End R M) m) := by
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [map_mul, Representation.asAlgebraHom_single, one_smul, Module.End.mul_apply]
        rw [hsum]
        exact LinearMap.congr_fun u.mul_inv m }

include hu in
/-- Basis-free projectivity: if `M` is `R`-projective, `y` is quasi-idempotent, and the conjugate
sum of `y` acts as a unit on `ρ`, then `ρ.asModule` is `R[G]`-projective. -/
theorem projective_asModule_of_conjSumIsUnit [Module.Projective R M] {κ : R}
    (hy : y * y = κ • y) (hκ : IsUnit κ) :
    Module.Projective (MonoidAlgebra R G) ρ.asModule := by
  have : Module.Projective (MonoidAlgebra R G)
      (ofModule' (k := R) (G := G) (Ideal.span {y} : Ideal (MonoidAlgebra R G))).asModule :=
    (Retract.idealSpanOfQuasiIdempotent hy hκ).projective_asModule
  have : Module.Projective (MonoidAlgebra R G)
      ((ofModule' (k := R) (G := G)
        (Ideal.span {y} : Ideal (MonoidAlgebra R G))).tprod (trivial R G M)).asModule :=
    projective_asModule_tprod _ _
  exact (Retract.ofConjSumIsUnit hu).projective_asModule

include hu in
/-- Explicit free retract: if `M` has an `R`-basis `b`, `y` is quasi-idempotent, and the conjugate
sum of `y` acts as a unit on `ρ`, then `ρ` retracts into `free R G α`. -/
noncomputable def Retract.free_of_conjSumIsUnit {α : Type*} {κ : R}
    (hy : y * y = κ • y) (hκ : IsUnit κ) (b : Module.Basis α R M) : Retract ρ (free R G α) :=
  (Retract.ofConjSumIsUnit hu).comp
    (Retract.idealSpanOfQuasiIdempotentTprodFree hy hκ (trivial R G M) b)

end ConjSumRetract

end Representation

/-! ### Section 2: Unified `[Ring R]` Young Symmetrizers & Defect-0 Specht Projectivity -/

namespace TauCeti.YoungTableau

section RingSymmetrizer

variable (R : Type*) [Ring R] {D : YoungDiagram} (t : TauCeti.YoungTableau D)

/-- Row symmetrizer `∑ p ∈ rowSubgroup t, [p]` over an arbitrary `[Ring R]`. -/
noncomputable def rowSymmetrizerRing : MonoidAlgebra R (Equiv.Perm (Fin D.card)) :=
  open scoped Classical in
  ∑ p : t.rowSubgroup, MonoidAlgebra.single p.1 (1 : R)

/-- Column antisymmetrizer `∑ q ∈ colSubgroup t, sign(q) [q]` over an arbitrary `[Ring R]`. -/
noncomputable def columnAntisymmetrizerRing : MonoidAlgebra R (Equiv.Perm (Fin D.card)) :=
  open scoped Classical in
  ∑ q : t.colSubgroup, MonoidAlgebra.single q.1 ((Equiv.Perm.sign q.1 : ℤ) : R)

/-- Young symmetrizer `a_t * b_t` over an arbitrary `[Ring R]`. -/
noncomputable def youngSymmetrizerRing : MonoidAlgebra R (Equiv.Perm (Fin D.card)) :=
  rowSymmetrizerRing R t * columnAntisymmetrizerRing R t

theorem mapRingHom_youngSymmetrizerRing {S : Type*} [Ring S] (f : R →+* S) :
    MonoidAlgebra.mapRingHom (Equiv.Perm (Fin D.card)) f (t.youngSymmetrizerRing R) =
      t.youngSymmetrizerRing S := by
  simp only [youngSymmetrizerRing, rowSymmetrizerRing, columnAntisymmetrizerRing, map_mul,
    map_sum, MonoidAlgebra.mapRingHom_single, map_one, map_intCast]

theorem youngSymmetrizerRing_rat_eq : t.youngSymmetrizerRing ℚ = t.youngSymmetrizer := by
  classical
  rw [youngSymmetrizerRing, TauCeti.YoungTableau.youngSymmetrizer_def,
    TauCeti.YoungTableau.rowSymmetrizer_def, TauCeti.YoungTableau.columnAntisymmetrizer_def,
    rowSymmetrizerRing, columnAntisymmetrizerRing]
  congr 1
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun q _ => by
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]

end RingSymmetrizer

end TauCeti.YoungTableau

namespace Nat.Partition

section RingYoungSymmetrizer

/-- Canonical Young symmetrizer for a partition `μ : n.Partition` over an arbitrary `[Ring R]`. -/
noncomputable def youngSymmetrizerRing (R : Type*) [Ring R] {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  MonoidAlgebra.mapDomainRingHom R
    (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom.toMonoidHom
    (TauCeti.YoungTableau.youngSymmetrizerRing R
      (TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau)

theorem mapRingHom_youngSymmetrizerRing {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) f (μ.youngSymmetrizerRing R) =
      μ.youngSymmetrizerRing S := by
  have hcomm : ∀ (x : MonoidAlgebra R (Equiv.Perm (Fin (YoungDiagram.ofPartition μ).card))),
      MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) f
        (MonoidAlgebra.mapDomainRingHom R
          (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom.toMonoidHom x) =
      MonoidAlgebra.mapDomainRingHom S
        (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom.toMonoidHom
        (MonoidAlgebra.mapRingHom _ f x) := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single g r => simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rw [youngSymmetrizerRing, youngSymmetrizerRing, hcomm,
    TauCeti.YoungTableau.mapRingHom_youngSymmetrizerRing]

theorem youngSymmetrizerRing_rat_eq {n : ℕ} (μ : n.Partition) :
    μ.youngSymmetrizerRing ℚ = μ.youngSymmetrizer ℚ := by
  rw [youngSymmetrizerRing, Nat.Partition.youngSymmetrizer_def,
    TauCeti.YoungTableau.youngSymmetrizerRing_rat_eq]
  have heq : TauCeti.YoungTableau.youngSymmetrizerOver ℚ
      (TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau =
      (TauCeti.StandardYoungTableau.rowSuperstandard
        (YoungDiagram.ofPartition μ)).toTableau.youngSymmetrizer := by
    simp [TauCeti.YoungTableau.youngSymmetrizerOver]
  rw [heq]
  induction (TauCeti.StandardYoungTableau.rowSuperstandard
      (YoungDiagram.ofPartition μ)).toTableau.youngSymmetrizer
      using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g r => simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- Quasi-idempotence `y_μ * y_μ = hookProd(μ) • y_μ` over any `[Ring R]`. -/
theorem youngSymmetrizerRing_mul_self (R : Type*) [Ring R] {n : ℕ} (μ : n.Partition) :
    μ.youngSymmetrizerRing R * μ.youngSymmetrizerRing R =
      (μ.hookProd : ℕ) • μ.youngSymmetrizerRing R := by
  have hℤ : μ.youngSymmetrizerRing ℤ * μ.youngSymmetrizerRing ℤ =
      (μ.hookProd : ℕ) • μ.youngSymmetrizerRing ℤ := by
    have hℚ := Nat.Partition.youngSymmetrizer_mul_self μ ℚ
    have hdiv : (n.factorial : ℚ) / (Module.finrank ℚ (TauCeti.spechtModule μ) : ℚ) =
        (μ.hookProd : ℚ) := by
      rw [div_eq_iff (Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos μ).ne'),
        ← Nat.cast_mul, mul_comm, finrank_spechtModule_mul_hookProd]
    rw [← youngSymmetrizerRing_rat_eq, Algebra.algebraMap_self, RingHom.id_apply, hdiv] at hℚ
    ext σ
    apply Int.cast_injective (α := ℚ)
    have h := congrArg (fun x : MonoidAlgebra ℚ (Equiv.Perm (Fin n)) => x.coeff σ) hℚ
    rw [← mapRingHom_youngSymmetrizerRing (Int.castRingHom ℚ) μ, ← map_mul,
      MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom, smul_eq_mul,
      ← Int.cast_natCast μ.hookProd, ← Int.cast_mul] at h
    rw [MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
    exact h
  simpa [mapRingHom_youngSymmetrizerRing, map_mul, map_nsmul] using
    congrArg (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R)) hℤ

/-- Conjugate-sum identity `hookProd(μ) • z_μ = ∑ σ, [σ⁻¹] * y_μ * [σ]` over any `[Ring R]`. -/
theorem hookProd_smul_spechtCentral_eq_sum_conj (R : Type*) [Ring R] {n : ℕ} (μ : n.Partition) :
    (μ.hookProd : ℕ) •
        MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R) μ.spechtCentralInt =
      ∑ σ : Equiv.Perm (Fin n),
        MonoidAlgebra.single σ⁻¹ (1 : R) * μ.youngSymmetrizerRing R *
          MonoidAlgebra.single σ (1 : R) := by
  have hℤ : (μ.hookProd : ℕ) • μ.spechtCentralInt =
      ∑ σ : Equiv.Perm (Fin n),
        MonoidAlgebra.single σ⁻¹ (1 : ℤ) * μ.youngSymmetrizerRing ℤ *
          MonoidAlgebra.single σ (1 : ℤ) := by
    let D := YoungDiagram.ofPartition μ
    let eFin : Fin D.card ≃ Fin n := finCongr (YoungDiagram.card_ofPartition μ)
    let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
    ext g
    apply Int.cast_injective (α := ℚ)
    have hfac := TauCeti.YoungTableau.factorial_mul_char_spechtSubrepresentation t
      (eFin.symm.permCongr g)
    have hdim : Module.finrank ℚ ↥(TauCeti.spechtSubrepresentation D).toSubmodule =
        Module.finrank ℚ (TauCeti.spechtModule μ) :=
      (TauCeti.finrank_spechtSubrepresentation D).trans (TauCeti.finrank_spechtModule μ).symm
    have hcard : (D.card.factorial : ℚ) = (n.factorial : ℚ) := by
      rw [YoungDiagram.card_ofPartition μ]
    have hchar : (TauCeti.spechtSubrepresentation D).toRepresentation.character
        (eFin.symm.permCongr g) = (TauCeti.spechtChar μ g⁻¹ : ℚ) := by
      rw [spechtChar_inv, TauCeti.spechtChar_cast, TauCeti.character_spechtModule_apply]
      congr 1
    have hsum : ∑ τ : Equiv.Perm (Fin D.card),
          t.youngSymmetrizer.coeff (τ * eFin.symm.permCongr g * τ⁻¹) =
        ∑ σ : Equiv.Perm (Fin n),
          (μ.youngSymmetrizerRing ℚ).coeff (σ * g * σ⁻¹) := by
      refine Fintype.sum_equiv eFin.permCongrHom.toEquiv _ _ fun τ => ?_
      have hy : μ.youngSymmetrizerRing ℚ =
          MonoidAlgebra.domCongr ℚ ℚ eFin.permCongrHom t.youngSymmetrizer := by
        rw [youngSymmetrizerRing_rat_eq, Nat.Partition.youngSymmetrizer_def]
        exact congrArg (MonoidAlgebra.domCongr ℚ ℚ eFin.permCongrHom) (by
          simp [TauCeti.YoungTableau.youngSymmetrizerOver, t, D])
      have hconj : eFin.permCongrHom.toEquiv τ * g * (eFin.permCongrHom.toEquiv τ)⁻¹ =
          eFin.permCongrHom (τ * eFin.symm.permCongr g * τ⁻¹) := by
        change eFin.permCongrHom τ * g * (eFin.permCongrHom τ)⁻¹ = _
        rw [map_mul, map_mul, map_inv]
        congr 2
      rw [hy, hconj, MonoidAlgebra.coeff_domCongr, MulEquiv.symm_apply_apply]
    rw [hcard, hdim, hchar, hsum, ← finrank_spechtModule_mul_hookProd μ, Nat.cast_mul,
      mul_assoc] at hfac
    have hcancel := mul_left_cancel₀
      (Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos μ).ne') hfac
    have hcoeff_rhs : ((∑ σ : Equiv.Perm (Fin n),
          MonoidAlgebra.single σ⁻¹ (1 : ℤ) * μ.youngSymmetrizerRing ℤ *
            MonoidAlgebra.single σ (1 : ℤ)).coeff g : ℚ) =
        ∑ σ : Equiv.Perm (Fin n), (μ.youngSymmetrizerRing ℚ).coeff (σ * g * σ⁻¹) := by
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
        inv_inv, mul_one, one_mul, ← mapRingHom_youngSymmetrizerRing (Int.castRingHom ℚ) μ,
        MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom, mul_assoc]
    rw [hcoeff_rhs, ← hcancel, MonoidAlgebra.coeff_smul_apply, spechtCentralInt,
      MonoidAlgebra.coeff_charSum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  simpa [mapRingHom_youngSymmetrizerRing, map_nsmul, map_sum, map_mul,
    MonoidAlgebra.mapRingHom_single] using
    congrArg (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R)) hℤ

end RingYoungSymmetrizer

section DefectZeroSpecht

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} {μ : n.Partition}
  (hμ : IsUnit (μ.hookProd : R)) {ρ : Representation R (Equiv.Perm (Fin n)) M}

private theorem isUnit_asAlgebraHom_sum_conj_youngSymmetrizerRing
    (hρ : ρ.asAlgebraHom (μ.spechtCentralIdempotent R hμ) = 1) :
    IsUnit (ρ.asAlgebraHom
      (∑ σ : Equiv.Perm (Fin n),
        MonoidAlgebra.single σ⁻¹ (1 : R) * μ.youngSymmetrizerRing R *
          MonoidAlgebra.single σ (1 : R))) := by
  have heq : ∑ σ : Equiv.Perm (Fin n),
        MonoidAlgebra.single σ⁻¹ (1 : R) * μ.youngSymmetrizerRing R *
          MonoidAlgebra.single σ (1 : R) =
      ((μ.hookProd : R) ^ 2) • μ.spechtCentralIdempotent R hμ := by
    rw [← hookProd_smul_spechtCentral_eq_sum_conj R μ, spechtCentralIdempotent, smul_smul,
      sq, mul_assoc, hμ.mul_val_inv, mul_one, Nat.cast_smul_eq_nsmul]
  rw [heq, map_smul, hρ]
  exact ((hμ.pow 2).map (algebraMap R (Module.End R M)))

/-- Any `S_n`-representation on which a defect-0 Specht central idempotent acts as `1` retracts
into `R[S_n] y_μ ⊗_R trivial(M)`. -/
noncomputable def retract_of_asAlgebraHom_spechtCentralIdempotent
    (hρ : ρ.asAlgebraHom (μ.spechtCentralIdempotent R hμ) = 1) :
    Representation.Retract ρ
      ((Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n))
        (Ideal.span {μ.youngSymmetrizerRing R} :
          Ideal (MonoidAlgebra R (Equiv.Perm (Fin n))))).tprod
        (Representation.trivial R (Equiv.Perm (Fin n)) M)) :=
  Representation.Retract.ofConjSumIsUnit (isUnit_asAlgebraHom_sum_conj_youngSymmetrizerRing hμ hρ)

/-- Basis-free defect-0 Specht projectivity over any `[CommRing R]`. -/
theorem projective_asModule_of_asAlgebraHom_spechtCentralIdempotent [Module.Projective R M]
    (hρ : ρ.asAlgebraHom (μ.spechtCentralIdempotent R hμ) = 1) :
    Module.Projective (MonoidAlgebra R (Equiv.Perm (Fin n))) ρ.asModule :=
  Representation.projective_asModule_of_conjSumIsUnit
    (isUnit_asAlgebraHom_sum_conj_youngSymmetrizerRing hμ hρ)
    (by rw [Nat.cast_smul_eq_nsmul]; exact youngSymmetrizerRing_mul_self R μ) hμ

/-- Explicit free retract for any `R`-free `S_n`-representation in a defect-0 Specht block. -/
noncomputable def retract_free_of_asAlgebraHom_spechtCentralIdempotent {α : Type*}
    (hρ : ρ.asAlgebraHom (μ.spechtCentralIdempotent R hμ) = 1) (b : Module.Basis α R M) :
    Representation.Retract ρ (Representation.free R (Equiv.Perm (Fin n)) α) :=
  Representation.Retract.free_of_conjSumIsUnit
    (isUnit_asAlgebraHom_sum_conj_youngSymmetrizerRing hμ hρ)
    (by rw [Nat.cast_smul_eq_nsmul]; exact youngSymmetrizerRing_mul_self R μ) hμ b

end DefectZeroSpecht

/-! ### Section 3: Order-Free `casimirElement` & Central Character on `youngSymmetrizerRing ℂ` -/

/-- Order-free Casimir element in `R[S_ι]` over any `[Ring R]` and `[Fintype ι] [DecidableEq ι]`. -/
noncomputable def casimirElement (R : Type*) [Ring R] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    MonoidAlgebra R (Equiv.Perm ι) :=
  (2 : ℤ) • (∑ p ∈ (Finset.univ : Finset ι).offDiag,
      MonoidAlgebra.single (Equiv.swap p.1 p.2) (1 : R)) +
    (-(Fintype.card ι : ℤ) ^ 2 + 4 * (Fintype.card ι : ℤ) + 1) •
      (1 : MonoidAlgebra R (Equiv.Perm ι))

theorem mapRingHom_casimirElement {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    MonoidAlgebra.mapRingHom (Equiv.Perm ι) f (casimirElement R ι) = casimirElement S ι := by
  simp only [casimirElement, map_add, map_zsmul, map_sum, map_one, MonoidAlgebra.mapRingHom_single]

theorem casimirElement_mem_center (R : Type*) [CommRing R] (ι : Type*) [Fintype ι]
    [DecidableEq ι] :
    casimirElement R ι ∈ Subalgebra.center R (MonoidAlgebra R (Equiv.Perm ι)) := by
  refine Subalgebra.add_mem _ (Subalgebra.zsmul_mem _ ?_ _)
    (Subalgebra.zsmul_mem _ (Subalgebra.one_mem _) _)
  refine Subalgebra.mem_center_iff.mpr fun a => ?_
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  | single σ r =>
    have hsmul : MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : R) := by
      simp [MonoidAlgebra.smul_single]
    rw [hsmul, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_nbij' (fun p => (σ p.1, σ p.2)) (fun p => (σ⁻¹ p.1, σ⁻¹ p.2))
      (fun p hp => Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        fun h => (Finset.mem_offDiag.mp hp).2.2 (σ.injective h)⟩)
      (fun p hp => Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        fun h => (Finset.mem_offDiag.mp hp).2.2 (σ⁻¹.injective h)⟩)
      (fun _ _ => by simp) (fun _ _ => by simp) fun p _ => ?_
    simp only [MonoidAlgebra.single_mul_single, mul_one]
    congr 1
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      Equiv.apply_eq_iff_eq]
    split_ifs <;> rfl

/-- Any central element `z ∈ Z(ℂ[S_n])` acts on `μ.youngSymmetrizerRing ℂ` by the central
character of the complex Specht module `TauCeti.spechtModuleℂ μ`. -/
theorem mul_youngSymmetrizerRing_eq_centralCharacter_smul {n : ℕ} (μ : n.Partition)
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n)))) :
    letI : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
      FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ μ)
    (z : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) * μ.youngSymmetrizerRing ℂ =
      TauCeti.Representation.centralCharacter (TauCeti.spechtModuleℂ μ).ρ z •
        μ.youngSymmetrizerRing ℂ := by
  let _ : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ μ)
  let D := YoungDiagram.ofPartition μ
  let eFin : Fin D.card ≃ Fin n := finCongr (YoungDiagram.card_ofPartition μ)
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  let ρQ : Representation ℚ (Equiv.Perm (Fin n)) ↥t.spechtIdeal :=
    t.spechtIdealRep.ρ.comp eFin.symm.permCongrHom.toMonoidHom
  let eQ : ρQ.Equiv (TauCeti.spechtModule μ).ρ :=
    { toLinearEquiv :=
        (TauCeti.YoungTableau.spechtIdealEquivSpechtSubrepresentation t).toLinearEquiv
      isIntertwining' := fun g =>
        (TauCeti.YoungTableau.spechtIdealEquivSpechtSubrepresentation t).isIntertwining'
          (eFin.symm.permCongr g) }
  let ρI := Representation.baseChange ℂ ρQ
  let eC : ρI.Equiv (TauCeti.spechtModuleℂ μ).ρ :=
    { toLinearEquiv := LinearEquiv.baseChange ℚ ℂ _ _ eQ.toLinearEquiv
      isIntertwining' := fun g => LinearMap.ext fun w => by
        refine TensorProduct.inductionOn w (fun c x => ?_)
          (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂])
        change c ⊗ₜ[ℚ] eQ.toLinearEquiv (ρQ g x) =
          c ⊗ₜ[ℚ] (TauCeti.spechtModule μ).ρ g (eQ.toLinearEquiv x)
        exact congrArg (c ⊗ₜ[ℚ] ·) (LinearMap.congr_fun (eQ.isIntertwining' g) x) }
  have hact : ρI.asAlgebraHom (z : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) =
      TauCeti.Representation.centralCharacter (TauCeti.spechtModuleℂ μ).ρ z • LinearMap.id := by
    have hc := TauCeti.Representation.asAlgebraHom_center (TauCeti.spechtModuleℂ μ).ρ z
    refine LinearMap.ext fun w => eC.toLinearEquiv.injective ?_
    have hinter : ∀ a : MonoidAlgebra ℂ (Equiv.Perm (Fin n)),
        eC.toLinearEquiv (ρI.asAlgebraHom a w) =
          Representation.asAlgebraHom (TauCeti.spechtModuleℂ μ).ρ a (eC.toLinearEquiv w) :=
      fun a => by
        induction a using MonoidAlgebra.induction_linear with
        | zero =>
          rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
            eC.toLinearEquiv.map_zero]
        | add a₁ a₂ h₁ h₂ =>
          rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
            eC.toLinearEquiv.map_add, h₁, h₂]
        | single g r =>
          rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
            LinearMap.smul_apply, LinearMap.smul_apply, eC.toLinearEquiv.map_smul]
          exact congrArg (r • ·) (LinearMap.congr_fun (eC.isIntertwining' g) w)
    rw [hinter, hc, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.id_apply, eC.toLinearEquiv.map_smul]
  let incl : (ℂ ⊗[ℚ] ↥t.spechtIdeal) →ₗ[ℂ] MonoidAlgebra ℂ (Equiv.Perm (Fin n)) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c =>
          { toFun := fun x => c • MonoidAlgebra.mapDomainRingHom ℂ eFin.permCongrHom.toMonoidHom
              (MonoidAlgebra.mapRingHom _ (algebraMap ℚ ℂ) x.1)
            map_add' := fun x y => by simp [map_add, smul_add]
            map_smul' := fun q x => by
              simp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
              rw [smul_comm]
              congr 1
              induction (x : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card)))
                  using MonoidAlgebra.induction_linear with
              | zero => simp
              | add a b ha hb => rw [smul_add, map_add, map_add, map_add, map_add, smul_add, ha, hb]
              | single g r =>
                simp only [MonoidAlgebra.smul_single, smul_eq_mul, MonoidAlgebra.mapRingHom_single,
                  map_mul, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
                rw [← Algebra.smul_def] }
        map_add' := fun c₁ c₂ => LinearMap.ext fun x => add_smul c₁ c₂ _
        map_smul' := fun c₁ c₂ => LinearMap.ext fun x => mul_smul c₁ c₂ _ }
  have hincl : ∀ (a : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (w : ℂ ⊗[ℚ] ↥t.spechtIdeal),
      incl (ρI.asAlgebraHom a w) = a * incl w := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => intro w; simp
    | add a₁ a₂ h₁ h₂ => intro w; simp [map_add, add_mul, h₁, h₂]
    | single g r =>
      intro w
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul,
        show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℂ) by
          simp [MonoidAlgebra.smul_single], smul_mul_assoc]
      congr 1
      refine TensorProduct.inductionOn w (fun c x => ?_)
        (fun _ _ h₁ h₂ => by simp [map_add, mul_add, h₁, h₂])
      simp only [ρI, ρQ, Representation.baseChange_apply, LinearMap.baseChange_tmul,
        MonoidHom.comp_apply, incl, TensorProduct.AlgebraTensorModule.lift_tmul,
        LinearMap.coe_mk, AddHom.coe_mk, TauCeti.Representation.ofModule'_apply,
        SetLike.val_smul, smul_eq_mul, map_mul, MonoidAlgebra.mapRingHom_single, map_one,
        mul_smul_comm]
      congr 2
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
      exact congrArg (MonoidAlgebra.single · (1 : ℂ)) (eFin.permCongrHom.apply_symm_apply g)
  let y₀ : ℂ ⊗[ℚ] ↥t.spechtIdeal :=
    (1 : ℂ) ⊗ₜ[ℚ] ⟨t.youngSymmetrizer, TauCeti.YoungTableau.youngSymmetrizer_mem_spechtIdeal t⟩
  have hy₀ : incl y₀ = μ.youngSymmetrizerRing ℂ := by
    simp only [y₀, incl, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
      AddHom.coe_mk, one_smul, ← TauCeti.YoungTableau.youngSymmetrizerRing_rat_eq t,
      TauCeti.YoungTableau.mapRingHom_youngSymmetrizerRing, youngSymmetrizerRing]
    rfl
  rw [← hy₀, ← hincl z.1 y₀, hact, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

end Nat.Partition
