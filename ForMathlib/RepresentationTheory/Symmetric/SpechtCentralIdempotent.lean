/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.CoinvariantRetract
import ForMathlib.RepresentationTheory.GroupAlgebraIdempotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Integral Specht Central Elements and Defect-0 Central Idempotents

Constructs the integral Specht central elements `Nat.Partition.spechtCentralInt` in `ℤ[S_n]`,
proves hook-product conjugation, character sign-twist (`Nat.Partition.spechtChar_conjugate`),
integral essential idempotence and orthogonality via `TauCeti`'s complex Specht modules, and
develops defect-0 Specht central idempotents (`Nat.Partition.spechtCentralIdempotent`), their
module splittings, and natural coinvariant direct summands for arbitrary `S_n`-representations
and tensor powers.
-/

open scoped DirectSum MonoidAlgebra TensorProduct

namespace Nat.Partition

section HookAndChar

variable {n : ℕ}

/-- Product of all hook lengths of the Young diagram of `μ`. -/
def hookProd (μ : n.Partition) : ℕ :=
  ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (YoungDiagram.ofPartition μ).hookLength c

theorem hookProd_pos (μ : n.Partition) : 0 < μ.hookProd :=
  YoungDiagram.prod_hookLength_pos _

@[simp]
theorem hookProd_conjugate (μ : n.Partition) : μ.conjugate.hookProd = μ.hookProd := by
  rw [hookProd, hookProd, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.prod_hookLength_transpose]

theorem finrank_spechtModule_mul_hookProd (μ : n.Partition) :
    Module.finrank ℚ (TauCeti.spechtModule μ) * μ.hookProd = n.factorial :=
  TauCeti.finrank_spechtModule_mul_prod_hookLength μ

/-- Conjugate Specht modules have equal dimension (via
`TauCeti.StandardYoungTableau.transposeEquiv`). -/
@[simp]
theorem finrank_spechtModule_conjugate (μ : n.Partition) :
    Module.finrank ℚ (TauCeti.spechtModule μ.conjugate) =
      Module.finrank ℚ (TauCeti.spechtModule μ) := by
  rw [TauCeti.finrank_spechtModule, TauCeti.finrank_spechtModule,
    YoungDiagram.ofPartition_conjugate, TauCeti.standardCount_transpose]

/-- Every permutation is conjugate to its inverse, so `spechtChar μ σ⁻¹ = spechtChar μ σ`. -/
@[simp]
theorem spechtChar_inv (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    TauCeti.spechtChar μ σ⁻¹ = TauCeti.spechtChar μ σ :=
  TauCeti.spechtChar_eq_of_isConj μ
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ))

/-- Diagram-level sign-twist identity for Specht subrepresentation characters. -/
theorem character_spechtSubrepresentation_transpose (D : YoungDiagram)
    (g : Equiv.Perm (Fin D.card)) :
    (TauCeti.spechtSubrepresentation D.transpose).toRepresentation.character
        ((finCongr (YoungDiagram.card_transpose D).symm).permCongr g) =
      ((Equiv.Perm.sign g : ℤ) : ℚ) *
        (TauCeti.spechtSubrepresentation D).toRepresentation.character g := by
  classical
  let t : TauCeti.YoungTableau D :=
    (Fintype.equivFin ↥D.cells).trans (finCongr (Fintype.card_coe D.cells))
  let eFin : Fin D.card ≃ Fin D.transpose.card := finCongr (YoungDiagram.card_transpose D).symm
  let ψ : Equiv.Perm (Fin D.card) ≃* Equiv.Perm (Fin D.transpose.card) := eFin.permCongrHom
  let eCell : ↥D.transpose.cells ≃ ↥D.cells :=
    Equiv.subtypeEquiv (Equiv.prodComm ℕ ℕ) fun _ => by simp
  let t' : TauCeti.YoungTableau D.transpose := eCell.trans (t.trans eFin)
  have hrow : ∀ k : Fin D.card,
      TauCeti.YoungTableau.rowIndex t' (eFin k) = TauCeti.YoungTableau.colIndex t k := fun k => by
    simp [t', eCell, TauCeti.YoungTableau.rowIndex_def, TauCeti.YoungTableau.colIndex_def]
  have hcol : ∀ k : Fin D.card,
      TauCeti.YoungTableau.colIndex t' (eFin k) = TauCeti.YoungTableau.rowIndex t k := fun k => by
    simp [t', eCell, TauCeti.YoungTableau.rowIndex_def, TauCeti.YoungTableau.colIndex_def]
  have hmemR : ∀ π, ψ π ∈ TauCeti.YoungTableau.rowSubgroup t' ↔
      π ∈ TauCeti.YoungTableau.colSubgroup t := fun π => by
    simp only [TauCeti.YoungTableau.mem_rowSubgroup, TauCeti.YoungTableau.mem_colSubgroup]
    exact (eFin.forall_congr fun k => by simp [ψ, hrow]).symm
  have hmemC : ∀ π, ψ π ∈ TauCeti.YoungTableau.colSubgroup t' ↔
      π ∈ TauCeti.YoungTableau.rowSubgroup t := fun π => by
    simp only [TauCeti.YoungTableau.mem_rowSubgroup, TauCeti.YoungTableau.mem_colSubgroup]
    exact (eFin.forall_congr fun k => by simp [ψ, hcol]).symm
  let ε : Equiv.Perm (Fin D.card) →* ℚ :=
    (Units.coeHom ℚ).comp (TauCeti.signLinearCharacter ℚ (Fin D.card))
  let ε' : Equiv.Perm (Fin D.transpose.card) →* ℚ :=
    (Units.coeHom ℚ).comp (TauCeti.signLinearCharacter ℚ (Fin D.transpose.card))
  have hεψ : ε.comp ψ.symm.toMonoidHom = ε' := by
    ext π
    simp [ε, ε', ψ, Equiv.Perm.sign_permCongr]
  have hεsq : ε * ε = 1 := by
    ext π
    simp only [ε, MonoidHom.mul_apply, MonoidHom.one_apply, MonoidHom.coe_comp,
      Function.comp_apply, Units.coeHom_apply, TauCeti.coe_signLinearCharacter_apply]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have htwistR : MonoidAlgebra.domCongr ℚ ℚ ψ
      (MonoidAlgebra.twistAlgHom ε (TauCeti.YoungTableau.rowSymmetrizer t)) =
      TauCeti.YoungTableau.columnAntisymmetrizer t' := by
    rw [TauCeti.YoungTableau.rowSymmetrizer_eq_subgroupCharSum,
      MonoidAlgebra.twistAlgHom_subgroupCharSum, mul_one,
      MonoidAlgebra.domCongr_subgroupCharSum ψ ε _ (TauCeti.YoungTableau.colSubgroup t') hmemC,
      hεψ, TauCeti.YoungTableau.columnAntisymmetrizer_eq_subgroupCharSum]
  have htwistC : MonoidAlgebra.domCongr ℚ ℚ ψ
      (MonoidAlgebra.twistAlgHom ε (TauCeti.YoungTableau.columnAntisymmetrizer t)) =
      TauCeti.YoungTableau.rowSymmetrizer t' := by
    rw [TauCeti.YoungTableau.columnAntisymmetrizer_eq_subgroupCharSum,
      MonoidAlgebra.twistAlgHom_subgroupCharSum, hεsq,
      MonoidAlgebra.domCongr_subgroupCharSum ψ 1 _ (TauCeti.YoungTableau.rowSubgroup t') hmemR,
      TauCeti.YoungTableau.rowSymmetrizer_eq_subgroupCharSum]
    rfl
  have hsym : MonoidAlgebra.domCongr ℚ ℚ ψ
      (MonoidAlgebra.twistAlgHom ε (TauCeti.YoungTableau.youngSymmetrizer t)) =
      TauCeti.YoungTableau.columnAntisymmetrizer t' * TauCeti.YoungTableau.rowSymmetrizer t' := by
    rw [TauCeti.YoungTableau.youngSymmetrizer_def, map_mul, map_mul, htwistR, htwistC]
  have havg : ∑ σ', (TauCeti.YoungTableau.youngSymmetrizer t').coeff (σ' * ψ g * σ'⁻¹) =
      ((Equiv.Perm.sign g : ℤ) : ℚ) *
        ∑ σ, (TauCeti.YoungTableau.youngSymmetrizer t).coeff (σ * g * σ⁻¹) := by
    rw [TauCeti.YoungTableau.youngSymmetrizer_def, MonoidAlgebra.sum_coeff_mul_conj, ← hsym,
      Finset.mul_sum]
    refine (Fintype.sum_equiv ψ.toEquiv _ _ fun σ => ?_).symm
    have hconj : ψ.toEquiv σ * ψ g * (ψ.toEquiv σ)⁻¹ = ψ (σ * g * σ⁻¹) := by simp
    rw [hconj, MonoidAlgebra.coeff_domCongr, MulEquiv.symm_apply_apply,
      MonoidAlgebra.coeff_twistAlgHom]
    simp [ε]
  have h1 := TauCeti.YoungTableau.factorial_mul_char_spechtSubrepresentation t g
  have h2 := TauCeti.YoungTableau.factorial_mul_char_spechtSubrepresentation t' (ψ g)
  have hdim : Module.finrank ℚ (TauCeti.spechtSubrepresentation D.transpose).toSubmodule =
      Module.finrank ℚ (TauCeti.spechtSubrepresentation D).toSubmodule := by
    rw [TauCeti.finrank_spechtSubrepresentation, TauCeti.finrank_spechtSubrepresentation,
      TauCeti.standardCount_transpose]
  have hfac' : (D.transpose.card.factorial : ℚ) = D.card.factorial := by
    rw [YoungDiagram.card_transpose]
  have hfac : (D.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D.card.factorial_ne_zero
  rw [hfac', hdim, havg] at h2
  change (TauCeti.spechtSubrepresentation D.transpose).toRepresentation.character (ψ g) = _
  apply mul_left_cancel₀ hfac
  linear_combination h2 - ((Equiv.Perm.sign g : ℤ) : ℚ) * h1

/-- The conjugate Specht character is the sign-twist of `TauCeti.spechtChar μ`. -/
theorem spechtChar_conjugate (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    TauCeti.spechtChar μ.conjugate σ = (Equiv.Perm.sign σ : ℤ) * TauCeti.spechtChar μ σ := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, TauCeti.spechtChar_cast, TauCeti.spechtChar_cast,
    TauCeti.character_spechtModule_apply, TauCeti.character_spechtModule_apply]
  let g := (finCongr (YoungDiagram.card_ofPartition μ).symm).permCongr σ
  have hsign : ((Equiv.Perm.sign g : ℤ) : ℚ) = ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
    simp [g, Equiv.Perm.sign_permCongr]
  rw [← hsign, ← character_spechtSubrepresentation_transpose (YoungDiagram.ofPartition μ) g]
  suffices h : ∀ (D : YoungDiagram) (hD : D = (YoungDiagram.ofPartition μ).transpose)
      (p : n = D.card),
      (TauCeti.spechtSubrepresentation D).toRepresentation.character ((finCongr p).permCongr σ) =
        (TauCeti.spechtSubrepresentation
          (YoungDiagram.ofPartition μ).transpose).toRepresentation.character
          ((finCongr (YoungDiagram.card_transpose
            (YoungDiagram.ofPartition μ)).symm).permCongr g) from
    h _ (YoungDiagram.ofPartition_conjugate μ) _
  rintro D rfl p
  congr 1

end HookAndChar

section IntegralCentralElement

variable {n : ℕ}

/-- The integral Specht central element `∑ σ, χ^μ(σ⁻¹) [σ]` in `ℤ[S_n]`. -/
noncomputable def spechtCentralInt (μ : n.Partition) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin n)) :=
  MonoidAlgebra.charSum (TauCeti.spechtChar μ)

theorem spechtCentralInt_mem_center (μ : n.Partition) :
    μ.spechtCentralInt ∈ Subalgebra.center ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin n))) :=
  MonoidAlgebra.charSum_mem_center _ (TauCeti.spechtChar_conj μ)

theorem spechtCentralInt_mul_comm (μ : n.Partition)
    (x : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) :
    μ.spechtCentralInt * x = x * μ.spechtCentralInt :=
  (Subalgebra.mem_center_iff.mp μ.spechtCentralInt_mem_center x).symm

@[simp]
theorem mapDomain_inv_spechtCentralInt (μ : n.Partition) :
    MonoidAlgebra.mapDomain Inv.inv μ.spechtCentralInt = μ.spechtCentralInt := by
  rw [spechtCentralInt, MonoidAlgebra.mapDomain_inv_charSum]
  congr 1
  ext σ
  exact spechtChar_inv μ σ

/-- Under `ℤ → ℂ`, `spechtCentralInt μ` maps to `MonoidAlgebra.charSum` of the complex Specht
module `TauCeti.spechtModuleℂ μ`. -/
theorem mapRingHom_intCast_spechtCentralInt (μ : n.Partition) :
    MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom ℂ) μ.spechtCentralInt =
      MonoidAlgebra.charSum (Representation.character (TauCeti.spechtModuleℂ μ).ρ) := by
  rw [spechtCentralInt, MonoidAlgebra.mapRingHom_charSum]
  congr 1
  ext σ
  exact (TauCeti.character_spechtModuleℂ_intCast μ σ).symm

/-- Integral essential idempotence: `z_μ * z_μ = hookProd μ • z_μ` in `ℤ[S_n]`. -/
theorem spechtCentralInt_mul_self (μ : n.Partition) :
    μ.spechtCentralInt * μ.spechtCentralInt = (μ.hookProd : ℤ) • μ.spechtCentralInt := by
  let : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ μ)
  have hℂ := MonoidAlgebra.charSum_mul_self_of_isIrreducible (TauCeti.spechtModuleℂ μ).ρ
  have hdim : Module.finrank ℂ (TauCeti.spechtModuleℂ μ) =
      Module.finrank ℚ (TauCeti.spechtModule μ) := TauCeti.finrank_spechtModuleℂ μ
  have hcard : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hf : (Module.finrank ℚ (TauCeti.spechtModule μ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos μ).ne'
  rw [hdim, hcard, ← finrank_spechtModule_mul_hookProd μ, Nat.cast_mul, ← smul_smul] at hℂ
  have hℂ' : MonoidAlgebra.charSum (Representation.character (TauCeti.spechtModuleℂ μ).ρ) *
      MonoidAlgebra.charSum (Representation.character (TauCeti.spechtModuleℂ μ).ρ) =
      (μ.hookProd : ℂ) •
        MonoidAlgebra.charSum (Representation.character (TauCeti.spechtModuleℂ μ).ρ) :=
    smul_right_injective _ hf hℂ
  ext σ
  have hcoeff := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) => x.coeff σ) hℂ'
  rw [← mapRingHom_intCast_spechtCentralInt, ← map_mul, MonoidAlgebra.coeff_mapRingHom,
    MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom,
    smul_eq_mul, ← Int.cast_natCast μ.hookProd, ← Int.cast_mul] at hcoeff
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  exact Int.cast_injective (α := ℂ) hcoeff

/-- Integral orthogonality: `z_μ * z_ν = 0` in `ℤ[S_n]` for `μ ≠ ν`. -/
theorem spechtCentralInt_mul_eq_zero {μ ν : n.Partition} (h : μ ≠ ν) :
    μ.spechtCentralInt * ν.spechtCentralInt = 0 := by
  let : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ μ)
  have : Representation.IsIrreducible (TauCeti.spechtModuleℂ ν).ρ :=
    FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ ν)
  have hne : IsEmpty (Representation.Equiv (TauCeti.spechtModuleℂ μ).ρ
      (TauCeti.spechtModuleℂ ν).ρ) :=
    not_nonempty_iff.mp fun he =>
      h ((TauCeti.spechtModuleℂ_iso_iff μ ν).mp (TauCeti.nonempty_fdRepIso_iff.mpr he))
  have hℂ := MonoidAlgebra.charSum_mul_eq_zero_of_isEmpty_equiv
    (TauCeti.spechtModuleℂ μ).ρ (TauCeti.spechtModuleℂ ν).ρ hne
  ext σ
  apply Int.cast_injective (α := ℂ)
  have hcoeff := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) => x.coeff σ) hℂ
  rw [← mapRingHom_intCast_spechtCentralInt, ← mapRingHom_intCast_spechtCentralInt, ← map_mul,
    MonoidAlgebra.coeff_mapRingHom] at hcoeff
  simpa using hcoeff

/-- Scaled integral resolution of the identity in `ℤ[S_n]`. -/
theorem sum_finrank_smul_spechtCentralInt (n : ℕ) :
    ∑ μ : n.Partition, (Module.finrank ℚ (TauCeti.spechtModule μ) : ℤ) • μ.spechtCentralInt =
      (n.factorial : ℤ) • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) := by
  ext σ
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [spechtCentralInt, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_charSum,
    smul_eq_mul, TauCeti.sum_finrank_spechtModule_mul_spechtChar σ⁻¹, inv_eq_one,
    MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hσ : σ = 1
  · subst hσ; simp
  · simp [hσ, Ne.symm hσ]

/-- Sign-twisting `spechtCentralInt μ` yields `spechtCentralInt μ.conjugate`. -/
theorem signTwist_spechtCentralInt (μ : n.Partition) :
    MonoidAlgebra.twistAlgEquiv (TauCeti.signLinearCharacter ℤ (Fin n)) μ.spechtCentralInt =
      μ.conjugate.spechtCentralInt := by
  ext σ
  simp [spechtCentralInt, spechtChar_conjugate]

end IntegralCentralElement

section DefectZeroIdempotent

variable (R : Type*) [CommRing R] {n : ℕ}

/-- Defect-0 / `p`-core Specht central idempotent over any `[CommRing R]` where `μ.hookProd` is a
unit in `R`. -/
noncomputable def spechtCentralIdempotent (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R)) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  (↑hμ.unit⁻¹ : R) •
    MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R) μ.spechtCentralInt

theorem spechtCentralIdempotent_mem_center (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R)) :
    μ.spechtCentralIdempotent R hμ ∈
      Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) := by
  refine inv_smul_mem_center_of_mem_center ?_ hμ
  rw [spechtCentralInt, MonoidAlgebra.mapRingHom_charSum]
  exact MonoidAlgebra.charSum_mem_center _ fun σ τ => by simp [TauCeti.spechtChar_conj]

theorem isIdempotentElem_spechtCentralIdempotent (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R)) :
    IsIdempotentElem (μ.spechtCentralIdempotent R hμ) := by
  refine isIdempotentElem_inv_smul_of_mul_self ?_ hμ
  rw [← map_mul, spechtCentralInt_mul_self, map_zsmul, natCast_zsmul, Nat.cast_smul_eq_nsmul]

theorem spechtCentralIdempotent_mul_eq_zero {μ ν : n.Partition} (h : μ ≠ ν)
    (hμ : IsUnit (μ.hookProd : R)) (hν : IsUnit (ν.hookProd : R)) :
    μ.spechtCentralIdempotent R hμ * ν.spechtCentralIdempotent R hν = 0 := by
  rw [spechtCentralIdempotent, spechtCentralIdempotent, smul_mul_smul_comm, ← map_mul,
    spechtCentralInt_mul_eq_zero h, map_zero, smul_zero]

@[simp]
theorem mapDomain_inv_spechtCentralIdempotent (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R)) :
    MonoidAlgebra.mapDomain Inv.inv (μ.spechtCentralIdempotent R hμ) =
      μ.spechtCentralIdempotent R hμ := by
  ext σ
  rw [MonoidAlgebra.coeff_mapDomain_inv]
  simp [spechtCentralIdempotent, spechtCentralInt]

theorem signTwist_spechtCentralIdempotent (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R)) :
    MonoidAlgebra.twistAlgEquiv (TauCeti.signLinearCharacter R (Fin n))
        (μ.spechtCentralIdempotent R hμ) =
      μ.conjugate.spechtCentralIdempotent R (by simpa using hμ) := by
  have hu : (↑hμ.unit⁻¹ : R) =
      (↑(by simpa using hμ : IsUnit (μ.conjugate.hookProd : R)).unit⁻¹ : R) :=
    congrArg (fun u : Rˣ => (u⁻¹ : Rˣ).val) (Units.ext (by simp))
  ext σ
  simp [spechtCentralIdempotent, spechtCentralInt, spechtChar_conjugate, hu]

/-- Any injective family of defect-0 partitions yields `OrthogonalIdempotents` in `R[S_n]`. -/
theorem orthogonalIdempotents_spechtCentralIdempotent {ι : Type*}
    (μ : ι → n.Partition) (hμ : ∀ i, IsUnit ((μ i).hookProd : R)) (hinj : Function.Injective μ) :
    OrthogonalIdempotents (fun i => (μ i).spechtCentralIdempotent R (hμ i)) where
  idem i := isIdempotentElem_spechtCentralIdempotent R (μ i) (hμ i)
  ortho _ _ hij := spechtCentralIdempotent_mul_eq_zero R (hinj.ne hij) _ _

/-- Any ring homomorphism `ψ : R[S_n] →+* Module.End R M` splits `M` into the internal direct sum
of the ranges of a finite injective family of defect-0 Specht central idempotents together with
their complementary range at `none`. -/
theorem isInternal_range_spechtCentralIdempotent_option {M ι : Type*} [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι]
    (ψ : MonoidAlgebra R (Equiv.Perm (Fin n)) →+* Module.End R M)
    (μ : ι → n.Partition) (hμ : ∀ i, IsUnit ((μ i).hookProd : R)) (hinj : Function.Injective μ) :
    DirectSum.IsInternal (fun o : Option ι =>
      LinearMap.range (Option.elim o
        (1 - ∑ i, ψ ((μ i).spechtCentralIdempotent R (hμ i)))
        (fun i => ψ ((μ i).spechtCentralIdempotent R (hμ i))))) :=
  ((orthogonalIdempotents_spechtCentralIdempotent R μ hμ hinj).map ψ).isInternal_range_option

/-- Every endomorphism commuting with a representation `ρ` of `S_n` preserves every summand of
the `Option` splitting by defect-0 Specht central idempotents. -/
theorem commute_range_spechtCentralIdempotent_option_invariant {M ι : Type*} [AddCommGroup M]
    [Module R M] [Fintype ι] (ρ : Representation R (Equiv.Perm (Fin n)) M)
    (μ : ι → n.Partition) (hμ : ∀ i, IsUnit ((μ i).hookProd : R))
    {f : Module.End R M} (hf : ∀ σ, Commute f (ρ σ)) (o : Option ι) :
    LinearMap.range (Option.elim o
        (1 - ∑ i, ρ.asAlgebraHom ((μ i).spechtCentralIdempotent R (hμ i)))
        (fun i => ρ.asAlgebraHom ((μ i).spechtCentralIdempotent R (hμ i)))) ∈
      Module.End.invtSubmodule f := by
  rw [Module.End.mem_invtSubmodule_iff_mapsTo]
  exact OrthogonalIdempotents.commute_range_option_invariant
    (fun i => Representation.commute_asAlgebraHom_of_forall_commute ρ hf _) o

end DefectZeroIdempotent

section TensorPowerCoinvariants

variable {R M M' V W Q α : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup Q] [Module R Q] {n : ℕ}

/-- The `S_n`-representation on the defect-0 Specht block ideal `R[S_n] z_μ`. -/
noncomputable abbrev spechtBlockIdealRep (R : Type*) [CommRing R] {n : ℕ}
    (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R)) :
    Representation R (Equiv.Perm (Fin n))
      (Ideal.span {μ.spechtCentralIdempotent R hμ} :
        Ideal (MonoidAlgebra R (Equiv.Perm (Fin n)))) :=
  Representation.ofModule' (k := R) (G := Equiv.Perm (Fin n))
    (Ideal.span {μ.spechtCentralIdempotent R hμ} : Ideal (MonoidAlgebra R (Equiv.Perm (Fin n))))

/-- Natural identification `(M ⊗_R R[S_n] z_μ)_{S_n} ≃ₗ[R] range (ρ.asAlgebraHom z_μ)` for any
`S_n`-representation `ρ` and any defect-0 partition `μ`. -/
noncomputable def coinvariantsSpechtEquivRange
    (ρ : Representation R (Equiv.Perm (Fin n)) M)
    (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R)) :
    Representation.Coinvariants (ρ.tprod (μ.spechtBlockIdealRep R hμ)) ≃ₗ[R]
      LinearMap.range (ρ.asAlgebraHom (μ.spechtCentralIdempotent R hμ)) :=
  (Representation.coinvariantsTprodIdealEquivRange ρ (κ := (1 : R))
      (by simpa using (isIdempotentElem_spechtCentralIdempotent R μ hμ).eq) isUnit_one).trans
    (LinearEquiv.ofEq _ _ (by rw [mapDomain_inv_spechtCentralIdempotent]))

/-- Naturality of `coinvariantsSpechtEquivRange` with respect to every `S_n`-intertwiner `T`. -/
theorem coinvariantsSpechtEquivRange_natural
    {ρ : Representation R (Equiv.Perm (Fin n)) M}
    {ρ' : Representation R (Equiv.Perm (Fin n)) M'}
    (T : Representation.IntertwiningMap ρ ρ')
    (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R))
    (x : Representation.Coinvariants (ρ.tprod (μ.spechtBlockIdealRep R hμ))) :
    ((coinvariantsSpechtEquivRange ρ' μ hμ
        (Representation.Coinvariants.map _ _ (T.rTensor _) x) : M') =
      T (coinvariantsSpechtEquivRange ρ μ hμ x)) := by
  simp only [coinvariantsSpechtEquivRange, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact Representation.coinvariantsTprodIdealEquivRange_natural T (κ := (1 : R))
    (by simpa using (isIdempotentElem_spechtCentralIdempotent R μ hμ).eq) isUnit_one x

/-- Natural identification `(T^n(V) ⊗_R R[S_n] z_μ)_{S_n} ≃ₗ[R] range (z_μ on T^n(V))` for any
defect-0 partition `μ`. -/
noncomputable abbrev coinvariantsTensorPowerSpechtEquivRange
    (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R)) :=
  coinvariantsSpechtEquivRange (PiTensorProduct.reindexRepresentation R V (Fin n)) μ hμ

/-- Naturality of `coinvariantsTensorPowerSpechtEquivRange` with respect to every
`f : V →ₗ[R] W`. -/
theorem coinvariantsTensorPowerSpechtEquivRange_natural
    (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R)) (f : V →ₗ[R] W)
    (x : Representation.Coinvariants
      ((PiTensorProduct.reindexRepresentation R V (Fin n)).tprod (μ.spechtBlockIdealRep R hμ))) :
    ((coinvariantsTensorPowerSpechtEquivRange (V := W) μ hμ
        (Representation.Coinvariants.map _ _
          ((PiTensorProduct.mapIntertwining (κ := Fin n) f).rTensor _) x) :
          ⨂[R] _ : Fin n, W) =
      PiTensorProduct.map (fun _ : Fin n => f)
        (coinvariantsTensorPowerSpechtEquivRange (V := V) μ hμ x)) :=
  coinvariantsSpechtEquivRange_natural (PiTensorProduct.mapIntertwining (κ := Fin n) f) μ hμ x

section SpechtIdealTprod

variable (μ : n.Partition) (hμ : IsUnit (μ.hookProd : R))
  (ρQ : Representation R (Equiv.Perm (Fin n)) Q) (b : Module.Basis α R Q)

/-- For any defect-0 Specht ideal `R[S_n] z_μ` and any `S_n`-representation `Q` with basis `b`,
`R[S_n] z_μ ⊗_R Q` is an `S_n`-equivariant retract of `free R S_n α`. -/
noncomputable def spechtIdealTprodRetract :
    Representation.Retract ((μ.spechtBlockIdealRep R hμ).tprod ρQ)
      (Representation.free R (Equiv.Perm (Fin n)) α) :=
  Representation.Retract.idealSpanOfQuasiIdempotentTprodFree (κ := (1 : R))
    (by simpa using (isIdempotentElem_spechtCentralIdempotent R μ hμ).eq) isUnit_one ρQ b

/-- Natural section exhibiting `(T^n(V) ⊗_R (R[S_n] z_μ ⊗_R Q))_{S_n}` as a direct summand of
`α →₀ T^n(V)`. -/
noncomputable def coinvariantsTensorPowerSpechtTprodSection :
    Representation.Coinvariants
      ((PiTensorProduct.reindexRepresentation R V (Fin n)).tprod
        ((μ.spechtBlockIdealRep R hμ).tprod ρQ)) →ₗ[R]
      (α →₀ ⨂[R] _ : Fin n, V) :=
  (spechtIdealTprodRetract μ hμ ρQ b).coinvariantsSection
    (PiTensorProduct.reindexRepresentation R V (Fin n))

/-- Natural retraction exhibiting `(T^n(V) ⊗_R (R[S_n] z_μ ⊗_R Q))_{S_n}` as a direct summand of
`α →₀ T^n(V)`. -/
noncomputable def coinvariantsTensorPowerSpechtTprodRetraction :
    (α →₀ ⨂[R] _ : Fin n, V) →ₗ[R]
      Representation.Coinvariants
        ((PiTensorProduct.reindexRepresentation R V (Fin n)).tprod
          ((μ.spechtBlockIdealRep R hμ).tprod ρQ)) :=
  (spechtIdealTprodRetract μ hμ ρQ b).coinvariantsRetraction
    (PiTensorProduct.reindexRepresentation R V (Fin n))

theorem coinvariantsTensorPowerSpechtTprodRetraction_comp_section :
    coinvariantsTensorPowerSpechtTprodRetraction (V := V) μ hμ ρQ b ∘ₗ
      coinvariantsTensorPowerSpechtTprodSection (V := V) μ hμ ρQ b = LinearMap.id :=
  (spechtIdealTprodRetract μ hμ ρQ b).coinvariantsRetraction_comp_section
    (PiTensorProduct.reindexRepresentation R V (Fin n))

theorem coinvariantsTensorPowerSpechtTprodSection_natural (f : V →ₗ[R] W) :
    coinvariantsTensorPowerSpechtTprodSection (V := W) μ hμ ρQ b ∘ₗ
        Representation.Coinvariants.map _ _
          ((PiTensorProduct.mapIntertwining (κ := Fin n) f).rTensor _) =
      Finsupp.mapRange.linearMap (PiTensorProduct.map fun _ : Fin n => f) ∘ₗ
        coinvariantsTensorPowerSpechtTprodSection (V := V) μ hμ ρQ b :=
  (spechtIdealTprodRetract μ hμ ρQ b).coinvariantsSection_natural
    (PiTensorProduct.mapIntertwining (κ := Fin n) f)

/-- Finite-index specialization exhibiting `(T^n(V) ⊗_R (R[S_n] z_μ ⊗_R Q))_{S_n}` as a direct
summand of `α → T^n(V)` when `[Fintype α]`. -/
theorem coinvariantsTensorPowerSpechtTprod_fun_retract [Fintype α] :
    ((spechtIdealTprodRetract μ hμ ρQ b).coinvariantsRetractionOf
        (PiTensorProduct.reindexRepresentation R V (Fin n)) ∘ₗ
        (Representation.coinvariantsTprodFreeFunLEquiv
          (PiTensorProduct.reindexRepresentation R V (Fin n)) α).symm.toLinearMap) ∘ₗ
      ((Representation.coinvariantsTprodFreeFunLEquiv
          (PiTensorProduct.reindexRepresentation R V (Fin n)) α).toLinearMap ∘ₗ
        (spechtIdealTprodRetract μ hμ ρQ b).coinvariantsSectionOf
          (PiTensorProduct.reindexRepresentation R V (Fin n))) = LinearMap.id :=
  (spechtIdealTprodRetract μ hμ ρQ b).coinvariantsRetraction_comp_of_equiv
    (PiTensorProduct.reindexRepresentation R V (Fin n))
    (Representation.coinvariantsTprodFreeFunLEquiv _ α)

end SpechtIdealTprod

end TensorPowerCoinvariants

end Nat.Partition
