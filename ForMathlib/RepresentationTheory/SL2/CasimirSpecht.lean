/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.CasimirPrimary
import ForMathlib.RepresentationTheory.SL2.TensorCasimir
import ForMathlib.RepresentationTheory.Symmetric.TensorVanishing

/-!
# Schur–Weyl Casimir–Specht Eigenvalues and Exact Block Equality

Bridges `Dist(SL₂)` tensor-power Casimir theory (`TensorCasimir.lean`) with defect-0 symmetric-group
central idempotents (`DefectZeroProjective.lean`, `TensorVanishing.lean`):

1. `DistSl2.asAlgebraHom_casimirElement_eq_casimir` and
   `DistSl2.PiTensorProduct.reindex_asAlgebraHom_isHom`.
2. `DistSl2.exists_highestWeight_twoRow_youngSymmetrizer`: constructs an explicit nonzero
   highest-weight vector of weight `n - 2k` in the image of the two-row Young symmetrizer.
3. `Nat.Partition.casimirElement_mul_spechtCentralInt_twoRow`: exact representation-independent
   eigenvalue identity `casimirElement ℤ (Fin n) * z_{(n-k, k)} = (n - 2k + 1)^2 • z_{(n-k, k)}`
   in `ℤ[S_n]` for all `2 * k ≤ n`.
4. `Nat.Partition.aeval_casimir_compl_eq_zero_twoRow`: universal complementary Casimir polynomial
   annihilation over arbitrary `[CommRing R]`, `n`, and `S : TwoRowDefectZero R n`.
5. `DistSl2.casimir_maxGenEigenspace_eq_range_spechtCentralIdempotent_of_compl`: general
   Option-block Casimir–Specht equality via `Module.End.maxGenEigenspace_eq_range_of_sum_eq_one`.
6. `DistSl2.casimir_maxGenEigenspace_eq_range_spechtCentralIdempotent`: specialization to
   `(StandardModule R 1)^{⊗ p}` over `[CommRing R] [Fact p.Prime] [CharP R p]` for ALL primes `p`.
-/

open scoped MonoidAlgebra TensorProduct

namespace DistSl2

/-- `Nat.Partition.casimirElement R ι` acts as `DistSl2.casimir R` on `(StandardModule R 1)^{⊗ ι}`.
-/
theorem asAlgebraHom_casimirElement_eq_casimir (R : Type*) [CommRing R]
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (PiTensorProduct.reindexRepresentation R (StandardModule R 1) ι).asAlgebraHom
        (Nat.Partition.casimirElement R ι) =
      casimir R (M := ⨂[R] _ : ι, StandardModule R 1) := by
  rw [Nat.Partition.casimirElement, casimir_piTensorProduct_standardModule_one]
  simp only [map_add, map_zsmul, map_sum, map_one, Representation.asAlgebraHom_single, one_smul]
  rfl

/-- Every element of `R[S_ι]` acts on `M^{⊗ ι}` as a `Dist(SL₂)`-module endomorphism. -/
theorem PiTensorProduct.reindex_asAlgebraHom_isHom {R ι M : Type*} [CommRing R] [Fintype ι]
    [AddCommGroup M] [Module R M] [DistSl2Module R M] (a : MonoidAlgebra R (Equiv.Perm ι)) :
    IsHom R ((PiTensorProduct.reindexRepresentation R M ι).asAlgebraHom a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero]
    exact ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
  | add a₁ a₂ h₁ h₂ =>
    rw [map_add]
    exact
      ⟨fun μ => by rw [LinearMap.add_comp, LinearMap.comp_add, h₁.map_weightProj μ,
        h₂.map_weightProj μ],
       fun r => by rw [LinearMap.add_comp, LinearMap.comp_add, h₁.map_E r, h₂.map_E r],
       fun r => by rw [LinearMap.add_comp, LinearMap.comp_add, h₁.map_F r, h₂.map_F r]⟩
  | single σ r =>
    rw [Representation.asAlgebraHom_single]
    have hσ := PiTensorProduct.reindex_isHom (R := R) (M := fun _ => M) σ
    exact
      ⟨fun μ => by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, PiTensorProduct.reindexRepresentation_apply,
          hσ.map_weightProj μ],
       fun k => by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, PiTensorProduct.reindexRepresentation_apply,
          hσ.map_E k],
       fun k => by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, PiTensorProduct.reindexRepresentation_apply,
          hσ.map_F k]⟩

/-- Explicit nonzero highest-weight vector of weight `n - 2k` in the image of the two-row Young
symmetrizer `(twoRowPartition n k hk).youngSymmetrizerRing ℂ` on `(StandardModule ℂ 1)^{⊗ n}`. -/
theorem exists_highestWeight_twoRow_youngSymmetrizer {n k : ℕ} (hk : 2 * k ≤ n) :
    ∃ u : ⨂[ℂ] _ : Fin n, StandardModule ℂ 1,
      u ≠ 0 ∧
      u ∈ LinearMap.range
        ((PiTensorProduct.reindexRepresentation ℂ (StandardModule ℂ 1) (Fin n)).asAlgebraHom
          ((Nat.Partition.twoRowPartition n k hk).youngSymmetrizerRing ℂ)) ∧
      u ∈ weightSpace ℂ (⨂[ℂ] _ : Fin n, StandardModule ℂ 1) ((n : ℤ) - 2 * (k : ℤ)) ∧
      E ℂ 1 u = 0 := by
  classical
  let μ := Nat.Partition.twoRowPartition n k hk
  let D := YoungDiagram.ofPartition μ
  let eFin : Fin D.card ≃ Fin n := finCongr (YoungDiagram.card_ofPartition μ)
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  let ρD := PiTensorProduct.reindexRepresentation ℂ (StandardModule ℂ 1) (Fin D.card)
  have hrow_lt : ∀ a : Fin D.card, t.rowIndex a < 2 := fun a => by
    have hmem : (t.rowIndex a, t.colIndex a) ∈ D := TauCeti.YoungTableau.rowIndex_colIndex_mem t a
    have hlt := D.mem_iff_lt_colLen.mp hmem
    have hanti := D.colLen_anti 0 (t.colIndex a) (Nat.zero_le _)
    have hcol : D.colLen 0 ≤ 2 := Nat.Partition.colLen_zero_ofPartition_twoRowPartition_le hk
    omega
  let f : Fin D.card → Fin 2 := fun a => ⟨t.rowIndex a, hrow_lt a⟩
  let bStd : Module.Basis (Fin 2) ℂ (StandardModule ℂ 1) :=
    (Pi.basisFun ℂ (Fin 2)).map (StandardModule.equiv ℂ 1).symm
  have hbStd : ∀ i : Fin 2, bStd i = StandardModule.single ℂ 1 i 1 := fun i =>
    (StandardModule.equiv ℂ 1).injective (by simp [bStd, StandardModule.equiv_single])
  let v : Fin D.card → StandardModule ℂ 1 := fun a => bStd (f a)
  let wD : ⨂[ℂ] _ : Fin D.card, StandardModule ℂ 1 := PiTensorProduct.tprod ℂ v
  let uD : ⨂[ℂ] _ : Fin D.card, StandardModule ℂ 1 :=
    ρD.asAlgebraHom (t.youngSymmetrizerRing ℂ) wD
  let u : ⨂[ℂ] _ : Fin n, StandardModule ℂ 1 :=
    PiTensorProduct.reindex ℂ (fun _ => StandardModule ℂ 1) eFin uD
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro hu0
    have huD0 : uD = 0 := (PiTensorProduct.reindex ℂ (fun _ => StandardModule ℂ 1) eFin).injective
      (by simpa [u] using hu0)
    have hcoeff := TauCeti.YoungTableau.basis_repr_asAlgebraHom_youngSymmetrizerRing bStd t f
      (fun _ _ => Fin.ext_iff)
    have hzero : (Nat.card t.rowSubgroup : ℂ) = 0 := by
      rw [← hcoeff]
      change (Basis.piTensorProduct (fun _ : Fin D.card => bStd)).repr uD f = 0
      rw [huD0, map_zero, Finsupp.zero_apply]
    exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := t.rowSubgroup)).ne' hzero
  · refine ⟨PiTensorProduct.reindex ℂ (fun _ => StandardModule ℂ 1) eFin wD, ?_⟩
    rw [Nat.Partition.asAlgebraHom_youngSymmetrizerRing_eq_conj, LinearMap.comp_apply,
      LinearMap.comp_apply]
    dsimp only [u, uD, ρD, t, eFin, D, μ]
    simp only [LinearEquiv.coe_coe]
    congr 2
    simp [wD, PiTensorProduct.reindex_tprod]
  · have hwD_wt : wD ∈ weightSpace ℂ (⨂[ℂ] _ : Fin D.card, StandardModule ℂ 1)
        ((n : ℤ) - 2 * (k : ℤ)) := by
      have hmem := PiTensorProduct.tprod_mem_weightSpace (R := ℂ)
        (p := fun a : Fin D.card => (1 : ℤ) - 2 * ((f a).1 : ℤ)) v
        (fun a => by
          rw [show v a = StandardModule.single ℂ 1 (f a) 1 from hbStd (f a)]
          exact StandardModule.single_mem_weightSpace ℂ 1 (f a) 1)
      have hsum : ∑ a : Fin D.card, ((1 : ℤ) - 2 * ((f a).1 : ℤ)) = (n : ℤ) - 2 * (k : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum,
          show (D.card : ℤ) = (n : ℤ) from congrArg Nat.cast (YoungDiagram.card_ofPartition μ)]
        congr 2
        have hbij : ∑ a : Fin D.card, ((f a).1 : ℤ) = ∑ c ∈ D.cells, (c.1 : ℤ) :=
          (Fintype.sum_equiv t.symm (fun a => ((f a).1 : ℤ)) (fun c : ↥D.cells => (c.1.1 : ℤ))
            fun _ => rfl).trans (Finset.sum_coe_sort D.cells fun c => (c.1 : ℤ))
        rw [hbij, Finset.sum_congr rfl (fun c hc => show (c.1 : ℤ) = if c.1 = 1 then 1 else 0 by
            have hlt : c.1 < 2 := by
              have := hrow_lt (t ⟨c, hc⟩)
              simpa [TauCeti.YoungTableau.rowIndex_def] using this
            split_ifs <;> omega),
          Finset.sum_boole, ← Nat.Partition.rowLen_ofPartition_twoRowPartition_one hk]
        congr 1
        rw [← Finset.card_range (D.rowLen 1)]
        refine Finset.card_bij (fun c _ => c.2)
          (fun c hc => Finset.mem_range.mpr (by
            have hmem := (Finset.mem_filter.mp hc).1
            have h1 := (Finset.mem_filter.mp hc).2
            exact D.mem_iff_lt_rowLen.mp (h1 ▸ hmem)))
          (fun c₁ hc₁ c₂ hc₂ heq => Prod.ext
            ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm) heq)
          fun j hj => ⟨(1, j), Finset.mem_filter.mpr ⟨D.mem_iff_lt_rowLen.mpr
            (Finset.mem_range.mp hj), rfl⟩, rfl⟩
      simpa [wD, hsum] using hmem
    have huD_wt := (PiTensorProduct.reindex_asAlgebraHom_isHom (R := ℂ)
      (t.youngSymmetrizerRing ℂ)).mapsTo_weightSpace hwD_wt
    exact (PiTensorProduct.reindex_isHom (R := ℂ) (M := fun _ => StandardModule ℂ 1)
      eFin).mapsTo_weightSpace huD_wt
  · have hE_u : E ℂ 1 u = (PiTensorProduct.reindex ℂ (fun _ => StandardModule ℂ 1) eFin)
        (ρD.asAlgebraHom (t.rowSymmetrizerRing ℂ)
          (ρD.asAlgebraHom (t.columnAntisymmetrizerRing ℂ) (E ℂ 1 wD))) := by
      have h1 := LinearMap.congr_fun
        ((PiTensorProduct.reindex_isHom (R := ℂ) (M := fun _ => StandardModule ℂ 1) eFin).map_E 1)
        uD
      have h2 := LinearMap.congr_fun
        ((PiTensorProduct.reindex_asAlgebraHom_isHom (R := ℂ) (t.youngSymmetrizerRing ℂ)).map_E 1)
        wD
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
      dsimp only [u, uD]
      rw [← h1, ← h2, TauCeti.YoungTableau.youngSymmetrizerRing, map_mul, Module.End.mul_apply]
    rw [hE_u, PiTensorProduct.E_one_eq_deriv, PiTensorProduct.deriv_tprod, map_sum]
    have hkill : ∑ a : Fin D.card, ρD.asAlgebraHom (t.columnAntisymmetrizerRing ℂ)
        (PiTensorProduct.tprod ℂ (Function.update v a (E ℂ 1 (v a)))) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        by_cases ha0 : (f a).1 = 0
        · have hEa : E ℂ 1 (v a) = 0 := by
            rw [show v a = StandardModule.single ℂ 1 (f a) 1 from hbStd (f a)]
            simp [StandardModule.E_single, ha0]
          rw [hEa, MultilinearMap.map_update_zero, map_zero]
        · have ha1 : t.rowIndex a = 1 := by
            have := hrow_lt a
            change (f a).1 = 1
            omega
          have hEa : E ℂ 1 (v a) = StandardModule.single ℂ 1 0 1 := by
            rw [show v a = StandardModule.single ℂ 1 (f a) 1 from hbStd (f a),
              show f a = 1 from Fin.ext ha1]
            simp [StandardModule.E_single]
          have hc0_mem : (0, t.colIndex a) ∈ D :=
            D.up_left_mem (Nat.zero_le _) le_rfl (TauCeti.YoungTableau.rowIndex_colIndex_mem t a)
          let b : Fin D.card := t ⟨(0, t.colIndex a), hc0_mem⟩
          have hab : a ≠ b := fun h => by
            have := congrArg t.rowIndex h
            simp [b, ha1, TauCeti.YoungTableau.rowIndex_def] at this
          have hswap_mem : Equiv.swap a b ∈ t.colSubgroup :=
            TauCeti.YoungTableau.swap_mem_colSubgroup (by
              simp [b, TauCeti.YoungTableau.colIndex_def])
          have hfb : f b = 0 := Fin.ext (by simp [f, b, TauCeti.YoungTableau.rowIndex_def])
          rw [hEa]
          refine Representation.asAlgebraHom_sum_signed_subgroup_eq_zero ρD t.colSubgroup
            Equiv.Perm.sign ⟨Equiv.swap a b, hswap_mem, Equiv.Perm.sign_swap hab, ?_⟩
          rw [PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_coe,
            PiTensorProduct.reindex_tprod]
          congr 1
          ext x
          by_cases hxa : x = a
          · subst hxa
            simp [Equiv.swap_apply_left, hab.symm, v, hbStd, hfb]
          · by_cases hxb : x = b
            · subst hxb
              simp [Equiv.swap_apply_right, hab.symm, v, hbStd, hfb]
            · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa]
    rw [hkill, map_zero, map_zero]

end DistSl2

namespace Nat.Partition

/-- Exact representation-independent Casimir eigenvalue identity in `ℤ[S_n]` for every two-row
partition `(n - k, k)` (`2 * k ≤ n`). -/
theorem casimirElement_mul_spechtCentralInt_twoRow {n k : ℕ} (hk : 2 * k ≤ n) :
    casimirElement ℤ (Fin n) * (twoRowPartition n k hk).spechtCentralInt =
      (((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2) • (twoRowPartition n k hk).spechtCentralInt := by
  let μ := twoRowPartition n k hk
  let _ : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ μ)
  let zℂ : Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
    ⟨casimirElement ℂ (Fin n), casimirElement_mem_center ℂ (Fin n)⟩
  obtain ⟨u, hu_ne, ⟨w, hw⟩, hu_wt, hu_hw⟩ :=
    DistSl2.exists_highestWeight_twoRow_youngSymmetrizer hk
  have hcas1 : DistSl2.casimir ℂ u = ((((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : ℂ) • u := by
    rw [DistSl2.casimir_apply_of_mem hu_wt, hu_hw, map_zero, zsmul_zero, zero_add,
      Int.cast_smul_eq_zsmul]
  have hcas2 : DistSl2.casimir ℂ u =
      TauCeti.Representation.centralCharacter (TauCeti.spechtModuleℂ μ).ρ zℂ • u := by
    rw [← DistSl2.asAlgebraHom_casimirElement_eq_casimir ℂ (Fin n), ← hw, ← Module.End.mul_apply,
      ← map_mul, show casimirElement ℂ (Fin n) = (zℂ : MonoidAlgebra ℂ _) from rfl,
      mul_youngSymmetrizerRing_eq_centralCharacter_smul μ zℂ, map_smul, LinearMap.smul_apply, hw]
  have hχ : TauCeti.Representation.centralCharacter (TauCeti.spechtModuleℂ μ).ρ zℂ =
      ((((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : ℂ) :=
    smul_left_injective ℂ hu_ne (hcas2.symm.trans hcas1)
  have hℂ := MonoidAlgebra.mul_charSum_eq_centralCharacter_smul (TauCeti.spechtModuleℂ μ).ρ zℂ
  rw [hχ, ← mapRingHom_intCast_spechtCentralInt μ] at hℂ
  change casimirElement ℂ (Fin n) *
      MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom ℂ) μ.spechtCentralInt =
    ((((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : ℂ) •
      MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom ℂ) μ.spechtCentralInt at hℂ
  rw [← mapRingHom_casimirElement (Int.castRingHom ℂ) (Fin n), ← map_mul] at hℂ
  ext σ
  apply Int.cast_injective (α := ℂ)
  have hcoeff := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) => x.coeff σ) hℂ
  rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom, smul_eq_mul, ← Int.cast_mul] at hcoeff
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  exact hcoeff

/-- Universal complementary Casimir polynomial annihilation on `(StandardModule R 1)^{⊗ n}` over
arbitrary `[CommRing R]`, `n`, and any `S : TwoRowDefectZero R n`. -/
theorem aeval_casimir_compl_eq_zero_twoRow {R : Type*} [CommRing R] {n : ℕ}
    (S : TwoRowDefectZero R n) :
    let ρ := PiTensorProduct.reindexRepresentation R (DistSl2.StandardModule R 1) (Fin n)
    Polynomial.aeval (DistSl2.casimir R (M := ⨂[R] _ : Fin n, DistSl2.StandardModule R 1))
        (∏ k ∈ Finset.range (n / 2 + 1) \ S.indices,
          (Polynomial.X - Polynomial.C ((((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : R))) ∘ₗ
      ρ.asAlgebraHom S.complIdempotent = 0 := by
  classical
  intro ρ
  let polyℤ : Polynomial ℤ := ∏ k ∈ Finset.range (n / 2 + 1) \ S.indices,
    (Polynomial.X - Polynomial.C (((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2))
  let Pℤ : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) :=
    Polynomial.aeval (casimirElement ℤ (Fin n)) polyℤ
  have hPkill : ∀ k (hk : k ∈ Finset.range (n / 2 + 1) \ S.indices),
      Pℤ * (twoRowPartition n k
        (mem_range_half_iff.mp (Finset.mem_sdiff.mp hk).1)).spechtCentralInt = 0 := fun k hk => by
    have hfac : polyℤ = (∏ j ∈ (Finset.range (n / 2 + 1) \ S.indices).erase k,
        (Polynomial.X - Polynomial.C (((n : ℤ) - 2 * (j : ℤ) + 1) ^ 2))) *
        (Polynomial.X - Polynomial.C (((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2)) := by
      dsimp only [polyℤ]
      rw [mul_comm]
      exact (Finset.mul_prod_erase _ _ hk).symm
    have hsub : (casimirElement ℤ (Fin n) - (((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2) • 1) *
        (twoRowPartition n k
          (mem_range_half_iff.mp (Finset.mem_sdiff.mp hk).1)).spechtCentralInt = 0 := by
      rw [sub_mul, smul_mul_assoc, one_mul, casimirElement_mul_spechtCentralInt_twoRow, sub_self]
    simp only [Pℤ, hfac, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, mul_assoc, hsub, mul_zero]
  let bStd : Module.Basis (Fin 2) R (DistSl2.StandardModule R 1) :=
    (Pi.basisFun R (Fin 2)).map (DistSl2.StandardModule.equiv R 1).symm
  have hcompl := asAlgebraHom_compl_eq_zero_of_mul_spechtCentralInt_twoRow bStd S Pℤ hPkill
  rw [map_mul] at hcompl
  have hmapP : MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R) Pℤ =
      Polynomial.aeval (casimirElement R (Fin n)) (polyℤ.map (Int.castRingHom R)) := by
    rw [show Pℤ = Polynomial.aeval (casimirElement ℤ (Fin n)) polyℤ from rfl,
      Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂,
      mapRingHom_casimirElement]
    congr 1
    exact RingHom.ext_int _ _
  have hPR : ρ.asAlgebraHom (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R) Pℤ) =
      Polynomial.aeval (DistSl2.casimir R (M := ⨂[R] _ : Fin n, DistSl2.StandardModule R 1))
        (polyℤ.map (Int.castRingHom R)) := by
    rw [hmapP, ← Polynomial.aeval_algHom_apply, DistSl2.asAlgebraHom_casimirElement_eq_casimir]
  rw [hPR, Module.End.mul_eq_comp] at hcompl
  simp only [polyℤ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Int.coe_castRingHom] at hcompl
  exact hcompl

end Nat.Partition

/-- Unit-separation hypotheses pairing a defect-0 two-row family `S` with complementary eigenvalue
`c₀` for the Casimir primary decomposition on `(StandardModule R 1)^{⊗ n}`. -/
structure Nat.Partition.TwoRowDefectZero.ComplSep {R : Type*} [CommRing R] {n : ℕ}
    (S : Nat.Partition.TwoRowDefectZero R n) (c₀ : R) : Prop where
  compl_isNilpotent : ∀ k ∈ Finset.range (n / 2 + 1) \ S.indices,
    IsNilpotent (((((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : R) - c₀)
  pairwise_isUnit : Set.Pairwise (S.indices : Set ℕ) fun i j =>
    IsUnit (((((n : ℤ) - 2 * (i : ℤ) + 1) ^ 2 : ℤ) : R) -
      ((((n : ℤ) - 2 * (j : ℤ) + 1) ^ 2 : ℤ) : R))
  sep_compl : ∀ k ∈ S.indices,
    IsUnit (((((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : R) - c₀)

namespace DistSl2

section ComplSepBlocks

variable {R : Type*} [CommRing R] {n : ℕ} (S : Nat.Partition.TwoRowDefectZero R n) (c₀ : R)
  (hsep : S.ComplSep c₀)
include hsep

/-- Option-indexed Casimir–Specht idempotent partition of unity, pairwise unit eigenvalue
separation, and nilpotent Casimir annihilation on `(StandardModule R 1)^{⊗ n}`. -/
theorem casimir_specht_option_annihilate :
    let ρ := PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)
    let p : Option S.indices → Module.End R (⨂[R] _ : Fin n, StandardModule R 1) :=
      fun o => o.elim (ρ.asAlgebraHom S.complIdempotent) (fun k => ρ.asAlgebraHom (S.idempotent k))
    let μ : Option S.indices → R :=
      fun o => o.elim c₀ (fun k => ((((n : ℤ) - 2 * (k.1 : ℤ) + 1) ^ 2 : ℤ) : R))
    ∃ e : Option S.indices → ℕ,
      ∑ o : Option S.indices, p o = 1 ∧
      Pairwise (fun o₁ o₂ : Option S.indices => IsUnit (μ o₁ - μ o₂)) ∧
      ∀ o : Option S.indices,
        ((casimir R (M := ⨂[R] _ : Fin n, StandardModule R 1) - μ o • 1) ^ (e o)) ∘ₗ p o = 0 := by
  classical
  intro ρ p μ
  let eig : ℕ → R := fun k => ((((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : R)
  let T : Module.End R (⨂[R] _ : Fin n, StandardModule R 1) := casimir R
  choose m hm using hsep.compl_isNilpotent
  let M : ℕ := ∑ k ∈ (Finset.range (n / 2 + 1) \ S.indices).attach, m k.1 k.2
  refine ⟨fun o => o.elim M (fun _ => 1), ?_, ?_, ?_⟩
  · rw [Fintype.sum_option]
    change ρ.asAlgebraHom S.complIdempotent + ∑ k : S.indices, ρ.asAlgebraHom (S.idempotent k) = 1
    rw [Nat.Partition.TwoRowDefectZero.complIdempotent, map_sub, map_one, map_sum, sub_add_cancel]
  · rintro (⟨⟩ | i) (⟨⟩ | j) hij
    · exact absurd rfl hij
    · simpa [μ, neg_sub] using (hsep.sep_compl j.1 j.2).neg
    · exact hsep.sep_compl i.1 i.2
    · exact hsep.pairwise_isUnit i.2 j.2 fun h => hij (congrArg some (Subtype.ext h))
  · rintro (⟨⟩ | k)
    · have hdvd : (∏ k ∈ Finset.range (n / 2 + 1) \ S.indices,
          (Polynomial.X - Polynomial.C (eig k))) ∣ (Polynomial.X - Polynomial.C c₀) ^ M := by
        rw [show (Polynomial.X - Polynomial.C c₀) ^ M =
            ∏ k ∈ (Finset.range (n / 2 + 1) \ S.indices).attach,
              (Polynomial.X - Polynomial.C c₀) ^ (m k.1 k.2) from
          (Finset.prod_pow_eq_pow_sum _ _ _).symm,
          ← Finset.prod_attach (Finset.range (n / 2 + 1) \ S.indices)
            (fun k => Polynomial.X - Polynomial.C (eig k))]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun k _ => ?_
        have hsub := sub_dvd_pow_sub_pow (Polynomial.X - Polynomial.C c₀)
          (Polynomial.C (eig k.1 - c₀)) (m k.1 k.2)
        rw [← map_pow, hm k.1 k.2, map_zero, sub_zero, map_sub, sub_sub_sub_cancel_right] at hsub
        exact hsub
      obtain ⟨q, hq⟩ := hdvd
      have hpow : (T - c₀ • 1) ^ M =
          Polynomial.aeval T q ∘ₗ Polynomial.aeval T
            (∏ k ∈ Finset.range (n / 2 + 1) \ S.indices,
              (Polynomial.X - Polynomial.C (eig k))) := by
        rw [← Module.End.mul_eq_comp, ← map_mul, mul_comm q, ← hq, map_pow, map_sub,
          Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      change ((T - c₀ • 1) ^ M) ∘ₗ ρ.asAlgebraHom S.complIdempotent = 0
      rw [hpow, LinearMap.comp_assoc, Nat.Partition.aeval_casimir_compl_eq_zero_twoRow S,
        LinearMap.comp_zero]
    · change ((T - eig k.1 • 1) ^ 1) ∘ₗ ρ.asAlgebraHom (S.idempotent k) = 0
      rw [pow_one, ← Module.End.mul_eq_comp]
      dsimp only [T]
      rw [← asAlgebraHom_casimirElement_eq_casimir R (Fin n),
        Nat.Partition.TwoRowDefectZero.idempotent, Nat.Partition.spechtCentralIdempotent, map_smul,
        mul_smul_comm, show eig k.1 • (1 : Module.End R _) = ρ.asAlgebraHom (eig k.1 • 1) by
          rw [map_smul, map_one],
        ← map_sub, ← map_mul, ← Nat.Partition.mapRingHom_casimirElement (Int.castRingHom R),
        sub_mul, ← map_mul, Nat.Partition.casimirElement_mul_spechtCentralInt_twoRow,
        map_zsmul, smul_mul_assoc, one_mul, Int.cast_smul_eq_zsmul, sub_self, map_zero, smul_zero]

/-- General Option-block Casimir–Specht equality on `(StandardModule R 1)^{⊗ n}` over arbitrary
`[CommRing R]`, `n`, `S : Nat.Partition.TwoRowDefectZero R n`, and unit-separated complementary
eigenvalue `c₀` (covering `[CharP R p]`, `IsNilpotent (p : R)`, and `n! ∈ Rˣ` uniformly). -/
theorem casimir_maxGenEigenspace_eq_range_spechtCentralIdempotent_of_compl :
    let ρ := PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin n)
    (∀ k : S.indices,
      (casimir R (M := ⨂[R] _ : Fin n, StandardModule R 1)).maxGenEigenspace
          ((((n : ℤ) - 2 * (k.1 : ℤ) + 1) ^ 2 : ℤ) : R) =
        LinearMap.range (ρ.asAlgebraHom (S.idempotent k))) ∧
    (casimir R (M := ⨂[R] _ : Fin n, StandardModule R 1)).maxGenEigenspace c₀ =
      LinearMap.range (ρ.asAlgebraHom S.complIdempotent) := by
  obtain ⟨_, hsum, hunit, hkill⟩ := casimir_specht_option_annihilate S c₀ hsep
  have hmain := Module.End.maxGenEigenspace_eq_range_of_sum_eq_one
    (casimir R (M := ⨂[R] _ : Fin n, StandardModule R 1)) hsum hunit hkill
  exact ⟨fun k => hmain (some k), hmain none⟩

end ComplSepBlocks

/-- Canonical defect-0 two-row partition family `Icc 2 ((p - 1) / 2)` over `[CharP R p]`. -/
abbrev primeTwoRowDefectZero (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    Nat.Partition.TwoRowDefectZero R p where
  indices := Finset.Icc 2 ((p - 1) / 2)
  two_mul_le k hk := by
    have := Finset.mem_Icc.mp hk
    omega
  isUnit_hookProd k hk :=
    Nat.Partition.isUnit_hookProd_twoRowPartition_prime_of_charP Fact.out (Finset.mem_Icc.mp hk).1 _

/-- Separation hypotheses for `primeTwoRowDefectZero R p` with principal eigenvalue `1`. -/
theorem primeTwoRowDefectZero_sep (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    (primeTwoRowDefectZero R p).ComplSep 1 := by
  have heig : ∀ k : ℕ, 1 ≤ k →
      ((((p : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : R) = (((2 * k - 1) ^ 2 : ℕ) : R) := fun k hk =>
    cast_add_one_sq_eq_of_add_two_mul (p := p) hk (by omega)
  refine ⟨fun k hk => ?_, fun i hi j hj hij => ?_, fun k hk => ?_⟩
  · have hmem := Finset.mem_sdiff.mp hk
    have hlt := Finset.mem_range.mp hmem.1
    have hnot : ¬ (2 ≤ k ∧ k ≤ (p - 1) / 2) := fun h => hmem.2 (Finset.mem_Icc.mpr h)
    have hp2 := (Fact.out : p.Prime).eq_two_or_odd
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · have h0 : (((((p : ℤ) - 2 * ((0 : ℕ) : ℤ) + 1) ^ 2 : ℤ) : R) - 1) = 0 := by
        push_cast
        rw [CharP.cast_eq_zero R p]
        ring
      rw [h0]
      exact IsNilpotent.zero
    · rw [heig 1 le_rfl]
      norm_num
  · dsimp only
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    rw [heig i (by omega), heig j (by omega)]
    exact casimirEig_pairwise_isUnit (R := R) (p := p) (by omega)
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hi'.2⟩))
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)) hij
  · have hk' := Finset.mem_Icc.mp hk
    rw [heig k (by omega), show (1 : R) = (((2 * 1 - 1) ^ 2 : ℕ) : R) by norm_num]
    exact casimirEig_pairwise_isUnit (R := R) (p := p) (by omega)
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩))
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) (by omega)

/-- Exact Schur–Weyl Casimir–Specht block equality on `(StandardModule R 1)^{⊗ p}` over any
`[CommRing R] [Fact p.Prime] [CharP R p]` for ALL primes `p` (including `p = 2` and `p = 3`). -/
theorem casimir_maxGenEigenspace_eq_range_spechtCentralIdempotent
    {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] :
    let ρ := PiTensorProduct.reindexRepresentation R (StandardModule R 1) (Fin p)
    (∀ (k : ℕ) (hk2 : 2 ≤ k) (hkp : k ≤ (p - 1) / 2),
      (casimir R (M := ⨂[R] _ : Fin p, StandardModule R 1)).maxGenEigenspace
          ((((2 * k - 1) ^ 2 : ℕ) : R)) =
        LinearMap.range (ρ.asAlgebraHom
          ((Nat.Partition.twoRowPartition p k (by omega)).spechtCentralIdempotent R
            (Nat.Partition.isUnit_hookProd_twoRowPartition_prime_of_charP Fact.out hk2
              (by omega))))) ∧
    (casimir R (M := ⨂[R] _ : Fin p, StandardModule R 1)).maxGenEigenspace (1 : R) =
      LinearMap.range (1 - ∑ k : Finset.Icc 2 ((p - 1) / 2),
        ρ.asAlgebraHom
          ((Nat.Partition.twoRowPartition p k.1
              (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp k.2).2 |>.trans
                (Nat.mul_div_le (p - 1) 2 |>.trans (Nat.sub_le p 1)))).spechtCentralIdempotent R
            (Nat.Partition.isUnit_hookProd_twoRowPartition_prime_of_charP Fact.out
              (Finset.mem_Icc.mp k.2).1
              (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp k.2).2 |>.trans
                (Nat.mul_div_le (p - 1) 2 |>.trans (Nat.sub_le p 1)))))) := by
  obtain ⟨hblocks, hprinc⟩ :=
    casimir_maxGenEigenspace_eq_range_spechtCentralIdempotent_of_compl
      (primeTwoRowDefectZero R p) 1 (primeTwoRowDefectZero_sep R p)
  refine ⟨fun k hk2 hkp => ?_, ?_⟩
  · have heig := cast_add_one_sq_eq_of_add_two_mul (R := R) (p := p) (a := (p : ℤ) - 2 * (k : ℤ))
      (k := k) (by omega) (by omega)
    simpa [primeTwoRowDefectZero, Nat.Partition.TwoRowDefectZero.idempotent, heig] using
      hblocks ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkp⟩⟩
  · simpa [primeTwoRowDefectZero, Nat.Partition.TwoRowDefectZero.complIdempotent,
      Nat.Partition.TwoRowDefectZero.idempotent, map_sub, map_one, map_sum] using hprinc

end DistSl2
