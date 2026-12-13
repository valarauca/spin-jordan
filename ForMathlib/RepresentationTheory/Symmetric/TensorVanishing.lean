/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.Symmetric.DefectZeroProjective
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tensor-Power Base Change, `colLen 0` Vanishing, Nonvanishing, and Two-Row Complement Annihilation

1. Canonical `ℤ → R` base-change annihilation on tensor powers
   (`PiTensorProduct.reindex_asAlgebraHom_mapRingHom_eq_zero`).
2. Tableau conjugation identity (`Nat.Partition.asAlgebraHom_youngSymmetrizerRing_eq_conj`),
   characteristic-free `colLen 0` vanishing over arbitrary `[CommRing R]` for any finitely spanned
   `V` (`youngSymmetrizerRing`) and any finite-basis `V` (`spechtCentralInt`), and exact basis
   coefficient nonvanishing (`TauCeti.YoungTableau.basis_repr_asAlgebraHom_youngSymmetrizerRing`).
3. Integral two-row resolution (`Nat.Partition.asAlgebraHom_factorial_eq_sum_twoRow`) and general
   rank-2 complementary annihilation
   (`Nat.Partition.asAlgebraHom_compl_eq_zero_of_mul_spechtCentralInt_twoRow`).
-/

open scoped MonoidAlgebra TensorProduct

namespace PiTensorProduct

/-- Canonical `ℤ → R` base change for annihilation of tensor powers under `reindexRepresentation`:
if `z : ℤ[S_n]` kills `(ι → ℤ)^{⊗ n}`, its image in `R[S_n]` kills `V^{⊗ n}` for any `V` with a
finite `R`-basis `b : Module.Basis ι R V`. -/
theorem reindex_asAlgebraHom_mapRingHom_eq_zero {R V ι : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Finite ι] (b : Module.Basis ι R V) {n : ℕ}
    {z : MonoidAlgebra ℤ (Equiv.Perm (Fin n))}
    (hz : (PiTensorProduct.reindexRepresentation ℤ (ι → ℤ) (Fin n)).asAlgebraHom z = 0) :
    (PiTensorProduct.reindexRepresentation R V (Fin n)).asAlgebraHom
      (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R) z) = 0 := by
  classical
  have := Fintype.ofFinite ι
  let ψ : (ι → ℤ) →ₗ[ℤ] V :=
    { toFun := fun f => ∑ i : ι, f i • b i
      map_add' := fun f g => by simp [add_zsmul, Finset.sum_add_distrib]
      map_smul' := fun k f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zsmul]
        rw [← Int.cast_smul_eq_zsmul R, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul R k _).symm }
  have hupd {d : DecidableEq (Fin n)} (g : Fin n → ι → ℤ) (k : Fin n) (x : ι → ℤ) :
      (fun i => ψ (@Function.update _ _ d g k x i)) =
        @Function.update _ _ d (fun i => ψ (g i)) k (ψ x) :=
    funext fun i => by by_cases hik : i = k <;> simp [hik]
  let Φ : (⨂[ℤ] _ : Fin n, (ι → ℤ)) →ₗ[ℤ] (⨂[R] _ : Fin n, V) :=
    PiTensorProduct.lift
      { toFun := fun g => PiTensorProduct.tprod R fun i => ψ (g i)
        map_update_add' := fun g k x y => by
          rw [hupd, map_add, MultilinearMap.map_update_add, ← hupd, ← hupd]
        map_update_smul' := fun g k c x => by
          rw [hupd, map_zsmul, ← Int.cast_smul_eq_zsmul R c,
            MultilinearMap.map_update_smul, Int.cast_smul_eq_zsmul R c, ← hupd] }
  have hΦ : ∀ (a : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (w : ⨂[ℤ] _ : Fin n, (ι → ℤ)),
      Φ ((PiTensorProduct.reindexRepresentation ℤ (ι → ℤ) (Fin n)).asAlgebraHom a w) =
        (PiTensorProduct.reindexRepresentation R V (Fin n)).asAlgebraHom
          (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R) a) (Φ w) := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      intro w
      simp
    | add a₁ a₂ h₁ h₂ =>
      intro w
      simp [map_add, h₁, h₂]
    | single σ k =>
      intro w
      rw [MonoidAlgebra.mapRingHom_single, Representation.asAlgebraHom_single,
        Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.smul_apply,
        Int.coe_castRingHom, Int.cast_smul_eq_zsmul, map_zsmul]
      congr 1
      refine PiTensorProduct.induction_on w (fun r x => ?_)
        (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, map_add, map_add])
      simp only [map_zsmul, PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_coe,
        PiTensorProduct.reindex_tprod, Φ, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
  refine (Basis.piTensorProduct (fun _ : Fin n => b)).ext fun f => ?_
  rw [Basis.piTensorProduct_apply, LinearMap.zero_apply]
  have hhit : Φ (PiTensorProduct.tprod ℤ fun k : Fin n => Pi.single (f k) (1 : ℤ)) =
      PiTensorProduct.tprod R fun k : Fin n => b (f k) := by
    simp only [Φ, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    congr 1
    ext k
    simp [ψ, Pi.single_apply]
  rw [← hhit, ← hΦ z, hz, LinearMap.zero_apply, map_zero]

end PiTensorProduct

namespace Nat.Partition

/-- Conjugating `reindexRepresentation` along `finCongr (card_ofPartition μ)` turns the tableau
Young symmetrizer into `μ.youngSymmetrizerRing R`. -/
theorem asAlgebraHom_youngSymmetrizerRing_eq_conj (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] {n : ℕ} (μ : n.Partition) :
    let D := YoungDiagram.ofPartition μ
    let eFin : Fin D.card ≃ Fin n := finCongr (YoungDiagram.card_ofPartition μ)
    let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
    (PiTensorProduct.reindexRepresentation R V (Fin n)).asAlgebraHom (μ.youngSymmetrizerRing R) =
      (PiTensorProduct.reindex R (fun _ => V) eFin).toLinearMap ∘ₗ
        (PiTensorProduct.reindexRepresentation R V (Fin D.card)).asAlgebraHom
          (t.youngSymmetrizerRing R) ∘ₗ
        (PiTensorProduct.reindex R (fun _ => V) eFin.symm).toLinearMap := by
  intro D eFin t
  have hmap : ∀ a : MonoidAlgebra R (Equiv.Perm (Fin D.card)),
      (PiTensorProduct.reindexRepresentation R V (Fin n)).asAlgebraHom
          (MonoidAlgebra.mapDomainRingHom R eFin.permCongrHom.toMonoidHom a) =
        (PiTensorProduct.reindex R (fun _ => V) eFin).toLinearMap ∘ₗ
          (PiTensorProduct.reindexRepresentation R V (Fin D.card)).asAlgebraHom a ∘ₗ
          (PiTensorProduct.reindex R (fun _ => V) eFin.symm).toLinearMap := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, h₁, h₂]
    | single g r =>
      refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
      simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        Representation.asAlgebraHom_single, LinearMap.compMultilinearMap_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, map_smul, LinearEquiv.coe_coe,
        PiTensorProduct.reindexRepresentation_apply, PiTensorProduct.reindex_tprod]
      congr 2
  exact hmap (t.youngSymmetrizerRing R)

/-- Universal characteristic-free vanishing of `youngSymmetrizerRing R` on `V^{⊗ n}` for any
finitely spanned `V` with `Fintype.card ι < (YoungDiagram.ofPartition μ).colLen 0`. -/
theorem asAlgebraHom_youngSymmetrizerRing_eq_zero_of_lt_colLen {R V ι : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Fintype ι] {v : ι → V}
    (hv : Submodule.span R (Set.range v) = ⊤) {n : ℕ} {μ : n.Partition}
    (hcol : Fintype.card ι < (YoungDiagram.ofPartition μ).colLen 0) :
    (PiTensorProduct.reindexRepresentation R V (Fin n)).asAlgebraHom
      (μ.youngSymmetrizerRing R) = 0 := by
  classical
  let D := YoungDiagram.ofPartition μ
  let eFin : Fin D.card ≃ Fin n := finCongr (YoungDiagram.card_ofPartition μ)
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  let ρD := PiTensorProduct.reindexRepresentation R V (Fin D.card)
  have hpure : ∀ f : Fin n → ι,
      (PiTensorProduct.reindexRepresentation R V (Fin n)).asAlgebraHom (μ.youngSymmetrizerRing R)
        (PiTensorProduct.tprod R fun i => v (f i)) = 0 := by
    intro f
    rw [asAlgebraHom_youngSymmetrizerRing_eq_conj, LinearMap.comp_apply, LinearMap.comp_apply,
      TauCeti.YoungTableau.youngSymmetrizerRing, map_mul, Module.End.mul_apply]
    have hkill : ρD.asAlgebraHom (t.columnAntisymmetrizerRing R)
        ((PiTensorProduct.reindex R (fun _ => V) eFin.symm)
          (PiTensorProduct.tprod R fun i => v (f i))) = 0 := by
      rw [PiTensorProduct.reindex_tprod]
      let colMap : Fin (D.colLen 0) → ι := fun r =>
        f (eFin (t ⟨(r.1, 0), D.mem_iff_lt_colLen.mpr r.2⟩))
      obtain ⟨r₁, r₂, hne, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt colMap ((Fintype.card_fin _).symm ▸ hcol)
      let a₁ := t ⟨(r₁.1, 0), D.mem_iff_lt_colLen.mpr r₁.2⟩
      let a₂ := t ⟨(r₂.1, 0), D.mem_iff_lt_colLen.mpr r₂.2⟩
      have ha : a₁ ≠ a₂ := fun h => hne (Fin.ext (by
        have := congrArg (fun c : ↥D.cells => c.1.1) (t.injective h)
        simpa using this))
      refine Representation.asAlgebraHom_sum_signed_subgroup_eq_zero ρD t.colSubgroup
        Equiv.Perm.sign ⟨Equiv.swap a₁ a₂, ?_, Equiv.Perm.sign_swap ha, ?_⟩
      · exact TauCeti.YoungTableau.swap_mem_colSubgroup (by
          simp [a₁, a₂, TauCeti.YoungTableau.colIndex_def])
      · rw [PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_coe,
          PiTensorProduct.reindex_tprod]
        congr 1
        ext k
        simp only [Equiv.symm_symm, Equiv.symm_swap, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · subst h1
          exact congrArg v heq.symm
        · subst h2
          exact congrArg v heq
        · rfl
    dsimp only [ρD, t, eFin, D] at hkill
    simp only [LinearEquiv.coe_coe, hkill, map_zero]
  refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  have hex : ∀ k : Fin n, ∃ c : ι → R, ∑ i : ι, c i • v i = x k := fun k => by
    have hx : x k ∈ Submodule.span R (Set.range v) := hv.symm ▸ Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun R).mp hx
  choose c hc using hex
  have hx : x = fun k => ∑ i : ι, c k i • v i := funext fun k => (hc k).symm
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
  rw [hx, (PiTensorProduct.tprod R).map_sum_finset, map_sum]
  exact Finset.sum_eq_zero fun f _ => by
    rw [(PiTensorProduct.tprod R).map_smul_univ, map_smul, hpure f, smul_zero]

/-- Characteristic-free vanishing of `spechtCentralInt` on `V^{⊗ n}` for any `V` with a finite
`R`-basis `b : Module.Basis ι R V` and `Fintype.card ι < (YoungDiagram.ofPartition μ).colLen 0`. -/
theorem asAlgebraHom_spechtCentralInt_eq_zero_of_lt_colLen {R V ι : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Fintype ι] (b : Module.Basis ι R V) {n : ℕ} {μ : n.Partition}
    (hcol : Fintype.card ι < (YoungDiagram.ofPartition μ).colLen 0) :
    (PiTensorProduct.reindexRepresentation R V (Fin n)).asAlgebraHom
      (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R) μ.spechtCentralInt) =
      0 := by
  refine PiTensorProduct.reindex_asAlgebraHom_mapRingHom_eq_zero b ?_
  let ρℤ := PiTensorProduct.reindexRepresentation ℤ (ι → ℤ) (Fin n)
  have hy0 : ρℤ.asAlgebraHom (μ.youngSymmetrizerRing ℤ) = 0 :=
    asAlgebraHom_youngSymmetrizerRing_eq_zero_of_lt_colLen (Pi.basisFun ℤ ι).span_eq hcol
  have hmul0 : (μ.hookProd : ℕ) • ρℤ.asAlgebraHom μ.spechtCentralInt = 0 := by
    have hconj := hookProd_smul_spechtCentral_eq_sum_conj ℤ μ
    have hmap : MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom ℤ)
        μ.spechtCentralInt = μ.spechtCentralInt := by
      ext σ
      simp
    rw [hmap] at hconj
    rw [← map_nsmul, hconj, map_sum]
    exact Finset.sum_eq_zero fun σ _ => by simp [map_mul, hy0]
  let B := Basis.piTensorProduct (fun _ : Fin n => Pi.basisFun ℤ ι)
  refine LinearMap.ext fun w => B.repr.injective <| Finsupp.ext fun f => ?_
  have h0 : B.repr (((μ.hookProd : ℕ) • ρℤ.asAlgebraHom μ.spechtCentralInt) w) f = 0 := by
    rw [hmul0, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  rw [← Nat.cast_smul_eq_nsmul ℤ, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul] at h0
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  exact (Int.mul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr μ.hookProd_pos.ne')

/-- Integral two-row resolution of `n! • id` on `(Fin 2 → ℤ)^{⊗ n}`: every partition with
`colLen 0 ≥ 3` vanishes, leaving the exact sum over `twoRowPartition n k`. -/
theorem asAlgebraHom_factorial_eq_sum_twoRow (n : ℕ) :
    let ρℤ := PiTensorProduct.reindexRepresentation ℤ (Fin 2 → ℤ) (Fin n)
    (n.factorial : ℤ) • (1 : Module.End ℤ (⨂[ℤ] _ : Fin n, (Fin 2 → ℤ))) =
      ∑ k ∈ (Finset.range (n / 2 + 1)).attach,
        (Module.finrank ℚ (TauCeti.spechtModule
          (twoRowPartition n k.1 (mem_range_half_iff.mp k.2))) : ℤ) •
        ρℤ.asAlgebraHom
          (twoRowPartition n k.1 (mem_range_half_iff.mp k.2)).spechtCentralInt := by
  classical
  intro ρℤ
  have hsum := congrArg ρℤ.asAlgebraHom (sum_finrank_smul_spechtCentralInt n)
  rw [map_zsmul, map_one, map_sum] at hsum
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun μ : n.Partition => (YoungDiagram.ofPartition μ).colLen 0 ≤ 2)]
  have hgt : ∑ μ ∈ Finset.univ.filter
        (fun μ : n.Partition => ¬ (YoungDiagram.ofPartition μ).colLen 0 ≤ 2),
      ρℤ.asAlgebraHom ((Module.finrank ℚ (TauCeti.spechtModule μ) : ℤ) • μ.spechtCentralInt) = 0 :=
    Finset.sum_eq_zero fun μ hμ => by
      have hcol : Fintype.card (Fin 2) < (YoungDiagram.ofPartition μ).colLen 0 := by
        have := (Finset.mem_filter.mp hμ).2
        simp only [Fintype.card_fin]
        omega
      have h0 := asAlgebraHom_spechtCentralInt_eq_zero_of_lt_colLen (Pi.basisFun ℤ (Fin 2)) hcol
      have hmap : MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom ℤ)
          μ.spechtCentralInt = μ.spechtCentralInt := by
        ext σ
        simp
      rw [hmap] at h0
      rw [map_zsmul, h0, zsmul_zero]
  rw [hgt, add_zero]
  refine (Finset.sum_nbij'
    (fun k : {k // k ∈ Finset.range (n / 2 + 1)} =>
      twoRowPartition n k.1 (mem_range_half_iff.mp k.2))
    (fun μ => if hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ 2 then
      ⟨(YoungDiagram.ofPartition μ).rowLen 1, Finset.mem_range.mpr (by
        obtain ⟨j, hj, rfl⟩ := exists_twoRowPartition_of_colLen_le_two hcol
        rw [rowLen_ofPartition_twoRowPartition_one]
        omega)⟩
      else ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩)
    (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      colLen_zero_ofPartition_twoRowPartition_le _⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun k _ => by
      simp only [colLen_zero_ofPartition_twoRowPartition_le, ↓reduceDIte]
      exact Subtype.ext (rowLen_ofPartition_twoRowPartition_one _))
    (fun μ hμ => by
      have hcol := (Finset.mem_filter.mp hμ).2
      simp only [hcol, ↓reduceDIte]
      obtain ⟨j, hj, rfl⟩ := exists_twoRowPartition_of_colLen_le_two hcol
      have heq : (YoungDiagram.ofPartition (twoRowPartition n j hj)).rowLen 1 = j :=
        rowLen_ofPartition_twoRowPartition_one hj
      exact Nat.Partition.ext (by simp [heq]))
    (fun _ _ => by rw [map_zsmul])).symm

/-- Universal complementary annihilation on `V^{⊗ n}` for any rank-2 free `R`-module `V`
(`b : Module.Basis (Fin 2) R V`), any `S : TwoRowDefectZero R n`, and any integral element
`a : ℤ[S_n]` killing all complementary two-row Specht central elements. -/
theorem asAlgebraHom_compl_eq_zero_of_mul_spechtCentralInt_twoRow {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (b : Module.Basis (Fin 2) R V) {n : ℕ}
    (S : TwoRowDefectZero R n) (a : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (ha : ∀ k (h : k ∈ Finset.range (n / 2 + 1) \ S.indices),
      a * (twoRowPartition n k (mem_range_half_iff.mp (Finset.mem_sdiff.mp h).1)).spechtCentralInt =
        0) :
    (PiTensorProduct.reindexRepresentation R V (Fin n)).asAlgebraHom
      (MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R) a *
        S.complIdempotent) = 0 := by
  classical
  have hs : S.indices ⊆ Finset.range (n / 2 + 1) := S.indices_subset_range_half
  let H : S.indices → ℕ := fun k => (twoRowPartition n k.1 (S.two_mul_le k.1 k.2)).hookProd
  let D : ℕ := ∏ k : S.indices, H k
  let Qℤ : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) :=
    (D : ℤ) • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) -
      ∑ k : S.indices, ((∏ j ∈ Finset.univ.erase k, H j : ℕ) : ℤ) •
        (twoRowPartition n k.1 (S.two_mul_le k.1 k.2)).spechtCentralInt
  let ρℤ := PiTensorProduct.reindexRepresentation ℤ (Fin 2 → ℤ) (Fin n)
  let term : ∀ (k : ℕ), k ∈ Finset.range (n / 2 + 1) →
      Module.End ℤ (⨂[ℤ] _ : Fin n, (Fin 2 → ℤ)) := fun k h =>
    (Module.finrank ℚ (TauCeti.spechtModule (twoRowPartition n k (mem_range_half_iff.mp h))) : ℤ) •
      ρℤ.asAlgebraHom (twoRowPartition n k (mem_range_half_iff.mp h)).spechtCentralInt
  let Sℤ : Module.End ℤ (⨂[ℤ] _ : Fin n, (Fin 2 → ℤ)) :=
    ∑ k : S.indices, ((∏ j ∈ Finset.univ.erase k, H j : ℕ) : ℤ) •
      ρℤ.asAlgebraHom (twoRowPartition n k.1 (S.two_mul_le k.1 k.2)).spechtCentralInt
  have hfacQ : (n.factorial : ℤ) • ρℤ.asAlgebraHom Qℤ =
      (D : ℤ) • ∑ k ∈ (Finset.range (n / 2 + 1) \ S.indices).attach,
        term k.1 (Finset.mem_sdiff.mp k.2).1 := by
    rw [show ρℤ.asAlgebraHom Qℤ = (D : ℤ) • 1 - Sℤ by simp [Qℤ, Sℤ, map_sub, map_sum],
      smul_sub, smul_comm (n.factorial : ℤ) (D : ℤ), asAlgebraHom_factorial_eq_sum_twoRow n]
    have hsplit : ∑ k ∈ (Finset.range (n / 2 + 1)).attach, term k.1 k.2 =
        (∑ k ∈ S.indices.attach, term k.1 (hs k.2)) +
        (∑ k ∈ (Finset.range (n / 2 + 1) \ S.indices).attach,
          term k.1 (Finset.mem_sdiff.mp k.2).1) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (n / 2 + 1)).attach)
        (fun k => k.1 ∈ S.indices)]
      congr 1
      · exact Finset.sum_bij (fun k h => ⟨k.1, (Finset.mem_filter.mp h).2⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun k _ => ⟨⟨k.1, hs k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, k.2⟩,
            Subtype.ext rfl⟩)
          (fun _ _ => rfl)
      · exact Finset.sum_bij
          (fun k h => ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, (Finset.mem_filter.mp h).2⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun k _ => ⟨⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp k.2).2⟩,
            Subtype.ext rfl⟩)
          (fun _ _ => rfl)
    change (D : ℤ) • (∑ k ∈ (Finset.range (n / 2 + 1)).attach, term k.1 k.2) - _ = _
    have hcancel : (D : ℤ) • (∑ k ∈ S.indices.attach, term k.1 (hs k.2)) -
        (n.factorial : ℤ) • Sℤ = 0 := by
      dsimp only [Sℤ]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.univ_eq_attach, sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [term]
      rw [smul_smul, smul_smul]
      congr 1
      have hmul : D * Module.finrank ℚ
            (TauCeti.spechtModule (twoRowPartition n k.1 (S.two_mul_le k.1 k.2))) =
          n.factorial * ∏ j ∈ Finset.univ.erase k, H j := by
        rw [show D = (∏ j ∈ Finset.univ.erase k, H j) * H k from
          (Finset.prod_erase_mul Finset.univ H (Finset.mem_univ k)).symm,
          mul_assoc, mul_comm (H k),
          finrank_spechtModule_mul_hookProd (twoRowPartition n k.1 (S.two_mul_le k.1 k.2)),
          mul_comm]
      exact_mod_cast hmul
    rw [hsplit, smul_add, add_sub_right_comm, hcancel, zero_add]
  have haQ0 : ρℤ.asAlgebraHom (a * Qℤ) = 0 := by
    have hfacPQ : (n.factorial : ℤ) • ρℤ.asAlgebraHom (a * Qℤ) = 0 := by
      rw [map_mul, ← mul_smul_comm, hfacQ, mul_smul_comm, Finset.mul_sum]
      have hsum0 : ∑ k ∈ (Finset.range (n / 2 + 1) \ S.indices).attach,
          ρℤ.asAlgebraHom a * term k.1 (Finset.mem_sdiff.mp k.2).1 = 0 :=
        Finset.sum_eq_zero fun k _ => by
          dsimp only [term]
          rw [mul_smul_comm, ← map_mul, ha k.1 k.2, map_zero, smul_zero]
      rw [hsum0, smul_zero]
    let B := Basis.piTensorProduct (fun _ : Fin n => Pi.basisFun ℤ (Fin 2))
    refine LinearMap.ext fun w => B.repr.injective <| Finsupp.ext fun g => ?_
    have h0 : B.repr (((n.factorial : ℤ) • ρℤ.asAlgebraHom (a * Qℤ)) w) g = 0 := by
      rw [hfacPQ, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
    rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    exact (Int.mul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr (Nat.factorial_pos n).ne')
  have hR0 := PiTensorProduct.reindex_asAlgebraHom_mapRingHom_eq_zero b haQ0
  have hQR : MonoidAlgebra.mapRingHom (Equiv.Perm (Fin n)) (Int.castRingHom R) Qℤ =
      (D : R) • S.complIdempotent := by
    simp only [Qℤ, TwoRowDefectZero.complIdempotent, TwoRowDefectZero.idempotent, map_sub, map_sum,
      map_zsmul, map_one, smul_sub, Finset.smul_sum]
    simp only [← Int.cast_smul_eq_zsmul R, Int.cast_natCast]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [spechtCentralIdempotent, smul_smul]
    congr 1
    have hDmul : (D : R) = ((∏ j ∈ Finset.univ.erase k, H j : ℕ) : R) * (H k : R) := by
      rw [← Nat.cast_mul]
      exact congrArg Nat.cast (Finset.prod_erase_mul Finset.univ H (Finset.mem_univ k)).symm
    rw [hDmul, mul_assoc, IsUnit.mul_val_inv (S.isUnit_hookProd k.1 k.2), mul_one]
  rw [map_mul, hQR, mul_smul_comm, map_smul] at hR0
  have hD_unit : IsUnit (D : R) := by
    rw [show (D : R) = ∏ k : S.indices, (H k : R) from Nat.cast_prod _ _]
    exact Finset.prod_induction _ (IsUnit ·) (fun _ _ => IsUnit.mul) isUnit_one
      fun k _ => S.isUnit_hookProd k.1 k.2
  obtain ⟨uD, huD⟩ := hD_unit
  rw [← huD, ← Units.smul_def] at hR0
  simpa using congrArg (uD⁻¹ • ·) hR0

end Nat.Partition

namespace TauCeti.YoungTableau

/-- Exact basis-coordinate formula for `t.youngSymmetrizerRing R` on `V^{⊗ D.card}` over any
`[CommRing R]` and any basis `b : Module.Basis ι R V`: whenever `f : Fin D.card → ι` has the rows
of `t` as its exact fibers, the `f`-coordinate of `y_t · (⨂ b (f a))` equals `|rowSubgroup t|`. -/
theorem basis_repr_asAlgebraHom_youngSymmetrizerRing {R V ι : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {D : YoungDiagram}
    (t : YoungTableau D) (f : Fin D.card → ι)
    (hf : ∀ a c : Fin D.card, f a = f c ↔ t.rowIndex a = t.rowIndex c) :
    (Basis.piTensorProduct (fun _ : Fin D.card => b)).repr
        ((PiTensorProduct.reindexRepresentation R V (Fin D.card)).asAlgebraHom
          (t.youngSymmetrizerRing R) (PiTensorProduct.tprod R fun a => b (f a))) f =
      (Nat.card t.rowSubgroup : R) := by
  classical
  let B := Basis.piTensorProduct (fun _ : Fin D.card => b)
  let ρD := PiTensorProduct.reindexRepresentation R V (Fin D.card)
  have hperm : ∀ σ : Equiv.Perm (Fin D.card),
      B.repr (ρD σ (PiTensorProduct.tprod R fun a => b (f a))) f =
        if σ ∈ t.rowSubgroup then (1 : R) else 0 := fun σ => by
    have hre : ρD σ (PiTensorProduct.tprod R fun a => b (f a)) = B (fun a => f (σ⁻¹ a)) := by
      simp [ρD, B, PiTensorProduct.reindexRepresentation_apply, PiTensorProduct.reindex_tprod,
        Basis.piTensorProduct_apply]
    rw [hre, B.repr_self, Finsupp.single_apply]
    have hiff : ((fun a => f (σ⁻¹ a)) = f) ↔ σ ∈ t.rowSubgroup := by
      rw [← Subgroup.inv_mem_iff, mem_rowSubgroup, funext_iff]
      exact ⟨fun h a => (hf _ _).mp (h a), fun h a => (hf _ _).mpr (h a)⟩
    exact if_congr hiff rfl rfl
  change B.repr (ρD.asAlgebraHom (t.youngSymmetrizerRing R)
    (PiTensorProduct.tprod R fun a => b (f a))) f = _
  simp only [youngSymmetrizerRing, rowSymmetrizerRing, columnAntisymmetrizerRing,
    Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, map_sum,
    Representation.asAlgebraHom_single, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  simp_rw [hperm]
  have hinner : ∀ p : t.rowSubgroup,
      ∑ q : t.colSubgroup, ((Equiv.Perm.sign q.1 : ℤ) : R) *
        (if p.1 * q.1 ∈ t.rowSubgroup then (1 : R) else 0) = 1 := fun p => by
    rw [Finset.sum_eq_single (1 : t.colSubgroup)]
    · simp [p.2]
    · intro q _ hq1
      have hnot : p.1 * q.1 ∉ t.rowSubgroup := fun hmem => by
        have hqr : q.1 ∈ t.rowSubgroup := (Subgroup.mul_mem_cancel_left t.rowSubgroup p.2).mp hmem
        have hbot : q.1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin D.card))) :=
          rowSubgroup_inf_colSubgroup_eq_bot t ▸ ⟨hqr, q.2⟩
        exact hq1 (Subtype.ext (Subgroup.mem_bot.mp hbot))
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ 1) h
  rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]

end TauCeti.YoungTableau
