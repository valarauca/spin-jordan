/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.KoszulComplex.Differential
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Projective Contracting Homotopy for the Symmetric–Exterior Koszul Complex

Constructs the denominator-free min-variable contracting homotopy on `⋀ K ⊗[R] S K` over any
`[CommRing R]` for any basis `b` (via `koszulDiffAlg_naturality` on the mixed basis projections
`koszulMixProj` and right `S(K)`-linearity, with zero coordinate expansions or permutation signs),
retracts it to arbitrary `[Module.Projective R K]` (`exists_koszulAlgHomotopy`), and extracts the
graded homotopy `exists_koszulHomotopy`.
-/

open scoped TensorProduct

namespace KoszulComplex

variable (R : Type*) [CommRing R]

/-- Unpackaged contracting-homotopy relation `d_f ∘ H + H ∘ d_f = id - (map 0 ⊗ map g)`. -/
def IsKoszulAlgHomotopy {K V : Type*} [AddCommGroup K] [Module R K]
    [AddCommGroup V] [Module R V] (f : K →ₗ[R] V) (g : V →ₗ[R] V)
    (H : ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V →ₗ[R]
      ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R V) : Prop :=
  koszulDiffAlg R f ∘ₗ H + H ∘ₗ koszulDiffAlg R f =
    LinearMap.id - TensorProduct.map (ExteriorAlgebra.map (0 : K →ₗ[R] K)).toLinearMap
      (SymmetricAlgebra.map R g).toLinearMap

section BasisHomotopy

variable {K κ : Type*} [AddCommGroup K] [Module R K] [LinearOrder κ] (b : Module.Basis κ R K)

/-- Mixed basis projection `map (proj (m < ·)) ⊗ map (proj (m ≤ ·))` on `⋀ K ⊗ S K`. -/
noncomputable def koszulMixProj (m : κ) :
    ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R K →ₗ[R]
      ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R K := by
  classical
  exact TensorProduct.map
    (ExteriorAlgebra.map (b.constr R fun i => if m < i then b i else 0)).toLinearMap
    (SymmetricAlgebra.map R (b.constr R fun i => if m ≤ i then b i else 0)).toLinearMap

theorem koszulMixProj_tmul (m : κ) (S : Finset κ) (α : κ →₀ ℕ) :
    koszulMixProj R b m (b.ExteriorAlgebra S ⊗ₜ[R] SymmetricAlgebra.basisMonomials R b α) =
      if (∀ i ∈ S, m < i) ∧ (∀ i ∈ α.support, m ≤ i) then
        b.ExteriorAlgebra S ⊗ₜ[R] SymmetricAlgebra.basisMonomials R b α
      else 0 := by
  classical
  simp only [koszulMixProj, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    ExteriorAlgebra.map_proj_basis, SymmetricAlgebra.map_proj_basisMonomials]
  split_ifs <;> simp_all

theorem koszulMixProj_tmul_of_mem (m : κ) {S : Finset κ} {α : κ →₀ ℕ}
    (hS : ∀ i ∈ S, m < i) (hα : ∀ i ∈ α.support, m ≤ i) :
    koszulMixProj R b m (b.ExteriorAlgebra S ⊗ₜ[R] SymmetricAlgebra.basisMonomials R b α) =
      b.ExteriorAlgebra S ⊗ₜ[R] SymmetricAlgebra.basisMonomials R b α := by
  rw [koszulMixProj_tmul]
  exact ite_eq_left_iff.mpr fun h => absurd ⟨hS, hα⟩ h

/-- Extensionality on `range (koszulMixProj R b m)`: two maps agree after `koszulMixProj R b m` iff
they agree on basis tensors `e_S ⊗ₜ e^α` with `m < S` and `m ≤ α.support`. -/
theorem koszulMixProj_comp_ext {M : Type*} [AddCommGroup M] [Module R M] (m : κ)
    {f g : ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R K →ₗ[R] M}
    (h : ∀ (S : Finset κ) (α : κ →₀ ℕ), (∀ i ∈ S, m < i) → (∀ i ∈ α.support, m ≤ i) →
      f (b.ExteriorAlgebra S ⊗ₜ[R] SymmetricAlgebra.basisMonomials R b α) =
        g (b.ExteriorAlgebra S ⊗ₜ[R] SymmetricAlgebra.basisMonomials R b α)) :
    f ∘ₗ koszulMixProj R b m = g ∘ₗ koszulMixProj R b m := by
  classical
  refine ((b.ExteriorAlgebra).tensorProduct (SymmetricAlgebra.basisMonomials R b)).ext fun ⟨S, α⟩ =>
    ?_
  simp only [LinearMap.comp_apply, Module.Basis.tensorProduct_apply, koszulMixProj_tmul]
  split_ifs with hp
  · exact h S α hp.1 hp.2
  · simp

/-- Denominator-free min-variable contracting homotopy on `⋀ K ⊗ S K` for any basis `b`. -/
noncomputable def koszulAlgHomotopyOfBasis :
    ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R K →ₗ[R]
      ExteriorAlgebra R K ⊗[R] SymmetricAlgebra R K := by
  classical
  exact ((b.ExteriorAlgebra).tensorProduct (SymmetricAlgebra.basisMonomials R b)).constr R fun p =>
    if h : (p.1 ∪ p.2.support).Nonempty then
      let m := (p.1 ∪ p.2.support).min' h
      if m ∈ p.1 then 0
      else b.ExteriorAlgebra (insert m p.1) ⊗ₜ[R]
        SymmetricAlgebra.basisMonomials R b (p.2 - Finsupp.single m 1)
    else 0

theorem koszulMixProj_diffAlg (m : κ) :
    koszulMixProj R b m ∘ₗ koszulDiffAlg R (LinearMap.id : K →ₗ[R] K) ∘ₗ koszulMixProj R b m =
      koszulDiffAlg R (LinearMap.id : K →ₗ[R] K) ∘ₗ koszulMixProj R b m := by
  classical
  let πlt : K →ₗ[R] K := b.constr R fun i => if m < i then b i else 0
  let πle : K →ₗ[R] K := b.constr R fun i => if m ≤ i then b i else 0
  have hcomp : πle ∘ₗ πlt = LinearMap.id ∘ₗ πlt :=
    b.ext fun i => by by_cases hi : m < i <;> simp [πlt, πle, hi, le_of_lt]
  have hnat : koszulMixProj R b m ∘ₗ koszulDiffAlg R πlt =
      koszulDiffAlg R (LinearMap.id : K →ₗ[R] K) ∘ₗ koszulMixProj R b m :=
    koszulDiffAlg_naturality R hcomp
  have hidem : koszulMixProj R b m ∘ₗ koszulMixProj R b m = koszulMixProj R b m := by
    simpa [LinearMap.id_comp] using koszulMixProj_comp_ext R b m
      (f := koszulMixProj R b m) (g := LinearMap.id) fun S α hS hα =>
        koszulMixProj_tmul_of_mem R b m hS hα
  rw [← hnat, ← LinearMap.comp_assoc, hidem, hnat]

theorem koszulAlgHomotopy_mulLeft_mixProj (m : κ) :
    koszulAlgHomotopyOfBasis R b ∘ₗ
        (LinearMap.mulLeft R (ExteriorAlgebra.ι R (b m))).rTensor _ ∘ₗ koszulMixProj R b m = 0 := by
  classical
  rw [← LinearMap.comp_assoc, ← LinearMap.zero_comp (koszulMixProj R b m)]
  refine koszulMixProj_comp_ext R b m fun S α hS hα => ?_
  have hne : (insert m S ∪ α.support).Nonempty := by simp
  have hmin : (insert m S ∪ α.support).min' hne = m :=
    le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun y hy => by
      rcases Finset.mem_union.mp hy with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact le_rfl
        · exact le_of_lt (hS y h1')
      · exact hα y h2)
  let B := (b.ExteriorAlgebra).tensorProduct (SymmetricAlgebra.basisMonomials R b)
  have hmul : (LinearMap.mulLeft R (ExteriorAlgebra.ι R (b m))).rTensor _
      (b.ExteriorAlgebra S ⊗ₜ[R] SymmetricAlgebra.basisMonomials R b α) = B (insert m S, α) := by
    simp [B, ExteriorAlgebra.ι_mul_basis_of_lt R b hS]
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, hmul]
  rw [koszulAlgHomotopyOfBasis, Module.Basis.constr_basis]
  simp only [hne, ↓reduceDIte, hmin, Finset.mem_insert_self, ↓reduceIte]

theorem koszulAlgHomotopy_mulRight_mixProj (m : κ) :
    koszulAlgHomotopyOfBasis R b ∘ₗ
        (LinearMap.mulLeft R (SymmetricAlgebra.ι R K (b m))).lTensor _ ∘ₗ koszulMixProj R b m =
      (LinearMap.mulLeft R (ExteriorAlgebra.ι R (b m))).rTensor _ ∘ₗ koszulMixProj R b m := by
  classical
  rw [← LinearMap.comp_assoc]
  refine koszulMixProj_comp_ext R b m fun S α hS hα => ?_
  have hm_supp : m ∈ (α + Finsupp.single m 1).support := Finsupp.mem_support_iff.mpr (by simp)
  have hne : (S ∪ (α + Finsupp.single m 1).support).Nonempty := ⟨m, by simp [hm_supp]⟩
  have hmin : (S ∪ (α + Finsupp.single m 1).support).min' hne = m :=
    le_antisymm (Finset.min'_le _ _ (by simp [hm_supp])) (Finset.le_min' _ _ _ fun y hy => by
      rcases Finset.mem_union.mp hy with h1 | h2
      · exact le_of_lt (hS y h1)
      · rcases Finset.mem_union.mp (Finsupp.support_add h2) with h2' | h2'
        · exact hα y h2'
        · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h2')).symm.le)
  have hmS : m ∉ S := fun hm => (hS m hm).false
  let B := (b.ExteriorAlgebra).tensorProduct (SymmetricAlgebra.basisMonomials R b)
  have hmul : (LinearMap.mulLeft R (SymmetricAlgebra.ι R K (b m))).lTensor _
      (b.ExteriorAlgebra S ⊗ₜ[R] SymmetricAlgebra.basisMonomials R b α) =
      B (S, α + Finsupp.single m 1) := by
    simp [B, SymmetricAlgebra.ι_mul_basisMonomials]
  simp only [LinearMap.comp_apply, hmul]
  rw [koszulAlgHomotopyOfBasis, Module.Basis.constr_basis]
  simp only [hne, ↓reduceDIte, hmin, hmS, ↓reduceIte, add_tsub_cancel_right]
  simp [ExteriorAlgebra.ι_mul_basis_of_lt R b hS]

end BasisHomotopy

theorem exists_koszulAlgHomotopy_of_basis {K κ : Type*} [AddCommGroup K] [Module R K]
    (b : Module.Basis κ R K) :
    ∃ H, IsKoszulAlgHomotopy R (LinearMap.id : K →ₗ[R] K) 0 H := by
  classical
  let : LinearOrder κ := linearOrderOfSTO WellOrderingRel
  let B := (b.ExteriorAlgebra).tensorProduct (SymmetricAlgebra.basisMonomials R b)
  let H := koszulAlgHomotopyOfBasis R b
  let d := koszulDiffAlg R (LinearMap.id : K →ₗ[R] K)
  refine ⟨H, B.ext fun ⟨S, α⟩ => ?_⟩
  by_cases hne : (S ∪ α.support).Nonempty
  · set m := (S ∪ α.support).min' hne
    have hε : TensorProduct.map (ExteriorAlgebra.map (0 : K →ₗ[R] K)).toLinearMap
        (SymmetricAlgebra.map R (0 : K →ₗ[R] K)).toLinearMap (B (S, α)) = 0 := by
      rcases Finset.mem_union.mp (Finset.min'_mem (S ∪ α.support) hne) with hmS | hmα
      · have hSmem : b.ExteriorAlgebra S ∈ ⋀[R]^(S.card - 1 + 1) K := by
          rw [Nat.sub_add_cancel (Finset.card_pos.mpr ⟨m, hmS⟩), ExteriorAlgebra.basis_apply]
          exact (exteriorPower.ιMulti_family R S.card b _).2
        simp only [B, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply]
        rw [exteriorMap_zero_of_mem_succ R hSmem, TensorProduct.zero_tmul]
      · have hpos : 0 < α.degree := lt_of_lt_of_le
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmα))
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmα)
        have hαmem : SymmetricAlgebra.basisMonomials R b α ∈
            TauCeti.SymmetricAlgebra.homogeneousSubmodule R K (α.degree - 1 + 1) := by
          rw [Nat.sub_add_cancel hpos]
          exact SymmetricAlgebra.basisMonomials_mem_homogeneousSubmodule R b α
        simp only [B, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply]
        rw [symmetricMap_zero_of_mem_succ R hαmem, TensorProduct.tmul_zero]
    by_cases hmS : m ∈ S
    · have hT : ∀ i ∈ S.erase m, m < i := fun i hi =>
        lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_of_mem_erase hi)))
          (Finset.ne_of_mem_erase hi).symm
      have hα : ∀ i ∈ α.support, m ≤ i := fun i hi =>
        Finset.min'_le _ _ (Finset.mem_union_right _ hi)
      let z := B (S.erase m, α)
      have hzP : koszulMixProj R b m z = z := by
        simpa [z, B] using koszulMixProj_tmul_of_mem R b m hT hα
      have hBS : B (S, α) = (LinearMap.mulLeft R (ExteriorAlgebra.ι R (b m))).rTensor _ z := by
        simp [z, B, ExteriorAlgebra.ι_mul_basis_of_lt R b hT, Finset.insert_erase hmS]
      have hPdz : koszulMixProj R b m (d z) = d z := by
        simpa [hzP] using LinearMap.congr_fun (koszulMixProj_diffAlg R b m) z
      have hHz : H (B (S, α)) = 0 := by
        rw [hBS, ← hzP]; exact LinearMap.congr_fun (koszulAlgHomotopy_mulLeft_mixProj R b m) z
      have hdBS := LinearMap.congr_fun (koszulDiffAlg_comp_mulLeft R LinearMap.id (b m)) z
      have hHR := LinearMap.congr_fun (koszulAlgHomotopy_mulRight_mixProj R b m) z
      have hHL := LinearMap.congr_fun (koszulAlgHomotopy_mulLeft_mixProj R b m) (d z)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply,
        LinearMap.id_apply, hzP, hPdz] at hdBS hHR hHL
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        hε, sub_zero, hHz, map_zero, zero_add]
      rw [hBS, hdBS, map_sub]
      change koszulAlgHomotopyOfBasis R b _ - koszulAlgHomotopyOfBasis R b _ = _
      rw [hHR, hHL, sub_zero]
    · have hmα : m ∈ α.support :=
        (Finset.mem_union.mp (Finset.min'_mem _ hne)).resolve_left hmS
      let β := α - Finsupp.single m 1
      have hαeq : α = β + Finsupp.single m 1 := by
        ext i; by_cases hi : i = m
        · subst hi; have : 1 ≤ α m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmα)
          simp [β]; omega
        · simp [β, hi]
      have hS : ∀ i ∈ S, m < i := fun i hi =>
        lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_union_left _ hi)) (fun h => hmS (h ▸ hi))
      have hβ : ∀ i ∈ β.support, m ≤ i := fun i hi =>
        Finset.min'_le _ _ (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr
          fun h0 => (Finsupp.mem_support_iff.mp hi) (by simp [β, h0])))
      let z := B (S, β)
      have hzP : koszulMixProj R b m z = z := by
        simpa [z, B] using koszulMixProj_tmul_of_mem R b m hS hβ
      have hBα : B (S, α) = (LinearMap.mulLeft R (SymmetricAlgebra.ι R K (b m))).lTensor _ z := by
        simp [z, B, hαeq, SymmetricAlgebra.ι_mul_basisMonomials]
      have hPdz : koszulMixProj R b m (d z) = d z := by
        simpa [hzP] using LinearMap.congr_fun (koszulMixProj_diffAlg R b m) z
      have hHRz := LinearMap.congr_fun (koszulAlgHomotopy_mulRight_mixProj R b m) z
      have hHRdz := LinearMap.congr_fun (koszulAlgHomotopy_mulRight_mixProj R b m) (d z)
      have hcomm : (LinearMap.mulLeft R (SymmetricAlgebra.ι R K (b m))).lTensor
          (ExteriorAlgebra R K) =
          (LinearMap.mulRight R (SymmetricAlgebra.ι R K (b m))).lTensor (ExteriorAlgebra R K) :=
        TensorProduct.ext' fun _ _ => by simp [mul_comm]
      have hdR := LinearMap.congr_fun (koszulDiffAlg_mul_right R LinearMap.id
        (SymmetricAlgebra.ι R K (b m))) z
      have hdL := LinearMap.congr_fun (koszulDiffAlg_comp_mulLeft R LinearMap.id (b m)) z
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hzP,
        hPdz] at hHRz hHRdz hdR hdL
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        hε, sub_zero]
      rw [hBα]
      change d (koszulAlgHomotopyOfBasis R b _) + koszulAlgHomotopyOfBasis R b _ = _
      rw [hHRz, hdL, hcomm, hdR, ← hcomm, hHRdz, sub_add_cancel]
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finsupp.support_eq_empty] at hne
    rcases hne with ⟨rfl, rfl⟩
    have h1 : B (∅, 0) = 1 ⊗ₜ[R] 1 := by simp [B, SymmetricAlgebra.coe_basisMonomials]
    have hH0 : H (1 ⊗ₜ[R] 1) = 0 := by
      rw [← h1]
      change koszulAlgHomotopyOfBasis R b (B (∅, 0)) = 0
      rw [koszulAlgHomotopyOfBasis, Module.Basis.constr_basis]
      simp
    simp [h1, hH0]

/-- Ungraded contracting homotopy on `⋀ K ⊗ S K` for any `[Module.Projective R K]`. -/
theorem exists_koszulAlgHomotopy (K : Type*) [AddCommGroup K] [Module R K]
    [Module.Projective R K] :
    ∃ H, IsKoszulAlgHomotopy R (LinearMap.id : K →ₗ[R] K) 0 H := by
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := K)
  obtain ⟨HF, hHF⟩ := exists_koszulAlgHomotopy_of_basis R
    (Finsupp.basisSingleOne : Module.Basis K R (K →₀ R))
  let p := Finsupp.linearCombination R (id : K → K)
  have hps : p ∘ₗ s = LinearMap.id := LinearMap.ext hs
  let P := TensorProduct.map (ExteriorAlgebra.map p).toLinearMap
    (SymmetricAlgebra.map R p).toLinearMap
  let S := TensorProduct.map (ExteriorAlgebra.map s).toLinearMap
    (SymmetricAlgebra.map R s).toLinearMap
  have hPS : P ∘ₗ S = LinearMap.id := TensorProduct.ext' fun ω t => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, P, S, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply]
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hps, ExteriorAlgebra.map_id,
      AlgHom.id_apply, ← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, hps,
      SymmetricAlgebra.map_id, AlgHom.id_apply]
  have hP0S : P ∘ₗ TensorProduct.map (ExteriorAlgebra.map (0 : (K →₀ R) →ₗ[R] (K →₀ R))).toLinearMap
      (SymmetricAlgebra.map R (0 : (K →₀ R) →ₗ[R] (K →₀ R))).toLinearMap ∘ₗ S =
      TensorProduct.map (ExteriorAlgebra.map (0 : K →ₗ[R] K)).toLinearMap
        (SymmetricAlgebra.map R (0 : K →ₗ[R] K)).toLinearMap :=
    TensorProduct.ext' fun ω t => by
      simp only [LinearMap.comp_apply, P, S, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.comp_zero,
        ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.zero_comp,
        ← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, LinearMap.comp_zero,
        ← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, LinearMap.zero_comp]
  have h1 : P ∘ₗ koszulDiffAlg R (LinearMap.id : (K →₀ R) →ₗ[R] (K →₀ R)) =
      koszulDiffAlg R (LinearMap.id : K →ₗ[R] K) ∘ₗ P := koszulDiffAlg_naturality R rfl
  have h2 : S ∘ₗ koszulDiffAlg R (LinearMap.id : K →ₗ[R] K) =
      koszulDiffAlg R (LinearMap.id : (K →₀ R) →ₗ[R] (K →₀ R)) ∘ₗ S :=
    koszulDiffAlg_naturality R rfl
  refine ⟨P ∘ₗ HF ∘ₗ S, LinearMap.ext fun x => ?_⟩
  have hx := congrArg P (LinearMap.congr_fun hHF (S x))
  have h1' := LinearMap.congr_fun h1 (HF (S x))
  have h2' := LinearMap.congr_fun h2 x
  have hPS' := LinearMap.congr_fun hPS x
  have hP0S' := LinearMap.congr_fun hP0S x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    map_add, map_sub] at hx h1' h2' hPS' hP0S' ⊢
  rw [← h1', h2', hx, hPS', hP0S']

/-- Graded contracting-homotopy relations for `koszulDiff R id` on `(⋀^r K) ⊗ S^a K`. -/
def IsKoszulHomotopy {K : Type*} [AddCommGroup K] [Module R K]
    (h : ∀ r a,
      (⋀[R]^r K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R K (a + 1)) →ₗ[R]
        (⋀[R]^(r + 1) K) ⊗[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R K a)) : Prop :=
  let d := koszulDiff R (LinearMap.id : K →ₗ[R] K)
  (∀ r, h r 0 ∘ₗ d r 0 = LinearMap.id) ∧
  (∀ a, d 0 a ∘ₗ h 0 a = LinearMap.id) ∧
  (∀ r a, d (r + 1) a ∘ₗ h (r + 1) a + h r (a + 1) ∘ₗ d r (a + 1) = LinearMap.id)

/-- Denominator-free graded contracting homotopy on `(⋀^r K) ⊗ S^a K` for any
`[Module.Projective R K]`. -/
theorem exists_koszulHomotopy (K : Type*) [AddCommGroup K] [Module R K] [Module.Projective R K] :
    ∃ h, IsKoszulHomotopy R (K := K) h := by
  obtain ⟨H, hH⟩ := exists_koszulAlgHomotopy R K
  have hεR : ∀ a, TensorProduct.map (ExteriorAlgebra.map (0 : K →ₗ[R] K)).toLinearMap
      (SymmetricAlgebra.map R (0 : K →ₗ[R] K)).toLinearMap ∘ₗ koszulIncl R K K 0 (a + 1) = 0 :=
    fun a => TensorProduct.ext' fun ω s => by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulIncl, TensorProduct.map_tmul,
        Submodule.coe_subtype, AlgHom.toLinearMap_apply]
      rw [symmetricMap_zero_of_mem_succ R s.2, TensorProduct.tmul_zero]
  refine ⟨fun r a => koszulProj R K K (r + 1) a ∘ₗ H ∘ₗ koszulIncl R K K r (a + 1),
    fun r => LinearMap.ext fun x => ?_, fun a => LinearMap.ext fun x => ?_,
    fun r a => LinearMap.ext fun x => ?_⟩
  · have h := congrArg (koszulProj R K K (r + 1) 0)
      (LinearMap.congr_fun hH (koszulIncl R K K (r + 1) 0 x))
    have h0 := LinearMap.congr_fun (koszulProj_zero_comp_koszulDiffAlg R (LinearMap.id : K →ₗ[R] K)
      (r + 1)) (H (koszulIncl R K K (r + 1) 0 x))
    have hε := LinearMap.congr_fun (koszulZeroLeft_comp_incl_succ R (0 : K →ₗ[R] K) r 0) x
    have hd := LinearMap.congr_fun (koszulIncl_comp_koszulDiff R (LinearMap.id : K →ₗ[R] K) r 0) x
    have hi := LinearMap.congr_fun (koszulProj_comp_koszulIncl R (K := K) (V := K) (r + 1) 0) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_add, map_sub] at h h0 hε hd hi ⊢
    rw [hd, ← zero_add (koszulProj R K K (r + 1) 0 (H _)), ← h0, h, hε, map_zero, sub_zero, hi]
  · have h := congrArg (koszulProj R K K 0 (a + 1))
      (LinearMap.congr_fun hH (koszulIncl R K K 0 (a + 1) x))
    have hd0 := LinearMap.congr_fun (koszulDiffAlg_comp_incl_zero R (LinearMap.id : K →ₗ[R] K)
      (a + 1)) x
    have hp := LinearMap.congr_fun (koszulProj_comp_koszulDiffAlg R (LinearMap.id : K →ₗ[R] K) 0 a)
      (H (koszulIncl R K K 0 (a + 1) x))
    have hε := LinearMap.congr_fun (hεR a) x
    have hi := LinearMap.congr_fun (koszulProj_comp_koszulIncl R (K := K) (V := K) 0 (a + 1)) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_add, map_sub] at h hd0 hp hε hi ⊢
    rw [← hp, ← add_zero (koszulProj R K K 0 (a + 1) _), ← map_zero (koszulProj R K K 0 (a + 1)),
      ← map_zero H, ← hd0, h, hε, map_zero, sub_zero, hi]
  · have h := congrArg (koszulProj R K K (r + 1) (a + 1))
      (LinearMap.congr_fun hH (koszulIncl R K K (r + 1) (a + 1) x))
    have hp := LinearMap.congr_fun (koszulProj_comp_koszulDiffAlg R (LinearMap.id : K →ₗ[R] K)
      (r + 1) a) (H (koszulIncl R K K (r + 1) (a + 1) x))
    have hd := LinearMap.congr_fun (koszulIncl_comp_koszulDiff R (LinearMap.id : K →ₗ[R] K)
      r (a + 1)) x
    have hε := LinearMap.congr_fun (koszulZeroLeft_comp_incl_succ R (0 : K →ₗ[R] K) r (a + 1)) x
    have hi := LinearMap.congr_fun (koszulProj_comp_koszulIncl R (K := K) (V := K) (r + 1)
      (a + 1)) x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_add, map_sub] at h hp hd hε hi ⊢
    rw [← hp, hd, h, hε, map_zero, sub_zero, hi]

end KoszulComplex
