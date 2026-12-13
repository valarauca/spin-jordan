/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.StandardModule
import ForMathlib.RepresentationTheory.SL2.TensorQuotient

/-!
# Heterogeneous Tensor-Product Casimir Decomposition and Transposition Formula

Proves the general heterogeneous Casimir decomposition `PiTensorProduct.casimir_tprod` on
`⨂[R] i : ι, M i` into single-factor Casimirs plus pairwise `Finset.univ.offDiag` interactions,
and deduces the order-free off-diagonal transposition Casimir formula on
`(StandardModule R 1)^{⊗ ι}` over any `[CommRing R] [Fintype ι] [DecidableEq ι]`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

variable {R ι : Type*} {M : ι → Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- Two-site operator applying `A i` at `i` and `B j` at `j` (`i ≠ j`) on `⨂[R] k, M k`. -/
noncomputable def PiTensorProduct.twoSite (A B : ∀ i, Module.End R (M i)) (i j : ι) :
    Module.End R (⨂[R] k : ι, M k) :=
  PiTensorProduct.map fun k => if k = i then A k else if k = j then B k else LinearMap.id

omit [Fintype ι] in
theorem PiTensorProduct.map_update_id_tprod (i : ι) (T : Module.End R (M i)) (x : ∀ k, M k) :
    PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i T)
        (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (Function.update x i (T (x i))) := by
  rw [PiTensorProduct.map_tprod]
  congr 1
  ext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-- General heterogeneous Casimir decomposition on `⨂[R] i : ι, M i` into single-factor Casimirs
and pairwise `Finset.univ.offDiag` interactions. -/
theorem PiTensorProduct.casimir_tprod [∀ i, DistSl2Module R (M i)] {p : ι → ℤ} {x : ∀ i, M i}
    (hx : ∀ i, x i ∈ weightSpace R (M i) (p i)) :
    casimir R (PiTensorProduct.tprod R x) =
      (∑ i : ι, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (casimir R))
          (PiTensorProduct.tprod R x)) +
      (∑ q ∈ (Finset.univ : Finset ι).offDiag,
        ((2 : ℤ) • PiTensorProduct.twoSite (fun i => F R (M := M i) 1)
            (fun i => E R (M := M i) 1) q.1 q.2 (PiTensorProduct.tprod R x) +
         (2 : ℤ) • PiTensorProduct.twoSite (fun i => E R (M := M i) 1)
            (fun i => F R (M := M i) 1) q.1 q.2 (PiTensorProduct.tprod R x) +
         (p q.1 * p q.2) • PiTensorProduct.tprod R x)) +
      (1 - (Fintype.card ι : ℤ)) • PiTensorProduct.tprod R x := by
  let F₁ (i : ι) := F R (M := M i) 1
  let E₁ (i : ι) := E R (M := M i) 1
  let inner (j : ι) : ⨂[R] k : ι, M k :=
    ∑ i : ι, PiTensorProduct.tprod R (Function.update (Function.update x j (E₁ j (x j))) i
      (F₁ i (Function.update x j (E₁ j (x j)) i)))
  rw [casimir_apply_of_mem (PiTensorProduct.tprod_mem_weightSpace p x hx),
    PiTensorProduct.E_one_eq_deriv, PiTensorProduct.F_one_eq_deriv, PiTensorProduct.deriv_tprod,
    map_sum]
  simp_rw [PiTensorProduct.deriv_tprod]
  have hFE : ∑ j : ι, inner j =
      (∑ i : ι, PiTensorProduct.tprod R (Function.update x i (F₁ i (E₁ i (x i))))) +
      ∑ q ∈ (Finset.univ : Finset ι).offDiag,
        PiTensorProduct.twoSite F₁ E₁ q.1 q.2 (PiTensorProduct.tprod R x) := by
    have hsplit : ∀ j : ι, inner j =
        PiTensorProduct.tprod R (Function.update x j (F₁ j (E₁ j (x j)))) +
        ∑ i ∈ Finset.univ.erase j,
          PiTensorProduct.twoSite F₁ E₁ i j (PiTensorProduct.tprod R x) := fun j => by
      dsimp only [inner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [Function.update_idem]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        rw [PiTensorProduct.twoSite, PiTensorProduct.map_tprod]
        congr 1
        ext k
        by_cases hki : k = i
        · subst hki
          simp [hij]
        · by_cases hkj : k = j
          · subst hkj
            simp [hki, hij]
          · simp [hki, hkj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_sigma' (f := fun j i =>
      PiTensorProduct.twoSite F₁ E₁ i j (PiTensorProduct.tprod R x))]
    refine Finset.sum_nbij' (fun s => (s.2, s.1)) (fun q => ⟨q.2, q.1⟩)
      (fun s hs => by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hs
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hs.1⟩)
      (fun q hq => by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and]
        exact ⟨(Finset.mem_offDiag.mp hq).2.2, trivial⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hsym : ∑ q ∈ (Finset.univ : Finset ι).offDiag,
      PiTensorProduct.twoSite E₁ F₁ q.1 q.2 (PiTensorProduct.tprod R x) =
      ∑ q ∈ (Finset.univ : Finset ι).offDiag,
        PiTensorProduct.twoSite F₁ E₁ q.1 q.2 (PiTensorProduct.tprod R x) :=
    Finset.sum_nbij' Prod.swap Prod.swap
      (fun q hq => Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_offDiag.mp hq).2.2.symm⟩)
      (fun q hq => Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_offDiag.mp hq).2.2.symm⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) fun q hq => by
        have hne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
        simp only [PiTensorProduct.twoSite, Prod.swap, PiTensorProduct.map_tprod]
        congr 1
        ext k
        split_ifs <;> simp_all
  have hsq : ((∑ i : ι, p i) + 1) ^ 2 =
      (∑ i : ι, (p i + 1) ^ 2) + (∑ q ∈ (Finset.univ : Finset ι).offDiag, p q.1 * p q.2) +
        (1 - (Fintype.card ι : ℤ)) := by
    have hdiag : (∑ i : ι, p i) ^ 2 =
        (∑ i : ι, p i ^ 2) + ∑ q ∈ (Finset.univ : Finset ι).offDiag, p q.1 * p q.2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product',
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
          (fun q : ι × ι => q.1 = q.2)]
      congr 1
      · refine Finset.sum_nbij' Prod.fst (fun i => (i, i))
          (fun _ _ => Finset.mem_univ _) (fun _ _ => by simp)
          (fun q hq => Prod.ext rfl (Finset.mem_filter.mp hq).2) (fun _ _ => rfl)
          (fun q hq => by rw [(Finset.mem_filter.mp hq).2, sq])
      · refine Finset.sum_congr (by ext ⟨_, _⟩; simp [Finset.mem_offDiag]) (fun _ _ => rfl)
    have h1 : ∑ i : ι, (p i + 1) ^ 2 =
        (∑ i : ι, p i ^ 2) + 2 * (∑ i : ι, p i) + (Fintype.card ι : ℤ) := by
      simp_rw [show ∀ i : ι, (p i + 1) ^ 2 = p i ^ 2 + 2 * p i + 1 from fun i => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
    linarith
  have hcas : ∀ i : ι,
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (casimir R))
          (PiTensorProduct.tprod R x) =
        (4 : ℤ) • PiTensorProduct.tprod R (Function.update x i (F₁ i (E₁ i (x i)))) +
        ((p i + 1) ^ 2 : ℤ) • PiTensorProduct.tprod R x := fun i => by
    rw [PiTensorProduct.map_update_id_tprod, casimir_apply_of_mem (hx i),
      MultilinearMap.map_update_add, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R,
      MultilinearMap.map_update_smul, MultilinearMap.map_update_smul, Function.update_eq_self,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  change (4 : ℤ) • (∑ j : ι, inner j) + _ = _
  rw [hFE, zsmul_add, hsq, add_zsmul, add_zsmul]
  simp_rw [hcas, Finset.sum_add_distrib]
  simp only [← Int.cast_smul_eq_zsmul R, Int.cast_sum, Finset.sum_smul, Finset.smul_sum]
  simp only [Int.cast_smul_eq_zsmul]
  have hL : (∑ q ∈ (Finset.univ : Finset ι).offDiag,
      (4 : ℤ) • PiTensorProduct.twoSite F₁ E₁ q.1 q.2 (PiTensorProduct.tprod R x)) =
      (∑ q ∈ (Finset.univ : Finset ι).offDiag,
        (2 : ℤ) • PiTensorProduct.twoSite F₁ E₁ q.1 q.2 (PiTensorProduct.tprod R x)) +
      (∑ q ∈ (Finset.univ : Finset ι).offDiag,
        (2 : ℤ) • PiTensorProduct.twoSite E₁ F₁ q.1 q.2 (PiTensorProduct.tprod R x)) := by
    have h2E : ∑ q ∈ (Finset.univ : Finset ι).offDiag,
        (2 : ℤ) • PiTensorProduct.twoSite E₁ F₁ q.1 q.2 (PiTensorProduct.tprod R x) =
        ∑ q ∈ (Finset.univ : Finset ι).offDiag,
          (2 : ℤ) • PiTensorProduct.twoSite F₁ E₁ q.1 q.2 (PiTensorProduct.tprod R x) := by
      simp only [← Int.cast_smul_eq_zsmul R, ← Finset.smul_sum, hsym]
    rw [h2E, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [← add_zsmul]; norm_num
  rw [hL]
  abel

omit [Fintype ι] in
/-- On `StandardModule R 1`, the pairwise Casimir interaction on sites `i ≠ j` equals
`2 • swap(i, j) - id`. -/
theorem twoSite_standardModule_one (f : ι → Fin 2) {i j : ι} (hne : i ≠ j) :
    let v : ι → StandardModule R 1 := fun k => StandardModule.single R 1 (f k) 1
    let p : ι → ℤ := fun k => (1 : ℤ) - 2 * ((f k).1 : ℤ)
    (2 : ℤ) • PiTensorProduct.twoSite (fun _ => F R (M := StandardModule R 1) 1)
        (fun _ => E R (M := StandardModule R 1) 1) i j (PiTensorProduct.tprod R v) +
    (2 : ℤ) • PiTensorProduct.twoSite (fun _ => E R (M := StandardModule R 1) 1)
        (fun _ => F R (M := StandardModule R 1) 1) i j (PiTensorProduct.tprod R v) +
    (p i * p j) • PiTensorProduct.tprod R v =
      (2 : ℤ) • (PiTensorProduct.reindex R (fun _ : ι => StandardModule R 1)
        (Equiv.swap i j)) (PiTensorProduct.tprod R v) +
      (-1 : ℤ) • PiTensorProduct.tprod R v := by
  intro v p
  have hE0 : E R 1 (StandardModule.single R 1 (0 : Fin 2) 1) = 0 := by
    simp [StandardModule.E_single]
  have hE1 : E R 1 (StandardModule.single R 1 (1 : Fin 2) 1) =
      StandardModule.single R 1 (0 : Fin 2) 1 := by simp [StandardModule.E_single]
  have hF0 : F R 1 (StandardModule.single R 1 (0 : Fin 2) 1) =
      StandardModule.single R 1 (1 : Fin 2) 1 := by simp [StandardModule.F_single]
  have hF1 : F R 1 (StandardModule.single R 1 (1 : Fin 2) 1) = 0 := by
    simp [StandardModule.F_single]
  have hkill : ∀ (A B : Module.End R (StandardModule R 1)),
      A (v i) = 0 ∨ B (v j) = 0 →
      PiTensorProduct.twoSite (fun _ => A) (fun _ => B) i j (PiTensorProduct.tprod R v) = 0 :=
    fun A B h => by
      rw [PiTensorProduct.twoSite, PiTensorProduct.map_tprod]
      rcases h with hA | hB
      · exact MultilinearMap.map_coord_zero _ i (by simp [hA])
      · exact MultilinearMap.map_coord_zero _ j (by simp [hne.symm, hB])
  have hhit : ∀ (A B : Module.End R (StandardModule R 1)),
      A (v i) = v j → B (v j) = v i →
      PiTensorProduct.twoSite (fun _ => A) (fun _ => B) i j (PiTensorProduct.tprod R v) =
        (PiTensorProduct.reindex R (fun _ : ι => StandardModule R 1) (Equiv.swap i j))
          (PiTensorProduct.tprod R v) := fun A B hA hB => by
    rw [PiTensorProduct.twoSite, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    congr 1
    ext k
    simp only [Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hsame : f i = f j →
      (PiTensorProduct.reindex R (fun _ : ι => StandardModule R 1) (Equiv.swap i j))
        (PiTensorProduct.tprod R v) = PiTensorProduct.tprod R v := fun hij => by
    rw [PiTensorProduct.reindex_tprod]
    congr 1
    ext k
    simp only [Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs <;> simp_all [v]
  generalize h1 : f i = a
  generalize h2 : f j = b
  fin_cases a <;> fin_cases b
  · rw [hkill _ _ (Or.inr (by simp [v, h2, hE0])), hkill _ _ (Or.inl (by simp [v, h1, hE0])),
      hsame (h1.trans h2.symm)]
    simp only [zsmul_zero, zero_add, ← add_zsmul, p, h1, h2]
    norm_num
  · rw [hhit _ _ (by simp [v, h1, h2, hF0]) (by simp [v, h1, h2, hE1]),
      hkill _ _ (Or.inl (by simp [v, h1, hE0]))]
    simp [zsmul_zero, p, h1, h2]
  · rw [hkill _ _ (Or.inl (by simp [v, h1, hF1])),
      hhit _ _ (by simp [v, h1, h2, hE1]) (by simp [v, h1, h2, hF0])]
    simp [zsmul_zero, p, h1, h2]
  · rw [hkill _ _ (Or.inl (by simp [v, h1, hF1])), hkill _ _ (Or.inr (by simp [v, h2, hF1])),
      hsame (h1.trans h2.symm)]
    simp only [zsmul_zero, zero_add, ← add_zsmul, p, h1, h2]
    norm_num

/-- Order-free off-diagonal transposition Casimir formula on `(StandardModule R 1)^{⊗ ι}` over
arbitrary `[CommRing R]`, `[Fintype ι]`, `[DecidableEq ι]`. -/
theorem casimir_piTensorProduct_standardModule_one :
    casimir R (M := ⨂[R] _ : ι, StandardModule R 1) =
      (2 : ℤ) • (∑ p ∈ (Finset.univ : Finset ι).offDiag,
        (PiTensorProduct.reindex R (fun _ : ι => StandardModule R 1)
          (Equiv.swap p.1 p.2)).toLinearMap) +
      ((-(Fintype.card ι : ℤ) ^ 2 + 4 * (Fintype.card ι : ℤ) + 1) : ℤ) • LinearMap.id := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  have hdecomp : x = fun i => ∑ k : Fin 2,
      StandardModule.equiv R 1 (x i) k • StandardModule.single R 1 k 1 := funext fun i => by
    conv_lhs => rw [← StandardModule.sum_single R 1 (x i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [LinearMap.compMultilinearMap_apply,
    (PiTensorProduct.tprod R).map_sum_finset, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [(PiTensorProduct.tprod R).map_smul_univ, map_smul, map_smul]
  congr 1
  set v : ι → StandardModule R 1 := fun i => StandardModule.single R 1 (f i) 1
  let p : ι → ℤ := fun i => (1 : ℤ) - 2 * ((f i).1 : ℤ)
  rw [PiTensorProduct.casimir_tprod (p := p)
    (fun i => StandardModule.single_mem_weightSpace R 1 _ 1)]
  have hsingle : ∀ i : ι,
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (casimir R))
          (PiTensorProduct.tprod R v) =
        (4 : ℤ) • PiTensorProduct.tprod R v := fun i => by
    rw [PiTensorProduct.map_update_id_tprod, StandardModule.casimir_eq R 1]
    simp only [← Int.cast_smul_eq_zsmul R, LinearMap.smul_apply, LinearMap.id_apply,
      (PiTensorProduct.tprod R).map_update_smul, Function.update_eq_self]
    norm_num
  rw [Finset.sum_congr rfl fun q hq =>
      twoSite_standardModule_one f (Finset.mem_offDiag.mp hq).2.2]
  dsimp only [v] at hsingle ⊢
  simp_rw [hsingle, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.offDiag_card]
  simp only [LinearMap.add_apply, ← Int.cast_smul_eq_zsmul R, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.id_apply, LinearEquiv.coe_coe, Finset.smul_sum]
  simp only [Int.cast_smul_eq_zsmul, ← add_assoc, add_right_comm _ (∑ _ ∈ _, (2 : ℤ) • _),
    Finset.card_univ]
  rw [add_comm _ (∑ _ ∈ _, (2 : ℤ) • _)]
  congr 1
  rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul,
    Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  congr 1
  ring

section TensorMapsAndTrivial

/-- Any linear map between two weight-`0` `DistSl2Module`s is automatically a `DistSl2.IsHom`. -/
theorem IsHom.of_hasWeightBound_zero {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DistSl2Module R M] [AddCommGroup N] [Module R N] [DistSl2Module R N]
    (hM : HasWeightBound R M 0) (hN : HasWeightBound R N 0) (f : M →ₗ[R] N) : IsHom R f := by
  classical
  refine IsHom.of_mapsTo_weightSpace (fun μ v hv => ?_) (fun r => ?_) (fun r => ?_)
  · rcases eq_or_ne μ 0 with rfl | hμ
    · rw [← sum_support_weightProj (R := R) (f v)]
      refine _root_.Submodule.sum_mem _ fun ν _ => ?_
      rcases eq_or_ne ν 0 with rfl | hν
      · exact weightProj_mem 0 (f v)
      · rw [hN.eq_zero_of_mem (weightProj_mem ν (f v)) (by positivity)]
        exact zero_mem _
    · rw [hM.eq_zero_of_mem hv (by positivity), map_zero]
      exact zero_mem _
  · rcases r with _ | r
    · exact LinearMap.ext fun x => by simp
    · rw [hM.E_eq_zero (Nat.succ_pos r), hN.E_eq_zero (Nat.succ_pos r), LinearMap.comp_zero,
        LinearMap.zero_comp]
  · rcases r with _ | r
    · exact LinearMap.ext fun x => by simp
    · rw [hM.F_eq_zero (Nat.succ_pos r), hN.F_eq_zero (Nat.succ_pos r), LinearMap.comp_zero,
        LinearMap.zero_comp]

theorem TensorProduct.map_isHom {R M₁ M₂ N₁ N₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [DistSl2Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [DistSl2Module R M₂]
    [AddCommGroup N₁] [Module R N₁] [DistSl2Module R N₁]
    [AddCommGroup N₂] [Module R N₂] [DistSl2Module R N₂]
    {f₁ : M₁ →ₗ[R] N₁} {f₂ : M₂ →ₗ[R] N₂} (hf₁ : IsHom R f₁) (hf₂ : IsHom R f₂) :
    IsHom R (TensorProduct.map f₁ f₂) := by
  classical
  have hOp {TM₁ : ℕ → Module.End R M₁} {TM₂ : ℕ → Module.End R M₂}
      {TN₁ : ℕ → Module.End R N₁} {TN₂ : ℕ → Module.End R N₂}
      {TM : ℕ → Module.End R (M₁ ⊗[R] M₂)} {TN : ℕ → Module.End R (N₁ ⊗[R] N₂)}
      (h₁ : ∀ k, f₁ ∘ₗ TM₁ k = TN₁ k ∘ₗ f₁) (h₂ : ∀ k, f₂ ∘ₗ TM₂ k = TN₂ k ∘ₗ f₂)
      (hM : ∀ r x y, TM r (x ⊗ₜ[R] y) = ∑ ij ∈ Finset.antidiagonal r, TM₁ ij.1 x ⊗ₜ[R] TM₂ ij.2 y)
      (hN : ∀ r x y, TN r (x ⊗ₜ[R] y) = ∑ ij ∈ Finset.antidiagonal r, TN₁ ij.1 x ⊗ₜ[R] TN₂ ij.2 y)
      (r : ℕ) : TensorProduct.map f₁ f₂ ∘ₗ TM r = TN r ∘ₗ TensorProduct.map f₁ f₂ :=
    TensorProduct.ext' fun x y => by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, hM, hN, map_sum]
      exact Finset.sum_congr rfl fun ij _ => congrArg₂ (· ⊗ₜ[R] ·)
        (LinearMap.congr_fun (h₁ ij.1) x) (LinearMap.congr_fun (h₂ ij.2) y)
  refine ⟨fun μ => TensorProduct.ext' fun x y => ?_,
    hOp hf₁.map_E hf₂.map_E TensorProduct.E_tmul TensorProduct.E_tmul,
    hOp hf₁.map_F hf₂.map_F TensorProduct.F_tmul TensorProduct.F_tmul⟩
  conv_lhs => rw [← sum_support_weightProj (R := R) x, ← sum_support_weightProj (R := R) y]
  conv_rhs => rw [← sum_support_weightProj (R := R) x, ← sum_support_weightProj (R := R) y]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun μ₂ _ => Finset.sum_congr rfl fun μ₁ _ => ?_
  have hM := TensorProduct.tmul_mem_weightSpace
    (weightProj_mem (R := R) μ₁ x) (weightProj_mem (R := R) μ₂ y)
  have hN := TensorProduct.tmul_mem_weightSpace
    (hf₁.mapsTo_weightSpace (weightProj_mem (R := R) μ₁ x))
    (hf₂.mapsTo_weightSpace (weightProj_mem (R := R) μ₂ y))
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
  rcases eq_or_ne μ (μ₁ + μ₂) with rfl | hne
  · rw [weightProj_apply_of_mem hM, weightProj_apply_of_mem hN, TensorProduct.map_tmul]
  · rw [weightProj_apply_of_ne hne hM, weightProj_apply_of_ne hne hN, map_zero]

theorem PiTensorProduct.map_one_add_unipNilp {R ι : Type*} {M : ι → Type*} [CommRing R] [Fintype ι]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, DistSl2Module R (M i)]
    {B : ι → ℕ} (hB : ∀ i, HasWeightBound R (M i) (B i)) :
    PiTensorProduct.map (fun i => 1 + unipNilp R (M := M i)) =
      1 + unipNilp R (M := ⨂[R] i : ι, M i) := by
  classical
  refine PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  have hfac (i : ι) : (1 + unipNilp R (M := M i)) (x i) =
      ∑ r ∈ Finset.range (B i + 1), F R r (x i) := by
    rw [LinearMap.add_apply, Module.End.one_apply, (hB i).unipNilp_eq_sum, LinearMap.sum_apply,
      Finset.sum_range_succ', F_zero_apply, add_comm]
  have htot : (1 + unipNilp R (M := ⨂[R] i : ι, M i)) (PiTensorProduct.tprod R x) =
      ∑ r ∈ Finset.range ((∑ i, B i) + 1),
        ∑ a ∈ (Finset.univ : Finset ι).finsuppAntidiag r,
          PiTensorProduct.tprod R fun i => F R (a i) (x i) := by
    rw [LinearMap.add_apply, Module.End.one_apply,
      (PiTensorProduct.hasWeightBound hB).unipNilp_eq_sum, LinearMap.sum_apply,
      Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_) ?_
    · change piOp (fun i => F R (M := M i)) (r + 1) (PiTensorProduct.tprod R x) = _
      simp [piOp]
    · simp [Finset.finsuppAntidiag_zero]
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod]
  rw [htot]
  simp_rw [hfac]
  rw [(PiTensorProduct.tprod R).map_sum_finset, Finset.sum_sigma']
  have hfilt : ∑ p ∈ (Finset.range ((∑ i, B i) + 1)).sigma
        (fun r => (Finset.univ : Finset ι).finsuppAntidiag r),
        PiTensorProduct.tprod R (fun i => F R (p.2 i) (x i)) =
      ∑ p ∈ ((Finset.range ((∑ i, B i) + 1)).sigma
        (fun r => (Finset.univ : Finset ι).finsuppAntidiag r)).filter
        (fun p => ∀ i, p.2 i ≤ B i),
        PiTensorProduct.tprod R (fun i => F R (p.2 i) (x i)) :=
    (Finset.sum_filter_of_ne fun p _ hne => by
      by_contra hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact hne ((PiTensorProduct.tprod R).map_coord_zero i
        (by rw [(hB i).F_eq_zero hi, LinearMap.zero_apply]))).symm
  rw [hfilt]
  refine Finset.sum_nbij'
    (fun f => ⟨∑ i, f i, Finsupp.equivFunOnFinite.symm f⟩) (fun p i => p.2 i)
    (fun f hf => by
      have hle : ∀ i, f i ≤ B i := fun i =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i))
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_finsuppAntidiag,
        Finset.subset_univ, and_true, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact ⟨Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ => hle i), hle⟩)
    (fun p hp => Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_filter.mp hp).2 i)))
    (fun f _ => rfl)
    (fun p hp => by
      rcases p with ⟨r, a⟩
      have ha : ∑ i, a i = r := (Finset.mem_finsuppAntidiag.mp
        (Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).2).1
      exact Sigma.ext ha (heq_of_eq (by ext i; simp)))
    (fun _ _ => rfl)

/-- Canonical `Dist(SL₂)`-isotypic equivalence `Trivial U ⊗[R] M ≃ₗ[R] U ⊗[R] M`. -/
noncomputable def trivialTensorIsotypicEquiv (R U M : Type*) [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M] [DistSl2Module R M] :
    IsotypicEquiv R (Trivial U ⊗[R] M) U M := by
  let e := TensorProduct.congr (Trivial.equiv R U).symm (LinearEquiv.refl R M)
  have hOp (TU : ℕ → Module.End R (Trivial U)) (TM : ℕ → Module.End R M)
      (TP : ℕ → Module.End R (Trivial U ⊗[R] M))
      (hTU : ∀ k, TU k = if k = 0 then 1 else 0)
      (hTP : ∀ r u v, TP r (u ⊗ₜ[R] v) = ∑ ij ∈ Finset.antidiagonal r, TU ij.1 u ⊗ₜ[R] TM ij.2 v)
      (r : ℕ) : e.toLinearMap ∘ₗ TP r = LinearMap.lTensor U (TM r) ∘ₗ e.toLinearMap :=
    TensorProduct.ext' fun u v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hTP, map_sum,
        LinearMap.lTensor_tmul, e, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      rw [Finset.sum_eq_single (0, r)
        (fun ij hij hne => by
          have h1 : ij.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by
            have := Finset.mem_antidiagonal.mp hij; omega))
          simp [hTU, h1])
        (fun h => absurd (Finset.mem_antidiagonal.mpr (zero_add r)) h)]
      simp [hTU]
  refine ⟨e, fun μ => TensorProduct.ext' fun u v => ?_,
    hOp (E R) (E R) (E R) (fun _ => rfl) TensorProduct.E_tmul,
    hOp (F R) (F R) (F R) (fun _ => rfl) TensorProduct.F_tmul⟩
  classical
  rw [← sum_support_weightProj (R := R) v, TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hu0 : u ∈ weightSpace R (Trivial U) 0 := by
    change u ∈ (if (0 : ℤ) = 0 then ⊤ else ⊥)
    simp
  have hmem : u ⊗ₜ[R] weightProj R ν v ∈ weightSpace R (Trivial U ⊗[R] M) ν := by
    simpa using TensorProduct.tmul_mem_weightSpace hu0 (weightProj_mem ν v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul, e,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  rcases eq_or_ne μ ν with rfl | hne
  · rw [weightProj_apply_of_mem hmem, weightProj_apply_of_mem (weightProj_mem μ v)]
    simp
  · rw [weightProj_apply_of_ne hne hmem, weightProj_apply_of_ne hne (weightProj_mem ν v),
      TensorProduct.tmul_zero, map_zero]

/-- Canonical `DistSl2.IsHom` equivalence `(⨂_ι Trivial V) ≃ₗ[R] Trivial (⨂_ι V)`. -/
noncomputable def Trivial.piTensorProductEquiv (R ι V : Type*) [CommRing R] [Fintype ι]
    [AddCommGroup V] [Module R V] :
    (⨂[R] _ : ι, Trivial V) ≃ₗ[R] Trivial (⨂[R] _ : ι, V) :=
  let e : (⨂[R] _ : ι, Trivial V) ≃ₗ[R] (⨂[R] _ : ι, V) := LinearEquiv.ofLinearMap
    (PiTensorProduct.map fun _ : ι => (Trivial.equiv R V).symm.toLinearMap)
    (PiTensorProduct.map fun _ : ι => (Trivial.equiv R V).toLinearMap)
    (PiTensorProduct.ext <| MultilinearMap.ext fun _ => by simp)
    (PiTensorProduct.ext <| MultilinearMap.ext fun _ => by simp)
  e.trans (Trivial.equiv R (⨂[R] _ : ι, V))

theorem Trivial.piTensorProductEquiv_isHom (R ι V : Type*) [CommRing R] [Fintype ι]
    [AddCommGroup V] [Module R V] :
    IsHom R (Trivial.piTensorProductEquiv R ι V).toLinearMap :=
  IsHom.of_hasWeightBound_zero
    (by
      have h := PiTensorProduct.hasWeightBound (R := R) (M := fun _ : ι => Trivial V)
        (B := fun _ => 0) (fun _ => Trivial.hasWeightBound)
      simpa using h)
    Trivial.hasWeightBound _

/-- Induced `DistSl2.IsHom` linear map `Trivial V →ₗ[R] Trivial W` for any `f : V →ₗ[R] W`. -/
def Trivial.map (R : Type*) [Ring R] {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) : Trivial V →ₗ[R] Trivial W :=
  (Trivial.equiv R W).toLinearMap ∘ₗ f ∘ₗ (Trivial.equiv R V).symm.toLinearMap

theorem Trivial.map_isHom {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) : IsHom R (Trivial.map R f) :=
  IsHom.of_hasWeightBound_zero Trivial.hasWeightBound Trivial.hasWeightBound _

theorem isHom_of_surjective_tensorPower {R M N Q Q' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [DistSl2Module R M]
    [AddCommGroup N] [Module R N] [DistSl2Module R N]
    [AddCommGroup Q] [Module R Q] [DistSl2Module R Q]
    [AddCommGroup Q'] [Module R Q'] [DistSl2Module R Q'] {n : ℕ}
    {q : (⨂[R] _ : Fin n, M) →ₗ[R] Q} {q' : (⨂[R] _ : Fin n, N) →ₗ[R] Q'}
    (hq : Function.Surjective q) (hqH : IsHom R q) (hq'H : IsHom R q')
    {f : M →ₗ[R] N} (hf : IsHom R f) {g : Q →ₗ[R] Q'}
    (hcomm : g ∘ₗ q = q' ∘ₗ PiTensorProduct.map (fun _ : Fin n => f)) : IsHom R g :=
  IsHom.of_surjective_comp hq hqH hq'H (PiTensorProduct.map_isHom fun _ => hf) hcomm

end TensorMapsAndTrivial

end DistSl2
