/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.JordanBlock
import ForMathlib.LinearAlgebra.End.JordanBlockLieTensor
import ForMathlib.LinearAlgebra.End.NegligibleIdeal

/-!
# Perturbation Invariance and Tensor-Product Layer Parity

Project-level parity theorems built atop `Core.JordanBlock` and `ForMathlib`'s
`NegligibleIdeal`, `JordanBlockTensor`, and `JordanBlockSplit`:

1. Perturbation invariance `hasLayerParity_congr_negligible` and
   `hasLayerParity_comp_one_add_iff` over arbitrary `[Ring R]`.
2. All-nilpotent tensor-product parity `hasParity_groupTensor` (via `groupTensorShiftTwoEquiv`,
   `IsNegligible.tensorMap_left`/`right`, and prime-power induction) for all primes `p`.
3. Diagonal isotypic approximation `exists_isotypic_diag_approx` (for arbitrary exponent `q`) and
   all-nilpotent layer-parity closure `hasLayerParity_tensor` (propagating bottom-layer nilpotency,
   with parity shift `ε₁ + ε₂ + 1`) for all primes `p`.
-/

open LinearMap Module.End
open scoped TensorProduct

namespace Module.End

section RingPerturb

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

theorem hasLayerParity_congr_negligible {p ε : ℕ} {D x x' : Module.End R M}
    (hx : x ∘ₗ D = D ∘ₗ x) (hdiff : IsNegligible p D D (x' - x)) :
    HasLayerParity p D x' ε ↔ HasLayerParity p D x ε := by
  have hx' : x' ∘ₗ D = D ∘ₗ x' := by
    have h := hdiff.intertwine
    rw [sub_comp, comp_sub, hx] at h
    exact sub_left_inj.mp h
  have hdiff' : IsNegligible p D D ((x' - 1) - (x - 1)) :=
    (sub_sub_sub_cancel_right x' x 1).symm ▸ hdiff
  have hlayer : ∀ c, 1 ≤ c → c < p →
      BottomLayer.map (intertwine_sub_one hx') (c - 1) =
        BottomLayer.map (intertwine_sub_one hx) (c - 1) := fun c hc1 hcp =>
    hdiff'.bottomLayer_map_eq (intertwine_sub_one hx) (intertwine_sub_one hx') (by omega)
  exact ⟨fun h => ⟨hx, fun c hc1 hcp => hlayer c hc1 hcp ▸ h.layer_parity c hc1 hcp⟩,
    fun h => ⟨hx', fun c hc1 hcp => (hlayer c hc1 hcp).symm ▸ h.layer_parity c hc1 hcp⟩⟩

theorem hasLayerParity_comp_one_add_iff {p ε : ℕ} {D x ρ : Module.End R M}
    (hx : x ∘ₗ D = D ∘ₗ x) (hρ : IsNegligible p D D ρ) :
    HasLayerParity p D (x ∘ₗ (1 + ρ)) ε ↔ HasLayerParity p D x ε := by
  have hdiff : x ∘ₗ (1 + ρ) - x = x ∘ₗ ρ := by
    rw [comp_add, Module.End.one_eq_id, comp_id, add_sub_cancel_left]
  exact hasLayerParity_congr_negligible hx (hdiff ▸ hρ.comp_left hx)

theorem hasParity_of_isNegligible_id [Nontrivial R] {p ε : ℕ} {D : Module.End R M}
    (hD : D ^ p = 0) (hid : IsNegligible p D D LinearMap.id) : HasParity p D ε :=
  fun c hc hndvd hne => by
    rcases lt_or_gt_of_ne (show c ≠ p from fun heq => hndvd (heq ▸ dvd_refl p)) with hlt | hgt
    · have := subsingleton_bottomLayer_of_isNegligible_id hid (by omega : c - 1 < p - 1)
      exact absurd (by simp [blockCount, Nat.ne_of_gt hc, Module.finrank_zero_of_subsingleton]) hne
    · exact absurd (blockCount_eq_zero_of_pow_eq_zero hD hgt) hne

end RingPerturb

theorem HasParity.subsingleton_bottomLayer {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {p ε j : ℕ} {N : Module.End K V}
    (h : HasParity p N ε) (hj : 1 ≤ j) (hndvd : ¬ p ∣ j) (hmod : j % 2 ≠ ε % 2) :
    Subsingleton (BottomLayer N (j - 1)) := by
  by_contra hns
  have : Nontrivial (BottomLayer N (j - 1)) := not_subsingleton_iff_nontrivial.mp hns
  exact hmod (h j hj hndvd (by simp [blockCount, Nat.ne_of_gt hj, Nat.ne_of_gt Module.finrank_pos]))

section TensorParity

universe u

variable {K : Type u} {V₁ V₂ : Type*} [Field K]
  [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
  [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]

theorem hasParity_rTensor {p ε : ℕ} {N : Module.End K V₁} (h : HasParity p N ε) :
    HasParity p (N.rTensor V₂) ε := by
  let eU := ((TensorProduct.congr (LinearEquiv.refl K V₁) (Module.finBasis K V₂).equivFun).trans
    (tensorPiRightEquiv (R := K))).trans (LinearEquiv.piCongrRight fun _ => TensorProduct.rid K V₁)
  have heU : eU.toLinearMap ∘ₗ N.rTensor V₂ = LinearMap.piMap (fun _ => N) ∘ₗ eU.toLinearMap :=
    TensorProduct.ext' fun _ _ => funext fun _ => by simp [eU, tensorPiRightEquiv]
  exact (hasParity_iff_of_equiv eU heU).mpr ((hasParity_piMap_iff _).mpr fun _ => h)

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem hasParity_groupTensor_of_blocks {D₁ : Module.End K V₁} {D₂ : Module.End K V₂}
    {ε₁ ε' : ℕ} (hD₁ : D₁ ^ p = 0) (hD₂ : D₂ ^ p = 0) (h₁ : HasParity p D₁ ε₁)
    (hblock : ∀ a, 1 ≤ a → a < p → a % 2 = ε₁ % 2 →
      HasParity p (groupTensor (JordanBlock.shift K a) D₂) ε') :
    HasParity p (groupTensor D₁ D₂) ε' := by
  obtain ⟨m, d, hd, e, he⟩ := JordanBlock.exists_jordanDecomposition hD₁
  have hpar : ∀ i, HasParity p (JordanBlock.shift K (d i)) ε₁ :=
    (hasParity_piMap_iff _).mp ((hasParity_iff_of_equiv e he).mp h₁)
  let eq := (TensorProduct.congr e (.refl K V₂)).trans tensorPiLeftEquiv
  have heq : eq.toLinearMap ∘ₗ groupTensor D₁ D₂ =
      LinearMap.piMap (fun i => groupTensor (JordanBlock.shift K (d i)) D₂) ∘ₗ eq.toLinearMap :=
    trans_intertwine (TensorProduct.ext' fun v₁ v₂ => by
      have h1 : e (D₁ v₁) = LinearMap.piMap (fun i => JordanBlock.shift K (d i)) (e v₁) :=
        LinearMap.congr_fun he v₁
      simp [groupTensor, lieTensor, h1])
      (tensorPiLeftEquiv_comp_groupTensor _ _)
  refine (hasParity_iff_of_equiv eq heq).mpr ((hasParity_piMap_iff _).mpr fun i => ?_)
  rcases lt_or_eq_of_le (hd i).2 with hlt | hdp
  · exact hblock (d i) (hd i).1 hlt <| hpar i (d i) (hd i).1
      (Nat.not_dvd_of_pos_of_lt (hd i).1 hlt) (by simp [blockCount_shift, Nat.ne_of_gt (hd i).1])
  · rw [hdp]
    obtain ⟨hpow, hid⟩ := (isFreeNilpotent_iff_pow_and_isNegligible_id _ p).mp
      (isFreeNilpotent_groupTensor_shift_left hD₂ (Fact.out : p.Prime).one_le
        (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p)))
    exact hasParity_of_isNegligible_id hpow hid

theorem hasParity_groupTensor_shift_two {D : Module.End K V₁} {ε : ℕ}
    (hD : D ^ p = 0) (h : HasParity p D ε) :
    HasParity p (groupTensor (JordanBlock.shift K 2) D) (ε + 1) := by
  have h2p : JordanBlock.shift K 2 ^ p = 0 :=
    JordanBlock.shift_pow_eq_zero_of_le K (Fact.out : p.Prime).two_le
  refine (hasParity_iff_of_equiv (TensorProduct.comm K (Fin 2 → K) V₁)
    (comm_comp_groupTensor _ _)).mpr
    (hasParity_groupTensor_of_blocks hD h2p h fun b hb1 hbp hb2 => ?_)
  refine (hasParity_iff_of_equiv (TensorProduct.comm K (Fin b → K) (Fin 2 → K))
    (comm_comp_groupTensor _ _)).mpr ?_
  have hu : IsUnit (b : K) := isUnit_iff_ne_zero.mpr fun h0 =>
    Nat.not_dvd_of_pos_of_lt hb1 hbp ((CharP.cast_eq_zero_iff K p _).mp h0)
  exact (hasParity_iff_of_equiv (groupTensorShiftTwoEquiv hb1 hu)
    (groupTensorShiftTwoEquiv_intertwine hb1 hu)).mpr ((hasParity_prodMap_iff _ _).mpr
      ⟨HasParity.shift fun _ => by omega, HasParity.shift fun _ => by omega⟩)

theorem hasParity_groupTensor_shift {a : ℕ} (ha1 : 1 ≤ a) (hap : a < p)
    {D : Module.End K V₁} {ε : ℕ} (hD : D ^ p = 0) (h : HasParity p D ε) :
    HasParity p (groupTensor (JordanBlock.shift K a) D) (a + ε + 1) := by
  induction a with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · let e1 := (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K)
        (LinearEquiv.refl K V₁)).trans (TensorProduct.lid K V₁)
      have he1 : e1.toLinearMap ∘ₗ groupTensor (JordanBlock.shift K 1) D = D ∘ₗ e1.toLinearMap := by
        ext u v
        simp [e1, groupTensor, lieTensor]
      exact (hasParity_iff_of_equiv e1 he1).mpr (h.congr_mod (by omega))
    · have hbp : b < p := by omega
      have hpow : groupTensor (JordanBlock.shift K b) D ^ p = 0 := by
        rw [groupTensor_pow_of_choose_eq_zero (Fact.out : p.Prime).one_le
          (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p)),
          JordanBlock.shift_pow_eq_zero_of_le K (Nat.le_of_lt hbp), hD, groupTensor_zero_zero]
      have h2' : HasParity p
          (groupTensor (groupTensor (JordanBlock.shift K 2) (JordanBlock.shift K b)) D)
          (b + 1 + ε + 1) :=
        (hasParity_iff_of_equiv (TensorProduct.assoc K (Fin 2 → K) (Fin b → K) V₁)
          (assoc_comp_groupTensor _ _ _)).mpr
          ((hasParity_groupTensor_shift_two hpow (ih hb1 hbp)).congr_mod (by omega))
      have hu : IsUnit (b : K) := isUnit_iff_ne_zero.mpr fun h0 =>
        Nat.not_dvd_of_pos_of_lt hb1 hbp ((CharP.cast_eq_zero_iff K p _).mp h0)
      let eCG := groupTensorShiftTwoEquiv hb1 hu
      have heCG := groupTensorShiftTwoEquiv_intertwine hb1 hu
      refine h2'.of_retract
        { i := (eCG.symm.toLinearMap ∘ₗ LinearMap.inl K _ _).rTensor V₁
          r := (LinearMap.fst K _ _ ∘ₗ eCG.toLinearMap).rTensor V₁
          retract := TensorProduct.ext' fun _ _ => by simp
          intertwine_i := by
            have hi : (eCG.symm.toLinearMap ∘ₗ LinearMap.inl K _ _) ∘ₗ
                JordanBlock.shift K (b + 1) =
                groupTensor (JordanBlock.shift K 2) (JordanBlock.shift K b) ∘ₗ
                  (eCG.symm.toLinearMap ∘ₗ LinearMap.inl K _ _) := by
              rw [comp_assoc, show LinearMap.inl K _ _ ∘ₗ JordanBlock.shift K (b + 1) =
                  ((JordanBlock.shift K (b + 1)).prodMap (JordanBlock.shift K (b - 1))) ∘ₗ
                    LinearMap.inl K _ _ from LinearMap.ext fun _ => by simp,
                ← comp_assoc, symm_comp_eq_comp_symm heCG, comp_assoc]
            simpa [LinearMap.rTensor] using
              tensorMap_comp_groupTensor hi (rfl : LinearMap.id ∘ₗ D = _)
          intertwine_r := by
            have hr : (LinearMap.fst K _ _ ∘ₗ eCG.toLinearMap) ∘ₗ
                groupTensor (JordanBlock.shift K 2) (JordanBlock.shift K b) =
                JordanBlock.shift K (b + 1) ∘ₗ (LinearMap.fst K _ _ ∘ₗ eCG.toLinearMap) := by
              rw [comp_assoc, heCG, ← comp_assoc]
              rfl
            simpa [LinearMap.rTensor] using
              tensorMap_comp_groupTensor hr (rfl : LinearMap.id ∘ₗ D = _) }

omit [Module.Finite K V₁] [Fact p.Prime] [CharP K p] in
theorem exists_isotypic_diag_approx {W : Fin p → Type*}
    [∀ c, AddCommGroup (W c)] [∀ c, Module K (W c)] [∀ c, Module.Finite K (W c)]
    {D x : Module.End K V₁} {ε q : ℕ}
    (e : V₁ ≃ₗ[K] ∀ c : Fin p, W c ⊗[K] (Fin (c.1 + 1) → K))
    (heD : e.toLinearMap ∘ₗ D =
      LinearMap.piMap (fun c => (JordanBlock.shift K (c.1 + 1)).lTensor (W c)) ∘ₗ e.toLinearMap)
    (h : HasLayerParity p D x ε)
    (hx : ∀ c, 1 ≤ c → c < p → BottomLayer.map (intertwine_sub_one h.comm) (c - 1) ^ q = 0) :
    ∃ y : ∀ c : Fin p, Module.End K (W c),
      let D' := LinearMap.piMap fun c => (JordanBlock.shift K (c.1 + 1)).lTensor (W c)
      IsNegligible p D' D'
        (e.toLinearMap ∘ₗ x ∘ₗ e.symm.toLinearMap -
          LinearMap.piMap fun c => (y c).rTensor (Fin (c.1 + 1) → K)) ∧
      (∀ c : Fin p, c.1 + 1 < p → (y c - 1) ^ q = 0 ∧ HasParity p (y c - 1) (ε + c.1)) := by
  let D' := LinearMap.piMap fun c : Fin p => (JordanBlock.shift K (c.1 + 1)).lTensor (W c)
  let xConj := e.toLinearMap ∘ₗ x ∘ₗ e.symm.toLinearMap
  have hxConj : xConj ∘ₗ D' = D' ∘ₗ xConj := LinearMap.ext fun v => by
    have h1 : e.symm (D' v) = D (e.symm v) := LinearMap.congr_fun (symm_comp_eq_comp_symm heD) v
    change e (x (e.symm (D' v))) = D' (e (x (e.symm v)))
    rw [h1, ← comp_apply (f := x), h.comm]
    exact LinearMap.congr_fun heD (x (e.symm v))
  let ψ (c : Fin p) : W c ≃ₗ[K] BottomLayer D' c.1 := isotypicBottomLayerEquiv (R := K) (W := W) c
  let y (c : Fin p) : Module.End K (W c) :=
    (ψ c).symm.toLinearMap ∘ₗ BottomLayer.map hxConj c.1 ∘ₗ (ψ c).toLinearMap
  let xDiag := LinearMap.piMap fun c : Fin p => (y c).rTensor (Fin (c.1 + 1) → K)
  have hxDiag : xDiag ∘ₗ D' = D' ∘ₗ xDiag :=
    (piMap_intertwine_iff _ _ _).mpr fun _ => TensorProduct.ext' fun _ _ => by simp
  have hdiag_eq : ∀ c : Fin p, BottomLayer.map hxDiag c.1 = BottomLayer.map hxConj c.1 := fun c =>
    LinearMap.ext fun z => by
      obtain ⟨w, rfl⟩ := (ψ c).surjective z
      simpa [y, ψ] using LinearMap.congr_fun (isotypicBottomLayerEquiv_natural (R := K) y c) w
  refine ⟨y, ⟨by rw [sub_comp, comp_sub, hxConj, hxDiag], fun k hk => ?_⟩, fun c hcp => ?_⟩
  · rw [BottomLayer.map_sub hxConj hxDiag _ k, hdiag_eq ⟨k, by omega⟩, sub_self]
  · let eL := (BottomLayer.equiv e heD c.1).trans (ψ c).symm
    have heL : eL.toLinearMap ∘ₗ BottomLayer.map (intertwine_sub_one h.comm) c.1 =
        (y c - 1) ∘ₗ eL.toLinearMap := LinearMap.ext fun z => (ψ c).injective <| by
      have h1 : BottomLayer.map (intertwine_sub_one hxConj) c.1 =
          BottomLayer.map hxConj c.1 - 1 := by
        simpa [BottomLayer.map_id, Module.End.one_eq_id] using BottomLayer.map_sub hxConj
          ((LinearMap.id_comp D').trans (LinearMap.comp_id D').symm) (intertwine_sub_one hxConj) c.1
      have h2 := LinearMap.congr_fun (BottomLayer.equiv_natural e heD (intertwine_sub_one h.comm)
        (intertwine_sub_one hxConj) (LinearMap.ext fun v => by
          simp [xConj, LinearMap.sub_apply, map_sub]) c.1) z
      simp only [comp_apply, LinearEquiv.coe_toLinearMap] at h2
      simp only [eL, y, LinearEquiv.trans_apply, comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.sub_apply, map_sub, LinearEquiv.apply_symm_apply, Module.End.one_apply, h2, h1]
    exact ⟨pow_eq_zero_of_equiv eL heL
        (Nat.add_sub_cancel c.1 1 ▸ hx (c.1 + 1) (Nat.succ_pos c.1) hcp),
      (hasParity_iff_of_equiv eL heL).mp
        (Nat.add_sub_cancel c.1 1 ▸ h.layer_parity (c.1 + 1) (Nat.succ_pos c.1) hcp)⟩

theorem hasLayerParity_tensor_isotypic_block {y₁ : Module.End K V₁} {y₂ : Module.End K V₂}
    {c₁ c₂ : Fin p} {ε₁ ε₂ q : ℕ}
    (hq : 1 ≤ q) (hchoose : ∀ k, 0 < k → k < q → (q.choose k : K) = 0)
    (hy₁ : c₁.1 + 1 < p → (y₁ - 1) ^ q = 0)
    (hy₂ : c₂.1 + 1 < p → (y₂ - 1) ^ q = 0)
    (hgt : c₁.1 + 1 < p → c₂.1 + 1 < p →
      HasParity p (groupTensor (y₁ - 1) (y₂ - 1)) (ε₁ + c₁.1 + (ε₂ + c₂.1) + 1)) :
    ∃ h : HasLayerParity p
        ((groupTensor (JordanBlock.shift K (c₁.1 + 1)) (JordanBlock.shift K (c₂.1 + 1))).lTensor
          (V₁ ⊗[K] V₂))
        ((TensorProduct.map y₁ y₂).rTensor _) (ε₁ + ε₂ + 1),
      ∀ c, 1 ≤ c → c < p → BottomLayer.map (intertwine_sub_one h.comm) (c - 1) ^ q = 0 := by
  let S₁₂ := groupTensor (JordanBlock.shift K (c₁.1 + 1)) (JordanBlock.shift K (c₂.1 + 1))
  have hcomm : (TensorProduct.map y₁ y₂).rTensor _ ∘ₗ S₁₂.lTensor (V₁ ⊗[K] V₂) =
      S₁₂.lTensor (V₁ ⊗[K] V₂) ∘ₗ (TensorProduct.map y₁ y₂).rTensor _ :=
    TensorProduct.ext' fun _ _ => by simp
  have hboth : ∀ c, 1 ≤ c → c < p →
      HasParity p (BottomLayer.map (intertwine_sub_one hcomm) (c - 1)) (ε₁ + ε₂ + 1 + c - 1) ∧
        BottomLayer.map (intertwine_sub_one hcomm) (c - 1) ^ q = 0 := fun c hc1 hcp => by
    let U := BottomLayer S₁₂ (c - 1)
    let e := (BottomLayer.lTensorEquiv (V₁ ⊗[K] V₂) S₁₂ (c - 1)).symm
    have hconj : e.toLinearMap ∘ₗ BottomLayer.map (intertwine_sub_one hcomm) (c - 1) =
        (groupTensor (y₁ - 1) (y₂ - 1)).rTensor U ∘ₗ e.toLinearMap := by
      have hnat := BottomLayer.lTensorEquiv_natural (groupTensor (y₁ - 1) (y₂ - 1))
        ((LinearMap.id_comp S₁₂).trans (LinearMap.comp_id S₁₂).symm) (c - 1)
      simp only [BottomLayer.map_id] at hnat
      change e.toLinearMap ∘ₗ _ = TensorProduct.map (groupTensor (y₁ - 1) (y₂ - 1)) LinearMap.id ∘ₗ
        e.toLinearMap
      rw [← symm_comp_eq_comp_symm hnat.symm]
      exact congrArg _ (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
        congrArg Submodule.Quotient.mk <| Subtype.ext <| LinearMap.congr_fun
          (TensorProduct.ext' fun _ _ => by
            simp [← tensorMap_sub_one y₁ y₂, TensorProduct.sub_tmul] :
            (TensorProduct.map y₁ y₂).rTensor _ - 1 =
              TensorProduct.map (groupTensor (y₁ - 1) (y₂ - 1)) LinearMap.id) v)
    by_cases hsub : Subsingleton U
    · have : Subsingleton (BottomLayer (S₁₂.lTensor (V₁ ⊗[K] V₂)) (c - 1)) := e.subsingleton
      exact ⟨HasParity.of_subsingleton _, Subsingleton.elim _ _⟩
    · have hsub_p {a b : ℕ} (ha : a = p) (hb : b ≤ p) :
          Subsingleton (BottomLayer (groupTensor (JordanBlock.shift K a) (JordanBlock.shift K b))
            (c - 1)) := by
        subst a
        exact ((isFreeNilpotent_iff_subsingleton_bottomLayer _ p).mp
          (isFreeNilpotent_groupTensor_shift_left (JordanBlock.shift_pow_eq_zero_of_le K hb)
            (Fact.out : p.Prime).one_le
            (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Fact.out
              (CharP.cast_eq_zero K p)))).2 (c - 1) (by omega)
      have hc1p : c₁.1 + 1 < p := lt_of_le_of_ne (Nat.succ_le_of_lt c₁.2) fun heq =>
        hsub (hsub_p heq (Nat.succ_le_of_lt c₂.2))
      have hc2p : c₂.1 + 1 < p := lt_of_le_of_ne (Nat.succ_le_of_lt c₂.2) fun heq => by
        have := hsub_p heq (Nat.succ_le_of_lt c₁.2)
        exact hsub (BottomLayer.equiv (TensorProduct.comm K _ _)
          (comm_comp_groupTensor _ _) (c - 1)).symm.subsingleton
      have hbc : blockCount S₁₂ c ≠ 0 := by
        have : Nontrivial U := not_subsingleton_iff_nontrivial.mp hsub
        simp [blockCount, show c ≠ 0 by omega, Nat.ne_of_gt Module.finrank_pos]
      have hcmod : c % 2 = (c₁.1 + c₂.1 + 1) % 2 := by
        have := hasParity_groupTensor_shift (Nat.succ_pos c₁.1) hc1p
          (JordanBlock.shift_pow_eq_zero_of_le K hc2p.le) (HasParity.shift fun _ => rfl)
          c (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) hcp) hbc
        omega
      have hA0 : groupTensor (y₁ - 1) (y₂ - 1) ^ q = 0 := by
        rw [groupTensor_pow_of_choose_eq_zero hq hchoose, hy₁ hc1p, hy₂ hc2p, groupTensor_zero_zero]
      have hq0 : (groupTensor (y₁ - 1) (y₂ - 1)).rTensor U ^ q = 0 :=
        (tensorMap_pow (groupTensor (y₁ - 1) (y₂ - 1)) (LinearMap.id : Module.End K U) q).trans
          (by rw [hA0]; exact TensorProduct.ext' fun _ _ => by simp)
      exact ⟨(hasParity_iff_of_equiv e hconj).mpr
        (hasParity_rTensor ((hgt hc1p hc2p).congr_mod (by omega))),
        pow_eq_zero_of_equiv e.symm (symm_comp_eq_comp_symm hconj) hq0⟩
  exact ⟨⟨hcomm, fun c hc1 hcp => (hboth c hc1 hcp).1⟩, fun c hc1 hcp => (hboth c hc1 hcp).2⟩

section LayerTensor

/-- Tensor-product parity closure for endomorphisms of nilpotency index dividing `q`. -/
private def GroupTensorParityBound (K : Type u) [Field K] (p q : ℕ) : Prop :=
  ∀ {U₁ U₂ : Type u} [AddCommGroup U₁] [Module K U₁] [Module.Finite K U₁]
    [AddCommGroup U₂] [Module K U₂] [Module.Finite K U₂]
    {A : Module.End K U₁} {B : Module.End K U₂} {δ₁ δ₂ : ℕ},
    A ^ q = 0 → B ^ q = 0 → HasParity p A δ₁ → HasParity p B δ₂ →
    HasParity p (groupTensor A B) (δ₁ + δ₂ + 1)

variable {D₁ x₁ : Module.End K V₁} {D₂ x₂ : Module.End K V₂} {ε₁ ε₂ : ℕ}
  (hD₁ : D₁ ^ p = 0) (hD₂ : D₂ ^ p = 0)
  (h₁ : HasLayerParity p D₁ x₁ ε₁) (h₂ : HasLayerParity p D₂ x₂ ε₂)

include hD₁ hD₂ in
private theorem hasLayerParity_tensor_of_pow {q : ℕ}
    (hq : 1 ≤ q) (hchoose : ∀ k, 0 < k → k < q → (q.choose k : K) = 0)
    (hgt : GroupTensorParityBound K p q)
    (hx₁ : ∀ c, 1 ≤ c → c < p → BottomLayer.map (intertwine_sub_one h₁.comm) (c - 1) ^ q = 0)
    (hx₂ : ∀ c, 1 ≤ c → c < p → BottomLayer.map (intertwine_sub_one h₂.comm) (c - 1) ^ q = 0) :
    HasLayerParity p (groupTensor D₁ D₂) (TensorProduct.map x₁ x₂) (ε₁ + ε₂ + 1) ∧
      ∀ c, 1 ≤ c → c < p →
        BottomLayer.map (intertwine_sub_one (tensorMap_comp_groupTensor h₁.comm h₂.comm))
          (c - 1) ^ q = 0 := by
  obtain ⟨W₁, _, _, _, e₁, heD₁⟩ := exists_isotypic_jordanDecomposition hD₁
  obtain ⟨W₂, _, _, _, e₂, heD₂⟩ := exists_isotypic_jordanDecomposition hD₂
  obtain ⟨y₁, hneg₁, hy₁⟩ := exists_isotypic_diag_approx e₁ heD₁ h₁ hx₁
  obtain ⟨y₂, hneg₂, hy₂⟩ := exists_isotypic_diag_approx e₂ heD₂ h₂ hx₂
  let sh (c : Fin p) := JordanBlock.shift K (c.1 + 1)
  let D₁' := LinearMap.piMap fun c : Fin p => (sh c).lTensor (W₁ c)
  let D₂' := LinearMap.piMap fun c : Fin p => (sh c).lTensor (W₂ c)
  let x₁' := LinearMap.piMap fun c : Fin p => (y₁ c).rTensor (Fin (c.1 + 1) → K)
  let x₂' := LinearMap.piMap fun c : Fin p => (y₂ c).rTensor (Fin (c.1 + 1) → K)
  let x₁c := e₁.toLinearMap ∘ₗ x₁ ∘ₗ e₁.symm.toLinearMap
  let x₂c := e₂.toLinearMap ∘ₗ x₂ ∘ₗ e₂.symm.toLinearMap
  have hx₁' : x₁' ∘ₗ D₁' = D₁' ∘ₗ x₁' :=
    (piMap_intertwine_iff _ _ _).mpr fun _ => TensorProduct.ext' fun _ _ => by simp
  have hx₂' : x₂' ∘ₗ D₂' = D₂' ∘ₗ x₂' :=
    (piMap_intertwine_iff _ _ _).mpr fun _ => TensorProduct.ext' fun _ _ => by simp
  have hx₂c : x₂c ∘ₗ D₂' = D₂' ∘ₗ x₂c :=
    sub_left_inj.mp ((sub_comp _ _ _).symm.trans (hneg₂.intertwine.trans (by rw [comp_sub, hx₂'])))
  have hdiff : TensorProduct.map x₁c x₂c - TensorProduct.map x₁' x₂' =
      TensorProduct.map (x₁c - x₁') x₂c + TensorProduct.map x₁' (x₂c - x₂') :=
    TensorProduct.ext' fun _ _ => by simp [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  have hneg : IsNegligible p (groupTensor D₁' D₂') (groupTensor D₁' D₂')
      (TensorProduct.map x₁c x₂c - TensorProduct.map x₁' x₂') :=
    hdiff ▸ (hneg₁.tensorMap_left (pow_eq_zero_of_equiv e₁ heD₁ hD₁)
        (pow_eq_zero_of_equiv e₂ heD₂ hD₂) hx₂c).add
      (hneg₂.tensorMap_right (pow_eq_zero_of_equiv e₁ heD₁ hD₁)
        (pow_eq_zero_of_equiv e₂ heD₂ hD₂) hx₁')
  have hSpD := piTensorTensorEquiv_comp_groupTensor (R := K) (W₁ := W₁) (W₂ := W₂) sh sh
  have hSpx := piTensorTensorEquiv_natural (R := K) (W₁ := W₁) (W₂ := W₂)
    (M₁ := fun c : Fin p => Fin (c.1 + 1) → K) (M₂ := fun c : Fin p => Fin (c.1 + 1) → K)
    y₁ (fun _ => LinearMap.id) y₂ (fun _ => LinearMap.id)
  simp only [TensorProduct.map_id] at hSpx
  choose hblk hblk_pow using fun r : Fin p × Fin p =>
    hasLayerParity_tensor_isotypic_block hq hchoose
      (fun h => (hy₁ r.1 h).1) (fun h => (hy₂ r.2 h).1)
      (fun h1 h2 => hgt (hy₁ r.1 h1).1 (hy₂ r.2 h2).1 (hy₁ r.1 h1).2 (hy₂ r.2 h2).2)
  have hcongrD := tensorMap_comp_groupTensor heD₁ heD₂
  have hcongrX : (TensorProduct.congr e₁ e₂).toLinearMap ∘ₗ TensorProduct.map x₁ x₂ =
      TensorProduct.map x₁c x₂c ∘ₗ (TensorProduct.congr e₁ e₂).toLinearMap :=
    TensorProduct.ext' fun _ _ => by simp [x₁c, x₂c]
  refine ⟨(hasLayerParity_iff_of_equiv (TensorProduct.congr e₁ e₂) hcongrD hcongrX).mpr <|
      (hasLayerParity_congr_negligible (tensorMap_comp_groupTensor hx₁' hx₂') hneg).mpr <|
      (hasLayerParity_iff_of_equiv (piTensorTensorEquiv (R := K)) hSpD hSpx).mpr <|
      (hasLayerParity_piMap_iff _ _).mpr hblk, fun c hc1 hcp => ?_⟩
  have hcomm' := tensorMap_comp_groupTensor hx₁' hx₂'
  have hcommc : TensorProduct.map x₁c x₂c ∘ₗ groupTensor D₁' D₂' =
      groupTensor D₁' D₂' ∘ₗ TensorProduct.map x₁c x₂c :=
    sub_left_inj.mp ((sub_comp _ _ _).symm.trans (hneg.intertwine.trans (by rw [comp_sub, hcomm'])))
  have hpi_pow : BottomLayer.map (intertwine_sub_one
      ((piMap_intertwine_iff _ _ _).mpr fun r => (hblk r).comm)) (c - 1) ^ q = 0 :=
    pow_eq_zero_of_equiv (BottomLayer.piEquiv _ (c - 1)).symm (symm_comp_eq_comp_symm
      (BottomLayer.piEquiv_natural (fun r => intertwine_sub_one (hblk r).comm) (c - 1))) (by
        rw [piMap_pow]
        exact LinearMap.ext fun _ => funext fun r => by simp [hblk_pow r c hc1 hcp])
  have hprime_pow : BottomLayer.map (intertwine_sub_one hcomm') (c - 1) ^ q = 0 :=
    pow_eq_zero_of_equiv (BottomLayer.equiv (piTensorTensorEquiv (R := K)) hSpD (c - 1)).symm
      (symm_comp_eq_comp_symm (BottomLayer.equiv_natural (piTensorTensorEquiv (R := K)) hSpD
        (intertwine_sub_one hcomm') _ (by
          simp only [comp_sub, sub_comp, Module.End.one_eq_id, comp_id, id_comp]
          exact congrArg (· - _) hSpx) (c - 1))) hpi_pow
  have hc_pow : BottomLayer.map (intertwine_sub_one hcommc) (c - 1) ^ q = 0 := by
    rw [VanishesBelow.bottomLayer_map_eq (n := p - 1) (intertwine_sub_one hcomm')
      (intertwine_sub_one hcommc) (by rw [sub_sub_sub_cancel_right]; exact hneg) (by omega)]
    exact hprime_pow
  exact pow_eq_zero_of_equiv (BottomLayer.equiv (TensorProduct.congr e₁ e₂) hcongrD (c - 1)).symm
    (symm_comp_eq_comp_symm (BottomLayer.equiv_natural (TensorProduct.congr e₁ e₂) hcongrD
      (intertwine_sub_one (tensorMap_comp_groupTensor h₁.comm h₂.comm)) (intertwine_sub_one hcommc)
      (by rw [comp_sub, sub_comp, hcongrX]; simp [Module.End.one_eq_id]) (c - 1))) hc_pow

private theorem hasParity_groupTensor_prime_pow :
    ∀ e, 1 ≤ e → GroupTensorParityBound K p (p ^ e) := by
  intro e
  induction e with
  | zero => intro h; omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB h₁ h₂
      rw [pow_one] at hA hB
      exact hasParity_groupTensor_of_blocks hA hB h₁ fun a ha1 hap ha2 =>
        (hasParity_groupTensor_shift ha1 hap hB h₂).congr_mod (by omega)
    · intro _ U₁ U₂ _ _ _ _ _ _ A B δ₁ δ₂ hA hB h₁ h₂
      have hp : p.Prime := Fact.out
      let q := p ^ m
      have hq1 : 1 ≤ q := Nat.one_le_pow m p hp.pos
      have hpq : p ∣ q := dvd_pow_self p (Nat.ne_of_gt hm)
      have hodd : Odd q ∨ p = 2 :=
        hp.eq_two_or_odd'.elim (fun h2 => Or.inr h2) (fun ho => Or.inl ho.pow)
      have hmul : p * q = p ^ (m + 1) := by rw [pow_succ, mul_comm]
      have hAq : (A ^ q) ^ p = 0 := by rw [← pow_mul, mul_comm, hmul]; exact hA
      have hBq : (B ^ q) ^ p = 0 := by rw [← pow_mul, mul_comm, hmul]; exact hB
      have hL₁ := (hasLayerParity_iff_hasParity (q := q) hq1 hpq hodd (hmul.symm ▸ hA)).mpr h₁
      have hL₂ := (hasLayerParity_iff_hasParity (q := q) hq1 hpq hodd (hmul.symm ▸ hB)).mpr h₂
      have hbot : ∀ {U : Type u} [AddCommGroup U] [Module K U] (C : Module.End K U)
          (hC : (1 + C) ∘ₗ (C ^ q) = (C ^ q) ∘ₗ (1 + C)) (c : ℕ),
          BottomLayer.map (intertwine_sub_one hC) (c - 1) ^ q = 0 := fun C hC c => by
        have heq : BottomLayer.map (intertwine_sub_one hC) (c - 1) =
            BottomLayer.map (Commute.self_pow C q).eq (c - 1) :=
          LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
            congrArg Submodule.Quotient.mk (Subtype.ext (by change ((1 + C) - 1) v = C v; simp))
        rw [heq, BottomLayer.map_pow]
        exact BottomLayer.map_self_eq_zero (C ^ q) (c - 1)
      have hchoose_q := choose_prime_pow_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p) m
      have hres := (hasLayerParity_tensor_of_pow hAq hBq hL₁ hL₂ hq1 hchoose_q
        (ih hm) (fun c _ _ => hbot A hL₁.comm c) (fun c _ _ => hbot B hL₂.comm c)).1
      rw [← groupTensor_pow_of_choose_eq_zero hq1 hchoose_q, ← one_add_groupTensor] at hres
      have hABpow : groupTensor A B ^ (p * q) = 0 := by
        rw [hmul, groupTensor_pow_of_choose_eq_zero (Nat.one_le_pow _ _ hp.pos)
          (choose_prime_pow_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p) (m + 1)),
          hA, hB, groupTensor_zero_zero]
      exact (hasLayerParity_iff_hasParity (q := q) hq1 hpq hodd hABpow).mp hres

theorem hasParity_groupTensor {A : Module.End K V₁} {B : Module.End K V₂} {δ₁ δ₂ : ℕ}
    (hA : IsNilpotent A) (hB : IsNilpotent B)
    (h₁ : HasParity p A δ₁) (h₂ : HasParity p B δ₂) :
    HasParity p (groupTensor A B) (δ₁ + δ₂ + 1) := by
  let e₁ := (Module.finBasis K V₁).equivFun
  let e₂ := (Module.finBasis K V₂).equivFun
  have hA' := intertwine_of_conj_eq (e := e₁) (A := A) rfl
  have hB' := intertwine_of_conj_eq (e := e₂) (A := B) rfl
  obtain ⟨k₁, hk₁⟩ := hA
  obtain ⟨k₂, hk₂⟩ := hB
  let e := max k₁ k₂ + 1
  have hle : max k₁ k₂ ≤ p ^ e :=
    le_trans (Nat.le_succ _) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  exact (hasParity_iff_of_equiv (TensorProduct.congr e₁ e₂)
      (tensorMap_comp_groupTensor hA' hB')).mpr <|
    hasParity_groupTensor_prime_pow e (Nat.succ_pos _)
      (pow_eq_zero_of_equiv e₁ hA' (pow_eq_zero_of_le (le_trans (le_max_left _ _) hle) hk₁))
      (pow_eq_zero_of_equiv e₂ hB' (pow_eq_zero_of_le (le_trans (le_max_right _ _) hle) hk₂))
      ((hasParity_iff_of_equiv e₁ hA').mp h₁) ((hasParity_iff_of_equiv e₂ hB').mp h₂)

include hD₁ hD₂ in
theorem hasLayerParity_tensor
    (hx₁ : ∀ c, 1 ≤ c → c < p →
      IsNilpotent (BottomLayer.map (intertwine_sub_one h₁.comm) (c - 1)))
    (hx₂ : ∀ c, 1 ≤ c → c < p →
      IsNilpotent (BottomLayer.map (intertwine_sub_one h₂.comm) (c - 1))) :
    HasLayerParity p (groupTensor D₁ D₂) (TensorProduct.map x₁ x₂) (ε₁ + ε₂ + 1) ∧
      ∀ c, 1 ≤ c → c < p →
        IsNilpotent (BottomLayer.map
          (intertwine_sub_one (tensorMap_comp_groupTensor h₁.comm h₂.comm)) (c - 1)) := by
  classical
  have hp : p.Prime := Fact.out
  let f (c : Fin p) : ℕ :=
    if h : 1 ≤ c.1 then (hx₁ c.1 h c.2).choose + (hx₂ c.1 h c.2).choose else 0
  let e := Finset.univ.sup f + 1
  have hbound : ∀ c (hc1 : 1 ≤ c) (hcp : c < p),
      (hx₁ c hc1 hcp).choose + (hx₂ c hc1 hcp).choose ≤ p ^ e := fun c hc1 hcp =>
    le_trans (le_trans ((show (hx₁ c hc1 hcp).choose + (hx₂ c hc1 hcp).choose = f ⟨c, hcp⟩ by
      simp [f, hc1]) ▸ Finset.le_sup (Finset.mem_univ (⟨c, hcp⟩ : Fin p))) (Nat.le_succ _))
      (Nat.lt_pow_self hp.one_lt).le
  have hres := hasLayerParity_tensor_of_pow hD₁ hD₂ h₁ h₂ (Nat.one_le_pow e p hp.pos)
    (choose_prime_pow_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p) e)
    (fun hA hB => hasParity_groupTensor ⟨p ^ e, hA⟩ ⟨p ^ e, hB⟩)
    (fun c hc1 hcp => pow_eq_zero_of_le (le_trans (Nat.le_add_right _ _)
      (hbound c hc1 hcp)) (hx₁ c hc1 hcp).choose_spec)
    (fun c hc1 hcp => pow_eq_zero_of_le (le_trans (Nat.le_add_left _ _)
      (hbound c hc1 hcp)) (hx₂ c hc1 hcp).choose_spec)
  exact ⟨hres.1, fun c hc1 hcp => ⟨p ^ e, hres.2 c hc1 hcp⟩⟩

end LayerTensor

end TensorParity

end Module.End
