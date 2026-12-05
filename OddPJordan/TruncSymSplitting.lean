module

public import OddPJordan.TruncSym

set_option linter.style.header false

/-!
# Radical Layer Splitting (Theorem A & Corollary B) for Truncated Symmetric Powers `T^a`

This file develops the truncated-symmetric-power analogues of `LayerSplitting.lean`'s
Theorem A (radical triviality on non-free `P`-layers), Corollary B (layer splitting), and
`hasParity_truncSym_jordanBlock_of_layerSplit`:

1. **General-`p` Block-LDU Engine** (valid for ALL primes `p`):
   parameterized by single-block negligibility hypotheses `TruncSymSingleBlockSubOne` and
   `TruncSymSingleBlockMap`, proving `truncSym_theoremA_of_singleBlock`,
   `truncSym_corollaryB_of_singleBlock`, `blockCount_bottomLayerMap_truncSym_pSplit_of_singleBlock`,
   and `hasParity_truncSym_jordanBlock_of_layerSplit_of_singleBlock`.
2. **General-`p` Single-Block Lemmas** (valid for ALL primes `p`):
   - `a = 1` (`singleBlock_rad_truncSymMap_sub_one_one`, `singleBlock_rad_truncSymHom_one`)
   - `a = p` (`singleBlock_rad_truncSymMap_sub_one_prime`, via
     `finrank_bottomLayer_truncSym_shift_prime`).
3. **Characteristic-`3` Specialization**:
   - explicit `T^n(J_2)` layer structure (`n = 2, 3, 4`)
   - `a = 2` (`singleBlock_rad_truncSymMap_sub_one_two_char3`,
     `singleBlock_rad_truncSymHom_two_char3`)
   - `a = 3` (`singleBlock_rad_truncSymHom_three_char3`, via quotienting by `span {e_0}`)
   - unconditional char-3 `truncSymSingleBlockSubOne_char3`, `truncSymSingleBlockMap_char3`,
     `truncSym_theoremA_char3`, `truncSym_corollaryB_char3`, and
     `hasParity_truncSym_jordanBlock_of_layerSplit_char3`.
-/

@[expose] public section

open Module SpinJordan OddPBarrier
open scoped TensorProduct

namespace OddPJordan

/-! ### 1. General-`p` Block-LDU Engine for `TruncSym` -/

section TruncSymSplittingEngine

variable {K : Type*} [Field K]

/-- Single-block radical stability hypothesis for `T^n(1 + ρ) - 1` on `J_a` (`1 ≤ a ≤ p`). -/
def TruncSymSingleBlockSubOne (K : Type*) [Field K] (p : ℕ) : Prop :=
  ∀ (a : ℕ), 1 ≤ a → a ≤ p →
    ∀ (ρ : Module.End K (Fin a → K)), IsInRad p (shift K a) (shift K a) ρ →
      ∀ n : ℕ,
        IsNegligible (truncSymMap p n (1 + shift K a) - 1)
          (truncSymMap p n (1 + shift K a) - 1) (truncSymMap p n (1 + ρ) - 1)

/-- Single-block radical negligibility hypothesis for `T^m(T)` (`m ≥ 1`) out of `J_a`
(`1 ≤ a ≤ p`), universe-aligned with `K`. -/
def TruncSymSingleBlockMap (K : Type u) [Field K] (p : ℕ) : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {a : ℕ}, 1 ≤ a → a ≤ p →
    ∀ {DN : Module.End K N}, DN ^ p = 0 →
      ∀ {T : (Fin a → K) →ₗ[K] N}, IsInRad p (shift K a) DN T →
        ∀ {m : ℕ}, 1 ≤ m →
          IsNegligible (truncSymMap p m (1 + shift K a) - 1)
            (truncSymMap p m (1 + DN) - 1) (truncSymHom p m T)


/-- **General-`p` Theorem A for `TruncSym`**: given the two single-block radical lemmas,
`truncSymMap p n (1 + ρ) - 1` is negligible and `truncSymMap p n (1 + ρ)` acts as the identity on
every non-free `P`-layer `F_c(T^n M)` (`1 ≤ c ≤ p - 1`). -/
theorem truncSym_theoremA_of_singleBlock {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D ρ : Module.End K M} (hD : D ^ p = 0) (hρ : IsInRad p D D ρ) (n : ℕ) :
    let Dn := truncSymMap p n (1 + D) - 1
    IsNegligible Dn Dn (truncSymMap p n (1 + ρ) - 1) ∧
    ∀ (hcomm : Commute Dn (truncSymMap p n (1 + ρ))) (c : ℕ), 1 ≤ c → c ≤ p - 1 →
      bottomLayerMap Dn (truncSymMap p n (1 + ρ)) hcomm c = 1 :=
  theoremA_of_expAlg (truncSymExpAlgData K p) p hSub hMap (truncSymMap p n) hD hρ n
    (truncSymMap_one_add_sub_one_pow_prime p hD n)
    (fun _ _ e ↦ ⟨truncSymMapLinearEquiv p n e, fun f w ↦ by
      apply Subtype.ext
      change TruncAlg.map (p := p) e.toLinearMap (TruncAlg.map (p := p) f w.1) =
        TruncAlg.map (p := p) (e.conj f) (TruncAlg.map (p := p) e.toLinearMap w.1)
      rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      congr 2; apply LinearMap.ext; intro v; simp [LinearEquiv.conj_apply]⟩)

/-- **General-`p` Corollary B (Layer Splitting) for `TruncSym`**. -/
theorem truncSym_corollaryB_of_singleBlock {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ)
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    ∃ e : BottomLayer (truncSymMap p n (1 + D) - 1) c' ≃ₗ[K]
        BottomLayer (truncSymMap p n (1 + pSplitDiff p D) - 1) c',
      ∀ v, e (bottomLayerMap (truncSymMap p n (1 + D) - 1) (truncSymMap p n x)
          (commute_truncSymMap_diff hDx n) c' v) =
        bottomLayerMap (truncSymMap p n (1 + pSplitDiff p D) - 1)
          (truncSymMap p n (pSplitOp p D x hDx))
          (commute_truncSymMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c' (e v) :=
  corollaryB_of_theoremA p hD hDx hx (truncSymMap p n) (truncSymMap p n)
    (fun f g ↦ truncSymMap_mul f g) (commute_truncSymMap_diff hDx n)
    (fun hy ↦ commute_truncSymMap_diff hy n)
    (fun hρ ↦ (truncSym_theoremA_of_singleBlock p hSub hMap (pSplitDiff_pow_prime p D) hρ n).2)
    (fun φ ↦ ⟨truncSymMapLinearEquiv p n φ, fun f w ↦ by
      apply Subtype.ext
      simp only [truncSymMapLinearEquiv_coe, truncSymMap_coe]
      rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      congr 2; apply LinearMap.ext; intro v; simp [LinearEquiv.conj_apply]⟩)
    hc1 hcp

theorem blockCount_bottomLayerMap_truncSym_pSplit_of_singleBlock {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ)
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap (truncSymMap p n (1 + D) - 1) (truncSymMap p n x)
      (commute_truncSymMap_diff hDx n) c') d =
    blockCount (bottomLayerMap (truncSymMap p n (1 + pSplitDiff p D) - 1)
      (truncSymMap p n (pSplitOp p D x hDx))
      (commute_truncSymMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c') d := by
  obtain ⟨e, he⟩ := truncSym_corollaryB_of_singleBlock p hSub hMap hD hDx hx n hc1 hcp
  exact blockCount_conj' _ _ e he d

/-- **General-`p` Layer-Split Parity Bridge for `TruncSym`**. -/
theorem hasParity_truncSym_jordanBlock_of_layerSplit_of_singleBlock {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p)
    {i k r n : ℕ} (hi : 1 ≤ i) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrs : r ≤ p ^ i)
    (hLeft : ∀ a ≤ n, HasLayerParity p
      (truncSymMap p a (1 + LinearMap.lTensor (Fin (p ^ i - r) → K) (shift K k)) - 1)
      (truncSymMap p a (LinearMap.rTensor (Fin k → K) (jordanBlock K (p ^ i - r))))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock (p ^ i - r) k) a)
      ((a : ZMod 2) * (((p ^ i - r) + k : ℕ) : ZMod 2) + 1))
    (hRight : ∀ b ≤ n, HasLayerParity p
      (truncSymMap p b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
      (truncSymMap p b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock r (k + 1)) b)
      ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1)) :
    HasParity p (truncSymMap p n (jordanBlock K (k * p ^ i + r)))
      ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) :=
  (truncSymExpAlgData K p).hasParity_jordanBlock_of_layerSplit_of_singleBlock p hp_odd
    hSub hMap hi hk1 hkp hrs hLeft hRight

end TruncSymSplittingEngine

/-! ### 2. General-`p` Single-Block Lemmas (`a = 1`, and `a = p` for `sub_one`) -/

section TruncSymSingleBlockGeneral

variable {K : Type*} [Field K]

/-- General-`p` single-block `sub_one` lemma for `a = 1`. -/
lemma singleBlock_rad_truncSymMap_sub_one_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {ρ : Module.End K (Fin 1 → K)} (hρ : IsInRad p (shift K 1) (shift K 1) ρ) (n : ℕ) :
    IsNegligible (truncSymMap p n (1 + shift K 1) - 1)
      (truncSymMap p n (1 + shift K 1) - 1) (truncSymMap p n (1 + ρ) - 1) := by
  have hp : p.Prime := Fact.out
  have hρ0 : ρ = 0 := by
    have h1 := (rad_jordanBlock_strictUpper p le_rfl (le_of_lt hp.one_lt) hρ).2
    simpa [pow_one] using h1
  rw [hρ0, add_zero, truncSymMap_one, sub_self]
  exact isNegligible_zero _ _

/-- General-`p` single-block `map` lemma for `a = 1` and ALL `m ≥ 1`. -/
lemma singleBlock_rad_truncSymHom_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} (hDN : DN ^ p = 0)
    {T : (Fin 1 → K) →ₗ[K] N} (hT : IsInRad p (shift K 1) DN T) {m : ℕ} (hm : 1 ≤ m) :
    IsNegligible (truncSymMap p m (1 + shift K 1) - 1)
      (truncSymMap p m (1 + DN) - 1) (truncSymHom p m T) := by
  have hp : p.Prime := Fact.out
  have hs1 : shift K 1 = 0 := by apply LinearMap.ext; intro u; funext i; fin_cases i; rfl
  have hDM : (truncSymMap p m (1 + shift K 1) - 1) ^ p = 0 :=
    truncSymMap_one_add_sub_one_pow_prime p (by rw [hs1, zero_pow hp.ne_zero]) m
  have hDNm : (truncSymMap p m (1 + DN) - 1) ^ p = 0 :=
    truncSymMap_one_add_sub_one_pow_prime p hDN m
  have hcomm : ∀ x, truncSymHom p m T ((truncSymMap p m (1 + shift K 1) - 1) x) =
      (truncSymMap p m (1 + DN) - 1) (truncSymHom p m T x) := fun x ↦ by
    apply Subtype.ext
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
      truncSymHom_coe]
    congr 1
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2
    apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.one_apply, map_add, hT.1]
  rw [isNegligible_iff_bottomLayerHom_zero p hDM hDNm hcomm]
  intro c hc1 hcp
  by_cases hmp : p ≤ m
  · have : Subsingleton (TruncSym K p (Fin 1 → K) m) :=
      subsingleton_truncSym_of_gt p (by rw [finrank_fin_fun]; omega)
    have : Subsingleton (BottomLayer (truncSymMap p m (1 + shift K 1) - 1) c) := inferInstance
    apply LinearMap.ext; intro z
    rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
  · by_cases hc1' : c = 1
    · subst hc1'
      let e0 : Fin 1 → K := Pi.single 0 1
      let v : N := T e0
      have hv_ker : DN v = 0 := by
        have := hT.1 e0
        rw [hs1, LinearMap.zero_apply, map_zero] at this
        exact this.symm
      have hv_im : ∃ y : N, DN y = v := by
        have h0 := hT.2 1 le_rfl (le_of_lt hp.one_lt)
        have hz := LinearMap.congr_fun h0
          (Submodule.Quotient.mk ⟨e0, mem_layerNum_one (by rw [hs1]; rfl)⟩)
        simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hz
        rcases hz.2 with ⟨y, hy⟩
        exact ⟨y, by simpa [pow_one] using hy⟩
      obtain ⟨y, hy⟩ := hv_im
      have hmem_yv : TruncAlg.ι K p N y * TruncAlg.ι K p N v ^ (m - 1) ∈ TruncSym K p N m := by
        have h1 := TruncSym.mul_mem (TruncSym.ι_mem (K := K) (p := p) y)
          (TruncSym.pow_mem (TruncSym.ι_mem (K := K) (p := p) v) (m - 1))
        simpa only [mul_one, show 1 + (m - 1) = m by omega] using h1
      have hmem_vm : TruncAlg.ι K p N v ^ m ∈ TruncSym K p N m := by
        simpa only [mul_one] using TruncSym.pow_mem (TruncSym.ι_mem (K := K) (p := p) v) m
      let yv : TruncSym K p N m := ⟨TruncAlg.ι K p N y * TruncAlg.ι K p N v ^ (m - 1), hmem_yv⟩
      have hpre : (truncSymMap p m (1 + DN) - 1) yv = ⟨TruncAlg.ι K p N v ^ m, hmem_vm⟩ := by
        apply Subtype.ext
        change TruncAlg.map (p := p) (1 + DN) (TruncAlg.ι K p N y * TruncAlg.ι K p N v ^ (m - 1)) -
            TruncAlg.ι K p N y * TruncAlg.ι K p N v ^ (m - 1) =
          TruncAlg.ι K p N v ^ m
        rw [map_mul, map_pow, TruncAlg.map_ι, TruncAlg.map_ι]
        have h1y : (1 + DN) y = y + v := by simp [hy]
        have h1v : (1 + DN) v = v := by simp [hv_ker]
        rw [h1y, h1v, map_add, add_mul, add_sub_cancel_left]
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      apply LinearMap.ext; intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
      rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      have hu_span : ∃ r : K, u.1 = r • TruncAlg.ι K p (Fin 1 → K) e0 ^ m := by
        let b1 := Pi.basisFun K (Fin 1)
        let αm : MonIdxTrunc (Fin 1) p m := ⟨fun _ ↦ ⟨m, by omega⟩, by simp⟩
        refine ⟨truncSymCoordEquiv p m b1 u αm, ?_⟩
        have huniq : ∀ β : MonIdxTrunc (Fin 1) p m, β = αm := fun β ↦ by
          apply Subtype.ext; funext i; fin_cases i; apply Fin.ext
          simpa using β.2
        have heq : u = truncSymCoordEquiv p m b1 u αm •
            (truncSymCoordEquiv p m b1).symm (Pi.single αm 1) := by
          apply (truncSymCoordEquiv p m b1).injective
          funext β
          rw [huniq β, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, mul_one]
        have hval := congrArg Subtype.val heq
        rw [SetLike.val_smul, truncSymCoordEquiv_symm_single] at hval
        simpa [αm, b1, e0] using hval
      obtain ⟨r, hr⟩ := hu_span
      refine ⟨LinearMap.mem_ker.mpr ?_, ⟨r • yv, ?_⟩⟩
      · change (truncSymMap p m (1 + DN) - 1) (truncSymHom p m T u) = 0
        rw [← hcomm u]
        have h0 : (truncSymMap p m (1 + shift K 1) - 1) u = 0 := by
          rw [hs1, add_zero, truncSymMap_one, sub_self]; rfl
        rw [h0, map_zero]
      · let DNm : Module.End K (TruncSym K p N m) := truncSymMap p m (1 + DN) - 1
        change (DNm ^ 1) (r • yv) = truncSymHom p m T u
        rw [pow_one, map_smul, hpre]
        apply Subtype.ext
        rw [SetLike.val_smul, truncSymHom_coe, hr, map_smul, map_pow, TruncAlg.map_ι]
    · have h0 : truncSymMap p m (1 + shift K 1) - 1 = 0 := by
        rw [hs1, add_zero, truncSymMap_one, sub_self]
      have hfin : finrank K (BottomLayer (truncSymMap p m (1 + shift K 1) - 1) c) = 0 := by
        have hbl := finrank_bottomLayer_eq_blockCount (K := K)
          (u := (1 : Module.End K (TruncSym K p (Fin 1 → K) m))) hc1
        rw [sub_self] at hbl
        rw [h0, hbl, blockCount_one]; simp [hc1']
      have : Subsingleton (BottomLayer (truncSymMap p m (1 + shift K 1) - 1) c) :=
        Module.finrank_zero_iff.mp hfin
      apply LinearMap.ext; intro z
      rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]


/-- General-`p` single-block `sub_one` lemma for `a = p` and ALL `n : ℕ`. -/
lemma singleBlock_rad_truncSymMap_sub_one_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {ρ : Module.End K (Fin p → K)} (hρ : IsInRad p (shift K p) (shift K p) ρ) (n : ℕ) :
    IsNegligible (truncSymMap p n (1 + shift K p) - 1)
      (truncSymMap p n (1 + shift K p) - 1) (truncSymMap p n (1 + ρ) - 1) := by
  have hp : p.Prime := Fact.out
  have hD_p : (truncSymMap p n (1 + shift K p) - 1) ^ p = 0 :=
    truncSymMap_one_add_sub_one_pow_prime p (shift_pow_self K p) n
  have hcomm_ρ : Commute (shift K p) ρ := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; exact (hρ.1 v).symm
  have hcomm_1ρ : Commute (shift K p) (1 + ρ) := Commute.add_right (Commute.one_right _) hcomm_ρ
  have hcomm_diff : Commute (truncSymMap p n (1 + shift K p) - 1) (truncSymMap p n (1 + ρ)) :=
    commute_truncSymMap_diff hcomm_1ρ n
  have hcomm_sub : ∀ x, (truncSymMap p n (1 + ρ) - 1) ((truncSymMap p n (1 + shift K p) - 1) x) =
      (truncSymMap p n (1 + shift K p) - 1) ((truncSymMap p n (1 + ρ) - 1) x) := fun x ↦ by
    have h := LinearMap.congr_fun (Commute.sub_right hcomm_diff (Commute.one_right _)).eq x
    exact h.symm
  rw [isNegligible_iff_bottomLayerHom_zero p hD_p hD_p hcomm_sub]
  intro c hc1 hcp
  have hdim : finrank K (BottomLayer (truncSymMap p n (1 + shift K p) - 1) c) ≤ 1 := by
    rw [finrank_bottomLayer_truncSym_shift_prime p n hc1 hcp]
    split_ifs <;> omega
  have hρ_nilp : ρ ^ p = 0 := (rad_jordanBlock_strictUpper p (le_of_lt hp.one_lt) le_rfl hρ).2
  have h1ρ_unip : IsUnipotent (1 + ρ) := ⟨p, by simpa using hρ_nilp⟩
  have hT_unip : IsUnipotent (truncSymMap p n (1 + ρ)) := isUnipotent_truncSymMap p h1ρ_unip n
  have hbl_unip : IsUnipotent (bottomLayerMap (truncSymMap p n (1 + shift K p) - 1)
      (truncSymMap p n (1 + ρ)) hcomm_diff c) :=
    isUnipotent_bottomLayerMap hcomm_diff hT_unip c
  have hbl_one := eq_one_of_isUnipotent_of_finrank_le_one hbl_unip hdim
  apply LinearMap.ext; intro z
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
  have h1 := LinearMap.congr_fun hbl_one (Submodule.Quotient.mk ⟨u, hu⟩)
  rw [bottomLayerMap_mkQ, Module.End.one_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero] at h1
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact h1

end TruncSymSingleBlockGeneral

/-! ### 3. Characteristic-`3` Specialization (`a = 2`, `a = 3`, Char-3 Theorem A / Corollary B) -/

section TruncSymSplittingChar3

variable {K : Type*} [Field K] [CharP K 3]

private lemma three_eq_zero_alg {A : Type*} [CommRing A] [Algebra K A] : (3 : A) = 0 := by
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have := congrArg (algebraMap K A) h3
  simpa only [map_ofNat, map_zero] using this

private lemma two_ne_zero_char3 : (2 : K) ≠ 0 := by
  intro h2
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h1 : (1 : K) = 0 := by
    calc (1 : K) = 3 - 2 := by norm_num
      _ = 0 := by rw [h3, h2, sub_self]
  exact one_ne_zero h1

/-- Explicit `T^2(J_2)` layer vanishing in char `3`: `T^2(J_2) ≅ J_3`, so `F_1 = F_2 = 0`. -/
lemma finrank_bottomLayer_truncSym_J2_two_char3 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    finrank K (BottomLayer (truncSymMap 3 2 (1 + shift K 2) - 1) c) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let b2 := Pi.basisFun K (Fin 2)
  let e0 : Fin 2 → K := b2 0
  let e1 : Fin 2 → K := b2 1
  let x0 := TruncAlg.ι K 3 (Fin 2 → K) e0
  let x1 := TruncAlg.ι K 3 (Fin 2 → K) e1
  let D2 : Module.End K (TruncSym K 3 (Fin 2 → K) 2) := truncSymMap 3 2 (1 + shift K 2) - 1
  have hP0 : (1 + shift K 2) e0 = e0 := by
    funext i; fin_cases i <;> simp [e0, b2, shift]
  have hP1 : (1 + shift K 2) e1 = e1 + e0 := by
    funext i; fin_cases i <;> simp [e0, e1, b2, shift]
  let v11 : TruncSym K 3 (Fin 2 → K) 2 :=
    ⟨x1 ^ 2, by simpa using TruncSym.pow_mem (TruncSym.ι_mem (p := 3) e1) 2⟩
  have hD2_sq : ((D2 ^ 2) v11 : TruncAlg K 3 (Fin 2 → K)) = 2 * x0 ^ 2 := by
    have hP_x1sq : TruncAlg.map (p := 3) (1 + shift K 2) (x1 ^ 2) =
        x1 ^ 2 + 2 * x0 * x1 + x0 ^ 2 := by
      rw [map_pow, TruncAlg.map_ι, hP1, map_add]; ring
    have hP_x0sq : TruncAlg.map (p := 3) (1 + shift K 2) (x0 ^ 2) = x0 ^ 2 := by
      rw [map_pow, TruncAlg.map_ι, hP0]
    have hstep1 : (D2 v11 : TruncAlg K 3 (Fin 2 → K)) = 2 * x0 * x1 + x0 ^ 2 := by
      change TruncAlg.map (p := 3) (1 + shift K 2) (x1 ^ 2) - x1 ^ 2 = _
      rw [hP_x1sq]; ring
    change TruncAlg.map (p := 3) (1 + shift K 2) (D2 v11).1 - (D2 v11).1 = 2 * x0 ^ 2
    rw [hstep1, map_add, map_mul, map_mul, map_ofNat, TruncAlg.map_ι, TruncAlg.map_ι,
      hP0, hP1, map_add, hP_x0sq]
    ring
  have hne0 : (D2 ^ 2) v11 ≠ 0 := by
    intro h0
    have hval := congrArg (fun z : TruncSym K 3 (Fin 2 → K) 2 ↦
      truncAlgCoordEquiv 3 b2 z.1 (fun i ↦ if i = 0 then ⟨2, by omega⟩ else ⟨0, by omega⟩)) h0
    rw [hD2_sq, ZeroMemClass.coe_zero, map_zero, Pi.zero_apply] at hval
    have hmon : x0 ^ 2 = ∏ i : Fin 2, TruncAlg.ι K 3 (Fin 2 → K) (b2 i) ^
        ((fun j : Fin 2 ↦ if j = 0 then (⟨2, by omega⟩ : Fin 3) else ⟨0, by omega⟩) i).1 := by
      rw [Fin.prod_univ_two]; simp [x0, e0]
    rw [show (2 : TruncAlg K 3 (Fin 2 → K)) * x0 ^ 2 = (2 : K) • x0 ^ 2 from by
        rw [Algebra.smul_def, map_ofNat],
      hmon, map_smul, Pi.smul_apply, truncAlgCoordEquiv_prod_ι, Pi.single_eq_same,
      smul_eq_mul, mul_one] at hval
    exact two_ne_zero_char3 hval
  have hdim3 : finrank K (TruncSym K 3 (Fin 2 → K) 2) = 3 := by
    rw [finrank_truncSym_eq 3 2 b2]
    let f : Fin 3 → MonIdxTrunc (Fin 2) 3 2 := fun j ↦
      ⟨fun i ↦ if i = 0 then ⟨j.1, j.2⟩ else ⟨2 - j.1, by omega⟩, by
        rw [Fin.sum_univ_two]; simp; omega⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun j₁ j₂ h ↦ Fin.ext ?_, fun α ↦ ?_⟩
      · have := congrArg (fun β : MonIdxTrunc (Fin 2) 3 2 ↦ (β.1 0).1) h
        simpa [f] using this
      · refine ⟨⟨(α.1 0).1, (α.1 0).2⟩, Subtype.ext <| funext fun i ↦ Fin.ext ?_⟩
        have hsum : (α.1 0).1 + (α.1 1).1 = 2 := by simpa [Fin.sum_univ_two] using α.2
        fin_cases i
        · simp [f]
        · simp [f]; omega
    rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_fin]
  have hD2_3 : D2 ^ 3 = 0 := truncSymMap_one_add_sub_one_pow_prime 3
    (by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, shift_pow_self, zero_mul]) 2
  have hbc3_pos : 1 ≤ blockCount (truncSymMap 3 2 (1 + shift K 2)) 3 := by
    rw [← finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 3)]
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ?_
    refine ⟨Submodule.Quotient.mk ⟨(D2 ^ 2) v11,
        ⟨LinearMap.mem_ker.mpr (by
            rw [← Module.End.mul_apply, ← pow_succ', hD2_3, LinearMap.zero_apply]),
          ⟨v11, rfl⟩⟩⟩, ?_⟩
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨w, hw⟩
    have hw' : (D2 ^ 3) w = (D2 ^ 2) v11 := hw
    rw [hD2_3, LinearMap.zero_apply] at hw'
    exact hne0 hw'.symm
  have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hD2_3
  rw [hdim3] at hsum
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum
  rw [finrank_bottomLayer_eq_blockCount _ hc1]
  interval_cases c <;> omega

/-- Explicit `T^3(J_2)` kernel & layer structure in char `3`: `T^3(J_2) ≅ J_2`, `F_1 = 0`,
`F_2` 1-dimensional, and every `u ∈ ker D_3` is a scalar multiple of `ι(e_0)^2 * ι(e_1)`. -/
lemma truncSym_J2_three_struct_char3 :
    let e0 : Fin 2 → K := Pi.single 0 1
    let e1 : Fin 2 → K := Pi.single 1 1
    let D3 := truncSymMap 3 3 (1 + shift K 2) - 1
    (∀ u ∈ LinearMap.ker D3,
      ∃ r : K, u.1 = r • (TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 2 * TruncAlg.ι K 3 (Fin 2 → K) e1)) ∧
    finrank K (BottomLayer D3 1) = 0 ∧
    finrank K (BottomLayer D3 2) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro e0 e1 D3
  let b2 := Pi.basisFun K (Fin 2)
  let x0 := TruncAlg.ι K 3 (Fin 2 → K) e0
  let x1 := TruncAlg.ι K 3 (Fin 2 → K) e1
  have hP0 : (1 + shift K 2) e0 = e0 := by funext i; fin_cases i <;> simp [e0, shift]
  have hP1 : (1 + shift K 2) e1 = e1 + e0 := by funext i; fin_cases i <;> simp [e0, e1, shift]
  let α21 : MonIdxTrunc (Fin 2) 3 3 :=
    ⟨fun i ↦ if i = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩, by rw [Fin.sum_univ_two]; simp⟩
  let α12 : MonIdxTrunc (Fin 2) 3 3 :=
    ⟨fun i ↦ if i = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩, by rw [Fin.sum_univ_two]; simp⟩
  have hall : ∀ α : MonIdxTrunc (Fin 2) 3 3, α = α21 ∨ α = α12 := fun α ↦ by
    have hsum : (α.1 0).1 + (α.1 1).1 = 3 := by simpa [Fin.sum_univ_two] using α.2
    have h0 := (α.1 0).2; have h1 := (α.1 1).2
    have hcases : (α.1 0).1 = 2 ∧ (α.1 1).1 = 1 ∨ (α.1 0).1 = 1 ∧ (α.1 1).1 = 2 := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; apply Subtype.ext; funext i; apply Fin.ext; fin_cases i <;> simp [α21, ha, hb]
    · right; apply Subtype.ext; funext i; apply Fin.ext; fin_cases i <;> simp [α12, ha, hb]
  let v21 : TruncSym K 3 (Fin 2 → K) 3 := (truncSymCoordEquiv 3 3 b2).symm (Pi.single α21 1)
  let v12 : TruncSym K 3 (Fin 2 → K) 3 := (truncSymCoordEquiv 3 3 b2).symm (Pi.single α12 1)
  have hv21_coe : v21.1 = x0 ^ 2 * x1 := by
    rw [truncSymCoordEquiv_symm_single, Fin.prod_univ_two]; simp [α21, b2, x0, x1, e0, e1]
  have hv12_coe : v12.1 = x0 * x1 ^ 2 := by
    rw [truncSymCoordEquiv_symm_single, Fin.prod_univ_two]; simp [α12, b2, x0, x1, e0, e1]
  have hD_v21 : D3 v21 = 0 := by
    apply Subtype.ext
    change TruncAlg.map (p := 3) (1 + shift K 2) v21.1 - v21.1 = 0
    rw [hv21_coe, map_mul, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, hP0, hP1, map_add]
    have hx03 : x0 ^ 3 = 0 := TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0
    calc x0 ^ 2 * (x1 + x0) - x0 ^ 2 * x1 = x0 ^ 3 := by ring
      _ = 0 := hx03
  have hD_v12 : D3 v12 = (2 : K) • v21 := by
    apply Subtype.ext
    change TruncAlg.map (p := 3) (1 + shift K 2) v12.1 - v12.1 = (2 : K) • v21.1
    rw [hv12_coe, hv21_coe, map_mul, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, hP0, hP1, map_add]
    have hx03 : x0 ^ 3 = 0 := TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0
    rw [Algebra.smul_def]; simp only [map_ofNat]
    calc x0 * (x1 + x0) ^ 2 - x0 * x1 ^ 2 = 2 * (x0 ^ 2 * x1) + x0 ^ 3 := by ring
      _ = 2 * (x0 ^ 2 * x1) := by rw [hx03, add_zero]
  have hdecomp : ∀ u : TruncSym K 3 (Fin 2 → K) 3,
      u = truncSymCoordEquiv 3 3 b2 u α21 • v21 + truncSymCoordEquiv 3 3 b2 u α12 • v12 := by
    intro u
    apply (truncSymCoordEquiv 3 3 b2).injective
    funext α
    have hne : α21 ≠ α12 := fun h ↦ by
      have := congrArg (fun β : MonIdxTrunc (Fin 2) 3 3 ↦ (β.1 0).1) h
      simp [α21, α12] at this
    rcases hall α with rfl | rfl
    · simp [v21, v12, Pi.single_eq_of_ne hne]
    · simp [v21, v12, Pi.single_eq_of_ne hne.symm]
  have hv21_ne : v21 ≠ 0 := fun h ↦ by
    have := congrArg (fun z ↦ truncSymCoordEquiv 3 3 b2 z α21) h
    simp [v21] at this
  have hker : ∀ u ∈ LinearMap.ker D3, ∃ r : K, u.1 = r • (x0 ^ 2 * x1) := fun u hu ↦ by
    have h0 := LinearMap.mem_ker.mp hu
    conv_lhs at h0 => rw [hdecomp u]
    rw [map_add, map_smul, map_smul, hD_v21, smul_zero, zero_add, hD_v12, smul_smul] at h0
    have hc2 : truncSymCoordEquiv 3 3 b2 u α12 * 2 = 0 :=
      (smul_eq_zero.mp h0).resolve_right hv21_ne
    have hc12 : truncSymCoordEquiv 3 3 b2 u α12 = 0 :=
      (mul_eq_zero.mp hc2).resolve_right two_ne_zero_char3
    refine ⟨truncSymCoordEquiv 3 3 b2 u α21, ?_⟩
    conv_lhs => rw [hdecomp u, hc12, zero_smul, add_zero]
    rw [SetLike.val_smul, hv21_coe]
  have hdim2 : finrank K (TruncSym K 3 (Fin 2 → K) 3) = 2 := by
    rw [finrank_truncSym_eq 3 3 b2]
    have hne : α21 ≠ α12 := fun h ↦ by
      have := congrArg (fun β : MonIdxTrunc (Fin 2) 3 3 ↦ (β.1 0).1) h
      simp [α21, α12] at this
    have hpair : (Finset.univ : Finset (MonIdxTrunc (Fin 2) 3 3)) = {α21, α12} := by
      ext α; simp [hall α]
    rw [show Fintype.card (MonIdxTrunc (Fin 2) 3 3) = Finset.univ.card from rfl, hpair,
      Finset.card_pair hne]
  have hD3_sq : D3 ^ 2 = 0 := by
    apply LinearMap.ext; intro u
    conv_lhs => rw [hdecomp u]
    rw [pow_two, Module.End.mul_apply, map_add, map_smul, map_smul, hD_v21, smul_zero, zero_add,
      hD_v12, map_smul, map_smul, hD_v21, smul_zero, smul_zero, LinearMap.zero_apply]
  have hbc2_pos : 1 ≤ blockCount (truncSymMap 3 3 (1 + shift K 2)) 2 := by
    rw [← finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2)]
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ?_
    refine ⟨Submodule.Quotient.mk ⟨(2 : K) • v21,
        ⟨LinearMap.mem_ker.mpr (by rw [map_smul, hD_v21, smul_zero]),
          ⟨v12, by rw [pow_one, hD_v12]⟩⟩⟩, ?_⟩
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨w, hw⟩
    rw [hD3_sq, LinearMap.zero_apply] at hw
    exact (smul_ne_zero two_ne_zero_char3 hv21_ne) hw.symm
  have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hD3_sq
  rw [hdim2] at hsum
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  refine ⟨hker, ?_, ?_⟩
  · rw [finrank_bottomLayer_eq_blockCount _ le_rfl]; omega
  · rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2)]; omega

/-- Explicit `T^4(J_2)` structure in char `3`: `T^4(J_2) ≅ J_1`, spanned by
`ι(e_0)^2 * ι(e_1)^2`. -/
lemma truncSym_J2_four_struct_char3 :
    let e0 : Fin 2 → K := Pi.single 0 1
    let e1 : Fin 2 → K := Pi.single 1 1
    let D4 := truncSymMap 3 4 (1 + shift K 2) - 1
    (∀ u : TruncSym K 3 (Fin 2 → K) 4,
      ∃ r : K, u.1 = r • (TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 2 *
        TruncAlg.ι K 3 (Fin 2 → K) e1 ^ 2)) ∧
    D4 = 0 ∧
    finrank K (BottomLayer D4 1) = 1 ∧
    finrank K (BottomLayer D4 2) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro e0 e1 D4
  let b2 := Pi.basisFun K (Fin 2)
  let x0 := TruncAlg.ι K 3 (Fin 2 → K) e0
  let x1 := TruncAlg.ι K 3 (Fin 2 → K) e1
  let α22 : MonIdxTrunc (Fin 2) 3 4 := ⟨fun _ ↦ ⟨2, by omega⟩, by rw [Fin.sum_univ_two]; simp⟩
  have huniq : ∀ α : MonIdxTrunc (Fin 2) 3 4, α = α22 := fun α ↦ by
    have hsum : (α.1 0).1 + (α.1 1).1 = 4 := by simpa [Fin.sum_univ_two] using α.2
    have h0 := (α.1 0).2; have h1 := (α.1 1).2
    apply Subtype.ext; funext i; apply Fin.ext; fin_cases i <;> simp [α22] <;> omega
  have hspan : ∀ u : TruncSym K 3 (Fin 2 → K) 4, ∃ r : K, u.1 = r • (x0 ^ 2 * x1 ^ 2) := fun u ↦ by
    refine ⟨truncSymCoordEquiv 3 4 b2 u α22, ?_⟩
    have heq : u = truncSymCoordEquiv 3 4 b2 u α22 •
        (truncSymCoordEquiv 3 4 b2).symm (Pi.single α22 1) := by
      apply (truncSymCoordEquiv 3 4 b2).injective
      funext α; rw [huniq α]; simp
    have hval := congrArg Subtype.val heq
    rw [SetLike.val_smul, truncSymCoordEquiv_symm_single, Fin.prod_univ_two] at hval
    simpa [α22, b2, x0, x1, e0, e1] using hval
  have hD4_zero : D4 = 0 := by
    have hP0 : (1 + shift K 2) e0 = e0 := by funext i; fin_cases i <;> simp [e0, shift]
    have hP1 : (1 + shift K 2) e1 = e1 + e0 := by funext i; fin_cases i <;> simp [e0, e1, shift]
    apply LinearMap.ext; intro u; apply Subtype.ext
    obtain ⟨r, hr⟩ := hspan u
    change TruncAlg.map (p := 3) (1 + shift K 2) u.1 - u.1 = 0
    rw [hr, map_smul, map_mul, map_pow, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, hP0, hP1, map_add]
    have hx03 : x0 ^ 3 = 0 := TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0
    have hstep : x0 ^ 2 * (x1 + x0) ^ 2 = x0 ^ 2 * x1 ^ 2 := by
      calc x0 ^ 2 * (x1 + x0) ^ 2 = x0 ^ 2 * x1 ^ 2 + (2 * x1 + x0) * x0 ^ 3 := by ring
        _ = x0 ^ 2 * x1 ^ 2 := by rw [hx03, mul_zero, add_zero]
    rw [hstep, sub_self]
  have hdim1 : finrank K (TruncSym K 3 (Fin 2 → K) 4) = 1 := by
    rw [finrank_truncSym_eq 3 4 b2]
    exact Fintype.card_eq_one_iff.mpr ⟨α22, huniq⟩
  have h1 : truncSymMap 3 4 (1 + shift K 2) = 1 := sub_eq_zero.mp hD4_zero
  refine ⟨hspan, hD4_zero, ?_, ?_⟩
  · rw [finrank_bottomLayer_eq_blockCount _ le_rfl, h1, blockCount_one]; simp [hdim1]
  · rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2), h1, blockCount_one]; simp

omit [CharP K 3] in
private lemma bottomLayerHom_eq_zero_of_apply_eq_zero {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {DV : Module.End K V} {DW : Module.End K W} {f : V →ₗ[K] W}
    (hcomm : ∀ x, f (DV x) = DW (f x)) (c : ℕ)
    (hzero : ∀ u ∈ layerNum DV c, f u = 0) :
    bottomLayerHom DV DW f hcomm c = 0 := by
  apply LinearMap.ext; intro z
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  have h0 : f u = 0 := hzero u hu
  refine ⟨LinearMap.mem_ker.mpr (by change DW (f u) = 0; rw [h0, map_zero]),
    ⟨0, by change (DW ^ c) 0 = f u; rw [map_zero, h0]⟩⟩

/-- Char-`3` single-block `sub_one` lemma for `a = 2` and ALL `n : ℕ`. -/
lemma singleBlock_rad_truncSymMap_sub_one_two_char3
    {ρ : Module.End K (Fin 2 → K)} (hρ : IsInRad 3 (shift K 2) (shift K 2) ρ) (n : ℕ) :
    IsNegligible (truncSymMap 3 n (1 + shift K 2) - 1)
      (truncSymMap 3 n (1 + shift K 2) - 1) (truncSymMap 3 n (1 + ρ) - 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hS3 : (shift K 2) ^ 3 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, shift_pow_self, zero_mul]
  have hD_p : (truncSymMap 3 n (1 + shift K 2) - 1) ^ 3 = 0 :=
    truncSymMap_one_add_sub_one_pow_prime 3 hS3 n
  have hcomm_ρ : Commute (shift K 2) ρ := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; exact (hρ.1 v).symm
  have hcomm_sub : ∀ x, (truncSymMap 3 n (1 + ρ) - 1) ((truncSymMap 3 n (1 + shift K 2) - 1) x) =
      (truncSymMap 3 n (1 + shift K 2) - 1) ((truncSymMap 3 n (1 + ρ) - 1) x) := fun x ↦ by
    have hc := commute_truncSymMap_diff (p := 3)
      (Commute.add_right (Commute.one_right _) hcomm_ρ) n
    exact (LinearMap.congr_fun (Commute.sub_right hc (Commute.one_right _)).eq x).symm
  rw [isNegligible_iff_bottomLayerHom_zero 3 hD_p hD_p hcomm_sub]
  intro c hc1 hcp
  have hc2 : c ≤ 2 := by omega
  let e0 : Fin 2 → K := Pi.single 0 1
  let e1 : Fin 2 → K := Pi.single 1 1
  have hρ_e0 : ρ e0 = 0 := by
    have h1 := (rad_jordanBlock_strictUpper 3 (by omega) (by omega) hρ).1
    funext i; exact h1 0 i (Nat.zero_le _)
  have hρ_e1 : ∃ β : K, ρ e1 = β • e0 := by
    have h1 : ρ e1 1 = 0 :=
      (rad_jordanBlock_strictUpper 3 (by omega) (by omega) hρ).1 1 1 le_rfl
    refine ⟨ρ e1 0, funext fun j ↦ ?_⟩
    fin_cases j <;> simp [e0, h1]
  obtain ⟨β, hβ⟩ := hρ_e1
  have h1ρ0 : (1 + ρ) e0 = e0 := by simp [hρ_e0]
  have h1ρ1 : (1 + ρ) e1 = e1 + β • e0 := by simp [hβ]
  match n with
  | 0 =>
    refine bottomLayerHom_eq_zero_of_apply_eq_zero hcomm_sub c fun u _ ↦ ?_
    apply (truncSymZeroEquiv 3 (Fin 2 → K)).injective
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, truncSymZeroEquiv_map, sub_self,
      map_zero]
  | 1 =>
    refine bottomLayerHom_eq_zero_of_apply_eq_zero hcomm_sub c fun u hu ↦ ?_
    let v := (truncSymOneEquiv (K := K) 3 (Fin 2 → K)).symm u
    have hv : truncSymOneEquiv (K := K) 3 (Fin 2 → K) v = u := LinearEquiv.apply_symm_apply _ u
    have hv_ker : shift K 2 v = 0 := by
      apply (truncSymOneEquiv (K := K) 3 (Fin 2 → K)).injective
      have h0 := LinearMap.mem_ker.mp hu.1
      rw [← hv, LinearMap.sub_apply, Module.End.one_apply, truncSymOneEquiv_map] at h0
      have hsub : truncSymOneEquiv (K := K) 3 (Fin 2 → K) ((1 + shift K 2) v - v) = 0 := by
        rw [map_sub]; exact h0
      simpa using hsub
    have hv1 : v 1 = 0 := by have := congrFun hv_ker 0; simpa [shift] using this
    have hv_eq : v = (v 0) • e0 := by funext j; fin_cases j <;> simp [e0, hv1]
    have h1ρ_v : (1 + ρ) v = v := by
      conv_lhs => rw [hv_eq, map_smul, h1ρ0]
      exact hv_eq.symm
    rw [← hv, LinearMap.sub_apply, Module.End.one_apply, truncSymOneEquiv_map, h1ρ_v, sub_self]
  | 2 =>
    have : Subsingleton (BottomLayer (truncSymMap 3 2 (1 + shift K 2) - 1) c) :=
      Module.finrank_zero_iff.mp (finrank_bottomLayer_truncSym_J2_two_char3 hc1 hc2)
    apply LinearMap.ext; intro z
    rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
  | 3 =>
    refine bottomLayerHom_eq_zero_of_apply_eq_zero hcomm_sub c fun u hu ↦ ?_
    obtain ⟨r, hr⟩ := truncSym_J2_three_struct_char3.1 u hu.1
    apply Subtype.ext
    change TruncAlg.map (p := 3) (1 + ρ) u.1 - u.1 = 0
    rw [hr, map_smul, map_mul, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, h1ρ0, h1ρ1, map_add,
      map_smul]
    have hx03 : TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 3 = 0 := TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0
    have hstep : TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 2 *
          (TruncAlg.ι K 3 (Fin 2 → K) e1 + β • TruncAlg.ι K 3 (Fin 2 → K) e0) =
        TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 2 * TruncAlg.ι K 3 (Fin 2 → K) e1 := by
      rw [mul_add, mul_smul_comm, ← pow_succ, hx03, smul_zero, add_zero]
    rw [hstep, sub_self]
  | 4 =>
    refine bottomLayerHom_eq_zero_of_apply_eq_zero hcomm_sub c fun u _ ↦ ?_
    obtain ⟨r, hr⟩ := truncSym_J2_four_struct_char3.1 u
    apply Subtype.ext
    change TruncAlg.map (p := 3) (1 + ρ) u.1 - u.1 = 0
    rw [hr, map_smul, map_mul, map_pow, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, h1ρ0, h1ρ1,
      map_add, map_smul]
    have hx03 : TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 3 = 0 := TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0
    have hstep : TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 2 *
          (TruncAlg.ι K 3 (Fin 2 → K) e1 + β • TruncAlg.ι K 3 (Fin 2 → K) e0) ^ 2 =
        TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 2 * TruncAlg.ι K 3 (Fin 2 → K) e1 ^ 2 := by
      rw [Algebra.smul_def]
      set x0 := TruncAlg.ι K 3 (Fin 2 → K) e0
      set x1 := TruncAlg.ι K 3 (Fin 2 → K) e1
      set b := algebraMap K (TruncAlg K 3 (Fin 2 → K)) β
      calc x0 ^ 2 * (x1 + b * x0) ^ 2
          = x0 ^ 2 * x1 ^ 2 + (2 * b * x1 + b ^ 2 * x0) * x0 ^ 3 := by ring
        _ = x0 ^ 2 * x1 ^ 2 := by rw [hx03, mul_zero, add_zero]
    rw [hstep, sub_self]
  | m + 5 =>
    have : Subsingleton (TruncSym K 3 (Fin 2 → K) (m + 5)) :=
      subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
    have : Subsingleton (BottomLayer (truncSymMap 3 (m + 5) (1 + shift K 2) - 1) c) :=
      inferInstance
    apply LinearMap.ext; intro z
    rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]

private lemma singleBlock_rad_truncSymHom_two_three_char3
    {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} {T : (Fin 2 → K) →ₗ[K] N}
    (hcomm : ∀ x, truncSymHom 3 3 T ((truncSymMap 3 3 (1 + shift K 2) - 1) x) =
      (truncSymMap 3 3 (1 + DN) - 1) (truncSymHom 3 3 T x))
    {z u v w : N} (hTe0 : T (Pi.single 0 1) = v) (hTe1 : T (Pi.single 1 1) = u + w)
    (hDz : DN z = u) (hDu : DN u = v) (hDv : DN v = 0) (hDw : DN w = 0) :
    bottomLayerHom (truncSymMap 3 3 (1 + shift K 2) - 1)
      (truncSymMap 3 3 (1 + DN) - 1) (truncSymHom 3 3 T) hcomm 2 = 0 := by
  let Z := TruncAlg.ι K 3 N z
  let U := TruncAlg.ι K 3 N u
  let V := TruncAlg.ι K 3 N v
  let W := TruncAlg.ι K 3 N w
  let P := TruncAlg.map (p := 3) (1 + DN)
  let DN3 : Module.End K (TruncSym K 3 N 3) := truncSymMap 3 3 (1 + DN) - 1
  have hPZ : P Z = Z + U := by simp [P, Z, U, hDz]
  have hPU : P U = U + V := by simp [P, U, V, hDu]
  have hPV : P V = V := by simp [P, V, hDv]
  have hPW : P W = W := by simp [P, W, hDw]
  let Y3 : TruncSym K 3 N 3 :=
    ⟨Z ^ 2 * V + Z ^ 2 * U + 2 * U ^ 2 * W, by
      have h1 : Z ^ 2 * V ∈ TruncSym K 3 N 3 := by
        simpa using TruncSym.mul_mem (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) z) 2)
          (TruncSym.ι_mem (p := 3) v)
      have h2 : Z ^ 2 * U ∈ TruncSym K 3 N 3 := by
        simpa using TruncSym.mul_mem (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) z) 2)
          (TruncSym.ι_mem (p := 3) u)
      have h3 : (2 : TruncAlg K 3 N) * U ^ 2 * W ∈ TruncSym K 3 N 3 := by
        rw [mul_assoc]
        have hm : U ^ 2 * W ∈ TruncSym K 3 N 3 := by
          simpa using TruncSym.mul_mem (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) u) 2)
            (TruncSym.ι_mem (p := 3) w)
        rw [show (2 : TruncAlg K 3 N) * (U ^ 2 * W) = (2 : K) • (U ^ 2 * W) from by
          rw [Algebra.smul_def, map_ofNat]]
        exact Submodule.smul_mem _ _ hm
      exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3⟩
  have hD2_Y3 : ((DN3 ^ 2) Y3 : TruncAlg K 3 N) = V ^ 2 * (U + W) := by
    have hstep1 : P (P Y3.1) - 2 * P Y3.1 + Y3.1 = ((DN3 ^ 2) Y3 : TruncAlg K 3 N) := by
      change P (P Y3.1) - 2 * P Y3.1 + Y3.1 = P (P Y3.1 - Y3.1) - (P Y3.1 - Y3.1)
      rw [map_sub]; ring
    rw [← hstep1]
    have hPY3 : P Y3.1 = (Z + U) ^ 2 * V + (Z + U) ^ 2 * (U + V) + 2 * (U + V) ^ 2 * W := by
      dsimp [Y3]
      simp only [map_add, map_mul, map_pow, map_ofNat, hPZ, hPU, hPV, hPW]
    have hPPY3 : P (P Y3.1) = (Z + 2 * U + V) ^ 2 * V +
        (Z + 2 * U + V) ^ 2 * (U + 2 * V) + 2 * (U + 2 * V) ^ 2 * W := by
      rw [hPY3]
      simp only [map_add, map_mul, map_pow, map_ofNat, hPZ, hPU, hPV, hPW]
      ring
    rw [hPPY3, hPY3]
    have h3 : (3 : TruncAlg K 3 N) = 0 := three_eq_zero_alg (K := K)
    have hU3 : U ^ 3 = 0 := TruncAlg.ι_pow_p K 3 N u
    have hident :
        ((Z + 2 * U + V) ^ 2 * V + (Z + 2 * U + V) ^ 2 * (U + 2 * V) +
          2 * (U + 2 * V) ^ 2 * W) -
        2 * ((Z + U) ^ 2 * V + (Z + U) ^ 2 * (U + V) + 2 * (U + V) ^ 2 * W) +
        (Z ^ 2 * V + Z ^ 2 * U + 2 * U ^ 2 * W) - V ^ 2 * (U + W) =
        3 * (2 * Z * U * V + 2 * Z * V ^ 2 + 4 * U ^ 2 * V +
          4 * U * V ^ 2 + V ^ 2 * W + V ^ 3) + 2 * U ^ 3 := by ring
    have h0 : ((Z + 2 * U + V) ^ 2 * V + (Z + 2 * U + V) ^ 2 * (U + 2 * V) +
          2 * (U + 2 * V) ^ 2 * W) -
        2 * ((Z + U) ^ 2 * V + (Z + U) ^ 2 * (U + V) + 2 * (U + V) ^ 2 * W) +
        (Z ^ 2 * V + Z ^ 2 * U + 2 * U ^ 2 * W) - V ^ 2 * (U + W) = 0 := by
      rw [hident, h3, hU3]; ring
    exact sub_eq_zero.mp h0
  apply LinearMap.ext; intro y
  rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨x, hx⟩, rfl⟩
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨r, hr⟩ := truncSym_J2_three_struct_char3.1 x hx.1
  refine ⟨LinearMap.mem_ker.mpr ?_, ⟨r • Y3, ?_⟩⟩
  · change DN3 (truncSymHom 3 3 T x) = 0
    rw [← hcomm x, LinearMap.mem_ker.mp hx.1, map_zero]
  · change (DN3 ^ 2) (r • Y3) = truncSymHom 3 3 T x
    apply Subtype.ext
    rw [map_smul, SetLike.val_smul, hD2_Y3, truncSymHom_coe, hr, map_smul, map_mul, map_pow,
      TruncAlg.map_ι, TruncAlg.map_ι, hTe0, hTe1, map_add]

private lemma singleBlock_rad_truncSymHom_two_four_char3
    {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} {T : (Fin 2 → K) →ₗ[K] N}
    (hcomm : ∀ x, truncSymHom 3 4 T ((truncSymMap 3 4 (1 + shift K 2) - 1) x) =
      (truncSymMap 3 4 (1 + DN) - 1) (truncSymHom 3 4 T x))
    {z u v w : N} (hTe0 : T (Pi.single 0 1) = v) (hTe1 : T (Pi.single 1 1) = u + w)
    (hDz : DN z = u) (hDu : DN u = v) (hDv : DN v = 0) (hDw : DN w = 0) :
    bottomLayerHom (truncSymMap 3 4 (1 + shift K 2) - 1)
      (truncSymMap 3 4 (1 + DN) - 1) (truncSymHom 3 4 T) hcomm 1 = 0 := by
  let Z := TruncAlg.ι K 3 N z
  let U := TruncAlg.ι K 3 N u
  let V := TruncAlg.ι K 3 N v
  let W := TruncAlg.ι K 3 N w
  let P := TruncAlg.map (p := 3) (1 + DN)
  let DN4 : Module.End K (TruncSym K 3 N 4) := truncSymMap 3 4 (1 + DN) - 1
  have hPZ : P Z = Z + U := by simp [P, Z, U, hDz]
  have hPU : P U = U + V := by simp [P, U, V, hDu]
  have hPV : P V = V := by simp [P, V, hDv]
  have hPW : P W = W := by simp [P, W, hDw]
  let Y4 : TruncSym K 3 N 4 :=
    ⟨Z * U * V ^ 2 + U ^ 2 * V * W + U * V * W ^ 2, by
      have h1 : Z * U * V ^ 2 ∈ TruncSym K 3 N 4 := by
        simpa using TruncSym.mul_mem
          (TruncSym.mul_mem (TruncSym.ι_mem (p := 3) z) (TruncSym.ι_mem (p := 3) u))
          (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) v) 2)
      have h2 : U ^ 2 * V * W ∈ TruncSym K 3 N 4 := by
        simpa using TruncSym.mul_mem
          (TruncSym.mul_mem (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) u) 2)
            (TruncSym.ι_mem (p := 3) v))
          (TruncSym.ι_mem (p := 3) w)
      have h3 : U * V * W ^ 2 ∈ TruncSym K 3 N 4 := by
        simpa using TruncSym.mul_mem
          (TruncSym.mul_mem (TruncSym.ι_mem (p := 3) u) (TruncSym.ι_mem (p := 3) v))
          (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) w) 2)
      exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3⟩
  have hD_Y4 : (DN4 Y4 : TruncAlg K 3 N) = V ^ 2 * (U + W) ^ 2 := by
    change P Y4.1 - Y4.1 = V ^ 2 * (U + W) ^ 2
    dsimp [Y4]
    simp only [map_add, map_mul, map_pow, hPZ, hPU, hPV, hPW]
    have hV3 : V ^ 3 = 0 := TruncAlg.ι_pow_p K 3 N v
    calc (Z + U) * (U + V) * V ^ 2 + (U + V) ^ 2 * V * W + (U + V) * V * W ^ 2 -
          (Z * U * V ^ 2 + U ^ 2 * V * W + U * V * W ^ 2)
        = V ^ 2 * (U + W) ^ 2 + (Z + U + W) * V ^ 3 := by ring
      _ = V ^ 2 * (U + W) ^ 2 := by rw [hV3, mul_zero, add_zero]
  apply LinearMap.ext; intro y
  rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨x, hx⟩, rfl⟩
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨r, hr⟩ := truncSym_J2_four_struct_char3.1 x
  refine ⟨LinearMap.mem_ker.mpr ?_, ⟨r • Y4, ?_⟩⟩
  · change DN4 (truncSymHom 3 4 T x) = 0
    rw [← hcomm x, LinearMap.mem_ker.mp hx.1, map_zero]
  · change (DN4 ^ 1) (r • Y4) = truncSymHom 3 4 T x
    apply Subtype.ext
    rw [pow_one, map_smul, SetLike.val_smul, hD_Y4, truncSymHom_coe, hr, map_smul, map_mul,
      map_pow, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, hTe0, hTe1, map_add]

private lemma singleBlock_rad_truncSymHom_two_one_char3
    {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} {T : (Fin 2 → K) →ₗ[K] N}
    (hT : IsInRad 3 (shift K 2) DN T)
    (hcomm : ∀ x, truncSymHom 3 1 T ((truncSymMap 3 1 (1 + shift K 2) - 1) x) =
      (truncSymMap 3 1 (1 + DN) - 1) (truncSymHom 3 1 T x))
    {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    bottomLayerHom (truncSymMap 3 1 (1 + shift K 2) - 1)
      (truncSymMap 3 1 (1 + DN) - 1) (truncSymHom 3 1 T) hcomm c = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply LinearMap.ext; intro y
  rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨x, hx⟩, rfl⟩
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  let eM := truncSymOneEquiv (K := K) 3 (Fin 2 → K)
  let eN := truncSymOneEquiv (K := K) 3 N
  let v := eM.symm x
  have hv : eM v = x := eM.apply_symm_apply x
  have heM_D : ∀ a, eM (shift K 2 a) = (truncSymMap 3 1 (1 + shift K 2) - 1) (eM a) := fun a ↦ by
    rw [LinearMap.sub_apply, Module.End.one_apply, truncSymOneEquiv_map, LinearMap.add_apply,
      Module.End.one_apply, map_add, add_sub_cancel_left]
  have heN_D : ∀ b, eN (DN b) = (truncSymMap 3 1 (1 + DN) - 1) (eN b) := fun b ↦ by
    rw [LinearMap.sub_apply, Module.End.one_apply, truncSymOneEquiv_map, LinearMap.add_apply,
      Module.End.one_apply, map_add, add_sub_cancel_left]
  have hv_ln : v ∈ layerNum (shift K 2) c := by
    refine ⟨LinearMap.mem_ker.mpr (eM.injective (by
        rw [map_zero, heM_D, hv]; exact LinearMap.mem_ker.mp hx.1)), ?_⟩
    rcases hx.2 with ⟨w, hw⟩
    refine ⟨eM.symm w, eM.injective ?_⟩
    have hpow : ∀ t (a : Fin 2 → K),
        eM ((shift K 2 ^ t) a) = ((truncSymMap 3 1 (1 + shift K 2) - 1) ^ t) (eM a) := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro a; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, heM_D, iht]
    rw [hpow, eM.apply_symm_apply, hw, hv]
  have h0 := LinearMap.congr_fun (hT.2 c hc1 (by omega)) (Submodule.Quotient.mk ⟨v, hv_ln⟩)
  simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at h0
  have hTv_ker : DN (T v) = 0 := LinearMap.mem_ker.mp h0.1
  refine ⟨LinearMap.mem_ker.mpr ?_, ?_⟩
  · change (truncSymMap 3 1 (1 + DN) - 1) (truncSymHom 3 1 T x) = 0
    rw [← hv, truncSymOneEquiv_map, ← heN_D, hTv_ker, map_zero]
  · rcases h0.2 with ⟨w, hw⟩
    have hw' : (DN ^ c) w = T v := hw
    refine ⟨eN w, ?_⟩
    have hpowN : ∀ t (b : N),
        eN ((DN ^ t) b) = ((truncSymMap 3 1 (1 + DN) - 1) ^ t) (eN b) := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro b; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, heN_D, iht]
    let DN1 : Module.End K (TruncSym K 3 N 1) := truncSymMap 3 1 (1 + DN) - 1
    change (DN1 ^ c) (eN w) = truncSymHom 3 1 T x
    rw [← hpowN, hw', ← truncSymOneEquiv_map, hv]

/-- Char-`3` single-block `map` lemma for `a = 2` and ALL `m ≥ 1`. -/
lemma singleBlock_rad_truncSymHom_two_char3
    {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} (hDN : DN ^ 3 = 0)
    {T : (Fin 2 → K) →ₗ[K] N} (hT : IsInRad 3 (shift K 2) DN T) {m : ℕ} (hm : 1 ≤ m) :
    IsNegligible (truncSymMap 3 m (1 + shift K 2) - 1)
      (truncSymMap 3 m (1 + DN) - 1) (truncSymHom 3 m T) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hS3 : (shift K 2) ^ 3 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, shift_pow_self, zero_mul]
  have hDM : (truncSymMap 3 m (1 + shift K 2) - 1) ^ 3 = 0 :=
    truncSymMap_one_add_sub_one_pow_prime 3 hS3 m
  have hDNm : (truncSymMap 3 m (1 + DN) - 1) ^ 3 = 0 :=
    truncSymMap_one_add_sub_one_pow_prime 3 hDN m
  have hcomm : ∀ x, truncSymHom 3 m T ((truncSymMap 3 m (1 + shift K 2) - 1) x) =
      (truncSymMap 3 m (1 + DN) - 1) (truncSymHom 3 m T x) := fun x ↦ by
    apply Subtype.ext
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
      truncSymHom_coe]
    congr 1
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.one_apply, map_add, hT.1]
  rw [isNegligible_iff_bottomLayerHom_zero 3 hDM hDNm hcomm]
  intro c hc1 hcp
  have hc2 : c ≤ 2 := by omega
  let e0 : Fin 2 → K := Pi.single 0 1
  let e1 : Fin 2 → K := Pi.single 1 1
  have hs0 : shift K 2 e0 = 0 := by funext j; fin_cases j <;> simp [e0, shift]
  have hs1 : shift K 2 e1 = e0 := by funext j; fin_cases j <;> simp [e0, e1, shift]
  have hdecomp_T : ∃ (z u v w : N),
      T e0 = v ∧ T e1 = u + w ∧ DN z = u ∧ DN u = v ∧ DN v = 0 ∧ DN w = 0 := by
    have hv_ker : DN (T e0) = 0 := by rw [← hT.1, hs0, map_zero]
    have hv_im1 : DN (T e1) = T e0 := by rw [← hT.1, hs1]
    have hz_ex : ∃ z : N, (DN ^ 2) z = T e0 := by
      have h0 := hT.2 2 (by omega) (by omega)
      have hz := LinearMap.congr_fun h0 (Submodule.Quotient.mk
        ⟨e0, ⟨LinearMap.mem_ker.mpr hs0, ⟨e1, by simpa [pow_one] using hs1⟩⟩⟩)
      simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hz
      exact hz.2
    obtain ⟨z, hz⟩ := hz_ex
    refine ⟨z, DN z, T e0, T e1 - DN z, rfl, (add_sub_cancel (DN z) (T e1)).symm, rfl, ?_,
      hv_ker, ?_⟩
    · simpa [pow_two, Module.End.mul_apply] using hz
    · rw [map_sub, hv_im1,
        show DN (DN z) = T e0 from by simpa [pow_two, Module.End.mul_apply] using hz, sub_self]
  match m with
  | 0 => omega
  | 1 => exact singleBlock_rad_truncSymHom_two_one_char3 hT hcomm hc1 hc2
  | 2 =>
    have : Subsingleton (BottomLayer (truncSymMap 3 2 (1 + shift K 2) - 1) c) :=
      Module.finrank_zero_iff.mp (finrank_bottomLayer_truncSym_J2_two_char3 hc1 hc2)
    apply LinearMap.ext; intro y
    rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]
  | 3 =>
    by_cases hc1' : c = 1
    · subst hc1'
      have : Subsingleton (BottomLayer (truncSymMap 3 3 (1 + shift K 2) - 1) 1) :=
        Module.finrank_zero_iff.mp truncSym_J2_three_struct_char3.2.1
      apply LinearMap.ext; intro y
      rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]
    · have hc_eq : c = 2 := by omega
      subst hc_eq
      obtain ⟨z, u, v, w, hTe0, hTe1, hDz, hDu, hDv, hDw⟩ := hdecomp_T
      exact singleBlock_rad_truncSymHom_two_three_char3 hcomm hTe0 hTe1 hDz hDu hDv hDw
  | 4 =>
    by_cases hc1' : c = 1
    · subst hc1'
      obtain ⟨z, u, v, w, hTe0, hTe1, hDz, hDu, hDv, hDw⟩ := hdecomp_T
      exact singleBlock_rad_truncSymHom_two_four_char3 hcomm hTe0 hTe1 hDz hDu hDv hDw
    · have hc_eq : c = 2 := by omega
      subst hc_eq
      have : Subsingleton (BottomLayer (truncSymMap 3 4 (1 + shift K 2) - 1) 2) :=
        Module.finrank_zero_iff.mp truncSym_J2_four_struct_char3.2.2.2
      apply LinearMap.ext; intro y
      rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]
  | k + 5 =>
    have : Subsingleton (TruncSym K 3 (Fin 2 → K) (k + 5)) :=
      subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
    have : Subsingleton (BottomLayer (truncSymMap 3 (k + 5) (1 + shift K 2) - 1) c) :=
      inferInstance
    apply LinearMap.ext; intro y
    rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]

/-- Char-`3` single-block `map` lemma for `a = 3` and ALL `m ≥ 1` (via factoring through
`J_3 ↠ J_2` and disjoint nonzero `P`-layer support). -/
lemma singleBlock_rad_truncSymHom_three_char3
    {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} (hDN : DN ^ 3 = 0)
    {T : (Fin 3 → K) →ₗ[K] N} (hT : IsInRad 3 (shift K 3) DN T) {m : ℕ} (hm : 1 ≤ m) :
    IsNegligible (truncSymMap 3 m (1 + shift K 3) - 1)
      (truncSymMap 3 m (1 + DN) - 1) (truncSymHom 3 m T) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hDM : (truncSymMap 3 m (1 + shift K 3) - 1) ^ 3 = 0 :=
    truncSymMap_one_add_sub_one_pow_prime 3 (shift_pow_self K 3) m
  have hDNm : (truncSymMap 3 m (1 + DN) - 1) ^ 3 = 0 :=
    truncSymMap_one_add_sub_one_pow_prime 3 hDN m
  have hcomm : ∀ x, truncSymHom 3 m T ((truncSymMap 3 m (1 + shift K 3) - 1) x) =
      (truncSymMap 3 m (1 + DN) - 1) (truncSymHom 3 m T x) := fun x ↦ by
    apply Subtype.ext
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
      truncSymHom_coe]
    congr 1
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.one_apply, map_add, hT.1]
  rw [isNegligible_iff_bottomLayerHom_zero 3 hDM hDNm hcomm]
  intro c hc1 hcp
  by_cases hcond : c = 1 ∧ 3 ∣ m ∧ m / 3 < 3
  · rcases hcond with ⟨rfl, ⟨b, rfl⟩, hlt⟩
    have hb1 : 1 ≤ b := by omega
    have hb2 : b ≤ 2 := by rw [Nat.mul_div_cancel_left b (by omega)] at hlt; omega
    let e0 : Fin 3 → K := Pi.single 0 1
    let e2 : Fin 3 → K := Pi.single 2 1
    have hs_e0 : shift K 3 e0 = 0 := by funext i; fin_cases i <;> simp [e0, shift]
    have hs2_e2 : (shift K 3 ^ 2) e2 = e0 := by
      rw [pow_two, Module.End.mul_apply]; funext i; fin_cases i <;> simp [e0, e2, shift]
    have hTe0 : T e0 = 0 := by
      have h0 := hT.2 3 (by omega) le_rfl
      have hz := LinearMap.congr_fun h0
        (Submodule.Quotient.mk ⟨e0, ⟨LinearMap.mem_ker.mpr hs_e0, ⟨e2, hs2_e2⟩⟩⟩)
      simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hz
      rcases hz.2 with ⟨w, hw⟩
      rw [hDN, LinearMap.zero_apply] at hw
      exact hw.symm
    let q : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
      { toFun := fun v j ↦ v j.succ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let lift2 : (Fin 2 → K) →ₗ[K] (Fin 3 → K) :=
      { toFun := fun w ↦ Fin.cons 0 w
        map_add' := fun _ _ ↦ by funext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i
        map_smul' := fun _ _ ↦ by funext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i }
    let Tbar : (Fin 2 → K) →ₗ[K] N := T.comp lift2
    have hT_factor : T = Tbar.comp q := by
      apply LinearMap.ext; intro v
      have hv : v = v 0 • e0 + lift2 (q v) := by
        funext i; refine Fin.cases (by simp [e0, lift2]) (fun j ↦ by simp [e0, lift2, q]) i
      conv_lhs => rw [hv, map_add, map_smul, hTe0, smul_zero, zero_add]
      rfl
    have hq_comm : ∀ v, q ((1 + shift K 3) v) = (1 + shift K 2) (q v) := fun v ↦ by
      funext j; fin_cases j <;> simp [q, shift]
    have hTbar_comm : ∀ w, Tbar ((1 + shift K 2) w) = (1 + DN) (Tbar w) := fun w ↦ by
      have h1 : q (lift2 w) = w := by funext j; rfl
      have h2 := hT.1 (lift2 w)
      have h3 : T ((1 + shift K 3) (lift2 w)) = (1 + DN) (T (lift2 w)) := by
        simp only [LinearMap.add_apply, Module.End.one_apply, map_add, h2]
      rw [hT_factor] at h3
      simpa only [LinearMap.comp_apply, hq_comm, h1] using h3
    have hq_T : ∀ x, truncSymHom 3 (3 * b) q ((truncSymMap 3 (3 * b) (1 + shift K 3) - 1) x) =
        (truncSymMap 3 (3 * b) (1 + shift K 2) - 1) (truncSymHom 3 (3 * b) q x) := fun x ↦ by
      apply Subtype.ext
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
        truncSymHom_coe]
      congr 1
      rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      congr 2; apply LinearMap.ext; exact hq_comm
    have hTbar_T : ∀ y, truncSymHom 3 (3 * b) Tbar ((truncSymMap 3 (3 * b) (1 + shift K 2) - 1) y) =
        (truncSymMap 3 (3 * b) (1 + DN) - 1) (truncSymHom 3 (3 * b) Tbar y) := fun y ↦ by
      apply Subtype.ext
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
        truncSymHom_coe]
      congr 1
      rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      congr 2; apply LinearMap.ext; exact hTbar_comm
    have hcomp_eq : truncSymHom 3 (3 * b) T =
        (truncSymHom 3 (3 * b) Tbar).comp (truncSymHom 3 (3 * b) q) := by
      rw [← truncSymHom_comp, hT_factor]
    have hbl_comp : bottomLayerHom (truncSymMap 3 (3 * b) (1 + shift K 3) - 1)
        (truncSymMap 3 (3 * b) (1 + DN) - 1) (truncSymHom 3 (3 * b) T) hcomm 1 =
        (bottomLayerHom (truncSymMap 3 (3 * b) (1 + shift K 2) - 1)
          (truncSymMap 3 (3 * b) (1 + DN) - 1) (truncSymHom 3 (3 * b) Tbar) hTbar_T 1).comp
        (bottomLayerHom (truncSymMap 3 (3 * b) (1 + shift K 3) - 1)
          (truncSymMap 3 (3 * b) (1 + shift K 2) - 1) (truncSymHom 3 (3 * b) q) hq_T 1) := by
      rw [bottomLayerHom_comp]
      congr 1
    rw [hbl_comp]
    have hsub_mid : Subsingleton (BottomLayer (truncSymMap 3 (3 * b) (1 + shift K 2) - 1) 1) := by
      interval_cases b
      · exact Module.finrank_zero_iff.mp truncSym_J2_three_struct_char3.2.1
      · have : Subsingleton (TruncSym K 3 (Fin 2 → K) (3 * 2)) :=
          subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
        exact inferInstance
    apply LinearMap.ext; intro z
    rw [LinearMap.comp_apply, Subsingleton.elim
      (bottomLayerHom _ _ (truncSymHom 3 (3 * b) q) hq_T 1 z) 0, map_zero, LinearMap.zero_apply]
  · have hfin0 : finrank K (BottomLayer (truncSymMap 3 m (1 + shift K 3) - 1) c) = 0 := by
      rw [finrank_bottomLayer_truncSym_shift_prime 3 m hc1 hcp]
      simp only [hcond, ↓reduceIte]
    have : Subsingleton (BottomLayer (truncSymMap 3 m (1 + shift K 3) - 1) c) :=
      Module.finrank_zero_iff.mp hfin0
    apply LinearMap.ext; intro z
    rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]

/-- Char-`3` instantiation of `TruncSymSingleBlockSubOne`. -/
theorem truncSymSingleBlockSubOne_char3 : TruncSymSingleBlockSubOne K 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro a ha1 ha3 ρ hρ n
  interval_cases a
  · exact singleBlock_rad_truncSymMap_sub_one_one 3 hρ n
  · exact singleBlock_rad_truncSymMap_sub_one_two_char3 hρ n
  · exact singleBlock_rad_truncSymMap_sub_one_prime 3 hρ n

/-- Char-`3` instantiation of `TruncSymSingleBlockMap`. -/
theorem truncSymSingleBlockMap_char3 : TruncSymSingleBlockMap K 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro N _ _ _ a ha1 ha3 DN hDN T hT m hm
  interval_cases a
  · exact singleBlock_rad_truncSymHom_one 3 hDN hT hm
  · exact singleBlock_rad_truncSymHom_two_char3 hDN hT hm
  · exact singleBlock_rad_truncSymHom_three_char3 hDN hT hm

/-- **Theorem A (Radical Lemma) for `TruncSym` in Characteristic `3`**. -/
theorem truncSym_theoremA_char3 {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D ρ : Module.End K M} (hD : D ^ 3 = 0) (hρ : IsInRad 3 D D ρ) (n : ℕ) :
    let Dn := truncSymMap 3 n (1 + D) - 1
    IsNegligible Dn Dn (truncSymMap 3 n (1 + ρ) - 1) ∧
    ∀ (hcomm : Commute Dn (truncSymMap 3 n (1 + ρ))) (c : ℕ), 1 ≤ c → c ≤ 2 →
      bottomLayerMap Dn (truncSymMap 3 n (1 + ρ)) hcomm c = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact truncSym_theoremA_of_singleBlock 3 truncSymSingleBlockSubOne_char3
    truncSymSingleBlockMap_char3 hD hρ n

/-- **Corollary B (Layer Splitting) for `TruncSym` in Characteristic `3`**. -/
theorem truncSym_corollaryB_char3 {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D x : Module.End K M} (hD : D ^ 3 = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ)
    {c' : ℕ} (hc1 : 1 ≤ c') (hc2 : c' ≤ 2) :
    ∃ e : BottomLayer (truncSymMap 3 n (1 + D) - 1) c' ≃ₗ[K]
        BottomLayer (truncSymMap 3 n (1 + pSplitDiff 3 D) - 1) c',
      ∀ v, e (bottomLayerMap (truncSymMap 3 n (1 + D) - 1) (truncSymMap 3 n x)
          (commute_truncSymMap_diff hDx n) c' v) =
        bottomLayerMap (truncSymMap 3 n (1 + pSplitDiff 3 D) - 1)
          (truncSymMap 3 n (pSplitOp 3 D x hDx))
          (commute_truncSymMap_diff (commute_pSplitDiff_pSplitOp 3 D x hDx) n) c' (e v) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact truncSym_corollaryB_of_singleBlock 3 truncSymSingleBlockSubOne_char3
    truncSymSingleBlockMap_char3 hD hDx hx n hc1 hc2

/-- **Layer-Split Parity Bridge for `TruncSym` in Characteristic `3`**:
reduces `P_T(k * 3^i + r)` to `HasLayerParity` on `J_{3^i - r} ⊠ J_k^P` and `J_r ⊠ J_{k + 1}^P`. -/
theorem hasParity_truncSym_jordanBlock_of_layerSplit_char3
    {i k r n : ℕ} (hi : 1 ≤ i) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hrs : r ≤ 3 ^ i)
    (hLeft : ∀ a ≤ n, HasLayerParity 3
      (truncSymMap 3 a (1 + LinearMap.lTensor (Fin (3 ^ i - r) → K) (shift K k)) - 1)
      (truncSymMap 3 a (LinearMap.rTensor (Fin k → K) (jordanBlock K (3 ^ i - r))))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock (3 ^ i - r) k) a)
      ((a : ZMod 2) * (((3 ^ i - r) + k : ℕ) : ZMod 2) + 1))
    (hRight : ∀ b ≤ n, HasLayerParity 3
      (truncSymMap 3 b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
      (truncSymMap 3 b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock r (k + 1)) b)
      ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1)) :
    HasParity 3 (truncSymMap 3 n (jordanBlock K (k * 3 ^ i + r)))
      ((n * (k * 3 ^ i + r - 1) + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact hasParity_truncSym_jordanBlock_of_layerSplit_of_singleBlock 3 ⟨1, rfl⟩
    truncSymSingleBlockSubOne_char3 truncSymSingleBlockMap_char3 hi hk1 hk2 hrs hLeft hRight

end TruncSymSplittingChar3

end OddPJordan
