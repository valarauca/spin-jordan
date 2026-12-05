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

private lemma rad_jordanBlock_strictUpper (p : ℕ) [Fact p.Prime] {a : ℕ} (ha1 : 1 ≤ a)
    (hap : a ≤ p) {ρ : Module.End K (Fin a → K)} (hρ : IsInRad p (shift K a) (shift K a) ρ) :
    (∀ (j i : Fin a), j.1 ≤ i.1 → ρ (Pi.single (M := fun _ : Fin a ↦ K) j 1) i = 0) ∧
    ρ ^ a = 0 := by
  rcases hρ with ⟨hcomm, h0⟩
  have hshift_single : ∀ (j : Fin a), shift K a (Pi.single (M := fun _ : Fin a ↦ K) j 1) =
      if h : 0 < j.1 then Pi.single (M := fun _ : Fin a ↦ K) ⟨j.1 - 1, by omega⟩ 1 else 0 := by
    intro j; funext i
    rw [show shift K a = shift K a ^ 1 from (pow_one _).symm, shift_pow_apply]
    split_ifs with h1 h2
    · by_cases heq : i.1 + 1 = j.1
      · have hL : (⟨i.1 + 1, h1⟩ : Fin a) = j := Fin.ext heq
        have hR : i = (⟨j.1 - 1, by omega⟩ : Fin a) := Fin.ext (by dsimp; omega)
        rw [hL, Pi.single_eq_same, hR, Pi.single_eq_same]
      · have hL : (⟨i.1 + 1, h1⟩ : Fin a) ≠ j := fun h ↦ heq (congrArg Fin.val h)
        have hR : i ≠ (⟨j.1 - 1, by omega⟩ : Fin a) := fun h ↦
          heq (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [Pi.single_eq_of_ne hL, Pi.single_eq_of_ne hR]
    · have hL : (⟨i.1 + 1, h1⟩ : Fin a) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hL]
    · have hR : i ≠ (⟨j.1 - 1, by omega⟩ : Fin a) := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hR]
    · rfl
  have he0_zero : ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) = 0 := by
    have hmem : Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ (1 : K) ∈ layerNum (shift K a) a :=
      single_zero_mem_layerNum_shift ha1
    have hFa := LinearMap.congr_fun (h0 a ha1 hap) (Submodule.Quotient.mk ⟨_, hmem⟩)
    simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hFa
    rw [layerDen, Submodule.mem_comap] at hFa
    have hrange : ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) ∈
        LinearMap.range (shift K a ^ a) := hFa.2
    rw [shift_pow_self, LinearMap.range_zero, Submodule.mem_bot] at hrange
    exact hrange
  have hupper : ∀ (n : ℕ) (hn : n < a) (i : Fin a), n ≤ i.1 →
      ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n, hn⟩ 1) i = 0 := by
    intro n
    induction n with
    | zero => intro _ i _; rw [he0_zero]; rfl
    | succ n ih =>
      intro hn i hle
      have hshift_eq : shift K a (ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n + 1, hn⟩ 1)) =
          ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n, by omega⟩ 1) := by
        rw [← hcomm, hshift_single]; simp
      have h1 := congrFun hshift_eq ⟨i.1 - 1, by omega⟩
      rw [show shift K a = shift K a ^ 1 from (pow_one _).symm, shift_pow_apply] at h1
      have hlt : i.1 - 1 + 1 < a := by omega
      simp only [hlt, ↓reduceDIte] at h1
      have hidx : (⟨i.1 - 1 + 1, hlt⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      rw [h1]
      exact ih (by omega) ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
  refine ⟨fun j i hji ↦ hupper j.1 j.2 i hji, ?_⟩
  have hpow_upper : ∀ (t : ℕ) (v : Fin a → K) (i : Fin a), a ≤ i.1 + t → ((ρ ^ t) v) i = 0 := by
    intro t
    induction t with
    | zero => intro v i hi; exfalso; have := i.2; omega
    | succ t ih =>
      intro v i hi
      rw [pow_succ', Module.End.mul_apply]
      have hv : (ρ ^ t) v = ∑ j : Fin a, ((ρ ^ t) v j) •
          Pi.single (M := fun _ : Fin a ↦ K) j (1 : K) := by
        funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hv, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hji : j.1 ≤ i.1
      · rw [hupper j.1 j.2 i hji, mul_zero]
      · rw [ih v j (by omega), zero_mul]
  apply LinearMap.ext; intro v; funext i
  exact hpow_upper a v i (by omega)

private lemma isNegligible_pi_of_blocks {ι : Type*} [Finite ι] [DecidableEq ι]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    [∀ i, FiniteDimensional K (Q i)]
    {D : ∀ i, Module.End K (Q i)} {f : Module.End K (∀ i, Q i)}
    (hblock : ∀ i j, IsNegligible (D i) (D j)
      ((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i)))) :
    IsNegligible (LinearMap.piMap D) (LinearMap.piMap D) f := by
  have : Fintype ι := Fintype.ofFinite ι
  have hdecomp : f = ∑ i : ι, ∑ j : ι,
      (LinearMap.single K Q j).comp
        (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp (LinearMap.proj i)) := by
    apply LinearMap.ext; intro v; funext j
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have hinner : ∀ i : ι,
        (∑ j' : ι, LinearMap.single K Q j' (f (LinearMap.single K Q i (v i)) j') j) =
        f (LinearMap.single K Q i (v i)) j := fun i ↦ by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_eq : ∑ i : ι,
        (∑ j' : ι, (LinearMap.single K Q j') ((f ((LinearMap.single K Q i) (v i))) j') j) =
        ∑ i : ι, f (LinearMap.single K Q i (v i)) j :=
      Finset.sum_congr rfl fun i _ ↦ hinner i
    rw [hsum_eq]
    have hv : v = ∑ i : ι, LinearMap.single K Q i (v i) := by
      funext t; rw [Finset.sum_apply, Finset.sum_eq_single t]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hv, map_sum]
    rw [Finset.sum_apply]
  rw [hdecomp]
  have hsum_neg : ∀ s : Finset ι,
      IsNegligible (LinearMap.piMap D) (LinearMap.piMap D)
        (∑ i ∈ s, ∑ j : ι, (LinearMap.single K Q j).comp
          (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp
            (LinearMap.proj i))) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [isNegligible_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine isNegligible_add ?_ ih
      have hinner_neg : ∀ t : Finset ι,
          IsNegligible (LinearMap.piMap D) (LinearMap.piMap D)
            (∑ j ∈ t, (LinearMap.single K Q j).comp
              (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp
                (LinearMap.proj i))) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [isNegligible_zero]
        | insert j t hj iht =>
          rw [Finset.sum_insert hj]
          refine isNegligible_add ?_ iht
          refine isNegligible_comp_left
            (isNegligible_comp_right (hblock i j) (fun _ ↦ rfl)) (fun y ↦ ?_)
          funext r
          by_cases hr : r = j
          · subst hr; simp [LinearMap.piMap]
          · simp [LinearMap.piMap, Pi.single_eq_of_ne hr]
      exact hinner_neg Finset.univ
  exact hsum_neg Finset.univ

private lemma truncSymMapLinearEquiv_conj_sub_one {p : ℕ} {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N}
    (he : ∀ v, e (f v) = g (e v)) (n : ℕ) (w : TruncSym K p M n) :
    truncSymMapLinearEquiv p n e ((truncSymMap p n f - 1) w) =
      (truncSymMap p n g - 1) (truncSymMapLinearEquiv p n e w) := by
  apply Subtype.ext
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
    truncSymMapLinearEquiv_coe, truncSymMap_coe]
  congr 1
  rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
  congr 2
  apply LinearMap.ext; exact he

private lemma prodMap_truncSymMap_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    {f : Module.End K M} {g : Module.End K N}
    (hf : ∀ i, IsNegligible (truncSymMap p i (1 + DM) - 1) (truncSymMap p i (1 + DM) - 1)
      (truncSymMap p i f - 1))
    (hg : ∀ j, IsNegligible (truncSymMap p j (1 + DN) - 1) (truncSymMap p j (1 + DN) - 1)
      (truncSymMap p j g - 1))
    (n : ℕ) :
    IsNegligible (truncSymMap p n (1 + LinearMap.prodMap DM DN) - 1)
      (truncSymMap p n (1 + LinearMap.prodMap DM DN) - 1)
      (truncSymMap p n (LinearMap.prodMap f g) - 1) := by
  let DP : ∀ i : Fin (n + 1), Module.End K (TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) :=
    fun i ↦ tensorDiff (truncSymMap p i.1 (1 + DM) - 1) (truncSymMap p (n - i.1) (1 + DN) - 1)
  let G : ∀ i : Fin (n + 1), Module.End K (TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) :=
    fun i ↦ TensorProduct.map (truncSymMap p i.1 f) (truncSymMap p (n - i.1) g) - 1
  have hG_neg : ∀ i, IsNegligible (DP i) (DP i) (G i) := fun i ↦ by
    have hsplit : G i =
        (LinearMap.rTensor (TruncSym K p N (n - i.1)) (truncSymMap p i.1 f - 1)).comp
          (LinearMap.lTensor (TruncSym K p M i.1) (truncSymMap p (n - i.1) g)) +
        LinearMap.lTensor (TruncSym K p M i.1) (truncSymMap p (n - i.1) g - 1) := by
      apply TensorProduct.ext'; intro u v
      simp only [G, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        Module.End.one_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    rw [hsplit]
    have hcomm_g : ∀ x, LinearMap.lTensor (TruncSym K p M i.1) (truncSymMap p (n - i.1) g)
        (DP i x) = DP i (LinearMap.lTensor (TruncSym K p M i.1) (truncSymMap p (n - i.1) g) x) := by
      have hg_comm : ∀ v, truncSymMap p (n - i.1) g (truncSymMap p (n - i.1) (1 + DN) v) =
          truncSymMap p (n - i.1) (1 + DN) (truncSymMap p (n - i.1) g v) := fun v ↦ by
        have h := (hg (n - i.1)).1 v
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at h
        rw [← sub_eq_zero]
        calc truncSymMap p (n - i.1) g (truncSymMap p (n - i.1) (1 + DN) v) -
              truncSymMap p (n - i.1) (1 + DN) (truncSymMap p (n - i.1) g v)
            = (truncSymMap p (n - i.1) g (truncSymMap p (n - i.1) (1 + DN) v) -
                truncSymMap p (n - i.1) (1 + DN) v - (truncSymMap p (n - i.1) g v - v)) -
              (truncSymMap p (n - i.1) (1 + DN) (truncSymMap p (n - i.1) g v) -
                truncSymMap p (n - i.1) g v - (truncSymMap p (n - i.1) (1 + DN) v - v)) := by abel
          _ = 0 := sub_eq_zero.mpr h
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [DP, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel,
          LinearMap.lTensor_tmul, TensorProduct.map_tmul, map_sub, hg_comm]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have h1 := isNegligible_comp_right
      (isNegligible_tensor_right p (truncSymMap_one_add_sub_one_pow_prime p hDN (n - i.1)) (hf i.1))
      hcomm_g
    have h2 := isNegligible_tensor_left p (truncSymMap_one_add_sub_one_pow_prime p hDM i.1)
      (hg (n - i.1))
    exact isNegligible_add h1 h2
  have hpi : IsNegligible (LinearMap.piMap DP) (LinearMap.piMap DP) (LinearMap.piMap G) := by
    refine isNegligible_pi_of_blocks fun i j ↦ ?_
    by_cases hij : j = i
    · subst hij
      have heq : (LinearMap.proj j).comp ((LinearMap.piMap G).comp (LinearMap.single K _ j)) =
          G j := by apply LinearMap.ext; intro v; simp [LinearMap.piMap]
      rw [heq]; exact hG_neg j
    · have hzero : (LinearMap.proj j).comp ((LinearMap.piMap G).comp (LinearMap.single K _ i)) =
          0 := by apply LinearMap.ext; intro v; simp [LinearMap.piMap, Pi.single_eq_of_ne hij]
      rw [hzero]; exact isNegligible_zero _ _
  have hconj : truncSymMap p n (LinearMap.prodMap f g) - 1 =
      (truncSymProdEquiv p M N n).conj (LinearMap.piMap G) := by
    apply LinearMap.ext; intro v
    apply (truncSymProdEquiv p M N n).symm.injective
    have hv := LinearEquiv.apply_symm_apply (truncSymProdEquiv p M N n) v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    apply (truncSymProdEquiv p M N n).injective
    rw [LinearEquiv.apply_symm_apply]
    conv_lhs => rw [← hv]
    rw [LinearMap.sub_apply, Module.End.one_apply, truncSymProdEquiv_naturality, ← map_sub]
    congr 1
  rw [hconj]
  exact isNegligible_conj (truncSymProdEquiv p M N n)
    (fun w ↦ (truncSymProdEquiv_diff p DM DN n w).symm) hpi

private lemma offDiag_truncSym_block_formula (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (T : M →ₗ[K] N) (n : ℕ) (i : Fin (n + 1))
    (u : TruncSym K p M i.1) (v : TruncSym K p N (n - i.1)) :
    let φT : Module.End K (M × N) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id
    let eMM := truncSymProdEquiv p M M i.1
    truncSymMap p n φT (truncSymProdEquiv p M N n (LinearMap.single K _ i (u ⊗ₜ[K] v))) =
      ∑ k : Fin (i.1 + 1),
        truncSymProdEquiv p M N n (LinearMap.single K _ ⟨k.1, by omega⟩
          ((LinearMap.lTensor (TruncSym K p M k.1)
            ((truncSymCast (p := p) (M := N)
                (by omega : i.1 - k.1 + (n - i.1) = n - k.1)).toLinearMap.comp
              (TensorProduct.lift (truncSymMul p (i.1 - k.1) (n - i.1))))).comp
            ((TensorProduct.assoc K (TruncSym K p M k.1) (TruncSym K p N (i.1 - k.1))
                (TruncSym K p N (n - i.1))).toLinearMap.comp
              (LinearMap.rTensor (TruncSym K p N (n - i.1))
                (LinearMap.lTensor (TruncSym K p M k.1) (truncSymHom p (i.1 - k.1) T))))
            (((eMM.symm (truncSymHom p i.1 diagM u)) k) ⊗ₜ[K] v))) := by
  intro φT diagM eMM
  apply Subtype.ext
  rw [truncSymMap_coe, truncSymProdEquiv_single, map_mul, AddSubmonoidClass.coe_finsetSum]
  have h1 : TruncAlg.map (p := p) φT (TruncAlg.map (p := p) (LinearMap.inl K M N) u.1) =
      (truncSymHom p i.1 (LinearMap.prodMap LinearMap.id T)
        (truncSymHom p i.1 diagM u) : TruncAlg K p (M × N)) := by
    rw [truncSymHom_coe, truncSymHom_coe, ← AlgHom.comp_apply, ← TruncAlg.map_comp,
      ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2
    apply LinearMap.ext; intro m; exact Prod.ext rfl (by simp [φT, diagM])
  have h2 : TruncAlg.map (p := p) φT (TruncAlg.map (p := p) (LinearMap.inr K M N) v.1) =
      TruncAlg.map (p := p) (LinearMap.inr K M N) v.1 := by
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2
    apply LinearMap.ext; intro y; exact Prod.ext rfl (by simp [φT])
  rw [h1, h2]
  have hu_decomp : truncSymHom p i.1 diagM u =
      ∑ k : Fin (i.1 + 1),
        eMM (LinearMap.single K _ k (eMM.symm (truncSymHom p i.1 diagM u) k)) := by
    have hsum : eMM.symm (truncSymHom p i.1 diagM u) =
        ∑ k : Fin (i.1 + 1), LinearMap.single K _ k (eMM.symm (truncSymHom p i.1 diagM u) k) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [← eMM.apply_symm_apply (truncSymHom p i.1 diagM u), hsum, map_sum]
  conv_lhs => rw [hu_decomp, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [truncSymProdEquiv_naturality]
  have hpi : LinearMap.piMap (fun t : Fin (i.1 + 1) ↦
        TensorProduct.map (truncSymHom p t.1 (LinearMap.id : M →ₗ[K] M))
          (truncSymHom p (i.1 - t.1) T))
      (LinearMap.single K _ k (eMM.symm (truncSymHom p i.1 diagM u) k)) =
      LinearMap.single K _ k (LinearMap.lTensor (TruncSym K p M k.1) (truncSymHom p (i.1 - k.1) T)
        (eMM.symm (truncSymHom p i.1 diagM u) k)) := by
    funext j; by_cases hjk : j = k
    · subst hjk
      simp [LinearMap.piMap, LinearMap.lTensor, truncSymHom_id]
    · simp [LinearMap.piMap, Pi.single_eq_of_ne hjk]
  rw [hpi]
  set w := eMM.symm (truncSymHom p i.1 diagM u) k
  induction w using TensorProduct.inductionOn with
  | tmul u₁ u₂ =>
    simp only [LinearMap.lTensor_tmul, truncSymProdEquiv_single, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, LinearEquiv.coe_coe,
      TensorProduct.lift.tmul, truncSymCast_coe, truncSymMul_coe, truncSymHom_coe]
    rw [mul_assoc, ← map_mul]
  | add a b ha hb =>
    simp only [map_add, TensorProduct.add_tmul, Submodule.coe_add, add_mul, ha, hb]

private lemma offDiag_truncSym_coprod_top (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (m : ℕ) (u : TruncSym K p M m) :
    let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id
    let eMM := truncSymProdEquiv p M M m
    eMM.symm (truncSymHom p m diagM u) ⟨m, Nat.lt_succ_self m⟩ =
      u ⊗ₜ[K] (⟨1, by rw [Nat.sub_self]; exact TruncSym.one_mem⟩ : TruncSym K p M (m - m)) := by
  intro diagM eMM
  have h1 : truncSymHom p m (LinearMap.fst K M M) (truncSymHom p m diagM u) = u := by
    rw [← LinearMap.comp_apply, ← truncSymHom_comp]
    have hcomp : (LinearMap.fst K M M).comp diagM = LinearMap.id := by
      apply LinearMap.ext; intro x; rfl
    rw [hcomp, truncSymHom_id]; rfl
  have hsum : truncSymHom p m diagM u =
      ∑ k : Fin (m + 1), eMM (LinearMap.single K _ k (eMM.symm (truncSymHom p m diagM u) k)) := by
    have hs : eMM.symm (truncSymHom p m diagM u) =
        ∑ k : Fin (m + 1), LinearMap.single K _ k (eMM.symm (truncSymHom p m diagM u) k) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [← eMM.apply_symm_apply (truncSymHom p m diagM u), hs, map_sum]
  have hkill : ∀ k : Fin (m + 1), k.1 < m →
      truncSymHom p m (LinearMap.fst K M M)
        (eMM (LinearMap.single K _ k (eMM.symm (truncSymHom p m diagM u) k))) = 0 := by
    intro k hk
    induction (eMM.symm (truncSymHom p m diagM u) k) using TensorProduct.inductionOn with
    | tmul u₁ u₂ =>
      apply Subtype.ext
      rw [truncSymHom_coe, truncSymProdEquiv_single, map_mul, ZeroMemClass.coe_zero]
      have hzero : TruncAlg.map (p := p) (LinearMap.fst K M M)
          (TruncAlg.map (p := p) (LinearMap.inr K M M) u₂.1) = 0 := by
        rw [← AlgHom.comp_apply, ← TruncAlg.map_comp]
        have hcomp : (LinearMap.fst K M M).comp (LinearMap.inr K M M) = 0 := by
          apply LinearMap.ext; intro _; rfl
        rw [hcomp]
        have hu2 : ∀ {d : ℕ} {z : TruncAlg K p M},
            z ∈ TruncSym K p M d → 1 ≤ d → TruncAlg.map (p := p) (0 : M →ₗ[K] M) z = 0 := by
          intro d z hz
          induction hz using Submodule.pow_induction_on_left' with
          | algebraMap r => intro hd; exfalso; omega
          | add _ _ _ _ _ ih1 ih2 => intro hd; rw [map_add, ih1 hd, ih2 hd, add_zero]
          | mem_mul _ hm _ _ _ _ =>
            intro _
            obtain ⟨w, rfl⟩ := hm
            rw [map_mul, TruncAlg.map_ι, LinearMap.zero_apply, map_zero, zero_mul]
        exact hu2 u₂.2 (by omega)
      rw [hzero, mul_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
  have htop_pair : ∀ t : TruncSym K p M m ⊗[K] TruncSym K p M (m - m),
      ∃ w : TruncSym K p M m,
        t = w ⊗ₜ[K]
          (⟨1, by rw [Nat.sub_self]; exact TruncSym.one_mem⟩ : TruncSym K p M (m - m)) := by
    intro t
    have h0 : ∀ y : TruncSym K p M (m - m),
        ∃ c : K, y = c • ⟨1, by rw [Nat.sub_self]; exact TruncSym.one_mem⟩ := fun y ↦ by
      have hsub : m - m = 0 := Nat.sub_self m
      let y0 : TruncSym K p M 0 := truncSymCast hsub y
      let c := truncSymZeroEquiv p M y0
      refine ⟨c, Subtype.ext ?_⟩
      have hy0 : y0 = c • ⟨1, TruncSym.one_mem⟩ := by
        have hsymm : (truncSymZeroEquiv p M).symm c = c • ⟨1, TruncSym.one_mem⟩ := rfl
        rw [← hsymm]; exact (LinearEquiv.symm_apply_apply (truncSymZeroEquiv p M) y0).symm
      have := congrArg Subtype.val hy0
      simpa [y0] using this
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨c, rfl⟩ := h0 b
      exact ⟨c • a, (TensorProduct.smul_tmul c a _).symm⟩
    | add x y hx hy =>
      obtain ⟨wx, rfl⟩ := hx; obtain ⟨wy, rfl⟩ := hy
      exact ⟨wx + wy, (TensorProduct.add_tmul wx wy _).symm⟩
  obtain ⟨w, hw⟩ := htop_pair (eMM.symm (truncSymHom p m diagM u) ⟨m, Nat.lt_succ_self m⟩)
  rw [hsum, map_sum, Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩] at h1
  · rw [hw] at h1 ⊢
    have htop_eval : truncSymHom p m (LinearMap.fst K M M)
        (eMM (LinearMap.single K _ ⟨m, Nat.lt_succ_self m⟩
          (w ⊗ₜ[K] ⟨1, by rw [Nat.sub_self]; exact TruncSym.one_mem⟩))) = w := by
      apply Subtype.ext
      rw [truncSymHom_coe, truncSymProdEquiv_single, map_mul, map_one, map_one, mul_one,
        ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      have hcomp : (LinearMap.fst K M M).comp (LinearMap.inl K M M) = LinearMap.id := by
        apply LinearMap.ext; intro _; rfl
      rw [hcomp, TruncAlg.map_id, AlgHom.id_apply]
    rw [htop_eval] at h1
    rw [h1]
  · intro k _ hk
    exact hkill k (by have := k.2; have : k.1 ≠ m := fun h ↦ hk (Fin.ext h); omega)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma offDiag_truncSym_upper_block_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (T : M →ₗ[K] N) (n : ℕ) (i j : Fin (n + 1)) (hij_le : i.1 ≤ j.1) :
    let φT : Module.End K (M × N) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let G : Module.End K (∀ t : Fin (n + 1), TruncSym K p M t.1 ⊗[K] TruncSym K p N (n - t.1)) :=
      (truncSymProdEquiv p M N n).symm.toLinearMap.comp
        ((truncSymMap p n φT - 1).comp (truncSymProdEquiv p M N n).toLinearMap)
    (LinearMap.proj j).comp (G.comp (LinearMap.single K _ i)) = 0 := by
  intro φT G
  apply TensorProduct.ext'; intro u v
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, G, LinearEquiv.coe_coe,
    LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.symm_apply_apply,
    LinearMap.zero_apply]
  rw [offDiag_truncSym_block_formula p T n i u v, map_sum, Finset.sum_apply]
  by_cases hij : j = i
  · subst hij
    rw [Finset.sum_eq_single ⟨j.1, Nat.lt_succ_self j.1⟩]
    · simp only [LinearEquiv.symm_apply_apply, LinearMap.single_apply, Pi.single_eq_same,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
      rw [offDiag_truncSym_coprod_top p j.1 u]
      simp only [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.lift.tmul]
      have h1 : truncSymCast (by omega : j.1 - j.1 + (n - j.1) = n - j.1)
          (truncSymMul p (j.1 - j.1) (n - j.1)
            (truncSymHom p (j.1 - j.1) T
              ⟨1, by rw [Nat.sub_self]; exact TruncSym.one_mem⟩) v) = v := by
        apply Subtype.ext
        rw [truncSymCast_coe, truncSymMul_coe, truncSymHom_coe, map_one, one_mul]
      rw [h1, sub_self]
    · intro k _ hk
      rw [LinearEquiv.symm_apply_apply]
      have hne : j ≠ (⟨k.1, by omega⟩ : Fin (n + 1)) := fun h ↦
        hk (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [LinearMap.single_apply, Pi.single_eq_of_ne hij, sub_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearEquiv.symm_apply_apply]
    have hne' : j ≠ (⟨k.1, by omega⟩ : Fin (n + 1)) := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; have := k.2; omega
    simp [Pi.single_eq_of_ne hne']

private lemma offDiag_truncSym_left_comm {p : ℕ} {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {a b c d : ℕ} (h : b + c = d) (DM : Module.End K M) (DN : Module.End K N) :
    let leftMap :
        (TruncSym K p M a ⊗[K] TruncSym K p N b) ⊗[K] TruncSym K p N c →ₗ[K]
          TruncSym K p M a ⊗[K] TruncSym K p N d :=
      (LinearMap.lTensor (TruncSym K p M a)
        ((truncSymCast (p := p) (M := N) h).toLinearMap.comp
          (TensorProduct.lift (truncSymMul p b c)))).comp
        (TensorProduct.assoc K (TruncSym K p M a) (TruncSym K p N b)
          (TruncSym K p N c)).toLinearMap
    ∀ x, leftMap (tensorDiff (tensorDiff (truncSymMap p a (1 + DM) - 1)
          (truncSymMap p b (1 + DN) - 1))
        (truncSymMap p c (1 + DN) - 1) x) =
      tensorDiff (truncSymMap p a (1 + DM) - 1) (truncSymMap p d (1 + DN) - 1) (leftMap x) := by
  intro leftMap x
  have hcast_mul : ∀ (u₂ : TruncSym K p N b) (v : TruncSym K p N c),
      truncSymCast h (truncSymMul p b c (truncSymMap p b (1 + DN) u₂)
          (truncSymMap p c (1 + DN) v)) =
        truncSymMap p d (1 + DN) (truncSymCast h (truncSymMul p b c u₂ v)) := fun u₂ v ↦ by
    apply Subtype.ext
    simp only [truncSymCast_coe, truncSymMul_coe, truncSymMap_coe, map_mul]
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    induction u using TensorProduct.inductionOn with
    | tmul u₁ u₂ =>
      simp only [leftMap, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel,
        LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
        map_sub, hcast_mul]
    | add a' b' ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha, hb]
  | add a' b' ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

private lemma offDiag_truncSym_coprod_comm (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (DM : Module.End K M) (m : ℕ) (k : Fin (m + 1)) (u : TruncSym K p M m) :
    let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id
    let eMM := truncSymProdEquiv p M M m
    let coprod := (LinearMap.proj (R := K) k).comp
      (eMM.symm.toLinearMap.comp (truncSymHom p m diagM))
    coprod ((truncSymMap p m (1 + DM) - 1) u) =
      tensorDiff (truncSymMap p k.1 (1 + DM) - 1)
        (truncSymMap p (m - k.1) (1 + DM) - 1) (coprod u) := by
  intro diagM eMM coprod
  have hdiag_comm : diagM.comp (1 + DM) = (LinearMap.prodMap (1 + DM) (1 + DM)).comp diagM := by
    apply LinearMap.ext; intro x; ext <;> simp [diagM]
  have hnat : truncSymHom p m diagM (truncSymMap p m (1 + DM) u) =
      truncSymMap p m (LinearMap.prodMap (1 + DM) (1 + DM)) (truncSymHom p m diagM u) := by
    have h := LinearMap.congr_fun (by
      change (truncSymHom p m diagM).comp (truncSymHom p m (1 + DM)) =
        (truncSymHom p m (LinearMap.prodMap (1 + DM) (1 + DM))).comp (truncSymHom p m diagM)
      rw [← truncSymHom_comp, ← truncSymHom_comp, hdiag_comm]) u
    exact h
  have h1 := truncSymProdEquiv_diff p DM DM m (eMM.symm (truncSymHom p m diagM u))
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 : (1 + LinearMap.prodMap DM DM : Module.End K (M × M)) =
      LinearMap.prodMap (1 + DM) (1 + DM) := by
    apply LinearMap.ext; rintro ⟨_, _⟩; simp
  rw [h2] at h1
  have h3 : eMM.symm (truncSymHom p m diagM ((truncSymMap p m (1 + DM) - 1) u)) =
      LinearMap.piMap (fun t : Fin (m + 1) ↦
        tensorDiff (truncSymMap p t.1 (1 + DM) - 1) (truncSymMap p (m - t.1) (1 + DM) - 1))
        (eMM.symm (truncSymHom p m diagM u)) := by
    apply eMM.injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      hnat, ← h1]
    simp
  exact congrFun h3 k

private lemma offDiag_truncSymMap_sub_one_isNegligible {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hMap : TruncSymSingleBlockMap K p)
    {N : Type u} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {DN : Module.End K N} (hDN : DN ^ p = 0)
    {T : (Fin a → K) →ₗ[K] N} (hT : IsInRad p (shift K a) DN T) (n : ℕ) :
    let φT : Module.End K ((Fin a → K) × N) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    IsNegligible (truncSymMap p n (1 + LinearMap.prodMap (shift K a) DN) - 1)
      (truncSymMap p n (1 + LinearMap.prodMap (shift K a) DN) - 1)
      (truncSymMap p n φT - 1) := by
  intro φT
  let DX : Module.End K (Fin a → K) := shift K a
  have hDX : DX ^ p = 0 := by
    dsimp [DX]; rw [show p = a + (p - a) by omega, pow_add, shift_pow_self, zero_mul]
  have hDX_t : ∀ i, (truncSymMap p i (1 + DX) - 1) ^ p = 0 :=
    truncSymMap_one_add_sub_one_pow_prime p hDX
  have hDN_t : ∀ j, (truncSymMap p j (1 + DN) - 1) ^ p = 0 :=
    truncSymMap_one_add_sub_one_pow_prime p hDN
  let diagX : (Fin a → K) →ₗ[K] (Fin a → K) × (Fin a → K) :=
    LinearMap.prod LinearMap.id LinearMap.id
  let DP := fun i : Fin (n + 1) ↦
    tensorDiff (truncSymMap p i.1 (1 + DX) - 1) (truncSymMap p (n - i.1) (1 + DN) - 1)
  let G : Module.End K (∀ i : Fin (n + 1),
      TruncSym K p (Fin a → K) i.1 ⊗[K] TruncSym K p N (n - i.1)) :=
    (truncSymProdEquiv p (Fin a → K) N n).symm.toLinearMap.comp
      ((truncSymMap p n φT - 1).comp (truncSymProdEquiv p (Fin a → K) N n).toLinearMap)
  suffices hG : IsNegligible (LinearMap.piMap DP) (LinearMap.piMap DP) G by
    have hconj : truncSymMap p n φT - 1 = (truncSymProdEquiv p (Fin a → K) N n).conj G := by
      apply LinearMap.ext; intro v
      simp [G, LinearEquiv.conj_apply]
    rw [hconj]
    exact isNegligible_conj (truncSymProdEquiv p (Fin a → K) N n)
      (fun w ↦ (truncSymProdEquiv_diff p DX DN n w).symm) hG
  refine isNegligible_pi_of_blocks fun i j ↦ ?_
  let eXX := truncSymProdEquiv (K := K) p (Fin a → K) (Fin a → K) i.1
  let coprod (k : Fin (i.1 + 1)) :
      TruncSym K p (Fin a → K) i.1 →ₗ[K]
        TruncSym K p (Fin a → K) k.1 ⊗[K] TruncSym K p (Fin a → K) (i.1 - k.1) :=
    (LinearMap.proj k).comp (eXX.symm.toLinearMap.comp (truncSymHom p i.1 diagX))
  have hcoprod_comm : ∀ (k : Fin (i.1 + 1)) (u : TruncSym K p (Fin a → K) i.1),
      coprod k ((truncSymMap p i.1 (1 + DX) - 1) u) =
        tensorDiff (truncSymMap p k.1 (1 + DX) - 1) (truncSymMap p (i.1 - k.1) (1 + DX) - 1)
          (coprod k u) :=
    fun k u ↦ offDiag_truncSym_coprod_comm p DX i.1 k u
  by_cases hji : j.1 < i.1
  · let kFin : Fin (i.1 + 1) := ⟨j.1, by omega⟩
    let blk : (TruncSym K p (Fin a → K) i.1 ⊗[K] TruncSym K p N (n - i.1)) →ₗ[K]
        (TruncSym K p (Fin a → K) j.1 ⊗[K] TruncSym K p N (n - j.1)) :=
      (LinearMap.lTensor (TruncSym K p (Fin a → K) j.1)
        ((truncSymCast (p := p) (M := N)
            (by omega : i.1 - j.1 + (n - i.1) = n - j.1)).toLinearMap.comp
          (TensorProduct.lift (truncSymMul p (i.1 - j.1) (n - i.1))))).comp
      ((TensorProduct.assoc K (TruncSym K p (Fin a → K) j.1) (TruncSym K p N (i.1 - j.1))
          (TruncSym K p N (n - i.1))).toLinearMap.comp
        ((LinearMap.rTensor (TruncSym K p N (n - i.1))
          (LinearMap.lTensor (TruncSym K p (Fin a → K) j.1) (truncSymHom p (i.1 - j.1) T))).comp
        (LinearMap.rTensor (TruncSym K p N (n - i.1)) (coprod kFin))))
    have hblk_eq : (LinearMap.proj j).comp (G.comp (LinearMap.single K _ i)) = blk := by
      apply TensorProduct.ext'; intro u v
      have hne : j ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, G, LinearEquiv.coe_coe,
        LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.symm_apply_apply,
        LinearMap.single_apply, Pi.single_eq_of_ne hne, sub_zero]
      change (truncSymProdEquiv p (Fin a → K) N n).symm
          (truncSymMap p n φT (truncSymProdEquiv p (Fin a → K) N n
            (LinearMap.single K _ i (u ⊗ₜ[K] v)))) j =
        blk (u ⊗ₜ[K] v)
      rw [offDiag_truncSym_block_formula p T n i u v, map_sum, Finset.sum_apply,
        Finset.sum_eq_single kFin]
      · simp [blk, kFin, coprod, eXX, diagX]
      · intro k _ hk
        rw [LinearEquiv.symm_apply_apply]
        have hne' : j ≠ (⟨k.1, by omega⟩ : Fin (n + 1)) := fun h ↦
          hk (Fin.ext (by have := congrArg Fin.val h; dsimp [kFin] at this ⊢; omega))
        simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hblk_eq]
    have hT_neg : IsNegligible (truncSymMap p (i.1 - j.1) (1 + DX) - 1)
        (truncSymMap p (i.1 - j.1) (1 + DN) - 1) (truncSymHom p (i.1 - j.1) T) :=
      hMap ha1 hap hDN hT (by omega)
    have hmid_neg : IsNegligible
        (tensorDiff (tensorDiff (truncSymMap p j.1 (1 + DX) - 1)
          (truncSymMap p (i.1 - j.1) (1 + DX) - 1)) (truncSymMap p (n - i.1) (1 + DN) - 1))
        (tensorDiff (tensorDiff (truncSymMap p j.1 (1 + DX) - 1)
          (truncSymMap p (i.1 - j.1) (1 + DN) - 1)) (truncSymMap p (n - i.1) (1 + DN) - 1))
        (LinearMap.rTensor (TruncSym K p N (n - i.1))
          (LinearMap.lTensor (TruncSym K p (Fin a → K) j.1) (truncSymHom p (i.1 - j.1) T))) :=
      isNegligible_tensor_right p (hDN_t (n - i.1))
        (isNegligible_tensor_left p (hDX_t j.1) hT_neg)
    have hright_comm : ∀ x, LinearMap.rTensor (TruncSym K p N (n - i.1)) (coprod kFin) (DP i x) =
        tensorDiff (tensorDiff (truncSymMap p j.1 (1 + DX) - 1)
          (truncSymMap p (i.1 - j.1) (1 + DX) - 1)) (truncSymMap p (n - i.1) (1 + DN) - 1)
          (LinearMap.rTensor (TruncSym K p N (n - i.1)) (coprod kFin) x) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul u v =>
        have hact : coprod kFin (truncSymMap p i.1 (1 + DX) u) =
            TensorProduct.map (truncSymMap p j.1 (1 + DX)) (truncSymMap p (i.1 - j.1) (1 + DX))
              (coprod kFin u) := by
          have hc := hcoprod_comm kFin u
          simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, tensorDiff,
            add_sub_cancel] at hc
          exact sub_left_inj.mp hc
        simp only [DP, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel,
          LinearMap.rTensor_tmul, TensorProduct.map_tmul, map_sub, hact]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    let leftMap :
        (TruncSym K p (Fin a → K) j.1 ⊗[K] TruncSym K p N (i.1 - j.1)) ⊗[K]
          TruncSym K p N (n - i.1) →ₗ[K]
          TruncSym K p (Fin a → K) j.1 ⊗[K] TruncSym K p N (n - j.1) :=
      (LinearMap.lTensor (TruncSym K p (Fin a → K) j.1)
        ((truncSymCast (p := p) (M := N)
            (by omega : i.1 - j.1 + (n - i.1) = n - j.1)).toLinearMap.comp
          (TensorProduct.lift (truncSymMul p (i.1 - j.1) (n - i.1))))).comp
        (TensorProduct.assoc K (TruncSym K p (Fin a → K) j.1) (TruncSym K p N (i.1 - j.1))
          (TruncSym K p N (n - i.1))).toLinearMap
    have hleft_comm := offDiag_truncSym_left_comm (p := p) (a := j.1)
      (by omega : i.1 - j.1 + (n - i.1) = n - j.1) DX DN
    have hcomp1 : blk = leftMap.comp
        ((LinearMap.rTensor (TruncSym K p N (n - i.1))
          (LinearMap.lTensor (TruncSym K p (Fin a → K) j.1) (truncSymHom p (i.1 - j.1) T))).comp
        (LinearMap.rTensor (TruncSym K p N (n - i.1)) (coprod kFin))) := by
      simp [blk, leftMap, LinearMap.comp_assoc]
    rw [hcomp1]
    exact isNegligible_comp_left
      (isNegligible_comp_right hmid_neg hright_comm) hleft_comm
  · rw [offDiag_truncSym_upper_block_zero p T n i j (by omega)]
    exact isNegligible_zero _ _

private lemma mul_truncSymMap_sub_one_isNegligible {p : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M]
    {D f g : Module.End K M} {n : ℕ}
    (hf : IsNegligible (truncSymMap p n (1 + D) - 1) (truncSymMap p n (1 + D) - 1)
      (truncSymMap p n f - 1))
    (hg : IsNegligible (truncSymMap p n (1 + D) - 1) (truncSymMap p n (1 + D) - 1)
      (truncSymMap p n g - 1)) :
    IsNegligible (truncSymMap p n (1 + D) - 1) (truncSymMap p n (1 + D) - 1)
      (truncSymMap p n (f * g) - 1) := by
  have hsplit : truncSymMap p n (f * g) - 1 =
      (truncSymMap p n f).comp (truncSymMap p n g - 1) + (truncSymMap p n f - 1) := by
    apply LinearMap.ext; intro x
    rw [truncSymMap_mul]; simp
  rw [hsplit]
  have hf_comm : ∀ x, truncSymMap p n f ((truncSymMap p n (1 + D) - 1) x) =
      (truncSymMap p n (1 + D) - 1) (truncSymMap p n f x) := fun x ↦ by
    have h := hf.1 x
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at h ⊢
    rw [← sub_eq_zero]
    calc truncSymMap p n f (truncSymMap p n (1 + D) x) - truncSymMap p n f x -
          (truncSymMap p n (1 + D) (truncSymMap p n f x) - truncSymMap p n f x)
        = truncSymMap p n f (truncSymMap p n (1 + D) x) - truncSymMap p n (1 + D) x -
          (truncSymMap p n f x - x) -
          (truncSymMap p n (1 + D) (truncSymMap p n f x) - truncSymMap p n f x -
            (truncSymMap p n (1 + D) x - x)) := by abel
      _ = 0 := sub_eq_zero.mpr h
  exact isNegligible_add (isNegligible_comp_left hg hf_comm) hf

private abbrev THeadBlock (K : Type*) [Field K] {k : ℕ} (a : Fin (k + 1) → ℕ) :=
  Fin (a 0) → K

private abbrev TTailBlocks (K : Type*) [Field K] {k : ℕ} (a : Fin (k + 1) → ℕ) :=
  ∀ j : Fin k, Fin (a j.succ) → K

private lemma rightShear_truncSymMap_sub_one_isNegligible {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hMap : TruncSymSingleBlockMap K p)
    {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ p)
    (U_R : TTailBlocks K a →ₗ[K] THeadBlock K a)
    (hUR_rad : IsInRad p (LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ))
      (shift K (a 0)) U_R) (n : ℕ) :
    let DX : Module.End K (THeadBlock K a) := shift K (a 0)
    let DY : Module.End K (TTailBlocks K a) := LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ)
    let D1XY : Module.End K (THeadBlock K a × TTailBlocks K a) := 1 + LinearMap.prodMap DX DY
    let fR : Module.End K (THeadBlock K a × TTailBlocks K a) :=
      { toFun := fun xy ↦ (xy.1 + U_R xy.2, xy.2)
        map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl
        map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl }
    IsNegligible (truncSymMap p n D1XY - 1) (truncSymMap p n D1XY - 1)
      (truncSymMap p n fR - 1) := by
  intro DX DY D1XY fR
  have hDX_p : DX ^ p = 0 := by
    dsimp [DX]
    rw [show p = a 0 + (p - a 0) by have := (ha 0).2; omega, pow_add, shift_pow_self, zero_mul]
  let mkR (U : TTailBlocks K a →ₗ[K] THeadBlock K a) :
      Module.End K (THeadBlock K a × TTailBlocks K a) :=
    { toFun := fun xy ↦ (xy.1 + U xy.2, xy.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl }
  have hmkR_add : ∀ U₁ U₂, mkR (U₁ + U₂) = mkR U₁ * mkR U₂ := fun U₁ U₂ ↦ by
    apply LinearMap.ext; rintro ⟨x, y⟩; exact Prod.ext (by simp [mkR]; abel) rfl
  have hmkR_zero : mkR 0 = 1 := by
    apply LinearMap.ext; rintro ⟨x, y⟩; exact Prod.ext (by simp [mkR]) rfl
  have hUR_sum : U_R = ∑ t : Fin k,
      (U_R.comp (LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t)).comp
        (LinearMap.proj t) := by
    apply LinearMap.ext; intro y
    have hy : y = ∑ t : Fin k,
        LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t (y t) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hy, map_sum]
    rw [LinearMap.sum_apply]; rfl
  have hsingle_neg : ∀ t : Fin k,
      IsNegligible (truncSymMap p n D1XY - 1) (truncSymMap p n D1XY - 1)
        (truncSymMap p n (mkR ((U_R.comp (LinearMap.single K _ t)).comp
          (LinearMap.proj t))) - 1) := by
    intro t
    let Y' := ∀ s : {s : Fin k // s ≠ t}, Fin (a s.1.succ) → K
    let DY' : Module.End K Y' := LinearMap.piMap fun s ↦ shift K (a s.1.succ)
    let eIso : (THeadBlock K a × TTailBlocks K a) ≃ₗ[K]
        (Fin (a t.succ) → K) × (THeadBlock K a × Y') :=
      { toFun := fun ⟨x, y⟩ ↦ (y t, (x, fun s ↦ y s.1))
        invFun := fun ⟨yt, ⟨x, y'⟩⟩ ↦
          (x, fun j ↦ if h : j = t then h ▸ yt else y' ⟨j, h⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨x, y⟩ ↦ by
          refine Prod.ext rfl (funext fun j ↦ ?_)
          dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨yt, ⟨x, y'⟩⟩ ↦
          Prod.ext (by simp) (Prod.ext rfl (funext fun s ↦ by simp [s.2])) }
    have heIso_D : ∀ z, eIso (LinearMap.prodMap DX DY z) =
        LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY') (eIso z) := by
      rintro ⟨x, y⟩; rfl
    have hDY'_p : (LinearMap.prodMap DX DY') ^ p = 0 := by
      have h1 : ∀ m, (LinearMap.prodMap DX DY') ^ m = LinearMap.prodMap (DX ^ m) (DY' ^ m) := by
        intro m; induction m with
        | zero => ext ⟨_, _⟩ <;> rfl
        | succ m ihm => rw [pow_succ', pow_succ', pow_succ', ihm]; ext ⟨_, _⟩ <;> rfl
      rw [h1, hDX_p]
      have h2 : DY' ^ p = 0 := by
        have hpow : ∀ m (v : Y') (s : {s : Fin k // s ≠ t}),
            (DY' ^ m) v s = (shift K (a s.1.succ) ^ m) (v s) := by
          intro m; induction m with
          | zero => intro v s; rfl
          | succ m ihm =>
            intro v s; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
              ← ihm]; rfl
        apply LinearMap.ext; intro v; funext s
        rw [hpow, show p = a s.1.succ + (p - a s.1.succ) by have := (ha s.1.succ).2; omega,
          pow_add, shift_pow_self, zero_mul]
        rfl
      rw [h2]; ext ⟨_, _⟩ <;> rfl
    let Tt : (Fin (a t.succ) → K) →ₗ[K] (THeadBlock K a × Y') :=
      (LinearMap.inl K (THeadBlock K a) Y').comp
        (U_R.comp (LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t))
    have hTt_rad : IsInRad p (shift K (a t.succ)) (LinearMap.prodMap DX DY') Tt :=
      isInRad_comp_left (fun _ ↦ Prod.ext rfl (by simp))
        (isInRad_comp_right (fun z ↦ by
          funext j; by_cases hj : j = t
          · subst hj; simp [LinearMap.piMap]
          · simp [LinearMap.piMap, Pi.single_eq_of_ne hj]) hUR_rad)
    let φt : Module.End K ((Fin (a t.succ) → K) × (THeadBlock K a × Y')) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + Tt xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let D_iso := 1 + LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY')
    have hneg_iso : IsNegligible
        (truncSymMap p n D_iso - 1) (truncSymMap p n D_iso - 1)
        (truncSymMap p n φt - 1) :=
      offDiag_truncSymMap_sub_one_isNegligible p hMap (ha t.succ).1 (ha t.succ).2 hDY'_p hTt_rad n
    have hconj_eq : truncSymMap p n (mkR ((U_R.comp
          (LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t)).comp
        (LinearMap.proj t))) - 1 =
        (truncSymMapLinearEquiv p n eIso).symm.conj (truncSymMap p n φt - 1) := by
      apply LinearMap.ext; intro w
      apply (truncSymMapLinearEquiv p n eIso).injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact truncSymMapLinearEquiv_conj_sub_one eIso (fun ⟨x, y⟩ ↦
        Prod.ext rfl (Prod.ext (by simp [eIso, mkR, φt, Tt]) (by simp [eIso, mkR, φt, Tt]))) n w
    rw [hconj_eq]
    refine isNegligible_conj (truncSymMapLinearEquiv p n eIso).symm (fun w ↦ ?_) hneg_iso
    apply (truncSymMapLinearEquiv p n eIso).injective
    rw [LinearEquiv.apply_symm_apply,
      truncSymMapLinearEquiv_conj_sub_one (f := D1XY)
        (g := 1 + LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY')) eIso
        (fun z ↦ by
          simp only [LinearMap.add_apply, Module.End.one_apply, map_add, heIso_D, D1XY]) n,
      LinearEquiv.apply_symm_apply]
  have hfold : ∀ s : Finset (Fin k),
      IsNegligible (truncSymMap p n D1XY - 1) (truncSymMap p n D1XY - 1)
        (truncSymMap p n (mkR (∑ t ∈ s, (U_R.comp (LinearMap.single K _ t)).comp
          (LinearMap.proj t))) - 1) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, hmkR_zero, truncSymMap_one, sub_self]
      exact isNegligible_zero _ _
    | insert t s ht ihs =>
      rw [Finset.sum_insert ht, hmkR_add]
      exact mul_truncSymMap_sub_one_isNegligible (hsingle_neg t) ihs
  have hfin := hfold Finset.univ
  rw [← hUR_sum] at hfin
  exact hfin

private lemma piMap_rad_truncSymMap_sub_one_isNegligible {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p) :
    ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i ∧ a i ≤ p) →
      ∀ (ρ : Module.End K (∀ i : Fin k, Fin (a i) → K)),
        IsInRad p (LinearMap.piMap fun i ↦ shift K (a i))
          (LinearMap.piMap fun i ↦ shift K (a i)) ρ →
        ∀ n : ℕ,
          IsNegligible
            (truncSymMap p n (1 + LinearMap.piMap fun i ↦ shift K (a i)) - 1)
            (truncSymMap p n (1 + LinearMap.piMap fun i ↦ shift K (a i)) - 1)
            (truncSymMap p n (1 + ρ) - 1) := by
  intro k
  induction k with
  | zero =>
    intro a _ ρ _ n
    have _ : Subsingleton (∀ i : Fin 0, Fin (a i) → K) := inferInstance
    have h0 : 1 + ρ = (1 : Module.End K (∀ i : Fin 0, Fin (a i) → K)) := by
      apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
    rw [h0, truncSymMap_one, sub_self]
    exact isNegligible_zero _ _
  | succ k ih =>
    intro a ha ρ hρ n
    let DX : Module.End K (THeadBlock K a) := shift K (a 0)
    let DY : Module.End K (TTailBlocks K a) := LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ)
    let D := LinearMap.piMap fun i : Fin (k + 1) ↦ shift K (a i)
    have hDX_p : DX ^ p = 0 := by
      dsimp [DX]
      rw [show p = a 0 + (p - a 0) by have := (ha 0).2; omega, pow_add, shift_pow_self, zero_mul]
    have hDY_p : DY ^ p = 0 := by
      have hpow : ∀ t (v : TTailBlocks K a) (j : Fin k),
          (DY ^ t) v j = (shift K (a j.succ) ^ t) (v j) := by
        intro t; induction t with
        | zero => intro v j; rfl
        | succ t iht =>
          intro v j; rw [pow_succ', pow_succ', Module.End.mul_apply,
            Module.End.mul_apply, ← iht]; rfl
      apply LinearMap.ext; intro v; funext j
      rw [hpow, show p = a j.succ + (p - a j.succ) by have := (ha j.succ).2; omega,
        pow_add, shift_pow_self, zero_mul]
      rfl
    let eSplit : (∀ i : Fin (k + 1), Fin (a i) → K) ≃ₗ[K] (THeadBlock K a × TTailBlocks K a) :=
      { toFun := fun v ↦ (v 0, fun j ↦ v j.succ)
        invFun := fun xy ↦ Fin.cons xy.1 xy.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heSplit_D : ∀ v, eSplit (D v) = LinearMap.prodMap DX DY (eSplit v) := fun _ ↦ rfl
    have heSplit_D_symm : ∀ z, eSplit.symm (LinearMap.prodMap DX DY z) = D (eSplit.symm z) :=
      fun z ↦ eSplit.injective (by rw [eSplit.apply_symm_apply, heSplit_D, eSplit.apply_symm_apply])
    let ρ' : Module.End K (THeadBlock K a × TTailBlocks K a) := eSplit.conj ρ
    have hρ'_rad : IsInRad p (LinearMap.prodMap DX DY) (LinearMap.prodMap DX DY) ρ' :=
      isInRad_comp_right heSplit_D_symm (isInRad_comp_left heSplit_D hρ)
    let r₀₀ : Module.End K (THeadBlock K a) :=
      (LinearMap.fst K (THeadBlock K a) (TTailBlocks K a)).comp
        (ρ'.comp (LinearMap.inl K (THeadBlock K a) (TTailBlocks K a)))
    let B : TTailBlocks K a →ₗ[K] THeadBlock K a :=
      (LinearMap.fst K (THeadBlock K a) (TTailBlocks K a)).comp
        (ρ'.comp (LinearMap.inr K (THeadBlock K a) (TTailBlocks K a)))
    let C : THeadBlock K a →ₗ[K] TTailBlocks K a :=
      (LinearMap.snd K (THeadBlock K a) (TTailBlocks K a)).comp
        (ρ'.comp (LinearMap.inl K (THeadBlock K a) (TTailBlocks K a)))
    let r₁₁ : Module.End K (TTailBlocks K a) :=
      (LinearMap.snd K (THeadBlock K a) (TTailBlocks K a)).comp
        (ρ'.comp (LinearMap.inr K (THeadBlock K a) (TTailBlocks K a)))
    have hr₀₀ : IsInRad p DX DX r₀₀ :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hB : IsInRad p DY DX B :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hC : IsInRad p DX DY C :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hr₁₁ : IsInRad p DY DY r₁₁ :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hr₀₀_nilp : r₀₀ ^ (a 0) = 0 := (rad_jordanBlock_strictUpper p (ha 0).1 (ha 0).2 hr₀₀).2
    let A : Module.End K (THeadBlock K a) := 1 + r₀₀
    let Ainv : Module.End K (THeadBlock K a) := ∑ t ∈ Finset.range (a 0), (-r₀₀) ^ t
    have hA_inv_left : Ainv * A = 1 := by
      have hgeom := geom_sum_mul (-r₀₀) (a 0)
      have hneg_pow : (-r₀₀) ^ (a 0) = 0 := by rw [neg_pow, hr₀₀_nilp, mul_zero]
      rw [hneg_pow, zero_sub] at hgeom
      have h2 : Ainv * (1 + r₀₀) = -(Ainv * (-r₀₀ - 1)) := by rw [← mul_neg]; congr 1; abel
      rw [h2, hgeom, neg_neg]
    have hA_inv_right : A * Ainv = 1 := by
      have hgeom := mul_geom_sum (-r₀₀) (a 0)
      have hneg_pow : (-r₀₀) ^ (a 0) = 0 := by rw [neg_pow, hr₀₀_nilp, mul_zero]
      rw [hneg_pow, zero_sub] at hgeom
      have h2 : (1 + r₀₀) * Ainv = -((-r₀₀ - 1) * Ainv) := by rw [← neg_mul]; congr 1; abel
      rw [h2, hgeom, neg_neg]
    have hAinv_comm : ∀ x, Ainv (DX x) = DX (Ainv x) := fun x ↦ by
      have hpow_comm : ∀ t (v : THeadBlock K a),
          ((-r₀₀) ^ t) (DX v) = DX (((-r₀₀) ^ t) v) := fun t ↦ by
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro v; rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, iht]
          rcases hr₀₀ with ⟨hc, _⟩; simp [hc]
      simp only [Ainv, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ hpow_comm t x
    let T_L : THeadBlock K a →ₗ[K] TTailBlocks K a := C.comp Ainv
    let U_R : TTailBlocks K a →ₗ[K] THeadBlock K a := Ainv.comp B
    let S_rad : Module.End K (TTailBlocks K a) := r₁₁ - C.comp U_R
    have hTL_rad : IsInRad p DX DY T_L := isInRad_comp_right hAinv_comm hC
    have hUR_rad : IsInRad p DY DX U_R := isInRad_comp_left hAinv_comm hB
    have hS_rad : IsInRad p DY DY S_rad :=
      isInRad_sub hr₁₁ (isInRad_comp_left hC.1 hUR_rad)
    let fL : Module.End K (THeadBlock K a × TTailBlocks K a) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T_L xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let fM : Module.End K (THeadBlock K a × TTailBlocks K a) := LinearMap.prodMap A 1
    let fS : Module.End K (THeadBlock K a × TTailBlocks K a) := LinearMap.prodMap 1 (1 + S_rad)
    let fR : Module.End K (THeadBlock K a × TTailBlocks K a) :=
      { toFun := fun xy ↦ (xy.1 + U_R xy.2, xy.2)
        map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl
        map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl }
    have hLDU : (1 + ρ') = fL * (fM * (fS * fR)) := by
      apply LinearMap.ext; rintro ⟨x, y⟩
      have hρxy : ρ' (x, y) = (r₀₀ x + B y, C x + r₁₁ y) := by
        have hdecomp : (x, y) = LinearMap.inl K (THeadBlock K a) (TTailBlocks K a) x +
            LinearMap.inr K (THeadBlock K a) (TTailBlocks K a) y :=
          Prod.ext (by simp) (by simp)
        conv_lhs => rw [hdecomp, map_add]
        exact Prod.ext rfl rfl
      have hA_Ainv : ∀ u : THeadBlock K a, A (Ainv u) = u := fun u ↦ by
        rw [← Module.End.mul_apply, hA_inv_right, Module.End.one_apply]
      have hAinv_A : ∀ u : THeadBlock K a, Ainv (A u) = u := fun u ↦ by
        rw [← Module.End.mul_apply, hA_inv_left, Module.End.one_apply]
      refine Prod.ext ?_ ?_
      · simp only [LinearMap.add_apply, Module.End.one_apply, hρxy, Prod.fst_add,
          Module.End.mul_apply, fL, fM, fS, fR, LinearMap.prodMap_apply, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, U_R, LinearMap.comp_apply, hA_Ainv, A]
        abel
      · simp only [LinearMap.add_apply, Module.End.one_apply, hρxy, Prod.snd_add,
          Module.End.mul_apply, fL, fM, fS, fR, LinearMap.prodMap_apply, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, T_L, U_R, S_rad, LinearMap.sub_apply, LinearMap.comp_apply,
          hA_Ainv, hAinv_A]
        abel
    let D1XY : Module.End K (THeadBlock K a × TTailBlocks K a) := 1 + LinearMap.prodMap DX DY
    have hNeg_L : IsNegligible (truncSymMap p n D1XY - 1) (truncSymMap p n D1XY - 1)
        (truncSymMap p n fL - 1) :=
      offDiag_truncSymMap_sub_one_isNegligible p hMap (ha 0).1 (ha 0).2 hDY_p hTL_rad n
    have hNeg_M : IsNegligible (truncSymMap p n D1XY - 1) (truncSymMap p n D1XY - 1)
        (truncSymMap p n fM - 1) :=
      prodMap_truncSymMap_sub_one_isNegligible p hDX_p hDY_p
        (fun i ↦ hSub (a 0) (ha 0).1 (ha 0).2 r₀₀ hr₀₀ i)
        (fun j ↦ by rw [truncSymMap_one, sub_self]; exact isNegligible_zero _ _) n
    have hNeg_S : IsNegligible (truncSymMap p n D1XY - 1) (truncSymMap p n D1XY - 1)
        (truncSymMap p n fS - 1) :=
      prodMap_truncSymMap_sub_one_isNegligible p hDX_p hDY_p
        (fun i ↦ by rw [truncSymMap_one, sub_self]; exact isNegligible_zero _ _)
        (fun j ↦ ih (fun t ↦ a t.succ) (fun t ↦ ha t.succ) S_rad hS_rad j) n
    have hNeg_R : IsNegligible (truncSymMap p n D1XY - 1) (truncSymMap p n D1XY - 1)
        (truncSymMap p n fR - 1) :=
      rightShear_truncSymMap_sub_one_isNegligible p hMap a ha U_R hUR_rad n
    have hNeg_prod : IsNegligible (truncSymMap p n D1XY - 1) (truncSymMap p n D1XY - 1)
        (truncSymMap p n (1 + ρ') - 1) := by
      rw [hLDU]
      exact mul_truncSymMap_sub_one_isNegligible hNeg_L
        (mul_truncSymMap_sub_one_isNegligible hNeg_M
          (mul_truncSymMap_sub_one_isNegligible hNeg_S hNeg_R))
    have hconj_eq : truncSymMap p n (1 + ρ) - 1 =
        (truncSymMapLinearEquiv p n eSplit).symm.conj (truncSymMap p n (1 + ρ') - 1) := by
      apply LinearMap.ext; intro w
      apply (truncSymMapLinearEquiv p n eSplit).injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact truncSymMapLinearEquiv_conj_sub_one eSplit (fun v ↦ by
        simp only [LinearMap.add_apply, Module.End.one_apply, map_add, ρ', LinearEquiv.conj_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]) n w
    rw [hconj_eq]
    refine isNegligible_conj (truncSymMapLinearEquiv p n eSplit).symm (fun w ↦ ?_) hNeg_prod
    apply (truncSymMapLinearEquiv p n eSplit).injective
    rw [LinearEquiv.apply_symm_apply,
      truncSymMapLinearEquiv_conj_sub_one (f := 1 + D) (g := D1XY) eSplit (fun v ↦ by
        simp only [LinearMap.add_apply, Module.End.one_apply, map_add, heSplit_D, D1XY]) n,
      LinearEquiv.apply_symm_apply]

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
      bottomLayerMap Dn (truncSymMap p n (1 + ρ)) hcomm c = 1 := by
  have hM_unip : IsUnipotent (1 + D) := ⟨p, by simpa using hD⟩
  obtain ⟨k, a, eJ, ha_pos, heJ, ha_card⟩ := exists_piMap_jordanBlock hM_unip
  have hD' : ((1 + D) - 1) ^ p = 0 := by simpa using hD
  have ha_le : ∀ i, a i ≤ p := fun i ↦ by
    by_contra hgt
    have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hD' (by omega : p < a i)
    rw [ha_card (a i) (ha_pos i)] at h0
    have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦ a j = a i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    omega
  let DJ : Module.End K (∀ i : Fin k, Fin (a i) → K) := LinearMap.piMap fun i ↦ shift K (a i)
  have heJ_D : ∀ v, eJ (D v) = DJ (eJ v) := fun v ↦ by
    have h := heJ v
    have h1 : (LinearMap.piMap fun i ↦ jordanBlock K (a i)) = 1 + DJ := by
      apply LinearMap.ext; intro w; funext i; simp [DJ, jordanBlock]
    rw [h1] at h
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h
    exact add_left_cancel h
  have heJ_D_symm : ∀ w, eJ.symm (DJ w) = D (eJ.symm w) := fun w ↦
    eJ.injective (by rw [eJ.apply_symm_apply, heJ_D, eJ.apply_symm_apply])
  let ρJ : Module.End K (∀ i : Fin k, Fin (a i) → K) := eJ.conj ρ
  have hρJ : IsInRad p DJ DJ ρJ :=
    isInRad_comp_right heJ_D_symm (isInRad_comp_left heJ_D hρ)
  have hnegJ := piMap_rad_truncSymMap_sub_one_isNegligible p hSub hMap k a
    (fun i ↦ ⟨ha_pos i, ha_le i⟩) ρJ hρJ n
  have hneg : IsNegligible (truncSymMap p n (1 + D) - 1) (truncSymMap p n (1 + D) - 1)
      (truncSymMap p n (1 + ρ) - 1) := by
    have hconj_eq : truncSymMap p n (1 + ρ) - 1 =
        (truncSymMapLinearEquiv p n eJ).symm.conj (truncSymMap p n (1 + ρJ) - 1) := by
      apply LinearMap.ext; intro w
      apply (truncSymMapLinearEquiv p n eJ).injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact truncSymMapLinearEquiv_conj_sub_one eJ (fun v ↦ by
        simp [ρJ, LinearEquiv.conj_apply]) n w
    rw [hconj_eq]
    refine isNegligible_conj (truncSymMapLinearEquiv p n eJ).symm (fun w ↦ ?_) hnegJ
    apply (truncSymMapLinearEquiv p n eJ).injective
    rw [LinearEquiv.apply_symm_apply,
      truncSymMapLinearEquiv_conj_sub_one eJ (g := 1 + DJ) (fun v ↦ by simp [heJ_D]) n,
      LinearEquiv.apply_symm_apply]
  refine ⟨hneg, fun hcomm c hc1 hcp ↦ ?_⟩
  have hDn_p : (truncSymMap p n (1 + D) - 1) ^ p = 0 :=
    truncSymMap_one_add_sub_one_pow_prime p hD n
  have hzero := (isNegligible_iff_bottomLayerHom_zero p hDn_p hDn_p hneg.1).mp hneg c hc1 hcp
  apply LinearMap.ext; intro z
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
  have hz := LinearMap.congr_fun hzero (Submodule.Quotient.mk ⟨v, hv⟩)
  simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, LinearMap.sub_apply, Module.End.one_apply,
    Submodule.Quotient.mk_eq_zero] at hz
  rw [bottomLayerMap_mkQ, Module.End.one_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact hz

private theorem truncSym_corollaryB_aux {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p)
    {M M' : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
    {D x : Module.End K M} {D0 x0 : Module.End K M'}
    (hD0 : D0 ^ p = 0) (hDx : Commute D x) (hDx0 : Commute D0 x0)
    (φ : M ≃ₗ[K] M') (hφ : ∀ v, φ (D v) = D0 (φ v))
    (hx0 : IsUnit x0) (hdiff_rad : IsInRad p D0 D0 (φ.conj x - x0))
    (n : ℕ) {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    ∃ e : BottomLayer (truncSymMap p n (1 + D) - 1) c' ≃ₗ[K]
        BottomLayer (truncSymMap p n (1 + D0) - 1) c',
      ∀ v, e (bottomLayerMap (truncSymMap p n (1 + D) - 1) (truncSymMap p n x)
          (commute_truncSymMap_diff hDx n) c' v) =
        bottomLayerMap (truncSymMap p n (1 + D0) - 1) (truncSymMap p n x0)
          (commute_truncSymMap_diff hDx0 n) c' (e v) := by
  let x' := φ.conj x
  have hφ_symm : ∀ w, φ.symm (D0 w) = D (φ.symm w) := fun w ↦
    φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  have hDx' : Commute D0 x' := by
    apply LinearMap.ext; intro w
    have h := LinearMap.congr_fun hDx.eq (φ.symm w)
    simp only [Module.End.mul_apply, x', LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at h ⊢
    rw [hφ_symm, ← h, hφ]
  rcases hx0 with ⟨ux0, hux0⟩
  let x0Inv : Module.End K M' := (ux0⁻¹ : (Module.End K M')ˣ)
  have hx0_inv_l : x0Inv * x0 = 1 := by simp [x0Inv, ← hux0]
  have hx0_inv_r : x0 * x0Inv = 1 := by simp [x0Inv, ← hux0]
  have hDx0Inv : Commute D0 x0Inv := by
    have h := congrArg (fun f ↦ x0Inv * f * x0Inv) hDx0.eq
    simp only [mul_assoc] at h
    rw [hx0_inv_r, mul_one, ← mul_assoc, hx0_inv_l, one_mul] at h
    exact h.symm
  let ρ : Module.End K M' := x0Inv * x' - 1
  have hρ_eq : ρ = x0Inv.comp (x' - x0) := by
    change x0Inv * x' - 1 = x0Inv * (x' - x0); rw [mul_sub, hx0_inv_l]
  have hρ_rad : IsInRad p D0 D0 ρ := by
    rw [hρ_eq]
    exact isInRad_comp_left (fun w ↦ (LinearMap.congr_fun hDx0Inv.eq w).symm) hdiff_rad
  have hx'_eq : x' = x0 * (1 + ρ) := by
    dsimp [ρ]; rw [add_sub_cancel, ← mul_assoc, hx0_inv_r, one_mul]
  have hDρ : Commute D0 (1 + ρ) := Commute.add_right (Commute.one_right D0) (by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro w; exact (hρ_rad.1 w).symm)
  have hThmA := (truncSym_theoremA_of_singleBlock p hSub hMap hD0 hρ_rad n).2
    (commute_truncSymMap_diff hDρ n) c' hc1 hcp
  have hlayer_eq :
      bottomLayerMap (truncSymMap p n (1 + D0) - 1) (truncSymMap p n x')
        (commute_truncSymMap_diff hDx' n) c' =
      bottomLayerMap (truncSymMap p n (1 + D0) - 1) (truncSymMap p n x0)
        (commute_truncSymMap_diff hDx0 n) c' := by
    have hmul : truncSymMap p n x' = (truncSymMap p n x0).comp (truncSymMap p n (1 + ρ)) := by
      rw [hx'_eq, truncSymMap_mul]; rfl
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
    have hstep := LinearMap.congr_fun hThmA (Submodule.Quotient.mk ⟨u, hu⟩)
    rw [bottomLayerMap_mkQ, Module.End.one_apply] at hstep
    have h2 := congrArg (bottomLayerMap (truncSymMap p n (1 + D0) - 1) (truncSymMap p n x0)
      (commute_truncSymMap_diff hDx0 n) c') hstep
    rw [bottomLayerMap_mkQ, bottomLayerMap_mkQ] at h2
    rw [bottomLayerMap_mkQ, bottomLayerMap_mkQ, ← h2]
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun hmul u
  let eT := truncSymMapLinearEquiv p n φ
  have heT_D : ∀ w, eT ((truncSymMap p n (1 + D) - 1) w) = (truncSymMap p n (1 + D0) - 1) (eT w) :=
    truncSymMapLinearEquiv_conj_sub_one φ (fun v ↦ by simp [hφ]) n
  have heT_x : ∀ w, eT (truncSymMap p n x w) = truncSymMap p n x' (eT w) := fun w ↦ by
    apply Subtype.ext
    simp only [eT, truncSymMapLinearEquiv_coe, truncSymMap_coe]
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2; apply LinearMap.ext; intro v; simp [x', LinearEquiv.conj_apply]
  refine ⟨bottomLayerEquiv _ _ eT heT_D c', fun v ↦ ?_⟩
  rw [bottomLayerEquiv_map (commute_truncSymMap_diff hDx n) (commute_truncSymMap_diff hDx' n) eT
    heT_D heT_x c' v, hlayer_eq]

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
          (commute_truncSymMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c' (e v) := by
  refine (exists_pSplit_equiv p hD).elim fun φ h ↦ h.elim fun hφ hsplit ↦ ?_
  rcases hx with ⟨ux, hux⟩
  let xInv : Module.End K M := (ux⁻¹ : (Module.End K M)ˣ)
  have hx_inv_l : xInv * x = 1 := by simp [xInv, ← hux]
  have hx_inv_r : x * xInv = 1 := by simp [xInv, ← hux]
  have hDxInv : Commute D xInv := by
    have h := congrArg (fun f ↦ xInv * f * xInv) hDx.eq
    simp only [mul_assoc] at h
    rw [hx_inv_r, mul_one, ← mul_assoc, hx_inv_l, one_mul] at h
    exact h.symm
  let x0 := pSplitOp p D x hDx
  let x0Inv := pSplitOp p D xInv hDxInv
  have hx0_inv_l : x0Inv * x0 = 1 := by
    apply LinearMap.ext; intro v; funext c
    change LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D xInv hDxInv (c.1 + 1))
        (LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1)) (v c)) = v c
    have hcomp : (bottomLayerMap D xInv hDxInv (c.1 + 1)).comp (bottomLayerMap D x hDx (c.1 + 1)) =
        1 := by
      apply LinearMap.ext; intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨w, hw⟩, rfl⟩
      rw [LinearMap.comp_apply, bottomLayerMap_mkQ, bottomLayerMap_mkQ, Module.End.one_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by
        change (xInv * x) w = w; rw [hx_inv_l]; rfl))
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, Module.End.one_eq_id,
      LinearMap.rTensor_id, LinearMap.id_apply]
  have hx0_inv_r : x0 * x0Inv = 1 := by
    apply LinearMap.ext; intro v; funext c
    change LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1))
        (LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D xInv hDxInv (c.1 + 1)) (v c)) =
      v c
    have hcomp : (bottomLayerMap D x hDx (c.1 + 1)).comp (bottomLayerMap D xInv hDxInv (c.1 + 1)) =
        1 := by
      apply LinearMap.ext; intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨w, hw⟩, rfl⟩
      rw [LinearMap.comp_apply, bottomLayerMap_mkQ, bottomLayerMap_mkQ, Module.End.one_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by
        change (x * xInv) w = w; rw [hx_inv_r]; rfl))
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, Module.End.one_eq_id,
      LinearMap.rTensor_id, LinearMap.id_apply]
  have hx0_unit : IsUnit x0 := ⟨⟨x0, x0Inv, hx0_inv_r, hx0_inv_l⟩, rfl⟩
  have hφ_symm : ∀ w, φ.symm (pSplitDiff p D w) = D (φ.symm w) := fun w ↦
    φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  have hdiff_rad : IsInRad p (pSplitDiff p D) (pSplitDiff p D) (φ.conj x - x0) :=
    ⟨fun w ↦ by
        have h1 : (φ.conj x) (pSplitDiff p D w) = pSplitDiff p D ((φ.conj x) w) := by
          have h := (LinearMap.congr_fun hDx.eq (φ.symm w)).symm
          simp only [Module.End.mul_apply] at h
          simp [LinearEquiv.conj_apply, hφ_symm, h, hφ]
        have h2 := (LinearMap.congr_fun (commute_pSplitDiff_pSplitOp p D x hDx).eq w).symm
        simp only [Module.End.mul_apply] at h2
        simp [h1, h2, x0],
      fun c hc1 hcp ↦ hsplit x hDx c hc1 hcp⟩
  exact truncSym_corollaryB_aux p hSub hMap (pSplitDiff_pow_prime p D) hDx
    (commute_pSplitDiff_pSplitOp p D x hDx) φ hφ hx0_unit hdiff_rad n hc1 hcp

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

private lemma hasLayerParity_truncSym_conj (p : ℕ) [Fact p.Prime] [CharP K p] {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (e : M ≃ₗ[K] N)
    (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v))
    (n : ℕ) {ε : ZMod 2}
    (h : HasLayerParity p (truncSymMap p n (1 + DN) - 1) (truncSymMap p n xN)
      (commute_truncSymMap_diff hN n) ε) :
    HasLayerParity p (truncSymMap p n (1 + DM) - 1) (truncSymMap p n xM)
      (commute_truncSymMap_diff hM n) ε := by
  let eT := truncSymMapLinearEquiv p n e
  refine hasLayerParity_conj (commute_truncSymMap_diff hM n) (commute_truncSymMap_diff hN n) eT
    (truncSymMapLinearEquiv_conj_sub_one e (fun v ↦ by simp [heD]) n) (fun z ↦ ?_) h
  apply Subtype.ext
  simp only [eT, truncSymMapLinearEquiv_coe, truncSymMap_coe]
  rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
  congr 2; apply LinearMap.ext; exact hex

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
      ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hp_zmod : (p : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hp_odd; rw [ht]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hs_pos : 0 < p ^ i := pow_pos hp.pos i
  have hs_zmod : ((p ^ i : ℕ) : ZMod 2) = 1 := by rw [Nat.cast_pow, hp_zmod, one_pow]
  have hm_pos : 1 ≤ k * p ^ i + r := by
    have : 1 * p ^ i ≤ k * p ^ i := Nat.mul_le_mul_right (p ^ i) hk1
    omega
  have hm_le : k * p ^ i + r ≤ p * p ^ i := by
    have : (k + 1) * p ^ i ≤ p * p ^ i := Nat.mul_le_mul_right (p ^ i) (by omega)
    rw [add_mul, one_mul] at this; omega
  let u := jordanBlock K (k * p ^ i + r)
  have hu_pow : (u - 1) ^ (p * p ^ i) = 0 := by
    dsimp [u]
    rw [jordanBlock_sub_one, show p * p ^ i = (k * p ^ i + r) + (p * p ^ i - (k * p ^ i + r))
      by omega, pow_add, shift_pow_self, zero_mul]
  have hps_eq : p * p ^ i = p ^ (i + 1) := by rw [pow_succ']
  have hT_pow : (truncSymMap p n u - 1) ^ (p * p ^ i) = 0 := by
    have hu1 : u ^ (p ^ (i + 1)) = 1 := by
      have h := sub_one_pow_prime_pow p u (i + 1)
      rw [← hps_eq, hu_pow, hps_eq] at h
      exact sub_eq_zero.mp h.symm
    rw [hps_eq, sub_one_pow_prime_pow p _ (i + 1), truncSymMap_pow, hu1, truncSymMap_one, sub_self]
  have hD_p : (u ^ (p ^ i) - 1) ^ p = 0 := by
    have h1 := sub_one_pow_prime_pow p u i
    rw [← h1, ← pow_mul, mul_comm (p ^ i) p]
    exact hu_pow
  have hu_unit : IsUnit u := isUnit_of_isUnipotent ⟨p * p ^ i, hu_pow⟩
  obtain ⟨eAll, heAll_D, heAll_x⟩ := pSplit_jordanBlock_equiv (K := K) p hk1 hkp hrs
  let σ : ZMod 2 := ((k * p ^ i + r - 1 : ℕ) : ZMod 2)
  have hσ_left : (((p ^ i - r) + k : ℕ) : ZMod 2) = σ := by
    dsimp only [σ]
    rw [Nat.cast_add, Nat.cast_sub hrs, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul,
      hs_zmod, mul_one, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
    simp only [sub_eq_add_neg, hneg]; ring
  have hσ_right : ((r + (k + 1) : ℕ) : ZMod 2) = σ := by
    dsimp only [σ]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul,
      hs_zmod, mul_one, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
    simp only [sub_eq_add_neg, hneg]; ring
  have hprod := hasLayerParity_truncSym_prodMap p hp_odd
    (lTensor_shift_pow_prime p (p ^ i - r) k (by omega))
    (lTensor_shift_pow_prime p r (k + 1) (by omega))
    (commute_tensor_jordanBlock (p ^ i - r) k) (commute_tensor_jordanBlock r (k + 1))
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock K (p ^ i - r)) (isUnipotent_one (K := K)))
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock K r) (isUnipotent_one (K := K)))
    σ n
    (fun a ha ↦ by rw [← hσ_left]; exact hLeft a ha)
    (fun b hb ↦ by rw [← hσ_right]; exact hRight b hb)
  have hsplit := hasLayerParity_truncSym_conj p (commute_pSplitDiff_pSplitOp p _ _ _)
    (commute_prodMap (commute_tensor_jordanBlock (p ^ i - r) k)
      (commute_tensor_jordanBlock r (k + 1)))
    eAll heAll_D heAll_x n hprod
  have hcast_eq : ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) = (n : ZMod 2) * σ + 1 := by
    dsimp only [σ]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [hcast_eq, layer_parity_criterion p hp2 hi hT_pow]
  intro c' hc1 hc'p d hd hne
  have hpow_eq : truncSymMap p n u ^ (p ^ i) - 1 =
      truncSymMap p n (1 + (u ^ (p ^ i) - 1)) - 1 := by
    rw [add_sub_cancel, truncSymMap_pow]
  have hcongr : ∀ {D₁ D₂ : Module.End K (TruncSym K p (Fin (k * p ^ i + r) → K) n)}
      (hD : D₁ = D₂) (h₁ : Commute D₁ (truncSymMap p n u)) (h₂ : Commute D₂ (truncSymMap p n u)),
      blockCount (bottomLayerMap D₁ (truncSymMap p n u) h₁ c') d =
        blockCount (bottomLayerMap D₂ (truncSymMap p n u) h₂ c') d := by
    rintro D₁ _ rfl _ _; rfl
  rw [hcongr hpow_eq _ (commute_truncSymMap_diff (commute_pow_sub_one u (p ^ i)) n),
    blockCount_bottomLayerMap_truncSym_pSplit_of_singleBlock p hSub hMap hD_p
      (commute_pow_sub_one u (p ^ i)) hu_unit n hc1 hc'p d] at hne
  exact hsplit c' hc1 hc'p d hd hne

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

/-- Helper: any unipotent endomorphism of a `K`-vector space of `finrank ≤ 1` equals `1`. -/
private lemma eq_one_of_isUnipotent_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {u : Module.End K V} (hu : IsUnipotent u) (hdim : finrank K V ≤ 1) :
    u = 1 := by
  by_cases h0 : finrank K V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp h0
    apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
  · have h1 : finrank K V = 1 := by omega
    have hsum : blockCount u 1 = 1 := by
      have hbc := finrank_eq_sum_blockCount_of_isUnipotent hu
      rw [h1] at hbc
      have hIcc : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc, Finset.sum_singleton, one_mul] at hbc
      exact hbc.symm
    have hker : finrank K (LinearMap.ker (u - 1)) = 1 := by
      have hbl := finrank_bottomLayer_eq_blockCount u le_rfl
      have hle : finrank K (LinearMap.ker (u - 1)) ≤ 1 := by
        rw [← h1]; exact Submodule.finrank_le _
      have hge : 1 ≤ finrank K (LinearMap.ker (u - 1)) := by
        have h1' : finrank K (BottomLayer (u - 1) 1) = 1 := by rw [hbl, hsum]
        have hq : finrank K (BottomLayer (u - 1) 1) ≤ finrank K (layerNum (u - 1) 1) :=
          Submodule.finrank_quotient_le _
        have hln : layerNum (u - 1) 1 ≤ LinearMap.ker (u - 1) := fun _ hx ↦ hx.1
        have h2 := Submodule.finrank_mono hln
        omega
      omega
    have htop : LinearMap.ker (u - 1) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hker, h1])
    apply LinearMap.ext; intro x
    have hx : x ∈ LinearMap.ker (u - 1) := htop ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hx)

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
