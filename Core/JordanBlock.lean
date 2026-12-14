/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanNormalForm

/-!
# Jordan Block Counts, Parity Obstructions, and the Layer-Parity Criterion

Project-level parity API built directly atop `ForMathlib.LinearAlgebra.End.JordanNormalForm`
with zero `[Field]`, `[Fact p.Prime]`, or `[CharP]` hypotheses:
`blockCount`, `HasParity`, `SameModIp`, `HasLayerParity`, closure under equivalences, products,
finite indexed products, direct sums, and retracts, `hasLayerParity_lTensor_shift`,
`blockCount_bottomLayer_pow`, and the sharp `hasLayerParity_iff_hasParity` criterion for
`Odd q ∨ p = 2`.
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace Module.End

section RingParity

universe u v
variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Multiplicity of Jordan blocks of size `c` (zero for `c = 0`). -/
noncomputable def blockCount (N : Module.End R M) (c : ℕ) : ℕ :=
  if c = 0 then 0 else Module.finrank R (BottomLayer N (c - 1))

theorem blockCount_eq_zero_of_pow_eq_zero [Nontrivial R] {N : Module.End R M} {n c : ℕ}
    (hN : N ^ n = 0) (hc : n < c) : blockCount N c = 0 := by
  have : Subsingleton (BottomLayer N (c - 1)) := by
    have h := (Layer.subsingleton_iff_bottomLayer N 0 (c - 1)).mp
      (Layer.subsingleton_of_pow_eq_zero_of_le N hN (by omega))
    rwa [Nat.zero_add] at h
  simp only [blockCount, show c ≠ 0 by omega, ↓reduceIte]
  exact Module.finrank_zero_of_subsingleton

theorem blockCount_shift [StrongRankCondition R] (d c : ℕ) :
    blockCount (JordanBlock.shift R d) c = if d ≠ 0 ∧ c = d then 1 else 0 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [blockCount, show ¬(d ≠ 0 ∧ 0 = d) by omega]
  · simp only [blockCount, Nat.ne_of_gt hc, ↓reduceIte]
    split_ifs with hcd
    · rcases hcd with ⟨hd, rfl⟩
      simp [(JordanBlock.bottomLayerEquiv R (Nat.pos_of_ne_zero hd)).finrank_eq]
    · have := JordanBlock.subsingleton_bottomLayer R (d := d) (k := c - 1) (by omega)
      exact Module.finrank_zero_of_subsingleton

theorem sum_mul_blockCount_eq [HasRankNullity.{v, u} R] {N : Module.End R M} {n : ℕ}
    (hN : N ^ n = 0) (hfin : Module.rank R M < Cardinal.aleph0) :
    ∑ c ∈ Finset.Icc 1 n, c * blockCount N c = Module.finrank R M := by
  rw [← sum_mul_finrank_bottomLayer_eq N hN hfin]
  refine Finset.sum_bij (fun c _ => c - 1)
    (fun _ hc => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hc; omega))
    (fun _ hc₁ _ hc₂ h => by
      have := Finset.mem_Icc.mp hc₁
      have := Finset.mem_Icc.mp hc₂
      omega)
    (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩, by omega⟩)
    fun c hc => by
      have hcc := Finset.mem_Icc.mp hc
      simp [blockCount, show c ≠ 0 by omega, Nat.sub_add_cancel hcc.1]

/-- All non-`p`-divisible Jordan blocks of `N` have size congruent to `ε (mod 2)`. -/
def HasParity (p : ℕ) (N : Module.End R M) (ε : ℕ) : Prop :=
  ∀ c, 0 < c → ¬ p ∣ c → blockCount N c ≠ 0 → c % 2 = ε % 2

/-- Two endomorphisms have the same non-`p`-divisible block counts. -/
def SameModIp (p : ℕ) {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (N₁ : Module.End R M₁) (N₂ : Module.End R M₂) : Prop :=
  ∀ c, ¬ p ∣ c → blockCount N₁ c = blockCount N₂ c

theorem SameModIp.refl (p : ℕ) (N : Module.End R M) : SameModIp p N N := fun _ _ => rfl

theorem SameModIp.symm {M' : Type*} [AddCommGroup M'] [Module R M'] {p : ℕ}
    {N₁ : Module.End R M} {N₂ : Module.End R M'} (h : SameModIp p N₁ N₂) :
    SameModIp p N₂ N₁ := fun c hc => (h c hc).symm

theorem SameModIp.trans {M₂ M₃ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] {p : ℕ} {N₁ : Module.End R M} {N₂ : Module.End R M₂}
    {N₃ : Module.End R M₃} (h₁ : SameModIp p N₁ N₂) (h₂ : SameModIp p N₂ N₃) :
    SameModIp p N₁ N₃ := fun c hc => (h₁ c hc).trans (h₂ c hc)

/-- Any additive-on-Jordan-blocks construction killing `p`-divisible blocks preserves `SameModIp p`. -/
theorem SameModIp.of_blockCount_eq_sum {M₂ W₁ W₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {p : ℕ} {f : ℕ → ℕ → ℕ}
    {A₁ : Module.End R M} {A₂ : Module.End R M₂} {T₁ : Module.End R W₁} {T₂ : Module.End R W₂}
    (hA₁ : IsNilpotent A₁) (hA₂ : IsNilpotent A₂) (hA : SameModIp p A₁ A₂)
    (h1 : ∀ n c, A₁ ^ n = 0 → ¬ p ∣ c → blockCount T₁ c = ∑ s ∈ Finset.Icc 1 n, blockCount A₁ s * f s c)
    (h2 : ∀ n c, A₂ ^ n = 0 → ¬ p ∣ c → blockCount T₂ c = ∑ s ∈ Finset.Icc 1 n, blockCount A₂ s * f s c)
    (hf : ∀ s c, p ∣ s → ¬ p ∣ c → f s c = 0) : SameModIp p T₁ T₂ := fun c hc => by
  obtain ⟨n₁, hn₁⟩ := hA₁
  obtain ⟨n₂, hn₂⟩ := hA₂
  rw [h1 _ c (pow_eq_zero_of_le (le_max_left n₁ n₂) hn₁) hc,
    h2 _ c (pow_eq_zero_of_le (le_max_right n₁ n₂) hn₂) hc]
  exact Finset.sum_congr rfl fun s _ =>
    if hps : p ∣ s then by rw [hf s c hps hc, mul_zero, mul_zero] else by rw [hA s hps]

theorem intertwine_sub_one {D x : Module.End R M} (h : x ∘ₗ D = D ∘ₗ x) :
    (x - 1) ∘ₗ D = D ∘ₗ (x - 1) := by
  rw [sub_comp, comp_sub, h, Module.End.one_eq_id, id_comp, comp_id]

/-- Layer-parity predicate: `x` commutes with `D` and `x - 1` has parity `ε + c - 1` on
`BottomLayer D (c - 1)` for every `1 ≤ c < p`. -/
structure HasLayerParity (p : ℕ) (D x : Module.End R M) (ε : ℕ) : Prop where
  comm : x ∘ₗ D = D ∘ₗ x
  layer_parity : ∀ c, 1 ≤ c → c < p →
    HasParity p (BottomLayer.map (intertwine_sub_one comm) (c - 1)) (ε + c - 1)

theorem HasParity.of_subsingleton [Nontrivial R] [Subsingleton M] {p ε : ℕ} (N : Module.End R M) :
    HasParity p N ε := fun c hc _ hne =>
  absurd (blockCount_eq_zero_of_pow_eq_zero (n := 0) (Subsingleton.elim _ _) hc) hne

theorem HasParity.zero [Nontrivial R] {p : ℕ} : HasParity p (0 : Module.End R M) 1 :=
  fun c hc _ hne => by
    have : c ≤ 1 := not_lt.mp fun hlt =>
      hne (blockCount_eq_zero_of_pow_eq_zero (pow_one (0 : Module.End R M)) hlt)
    omega

theorem HasParity.shift [StrongRankCondition R] {p d ε : ℕ} (hd : ¬ p ∣ d → d % 2 = ε % 2) :
    HasParity p (JordanBlock.shift R d) ε := fun c _ hp hne => by
  rw [blockCount_shift] at hne
  split_ifs at hne with hcd
  · exact hcd.2 ▸ hd (hcd.2 ▸ hp)
  · exact absurd rfl hne

theorem HasParity.congr_mod {p ε₁ ε₂ : ℕ} {N : Module.End R M}
    (hmod : ε₁ % 2 = ε₂ % 2) (h : HasParity p N ε₁) : HasParity p N ε₂ :=
  fun c hc hp hne => (h c hc hp hne).trans hmod

theorem HasLayerParity.congr_mod {p ε₁ ε₂ : ℕ} {D x : Module.End R M}
    (hmod : ε₁ % 2 = ε₂ % 2) (h : HasLayerParity p D x ε₁) : HasLayerParity p D x ε₂ :=
  ⟨h.comm, fun c hc1 hcp => (h.layer_parity c hc1 hcp).congr_mod (by omega)⟩

section EquivParity

variable {M' : Type*} [AddCommGroup M'] [Module R M']

theorem blockCount_eq_of_equiv {N : Module.End R M} {N' : Module.End R M'}
    (e : M ≃ₗ[R] M') (he : e.toLinearMap ∘ₗ N = N' ∘ₗ e.toLinearMap) (c : ℕ) :
    blockCount N c = blockCount N' c := by
  cases c with
  | zero => simp [blockCount]
  | succ c => simp [blockCount, (BottomLayer.equiv e he c).finrank_eq]

theorem SameModIp.of_equiv {p : ℕ} {N : Module.End R M} {N' : Module.End R M'}
    (e : M ≃ₗ[R] M') (he : e.toLinearMap ∘ₗ N = N' ∘ₗ e.toLinearMap) : SameModIp p N N' :=
  fun c _ => blockCount_eq_of_equiv e he c

theorem HasParity.of_sameModIp {p ε : ℕ} {N : Module.End R M} {N' : Module.End R M'}
    (hs : SameModIp p N N') (h : HasParity p N ε) : HasParity p N' ε :=
  fun c hc hp hne => h c hc hp (hs c hp ▸ hne)

theorem hasParity_iff_of_equiv {p ε : ℕ} {N : Module.End R M} {N' : Module.End R M'}
    (e : M ≃ₗ[R] M') (he : e.toLinearMap ∘ₗ N = N' ∘ₗ e.toLinearMap) :
    HasParity p N ε ↔ HasParity p N' ε :=
  ⟨HasParity.of_sameModIp (.of_equiv e he), HasParity.of_sameModIp (.symm (.of_equiv e he))⟩

section LayerEquiv

variable {p ε : ℕ} {D x : Module.End R M} {D' x' : Module.End R M'}

theorem HasLayerParity.of_equiv (e : M ≃ₗ[R] M') (hD : e.toLinearMap ∘ₗ D = D' ∘ₗ e.toLinearMap)
    (hx : e.toLinearMap ∘ₗ x = x' ∘ₗ e.toLinearMap) (h : HasLayerParity p D x ε) :
    HasLayerParity p D' x' ε := by
  have hcomm : x' ∘ₗ D' = D' ∘ₗ x' := LinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := e.surjective w
    have hDv : ∀ u, e (D u) = D' (e u) := fun u => LinearMap.congr_fun hD u
    have hxv : ∀ u, e (x u) = x' (e u) := fun u => LinearMap.congr_fun hx u
    calc x' (D' (e v)) = x' (e (D v)) := by rw [hDv]
      _ = e (x (D v)) := (hxv (D v)).symm
      _ = e (D (x v)) := congrArg e (LinearMap.congr_fun h.comm v)
      _ = D' (x' (e v)) := by rw [hDv, hxv]
  exact ⟨hcomm, fun c hc1 hcp => (hasParity_iff_of_equiv (BottomLayer.equiv e hD (c - 1))
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
      congrArg Submodule.Quotient.mk (Subtype.ext (by
        change e ((x - 1) v) = (x' - 1) (e v)
        simpa [LinearMap.sub_apply, map_sub] using LinearMap.congr_fun hx v)))).mp
    (h.layer_parity c hc1 hcp)⟩

theorem hasLayerParity_iff_of_equiv (e : M ≃ₗ[R] M')
    (hD : e.toLinearMap ∘ₗ D = D' ∘ₗ e.toLinearMap)
    (hx : e.toLinearMap ∘ₗ x = x' ∘ₗ e.toLinearMap) :
    HasLayerParity p D x ε ↔ HasLayerParity p D' x' ε :=
  ⟨.of_equiv e hD hx, .of_equiv e.symm (symm_comp_eq_comp_symm hD) (symm_comp_eq_comp_symm hx)⟩

end LayerEquiv

end EquivParity

end RingParity

theorem hasLayerParity_lTensor_shift {R W : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup W] [Module R W] [Module.Free R W] {p b ε : ℕ} {x : Module.End R W}
    (h : 1 ≤ b → b < p → HasParity p (x - 1) (ε + b - 1)) :
    HasLayerParity p ((JordanBlock.shift R b).lTensor W) (x.rTensor (Fin b → R)) ε := by
  have hcomm : x.rTensor (Fin b → R) ∘ₗ (JordanBlock.shift R b).lTensor W =
      (JordanBlock.shift R b).lTensor W ∘ₗ x.rTensor (Fin b → R) :=
    TensorProduct.ext' fun _ _ => rfl
  refine ⟨hcomm, fun c hc1 hcp => ?_⟩
  by_cases hcb : c = b
  · subst hcb
    let e := ((TensorProduct.rid R W).symm.trans (TensorProduct.congr (LinearEquiv.refl R W)
      (JordanBlock.bottomLayerEquiv R hc1).symm)).trans
      (BottomLayer.lTensorEquiv W (JordanBlock.shift R c) (c - 1))
    have he : e.toLinearMap ∘ₗ (x - 1) =
        BottomLayer.map (intertwine_sub_one hcomm) (c - 1) ∘ₗ e.toLinearMap :=
      LinearMap.ext fun w => by
        simp only [comp_apply, LinearEquiv.coe_toLinearMap, e, LinearEquiv.trans_apply,
          TensorProduct.rid_symm_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          BottomLayer.lTensorEquiv_tmul]
        generalize (JordanBlock.bottomLayerEquiv R hc1).symm 1 = z
        exact Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ =>
          congrArg Submodule.Quotient.mk <| Subtype.ext (by
            change ((x - 1) w) ⊗ₜ[R] _ = (x.rTensor (Fin c → R) - 1) (w ⊗ₜ[R] _)
            simp [TensorProduct.sub_tmul])
    exact (hasParity_iff_of_equiv e he).mp (h hc1 hcp)
  · have : Subsingleton (BottomLayer (JordanBlock.shift R b) (c - 1)) :=
      JordanBlock.subsingleton_bottomLayer R (by omega)
    have : Subsingleton (BottomLayer ((JordanBlock.shift R b).lTensor W) (c - 1)) :=
      (BottomLayer.lTensorEquiv W (JordanBlock.shift R b) (c - 1)).symm.subsingleton
    exact HasParity.of_subsingleton _

section DivisionRingParity

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

section ProdParity

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
  [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]

theorem blockCount_prodMap (N₁ : Module.End K V₁) (N₂ : Module.End K V₂) (c : ℕ) :
    blockCount (N₁.prodMap N₂) c = blockCount N₁ c + blockCount N₂ c := by
  cases c with
  | zero => simp [blockCount]
  | succ c => simp [blockCount, (BottomLayer.prodEquiv N₁ N₂ c).finrank_eq, Module.finrank_prod]

theorem SameModIp.prodMap {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁] [Module.Finite K W₁]
    [AddCommGroup W₂] [Module K W₂] [Module.Finite K W₂] {p : ℕ}
    {N₁ : Module.End K V₁} {M₁ : Module.End K W₁} {N₂ : Module.End K V₂} {M₂ : Module.End K W₂}
    (h₁ : SameModIp p N₁ M₁) (h₂ : SameModIp p N₂ M₂) :
    SameModIp p (N₁.prodMap N₂) (M₁.prodMap M₂) := fun c hc => by
  rw [blockCount_prodMap, blockCount_prodMap, h₁ c hc, h₂ c hc]

theorem hasParity_prodMap_iff {p ε : ℕ} (N₁ : Module.End K V₁) (N₂ : Module.End K V₂) :
    HasParity p (N₁.prodMap N₂) ε ↔ HasParity p N₁ ε ∧ HasParity p N₂ ε := by
  refine ⟨fun h => ⟨fun c hc hp hne => h c hc hp (by rw [blockCount_prodMap]; omega),
      fun c hc hp hne => h c hc hp (by rw [blockCount_prodMap]; omega)⟩,
    fun ⟨h₁, h₂⟩ c hc hp hne => ?_⟩
  rw [blockCount_prodMap] at hne
  exact if h0 : blockCount N₁ c = 0 then h₂ c hc hp (by omega) else h₁ c hc hp h0

theorem hasLayerParity_prodMap_iff {p ε : ℕ}
    (D₁ x₁ : Module.End K V₁) (D₂ x₂ : Module.End K V₂) :
    HasLayerParity p (D₁.prodMap D₂) (x₁.prodMap x₂) ε ↔
      HasLayerParity p D₁ x₁ ε ∧ HasLayerParity p D₂ x₂ ε := by
  have hcomm := prodMap_intertwine_iff (D₁ := D₁) (D₂ := D₂) (D₁' := D₁) (D₂' := D₂) x₁ x₂
  have hlay : ∀ (hc₁ : x₁ ∘ₗ D₁ = D₁ ∘ₗ x₁) (hc₂ : x₂ ∘ₗ D₂ = D₂ ∘ₗ x₂) (c : ℕ),
      HasParity p (BottomLayer.map (intertwine_sub_one (hcomm.mpr ⟨hc₁, hc₂⟩)) (c - 1))
          (ε + c - 1) ↔
        HasParity p (BottomLayer.map (intertwine_sub_one hc₁) (c - 1)) (ε + c - 1) ∧
        HasParity p (BottomLayer.map (intertwine_sub_one hc₂) (c - 1)) (ε + c - 1) :=
    fun _ _ c => (hasParity_iff_of_equiv (BottomLayer.prodEquiv D₁ D₂ (c - 1))
        (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨⟨_, _⟩, _⟩ => rfl)).trans
      (hasParity_prodMap_iff _ _)
  exact ⟨fun h => ⟨⟨(hcomm.mp h.comm).1, fun c hc1 hcp =>
        ((hlay (hcomm.mp h.comm).1 (hcomm.mp h.comm).2 c).mp (h.layer_parity c hc1 hcp)).1⟩,
      ⟨(hcomm.mp h.comm).2, fun c hc1 hcp =>
        ((hlay (hcomm.mp h.comm).1 (hcomm.mp h.comm).2 c).mp (h.layer_parity c hc1 hcp)).2⟩⟩,
    fun ⟨h₁, h₂⟩ => ⟨hcomm.mpr ⟨h₁.comm, h₂.comm⟩, fun c hc1 hcp =>
      (hlay h₁.comm h₂.comm c).mpr ⟨h₁.layer_parity c hc1 hcp, h₂.layer_parity c hc1 hcp⟩⟩⟩

end ProdParity

section IndexedParity

variable {ι : Type*} {F : ι → Type*}
  [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)] [∀ i, Module.Finite K (F i)]

theorem blockCount_piMap [Fintype ι] (N : ∀ i, Module.End K (F i)) (c : ℕ) :
    blockCount (LinearMap.piMap N) c = ∑ i, blockCount (N i) c := by
  cases c with
  | zero => simp [blockCount]
  | succ c =>
    simp [blockCount, (BottomLayer.piEquiv N c).finrank_eq, Module.finrank_pi_fintype]

theorem blockCount_directSum [Fintype ι] (N : ∀ i, Module.End K (F i)) (c : ℕ) :
    blockCount (DirectSum.lmap N) c = ∑ i, blockCount (N i) c :=
  (blockCount_eq_of_equiv (DirectSum.linearEquivFunOnFintype K ι F)
    (directSumEquiv_intertwine N) c).trans (blockCount_piMap N c)

theorem hasParity_piMap_iff [Finite ι] {p ε : ℕ} (N : ∀ i, Module.End K (F i)) :
    HasParity p (LinearMap.piMap N) ε ↔ ∀ i, HasParity p (N i) ε := by
  cases nonempty_fintype ι
  refine ⟨fun h i c hc hp hne => h c hc hp ?_, fun h c hc hp hne => ?_⟩
  · rw [blockCount_piMap]
    exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hne)
      (Finset.single_le_sum (f := fun j => blockCount (N j) c) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)))
  · rw [blockCount_piMap] at hne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact h i c hc hp hi

theorem hasParity_directSum_iff [Finite ι] {p ε : ℕ} (N : ∀ i, Module.End K (F i)) :
    HasParity p (DirectSum.lmap N) ε ↔ ∀ i, HasParity p (N i) ε := by
  cases nonempty_fintype ι
  exact (hasParity_iff_of_equiv (DirectSum.linearEquivFunOnFintype K ι F)
    (directSumEquiv_intertwine N)).trans (hasParity_piMap_iff N)

theorem hasLayerParity_piMap_iff [Finite ι] {p ε : ℕ} (D x : ∀ i, Module.End K (F i)) :
    HasLayerParity p (LinearMap.piMap D) (LinearMap.piMap x) ε ↔
      ∀ i, HasLayerParity p (D i) (x i) ε := by
  cases nonempty_fintype ι
  have hcomm := piMap_intertwine_iff D D x
  have hlay : ∀ (h : ∀ i, x i ∘ₗ D i = D i ∘ₗ x i) (c : ℕ),
      HasParity p (BottomLayer.map (intertwine_sub_one (hcomm.mpr h)) (c - 1)) (ε + c - 1) ↔
        ∀ i, HasParity p (BottomLayer.map (intertwine_sub_one (h i)) (c - 1)) (ε + c - 1) :=
    fun h c => (hasParity_iff_of_equiv (BottomLayer.piEquiv D (c - 1))
        (LinearMap.ext fun z => funext fun _ =>
          Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl)).trans (hasParity_piMap_iff _)
  exact ⟨fun h i => ⟨(hcomm.mp h.comm) i, fun c hc1 hcp =>
      (hlay (hcomm.mp h.comm) c).mp (h.layer_parity c hc1 hcp) i⟩,
    fun h => ⟨hcomm.mpr fun i => (h i).comm, fun c hc1 hcp =>
      (hlay (fun i => (h i).comm) c).mpr fun i => (h i).layer_parity c hc1 hcp⟩⟩

theorem hasLayerParity_directSum_iff [Finite ι] {p ε : ℕ} (D x : ∀ i, Module.End K (F i)) :
    HasLayerParity p (DirectSum.lmap D) (DirectSum.lmap x) ε ↔
      ∀ i, HasLayerParity p (D i) (x i) ε := by
  cases nonempty_fintype ι
  exact (hasLayerParity_iff_of_equiv (DirectSum.linearEquivFunOnFintype K ι F)
    (directSumEquiv_intertwine D) (directSumEquiv_intertwine x)).trans
    (hasLayerParity_piMap_iff D x)

end IndexedParity

section RetractParity

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]

theorem blockCount_le_of_retract {N₁ : Module.End K V₁} {N₂ : Module.End K V₂}
    (ret : SemilinearRetract (σ := RingHom.id K) (σ' := RingHom.id K) N₁ N₂) (c : ℕ) :
    blockCount N₁ c ≤ blockCount N₂ c := by
  cases c with
  | zero => simp [blockCount]
  | succ c =>
    simp only [blockCount, Nat.succ_ne_zero, ↓reduceIte]
    have hcomp : BottomLayer.map ret.intertwine_r c ∘ₗ BottomLayer.map ret.intertwine_i c =
        LinearMap.id := by
      rw [← BottomLayer.map_comp ret.intertwine_i ret.intertwine_r (by rw [ret.retract]; rfl)]
      simp [ret.retract]
    exact LinearMap.finrank_le_finrank_of_injective
      (Function.LeftInverse.injective fun z => LinearMap.congr_fun hcomp z)

theorem HasParity.of_retract {p ε : ℕ} {N₁ : Module.End K V₁} {N₂ : Module.End K V₂}
    (ret : SemilinearRetract (σ := RingHom.id K) (σ' := RingHom.id K) N₁ N₂)
    (h : HasParity p N₂ ε) : HasParity p N₁ ε := fun c hc hp hne =>
  h c hc hp (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hne)
    (blockCount_le_of_retract ret c)))

theorem HasLayerParity.of_retract {p ε : ℕ} {D₁ x₁ : Module.End K V₁} {D₂ x₂ : Module.End K V₂}
    (ret : SemilinearRetract (σ := RingHom.id K) (σ' := RingHom.id K) D₁ D₂)
    (hxi : ret.i ∘ₗ x₁ = x₂ ∘ₗ ret.i) (hxr : ret.r ∘ₗ x₂ = x₁ ∘ₗ ret.r)
    (h : HasLayerParity p D₂ x₂ ε) : HasLayerParity p D₁ x₁ ε := by
  have hcomm : x₁ ∘ₗ D₁ = D₁ ∘ₗ x₁ := LinearMap.ext fun v => by
    have h1 : ∀ w, ret.r (ret.i w) = w := fun w => LinearMap.congr_fun ret.retract w
    have hi_x : ∀ w, ret.i (x₁ w) = x₂ (ret.i w) := fun w => LinearMap.congr_fun hxi w
    have hi_D : ∀ w, ret.i (D₁ w) = D₂ (ret.i w) := fun w => LinearMap.congr_fun ret.intertwine_i w
    have hr_x : ∀ w, ret.r (x₂ w) = x₁ (ret.r w) := fun w => LinearMap.congr_fun hxr w
    have hr_D : ∀ w, ret.r (D₂ w) = D₁ (ret.r w) := fun w => LinearMap.congr_fun ret.intertwine_r w
    calc x₁ (D₁ v) = ret.r (ret.i (x₁ (D₁ v))) := (h1 _).symm
      _ = ret.r (x₂ (D₂ (ret.i v))) := by rw [hi_x, hi_D]
      _ = ret.r (D₂ (x₂ (ret.i v))) := congrArg ret.r (LinearMap.congr_fun h.comm (ret.i v))
      _ = D₁ (x₁ v) := by rw [hr_D, hr_x, h1]
  exact ⟨hcomm, fun c hc1 hcp => HasParity.of_retract
    { i := BottomLayer.map ret.intertwine_i (c - 1)
      r := BottomLayer.map ret.intertwine_r (c - 1)
      intertwine_i := LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        exact congrArg Submodule.Quotient.mk (Subtype.ext (by
          change ret.i ((x₁ - 1) v) = (x₂ - 1) (ret.i v)
          simpa [LinearMap.sub_apply, map_sub] using LinearMap.congr_fun hxi v))
      intertwine_r := LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        exact congrArg Submodule.Quotient.mk (Subtype.ext (by
          change ret.r ((x₂ - 1) v) = (x₁ - 1) (ret.r v)
          simpa [LinearMap.sub_apply, map_sub] using LinearMap.congr_fun hxr v))
      retract := by
        rw [← BottomLayer.map_comp ret.intertwine_i ret.intertwine_r (by rw [ret.retract]; rfl)]
        simp [ret.retract] }
    (h.layer_parity c hc1 hcp)⟩

end RetractParity

/-- Block count of `N` on `BottomLayer (N ^ m) q`, specialized from `bottomLayer_map_pow`. -/
theorem blockCount_bottomLayer_pow [Module.Finite K V] (N : Module.End K V) {m q r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r < m) :
    blockCount (BottomLayer.map (Commute.self_pow N m).eq q) r =
      blockCount N ((q + 2) * m - r) + blockCount N (q * m + r) := by
  have hrank := (Module.AdditiveInvariant.rank K).bottomLayer_map_pow N (m := m) (q := q)
    (j := r - 1) (by omega)
  have hbot_lt : ∀ k, Module.rank K (BottomLayer N k) < Cardinal.aleph0 := fun k =>
    lt_of_le_of_lt (le_trans (le_self_add.trans_eq (HasRankNullity.rank_quotient_add_rank _))
      (Submodule.rank_le _)) (Module.rank_lt_aleph0 K V)
  have hnat := congrArg Cardinal.toNat hrank
  rw [Module.AdditiveInvariant.rank_eval, Module.AdditiveInvariant.rank_eval,
    Module.AdditiveInvariant.rank_eval, Cardinal.toNat_add (hbot_lt _) (hbot_lt _),
    show (q + 2) * m - (r - 1) - 2 = (q + 2) * m - r - 1 by omega,
    show q * m + (r - 1) = q * m + r - 1 by omega] at hnat
  have h1 : (q + 2) * m - r ≠ 0 := by
    have := Nat.mul_le_mul_right m (show 2 ≤ q + 2 by omega)
    omega
  simpa [blockCount, Module.finrank, show r ≠ 0 by omega, h1, show q * m + r ≠ 0 by omega] using
    hnat

/-- Sharp Layer-Parity Criterion: over `[DivisionRing K] [Module.Finite K V]`, for `0 < q`,
`p ∣ q`, `Odd q ∨ p = 2`, and `N ^ (p * q) = 0`, `HasLayerParity p (N ^ q) (1 + N) ε ↔
HasParity p N ε`. -/
theorem hasLayerParity_iff_hasParity [Module.Finite K V] {p q ε : ℕ}
    (hq : 0 < q) (hpq : p ∣ q) (hp : Odd q ∨ p = 2)
    {N : Module.End K V} (hN : N ^ (p * q) = 0) :
    HasLayerParity p (N ^ q) (1 + N) ε ↔ HasParity p N ε := by
  have hcomm : (1 + N) ∘ₗ (N ^ q) = (N ^ q) ∘ₗ (1 + N) := by
    rw [add_comp, comp_add, Module.End.one_eq_id, id_comp, comp_id]
    exact congrArg (N ^ q + ·) (Commute.self_pow N q).eq
  have hmap_eq : ∀ k, BottomLayer.map (intertwine_sub_one hcomm) k =
      BottomLayer.map (Commute.self_pow N q).eq k := fun k =>
    LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
      congrArg Submodule.Quotient.mk (Subtype.ext (by
        change ((1 + N) - 1) v = N v
        simp [add_sub_cancel_left]))
  have hpar : ∀ k r, k < p - 1 → 1 ≤ r → r < q →
      (((k + 2) * q - r) % 2 = ε % 2 ↔ r % 2 = (ε + k) % 2) ∧
      ((k * q + r) % 2 = ε % 2 ↔ r % 2 = (ε + k) % 2) := fun k r _ _ _ => by
    rcases hp with ⟨m, rfl⟩ | rfl
    · have h1 : (k + 2) * (2 * m + 1) = 2 * ((k + 2) * m) + k + 2 := by ring
      have h2 : k * (2 * m + 1) = 2 * (k * m) + k := by ring
      have hle : r ≤ (k + 2) * (2 * m + 1) :=
        le_trans (by omega) (Nat.mul_le_mul_right (2 * m + 1) (show 2 ≤ k + 2 by omega))
      omega
    · have hk0 : k = 0 := by omega
      subst hk0
      omega
  refine ⟨fun h c hc hpc hne => ?_, fun h => ⟨hcomm, fun c hc1 hcp => ?_⟩⟩
  · have hcpq : c < p * q := lt_of_le_of_ne
      (not_lt.mp fun hgt => hne (blockCount_eq_zero_of_pow_eq_zero hN hgt))
      (fun heq => hpc (heq ▸ dvd_mul_right p q))
    have hdiv0 : c = (c / q) * q + c % q := (Nat.mul_comm q (c / q) ▸ Nat.div_add_mod c q).symm
    have hpr : ¬ p ∣ c % q := fun hdvd =>
      hpc (hdiv0 ▸ dvd_add (dvd_mul_of_dvd_right hpq _) hdvd)
    have hr1 : 1 ≤ c % q := Nat.pos_of_ne_zero fun h0 => hpr (h0 ▸ dvd_zero p)
    have hrq : c % q < q := Nat.mod_lt c hq
    have hk_lt : c / q < p := (Nat.div_lt_iff_lt_mul hq).mpr hcpq
    generalize c / q = k at hdiv0 hk_lt
    generalize c % q = r at hdiv0 hpr hr1 hrq
    by_cases hk : k < p - 1
    · have hlp := h.layer_parity (k + 1) (by omega) (by omega) r hr1 hpr (by
        rw [show k + 1 - 1 = k by omega, hmap_eq, blockCount_bottomLayer_pow N hr1 hrq, ← hdiv0]
        omega)
      rw [show ε + (k + 1) - 1 = ε + k by omega] at hlp
      exact hdiv0.symm ▸ (hpar k r hk hr1 hrq).2.mpr hlp
    · have hp2 : 2 ≤ p := by have : p ≠ 1 := fun h1 => hpc (h1 ▸ one_dvd c); omega
      have hc_eq : (p - 2 + 2) * q - (q - r) = c := by
        rw [Nat.sub_add_cancel hp2, hdiv0, show k = p - 1 by omega, Nat.sub_mul, one_mul]
        have := Nat.le_mul_of_pos_left q (show 0 < p by omega)
        omega
      have hpr' : ¬ p ∣ q - r := fun hdvd => hpr ((Nat.dvd_sub_iff_right hrq.le hpq).mp hdvd)
      have hlp := h.layer_parity (p - 1) (by omega) (by omega) (q - r) (by omega) hpr' (by
        rw [show p - 1 - 1 = p - 2 by omega, hmap_eq,
          blockCount_bottomLayer_pow N (by omega) (by omega), hc_eq]
        omega)
      rw [show ε + (p - 1) - 1 = ε + (p - 2) by omega] at hlp
      exact hc_eq ▸ (hpar (p - 2) (q - r) (by omega) (by omega) (by omega)).1.mpr hlp
  · intro r hr hpr hne
    rw [hmap_eq] at hne
    have hpow_q : BottomLayer.map (Commute.self_pow N q).eq (c - 1) ^ q = 0 := by
      rw [BottomLayer.map_pow]
      exact BottomLayer.map_self_eq_zero (N ^ q) (c - 1)
    have hrq : r < q := lt_of_le_of_ne
      (not_lt.mp fun hgt => hne (blockCount_eq_zero_of_pow_eq_zero hpow_q hgt))
      (fun heq => hpr (heq ▸ hpq))
    rw [blockCount_bottomLayer_pow N hr hrq] at hne
    rw [show ε + c - 1 = ε + (c - 1) by omega]
    by_cases h1 : blockCount N ((c - 1 + 2) * q - r) = 0
    · exact (hpar (c - 1) r (by omega) hr hrq).2.mp (h _ (by omega)
        (by rw [Nat.dvd_add_right (dvd_mul_of_dvd_right hpq _)]; exact hpr) (by omega))
    · have hle : r < (c - 1 + 2) * q := by
        have := Nat.mul_le_mul_right q (show 2 ≤ c - 1 + 2 by omega)
        omega
      have hndvd : ¬ p ∣ (c - 1 + 2) * q - r := fun hdvd =>
        hpr ((Nat.dvd_sub_iff_right hle.le (dvd_mul_of_dvd_right hpq _)).mp hdvd)
      exact (hpar (c - 1) r (by omega) hr hrq).1.mp (h _ (by omega) hndvd h1)

end DivisionRingParity

end Module.End
