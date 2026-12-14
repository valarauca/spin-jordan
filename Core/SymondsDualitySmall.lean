/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.SymondsDuality
import ForMathlib.LinearAlgebra.End.DualLayer
import ForMathlib.RepresentationTheory.Symmetric.GradedCoinvariants

/-!
# General Duality Transfer Bridges and All-`N` Small-Width Symonds Duality

* `Module.End.blockCount_eq_of_bottomLayerEquiv_prod` and
  `Module.End.hasParity_iff_of_blockCount_eq_add`: shared `Core`-level transfer bridges.
* `Core.FreeQuotSplitData` (+ `exists_kerEquiv`, `bottomLayerEquiv`): universe-polymorphic
  `[Ring R]`/`[DivisionRing K]` bundled equivariant kernel splitting.
* `Core.exteriorDegP_bottomLayerEquiv_of_le_pow_sub_one`,
  `Core.blockCount_exteriorDegP_of_le_pow_sub_one`, and
  `Core.hasParity_truncSymDegP_iff_of_le_pow_sub_one`: all-`N ≥ 1`, all-prime `p` (including
  `p = 2`), `0 ≤ w ≤ p ^ (N - 1)` small-width Symonds duality (`2 ≤ N ∨ p ≠ 2` for parity).
-/

open LinearMap Module Module.End

namespace Module.End

/-- Block-count additivity across any `BottomLayer` product equivalence over `[DivisionRing K]`. -/
theorem blockCount_eq_of_bottomLayerEquiv_prod {K V₀ V₁ V₂ : Type*} [DivisionRing K]
    [AddCommGroup V₀] [Module K V₀] [Module.Finite K V₀]
    [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {N₀ : Module.End K V₀} {N₁ : Module.End K V₁} {N₂ : Module.End K V₂}
    {c₀ c₁ c₂ : ℕ} (hc₀ : 1 ≤ c₀) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (e : BottomLayer N₁ (c₁ - 1) ≃ₗ[K] BottomLayer N₀ (c₀ - 1) × BottomLayer N₂ (c₂ - 1)) :
    blockCount N₁ c₁ = blockCount N₀ c₀ + blockCount N₂ c₂ := by
  simp only [blockCount, show c₀ ≠ 0 by omega, show c₁ ≠ 0 by omega, show c₂ ≠ 0 by omega,
    ↓reduceIte, e.finrank_eq, Module.finrank_prod]

/-- Pure block-count transfer of `HasParity` over any `[Ring R] [Nontrivial R]` when `N₁` differs
from `N₂` (possibly reversed modulo `q`) by a summand `N₀` already having `HasParity p N₀ ε₁`. -/
theorem hasParity_iff_of_blockCount_eq_add {R M₀ M₁ M₂ : Type*} [Ring R] [Nontrivial R]
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    {p q ε₁ ε₂ : ℕ} {N₀ : Module.End R M₀} {N₁ : Module.End R M₁} {N₂ : Module.End R M₂}
    (hpq : p ∣ q) (h₁ : N₁ ^ q = 0) (h₂ : N₂ ^ q = 0) (h₀ : HasParity p N₀ ε₁) (rev : Bool)
    (hpar : ∀ c, 1 ≤ c → c < q →
      (c % 2 = ε₁ % 2 ↔ (if rev then q - c else c) % 2 = ε₂ % 2))
    (hbc : ∀ c, 1 ≤ c → c < q →
      blockCount N₁ c = blockCount N₀ c + blockCount N₂ (if rev then q - c else c)) :
    HasParity p N₁ ε₁ ↔ HasParity p N₂ ε₂ := by
  have hlt_q : ∀ c, ¬ p ∣ c → c ≤ q → c < q :=
    fun c hpc hle => lt_of_le_of_ne hle fun heq => hpc (heq ▸ hpq)
  have hstep : ∀ c, 1 ≤ c → c < q → ¬ p ∣ c →
      let c' := if rev then q - c else c
      1 ≤ c' ∧ c' < q ∧ ¬ p ∣ c' ∧ (if rev then q - c' else c') = c := fun c hc hcq hpc => by
    cases rev
    · exact ⟨hc, hcq, hpc, rfl⟩
    · simp only [↓reduceIte]
      exact ⟨by omega, by omega,
        fun hd => hpc ((Nat.dvd_sub_iff_right hcq.le hpq).mp hd), by omega⟩
  refine ⟨fun hN₁ c hc hpc hne => ?_, fun hN₂ c hc hpc hne => ?_⟩
  · have hcq := hlt_q c hpc (not_lt.mp fun hgt => hne (blockCount_eq_zero_of_pow_eq_zero h₂ hgt))
    obtain ⟨hc'1, hc'q, hpc', hinv⟩ := hstep c hc hcq hpc
    have hne₁ : blockCount N₁ (if rev then q - c else c) ≠ 0 := by
      rw [hbc _ hc'1 hc'q, hinv]
      omega
    exact hinv ▸ (hpar _ hc'1 hc'q).mp (hN₁ _ hc'1 hpc' hne₁)
  · have hcq := hlt_q c hpc (not_lt.mp fun hgt => hne (blockCount_eq_zero_of_pow_eq_zero h₁ hgt))
    rw [hbc c hc hcq] at hne
    by_cases h0 : blockCount N₀ c = 0
    · obtain ⟨hc'1, _, hpc', _⟩ := hstep c hc hcq hpc
      exact (hpar c hc hcq).mpr (hN₂ _ hc'1 hpc' (by omega))
    · exact h₀ c hc hpc h0

end Module.End

namespace Core

universe u

@[simp] theorem symDegPSplitEquiv_symm_apply {R : Type u} [CommRing R] {p N w : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) (hw₂ : w ≤ p ^ N)
    (a : Fin (p ^ (N - 1)) → R) (z : ↥(symDegPKer hp hp0 hN hw₁)) :
    (symDegPSplitEquiv hp hp0 hN hw₁ hw₂).symm (a, z) =
      z.1 + JordanBlock.symDegPSection hp hp0 hN hw₂
        ((JordanBlock.frobTwistZModEquivFin hp hp0 (N - 1)).symm a) := rfl

/-- Equivariance of `TruncatedSymmetricAlgebra.mkDeg` under `mapDeg f m - 1` over `[CommRing R]`. -/
theorem mkDeg_intertwine_mapDeg_sub_one {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : Module.End R V) (n m : ℕ) :
    TruncatedSymmetricAlgebra.mkDeg R n V m ∘ₗ (SymmetricAlgebra.mapDeg R f m - 1) =
      (TruncatedSymmetricAlgebra.mapDeg R n f m - 1) ∘ₗ TruncatedSymmetricAlgebra.mkDeg R n V m :=
  LinearMap.ext fun b => Subtype.ext <| by
    simp only [comp_apply, LinearMap.sub_apply, Module.End.one_eq_id, id_apply, Submodule.coe_sub,
      map_sub]
    exact congrArg (· - _)
      (AlgHom.congr_fun (TruncatedSymmetricAlgebra.map_comp_mk R n f) b.1).symm

section FreeQuotRing

variable {R F B T : Type*} [Ring R]
  [AddCommGroup F] [Module R F] [AddCommGroup B] [Module R B] [AddCommGroup T] [Module R T]

/-- Bundled non-redundant data for equivariant kernel splitting over an arbitrary `[Ring R]` and
independent universes: given `f : J_{q'} × F →ₗ[R] B` intertwining `(shift q').prodMap N_F` with
`N_B`, a map `q_B : B →ₗ[R] T` intertwining `N_B` with `N_T` (`N_T ^ q' = 0`), a `q`-free `F`
(`2 * q' ≤ q`) such that `q_B ∘ₗ f : J_{q'} × F ↠ T` is surjective, and an equivariant
identification `eFrob : J_w ≃ₗ[R] ker q_B` (`w ≤ q'`) with
`f ∘ₗ inl = (ker q_B).subtype ∘ₗ eFrob ∘ₗ proj_w`, over `[DivisionRing K] [Module.Finite K F]`
`FreeQuotSplitData.exists_kerEquiv` splits `ker f ≃ₗ[K] J_{q' - w} × ker (q_B ∘ₗ f ∘ₗ inr)`. -/
structure FreeQuotSplitData (N_F : Module.End R F) (N_B : Module.End R B)
    (N_T : Module.End R T) (q q' w : ℕ) where
  hq2 : 2 * q' ≤ q
  hw : w ≤ q'
  hfree : IsFreeNilpotent N_F q
  hNT : N_T ^ q' = 0
  f : (Fin q' → R) × F →ₗ[R] B
  hf_int : f ∘ₗ (JordanBlock.shift R q').prodMap N_F = N_B ∘ₗ f
  q_B : B →ₗ[R] T
  hq_B_int : q_B ∘ₗ N_B = N_T ∘ₗ q_B
  hsurj : Function.Surjective (q_B ∘ₗ f)
  eFrob : (Fin w → R) ≃ₗ[R] ↥(LinearMap.ker q_B)
  heFrob : (LinearMap.ker q_B).subtype ∘ₗ eFrob.toLinearMap ∘ₗ JordanBlock.shift R w =
    N_B ∘ₗ (LinearMap.ker q_B).subtype ∘ₗ eFrob.toLinearMap
  hf_inl : f ∘ₗ LinearMap.inl R (Fin q' → R) F =
    (LinearMap.ker q_B).subtype ∘ₗ eFrob.toLinearMap ∘ₗ JordanBlock.proj R hw

variable {N_F : Module.End R F} {N_B : Module.End R B} {N_T : Module.End R T} {q q' w : ℕ}

/-- The left summand `J_{q'}` maps into `ker D.q_B`. -/
theorem FreeQuotSplitData.q_B_comp_f_inl (D : FreeQuotSplitData N_F N_B N_T q q' w) :
    D.q_B ∘ₗ D.f ∘ₗ LinearMap.inl R (Fin q' → R) F = 0 := by
  rw [D.hf_inl]
  exact LinearMap.ext fun y => LinearMap.mem_ker.mp (D.eFrob (JordanBlock.proj R D.hw y)).2

/-- Surjectivity of `D.q_B ∘ₗ D.f ∘ₗ inr : F ↠ T`, deduced from `D.hsurj` and `D.hf_inl`. -/
theorem FreeQuotSplitData.inr_surjective (D : FreeQuotSplitData N_F N_B N_T q q' w) :
    Function.Surjective (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr R (Fin q' → R) F) := fun t => by
  obtain ⟨⟨a, z⟩, rfl⟩ := D.hsurj t
  refine ⟨z, ?_⟩
  have ha : D.q_B (D.f (a, 0)) = 0 := LinearMap.congr_fun D.q_B_comp_f_inl a
  change D.q_B (D.f (0, z)) = D.q_B (D.f (a, z))
  rw [show (a, z) = (a, 0) + (0, z) from by ext <;> simp, map_add, map_add, ha, zero_add]

/-- Invariance of `ker D.f` under `(shift q').prodMap N_F`. -/
theorem FreeQuotSplitData.ker_f_inv (D : FreeQuotSplitData N_F N_B N_T q q' w) :
    ∀ x ∈ LinearMap.ker D.f, ((JordanBlock.shift R q').prodMap N_F) x ∈ LinearMap.ker D.f :=
  fun x hx => LinearMap.mem_ker.mpr <| (LinearMap.congr_fun D.hf_int x).trans
    (by rw [comp_apply, LinearMap.mem_ker.mp hx, map_zero])

/-- Intertwining of the induced surjection `D.q_B ∘ₗ D.f ∘ₗ inr : F ↠ T`. -/
theorem FreeQuotSplitData.inr_intertwine (D : FreeQuotSplitData N_F N_B N_T q q' w) :
    (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr R (Fin q' → R) F) ∘ₗ N_F =
      N_T ∘ₗ (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr R (Fin q' → R) F) :=
  LinearMap.ext fun z => by
    have h1 : D.f (0, N_F z) = N_B (D.f (0, z)) := by
      rw [show (0, N_F z) = ((JordanBlock.shift R q').prodMap N_F) (0, z) from
        Prod.ext (map_zero (JordanBlock.shift R q')).symm rfl]
      exact LinearMap.congr_fun D.hf_int (0, z)
    exact (congrArg D.q_B h1).trans (LinearMap.congr_fun D.hq_B_int (D.f (0, z)))

/-- Invariance of `ker (D.q_B ∘ₗ D.f ∘ₗ inr)` under `N_F`. -/
theorem FreeQuotSplitData.ker_inr_inv (D : FreeQuotSplitData N_F N_B N_T q q' w) :
    ∀ z ∈ LinearMap.ker (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr R (Fin q' → R) F),
      N_F z ∈ LinearMap.ker (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr R (Fin q' → R) F) :=
  fun z hz => LinearMap.mem_ker.mpr <| (LinearMap.congr_fun D.inr_intertwine z).trans
    (by rw [comp_apply, LinearMap.mem_ker.mp hz, map_zero])

end FreeQuotRing

section FreeQuotDivisionRing

variable {K F B T : Type*} [DivisionRing K]
  [AddCommGroup F] [Module K F] [Module.Finite K F]
  [AddCommGroup B] [Module K B] [AddCommGroup T] [Module K T]
  {N_F : Module.End K F} {N_B : Module.End K B} {N_T : Module.End K T} {q q' w : ℕ}

/-- Equivariant kernel splitting `ker D.f ≃ₗ[K] J_{q' - w} × ker (D.q_B ∘ₗ D.f ∘ₗ inr)` over an
arbitrary `[DivisionRing K]` and independent universes. -/
theorem FreeQuotSplitData.exists_kerEquiv (D : FreeQuotSplitData N_F N_B N_T q q' w) :
    ∃ e : ↥(LinearMap.ker D.f) ≃ₗ[K]
      (Fin (q' - w) → K) × ↥(LinearMap.ker (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr K (Fin q' → K) F)),
      e.toLinearMap ∘ₗ ((JordanBlock.shift K q').prodMap N_F).restrict D.ker_f_inv =
        ((JordanBlock.shift K (q' - w)).prodMap (N_F.restrict D.ker_inr_inv)) ∘ₗ e.toLinearMap := by
  let N_Y := JordanBlock.shift K q'
  have hker_eq : LinearMap.ker (D.f ∘ₗ LinearMap.inl K _ F) =
      LinearMap.range (JordanBlock.incl K D.hw) := by
    rw [D.hf_inl, ← comp_assoc, LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp D.eFrob.injective)),
      ← LinearMap.exact_iff.mp (JordanBlock.exact_incl_proj K D.hw)]
  have hY_inv : ∀ y ∈ LinearMap.ker (D.f ∘ₗ LinearMap.inl K _ F),
      N_Y y ∈ LinearMap.ker (D.f ∘ₗ LinearMap.inl K _ F) := fun y hy => by
    rw [hker_eq] at hy ⊢
    rcases hy with ⟨u, rfl⟩
    exact ⟨JordanBlock.shift K (q' - w) u,
      LinearMap.congr_fun (JordanBlock.incl_intertwine_shift K D.hw) u⟩
  let S_F := ShortExact.ofKer (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr K _ F) D.inr_surjective
    D.inr_intertwine
  have hsub_K1 : ∀ k < q' - 1, Subsingleton (BottomLayer (N_F.restrict D.ker_inr_inv) k) :=
    fun k hk =>
      have := D.hq2
      (S_F.hellerEquiv D.hfree (k := k) (by omega)).toEquiv.subsingleton_congr.mp <| by
        simpa only [Nat.zero_add] using (Layer.subsingleton_iff_bottomLayer N_T 0 (q - 2 - k)).mp
          (Layer.subsingleton_of_pow_eq_zero_of_le N_T D.hNT (by omega))
  let g : ↥(LinearMap.ker (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr K _ F)) →ₗ[K] (Fin w → K) :=
    D.eFrob.symm.toLinearMap ∘ₗ ((D.f ∘ₗ LinearMap.inr K _ F ∘ₗ
      (LinearMap.ker (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr K _ F)).subtype).codRestrict _
        fun z => LinearMap.mem_ker.mp z.2)
  have hg_int : g ∘ₗ N_F.restrict D.ker_inr_inv = JordanBlock.shift K w ∘ₗ g :=
    LinearMap.ext fun z => D.eFrob.injective <| Subtype.ext <| by
      have h1 : D.f (0, N_F z.1) = N_B (D.f (0, z.1)) := by
        rw [show (0, N_F z.1) = (N_Y.prodMap N_F) (0, z.1) from Prod.ext (map_zero N_Y).symm rfl]
        exact LinearMap.congr_fun D.hf_int (0, z.1)
      have h2 : (D.eFrob (JordanBlock.shift K w (g z))).1 = N_B (D.eFrob (g z)).1 :=
        LinearMap.congr_fun D.heFrob (g z)
      have heg : (D.eFrob (g z)).1 = D.f (0, z.1) :=
        congrArg Subtype.val (D.eFrob.apply_symm_apply _)
      have hlhs : (D.eFrob (g (N_F.restrict D.ker_inr_inv z))).1 = D.f (0, N_F z.1) :=
        congrArg Subtype.val (D.eFrob.apply_symm_apply _)
      exact hlhs.trans (h1.trans ((congrArg N_B heg.symm).trans h2.symm))
  obtain ⟨h, hh_int, hproj_h⟩ := Module.End.exists_intertwine_lift_of_subsingleton_bottomLayer
    ⟨q, S_F.pow_eq_zero_left D.hfree.pow_eq_zero⟩ hsub_K1 (JordanBlock.shift_pow_self K q')
    (JordanBlock.shiftShortExact K D.hw).surjective_q (JordanBlock.proj_intertwine_shift K D.hw)
    hg_int
  have hh : D.f ∘ₗ LinearMap.inl K _ F ∘ₗ h = D.f ∘ₗ LinearMap.inr K _ F ∘ₗ
      (LinearMap.ker (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr K _ F)).subtype :=
    LinearMap.ext fun z => by
      have h1 : D.f (h z, 0) = (D.eFrob (JordanBlock.proj K D.hw (h z))).1 :=
        LinearMap.congr_fun D.hf_inl (h z)
      have h2 : JordanBlock.proj K D.hw (h z) = g z := LinearMap.congr_fun hproj_h z
      exact h1.trans ((congrArg (fun u => (D.eFrob u).1) h2).trans
        (congrArg Subtype.val (D.eFrob.apply_symm_apply _)))
  let eLeftSymm : (Fin (q' - w) → K) ≃ₗ[K] ↥(LinearMap.ker (D.f ∘ₗ LinearMap.inl K _ F)) :=
    LinearEquiv.ofBijective
      ((JordanBlock.incl K D.hw).codRestrict _ fun u => hker_eq.symm ▸ ⟨u, rfl⟩)
      ⟨fun _ _ h => JordanBlock.incl_injective K D.hw (congrArg Subtype.val h),
       fun ⟨_, hy⟩ => by rcases hker_eq ▸ hy with ⟨u, hu⟩; exact ⟨u, Subtype.ext hu⟩⟩
  have heLeft_int : eLeftSymm.symm.toLinearMap ∘ₗ N_Y.restrict hY_inv =
      JordanBlock.shift K (q' - w) ∘ₗ eLeftSymm.symm.toLinearMap :=
    symm_comp_eq_comp_symm (LinearMap.ext fun u => Subtype.ext <|
      LinearMap.congr_fun (JordanBlock.incl_intertwine_shift K D.hw) u)
  refine ⟨(LinearMap.kerProdEquivOfLift D.f D.q_B D.q_B_comp_f_inl h hh).trans
    (eLeftSymm.symm.prodCongr (LinearEquiv.refl K _)), trans_intertwine
      (LinearMap.kerProdEquivOfLift_intertwine D.f D.q_B D.q_B_comp_f_inl h hh D.ker_f_inv hY_inv
        D.ker_inr_inv hh_int)
      (LinearMap.ext fun ⟨a, b⟩ => Prod.ext (LinearMap.congr_fun heLeft_int a) rfl)⟩

/-- `BottomLayer` splitting induced by `FreeQuotSplitData` over `[DivisionRing K]` for every
`j < q - 1`, eliminating the intermediate kernel `ker (D.q_B ∘ₗ D.f ∘ₗ inr)` via Heller shift. -/
noncomputable def FreeQuotSplitData.bottomLayerEquiv (D : FreeQuotSplitData N_F N_B N_T q q' w)
    {j : ℕ} (hj : j < q - 1) :
    BottomLayer (((JordanBlock.shift K q').prodMap N_F).restrict D.ker_f_inv) j ≃ₗ[K]
      BottomLayer (JordanBlock.shift K (q' - w)) j × BottomLayer N_T (q - 2 - j) :=
  ((BottomLayer.equiv D.exists_kerEquiv.choose D.exists_kerEquiv.choose_spec j).trans
    (BottomLayer.prodEquiv (JordanBlock.shift K (q' - w)) _ j)).trans
    ((LinearEquiv.refl K _).prodCongr
      ((ShortExact.ofKer (D.q_B ∘ₗ D.f ∘ₗ LinearMap.inr K _ F) D.inr_surjective
        D.inr_intertwine).hellerEquiv D.hfree hj).symm)

end FreeQuotDivisionRing

section SmallWidthField

variable {K : Type u} [Field K] {p N w : ℕ}
  (hp : p.Prime) (hp0 : (p : K) = 0) (hN : 1 ≤ N) (hw : w ≤ p ^ (N - 1))
include hp hp0 hN hw

/-- Concrete `FreeQuotSplitData` for `S^p(J_{p^N}) → S^p(J_w) ↠ S̄^p(J_w)` (`N ≥ 1`, prime `p`,
`0 ≤ w ≤ p ^ (N - 1)`). -/
noncomputable def symDegPSmallSplitData :
    FreeQuotSplitData (symDegPKerEnd hp hp0 hN (pow_le_pow_right₀ hp.pos (Nat.sub_le N 1)))
      (SymmetricAlgebra.mapDeg K (JordanBlock.unip K w) p - 1)
      (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K w) p - 1)
      (p ^ N) (p ^ (N - 1)) w :=
  have hle : p ^ (N - 1) ≤ p ^ N := pow_le_pow_right₀ hp.pos (Nat.sub_le N 1)
  have hwq : w ≤ p ^ N := hw.trans hle
  have hch : ∀ k, 0 < k → k < p → (p.choose k : K) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0
  { hq2 := by
      calc 2 * p ^ (N - 1) ≤ p * p ^ (N - 1) := Nat.mul_le_mul_right _ hp.two_le
        _ = p ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
    hw := hw
    hfree := JordanBlock.isFreeNilpotent_ker_symDegPProj_self hp hp0 hN
    hNT := (truncSymExpAlg K p hp.one_lt hch).map_one_add_sub_one_pow_eq_zero
      (Nat.one_le_pow _ _ hp.pos) (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 (N - 1))
      (JordanBlock.shift_pow_eq_zero_of_le K hw) p
    f := SymmetricAlgebra.mapDeg K (JordanBlock.proj K hwq) p ∘ₗ
      (symDegPSplitEquiv hp hp0 hN hle le_rfl).symm.toLinearMap
    hf_int := by
      have hπ : SymmetricAlgebra.mapDeg K (JordanBlock.proj K hwq) p ∘ₗ
          (SymmetricAlgebra.mapDeg K (JordanBlock.unip K (p ^ N)) p - 1) =
          (SymmetricAlgebra.mapDeg K (JordanBlock.unip K w) p - 1) ∘ₗ
            SymmetricAlgebra.mapDeg K (JordanBlock.proj K hwq) p :=
        KoszulComplex.symMapDeg_sub_one_intertwine (JordanBlock.unipShortExact K hwq) p
      rw [comp_assoc, symm_comp_eq_comp_symm (symDegPSplitEquiv_intertwine hp hp0 hN hle le_rfl),
        ← comp_assoc, hπ, comp_assoc]
    q_B := TruncatedSymmetricAlgebra.mkDeg K p (Fin w → K) p
    hq_B_int := mkDeg_intertwine_mapDeg_sub_one (JordanBlock.unip K w) p p
    hsurj := (TruncatedSymmetricAlgebra.mkDeg_surjective K p (Fin w → K) p).comp
      ((SymmetricAlgebra.mapDeg_surjective K
        (JordanBlock.unipShortExact K hwq).surjective_q p).comp
        (symDegPSplitEquiv hp hp0 hN hle le_rfl).symm.surjective)
    eFrob := TruncatedSymmetricAlgebra.frobTwistBasisEquiv K hp.ne_zero hch (Pi.basisFun K (Fin w))
    heFrob := by
      rw [TruncatedSymmetricAlgebra.frobTwistBasisEquiv_intertwine_shift K hp.ne_zero hch w]
      exact LinearMap.ext fun x => by
        have h1 := congrArg Subtype.val <| LinearMap.congr_fun
          (TruncatedSymmetricAlgebra.frobTwistMap_one_add_sub_one K hp.ne_zero hch
            (JordanBlock.shift K w))
          (TruncatedSymmetricAlgebra.frobTwistBasisEquiv K hp.ne_zero hch (Pi.basisFun K (Fin w)) x)
        rw [show (1 + JordanBlock.shift K w : Module.End K _) = JordanBlock.unip K w by
          ext u i; simp [JordanBlock.unip]] at h1
        exact h1.symm
    hf_inl := by
      rw [comp_assoc,
        show (symDegPSplitEquiv hp hp0 hN hle le_rfl).symm.toLinearMap ∘ₗ LinearMap.inl K _ _ =
            JordanBlock.symDegPSection hp hp0 hN le_rfl ∘ₗ
              (JordanBlock.frobTwistZModEquivFin hp hp0 (N - 1)).symm.toLinearMap from
          LinearMap.ext fun y => by
            change (symDegPSplitEquiv hp hp0 hN hle le_rfl).symm (y, 0) = _
            rw [symDegPSplitEquiv_symm_apply]
            exact zero_add _, ← comp_assoc]
      exact JordanBlock.mapDeg_proj_comp_symDegPSection hp hp0 hN hw hwq le_rfl }

/-- All-`N ≥ 1`, all-prime `p` (including `p = 2`) small-width Symonds duality `BottomLayer`
splitting for every `0 ≤ w ≤ p ^ (N - 1)` and `j < p ^ N - 1`. -/
noncomputable def exteriorDegP_bottomLayerEquiv_of_le_pow_sub_one {j : ℕ} (hj : j < p ^ N - 1) :
    BottomLayer (exteriorPower.map p (JordanBlock.unip K (p ^ N - w)) - 1)
        (if Even p then p ^ N - 2 - j else j) ≃ₗ[K]
      BottomLayer (JordanBlock.shift K (p ^ (N - 1) - w)) j ×
        BottomLayer (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K w) p - 1)
          (p ^ N - 2 - j) := by
  cases p with
  | zero => exact absurd rfl hp.ne_zero
  | succ m =>
    have hle : (m + 1) ^ (N - 1) ≤ (m + 1) ^ N := pow_le_pow_right₀ hp.pos (Nat.sub_le N 1)
    have hwq : w ≤ (m + 1) ^ N := hw.trans hle
    let res := KoszulComplex.koszulKerFreeResolution (JordanBlock.unipShortExact K hwq)
      (JordanBlock.«section» K hwq) (JordanBlock.proj_comp_section K hwq) ((m + 1) ^ N) m
      fun r h1 h2 => JordanBlock.isFreeNilpotent_koszulEnd hp hp0 hN r
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hev : (if Even (m + 1) then (m + 1) ^ N - 2 - j else j) =
        (if Even m then j else (m + 1) ^ N - 2 - j) := by
      by_cases h : Even m <;> simp [Nat.even_add_one, h]
    let π := SymmetricAlgebra.mapDeg K (JordanBlock.unipShortExact K hwq).q (m + 1)
    let N_E := SymmetricAlgebra.mapDeg K (JordanBlock.unip K ((m + 1) ^ N)) (m + 1) - 1
    have hKπ_inv : ∀ x ∈ LinearMap.ker π, N_E x ∈ LinearMap.ker π := fun x hx =>
      LinearMap.mem_ker.mpr <| by
        have h := LinearMap.congr_fun
          (KoszulComplex.symMapDeg_sub_one_intertwine (JordanBlock.unipShortExact K hwq) (m + 1)) x
        simp only [comp_apply] at h
        rw [h, LinearMap.mem_ker.mp hx, map_zero]
    let D := symDegPSmallSplitData hp hp0 hN hw
    let eSplit := symDegPSplitEquiv hp hp0 hN hle le_rfl
    let eKer : ↥(LinearMap.ker π) ≃ₗ[K] ↥(LinearMap.ker D.f) :=
      { toFun := fun x => ⟨eSplit x.1, LinearMap.mem_ker.mpr <|
          (congrArg π (eSplit.symm_apply_apply x.1)).trans (LinearMap.mem_ker.mp x.2)⟩
        invFun := fun x => ⟨eSplit.symm x.1, LinearMap.mem_ker.mpr <| LinearMap.mem_ker.mp x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        left_inv := fun _ => Subtype.ext (eSplit.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (eSplit.apply_symm_apply _) }
    have heKer : eKer.toLinearMap ∘ₗ N_E.restrict hKπ_inv =
        (((JordanBlock.shift K ((m + 1) ^ (N - 1))).prodMap
          (symDegPKerEnd hp hp0 hN hle)).restrict D.ker_f_inv) ∘ₗ eKer.toLinearMap :=
      LinearMap.ext fun x => Subtype.ext <|
        LinearMap.congr_fun (symDegPSplitEquiv_intertwine hp hp0 hN hle le_rfl) x.1
    exact (((Submodule.subquotientEquivOfEq (by rw [hev]) (by rw [hev])).trans
      (res.bottomLayerEquiv hj).symm).trans
      (BottomLayer.equiv eKer heKer j)).trans
      (D.bottomLayerEquiv hj)

/-- Exact all-`N ≥ 1`, all-prime `p` (including `p = 2`) small-width Symonds duality block-count
formula for `0 ≤ w ≤ p ^ (N - 1)` and `1 ≤ c < p ^ N`. -/
theorem blockCount_exteriorDegP_of_le_pow_sub_one {c : ℕ} (hc₁ : 1 ≤ c) (hc₂ : c < p ^ N) :
    blockCount (exteriorPower.map p (JordanBlock.unip K (p ^ N - w)) - 1) c =
      blockCount (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K w) p - 1)
          (if Even p then c else p ^ N - c) +
        if (if Even p then p ^ N - c else c) = p ^ (N - 1) - w then 1 else 0 := by
  let c₀ := if Even p then p ^ N - c else c
  let c₂ := if Even p then c else p ^ N - c
  let j := c₀ - 1
  have hj : j < p ^ N - 1 := by dsimp [j, c₀]; split_ifs <;> omega
  let e := exteriorDegP_bottomLayerEquiv_of_le_pow_sub_one hp hp0 hN hw hj
  have h1 : (if Even p then p ^ N - 2 - j else j) = c - 1 := by
    dsimp [j, c₀]; split_ifs <;> omega
  have h3 : p ^ N - 2 - j = c₂ - 1 := by dsimp [j, c₀, c₂]; split_ifs <;> omega
  have hbc := blockCount_eq_of_bottomLayerEquiv_prod (c₀ := c₀) (c₁ := c) (c₂ := c₂)
    (by dsimp [c₀]; split_ifs <;> omega) hc₁ (by dsimp [c₂]; split_ifs <;> omega)
    (((Submodule.subquotientEquivOfEq (by rw [h1]) (by rw [h1])).symm.trans e).trans
      ((LinearEquiv.refl K _).prodCongr
        (Submodule.subquotientEquivOfEq (by rw [h3]) (by rw [h3]))))
  rw [hbc, blockCount_shift, add_comm]
  have hc₀ : c₀ ≠ 0 := by dsimp [c₀]; split_ifs <;> omega
  by_cases h0 : p ^ (N - 1) - w = 0 <;> simp [h0, hc₀, c₀, c₂]

/-- All-`N ≥ 1`, small-width (`0 ≤ w ≤ p ^ (N - 1)`) Symonds duality parity bridge under the sharp
condition `2 ≤ N ∨ p ≠ 2` (at `p = 2, N = 1, w = 0`, `S̄^2(J_0)` has parity `0` while
`⋀^2(J_2) ≃ J_1` fails parity `2`). At `p = 2` (`N ≥ 2`), `HasParity 2` is non-vacuous at even `w`
(asserting `2`-freeness on both sides) and tautological at odd `w`. -/
theorem hasParity_truncSymDegP_iff_of_le_pow_sub_one (hN2 : 2 ≤ N ∨ p ≠ 2) :
    HasParity p (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K w) p - 1) w ↔
      HasParity p (exteriorPower.map p (JordanBlock.unip K (p ^ N - w)) - 1) (p ^ N - w) := by
  have hch : ∀ k, 0 < k → k < p → (p.choose k : K) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0
  have hle : p ^ (N - 1) ≤ p ^ N := pow_le_pow_right₀ hp.pos (Nat.sub_le N 1)
  have h_ext : (exteriorPower.map p (JordanBlock.unip K (p ^ N - w)) - 1) ^ (p ^ N) = 0 :=
    sub_one_pow_eq_zero_of_pow_eq_one _ (Nat.one_le_pow N p hp.pos)
      (fun r hr0 hr => natCast_end_eq_zero_of_natCast_eq_zero
        (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 N r hr0 hr))
      (JordanBlock.exteriorPower_unip_pow_prime_pow_eq_one hp hp0 (Nat.sub_le (p ^ N) w) p)
  have h_tr : (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K w) p - 1) ^ (p ^ N) = 0 :=
    (truncSymExpAlg K p hp.one_lt hch).map_one_add_sub_one_pow_eq_zero (Nat.one_le_pow N p hp.pos)
      (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 N)
      (JordanBlock.shift_pow_eq_zero_of_le K (hw.trans hle)) p
  let d₀ := if w < p ^ (N - 1) then
      (if Even p then p ^ N - (p ^ (N - 1) - w) else p ^ (N - 1) - w) else 0
  have hshift : HasParity p (JordanBlock.shift K d₀) (p ^ N - w) :=
    HasParity.shift fun hd₀ => by
      dsimp only [d₀] at hd₀ ⊢
      split_ifs at hd₀ ⊢ with hlt hev
      · have hp2 : p = 2 := hp.eq_two_or_odd.resolve_right fun h =>
          (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr h)) hev
        have hN_ge : 2 ≤ N := hN2.resolve_right (not_not.mpr hp2)
        rcases Nat.even_pow.mpr ⟨hev, show N ≠ 0 by omega⟩ with ⟨a, ha⟩
        rcases Nat.even_pow.mpr ⟨hev, show N - 1 ≠ 0 by omega⟩ with ⟨b, hb⟩
        omega
      · have hodd : Odd p := Nat.not_even_iff_odd.mp hev
        rcases hodd.pow (n := N) with ⟨a, ha⟩
        rcases hodd.pow (n := N - 1) with ⟨b, hb⟩
        omega
      · exact absurd (dvd_zero p) hd₀
  refine (hasParity_iff_of_blockCount_eq_add (dvd_pow_self p (by omega)) h_ext h_tr hshift
    (decide (¬ Even p)) (fun c hc₁ hc₂ => ?_) (fun c hc₁ hc₂ => ?_)).symm
  · by_cases hev : Even p
    · rcases Nat.even_pow.mpr ⟨hev, show N ≠ 0 by omega⟩ with ⟨a, ha⟩
      simp only [hev, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · rcases (Nat.not_even_iff_odd.mp hev).pow (n := N) with ⟨a, ha⟩
      simp only [hev, not_false_eq_true, decide_true, ↓reduceIte]
      omega
  · rw [blockCount_exteriorDegP_of_le_pow_sub_one hp hp0 hN hw hc₁ hc₂, blockCount_shift, add_comm]
    have hq_lt : p ^ (N - 1) < p ^ N := Nat.pow_lt_pow_right hp.one_lt (by omega)
    by_cases hlt : w < p ^ (N - 1) <;> by_cases hev : Even p <;>
      simp only [d₀, hlt, hev, ↓reduceIte, not_true_eq_false, not_false_eq_true, decide_false,
        decide_true, Bool.false_eq_true]
    · simp only [show p ^ N - (p ^ (N - 1) - w) ≠ 0 by omega, ne_eq, not_false_eq_true, true_and]
      congr 1
      exact if_congr (by omega) rfl rfl
    · simp [show p ^ (N - 1) - w ≠ 0 by omega]
    · simp [show p ^ (N - 1) - w = 0 by omega, show p ^ N - c ≠ 0 by omega]
    · simp [show p ^ (N - 1) - w = 0 by omega, show c ≠ 0 by omega]

end SmallWidthField

end Core
