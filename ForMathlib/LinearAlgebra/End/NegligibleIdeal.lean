/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanNormalForm

/-!
# Vanishing-Below Ideals and the Negligible Tensor Ideal of Nilpotent Endomorphisms

Project-independent general linear algebra for nilpotent endomorphisms:

1. `Module.End.VanishesBelow`: intertwining maps vanishing on `BottomLayer _ k` for all `k < n`,
   together with its full closure API (`mono`, `zero`, `of_subsingleton_bottomLayer`, `add`, `neg`,
   `sub`, `smul`, `comp_left`, `comp_right`, `of_retract`, `of_equiv`, `vanishesBelow_prodMap_iff`,
   `vanishesBelow_piMap_iff`, and `vanishesBelow_directSum_iff` for arbitrary index types `ι`) over
   arbitrary `[Ring R]`.
2. `Module.End.IsNegligible` (`n = p - 1`) and `Module.End.IsInRad` (`n = p`): implicit-preserving
   abbreviations of `VanishesBelow`, plus `subsingleton_bottomLayer_of_isNegligible_id`,
   `isFreeNilpotent_iff_pow_and_isNegligible_id`, and `isNegligible_id_shift_self` over `[Ring R]`.
3. `Module.End.isNegligible_iff_trace_eq_zero`, `IsNegligible.rTensor`,
   `IsNegligible.tensorMap_left`, and `IsNegligible.tensorMap_right`: trace characterization and
   two-sided tensor-ideal closure of `IsNegligible p` over `[Field K] [Fact p.Prime] [CharP K p]`.
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace Module.End

section VanishesBelowAPI

variable {R M₁ M₂ M₃ : Type*} [Ring R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃]

/-- Intertwining linear maps vanishing on `BottomLayer D k` for every `k < n`.
Unifies both `IsNegligible p` (`n = p - 1`) and `IsInRad p` (`n = p`) over arbitrary `[Ring R]`. -/
structure VanishesBelow (n : ℕ) (D₁ : Module.End R M₁) (D₂ : Module.End R M₂)
    (T : M₁ →ₗ[R] M₂) : Prop where
  intertwine : T ∘ₗ D₁ = D₂ ∘ₗ T
  bottomLayer_eq_zero : ∀ k < n, BottomLayer.map intertwine k = 0

theorem VanishesBelow.mono {m n : ℕ} (hmn : m ≤ n) {D₁ : Module.End R M₁} {D₂ : Module.End R M₂}
    {T : M₁ →ₗ[R] M₂} (h : VanishesBelow n D₁ D₂ T) : VanishesBelow m D₁ D₂ T :=
  ⟨h.intertwine, fun k hk => h.bottomLayer_eq_zero k (lt_of_lt_of_le hk hmn)⟩

theorem VanishesBelow.zero (n : ℕ) (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) :
    VanishesBelow n D₁ D₂ (0 : M₁ →ₗ[R] M₂) :=
  ⟨by simp, fun k _ => BottomLayer.map_zero D₁ D₂ k⟩

section BasicClosure

variable {n : ℕ} {D₁ : Module.End R M₁} {D₂ : Module.End R M₂}

theorem VanishesBelow.of_subsingleton (h : Subsingleton M₁ ∨ Subsingleton M₂) (T : M₁ →ₗ[R] M₂) :
    VanishesBelow n D₁ D₂ T :=
  (LinearMap.ext fun x => h.elim
    (fun _ => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply])
    (fun _ => Subsingleton.elim _ _) : T = 0) ▸ VanishesBelow.zero n D₁ D₂

theorem VanishesBelow.of_subsingleton_bottomLayer {T : M₁ →ₗ[R] M₂}
    (hT : T ∘ₗ D₁ = D₂ ∘ₗ T)
    (hsub : ∀ k < n, Subsingleton (BottomLayer D₁ k) ∨ Subsingleton (BottomLayer D₂ k)) :
    VanishesBelow n D₁ D₂ T :=
  ⟨hT, fun k hk => LinearMap.ext fun z => by
    rcases hsub k hk with h₁ | h₂
    · rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
    · exact Subsingleton.elim _ _⟩

theorem VanishesBelow.add {T₁ T₂ : M₁ →ₗ[R] M₂}
    (h₁ : VanishesBelow n D₁ D₂ T₁) (h₂ : VanishesBelow n D₁ D₂ T₂) :
    VanishesBelow n D₁ D₂ (T₁ + T₂) :=
  ⟨by rw [add_comp, comp_add, h₁.intertwine, h₂.intertwine], fun k hk => by
    rw [BottomLayer.map_add h₁.intertwine h₂.intertwine, h₁.bottomLayer_eq_zero k hk,
      h₂.bottomLayer_eq_zero k hk, add_zero]⟩

theorem VanishesBelow.neg {T : M₁ →ₗ[R] M₂} (h : VanishesBelow n D₁ D₂ T) :
    VanishesBelow n D₁ D₂ (-T) :=
  ⟨by rw [neg_comp, comp_neg, h.intertwine], fun k hk => by
    rw [BottomLayer.map_neg h.intertwine, h.bottomLayer_eq_zero k hk, neg_zero]⟩

theorem VanishesBelow.sub {T₁ T₂ : M₁ →ₗ[R] M₂}
    (h₁ : VanishesBelow n D₁ D₂ T₁) (h₂ : VanishesBelow n D₁ D₂ T₂) :
    VanishesBelow n D₁ D₂ (T₁ - T₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem VanishesBelow.sum {ι : Type*} {s : Finset ι} {T : ι → M₁ →ₗ[R] M₂}
    (hT : ∀ i ∈ s, VanishesBelow n D₁ D₂ (T i)) :
    VanishesBelow n D₁ D₂ (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using VanishesBelow.zero n D₁ D₂
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))

theorem VanishesBelow.bottomLayer_map_eq {T₁ T₂ : M₁ →ₗ[R] M₂}
    (h₁ : T₁ ∘ₗ D₁ = D₂ ∘ₗ T₁) (h₂ : T₂ ∘ₗ D₁ = D₂ ∘ₗ T₂)
    (hdiff : VanishesBelow n D₁ D₂ (T₂ - T₁)) {k : ℕ} (hk : k < n) :
    BottomLayer.map h₂ k = BottomLayer.map h₁ k := by
  have hsub := BottomLayer.map_sub h₂ h₁ hdiff.intertwine k
  rw [hdiff.bottomLayer_eq_zero k hk] at hsub
  exact sub_eq_zero.mp hsub.symm

end BasicClosure

theorem VanishesBelow.smul {S M M' : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup M'] [Module S M'] {n : ℕ} {D₁ : Module.End S M} {D₂ : Module.End S M'}
    {T : M →ₗ[S] M'} (c : S) (h : VanishesBelow n D₁ D₂ T) : VanishesBelow n D₁ D₂ (c • T) :=
  ⟨by rw [smul_comp, comp_smul, h.intertwine], fun k hk => by
    rw [BottomLayer.map_smul c h.intertwine, h.bottomLayer_eq_zero k hk, smul_zero]⟩

section CompClosure

variable {n : ℕ} {D₁ : Module.End R M₁} {D₂ : Module.End R M₂} {D₃ : Module.End R M₃}

theorem VanishesBelow.comp_left {T : M₁ →ₗ[R] M₂} {S : M₂ →ₗ[R] M₃}
    (hS : S ∘ₗ D₂ = D₃ ∘ₗ S) (hT : VanishesBelow n D₁ D₂ T) : VanishesBelow n D₁ D₃ (S ∘ₗ T) :=
  ⟨by rw [comp_assoc, hT.intertwine, ← comp_assoc, hS, comp_assoc], fun k hk => by
    rw [BottomLayer.map_comp hT.intertwine hS _, hT.bottomLayer_eq_zero k hk, comp_zero]⟩

theorem VanishesBelow.comp_right {T : M₂ →ₗ[R] M₃} {S : M₁ →ₗ[R] M₂}
    (hT : VanishesBelow n D₂ D₃ T) (hS : S ∘ₗ D₁ = D₂ ∘ₗ S) : VanishesBelow n D₁ D₃ (T ∘ₗ S) :=
  ⟨by rw [comp_assoc, hS, ← comp_assoc, hT.intertwine, comp_assoc], fun k hk => by
    rw [BottomLayer.map_comp hS hT.intertwine _, hT.bottomLayer_eq_zero k hk, zero_comp]⟩

end CompClosure

section PairVanish

variable {M₁' M₂' : Type*} [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup M₂'] [Module R M₂']
  {n : ℕ} {D₁ : Module.End R M₁} {D₂ : Module.End R M₂}
  {D₁' : Module.End R M₁'} {D₂' : Module.End R M₂'}

theorem VanishesBelow.of_retract
    (ret₁ : SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R) D₁ D₁')
    (ret₂ : SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R) D₂ D₂')
    {T : M₁ →ₗ[R] M₂} {T' : M₁' →ₗ[R] M₂'}
    (hT : VanishesBelow n D₁' D₂' T') (hrel : ret₂.r ∘ₗ T' ∘ₗ ret₁.i = T) :
    VanishesBelow n D₁ D₂ T :=
  hrel ▸ (hT.comp_right ret₁.intertwine_i).comp_left ret₂.intertwine_r

theorem VanishesBelow.of_equiv (e₁ : M₁ ≃ₗ[R] M₁') (e₂ : M₂ ≃ₗ[R] M₂')
    (h₁ : e₁.toLinearMap ∘ₗ D₁ = D₁' ∘ₗ e₁.toLinearMap)
    (h₂ : e₂.toLinearMap ∘ₗ D₂ = D₂' ∘ₗ e₂.toLinearMap)
    {T : M₁ →ₗ[R] M₂} (hT : VanishesBelow n D₁ D₂ T) :
    VanishesBelow n D₁' D₂' (e₂.toLinearMap ∘ₗ T ∘ₗ e₁.symm.toLinearMap) :=
  (hT.comp_right (symm_comp_eq_comp_symm h₁)).comp_left h₂

theorem vanishesBelow_prodMap_iff (T₁ : M₁ →ₗ[R] M₁') (T₂ : M₂ →ₗ[R] M₂') :
    VanishesBelow n (D₁.prodMap D₂) (D₁'.prodMap D₂') (T₁.prodMap T₂) ↔
      VanishesBelow n D₁ D₁' T₁ ∧ VanishesBelow n D₂ D₂' T₂ := by
  have hint := prodMap_intertwine_iff (D₁ := D₁) (D₂ := D₂) (D₁' := D₁') (D₂' := D₂') T₁ T₂
  refine ⟨fun h => ⟨?_, ?_⟩,
    fun ⟨h₁, h₂⟩ => ⟨hint.mpr ⟨h₁.intertwine, h₂.intertwine⟩, fun k hk => ?_⟩⟩
  · have h1 : LinearMap.inl R M₁ M₂ ∘ₗ D₁ = D₁.prodMap D₂ ∘ₗ LinearMap.inl R M₁ M₂ :=
      LinearMap.ext fun _ => by simp
    have h2 : LinearMap.fst R M₁' M₂' ∘ₗ D₁'.prodMap D₂' = D₁' ∘ₗ LinearMap.fst R M₁' M₂' :=
      LinearMap.ext fun _ => rfl
    exact (LinearMap.ext fun _ => rfl :
      LinearMap.fst R M₁' M₂' ∘ₗ T₁.prodMap T₂ ∘ₗ LinearMap.inl R M₁ M₂ = T₁) ▸
      (h.comp_right h1).comp_left h2
  · have h1 : LinearMap.inr R M₁ M₂ ∘ₗ D₂ = D₁.prodMap D₂ ∘ₗ LinearMap.inr R M₁ M₂ :=
      LinearMap.ext fun _ => by simp
    have h2 : LinearMap.snd R M₁' M₂' ∘ₗ D₁'.prodMap D₂' = D₂' ∘ₗ LinearMap.snd R M₁' M₂' :=
      LinearMap.ext fun _ => rfl
    exact (LinearMap.ext fun _ => rfl :
      LinearMap.snd R M₁' M₂' ∘ₗ T₁.prodMap T₂ ∘ₗ LinearMap.inr R M₁ M₂ = T₂) ▸
      (h.comp_right h1).comp_left h2
  · refine LinearMap.ext fun z => (BottomLayer.prodEquiv D₁' D₂' k).injective ?_
    rw [LinearMap.zero_apply, map_zero]
    induction z using Submodule.Quotient.induction_on with | _ x =>
    exact Prod.ext
      (LinearMap.congr_fun (h₁.bottomLayer_eq_zero k hk)
        ((BottomLayer.prodEquiv D₁ D₂ k) (Submodule.Quotient.mk x)).1)
      (LinearMap.congr_fun (h₂.bottomLayer_eq_zero k hk)
        ((BottomLayer.prodEquiv D₁ D₂ k) (Submodule.Quotient.mk x)).2)

end PairVanish

section IndexedVanish

variable {ι : Type*} {F G : ι → Type*}
  [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
  [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)] {n : ℕ}
  {D₁ : ∀ i, Module.End R (F i)} {D₂ : ∀ i, Module.End R (G i)}

theorem vanishesBelow_piMap_iff (T : ∀ i, F i →ₗ[R] G i) :
    VanishesBelow n (LinearMap.piMap D₁) (LinearMap.piMap D₂) (LinearMap.piMap T) ↔
      ∀ i, VanishesBelow n (D₁ i) (D₂ i) (T i) := by
  classical
  refine ⟨fun h i => ?_,
    fun h => ⟨(piMap_intertwine_iff D₁ D₂ T).mpr fun i => (h i).intertwine, fun k hk => ?_⟩⟩
  · have hc1 : LinearMap.single R F i ∘ₗ D₁ i = LinearMap.piMap D₁ ∘ₗ LinearMap.single R F i :=
      LinearMap.ext fun v => funext fun j => by
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [Pi.single_eq_of_ne hji]
    have hc2 : LinearMap.proj i ∘ₗ LinearMap.piMap D₂ = D₂ i ∘ₗ LinearMap.proj i :=
      LinearMap.ext fun _ => rfl
    exact (LinearMap.ext fun _ => by simp :
      LinearMap.proj i ∘ₗ LinearMap.piMap T ∘ₗ LinearMap.single R F i = T i) ▸
      (h.comp_right hc1).comp_left hc2
  · refine LinearMap.ext fun z => (BottomLayer.piEquiv D₂ k).injective (funext fun i => ?_)
    rw [LinearMap.zero_apply, map_zero, Pi.zero_apply]
    induction z using Submodule.Quotient.induction_on with | _ x =>
    exact LinearMap.congr_fun ((h i).bottomLayer_eq_zero k hk)
      ((BottomLayer.piEquiv D₁ k) (Submodule.Quotient.mk x) i)

theorem vanishesBelow_directSum_iff (T : ∀ i, F i →ₗ[R] G i) :
    VanishesBelow n (DirectSum.lmap D₁) (DirectSum.lmap D₂) (DirectSum.lmap T) ↔
      ∀ i, VanishesBelow n (D₁ i) (D₂ i) (T i) := by
  classical
  have hcomp₁ : ∀ i, DirectSum.component R ι F i ∘ₗ DirectSum.lmap D₁ =
      D₁ i ∘ₗ DirectSum.component R ι F i := fun i => LinearMap.ext fun v => by
    simp [← DirectSum.apply_eq_component]
  have hcomp₂ : ∀ i, DirectSum.component R ι G i ∘ₗ DirectSum.lmap D₂ =
      D₂ i ∘ₗ DirectSum.component R ι G i := fun i => LinearMap.ext fun v => by
    simp [← DirectSum.apply_eq_component]
  constructor
  · intro h i
    have hlof₁ : DirectSum.lof R ι F i ∘ₗ D₁ i = DirectSum.lmap D₁ ∘ₗ DirectSum.lof R ι F i :=
      LinearMap.ext fun v => by simp
    exact (LinearMap.ext fun v => by simp [← DirectSum.apply_eq_component] :
      DirectSum.component R ι G i ∘ₗ DirectSum.lmap T ∘ₗ DirectSum.lof R ι F i = T i) ▸
      (h.comp_right hlof₁).comp_left (hcomp₂ i)
  · intro h
    have hint : DirectSum.lmap T ∘ₗ DirectSum.lmap D₁ = DirectSum.lmap D₂ ∘ₗ DirectSum.lmap T :=
      DirectSum.linearMap_ext R fun i => LinearMap.ext fun v => by
        simp only [comp_apply, DirectSum.lmap_lof]
        exact congrArg (DirectSum.lof R ι G i) (LinearMap.congr_fun (h i).intertwine v)
    refine ⟨hint, fun k hk => LinearMap.ext fun z =>
      (BottomLayer.directSumEquiv D₂ k).injective (DFinsupp.ext fun i => ?_)⟩
    rw [LinearMap.zero_apply, map_zero, DFinsupp.zero_apply]
    have hds : ∀ y : BottomLayer (DirectSum.lmap D₂) k,
        BottomLayer.directSumEquiv D₂ k y i = BottomLayer.map (hcomp₂ i) k y := fun y => by
      change Layer.equivBottomLayer (D₂ i) k
        (Layer.directSumEquiv D₂ 0 k ((Layer.equivBottomLayer (DirectSum.lmap D₂) k).symm y) i) = _
      rw [Layer.directSumEquiv_apply]
      exact Submodule.Quotient.induction_on _ y fun ⟨_, _⟩ => rfl
    have hcommT : DirectSum.component R ι G i ∘ₗ DirectSum.lmap T =
        T i ∘ₗ DirectSum.component R ι F i := LinearMap.ext fun v => by
      simp [← DirectSum.apply_eq_component]
    rw [hds]
    have heq : BottomLayer.map (hcomp₂ i) k (BottomLayer.map hint k z) =
        BottomLayer.map (h i).intertwine k (BottomLayer.map (hcomp₁ i) k z) :=
      Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ =>
        congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hcommT x))
    rw [heq, (h i).bottomLayer_eq_zero k hk, LinearMap.zero_apply]

end IndexedVanish

end VanishesBelowAPI

section RingIdeal

variable {R M₁ M₂ : Type*} [Ring R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- Negligible morphisms: intertwining maps vanishing on `BottomLayer _ k` for all `k < p - 1`. -/
abbrev IsNegligible (p : ℕ) (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) (T : M₁ →ₗ[R] M₂) :
    Prop :=
  VanishesBelow (p - 1) D₁ D₂ T

/-- Radical morphisms: intertwining maps vanishing on `BottomLayer _ k` for all `k < p`. -/
abbrev IsInRad (p : ℕ) (D₁ : Module.End R M₁) (D₂ : Module.End R M₂) (T : M₁ →ₗ[R] M₂) : Prop :=
  VanishesBelow p D₁ D₂ T

theorem subsingleton_bottomLayer_of_isNegligible_id {p k : ℕ} {D : Module.End R M₁}
    (hid : IsNegligible p D D LinearMap.id) (hk : k < p - 1) :
    Subsingleton (BottomLayer D k) :=
  ⟨fun a b => by
    have ha := LinearMap.congr_fun (hid.bottomLayer_eq_zero k hk) a
    have hb := LinearMap.congr_fun (hid.bottomLayer_eq_zero k hk) b
    simp only [BottomLayer.map_id, id_apply, LinearMap.zero_apply] at ha hb
    exact ha.trans hb.symm⟩

theorem isFreeNilpotent_iff_pow_and_isNegligible_id (D : Module.End R M₁) (p : ℕ) :
    IsFreeNilpotent D p ↔ D ^ p = 0 ∧ IsNegligible p D D LinearMap.id := by
  rw [isFreeNilpotent_iff_subsingleton_bottomLayer]
  exact and_congr_right fun _ =>
    ⟨fun h => VanishesBelow.of_subsingleton_bottomLayer rfl fun k hk => Or.inl (h k hk),
     fun h k hk => subsingleton_bottomLayer_of_isNegligible_id h hk⟩

theorem isNegligible_id_shift_self (R : Type*) [Ring R] (p : ℕ) :
    IsNegligible p (JordanBlock.shift R p) (JordanBlock.shift R p) LinearMap.id :=
  VanishesBelow.of_subsingleton_bottomLayer rfl fun k hk =>
    Or.inl (JordanBlock.subsingleton_bottomLayer R (Or.inr (by omega)))

end RingIdeal

section TraceIdeal

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
  [AddCommGroup V₂] [Module K V₂]

theorem isNegligible_iff_trace_eq_zero {D₁ : Module.End K V₁} {D₂ : Module.End K V₂}
    (hD₁ : D₁ ^ p = 0) {T : V₁ →ₗ[K] V₂} (hT : T ∘ₗ D₁ = D₂ ∘ₗ T) :
    IsNegligible p D₁ D₂ T ↔
      ∀ S : V₂ →ₗ[K] V₁, S ∘ₗ D₂ = D₁ ∘ₗ S → LinearMap.trace K V₁ (S ∘ₗ T) = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨fun hN S hS => ?_, fun htr => ⟨hT, fun k hk => ?_⟩⟩
  · obtain ⟨m, d, hd, e, he⟩ := JordanBlock.exists_jordanDecomposition hD₁
    let F' : Module.End K (∀ i : Fin m, Fin (d i) → K) :=
      e.toLinearMap ∘ₗ (S ∘ₗ T) ∘ₗ e.symm.toLinearMap
    have hF' : IsNegligible p (LinearMap.piMap fun i => JordanBlock.shift K (d i))
        (LinearMap.piMap fun i => JordanBlock.shift K (d i)) F' :=
      (hN.comp_left hS).of_equiv e e he he
    have htrF : LinearMap.trace K V₁ (S ∘ₗ T) = LinearMap.trace K _ F' := by
      symm
      rw [show F' = e.toLinearMap ∘ₗ ((S ∘ₗ T) ∘ₗ e.symm.toLinearMap) from rfl,
        LinearMap.trace_comp_comm', comp_assoc, e.symm_comp, comp_id]
    rw [htrF]
    have hdecomp : F' = ∑ i : Fin m,
        LinearMap.single K (fun j => Fin (d j) → K) i ∘ₗ (LinearMap.proj i ∘ₗ F') :=
      LinearMap.ext fun v => funext fun j => by
        simp only [LinearMap.coe_sum, Finset.sum_apply, comp_apply, LinearMap.single_apply,
          LinearMap.proj_apply]
        rw [Fintype.sum_eq_single j fun k hkj => Pi.single_eq_of_ne (Ne.symm hkj) _,
          Pi.single_eq_same]
    rw [hdecomp, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.trace_comp_comm', comp_assoc]
    let B : Module.End K (Fin (d i) → K) :=
      LinearMap.proj i ∘ₗ F' ∘ₗ LinearMap.single K (fun j => Fin (d j) → K) i
    have hsin : LinearMap.single K (fun j => Fin (d j) → K) i ∘ₗ JordanBlock.shift K (d i) =
        LinearMap.piMap (fun j => JordanBlock.shift K (d j)) ∘ₗ
          LinearMap.single K (fun j => Fin (d j) → K) i :=
      LinearMap.ext fun v => funext fun j => by
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [Pi.single_eq_of_ne hji]
    have hBi : IsNegligible p (JordanBlock.shift K (d i)) (JordanBlock.shift K (d i)) B :=
      (hF'.comp_right hsin).comp_left (LinearMap.ext fun _ => rfl)
    rw [JordanBlock.trace_of_comm_shift K (hd i).1 hBi.intertwine]
    rcases lt_or_eq_of_le (hd i).2 with hlt | heq
    · have h0 := (JordanBlock.bottomLayer_map_shift_eq_zero_iff K (hd i).1 hBi.intertwine).mp
        (hBi.bottomLayer_eq_zero (d i - 1) (by omega))
      rw [h0, mul_zero]
    · rw [show (d i : K) = 0 by rw [heq, CharP.cast_eq_zero K p], zero_mul]
  · by_contra hne
    have hex : ∃ z : BottomLayer D₁ k, BottomLayer.map hT k z ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (LinearMap.ext hall)
    obtain ⟨z, hz⟩ := hex
    induction z using Submodule.Quotient.induction_on with | _ x =>
    obtain ⟨hxker, ⟨y, hyx⟩⟩ := x.2
    have hy0 : (D₁ ^ (k + 1)) y = 0 := by
      rw [pow_succ', Module.End.mul_apply, hyx]
      exact LinearMap.mem_ker.mp hxker
    have hnot : T x.1 ∉ LinearMap.range (D₂ ^ (k + 1)) := fun hmem => hz <|
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨by
        change T x.1 ∈ LinearMap.ker D₂
        rw [LinearMap.mem_ker, ← comp_apply, ← hT, comp_apply,
          LinearMap.mem_ker.mp hxker, map_zero],
        hmem⟩
    obtain ⟨φ, hφne, hφle⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hφ : φ ∘ₗ (D₂ ^ (k + 1)) = 0 :=
      LinearMap.ext fun v => LinearMap.mem_ker.mp (hφle ⟨v, rfl⟩)
    let ι := JordanBlock.ofKerPow y hy0
    let π := JordanBlock.toOfCompPow φ hφ
    have hS : (ι ∘ₗ π) ∘ₗ D₂ = D₁ ∘ₗ (ι ∘ₗ π) := by
      rw [comp_assoc, JordanBlock.toOfCompPow_intertwine, ← comp_assoc,
        JordanBlock.ofKerPow_intertwine, comp_assoc]
    have hcomm : (π ∘ₗ T ∘ₗ ι) ∘ₗ JordanBlock.shift K (k + 1) =
        JordanBlock.shift K (k + 1) ∘ₗ (π ∘ₗ T ∘ₗ ι) := LinearMap.ext fun v => by
      simp only [comp_apply]
      rw [← comp_apply (f := ι), JordanBlock.ofKerPow_intertwine, comp_apply,
        ← comp_apply (f := T), hT, comp_apply, ← comp_apply (f := π),
        JordanBlock.toOfCompPow_intertwine, comp_apply]
    have htr0 := htr (ι ∘ₗ π) hS
    rw [comp_assoc, LinearMap.trace_comp_comm', comp_assoc,
      JordanBlock.trace_of_comm_shift K (Nat.succ_pos k) hcomm] at htr0
    have hval : (π ∘ₗ T ∘ₗ ι) (Pi.single ⟨0, Nat.succ_pos k⟩ 1) ⟨0, Nat.succ_pos k⟩ =
        φ (T x.1) := by
      have hι0 : ι (Pi.single ⟨0, Nat.succ_pos k⟩ 1) = y := by simp [ι]
      simp only [comp_apply, hι0, π, JordanBlock.toOfCompPow, coe_mk, AddHom.coe_mk,
        Nat.sub_zero, Nat.add_sub_cancel]
      exact congrArg φ
        ((LinearMap.congr_fun (Module.End.comp_pow_eq_pow_comp hT k) y).symm.trans
          (congrArg T hyx))
    rw [hval] at htr0
    have hkne : ((k + 1 : ℕ) : K) ≠ 0 := fun h0 =>
      Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega)
        ((CharP.cast_eq_zero_iff K p _).mp h0)
    exact mul_ne_zero hkne hφne htr0

theorem IsNegligible.rTensor {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]
    {D₁ : Module.End K V₁} {D₂ : Module.End K V₂} {D_W : Module.End K W}
    (hD₁ : D₁ ^ p = 0) (hDW : D_W ^ p = 0)
    {T : V₁ →ₗ[K] V₂} (hT : IsNegligible p D₁ D₂ T) :
    IsNegligible p (groupTensor D₁ D_W) (groupTensor D₂ D_W) (T.rTensor W) := by
  have hint : T.rTensor W ∘ₗ groupTensor D₁ D_W = groupTensor D₂ D_W ∘ₗ T.rTensor W := by
    simpa [LinearMap.rTensor] using
      tensorMap_comp_groupTensor hT.intertwine (rfl : LinearMap.id ∘ₗ D_W = D_W ∘ₗ LinearMap.id)
  refine (isNegligible_iff_trace_eq_zero (by
      rw [groupTensor_pow_of_choose_eq_zero (Fact.out : p.Prime).one_le
        (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p)),
        hD₁, hDW, groupTensor_zero_zero])
    hint).mpr fun Φ hΦ => ?_
  rw [trace_partialTrace (Module.finBasis K W) Φ T]
  exact (isNegligible_iff_trace_eq_zero hD₁ hT.intertwine).mp hT _
    (partialTrace_intertwine_of_groupTensor (Module.finBasis K W)
      (IsNilpotent.isUnit_one_add ⟨p, hDW⟩) hΦ)

section QuadIdeal

variable {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁] [Module.Finite K W₁]
  [AddCommGroup W₂] [Module K W₂]
  {D₁ : Module.End K V₁} {D₂ : Module.End K V₂}
  {D_W₁ : Module.End K W₁} {D_W₂ : Module.End K W₂}
  {T : V₁ →ₗ[K] V₂} {S : W₁ →ₗ[K] W₂}

theorem IsNegligible.tensorMap_left (hD₁ : D₁ ^ p = 0) (hDW₁ : D_W₁ ^ p = 0)
    (hT : IsNegligible p D₁ D₂ T) (hS : S ∘ₗ D_W₁ = D_W₂ ∘ₗ S) :
    IsNegligible p (groupTensor D₁ D_W₁) (groupTensor D₂ D_W₂) (TensorProduct.map T S) := by
  have hfac : TensorProduct.map T S = S.lTensor V₂ ∘ₗ T.rTensor W₁ :=
    TensorProduct.ext' fun _ _ => rfl
  have hSl : S.lTensor V₂ ∘ₗ groupTensor D₂ D_W₁ = groupTensor D₂ D_W₂ ∘ₗ S.lTensor V₂ := by
    simpa [LinearMap.lTensor] using
      tensorMap_comp_groupTensor (rfl : LinearMap.id ∘ₗ D₂ = D₂ ∘ₗ LinearMap.id) hS
  exact hfac ▸ (hT.rTensor hD₁ hDW₁).comp_left hSl

theorem IsNegligible.tensorMap_right (hD₁ : D₁ ^ p = 0) (hDW₁ : D_W₁ ^ p = 0)
    (hT : T ∘ₗ D₁ = D₂ ∘ₗ T) (hS : IsNegligible p D_W₁ D_W₂ S) :
    IsNegligible p (groupTensor D₁ D_W₁) (groupTensor D₂ D_W₂) (TensorProduct.map T S) := by
  have hfac : (TensorProduct.comm K W₂ V₂).toLinearMap ∘ₗ TensorProduct.map S T ∘ₗ
      (TensorProduct.comm K W₁ V₁).symm.toLinearMap = TensorProduct.map T S :=
    TensorProduct.ext' fun _ _ => rfl
  exact hfac ▸ (hS.tensorMap_left hDW₁ hD₁ hT).of_equiv
    (TensorProduct.comm K W₁ V₁) (TensorProduct.comm K W₂ V₂)
    (comm_comp_groupTensor D_W₁ D₁) (comm_comp_groupTensor D_W₂ D₂)

end QuadIdeal

end TraceIdeal

section DirectSumLof

variable {R M M₀ ι : Type*} [Ring R] [DecidableEq ι]
  [AddCommGroup M] [Module R M] [AddCommGroup M₀] [Module R M₀]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]

theorem BottomLayer.map_congr {N₀ : Module.End R M₀} {N : Module.End R M} {T₁ T₂ : M₀ →ₗ[R] M}
    (h : T₁ = T₂) (h₁ : T₁ ∘ₗ N₀ = N ∘ₗ T₁) (h₂ : T₂ ∘ₗ N₀ = N ∘ₗ T₂) (k : ℕ) :
    BottomLayer.map h₁ k = BottomLayer.map h₂ k := h ▸ rfl

@[simp]
theorem BottomLayer.directSumEquiv_symm_lof (N : ∀ i, Module.End R (G i)) (k : ℕ) (i : ι)
    (x : BottomLayer (N i) k) :
    (BottomLayer.directSumEquiv N k).symm (DirectSum.lof R ι _ i x) =
      BottomLayer.map (by ext v; simp :
        DirectSum.lof R ι G i ∘ₗ N i = DirectSum.lmap N ∘ₗ DirectSum.lof R ι G i) k x :=
  Submodule.Quotient.induction_on _ x fun ⟨y, hy⟩ => by
    have hmap : (DFinsupp.mapRange.linearEquiv fun j => Layer.equivBottomLayer (N j) k).symm
        (DirectSum.lof R ι _ i (Submodule.Quotient.mk ⟨y, hy⟩)) =
        DirectSum.lof R ι _ i ((Layer.equivBottomLayer (N i) k).symm
          (Submodule.Quotient.mk ⟨y, hy⟩)) :=
      DFinsupp.ext fun j => by
        by_cases hj : j = i
        · subst hj
          simp [DirectSum.lof_eq_of, DFinsupp.mapRange.linearEquiv_symm]
        · simp [DirectSum.lof_eq_of, DFinsupp.mapRange.linearEquiv_symm,
            DirectSum.of_eq_of_ne _ _ _ hj]
    simp only [BottomLayer.directSumEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      hmap, Layer.directSumEquiv_symm_lof]
    rfl

/-- Functorial action of `BottomLayer.equiv e he k ≫ BottomLayer.directSumEquiv N_d k` on a map
`T : M₀ →ₗ[R] M` landing in a single direct-sum summand `i₀`. -/
theorem BottomLayer.equivDirectSum_map_eq_lof {N : Module.End R M} {N₀ : Module.End R M₀}
    {N_d : ∀ i, Module.End R (G i)} (e : M ≃ₗ[R] ⨁ i, G i)
    (he : e.toLinearMap ∘ₗ N = DirectSum.lmap N_d ∘ₗ e.toLinearMap) {i₀ : ι}
    (ePure : G i₀ ≃ₗ[R] M₀) (hPure : ePure.toLinearMap ∘ₗ N_d i₀ = N₀ ∘ₗ ePure.toLinearMap)
    {T : M₀ →ₗ[R] M} (hT : T ∘ₗ N₀ = N ∘ₗ T)
    (heT : ∀ y, e (T y) = DirectSum.lof R ι G i₀ (ePure.symm y))
    (k : ℕ) (z : BottomLayer N₀ k) :
    ((BottomLayer.equiv e he k).trans (BottomLayer.directSumEquiv N_d k))
        (BottomLayer.map hT k z) =
      DirectSum.lof R ι _ i₀ ((BottomLayer.equiv ePure hPure k).symm z) := by
  let eBot := (BottomLayer.equiv e he k).trans (BottomLayer.directSumEquiv N_d k)
  apply eBot.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  refine Submodule.Quotient.induction_on _ z fun ⟨y, hy⟩ => ?_
  have hval : e.symm (DirectSum.lof R ι G i₀ (ePure.symm y)) = T y :=
    e.injective (by rw [LinearEquiv.apply_symm_apply, heT])
  change _ = (BottomLayer.equiv e he k).symm
    ((BottomLayer.directSumEquiv N_d k).symm (DirectSum.lof R ι _ i₀
      ((BottomLayer.equiv ePure hPure k).symm (Submodule.Quotient.mk ⟨y, hy⟩))))
  rw [BottomLayer.directSumEquiv_symm_lof]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hval.symm)

end DirectSumLof

end Module.End
