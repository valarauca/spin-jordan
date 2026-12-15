/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.NilpotentHomology

/-!
# Functoriality of Nilpotent Homology and Split-Quotient Kernel Layers

Ring-level (`[Ring R]`) two-object naturality for Heller shifts, `n`-free resolutions, and
split-quotient kernel bottom layers:
* `Module.End.ShortExact.hellerEquivOfKerLeRange_natural`: two-object naturality of
  `ShortExact.hellerEquivOfKerLeRange` for arbitrary intertwining morphisms `(f_A, f_E, f_B)`.
* `Module.End.FreeResolution.Hom` and `Module.End.FreeResolution.Hom.bottomLayerEquiv_natural`:
  morphisms of `m`-step `n`-free resolutions and naturality of `FreeResolution.bottomLayerEquiv`.
* `Module.End.KerSplitData`: bundled splitting data `E ≃ₗ[R] N × F` (`N_F` `n`-free, `π ∘ₗ N_E = 0`)
  yielding lower-layer vanishing (`subsingleton_bottomLayer` for `j < n - 2`), the canonical
  equivalence `bottomLayerEquiv : BottomLayer kerEnd (n - 2) ≃ₗ[R] Q ⧸ S`, and two-object
  naturality `bottomLayerEquiv_natural` for arbitrary intertwining `(f_E, f_Q)` without requiring
  `f_E` to preserve the splittings.
-/

open LinearMap Module Module.End

namespace Module.End

section HellerNatural

universe u₁ v₁ v₂

variable {R : Type u₁} [Ring R]
  {A₁ B₁ : Type v₁} [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁]
  {N_A₁ : Module.End R A₁} {N_B₁ : Module.End R B₁}
  {A₂ B₂ : Type v₂} [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂]
  {N_A₂ : Module.End R A₂} {N_B₂ : Module.End R B₂}

section ShortExactHom

variable {E₁ : Type*} [AddCommGroup E₁] [Module R E₁] {N_E₁ : Module.End R E₁}
  {E₂ : Type*} [AddCommGroup E₂] [Module R E₂] {N_E₂ : Module.End R E₂}

/-- A morphism `(f_A, f_E, f_B)` between two intertwining short exact sequences over `[Ring R]`. -/
structure ShortExact.Hom
    (S₁ : ShortExact N_A₁ N_E₁ N_B₁) (S₂ : ShortExact N_A₂ N_E₂ N_B₂) where
  f_A : A₁ →ₗ[R] A₂
  f_E : E₁ →ₗ[R] E₂
  f_B : B₁ →ₗ[R] B₂
  intertwine_A : f_A ∘ₗ N_A₁ = N_A₂ ∘ₗ f_A
  intertwine_E : f_E ∘ₗ N_E₁ = N_E₂ ∘ₗ f_E
  intertwine_B : f_B ∘ₗ N_B₁ = N_B₂ ∘ₗ f_B
  comm_i : S₂.i ∘ₗ f_A = f_E ∘ₗ S₁.i
  comm_q : S₂.q ∘ₗ f_E = f_B ∘ₗ S₁.q

/-- Two-object naturality of `ShortExact.hellerEquivOfKerLeRange` over an arbitrary `[Ring R]`. -/
theorem ShortExact.hellerEquivOfKerLeRange_natural
    {S₁ : ShortExact N_A₁ N_E₁ N_B₁} {S₂ : ShortExact N_A₂ N_E₂ N_B₂}
    (φ : ShortExact.Hom S₁ S₂) {m k : ℕ}
    (hpow₁ : N_E₁ ^ (k + m + 2) = 0) (hker₁ : ker (N_E₁ ^ (k + 1)) ≤ range (N_E₁ ^ (m + 1)))
    (hpow₂ : N_E₂ ^ (k + m + 2) = 0) (hker₂ : ker (N_E₂ ^ (k + 1)) ≤ range (N_E₂ ^ (m + 1))) :
    (S₂.hellerEquivOfKerLeRange hpow₂ hker₂).toLinearMap ∘ₗ BottomLayer.map φ.intertwine_B m =
      BottomLayer.map φ.intertwine_A k ∘ₗ (S₁.hellerEquivOfKerLeRange hpow₁ hker₁).toLinearMap := by
  refine LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨b, hbk, y, hy⟩ => ?_
  obtain ⟨e, rfl⟩ := S₁.surjective_q y
  have hqx : S₁.q ((N_E₁ ^ m) e) = b :=
    (LinearMap.congr_fun (comp_pow_eq_pow_comp S₁.intertwine_q m) e).trans hy
  obtain ⟨a, ha⟩ : N_E₁ ((N_E₁ ^ m) e) ∈ range S₁.i := by
    rw [S₁.range_i_eq_ker_q, mem_ker, ← comp_apply, S₁.intertwine_q, comp_apply, hqx,
      mem_ker.mp hbk]
  have haA₁ : (N_A₁ ^ k) a ∈ ker N_A₁ ⊓ range (N_A₁ ^ k) :=
    ⟨mem_ker.mpr <| S₁.injective_i <| by
      rw [map_zero, ← comp_apply, S₁.intertwine_i, comp_apply, ← comp_apply (f := S₁.i),
        comp_pow_eq_pow_comp S₁.intertwine_i k, comp_apply, ha, ← Module.End.mul_apply,
        ← Module.End.mul_apply, ← pow_succ', ← pow_succ, ← Module.End.mul_apply, ← pow_add,
        show k + 1 + 1 + m = k + m + 2 by omega, hpow₁, LinearMap.zero_apply], ⟨a, rfl⟩⟩
  have hpowA : φ.f_A ((N_A₁ ^ k) a) = (N_A₂ ^ k) (φ.f_A a) :=
    LinearMap.congr_fun (comp_pow_eq_pow_comp φ.intertwine_A k) a
  have ha₂ : S₂.i (φ.f_A a) = N_E₂ (φ.f_E ((N_E₁ ^ m) e)) :=
    (LinearMap.congr_fun φ.comm_i a).trans
      ((congrArg φ.f_E ha).trans (LinearMap.congr_fun φ.intertwine_E _))
  have haA₂ : (N_A₂ ^ k) (φ.f_A a) ∈ ker N_A₂ ⊓ range (N_A₂ ^ k) :=
    ⟨hpowA ▸ mapsTo_ker_pow φ.intertwine_A 1 (by simpa using haA₁.1), ⟨φ.f_A a, rfl⟩⟩
  have hxB₁ : S₁.q ((N_E₁ ^ m) e) ∈ ker N_B₁ ⊓ range (N_B₁ ^ m) := hqx.symm ▸ ⟨hbk, S₁.q e, hy⟩
  have hxB₂ : S₂.q (φ.f_E ((N_E₁ ^ m) e)) ∈ ker N_B₂ ⊓ range (N_B₂ ^ m) :=
    (LinearMap.congr_fun φ.comm_q _).symm ▸
      ⟨mapsTo_ker_pow φ.intertwine_B 1 (by simpa [hqx] using hbk),
        mapsTo_range_pow φ.intertwine_B m hxB₁.2⟩
  have hL : (S₂.hellerEquivOfKerLeRange hpow₂ hker₂)
      (BottomLayer.map φ.intertwine_B m (Submodule.Quotient.mk ⟨b, ⟨hbk, S₁.q e, hy⟩⟩)) =
      Submodule.Quotient.mk ⟨(N_A₂ ^ k) (φ.f_A a), haA₂⟩ :=
    (congrArg (S₂.hellerEquivOfKerLeRange hpow₂ hker₂) (congrArg Submodule.Quotient.mk <|
      Subtype.ext (p := fun v => v ∈ ker N_B₂ ⊓ range (N_B₂ ^ m)) <|
        (congrArg φ.f_B hqx.symm).trans (LinearMap.congr_fun φ.comm_q _).symm)).trans
      (S₂.hellerEquivOfKerLeRange_mk hpow₂ hker₂
        (mapsTo_range_pow φ.intertwine_E m ⟨e, rfl⟩) ha₂ hxB₂ haA₂)
  have hR : (S₁.hellerEquivOfKerLeRange hpow₁ hker₁)
      (Submodule.Quotient.mk ⟨b, ⟨hbk, S₁.q e, hy⟩⟩) =
      Submodule.Quotient.mk ⟨(N_A₁ ^ k) a, haA₁⟩ :=
    (congrArg (S₁.hellerEquivOfKerLeRange hpow₁ hker₁)
      (congrArg Submodule.Quotient.mk (Subtype.ext hqx.symm))).trans
      (S₁.hellerEquivOfKerLeRange_mk hpow₁ hker₁ ⟨e, rfl⟩ ha hxB₁ haA₁)
  simp only [comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hL, hR, BottomLayer.map_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hpowA.symm)

end ShortExactHom

/-- Transport the right endpoint of a `FreeResolution` along an intertwining equivalence. -/
noncomputable def FreeResolution.mapRight {n m : ℕ} {B₁' : Type v₁}
    [AddCommGroup B₁'] [Module R B₁'] {N_B₁' : Module.End R B₁'}
    (res : FreeResolution n m N_A₁ N_B₁) (e : B₁ ≃ₗ[R] B₁')
    (he : e.toLinearMap ∘ₗ N_B₁ = N_B₁' ∘ₗ e.toLinearMap) :
    FreeResolution n m N_A₁ N_B₁' := by
  cases res with
  | zero e₀ he₀ =>
    exact .zero (e₀.trans e) (by
      change (e.toLinearMap ∘ₗ e₀.toLinearMap) ∘ₗ N_A₁ = N_B₁' ∘ₗ (e.toLinearMap ∘ₗ e₀.toLinearMap)
      rw [comp_assoc, he₀, ← comp_assoc, he, comp_assoc])
  | succ tail step hF =>
    exact .succ tail
      { i := step.i, q := e.toLinearMap ∘ₗ step.q, injective_i := step.injective_i,
        surjective_q := e.surjective.comp step.surjective_q,
        exact := fun x => by
          simp only [comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff e e.injective]
          exact step.exact x
        intertwine_i := step.intertwine_i,
        intertwine_q := by
          rw [comp_assoc, step.intertwine_q, ← comp_assoc, he, comp_assoc] } hF

/-- Naturality of `BottomLayer.map` across index rewrites `Submodule.subquotientEquivOfEq`. -/
theorem BottomLayer.subquotientEquivOfEq_natural {f_A : A₁ →ₗ[R] A₂}
    (hfA : f_A ∘ₗ N_A₁ = N_A₂ ∘ₗ f_A) {r₁ r₂ : ℕ} (hr : r₁ = r₂) (w : BottomLayer N_A₁ r₁) :
    (Submodule.subquotientEquivOfEq (by rw [hr]) (by rw [hr])) (BottomLayer.map hfA r₁ w) =
      BottomLayer.map hfA r₂ ((Submodule.subquotientEquivOfEq (by rw [hr]) (by rw [hr])) w) := by
  subst hr
  exact Submodule.Quotient.induction_on _ w fun ⟨_, _⟩ => rfl

/-- A morphism of `m`-step `n`-free resolutions `(f_A, f_B) : res₁ → res₂` over `[Ring R]`. -/
inductive FreeResolution.Hom {n : ℕ} (f_A : A₁ →ₗ[R] A₂) :
    ∀ {m : ℕ} {B₁ : Type v₁} [AddCommGroup B₁] [Module R B₁] {N_B₁ : Module.End R B₁}
      {B₂ : Type v₂} [AddCommGroup B₂] [Module R B₂] {N_B₂ : Module.End R B₂},
      FreeResolution n m N_A₁ N_B₁ → FreeResolution n m N_A₂ N_B₂ → (B₁ →ₗ[R] B₂) → Prop
  | zero {B₁ : Type v₁} {B₂ : Type v₂}
      [AddCommGroup B₁] [AddCommGroup B₂] [Module R B₁] [Module R B₂]
      {N_B₁ : Module.End R B₁} {N_B₂ : Module.End R B₂}
      {e₁ : A₁ ≃ₗ[R] B₁} {he₁ : e₁.toLinearMap ∘ₗ N_A₁ = N_B₁ ∘ₗ e₁.toLinearMap}
      {e₂ : A₂ ≃ₗ[R] B₂} {he₂ : e₂.toLinearMap ∘ₗ N_A₂ = N_B₂ ∘ₗ e₂.toLinearMap}
      {f_B : B₁ →ₗ[R] B₂} (hcomm : e₂.toLinearMap ∘ₗ f_A = f_B ∘ₗ e₁.toLinearMap) :
      FreeResolution.Hom f_A (.zero e₁ he₁) (.zero e₂ he₂) f_B
  | succ {m : ℕ} {K₁ F₁ B₁ : Type v₁} {K₂ F₂ B₂ : Type v₂}
      [AddCommGroup K₁] [AddCommGroup F₁] [AddCommGroup B₁]
      [AddCommGroup K₂] [AddCommGroup F₂] [AddCommGroup B₂]
      [Module R K₁] [Module R F₁] [Module R B₁]
      [Module R K₂] [Module R F₂] [Module R B₂]
      {N_K₁ : Module.End R K₁} {N_F₁ : Module.End R F₁} {N_B₁ : Module.End R B₁}
      {N_K₂ : Module.End R K₂} {N_F₂ : Module.End R F₂} {N_B₂ : Module.End R B₂}
      {tail₁ : FreeResolution n m N_A₁ N_K₁} {step₁ : ShortExact N_K₁ N_F₁ N_B₁}
      {hF₁ : IsFreeNilpotent N_F₁ n}
      {tail₂ : FreeResolution n m N_A₂ N_K₂} {step₂ : ShortExact N_K₂ N_F₂ N_B₂}
      {hF₂ : IsFreeNilpotent N_F₂ n}
      (φ : ShortExact.Hom step₁ step₂)
      (htail : FreeResolution.Hom f_A tail₁ tail₂ φ.f_A) :
      FreeResolution.Hom f_A (.succ tail₁ step₁ hF₁) (.succ tail₂ step₂ hF₂) φ.f_B

/-- Transport a `FreeResolution.Hom` along intertwining right-endpoint equivalences. -/
theorem FreeResolution.Hom.mapRight {n m : ℕ}
    {B₁' : Type v₁} [AddCommGroup B₁'] [Module R B₁'] {N_B₁' : Module.End R B₁'}
    {B₂' : Type v₂} [AddCommGroup B₂'] [Module R B₂'] {N_B₂' : Module.End R B₂'}
    {res₁ : FreeResolution n m N_A₁ N_B₁} {res₂ : FreeResolution n m N_A₂ N_B₂}
    {e₁ : B₁ ≃ₗ[R] B₁'} {he₁ : e₁.toLinearMap ∘ₗ N_B₁ = N_B₁' ∘ₗ e₁.toLinearMap}
    {e₂ : B₂ ≃ₗ[R] B₂'} {he₂ : e₂.toLinearMap ∘ₗ N_B₂ = N_B₂' ∘ₗ e₂.toLinearMap}
    {f_A : A₁ →ₗ[R] A₂} {f_B : B₁ →ₗ[R] B₂} {f_B' : B₁' →ₗ[R] B₂'}
    (h : FreeResolution.Hom f_A res₁ res₂ f_B)
    (hsq : e₂.toLinearMap ∘ₗ f_B = f_B' ∘ₗ e₁.toLinearMap)
    (hfB' : f_B' ∘ₗ N_B₁' = N_B₂' ∘ₗ f_B') :
    FreeResolution.Hom f_A (res₁.mapRight e₁ he₁) (res₂.mapRight e₂ he₂) f_B' := by
  cases h with
  | zero hcomm =>
    exact .zero (by
      change (e₂.toLinearMap ∘ₗ _) ∘ₗ f_A = f_B' ∘ₗ (e₁.toLinearMap ∘ₗ _)
      rw [comp_assoc, hcomm, ← comp_assoc, hsq, comp_assoc])
  | succ φ htail =>
    exact .succ
      { f_A := φ.f_A, f_E := φ.f_E, f_B := f_B'
        intertwine_A := φ.intertwine_A, intertwine_E := φ.intertwine_E, intertwine_B := hfB'
        comm_i := φ.comm_i
        comm_q := by
          change (e₂.toLinearMap ∘ₗ _) ∘ₗ φ.f_E = f_B' ∘ₗ (e₁.toLinearMap ∘ₗ _)
          rw [comp_assoc, φ.comm_q, ← comp_assoc, hsq, comp_assoc] } htail

/-- Naturality of `FreeResolution.bottomLayerEquiv` for any morphism of `n`-free resolutions. -/
theorem FreeResolution.Hom.bottomLayerEquiv_natural {n m : ℕ}
    {res₁ : FreeResolution n m N_A₁ N_B₁} {res₂ : FreeResolution n m N_A₂ N_B₂}
    {f_A : A₁ →ₗ[R] A₂} {f_B : B₁ →ₗ[R] B₂}
    (hfA : f_A ∘ₗ N_A₁ = N_A₂ ∘ₗ f_A) (hfB : f_B ∘ₗ N_B₁ = N_B₂ ∘ₗ f_B)
    (h : FreeResolution.Hom f_A res₁ res₂ f_B) {k : ℕ} (hk : k < n - 1) :
    (res₂.bottomLayerEquiv hk).toLinearMap ∘ₗ BottomLayer.map hfB k =
      BottomLayer.map hfA (if Even m then k else n - 2 - k) ∘ₗ
        (res₁.bottomLayerEquiv hk).toLinearMap := by
  induction h generalizing k with
  | zero hcomm =>
    rename_i e₁ _ e₂ _ f_B'
    have hsym : e₂.symm.toLinearMap ∘ₗ f_B' = f_A ∘ₗ e₁.symm.toLinearMap :=
      LinearMap.ext fun b =>
        e₂.injective (by simpa using (LinearMap.congr_fun hcomm (e₁.symm b)).symm)
    exact LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ =>
      congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hsym x))
  | @succ m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail₁ step₁ hF₁ tail₂ step₂ hF₂
      φ htail ih =>
    have hpow₁ := (show n - 2 - k + k + 2 = n by omega).symm ▸ hF₁.pow_eq_zero
    have hker₁ :=
      (show k + 1 = n - (n - 2 - k + 1) by omega).symm ▸ (hF₁ (n - 2 - k + 1) (by omega)).le
    have hpow₂ := (show n - 2 - k + k + 2 = n by omega).symm ▸ hF₂.pow_eq_zero
    have hker₂ :=
      (show k + 1 = n - (n - 2 - k + 1) by omega).symm ▸ (hF₂ (n - 2 - k + 1) (by omega)).le
    have hstep := ShortExact.hellerEquivOfKerLeRange_natural φ (m := k) (k := n - 2 - k)
      hpow₁ hker₁ hpow₂ hker₂
    have hpar : (if Even (m' + 1) then k else n - 2 - k) =
        if Even m' then n - 2 - k else n - 2 - (n - 2 - k) := by
      rcases Nat.even_or_odd m' with hm' | hm'
      · simp [hm', Nat.even_add_one]
      · simp [Nat.not_even_iff_odd.mpr hm', Nat.even_add_one]
        omega
    refine LinearMap.ext fun z => ?_
    have h1 := LinearMap.congr_fun hstep z
    have h2 := LinearMap.congr_fun (ih φ.intertwine_A (k := n - 2 - k) (by omega))
      ((step₁.hellerEquivOfKerLeRange hpow₁ hker₁) z)
    simp only [comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2
    exact (congrArg (Submodule.subquotientEquivOfEq (by rw [hpar]) (by rw [hpar]))
      ((congrArg (tail₂.bottomLayerEquiv (k := n - 2 - k) (by omega)) h1).trans h2)).trans
      (BottomLayer.subquotientEquivOfEq_natural hfA hpar.symm _)

end HellerNatural

section KerSplit

variable {R E Q N F : Type*} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]

/-- Bundled splitting data over `[Ring R]` identifying `BottomLayer (N_E|_{ker π}) (n - 2)` with
`Q ⧸ S` and vanishing on all lower layers `j < n - 2`. -/
structure KerSplitData (Q N : Type*) [AddCommGroup Q] [Module R Q] [AddCommGroup N] [Module R N]
    (N_E : Module.End R E) (N_F : Module.End R F) (n : ℕ) where
  hn : 2 ≤ n
  hF : IsFreeNilpotent N_F n
  π : E →ₗ[R] Q
  surjective_π : Function.Surjective π
  π_comp_N : π ∘ₗ N_E = 0
  S : Submodule R Q
  e : E ≃ₗ[R] N × F
  intertwine_e : e.toLinearMap ∘ₗ N_E = (0 : Module.End R N).prodMap N_F ∘ₗ e.toLinearMap
  injective_N : Function.Injective (π ∘ₗ e.symm.toLinearMap ∘ₗ inl R N F)
  range_eq : range (π ∘ₗ e.symm.toLinearMap ∘ₗ inl R N F) = S

namespace KerSplitData

variable {N_E : Module.End R E} {N_F : Module.End R F} {n : ℕ} (D : KerSplitData Q N N_E N_F n)

/-- Restriction of `N_E` to `ker D.π`. -/
def kerEnd : Module.End R ↥(ker D.π) :=
  N_E.restrict fun x _ => mem_ker.mpr (LinearMap.congr_fun D.π_comp_N x)

private theorem kerEnd_pow_val (k : ℕ) (y : ↥(ker D.π)) : ((D.kerEnd ^ k) y).1 = (N_E ^ k) y.1 :=
  LinearMap.congr_fun (comp_pow_eq_pow_comp (LinearMap.ext fun _ => rfl :
    (ker D.π).subtype ∘ₗ D.kerEnd = N_E ∘ₗ (ker D.π).subtype) k) y

private theorem e_apply_pow {k : ℕ} (hk : 1 ≤ k) (x : E) :
    D.e ((N_E ^ k) x) = (0, (N_F ^ k) (D.e x).2) := by
  have hprod : ((0 : Module.End R N).prodMap N_F) ^ k = (0 : Module.End R N).prodMap (N_F ^ k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simp
      · rw [pow_succ, ih hk', pow_succ, Module.End.mul_eq_comp]
        exact LinearMap.ext fun _ => by simp
  simpa [hprod] using LinearMap.congr_fun (comp_pow_eq_pow_comp D.intertwine_e k) x

private theorem pow_mem_ker_π {k : ℕ} (hk : 1 ≤ k) (x : E) : (N_E ^ k) x ∈ ker D.π :=
  mem_ker.mpr <| by
    rw [← Nat.sub_add_cancel hk, pow_succ', Module.End.mul_apply]
    exact LinearMap.congr_fun D.π_comp_N _

private theorem exists_split_of_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {x : E}
    (hx : (N_E ^ k) x = 0) :
    ∃ (a : N) (w : E), x = D.e.symm (a, 0) + (N_E ^ (n - k)) w := by
  have hb : (D.e x).2 ∈ ker (N_F ^ k) := mem_ker.mpr <| by
    simpa [hx] using (congrArg Prod.snd (D.e_apply_pow hk x)).symm
  obtain ⟨y, hy⟩ := (D.hF k hkn.le).le hb
  refine ⟨(D.e x).1, D.e.symm (0, y), D.e.injective ?_⟩
  rw [map_add, D.e.apply_symm_apply, D.e_apply_pow (by omega), D.e.apply_symm_apply]
  exact Prod.ext (by simp) (by simp [hy])

private theorem pow_sub_one_mem (x : E) :
    (⟨(N_E ^ (n - 1)) x, D.pow_mem_ker_π (by have := D.hn; omega) x⟩ : ↥(ker D.π)) ∈
      ker D.kerEnd ⊓ range (D.kerEnd ^ (n - 2)) :=
  ⟨mem_ker.mpr <| Subtype.ext <| D.e.injective <| by
    change D.e (N_E ((N_E ^ (n - 1)) x)) = D.e 0
    rw [← Module.End.mul_apply, ← pow_succ', show n - 1 + 1 = n by have := D.hn; omega,
      D.e_apply_pow (by have := D.hn; omega), D.hF.pow_eq_zero, LinearMap.zero_apply, map_zero]
    rfl,
   ⟨⟨N_E x, mem_ker.mpr (LinearMap.congr_fun D.π_comp_N x)⟩, Subtype.ext <| by
    rw [D.kerEnd_pow_val, ← Module.End.mul_apply, ← pow_succ,
      show n - 2 + 1 = n - 1 by have := D.hn; omega]⟩⟩

private theorem exists_pow_of_mem_ker (z : ↥(ker D.π)) (hz : z ∈ ker D.kerEnd) :
    ∃ w : E, z.1 = (N_E ^ (n - 1)) w := by
  have hNx : (N_E ^ 1) z.1 = 0 := by
    rw [pow_one]
    exact congrArg Subtype.val (mem_ker.mp hz)
  obtain ⟨a, w, hzw⟩ := D.exists_split_of_pow_eq_zero (k := 1) le_rfl (by have := D.hn; omega) hNx
  have ha0 : a = 0 := D.injective_N <| by
    have hπ := congrArg D.π hzw
    rw [mem_ker.mp z.2, map_add, mem_ker.mp (D.pow_mem_ker_π (by have := D.hn; omega) w),
      add_zero] at hπ
    simpa [← Prod.zero_eq_mk] using hπ.symm
  exact ⟨w, by simpa [ha0, ← Prod.zero_eq_mk] using hzw⟩

/-- All lower bottom layers `j < n - 2` of `N_E|_{ker π}` vanish over `[Ring R]`. -/
theorem subsingleton_bottomLayer {j : ℕ} (hj : j < n - 2) :
    Subsingleton (BottomLayer D.kerEnd j) :=
  (BottomLayer.subsingleton_iff D.kerEnd j).mpr fun z ⟨hz, _⟩ => by
    obtain ⟨w, hw⟩ := D.exists_pow_of_mem_ker z hz
    exact (iterateRange D.kerEnd).mono (by omega) <|
      (show (⟨(N_E ^ (n - 1)) w, _⟩ : ↥(ker D.π)) = z from Subtype.ext hw.symm) ▸
        (D.pow_sub_one_mem w).2

private def psi : E →ₗ[R] BottomLayer D.kerEnd (n - 2) :=
  Submodule.mkQ _ ∘ₗ (((N_E ^ (n - 1)).codRestrict (ker D.π)
    (D.pow_mem_ker_π (by have := D.hn; omega))).codRestrict _ D.pow_sub_one_mem)

private theorem surjective_psi : Function.Surjective D.psi := fun q =>
  Submodule.Quotient.induction_on _ q fun ⟨z, hz, _⟩ =>
    let ⟨w, hw⟩ := D.exists_pow_of_mem_ker z hz
    ⟨w, congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext hw.symm))⟩

/-- Canonical ring-level equivalence `BottomLayer (N_E|_{ker π}) (n - 2) ≃ₗ[R] Q ⧸ D.S`
(uniform for all `n ≥ 2`). -/
noncomputable def bottomLayerEquiv : BottomLayer D.kerEnd (n - 2) ≃ₗ[R] (Q ⧸ D.S) := by
  have hker : ker D.psi = ker (D.S.mkQ ∘ₗ D.π) := by
    ext x
    rw [mem_ker, mem_ker, comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (Submodule.Quotient.mk _ : BottomLayer D.kerEnd (n - 2)) = 0 ↔ D.π x ∈ D.S
    rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_inf, show n - 2 + 1 = n - 1 by have := D.hn; omega]
    refine ⟨fun ⟨_, z, hz⟩ => ?_, fun hxS => ?_⟩
    · obtain ⟨a, w, hxz⟩ := D.exists_split_of_pow_eq_zero (k := n - 1) (x := x - z.1)
        (by have := D.hn; omega) (by have := D.hn; omega) (by
          rw [map_sub, ← D.kerEnd_pow_val (n - 1) z, congrArg Subtype.val hz]
          exact sub_self _)
      have hπ := congrArg D.π hxz
      rw [map_sub, mem_ker.mp z.2, sub_zero, map_add,
        mem_ker.mp (D.pow_mem_ker_π (by have := D.hn; omega) w), add_zero] at hπ
      exact D.range_eq ▸ ⟨a, hπ.symm⟩
    · obtain ⟨a, ha⟩ := D.range_eq.symm ▸ hxS
      have ha' : D.π (D.e.symm (a, 0)) = D.π x := ha
      let z : ↥(ker D.π) := ⟨x - D.e.symm (a, 0), mem_ker.mpr (by rw [map_sub, ha', sub_self])⟩
      refine ⟨(D.pow_sub_one_mem x).1, z, Subtype.ext (D.e.injective ?_)⟩
      change D.e (((D.kerEnd ^ (n - 1)) z).1) = D.e ((N_E ^ (n - 1)) x)
      rw [D.kerEnd_pow_val (n - 1) z, D.e_apply_pow (by have := D.hn; omega),
        D.e_apply_pow (by have := D.hn; omega)]
      simp [z]
  exact (D.psi.quotKerEquivOfSurjective D.surjective_psi).symm.trans <|
    (Submodule.quotEquivOfEq _ _ hker).trans <|
      (D.S.mkQ ∘ₗ D.π).quotKerEquivOfSurjective ((Submodule.mkQ_surjective D.S).comp D.surjective_π)

private theorem bottomLayerEquiv_psi (x : E) :
    D.bottomLayerEquiv (D.psi x) = Submodule.Quotient.mk (D.π x) := by
  unfold bottomLayerEquiv
  dsimp only [LinearEquiv.trans_apply]
  rw [show (D.psi.quotKerEquivOfSurjective D.surjective_psi).symm (D.psi x) =
      Submodule.Quotient.mk x from
    (D.psi.quotKerEquivOfSurjective D.surjective_psi).injective (by simp),
    Submodule.quotEquivOfEq_mk]
  rfl

/-- Quotient identification `BottomLayer D.kerEnd (n - 2) ≃ₗ[R] T` given any surjection
`q : Q →ₗ[R] T` with `D.S = ker q`. -/
noncomputable def bottomLayerQuotEquiv {T : Type*} [AddCommGroup T] [Module R T]
    {q : Q →ₗ[R] T} (hq : Function.Surjective q) (hS : D.S = ker q) :
    BottomLayer D.kerEnd (n - 2) ≃ₗ[R] T :=
  D.bottomLayerEquiv.trans ((Submodule.quotEquivOfEq _ _ hS).trans (q.quotKerEquivOfSurjective hq))

section TwoKerSplit

variable {E₂ Q₂ N₂ F₂ : Type*}
  [AddCommGroup E₂] [Module R E₂] [AddCommGroup Q₂] [Module R Q₂]
  [AddCommGroup N₂] [Module R N₂] [AddCommGroup F₂] [Module R F₂]
  {N_E₂ : Module.End R E₂} {N_F₂ : Module.End R F₂}

/-- Two-object naturality of `KerSplitData.bottomLayerEquiv` for arbitrary intertwining
`(f_E : E₁ →ₗ[R] E₂, f_Q : Q₁ →ₗ[R] Q₂)` over `[Ring R]` — without requiring `f_E` to preserve
the splittings `e₁, e₂`. -/
theorem bottomLayerEquiv_natural (D₂ : KerSplitData Q₂ N₂ N_E₂ N_F₂ n)
    {f_E : E →ₗ[R] E₂} {f_Q : Q →ₗ[R] Q₂}
    (hfN : f_E ∘ₗ N_E = N_E₂ ∘ₗ f_E) (hπf : D₂.π ∘ₗ f_E = f_Q ∘ₗ D.π)
    (hS : D.S ≤ D₂.S.comap f_Q) :
    let hmaps : ∀ x ∈ ker D.π, f_E x ∈ ker D₂.π := fun x hx =>
      mem_ker.mpr <| by simpa [mem_ker.mp hx] using LinearMap.congr_fun hπf x
    let hint : f_E.restrict hmaps ∘ₗ D.kerEnd = D₂.kerEnd ∘ₗ f_E.restrict hmaps :=
      LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hfN x.1)
    D₂.bottomLayerEquiv.toLinearMap ∘ₗ BottomLayer.map hint (n - 2) =
      Submodule.mapQ D.S D₂.S f_Q hS ∘ₗ D.bottomLayerEquiv.toLinearMap := by
  intro hmaps hint
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := D.surjective_psi z
  have hmap : BottomLayer.map hint (n - 2) (D.psi x) = D₂.psi (f_E x) :=
    congrArg Submodule.Quotient.mk
      (Subtype.ext (Subtype.ext (LinearMap.congr_fun (comp_pow_eq_pow_comp hfN (n - 1)) x)))
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, hmap, D.bottomLayerEquiv_psi,
    D₂.bottomLayerEquiv_psi]
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun hπf x)

/-- Two-object naturality of `KerSplitData.bottomLayerQuotEquiv` over `[Ring R]`. -/
theorem bottomLayerQuotEquiv_natural {T₁ T₂ : Type*}
    [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    (D₂ : KerSplitData Q₂ N₂ N_E₂ N_F₂ n)
    {q₁ : Q →ₗ[R] T₁} {q₂ : Q₂ →ₗ[R] T₂}
    (hq₁ : Function.Surjective q₁) (hq₂ : Function.Surjective q₂)
    (hS₁ : D.S = ker q₁) (hS₂ : D₂.S = ker q₂)
    {f_E : E →ₗ[R] E₂} {f_Q : Q →ₗ[R] Q₂} {f_T : T₁ →ₗ[R] T₂}
    (hfN : f_E ∘ₗ N_E = N_E₂ ∘ₗ f_E) (hπf : D₂.π ∘ₗ f_E = f_Q ∘ₗ D.π)
    (hqf : f_T ∘ₗ q₁ = q₂ ∘ₗ f_Q)
    {hmaps : ∀ x ∈ ker D.π, f_E x ∈ ker D₂.π}
    (hint : f_E.restrict hmaps ∘ₗ D.kerEnd = D₂.kerEnd ∘ₗ f_E.restrict hmaps) :
    (D₂.bottomLayerQuotEquiv hq₂ hS₂).toLinearMap ∘ₗ BottomLayer.map hint (n - 2) =
      f_T ∘ₗ (D.bottomLayerQuotEquiv hq₁ hS₁).toLinearMap := by
  have hS : D.S ≤ D₂.S.comap f_Q := fun x hx => by
    rw [Submodule.mem_comap, hS₂, mem_ker]
    rw [hS₁, mem_ker] at hx
    have h := LinearMap.congr_fun hqf x
    simp only [comp_apply, hx, map_zero] at h
    exact h.symm
  have hker := D.bottomLayerEquiv_natural D₂ hfN hπf hS
  refine LinearMap.ext fun z => ?_
  have hz := LinearMap.congr_fun hker z
  simp only [bottomLayerQuotEquiv, comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply] at hz ⊢
  rw [hz]
  refine Submodule.Quotient.induction_on _ (D.bottomLayerEquiv z) fun x => ?_
  simp only [Submodule.mapQ_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact (LinearMap.congr_fun hqf x).symm

end TwoKerSplit

end KerSplitData

end KerSplit

/-- Given surjective `π : E →ₗ[R] B` intertwining `N_E` with `N_B` and `Φ_B ∘ₗ π = Φ_E`, build
the canonical short exact sequence `0 → (ker π, N_E) → (ker Φ_E, N_E) → (ker Φ_B, N_B) → 0`. -/
def ShortExact.kerOfComp {R E B P : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [AddCommGroup B] [Module R B] [AddCommGroup P] [Module R P]
    {N_E : Module.End R E} {N_B : Module.End R B}
    {π : E →ₗ[R] B} (hπ_surj : Function.Surjective π) (hπ_int : π ∘ₗ N_E = N_B ∘ₗ π)
    {Φ_E : E →ₗ[R] P} {Φ_B : B →ₗ[R] P} (hfac : Φ_B ∘ₗ π = Φ_E)
    {hE : ∀ x ∈ LinearMap.ker Φ_E, N_E x ∈ LinearMap.ker Φ_E}
    {hB : ∀ x ∈ LinearMap.ker Φ_B, N_B x ∈ LinearMap.ker Φ_B}
    {hK : ∀ x ∈ LinearMap.ker π, N_E x ∈ LinearMap.ker π} :
    ShortExact (N_E.restrict hK) (N_E.restrict hE) (N_B.restrict hB) where
  i := (LinearMap.ker π).subtype.codRestrict _ fun x => LinearMap.mem_ker.mpr <| by
    rw [← hfac, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.mem_ker.mp x.2, map_zero]
  q := (π ∘ₗ (LinearMap.ker Φ_E).subtype).codRestrict _ fun x => LinearMap.mem_ker.mpr <| by
    rw [LinearMap.comp_apply, Submodule.coe_subtype, ← LinearMap.comp_apply, hfac]
    exact LinearMap.mem_ker.mp x.2
  injective_i := fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)
  surjective_q := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hπ_surj y
    exact ⟨⟨x, LinearMap.mem_ker.mpr <| by
      rw [← hfac, LinearMap.comp_apply]; exact LinearMap.mem_ker.mp hy⟩, rfl⟩
  exact := fun ⟨x, _⟩ =>
    ⟨fun h0 => ⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val h0)⟩, rfl⟩,
      fun ⟨⟨y, hy⟩, hxy⟩ => Subtype.ext <| by
        have hval : y = x := congrArg Subtype.val hxy
        subst hval
        exact LinearMap.mem_ker.mp hy⟩
  intertwine_i := LinearMap.ext fun _ => rfl
  intertwine_q := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hπ_int x.1)

end Module.End
