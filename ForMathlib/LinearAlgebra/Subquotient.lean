/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Functoriality of Module Subquotients

This file provides a semilinear functorial API for module subquotients `↥p ⧸ q.submoduleOf p`
over arbitrary rings `[Ring R]` and ring homomorphisms `σ : R →+* R'` (without assuming
`RingHomSurjective σ`).

## Main definitions

* `Submodule.subquotientMap`: the semilinear map
  `↥p ⧸ q.submoduleOf p →ₛₗ[σ] ↥p' ⧸ q'.submoduleOf p'` induced by `T : M →ₛₗ[σ] M'` under the
  sharp hypotheses `p ≤ p'.comap T` and `p ⊓ q ≤ q'.comap T`.
* `Submodule.subquotientEquiv`: the semilinear equivalence on subquotients induced by a
  semilinear equivalence `e : M ≃ₛₗ[σ] M'`, together with `subquotientEquiv_natural`,
  `subquotientEquivOfComap`, and `subquotientEquivOfKerRange`.
* `Submodule.subquotientEquivOfEq`: computable linear equivalence between equal subquotients
  given `p₁ = p₂` and `p₁ ⊓ q₁ = p₂ ⊓ q₂`.
* `Submodule.quotientEquivSubquotientTop`: canonical equivalence `M ⧸ q ≃ₗ[R] ↥⊤ ⧸ q.submoduleOf ⊤`.
* `LinearEquiv.ofSplitExact`: canonical splitting `B ≃ₗ[R] A × C` of a right-split short exact
  sequence with semilinear naturality `LinearEquiv.ofSplitExact_natural`.

## Main results

* `Submodule.subquotientMap_injective_iff`: injectivity criterion `p ⊓ q'.comap T ≤ q`.
* `Submodule.subquotient_subsingleton_iff`: vanishing criterion `p ≤ q`.
-/

namespace Submodule

section Semilinear

variable {R R' M M' : Type*} [Ring R] [Ring R'] [AddCommGroup M] [AddCommGroup M']
  [Module R M] [Module R' M'] {σ : R →+* R'}
  {p q : Submodule R M} {p' q' : Submodule R' M'}

section Map

variable (T : M →ₛₗ[σ] M') (hp : p ≤ p'.comap T) (hq : p ⊓ q ≤ q'.comap T)

/-- The semilinear map on subquotients `↥p ⧸ q.submoduleOf p →ₛₗ[σ] ↥p' ⧸ q'.submoduleOf p'`
induced by `T : M →ₛₗ[σ] M'` mapping `p` into `p'` and `p ⊓ q` into `q'`. -/
def subquotientMap :
    (↥p ⧸ q.submoduleOf p) →ₛₗ[σ] (↥p' ⧸ q'.submoduleOf p') :=
  Submodule.mapQ (q.submoduleOf p) (q'.submoduleOf p')
    (T.restrict fun _ hx => hp hx)
    (fun ⟨_, hx⟩ hxq => hq ⟨hx, hxq⟩)

@[simp]
theorem subquotientMap_mk {x : M} (hx : x ∈ p) :
    subquotientMap T hp hq (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨T x, hp hx⟩ :=
  rfl

theorem subquotientMap_eq_zero_of_le (h0 : p ≤ q'.comap T) :
    subquotientMap T hp hq = 0 :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, hx⟩ =>
    (Submodule.Quotient.mk_eq_zero _).mpr (h0 hx)

theorem subquotientMap_injective_iff :
    Function.Injective (subquotientMap T hp hq) ↔ p ⊓ q'.comap T ≤ q := by
  constructor
  · intro hinj x ⟨hxp, hxq'⟩
    have hmk : subquotientMap T hp hq (Submodule.Quotient.mk ⟨x, hxp⟩) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hxq'
    exact (Submodule.Quotient.mk_eq_zero (q.submoduleOf p)).mp
      (hinj (hmk.trans (map_zero _).symm))
  · intro hle
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    induction z using Submodule.Quotient.induction_on with | _ x =>
    have hxq' : x.1 ∈ q'.comap T :=
      (Submodule.Quotient.mk_eq_zero (q'.submoduleOf p')).mp hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hle ⟨x.2, hxq'⟩)

end Map

@[simp]
theorem subquotientMap_zero
    (hp : p ≤ p'.comap (0 : M →ₛₗ[σ] M'))
    (hq : p ⊓ q ≤ q'.comap (0 : M →ₛₗ[σ] M')) :
    subquotientMap (0 : M →ₛₗ[σ] M') hp hq = 0 :=
  subquotientMap_eq_zero_of_le 0 hp hq fun _ _ => by simp

theorem subquotientMap_add {T₁ T₂ : M →ₛₗ[σ] M'}
    (hp₁ : p ≤ p'.comap T₁) (hq₁ : p ⊓ q ≤ q'.comap T₁)
    (hp₂ : p ≤ p'.comap T₂) (hq₂ : p ⊓ q ≤ q'.comap T₂)
    (hp₁₂ : p ≤ p'.comap (T₁ + T₂)) (hq₁₂ : p ⊓ q ≤ q'.comap (T₁ + T₂)) :
    subquotientMap (T₁ + T₂) hp₁₂ hq₁₂ =
      subquotientMap T₁ hp₁ hq₁ + subquotientMap T₂ hp₂ hq₂ :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl

theorem subquotientMap_neg {T : M →ₛₗ[σ] M'}
    (hp : p ≤ p'.comap T) (hq : p ⊓ q ≤ q'.comap T)
    (hp' : p ≤ p'.comap (-T)) (hq' : p ⊓ q ≤ q'.comap (-T)) :
    subquotientMap (-T) hp' hq' = -subquotientMap T hp hq :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl

theorem subquotientMap_smul {R₁ R₂ N₁ N₂ : Type*} [Ring R₁] [CommRing R₂]
    [AddCommGroup N₁] [AddCommGroup N₂] [Module R₁ N₁] [Module R₂ N₂] {τ : R₁ →+* R₂}
    {p₁ q₁ : Submodule R₁ N₁} {p₂ q₂ : Submodule R₂ N₂} {T : N₁ →ₛₗ[τ] N₂} (c : R₂)
    (hp : p₁ ≤ p₂.comap T) (hq : p₁ ⊓ q₁ ≤ q₂.comap T)
    (hpc : p₁ ≤ p₂.comap (c • T)) (hqc : p₁ ⊓ q₁ ≤ q₂.comap (c • T)) :
    subquotientMap (c • T) hpc hqc = c • subquotientMap T hp hq :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl

section ComapEquiv

variable {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  (f : M →ₛₗ[σ] M') (hf : Function.Surjective f) (p' q' : Submodule R' M')

/-- For any surjective semilinear map `f : M →ₛₗ[σ] M'`, `subquotientMap f` induces a semilinear
equivalence `(p'.comap f) / (q'.comap f) ≃ₛₗ[σ] p' / q'`. -/
noncomputable def comapSubquotientEquiv :
    (↥(p'.comap f) ⧸ (q'.comap f).submoduleOf (p'.comap f)) ≃ₛₗ[σ]
      (↥p' ⧸ q'.submoduleOf p') :=
  LinearEquiv.ofBijective (subquotientMap f le_rfl inf_le_right)
    ⟨(subquotientMap_injective_iff f le_rfl inf_le_right).mpr inf_le_right,
     fun z => Submodule.Quotient.induction_on _ z fun ⟨y, hy⟩ =>
       let ⟨x, hx⟩ := hf y
       ⟨Submodule.Quotient.mk ⟨x, by simpa [hx] using hy⟩,
         congrArg Submodule.Quotient.mk (Subtype.ext hx)⟩⟩

@[simp]
theorem comapSubquotientEquiv_mk {x : M} (hx : x ∈ p'.comap f) :
    comapSubquotientEquiv f hf p' q' (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨f x, hx⟩ :=
  rfl

end ComapEquiv

section Equiv

variable {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  (e : M ≃ₛₗ[σ] M')
  (hp : p ≤ p'.comap e.toLinearMap) (hq : p ⊓ q ≤ q'.comap e.toLinearMap)
  (hp' : p' ≤ p.comap e.symm.toLinearMap) (hq' : p' ⊓ q' ≤ q.comap e.symm.toLinearMap)

/-- The semilinear equivalence on subquotients induced by a semilinear equivalence `e : M ≃ₛₗ[σ] M'`
preserving the numerators and numerator-inter-denominators in both directions. -/
def subquotientEquiv :
    (↥p ⧸ q.submoduleOf p) ≃ₛₗ[σ] (↥p' ⧸ q'.submoduleOf p') :=
  LinearEquiv.ofLinearMap
    (subquotientMap e.toLinearMap hp hq)
    (subquotientMap e.symm.toLinearMap hp' hq')
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => by
      simp [subquotientMap_mk])
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => by
      simp [subquotientMap_mk])

@[simp]
theorem subquotientEquiv_apply (x : ↥p ⧸ q.submoduleOf p) :
    subquotientEquiv e hp hq hp' hq' x = subquotientMap e.toLinearMap hp hq x :=
  rfl

@[simp]
theorem subquotientEquiv_symm_apply (y : ↥p' ⧸ q'.submoduleOf p') :
    (subquotientEquiv e hp hq hp' hq').symm y = subquotientMap e.symm.toLinearMap hp' hq' y :=
  rfl

end Equiv

section EquivOfComap

variable {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- Semilinear equivalence on subquotients induced by `e : M ≃ₛₗ[σ] M'` when `p = p'.comap e`
and `q = q'.comap e`. -/
def subquotientEquivOfComap (e : M ≃ₛₗ[σ] M')
    (hp : p = p'.comap e.toLinearMap) (hq : q = q'.comap e.toLinearMap) :
    (↥p ⧸ q.submoduleOf p) ≃ₛₗ[σ] (↥p' ⧸ q'.submoduleOf p') :=
  subquotientEquiv e hp.le (inf_le_right.trans hq.le)
    (fun _ hy => by rw [Submodule.mem_comap, hp, Submodule.mem_comap]; simpa using hy)
    (fun _ hy => by rw [Submodule.mem_comap, hq, Submodule.mem_comap]; simpa using hy.2)

@[simp]
theorem subquotientEquivOfComap_mk (e : M ≃ₛₗ[σ] M')
    (hp : p = p'.comap e.toLinearMap) (hq : q = q'.comap e.toLinearMap) {x : M} (hx : x ∈ p) :
    subquotientEquivOfComap e hp hq (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨e x, hp.le hx⟩ :=
  rfl

section KerRange

variable {R₁ R₂ R₃ R₄ N N' K K' : Type*}
  [Ring R₁] [Ring R₂] [Ring R₃] [Ring R₄]
  [AddCommGroup N] [Module R₁ N] [AddCommGroup N'] [Module R₂ N']
  [AddCommGroup K] [Module R₃ K] [AddCommGroup K'] [Module R₄ K']
  {ρ : R →+* R₁} {ρ' : R' →+* R₂} {τ : R₃ →+* R} {τ' : R₄ →+* R'}
  [RingHomSurjective τ] [RingHomSurjective τ']
  (φ : M ≃ₛₗ[σ] M') (μ : M →ₛₗ[ρ] N) (δ : K →ₛₗ[τ] M) (μ' : M' →ₛₗ[ρ'] N') (δ' : K' →ₛₗ[τ'] M')
  (hker : LinearMap.ker μ = (LinearMap.ker μ').comap φ.toLinearMap)
  (hrange : LinearMap.range δ = (LinearMap.range δ').comap φ.toLinearMap)

/-- Semilinear transport of `ker μ ⧸ (range δ).submoduleOf (ker μ)` along `φ : M ≃ₛₗ[σ] M'`
to arbitrary target maps `(μ', δ')`. -/
def subquotientEquivOfKerRange :
    (↥(LinearMap.ker μ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker μ)) ≃ₛₗ[σ]
      (↥(LinearMap.ker μ') ⧸ (LinearMap.range δ').submoduleOf (LinearMap.ker μ')) :=
  subquotientEquivOfComap φ hker hrange

@[simp]
theorem subquotientEquivOfKerRange_mk {x : M} (hx : x ∈ LinearMap.ker μ) :
    subquotientEquivOfKerRange φ μ δ μ' δ' hker hrange (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨φ x, hker.le hx⟩ :=
  rfl

end KerRange

end EquivOfComap

section KerRangeComap

theorem ker_eq_comap_ker_of_comp {R₁ R₂ N N' : Type*} [Ring R₁] [Ring R₂]
    [AddCommGroup N] [Module R₁ N] [AddCommGroup N'] [Module R₂ N']
    {ρ₁ : R →+* R₁} {ρ₂ : R' →+* R₂} {ψσ : R₁ →+* R₂} {τ : R →+* R₂}
    [RingHomCompTriple σ ρ₂ τ] [RingHomCompTriple ρ₁ ψσ τ]
    {φ : M →ₛₗ[σ] M'} {μ : M →ₛₗ[ρ₁] N} {μ' : M' →ₛₗ[ρ₂] N'} {ψ : N →ₛₗ[ψσ] N'}
    (h : μ'.comp φ = ψ.comp μ) (hψ : Function.Injective ψ) :
    LinearMap.ker μ = (LinearMap.ker μ').comap φ := by
  ext x
  have hx := LinearMap.congr_fun h x
  simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.comp_apply] at hx ⊢
  rw [hx, map_eq_zero_iff ψ hψ]

theorem range_eq_comap_range_of_comp {R₁ R₂ K K' : Type*} [Ring R₁] [Ring R₂]
    [AddCommGroup K] [Module R₁ K] [AddCommGroup K'] [Module R₂ K']
    {ρ₁ : R₁ →+* R} {ρ₂ : R₂ →+* R'} {ψσ : R₁ →+* R₂} {τ : R₁ →+* R'}
    [RingHomSurjective ρ₁] [RingHomSurjective ρ₂]
    [RingHomCompTriple ρ₁ σ τ] [RingHomCompTriple ψσ ρ₂ τ]
    {φ : M →ₛₗ[σ] M'} {δ : K →ₛₗ[ρ₁] M} {δ' : K' →ₛₗ[ρ₂] M'} {ψ : K →ₛₗ[ψσ] K'}
    (h : φ.comp δ = δ'.comp ψ) (hφ : Function.Injective φ) (hψ : Function.Surjective ψ) :
    LinearMap.range δ = (LinearMap.range δ').comap φ := by
  ext x
  simp only [LinearMap.mem_range, Submodule.mem_comap]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨ψ k, (LinearMap.congr_fun h k).symm⟩
  · rintro ⟨k', hk'⟩
    obtain ⟨k, rfl⟩ := hψ k'
    exact ⟨k, hφ ((LinearMap.congr_fun h k).trans hk')⟩

/-- Semilinear map on `ker μ ⧸ range δ` from intertwining squares `μ' ∘ T = ψ ∘ μ` and
`T ∘ δ = δ' ∘ φ`. -/
def subquotientMapOfKerRange {N N' K K' : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R' N']
    [AddCommGroup K] [Module R K] [AddCommGroup K'] [Module R' K']
    {μ : M →ₗ[R] N} {δ : K →ₗ[R] M} {μ' : M' →ₗ[R'] N'} {δ' : K' →ₗ[R'] M'}
    {ψ : N →ₛₗ[σ] N'} {φ : K →ₛₗ[σ] K'}
    (T : M →ₛₗ[σ] M') (hμ : μ'.comp T = ψ.comp μ) (hδ : T.comp δ = δ'.comp φ) :
    (↥(LinearMap.ker μ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker μ)) →ₛₗ[σ]
      (↥(LinearMap.ker μ') ⧸ (LinearMap.range δ').submoduleOf (LinearMap.ker μ')) :=
  subquotientMap T
    (fun x hx => by
      rw [Submodule.mem_comap, LinearMap.mem_ker, ← LinearMap.comp_apply, hμ,
        LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero])
    (fun _ hx => by
      obtain ⟨k, rfl⟩ := hx.2
      exact ⟨φ k, by rw [← LinearMap.comp_apply, ← hδ, LinearMap.comp_apply]⟩)

end KerRangeComap

end Semilinear

section EquivNaturality

variable {R₁ R₂ R₃ R₄ M₁ M₂ M₃ M₄ : Type*}
  [Ring R₁] [Ring R₂] [Ring R₃] [Ring R₄]
  [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
  [AddCommGroup M₃] [Module R₃ M₃] [AddCommGroup M₄] [Module R₄ M₄]
  {σ₁ : R₁ →+* R₂} {σ₁' : R₂ →+* R₁} [RingHomInvPair σ₁ σ₁'] [RingHomInvPair σ₁' σ₁]
  {σ₂ : R₃ →+* R₄} {σ₂' : R₄ →+* R₃} [RingHomInvPair σ₂ σ₂'] [RingHomInvPair σ₂' σ₂]
  {ρ₁ : R₁ →+* R₃} {ρ₂ : R₂ →+* R₄} {ρ₁₂ : R₁ →+* R₄}
  [RingHomCompTriple ρ₁ σ₂ ρ₁₂] [RingHomCompTriple σ₁ ρ₂ ρ₁₂]
  {p₁ q₁ : Submodule R₁ M₁} {p₂ q₂ : Submodule R₂ M₂}
  {p₃ q₃ : Submodule R₃ M₃} {p₄ q₄ : Submodule R₄ M₄}
  {e₁ : M₁ ≃ₛₗ[σ₁] M₂} {e₂ : M₃ ≃ₛₗ[σ₂] M₄}
  {T₁ : M₁ →ₛₗ[ρ₁] M₃} {T₂ : M₂ →ₛₗ[ρ₂] M₄}
  {hTp₁ : p₁ ≤ p₃.comap T₁} {hTq₁ : p₁ ⊓ q₁ ≤ q₃.comap T₁}
  {hTp₂ : p₂ ≤ p₄.comap T₂} {hTq₂ : p₂ ⊓ q₂ ≤ q₄.comap T₂}

theorem subquotientEquiv_natural
    {hp₁ : p₁ ≤ p₂.comap e₁.toLinearMap} {hq₁ : p₁ ⊓ q₁ ≤ q₂.comap e₁.toLinearMap}
    {hp₁' : p₂ ≤ p₁.comap e₁.symm.toLinearMap} {hq₁' : p₂ ⊓ q₂ ≤ q₁.comap e₁.symm.toLinearMap}
    {hp₂ : p₃ ≤ p₄.comap e₂.toLinearMap} {hq₂ : p₃ ⊓ q₃ ≤ q₄.comap e₂.toLinearMap}
    {hp₂' : p₄ ≤ p₃.comap e₂.symm.toLinearMap} {hq₂' : p₄ ⊓ q₄ ≤ q₃.comap e₂.symm.toLinearMap}
    (h : e₂.toLinearMap.comp T₁ = T₂.comp e₁.toLinearMap) (z : ↥p₁ ⧸ q₁.submoduleOf p₁) :
    subquotientEquiv e₂ hp₂ hq₂ hp₂' hq₂' (subquotientMap T₁ hTp₁ hTq₁ z) =
      subquotientMap T₂ hTp₂ hTq₂ (subquotientEquiv e₁ hp₁ hq₁ hp₁' hq₁' z) :=
  Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun h x))

theorem subquotientEquivOfComap_natural
    {hp₁ : p₁ = p₂.comap e₁.toLinearMap} {hq₁ : q₁ = q₂.comap e₁.toLinearMap}
    {hp₂ : p₃ = p₄.comap e₂.toLinearMap} {hq₂ : q₃ = q₄.comap e₂.toLinearMap}
    (h : e₂.toLinearMap.comp T₁ = T₂.comp e₁.toLinearMap) (z : ↥p₁ ⧸ q₁.submoduleOf p₁) :
    subquotientEquivOfComap e₂ hp₂ hq₂ (subquotientMap T₁ hTp₁ hTq₁ z) =
      subquotientMap T₂ hTp₂ hTq₂ (subquotientEquivOfComap e₁ hp₁ hq₁ z) :=
  subquotientEquiv_natural h z

end EquivNaturality

section Composition

variable {R₁ R₂ R₃ M₁ M₂ M₃ : Type*} [Ring R₁] [Ring R₂] [Ring R₃]
  [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [Module R₁ M₁] [Module R₂ M₂] [Module R₃ M₃]
  {σ₁₂ : R₁ →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₁₃ : R₁ →+* R₃}
  [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]

theorem subquotientMap_comp
    {p₁ q₁ : Submodule R₁ M₁} {p₂ q₂ : Submodule R₂ M₂} {p₃ q₃ : Submodule R₃ M₃}
    {T₁ : M₁ →ₛₗ[σ₁₂] M₂} {T₂ : M₂ →ₛₗ[σ₂₃] M₃}
    (hp₁ : p₁ ≤ p₂.comap T₁) (hq₁ : p₁ ⊓ q₁ ≤ q₂.comap T₁)
    (hp₂ : p₂ ≤ p₃.comap T₂) (hq₂ : p₂ ⊓ q₂ ≤ q₃.comap T₂)
    (hp₁₂ : p₁ ≤ p₃.comap (T₂.comp T₁)) (hq₁₂ : p₁ ⊓ q₁ ≤ q₃.comap (T₂.comp T₁)) :
    (subquotientMap T₂ hp₂ hq₂).comp (subquotientMap T₁ hp₁ hq₁) =
      subquotientMap (T₂.comp T₁) hp₁₂ hq₁₂ :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => rfl

end Composition

section Linear

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

@[simp]
theorem subquotientMap_id {p q : Submodule R M}
    (hp : p ≤ p.comap (LinearMap.id : M →ₗ[R] M))
    (hq : p ⊓ q ≤ q.comap (LinearMap.id : M →ₗ[R] M)) :
    subquotientMap (LinearMap.id : M →ₗ[R] M) hp hq = LinearMap.id :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => rfl

theorem subquotientMap_pow {p q : Submodule R M} {T : Module.End R M}
    (hp : p ≤ p.comap T) (hq : p ⊓ q ≤ q.comap T) (r : ℕ)
    (hp' : p ≤ p.comap (T ^ r)) (hq' : p ⊓ q ≤ q.comap (T ^ r)) :
    subquotientMap T hp hq ^ r = subquotientMap (T ^ r) hp' hq' := by
  have hp_pow : ∀ n, p ≤ p.comap (T ^ n) := by
    intro n
    induction n with
    | zero => exact fun _ hx => hx
    | succ n ih =>
      intro x hx
      simpa [pow_succ, Module.End.mul_apply] using ih (hp hx)
  have hq_pow : ∀ n, p ⊓ q ≤ q.comap (T ^ n) := by
    intro n
    induction n with
    | zero => exact fun _ hx => hx.2
    | succ n ih =>
      intro x hx
      simpa [pow_succ, Module.End.mul_apply] using ih ⟨hp hx.1, hq hx⟩
  induction r with
  | zero =>
    revert hp' hq'
    rw [pow_zero, Module.End.one_eq_id]
    intro hp' hq'
    exact (subquotientMap_id hp' hq').symm
  | succ r ih =>
    revert hp' hq'
    rw [pow_succ, Module.End.mul_eq_comp]
    intro hp' hq'
    rw [pow_succ, Module.End.mul_eq_comp, ih (hp_pow r) (hq_pow r)]
    exact subquotientMap_comp hp hq (hp_pow r) (hq_pow r) hp' hq'

/-- Computable equivalence between equal subquotients, requiring only `p₁ = p₂` and
`p₁ ⊓ q₁ = p₂ ⊓ q₂`. -/
def subquotientEquivOfEq {p₁ q₁ p₂ q₂ : Submodule R M}
    (hp : p₁ = p₂) (hq : p₁ ⊓ q₁ = p₂ ⊓ q₂) :
    (↥p₁ ⧸ q₁.submoduleOf p₁) ≃ₗ[R] (↥p₂ ⧸ q₂.submoduleOf p₂) :=
  subquotientEquiv (LinearEquiv.refl R M)
    (by simpa using hp.le)
    (by simp [hq])
    (by simpa using hp.ge)
    (by simp [← hq])

@[simp]
theorem subquotientEquivOfEq_mk {p₁ q₁ p₂ q₂ : Submodule R M}
    (hp : p₁ = p₂) (hq : p₁ ⊓ q₁ = p₂ ⊓ q₂) {x : M} (hx : x ∈ p₁) :
    subquotientEquivOfEq hp hq (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨x, hp.le hx⟩ :=
  rfl

/-- Canonical equivalence identifying a quotient `M ⧸ q` with the subquotient
`↥(⊤ : Submodule R M) ⧸ q.submoduleOf ⊤`. -/
def quotientEquivSubquotientTop (q : Submodule R M) :
    (M ⧸ q) ≃ₗ[R] (↥(⊤ : Submodule R M) ⧸ q.submoduleOf ⊤) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ q (q.submoduleOf ⊤) Submodule.topEquiv.symm.toLinearMap fun _ hx => hx)
    (Submodule.mapQ (q.submoduleOf ⊤) q Submodule.topEquiv.toLinearMap fun _ hx => hx)
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => rfl)
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => rfl)

@[simp]
theorem quotientEquivSubquotientTop_mk (q : Submodule R M) (x : M) :
    quotientEquivSubquotientTop q (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, trivial⟩ :=
  rfl

theorem subquotient_subsingleton_iff (p q : Submodule R M) :
    Subsingleton (↥p ⧸ q.submoduleOf p) ↔ p ≤ q := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]

end Linear

end Submodule

namespace LinearEquiv

section SplitExact

variable {R A B C : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i : A →ₗ[R] B) (π : B →ₗ[R] C) (s : C →ₗ[R] B)
  (hi : Function.Injective i) (hex : LinearMap.range i = LinearMap.ker π)
  (hsec : π.comp s = LinearMap.id)

/-- Canonical splitting `B ≃ₗ[R] A × C` for any right-split short exact sequence
`0 → A —i→ B —π→ C → 0` with section `s : C →ₗ[R] B`. -/
noncomputable def ofSplitExact : B ≃ₗ[R] A × C :=
  (LinearEquiv.ofBijective (i.coprod s)
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨a, c⟩ h => by
      have hπ := congrArg π h
      have hia : π (i a) = 0 := LinearMap.mem_ker.mp (hex ▸ ⟨a, rfl⟩)
      have hc : c = 0 := by
        simpa [hia, show π (s c) = c from LinearMap.congr_fun hsec c] using hπ
      subst hc
      exact Prod.ext (hi (by simpa using h)) rfl,
     fun b => by
      have hker : b - s (π b) ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub,
          show π (s (π b)) = π b from LinearMap.congr_fun hsec (π b), sub_self]
      obtain ⟨a, ha⟩ := hex.symm ▸ hker
      exact ⟨(a, π b), by simpa using congrArg (· + s (π b)) ha⟩⟩).symm

@[simp]
theorem ofSplitExact_symm_apply (p : A × C) :
    (ofSplitExact i π s hi hex hsec).symm p = i p.1 + s p.2 :=
  rfl

@[simp]
theorem ofSplitExact_apply_i (a : A) :
    ofSplitExact i π s hi hex hsec (i a) = (a, 0) :=
  (ofSplitExact i π s hi hex hsec).symm.injective (by simp)

@[simp]
theorem ofSplitExact_apply_s (c : C) :
    ofSplitExact i π s hi hex hsec (s c) = (0, c) :=
  (ofSplitExact i π s hi hex hsec).symm.injective (by simp)

@[simp]
theorem ofSplitExact_apply_snd (b : B) :
    (ofSplitExact i π s hi hex hsec b).2 = π b := by
  set p := ofSplitExact i π s hi hex hsec b
  have hb : b = i p.1 + s p.2 :=
    ((ofSplitExact i π s hi hex hsec).symm_apply_apply b).symm
  have hia : π (i p.1) = 0 := LinearMap.mem_ker.mp (hex ▸ ⟨p.1, rfl⟩)
  rw [hb, map_add, hia, zero_add]
  exact (LinearMap.congr_fun hsec p.2).symm

/-- Semilinear naturality of `LinearEquiv.ofSplitExact`. -/
theorem ofSplitExact_natural {R' A' B' C' : Type*} [Ring R']
    [AddCommGroup A'] [Module R' A'] [AddCommGroup B'] [Module R' B']
    [AddCommGroup C'] [Module R' C'] {σ : R →+* R'}
    {i' : A' →ₗ[R'] B'} {π' : B' →ₗ[R'] C'} {s' : C' →ₗ[R'] B'}
    (hi' : Function.Injective i') (hex' : LinearMap.range i' = LinearMap.ker π')
    (hsec' : π'.comp s' = LinearMap.id)
    {fA : A →ₛₗ[σ] A'} {fB : B →ₛₗ[σ] B'} {fC : C →ₛₗ[σ] C'}
    (hfi : fB.comp i = i'.comp fA) (hfs : fB.comp s = s'.comp fC) (b : B) :
    ofSplitExact i' π' s' hi' hex' hsec' (fB b) =
      Prod.map fA fC (ofSplitExact i π s hi hex hsec b) := by
  set p := ofSplitExact i π s hi hex hsec b
  apply (ofSplitExact i' π' s' hi' hex' hsec').symm.injective
  rw [LinearEquiv.symm_apply_apply, ofSplitExact_symm_apply,
    show b = i p.1 + s p.2 from ((ofSplitExact i π s hi hex hsec).symm_apply_apply b).symm,
    map_add]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun hfi p.1) (LinearMap.congr_fun hfs p.2)

end SplitExact

end LinearEquiv
