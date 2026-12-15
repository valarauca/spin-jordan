/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.CartierLayer
import Core.ParityClosure
import Core.ShearLayer
import ForMathlib.LinearAlgebra.CyclicModule.TenOpFrobTwist
import ForMathlib.LinearAlgebra.ExteriorAlgebra.PiSplitting
import ForMathlib.LinearAlgebra.ExteriorAlgebra.ShearLayer

/-!
# Shared Prime-Power `cyclicInd` Engine and Exterior Frobenius Layer

Factors the prime-power `cyclicInd` → `tenOp (p ^ r) 1` → `frobTwist` layer equivalence,
`p`-freeness, naturality, and exact `HasLayerParity` characterization
(`PrimePowCyclicAlg.hasLayerParity_tensor_primePow_iff`) into a functorial, universe-polymorphic
`Core.PrimePowCyclicAlg` interface shared by `ExteriorAlgebra` (`exteriorPrimePowCyclicAlg`, here)
and `TruncatedSymmetricAlgebra` (`truncSymPrimePowCyclicAlg` in `Core.TruncSymJordanLayers`).
-/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u v w

section CyclicIndTransport

variable {R : Type u} [CommRing R] {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) (r : ℕ)

private noncomputable def cyclicIndOneUnipEquiv : (Fin (p ^ r) → R) ≃ₗ[R] (Fin (p ^ r) → R) :=
  ((LinearEquiv.piCongrRight fun _ : Fin (p ^ r) =>
      (LinearEquiv.funUnique (Fin 1) R R).symm).trans
    (cyclicIndUnipEquiv R (Nat.one_le_pow r p hp.pos)
      (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r) 1)).trans
    (LinearEquiv.funCongrLeft R R (finCongr (mul_one (p ^ r)).symm))

private theorem cyclicIndOneUnipEquiv_intertwine :
    (cyclicIndOneUnipEquiv (R := R) hp hp0 r).toLinearMap ∘ₗ
        cyclicInd (p ^ r) (1 : Module.End R R) =
      JordanBlock.unip R (p ^ r) ∘ₗ (cyclicIndOneUnipEquiv (R := R) hp hp0 r).toLinearMap := by
  refine trans_intertwine (trans_intertwine ?_ (cyclicIndUnipEquiv_intertwine R
    (Nat.one_le_pow r p hp.pos) (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r) 1)) ?_
  · refine LinearMap.ext fun v => funext fun i => funext fun j => ?_
    have hs1 : JordanBlock.shift R 1 = 0 := by
      simpa using JordanBlock.shift_pow_eq_zero_of_le R (le_refl 1)
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.piCongrRight_apply,
      LinearEquiv.funUnique_symm_apply, cyclicInd_apply, JordanBlock.unip, hs1, add_zero]
    split_ifs <;> rfl
  · refine LinearMap.ext fun v => funext fun i => ?_
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
      JordanBlock.unip, LinearMap.add_apply, Module.End.one_apply]
    by_cases hi : i.1 = 0 <;> simp [hi]

/-- Equivalence `V ⊗[R] (Fin (p ^ r) → R) ≃ₗ[R] (Fin (p ^ r) → V)` intertwining
`1 + (JordanBlock.shift R (p ^ r)).lTensor V` with `cyclicInd (p ^ r) 1`. -/
noncomputable def tensorCyclicIndEquiv (V : Type v) [AddCommGroup V] [Module R V] :
    (V ⊗[R] (Fin (p ^ r) → R)) ≃ₗ[R] (Fin (p ^ r) → V) :=
  (TensorProduct.congr (LinearEquiv.refl R V) (cyclicIndOneUnipEquiv hp hp0 r).symm).trans
    (TensorProduct.piScalarRight R R V (Fin (p ^ r)))

/-- `tensorCyclicIndEquiv` intertwines `1 + shift.lTensor V` with `cyclicInd (p ^ r) 1`. -/
theorem tensorCyclicIndEquiv_intertwine (V : Type v) [AddCommGroup V] [Module R V] :
    (tensorCyclicIndEquiv (R := R) hp hp0 r V).toLinearMap ∘ₗ
        (1 + (JordanBlock.shift R (p ^ r)).lTensor V) =
      cyclicInd (p ^ r) (1 : Module.End R V) ∘ₗ
        (tensorCyclicIndEquiv (R := R) hp hp0 r V).toLinearMap := by
  have hsymm := symm_comp_eq_comp_symm (cyclicIndOneUnipEquiv_intertwine (R := R) hp hp0 r)
  refine TensorProduct.ext' fun v u => funext fun i => ?_
  have hunip : (1 + (JordanBlock.shift R (p ^ r)).lTensor V) (v ⊗ₜ[R] u) =
      v ⊗ₜ[R] JordanBlock.unip R (p ^ r) u := by simp [JordanBlock.unip, TensorProduct.tmul_add]
  have hiu := LinearMap.congr_fun hsymm u
  simp only [comp_apply, LinearEquiv.coe_toLinearMap] at hiu
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, hunip, tensorCyclicIndEquiv,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hiu,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, cyclicInd_apply]
  split_ifs <;> rfl

/-- Naturality of `tensorCyclicIndEquiv` with respect to an arbitrary `f : V₁ →ₗ[R] V₂`. -/
theorem tensorCyclicIndEquiv_natural {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] (f : V₁ →ₗ[R] V₂) :
    (tensorCyclicIndEquiv (R := R) hp hp0 r V₂).toLinearMap ∘ₗ f.rTensor (Fin (p ^ r) → R) =
      (LinearMap.piMap fun _ : Fin (p ^ r) => f) ∘ₗ
        (tensorCyclicIndEquiv (R := R) hp hp0 r V₁).toLinearMap :=
  TensorProduct.ext' fun _ _ => funext fun _ => by
    simp [tensorCyclicIndEquiv, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]

end CyclicIndTransport

/-- Functorial graded algebra supporting prime-power `cyclicInd` splitting into `twistedPerm`
over compositions, shared by `ExteriorAlgebra` and `TruncatedSymmetricAlgebra`. -/
structure PrimePowCyclicAlg (R : Type u) [CommRing R] extends GradedModFunctor.{u, v} R where
  [free : ∀ (V : Type v) [AddCommGroup V] [Module R V] [Module.Free R V] (a : ℕ),
    Module.Free R (obj V a)]
  piEquiv : ∀ (V : Type v) [AddCommGroup V] [Module R V] (n a : ℕ),
    obj (Fin n → V) a ≃ₗ[R]
      ⨁ α : { α : Fin n → ℕ // ∑ i, α i = a }, ⨂[R] i : Fin n, obj V (α.1 i)
  piEquiv_natural : ∀ {V₁ V₂ : Type v} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] (n a : ℕ) (f : V₁ →ₗ[R] V₂),
    (piEquiv V₂ n a).toLinearMap ∘ₗ map a (LinearMap.piMap fun _ : Fin n => f) =
      DirectSum.lmap (fun α => PiTensorProduct.map fun i : Fin n => map (α.1 i) f) ∘ₗ
        (piEquiv V₁ n a).toLinearMap
  fiber : ∀ {V : Type v} [AddCommGroup V] [Module R V] (n a : ℕ), 1 ≤ n →
    ∀ α : { α : Fin n → ℕ // ∑ i, α i = a },
      (⨂[R] i : Fin n, obj V (α.1 i)) →ₗ[R] (⨂[R] i : Fin n, obj V ((extCompPerm n a α).1 i))
  fiber_bijective : ∀ {V : Type v} [AddCommGroup V] [Module R V] (n a : ℕ) (hn : 1 ≤ n) (α),
    Function.Bijective (fiber (V := V) n a hn α)
  cyclicInd_intertwine : ∀ {V : Type v} [AddCommGroup V] [Module R V] (n a : ℕ) (hn : 1 ≤ n),
    (piEquiv V n a).toLinearMap ∘ₗ map a (cyclicInd n (1 : Module.End R V)) =
      twistedPerm (extCompPerm n a) (fiber (V := V) n a hn) ∘ₗ (piEquiv V n a).toLinearMap
  fiber_const_one : ∀ {V : Type v} [AddCommGroup V] [Module R V] {p : ℕ} (hp : p.Prime)
    (_ : (p : R) = 0) (r b : ℕ),
    fiber (V := V) (p ^ r) (p ^ r * b) (Nat.one_le_pow r p hp.pos) ⟨fun _ => b, by simp⟩ =
      tenOp (p ^ r) (1 : Module.End R (obj V b))

attribute [instance] PrimePowCyclicAlg.free

namespace PrimePowCyclicAlg

section Functor

variable {R : Type u} [CommRing R] (A : PrimePowCyclicAlg.{u, v} R)

section SingleModule

variable {V : Type v} [AddCommGroup V] [Module R V]

private noncomputable def diagFwd (n b : ℕ) :
    A.obj (Fin n → V) (n * b) →ₗ[R] ⨂[R] (_ : Fin n), A.obj V b :=
  DirectSum.component R { α : Fin n → ℕ // ∑ i, α i = n * b } _ ⟨fun _ => b, by simp⟩ ∘ₗ
    (A.piEquiv V n (n * b)).toLinearMap

variable {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

theorem map_sub_one_pow_eq_zero {k : ℕ} (a : ℕ)
    {g : Module.End R V} (hg : g ^ (p ^ k) = 1) : (A.map a g - 1) ^ (p ^ k) = 0 :=
  sub_one_pow_eq_zero_of_pow_eq_one _ (Nat.pow_pos hp.pos)
    (fun t ht0 ht => natCast_end_eq_zero_of_natCast_eq_zero
      (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 k t ht0 ht))
    (by rw [← A.map_pow, hg, Module.End.one_eq_id, A.map_id]; rfl)

/-- Ring-level vanishing of `BottomLayer (A.map a (cyclicInd (p ^ r) 1) - 1) j` when
`¬ p ^ r ∣ a` and `¬ p ∣ (j + 1)`, with no `Free`/`Finite` hypothesis on `V`. -/
theorem cyclicInd_subsingleton_of_not_dvd {r a j : ℕ} (ha : ¬ p ^ r ∣ a) (hj : ¬ p ∣ (j + 1)) :
    Subsingleton (BottomLayer (A.map a (cyclicInd (p ^ r) (1 : Module.End R V)) - 1) j) :=
  (BottomLayer.equiv (A.piEquiv V (p ^ r) a) (intertwine_sub_one_iff.mpr
      (A.cyclicInd_intertwine (p ^ r) a (Nat.one_le_pow r p hp.pos))) j).toEquiv.subsingleton_congr
    |>.mpr (twistedPerm_extCompPerm_subsingleton_bottomLayer _ hp hp0
      (A.fiber_bijective (p ^ r) a (Nat.one_le_pow r p hp.pos)) ha hj)

private theorem fiber_const_castEnd (r b : ℕ) :
    castEnd (R := R) (G := fun α : { α : Fin (p ^ r) → ℕ // ∑ i, α i = p ^ r * b } =>
        ⨂[R] i : Fin (p ^ r), A.obj V (α.1 i)) (Subtype.ext rfl)
      (A.fiber (V := V) (p ^ r) (p ^ r * b) (Nat.one_le_pow r p hp.pos) ⟨fun _ => b, by simp⟩) =
      tenOp (p ^ r) (1 : Module.End R (A.obj V b)) :=
  A.fiber_const_one hp hp0 r b

private theorem diagFwd_intertwine (r b : ℕ) :
    A.diagFwd (V := V) (p ^ r) b ∘ₗ
        (A.map (p ^ r * b) (cyclicInd (p ^ r) (1 : Module.End R V)) - 1) =
      (tenOp (p ^ r) (1 : Module.End R (A.obj V b)) - 1) ∘ₗ A.diagFwd (V := V) (p ^ r) b :=
  comp_square (intertwine_sub_one_iff.mpr (A.cyclicInd_intertwine _ _ (Nat.one_le_pow r p hp.pos)))
    (by
      have h := twistedPerm_component_intertwine (extCompPerm (p ^ r) (p ^ r * b))
        (A.fiber (V := V) (p ^ r) (p ^ r * b) (Nat.one_le_pow r p hp.pos))
        ⟨fun _ => b, by simp⟩ (Subtype.ext rfl)
      rwa [A.fiber_const_castEnd hp hp0 r b] at h)

/-- Ring-level diagonal projection equivalence on `BottomLayer _ j` for `¬ p ∣ (j + 1)`. -/
noncomputable def cyclicIndToTenOpEquiv (r b : ℕ) {j : ℕ} (hj : ¬ p ∣ (j + 1)) :
    BottomLayer (A.map (p ^ r * b) (cyclicInd (p ^ r) (1 : Module.End R V)) - 1) j ≃ₗ[R]
      BottomLayer (tenOp (p ^ r) (1 : Module.End R (A.obj V b)) - 1) j :=
  LinearEquiv.ofBijective (BottomLayer.map (A.diagFwd_intertwine (V := V) hp hp0 r b) j) <| by
    have hpos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    have hpow : ∀ α, (extCompPerm (p ^ r) (p ^ r * b) ^ (p ^ r)) α = α := fun α =>
      congrArg (fun e : Equiv.Perm _ => e α) (extCompPerm_pow_self (p ^ r) (p ^ r * b))
    have hbij := twistedPerm_component_bottomLayer_bijective (R := R) (k := j)
      (extCompPerm (p ^ r) (p ^ r * b)) (A.fiber (V := V) (p ^ r) (p ^ r * b) hpos)
      (IsRegularPeriodic.of_pow_prime_pow hp hp0 fun α => ⟨r, hpow α⟩)
      (fun α _ => A.fiber_bijective (p ^ r) (p ^ r * b) hpos α)
      (fun α hne => not_minimalPeriod_dvd_of_pow_prime_pow hp (hpow α) hne hj)
      ⟨fun _ => b, by simp⟩ (Subtype.ext rfl) (fun _ hα => extCompPerm_fixed_eq_const hpos hα)
    let eCast := BottomLayer.equiv (LinearEquiv.refl R (⨂[R] _ : Fin (p ^ r), A.obj V b))
      (intertwine_sub_one_iff.mpr (by simpa using A.fiber_const_castEnd (V := V) hp hp0 r b)) j
    have hfac : (BottomLayer.map (A.diagFwd_intertwine (V := V) hp hp0 r b) j : _ → _) =
        eCast ∘ (BottomLayer.map (twistedPerm_component_intertwine _ _ _ (Subtype.ext rfl)) j) ∘
          (BottomLayer.equiv (A.piEquiv V (p ^ r) (p ^ r * b))
            (intertwine_sub_one_iff.mpr (A.cyclicInd_intertwine (p ^ r) (p ^ r * b) hpos)) j) :=
      funext fun z => z.induction_on fun _ => rfl
    exact hfac ▸ eCast.bijective.comp (hbij.comp (BottomLayer.equiv _ _ j).bijective)

/-- Ring-level vanishing of `BottomLayer (A.map (p ^ r * b) (cyclicInd (p ^ r) 1) - 1) j`
whenever `1 ≤ j` and `¬ p ∣ (j + 1)`, assuming `A.obj V b` is finite free. -/
theorem cyclicInd_subsingleton_bottomLayer {r b j : ℕ}
    [Module.Free R (A.obj V b)] [Module.Finite R (A.obj V b)]
    (hj1 : 1 ≤ j) (hj : ¬ p ∣ (j + 1)) :
    Subsingleton (BottomLayer (A.map (p ^ r * b) (cyclicInd (p ^ r) (1 : Module.End R V)) - 1) j) :=
  have := tenOp_one_subsingleton_bottomLayer (R := R) (W := A.obj V b) (r := r) hp hp0 hj1 hj
  (A.cyclicIndToTenOpEquiv (V := V) hp hp0 r b hj).injective.subsingleton

/-- Ring-level Frobenius-layer equivalence into `frobTwist R (A.obj V b) (p ^ r)`. -/
noncomputable def cyclicIndLayerEquiv (r b : ℕ)
    [Module.Free R (A.obj V b)] [Module.Finite R (A.obj V b)] :
    BottomLayer (A.map (p ^ r * b) (cyclicInd (p ^ r) (1 : Module.End R V)) - 1) 0 ≃ₗ[R]
      TruncatedSymmetricAlgebra.frobTwist R (A.obj V b) (p ^ r) :=
  (A.cyclicIndToTenOpEquiv (V := V) hp hp0 r b (by simpa using hp.not_dvd_one)).trans
    (tenOp_one_bottomLayerEquiv_frobTwist hp hp0 r (A.obj V b))

end SingleModule

section TwoModules

variable {V₁ V₂ : Type v} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- Functorial intertwining of `A.map a g - 1` under any intertwined `f : V₁ →ₗ[R] V₂`. -/
theorem map_intertwine_sub_one {g₁ : Module.End R V₁} {g₂ : Module.End R V₂}
    {f : V₁ →ₗ[R] V₂} (h : f ∘ₗ g₁ = g₂ ∘ₗ f) (a : ℕ) :
    A.map a f ∘ₗ (A.map a g₁ - 1) = (A.map a g₂ - 1) ∘ₗ A.map a f :=
  intertwine_sub_one_iff.mpr <| by rw [← A.map_comp, h, A.map_comp]

/-- Naturality of `A.map a (1 + D.lTensor _)` with respect to `f.rTensor U`. -/
theorem comm_lTensor_rTensor {U : Type v} [AddCommGroup U] [Module R U]
    (a : ℕ) (f : V₁ →ₗ[R] V₂) (D : Module.End R U) :
    A.map a (f.rTensor U) ∘ₗ (A.map a (1 + D.lTensor V₁) - 1) =
      (A.map a (1 + D.lTensor V₂) - 1) ∘ₗ A.map a (f.rTensor U) :=
  A.map_intertwine_sub_one (TensorProduct.ext' fun _ _ => by simp) a

/-- Naturality of `cyclicIndToTenOpEquiv` for an arbitrary linear map `f : V₁ →ₗ[R] V₂` and
every `j` with `¬ p ∣ (j + 1)`, with no `Free`/`Finite` hypotheses. -/
theorem cyclicIndToTenOpEquiv_natural {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) {r b j : ℕ}
    (hj : ¬ p ∣ (j + 1)) (f : V₁ →ₗ[R] V₂) :
    (A.cyclicIndToTenOpEquiv (V := V₂) hp hp0 r b hj).toLinearMap ∘ₗ
        BottomLayer.map
          (A.map_intertwine_sub_one
            (Module.End.piMap_comp_cyclicInd (p ^ r) (f := f) (g := 1) (g' := 1) rfl)
            (p ^ r * b)) j =
      BottomLayer.map
          (intertwine_sub_one_iff.mpr
            (piTensorMap_comp_tenOp (p ^ r) (f := A.map b f) (g₁ := 1) (g₂ := 1)
              (by simp only [Module.End.one_eq_id, comp_id, id_comp]))) j ∘ₗ
        (A.cyclicIndToTenOpEquiv (V := V₁) hp hp0 r b hj).toLinearMap := by
  have hfwd : A.diagFwd (V := V₂) (p ^ r) b ∘ₗ
        A.map (p ^ r * b) (LinearMap.piMap fun _ : Fin (p ^ r) => f) =
      PiTensorProduct.map (fun _ : Fin (p ^ r) => A.map b f) ∘ₗ
        A.diagFwd (V := V₁) (p ^ r) b :=
    comp_square (A.piEquiv_natural (p ^ r) (p ^ r * b) f) <|
      DirectSum.linearMap_ext R fun β => LinearMap.ext fun _ => by
        simp only [comp_apply, DirectSum.lmap_lof, DirectSum.component.of]
        by_cases hβ : β = ⟨fun _ => b, by simp⟩
        · subst hβ; simp
        · simp [hβ]
  exact LinearMap.ext fun z => z.induction_on fun x =>
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hfwd x.1))

end TwoModules

end Functor

section TensorPrimePow

variable {R : Type u} [CommRing R] (A : PrimePowCyclicAlg.{u, u} R)
  {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

/-- Sharp `r = 1` ring-level `p`-freeness of `A.map m (JordanBlock.unip R p) - 1` whenever
`hp : p.Prime`, `(p : R) = 0`, and `¬ p ∣ m`. -/
theorem isFreeNilpotent_unip_prime {m : ℕ} (hm : ¬ p ∣ m) :
    IsFreeNilpotent (A.map m (JordanBlock.unip R p) - 1) p := by
  have hpow : (A.map m (JordanBlock.unip R p) - 1) ^ p = 0 := by
    have hu := JordanBlock.unip_pow_sub_one_of_choose_eq_zero R (d := p) hp.pos
      (by simpa using choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 1)
    rw [JordanBlock.shift_pow_self R p, sub_eq_zero] at hu
    simpa [pow_one] using A.map_sub_one_pow_eq_zero (k := 1) hp hp0 m (by simpa using hu)
  refine (isFreeNilpotent_iff_subsingleton_bottomLayer _ p).mpr ⟨hpow, fun j hj => ?_⟩
  let e0 := A.mapEquiv m (cyclicIndOneUnipEquiv (R := R) hp hp0 1)
  have he := A.map_intertwine_sub_one (cyclicIndOneUnipEquiv_intertwine (R := R) hp hp0 1) m
  exact (pow_one p) ▸ (BottomLayer.equiv e0 he j).toEquiv.subsingleton_congr.mp
    (A.cyclicInd_subsingleton_of_not_dvd (V := R) (r := 1) (a := m) (j := j) hp hp0
      (by simpa using hm) (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega)))

section TensorSingle

variable {V : Type u} [AddCommGroup V] [Module R V]

/-- Bottom-layer transport equivalence identifying `A.obj (V ⊗ J_{p^r}) a` with
`A.obj (Fin (p ^ r) → V) a` under `cyclicInd (p ^ r) 1`. -/
noncomputable def tensorToCyclicIndBottomLayerEquiv (r a j : ℕ) :
    BottomLayer (A.map a (1 + (JordanBlock.shift R (p ^ r)).lTensor V) - 1) j ≃ₗ[R]
      BottomLayer (A.map a (cyclicInd (p ^ r) (1 : Module.End R V)) - 1) j :=
  BottomLayer.equiv (A.mapEquiv a (tensorCyclicIndEquiv (R := R) hp hp0 r V))
    (A.map_intertwine_sub_one (tensorCyclicIndEquiv_intertwine (R := R) hp hp0 r V) a) j

/-- Ring-level vanishing of `BottomLayer (A.map a (1 + shift.lTensor V) - 1) j` when
`¬ p ^ r ∣ a` and `¬ p ∣ (j + 1)`, with no `Free`/`Finite` hypothesis on `V`. -/
theorem subsingleton_bottomLayer_tensor_primePow_of_not_dvd {r a j : ℕ}
    (ha : ¬ p ^ r ∣ a) (hj : ¬ p ∣ (j + 1)) :
    Subsingleton (BottomLayer (A.map a (1 + (JordanBlock.shift R (p ^ r)).lTensor V) - 1) j) :=
  have := A.cyclicInd_subsingleton_of_not_dvd (V := V) hp hp0 ha hj
  (A.tensorToCyclicIndBottomLayerEquiv (V := V) hp hp0 r a j).injective.subsingleton

/-- Ring-level vanishing of `BottomLayer (A.map a (1 + shift.lTensor V) - 1) j` whenever
`¬ p ∣ (j + 1)` and `¬ p ^ r ∣ a ∨ 1 ≤ j`, assuming `A.obj V (a / p ^ r)` is finite free. -/
theorem subsingleton_bottomLayer_tensor_primePow {r a j : ℕ}
    [Module.Free R (A.obj V (a / p ^ r))] [Module.Finite R (A.obj V (a / p ^ r))]
    (hj : ¬ p ∣ (j + 1)) (h : ¬ p ^ r ∣ a ∨ 1 ≤ j) :
    Subsingleton (BottomLayer (A.map a (1 + (JordanBlock.shift R (p ^ r)).lTensor V) - 1) j) := by
  by_cases ha : p ^ r ∣ a
  · obtain ⟨b, rfl⟩ := ha
    have hdiv : p ^ r * b / p ^ r = b := Nat.mul_div_cancel_left b (Nat.pow_pos hp.pos)
    have : Module.Free R (A.obj V b) := hdiv ▸ inferInstance
    have : Module.Finite R (A.obj V b) := hdiv ▸ inferInstance
    have := A.cyclicInd_subsingleton_bottomLayer (V := V) hp hp0 (r := r) (b := b)
      (h.resolve_left (not_not.mpr ⟨b, rfl⟩)) hj
    exact (A.tensorToCyclicIndBottomLayerEquiv (V := V) hp hp0 r (p ^ r * b)
      j).injective.subsingleton
  · exact A.subsingleton_bottomLayer_tensor_primePow_of_not_dvd (V := V) hp hp0 ha hj

/-- Ring-level prime-power Frobenius-layer equivalence for `A.obj (V ⊗ J_{p^r}) (p ^ r * b)`. -/
noncomputable def primePowLayerEquiv (r b : ℕ)
    [Module.Free R (A.obj V b)] [Module.Finite R (A.obj V b)] :
    BottomLayer (A.map (p ^ r * b) (1 + (JordanBlock.shift R (p ^ r)).lTensor V) - 1) 0 ≃ₗ[R]
      TruncatedSymmetricAlgebra.frobTwist R (A.obj V b) (p ^ r) :=
  (A.tensorToCyclicIndBottomLayerEquiv (V := V) hp hp0 r (p ^ r * b) 0).trans
    (A.cyclicIndLayerEquiv (V := V) hp hp0 r b)

end TensorSingle

section TensorTwo

variable {V₁ V₂ : Type u} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- Naturality of `primePowLayerEquiv` for an arbitrary linear map `f : V₁ →ₗ[R] V₂`. -/
theorem primePowLayerEquiv_natural {r b : ℕ}
    [Module.Free R (A.obj V₁ b)] [Module.Finite R (A.obj V₁ b)]
    [Module.Free R (A.obj V₂ b)] [Module.Finite R (A.obj V₂ b)]
    (f : V₁ →ₗ[R] V₂) :
    (A.primePowLayerEquiv (V := V₂) hp hp0 r b).toLinearMap ∘ₗ
        BottomLayer.map (A.comm_lTensor_rTensor (p ^ r * b) f (JordanBlock.shift R (p ^ r))) 0 =
      TruncatedSymmetricAlgebra.frobTwistMap R (p ^ r) (A.map b f) ∘ₗ
        (A.primePowLayerEquiv (V := V₁) hp hp0 r b).toLinearMap :=
  comp_square
    (bottomLayer_equiv_natural _ _ _ _
      (A.comm_lTensor_rTensor (p ^ r * b) f (JordanBlock.shift R (p ^ r)))
      (A.map_intertwine_sub_one
        (Module.End.piMap_comp_cyclicInd (p ^ r) (f := f) (g := 1) (g' := 1) rfl)
        (p ^ r * b))
      (show A.map (p ^ r * b) (tensorCyclicIndEquiv (R := R) hp hp0 r V₂).toLinearMap ∘ₗ
          A.map (p ^ r * b) (f.rTensor (Fin (p ^ r) → R)) =
        A.map (p ^ r * b) (LinearMap.piMap fun _ : Fin (p ^ r) => f) ∘ₗ
          A.map (p ^ r * b) (tensorCyclicIndEquiv (R := R) hp hp0 r V₁).toLinearMap by
        rw [← A.map_comp, tensorCyclicIndEquiv_natural, A.map_comp]) 0)
    (comp_square (A.cyclicIndToTenOpEquiv_natural hp hp0 (by simpa using hp.not_dvd_one) f)
      (tenOp_one_bottomLayerEquiv_frobTwist_natural (R := R) hp hp0 r (A.map b f)))

end TensorTwo

end TensorPrimePow

/-- Exact all-primes, all-prime-powers `HasLayerParity` characterization for any
`PrimePowCyclicAlg.{u, u} K`.

Note: When `¬ p ^ r ∣ a`, every non-`p`-divisible bottom layer vanishes unconditionally via
`subsingleton_bottomLayer_tensor_primePow_of_not_dvd` (so both sides hold). At `p = 2`,
`HasLayerParity 2` inspects only layer `0` (`c = 1`), and `HasParity 2 _ ε` is substantive when
`ε` is even (asserting `2`-freeness on layer `0`). -/
theorem hasLayerParity_tensor_primePow_iff {K : Type u} [Field K] (A : PrimePowCyclicAlg.{u, u} K)
    {V : Type u} [AddCommGroup V] [Module K V] {p r a ε : ℕ}
    [Module.Finite K (A.obj V (a / p ^ r))]
    (hp : p.Prime) (hp0 : (p : K) = 0) {g : Module.End K V} (hg : IsNilpotent (g - 1)) :
    HasLayerParity p
        (A.map a (1 + (JordanBlock.shift K (p ^ r)).lTensor V) - 1)
        (A.map a (g.rTensor _)) ε ↔
      (p ^ r ∣ a → HasParity p (A.map (a / p ^ r) g - 1) ε) := by
  by_cases ha : p ^ r ∣ a
  · obtain ⟨b, rfl⟩ := ha
    have : Module.Finite K (A.obj V b) :=
      (Nat.mul_div_cancel_left b (Nat.pow_pos (n := r) hp.pos)) ▸ inferInstance
    have hch := choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r
    have hnil_b : IsNilpotent (A.map b g - 1) := by
      obtain ⟨k, hk⟩ := hg
      refine ⟨p ^ k, A.map_sub_one_pow_eq_zero hp hp0 b (sub_eq_zero.mp ?_)⟩
      rw [← sub_one_pow_eq_pow_sub_one_of_choose_eq_zero _ (Nat.pow_pos hp.pos)
        (fun t ht0 ht => natCast_end_eq_zero_of_natCast_eq_zero
          (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 k t ht0 ht))]
      exact pow_eq_zero_of_le (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)) hk
    obtain ⟨eF, heF⟩ := Core.exists_equiv_frobTwistMap_of_isNilpotent (pow_ne_zero r hp.ne_zero)
      hch hnil_b
    have h1 := TruncatedSymmetricAlgebra.frobTwistMap_one_add_sub_one K (pow_ne_zero r hp.ne_zero)
      hch (A.map b g - 1)
    rw [show (1 : Module.End K (A.obj V b)) + (A.map b g - 1) = A.map b g by abel] at h1
    have hsingle := Module.End.hasLayerParity_iff_of_single_layer (p := p) (j₀ := 0) (ε := ε)
      (by have := hp.two_le; omega)
      (A.comm_lTensor_rTensor (p ^ r * b) g (JordanBlock.shift K (p ^ r)))
      (fun j hj1 hjp hj0 => A.subsingleton_bottomLayer_tensor_primePow hp hp0
        (by rw [Nat.sub_add_cancel hj1]; exact Nat.not_dvd_of_pos_of_lt hj1 hjp)
        (Or.inr (by omega)))
      (A.primePowLayerEquiv hp hp0 r b) (A.primePowLayerEquiv_natural hp hp0 g)
    rw [hsingle, h1, add_zero, hasParity_iff_of_equiv eF heF,
      Nat.mul_div_cancel_left b (Nat.pow_pos hp.pos)]
    exact ⟨fun h _ => h, fun h => h ⟨b, rfl⟩⟩
  · refine iff_of_true ⟨A.comm_lTensor_rTensor a g (JordanBlock.shift K (p ^ r)),
        fun j hj1 hjp => ?_⟩ (fun h => absurd h ha)
    have := A.subsingleton_bottomLayer_tensor_primePow_of_not_dvd (V := V) hp hp0 ha
      (by rw [Nat.sub_add_cancel hj1]; exact Nat.not_dvd_of_pos_of_lt hj1 hjp)
    exact HasParity.of_subsingleton _

end PrimePowCyclicAlg

/-- `PrimePowCyclicAlg` instance for `ExteriorAlgebra`. -/
noncomputable def exteriorPrimePowCyclicAlg (R : Type u) [CommRing R] :
    PrimePowCyclicAlg.{u, v} R where
  obj V _ _ a := ↥(⋀[R]^a V)
  addCommGroup _ _ _ _ := inferInstance
  module _ _ _ _ := inferInstance
  free V _ _ _ a := by
    classical
    let : LinearOrder (Module.Free.ChooseBasisIndex R V) := linearOrderOfSTO WellOrderingRel
    exact .of_basis ((Module.Free.chooseBasis R V).exteriorPower a)
  finite V _ _ _ a :=
    have : Module.Finite R ↥(⋀[R]^0 V) := Module.Finite.equiv (exteriorPower.zeroEquiv R V).symm
    have : Module.Finite R ↥(⋀[R]^1 V) := Module.Finite.equiv (exteriorPower.oneEquiv R V).symm
    GradedAlgebra.finite_of_eq_pow_one (fun d => ⋀[R]^d V)
      (ExteriorAlgebra.exteriorPower_eq_pow_one R V) a
  map a f := exteriorPower.map a f
  map_id _ := exteriorPower.map_id
  map_comp a g f := exteriorPower.map_comp f g
  piEquiv V _ _ n a := ExteriorAlgebra.piHomogeneousEquiv R (fun _ : Fin n => V) a
  piEquiv_natural n a f := ExteriorAlgebra.piHomogeneousEquiv_naturality R _ (fun _ => f) a
  fiber n a hn α := extCyclicFiber n a hn 1 α
  fiber_bijective n a hn α := extCyclicFiber_bijective n a hn 1 α isUnit_one
  cyclicInd_intertwine n a hn := exteriorPower_cyclicInd_twistedPerm_intertwine n a hn 1
  fiber_const_one hp hp0 r b := by
    rw [extCyclicFiber_const hp hp0 1, Module.End.one_eq_id, exteriorPower.map_id]; rfl

end Core
