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
`p`-freeness, naturality, and `HasLayerParity` transfer into a universe-polymorphic
`Core.PrimePowCyclicAlg` interface shared by `ExteriorAlgebra` (here) and
`TruncatedSymmetricAlgebra` (`Core.TruncSymJordanLayers`).
-/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u v w

/-- `LinearMap.piMap (fun _ => f)` commutes with `cyclicInd n 1`. -/
theorem piMap_comp_cyclicInd {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (n : ℕ) (f : M₁ →ₗ[R] M₂) :
    (LinearMap.piMap fun _ : Fin n => f) ∘ₗ cyclicInd n (1 : Module.End R M₁) =
      cyclicInd n (1 : Module.End R M₂) ∘ₗ (LinearMap.piMap fun _ : Fin n => f) :=
  LinearMap.ext fun _ => funext fun _ => by simp [cyclicInd_apply]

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

/-- Graded exponential-type algebra functor supporting prime-power `cyclicInd` splitting into
`twistedPerm` over compositions, shared by `ExteriorAlgebra` and `TruncatedSymmetricAlgebra`. -/
structure PrimePowCyclicAlg (R : Type u) [CommRing R] where
  obj : ∀ (V : Type v) [AddCommGroup V] [Module R V], ℕ → Type (max u v)
  [addCommGroup : ∀ (V : Type v) [AddCommGroup V] [Module R V] (a : ℕ), AddCommGroup (obj V a)]
  [module : ∀ (V : Type v) [AddCommGroup V] [Module R V] (a : ℕ), Module R (obj V a)]
  map : ∀ {V : Type v} [AddCommGroup V] [Module R V] (a : ℕ),
    Module.End R V → Module.End R (obj V a)
  map_id : ∀ {V : Type v} [AddCommGroup V] [Module R V] (a : ℕ), map a (1 : Module.End R V) = 1
  map_comp : ∀ {V : Type v} [AddCommGroup V] [Module R V] (a : ℕ) (f g : Module.End R V),
    map a (f ∘ₗ g) = map a f ∘ₗ map a g
  piEquiv : ∀ (V : Type v) [AddCommGroup V] [Module R V] (n a : ℕ),
    obj (Fin n → V) a ≃ₗ[R]
      ⨁ α : { α : Fin n → ℕ // ∑ i, α i = a }, ⨂[R] i : Fin n, obj V (α.1 i)
  piEquiv_natural : ∀ {V : Type v} [AddCommGroup V] [Module R V] (n a : ℕ) (f : Module.End R V),
    (piEquiv V n a).toLinearMap ∘ₗ map a (LinearMap.piMap fun _ : Fin n => f) =
      DirectSum.lmap (fun α => PiTensorProduct.map fun i : Fin n => map (α.1 i) f) ∘ₗ
        (piEquiv V n a).toLinearMap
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

attribute [instance] PrimePowCyclicAlg.addCommGroup PrimePowCyclicAlg.module

namespace PrimePowCyclicAlg

section SingleModule

variable {R : Type u} [CommRing R] (A : PrimePowCyclicAlg.{u, v} R)
  {V : Type v} [AddCommGroup V] [Module R V]

theorem map_pow (a : ℕ) (f : Module.End R V) (k : ℕ) : A.map a (f ^ k) = A.map a f ^ k := by
  induction k with
  | zero => exact A.map_id a
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_eq_comp, A.map_comp, ih]; rfl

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
    (by rw [← A.map_pow, hg, A.map_id])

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

/-- Ring-level vanishing of `BottomLayer (A.map a (cyclicInd (p ^ r) 1) - 1) j` whenever
`¬ p ∣ (j + 1)` and `¬ p ^ r ∣ a ∨ 1 ≤ j`, assuming `A.obj V b` is finite free. -/
theorem cyclicInd_subsingleton_bottomLayer {r a j : ℕ}
    (hff : ∀ b, Module.Free R (A.obj V b) ∧ Module.Finite R (A.obj V b))
    (hj : ¬ p ∣ (j + 1)) (h : ¬ p ^ r ∣ a ∨ 1 ≤ j) :
    Subsingleton (BottomLayer (A.map a (cyclicInd (p ^ r) (1 : Module.End R V)) - 1) j) := by
  by_cases ha : p ^ r ∣ a
  · obtain ⟨b, rfl⟩ := ha
    have ⟨_, _⟩ := hff b
    exact (A.cyclicIndToTenOpEquiv (V := V) hp hp0 r b hj).toEquiv.subsingleton_congr.mpr
      (tenOp_one_subsingleton_bottomLayer hp hp0 (h.resolve_left (not_not.mpr ⟨b, rfl⟩)) hj)
  · exact A.cyclicInd_subsingleton_of_not_dvd hp hp0 ha hj

/-- Ring-level Frobenius-layer equivalence into `frobTwist R (A.obj V b) (p ^ r)`. -/
noncomputable def cyclicIndLayerEquiv (r b : ℕ)
    [Module.Free R (A.obj V b)] [Module.Finite R (A.obj V b)] :
    BottomLayer (A.map (p ^ r * b) (cyclicInd (p ^ r) (1 : Module.End R V)) - 1) 0 ≃ₗ[R]
      TruncatedSymmetricAlgebra.frobTwist R (A.obj V b) (p ^ r) :=
  (A.cyclicIndToTenOpEquiv (V := V) hp hp0 r b (by simpa using hp.not_dvd_one)).trans
    (tenOp_one_bottomLayerEquiv_frobTwist hp hp0 r (A.obj V b))

end SingleModule

section MultiModule

variable {R : Type u} [CommRing R]

/-- Sharp `r = 1` ring-level `p`-freeness of `A.map m (JordanBlock.unip R p) - 1` whenever
`hp : p.Prime`, `(p : R) = 0`, and `¬ p ∣ m`. -/
theorem isFreeNilpotent_unip_prime (A : PrimePowCyclicAlg.{u, u} R) {p m : ℕ}
    (hp : p.Prime) (hp0 : (p : R) = 0) (hm : ¬ p ∣ m) :
    IsFreeNilpotent (A.map m (JordanBlock.unip R p) - 1) p := by
  have hpow : (A.map m (JordanBlock.unip R p) - 1) ^ p = 0 := by
    have hu := JordanBlock.unip_pow_sub_one_of_choose_eq_zero R (d := p) hp.pos
      (by simpa using choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 1)
    rw [JordanBlock.shift_pow_self R p, sub_eq_zero] at hu
    simpa [pow_one] using A.map_sub_one_pow_eq_zero (k := 1) hp hp0 m (by simpa using hu)
  refine (isFreeNilpotent_iff_subsingleton_bottomLayer _ p).mpr ⟨hpow, fun j hj => ?_⟩
  let u := cyclicIndOneUnipEquiv (R := R) hp hp0 1
  let e0 : A.obj (Fin (p ^ 1) → R) m ≃ₗ[R] A.obj (Fin (p ^ 1) → R) m :=
    LinearEquiv.ofLinearMap (A.map m u.toLinearMap) (A.map m u.symm.toLinearMap)
      (by rw [← A.map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; exact A.map_id m)
      (by rw [← A.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; exact A.map_id m)
  have he : e0.toLinearMap ∘ₗ (A.map m (cyclicInd (p ^ 1) (1 : Module.End R R)) - 1) =
      (A.map m (JordanBlock.unip R (p ^ 1)) - 1) ∘ₗ e0.toLinearMap :=
    intertwine_sub_one_iff.mpr <| by
      change A.map m _ ∘ₗ A.map m _ = A.map m _ ∘ₗ A.map m _
      rw [← A.map_comp, cyclicIndOneUnipEquiv_intertwine, A.map_comp]
  exact (pow_one p) ▸ (BottomLayer.equiv e0 he j).toEquiv.subsingleton_congr.mp
    (A.cyclicInd_subsingleton_of_not_dvd (V := R) (r := 1) (a := m) (j := j) hp hp0
      (by simpa using hm) (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega)))

/-- Cross-universe naturality of `cyclicIndLayerEquiv`. -/
theorem cyclicIndLayerEquiv_natural (A₁ : PrimePowCyclicAlg.{u, v} R)
    (A₂ : PrimePowCyclicAlg.{u, w} R) {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) (r b : ℕ)
    [Module.Free R (A₁.obj V₁ b)] [Module.Finite R (A₁.obj V₁ b)]
    [Module.Free R (A₂.obj V₂ b)] [Module.Finite R (A₂.obj V₂ b)]
    (mapF : ∀ a, A₁.obj V₁ a →ₗ[R] A₂.obj V₂ a)
    (mapPi : A₁.obj (Fin (p ^ r) → V₁) (p ^ r * b) →ₗ[R] A₂.obj (Fin (p ^ r) → V₂) (p ^ r * b))
    (hcomm : mapPi ∘ₗ (A₁.map (p ^ r * b) (cyclicInd (p ^ r) (1 : Module.End R V₁)) - 1) =
      (A₂.map (p ^ r * b) (cyclicInd (p ^ r) (1 : Module.End R V₂)) - 1) ∘ₗ mapPi)
    (hnat : (A₂.piEquiv V₂ (p ^ r) (p ^ r * b)).toLinearMap ∘ₗ mapPi =
      DirectSum.lmap (fun α : { α : Fin (p ^ r) → ℕ // ∑ i, α i = p ^ r * b } =>
        PiTensorProduct.map fun i : Fin (p ^ r) => mapF (α.1 i)) ∘ₗ
        (A₁.piEquiv V₁ (p ^ r) (p ^ r * b)).toLinearMap) :
    (A₂.cyclicIndLayerEquiv (V := V₂) hp hp0 r b).toLinearMap ∘ₗ BottomLayer.map hcomm 0 =
      TruncatedSymmetricAlgebra.frobTwistMap R (p ^ r) (mapF b) ∘ₗ
        (A₁.cyclicIndLayerEquiv (V := V₁) hp hp0 r b).toLinearMap := by
  have hfwd : A₂.diagFwd (V := V₂) (p ^ r) b ∘ₗ mapPi =
      PiTensorProduct.map (fun _ : Fin (p ^ r) => mapF b) ∘ₗ A₁.diagFwd (V := V₁) (p ^ r) b :=
    comp_square hnat <| DirectSum.linearMap_ext R fun β => LinearMap.ext fun _ => by
      simp only [comp_apply, DirectSum.lmap_lof, DirectSum.component.of]
      by_cases hβ : β = ⟨fun _ => b, by simp⟩
      · subst hβ; simp
      · simp [hβ]
  exact comp_square
    (b := BottomLayer.map (intertwine_sub_one_iff.mpr
      (piTensorMap_comp_tenOp (p ^ r) (f := mapF b) (g₁ := 1) (g₂ := 1)
        (by simp only [Module.End.one_eq_id, comp_id, id_comp]))) 0)
    (LinearMap.ext fun z => z.induction_on fun x =>
      congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hfwd x.1)))
    (tenOp_one_bottomLayerEquiv_frobTwist_natural (R := R) hp hp0 r (mapF b))

end MultiModule

/-- Shared all-primes, all-prime-powers `HasLayerParity` transfer for any `PrimePowCyclicAlg`.

Note: At `p = 2`, `HasLayerParity 2` inspects only layer `0` (`c = 1`), and `HasParity 2 _ ε` is
non-vacuous specifically when `ε` is even (asserting `2`-freeness on layer `0`). -/
theorem hasLayerParity_tensor_primePow {K : Type u} [Field K] (A : PrimePowCyclicAlg.{u, v} K)
    {V : Type v} {T : Type*} [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T]
    {p r a ε : ℕ} (hp : p.Prime) (hp0 : (p : K) = 0)
    (hfin : ∀ b, Module.Finite K (A.obj V b))
    {D_T G_T : Module.End K T} (hcomm_T : G_T ∘ₗ D_T = D_T ∘ₗ G_T)
    {g : Module.End K V} (hg : IsNilpotent (g - 1))
    (e : T ≃ₗ[K] A.obj (Fin (p ^ r) → V) a)
    (heD : e.toLinearMap ∘ₗ D_T = (A.map a (cyclicInd (p ^ r) 1) - 1) ∘ₗ e.toLinearMap)
    (heG : e.toLinearMap ∘ₗ G_T =
      A.map a (LinearMap.piMap fun _ : Fin (p ^ r) => g) ∘ₗ e.toLinearMap)
    (hpar : p ^ r ∣ a → HasParity p (A.map (a / p ^ r) g - 1) ε) :
    HasLayerParity p D_T G_T ε := by
  by_cases ha : p ^ r ∣ a
  · obtain ⟨b, rfl⟩ := ha
    have hch := choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r
    have hnil_b : IsNilpotent (A.map b g - 1) := by
      obtain ⟨k, hk⟩ := hg
      refine ⟨p ^ k, A.map_sub_one_pow_eq_zero hp hp0 b (sub_eq_zero.mp ?_)⟩
      rw [← sub_one_pow_eq_pow_sub_one_of_choose_eq_zero _ (Nat.pow_pos hp.pos)
        (fun t ht0 ht => natCast_end_eq_zero_of_natCast_eq_zero
          (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 k t ht0 ht))]
      exact pow_eq_zero_of_le (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)) hk
    have : Module.Finite K (A.obj V b) := hfin b
    obtain ⟨eF, heF⟩ := Core.exists_equiv_frobTwistMap_of_isNilpotent (pow_ne_zero r hp.ne_zero)
      hch hnil_b
    have hcommPi : A.map (p ^ r * b) (LinearMap.piMap fun _ : Fin (p ^ r) => g) ∘ₗ
          (A.map (p ^ r * b) (cyclicInd (p ^ r) 1) - 1) =
        (A.map (p ^ r * b) (cyclicInd (p ^ r) 1) - 1) ∘ₗ
          A.map (p ^ r * b) (LinearMap.piMap fun _ : Fin (p ^ r) => g) :=
      intertwine_sub_one_iff.mpr (by rw [← A.map_comp, piMap_comp_cyclicInd, A.map_comp])
    refine (Module.End.hasLayerParity_iff_of_single_layer (j₀ := 0) (by have := hp.two_le; omega)
      hcomm_T (fun j hj1 hjp _ =>
        (BottomLayer.equiv e heD (j - 1)).toEquiv.subsingleton_congr.mpr <|
          A.cyclicInd_subsingleton_bottomLayer hp hp0 (fun c => ⟨inferInstance, hfin c⟩)
            (by rw [Nat.sub_add_cancel hj1]; exact Nat.not_dvd_of_pos_of_lt hj1 hjp)
            (Or.inr (by omega)))
      ((BottomLayer.equiv e heD 0).trans (A.cyclicIndLayerEquiv hp hp0 r b))
      (comp_square (bottomLayer_equiv_natural e heD e heD hcomm_T hcommPi heG 0)
        (A.cyclicIndLayerEquiv_natural A hp hp0 r b (fun c => A.map c g) _ hcommPi
          (A.piEquiv_natural (p ^ r) (p ^ r * b) g)))).mpr ?_
    have h1 := TruncatedSymmetricAlgebra.frobTwistMap_one_add_sub_one K (pow_ne_zero r hp.ne_zero)
      hch (A.map b g - 1)
    rw [show (1 : Module.End K (A.obj V b)) + (A.map b g - 1) = A.map b g by abel] at h1
    have hpar_b := hpar ⟨b, rfl⟩
    rw [Nat.mul_div_cancel_left b (Nat.pow_pos hp.pos)] at hpar_b
    exact h1.symm ▸ (hasParity_iff_of_equiv eF heF).mpr hpar_b
  · refine ⟨hcomm_T, fun j hj1 hjp => ?_⟩
    have := (BottomLayer.equiv e heD (j - 1)).toEquiv.subsingleton_congr.mpr <|
      A.cyclicInd_subsingleton_of_not_dvd hp hp0 ha
        (by rw [Nat.sub_add_cancel hj1]; exact Nat.not_dvd_of_pos_of_lt hj1 hjp)
    exact HasParity.of_subsingleton _

end PrimePowCyclicAlg

section ExteriorExports

variable {R : Type u} [CommRing R]

private theorem exteriorPower_free_finite {V : Type v} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (b : ℕ) :
    Module.Free R ↥(⋀[R]^b V) ∧ Module.Finite R ↥(⋀[R]^b V) := by
  by_cases hR : Nontrivial R
  · have : StrongRankCondition R := commRing_strongRankCondition R
    exact ⟨.of_basis ((Module.finBasis R V).exteriorPower b),
      .of_basis ((Module.finBasis R V).exteriorPower b)⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have := Module.subsingleton R ↥(⋀[R]^b V)
    exact ⟨.of_basis (.empty _ (ι := PEmpty.{1}) (R := R)),
      .of_basis (.empty _ (ι := PEmpty.{1}) (R := R))⟩

/-- `PrimePowCyclicAlg` instance for `ExteriorAlgebra`. -/
noncomputable def exteriorPrimePowCyclicAlg (R : Type u) [CommRing R] :
    PrimePowCyclicAlg.{u, v} R where
  obj V _ _ a := ↥(⋀[R]^a V)
  addCommGroup _ _ _ _ := inferInstance
  module _ _ _ _ := inferInstance
  map a f := exteriorPower.map a f
  map_id a := by rw [Module.End.one_eq_id, exteriorPower.map_id]; rfl
  map_comp a f g := exteriorPower.map_comp g f
  piEquiv V _ _ n a := ExteriorAlgebra.piHomogeneousEquiv R (fun _ : Fin n => V) a
  piEquiv_natural n a f := ExteriorAlgebra.piHomogeneousEquiv_naturality R _ (fun _ => f) a
  fiber n a hn α := extCyclicFiber n a hn 1 α
  fiber_bijective n a hn α := extCyclicFiber_bijective n a hn 1 α isUnit_one
  cyclicInd_intertwine n a hn := exteriorPower_cyclicInd_twistedPerm_intertwine n a hn 1
  fiber_const_one hp hp0 r b := by
    rw [extCyclicFiber_const hp hp0 1, Module.End.one_eq_id, exteriorPower.map_id]; rfl

/-- Naturality of `exteriorPower.map a (1 + D.lTensor _)` with respect to `f.rTensor U`. -/
theorem comm_exteriorPower_lTensor_rTensor {V₁ : Type v} {V₂ : Type w} {U : Type*}
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    [AddCommGroup U] [Module R U] (a : ℕ) (f : V₁ →ₗ[R] V₂) (D : Module.End R U) :
    exteriorPower.map a (f.rTensor U) ∘ₗ (exteriorPower.map a (1 + D.lTensor V₁) - 1) =
      (exteriorPower.map a (1 + D.lTensor V₂) - 1) ∘ₗ exteriorPower.map a (f.rTensor U) :=
  intertwine_sub_one_iff.mpr <| by
    rw [← exteriorPower.map_comp, show f.rTensor U ∘ₗ (1 + D.lTensor V₁) =
      (1 + D.lTensor V₂) ∘ₗ f.rTensor U from TensorProduct.ext' fun _ _ => by simp,
      exteriorPower.map_comp]

variable {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

private theorem tensorCyclicIndExt_intertwine (r a : ℕ) (V : Type v) [AddCommGroup V] [Module R V] :
    (exteriorPower.mapEquiv a (tensorCyclicIndEquiv (R := R) hp hp0 r V)).toLinearMap ∘ₗ
        (exteriorPower.map a (1 + (JordanBlock.shift R (p ^ r)).lTensor V) - 1) =
      (exteriorPower.map a (cyclicInd (p ^ r) (1 : Module.End R V)) - 1) ∘ₗ
        (exteriorPower.mapEquiv a (tensorCyclicIndEquiv (R := R) hp hp0 r V)).toLinearMap :=
  intertwine_sub_one_iff.mpr <| by
    rw [exteriorPower.mapEquiv_toLinearMap, ← exteriorPower.map_comp,
      tensorCyclicIndEquiv_intertwine, exteriorPower.map_comp]

private theorem tensorCyclicIndExt_natural {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (r a : ℕ) (f : M₁ →ₗ[R] M₂) :
    (exteriorPower.mapEquiv a (tensorCyclicIndEquiv (R := R) hp hp0 r M₂)).toLinearMap ∘ₗ
        exteriorPower.map a (f.rTensor (Fin (p ^ r) → R)) =
      exteriorPower.map a (LinearMap.piMap fun _ : Fin (p ^ r) => f) ∘ₗ
        (exteriorPower.mapEquiv a (tensorCyclicIndEquiv (R := R) hp hp0 r M₁)).toLinearMap := by
  rw [exteriorPower.mapEquiv_toLinearMap, exteriorPower.mapEquiv_toLinearMap,
    ← exteriorPower.map_comp, tensorCyclicIndEquiv_natural, exteriorPower.map_comp]

/-- Sharp `r = 1` ring-level `p`-freeness of `⋀^m(J_p)` for `p.Prime`, `(p : R) = 0`, `¬ p ∣ m`. -/
theorem isFreeNilpotent_exteriorPower_unip_prime {m : ℕ} (hm : ¬ p ∣ m) :
    IsFreeNilpotent (exteriorPower.map m (JordanBlock.unip R p) - 1) p :=
  (exteriorPrimePowCyclicAlg R).isFreeNilpotent_unip_prime hp hp0 hm

/-- Vanishing of `BottomLayer (⋀^a(1 + J_{p^r} - 1) - 1) j` for `¬ p ^ r ∣ a`, `¬ p ∣ (j + 1)`. -/
theorem subsingleton_bottomLayer_exteriorPower_tensor_primePow_of_not_dvd {V : Type v}
    [AddCommGroup V] [Module R V] {r a j : ℕ} (ha : ¬ p ^ r ∣ a) (hj : ¬ p ∣ (j + 1)) :
    Subsingleton (BottomLayer
      (exteriorPower.map a (1 + (JordanBlock.shift R (p ^ r)).lTensor V) - 1) j) :=
  have hsub := (exteriorPrimePowCyclicAlg R).cyclicInd_subsingleton_of_not_dvd (V := V) hp hp0 ha hj
  (BottomLayer.equiv _ (tensorCyclicIndExt_intertwine hp hp0 r a V) j).toEquiv.subsingleton_congr
    |>.mpr hsub

/-- Vanishing of `BottomLayer (⋀^a(1 + J_{p^r} - 1) - 1) j` for `¬ p ∣ (j + 1)` and
`¬ p ^ r ∣ a ∨ 1 ≤ j`, for finitely generated free `V`. -/
theorem subsingleton_bottomLayer_exteriorPower_tensor_primePow {V : Type v}
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V] {r a j : ℕ}
    (hj : ¬ p ∣ (j + 1)) (h : ¬ p ^ r ∣ a ∨ 1 ≤ j) :
    Subsingleton (BottomLayer
      (exteriorPower.map a (1 + (JordanBlock.shift R (p ^ r)).lTensor V) - 1) j) :=
  have hsub := (exteriorPrimePowCyclicAlg R).cyclicInd_subsingleton_bottomLayer (V := V) hp hp0
    (exteriorPower_free_finite (R := R) (V := V)) hj h
  (BottomLayer.equiv _ (tensorCyclicIndExt_intertwine hp hp0 r a V) j).toEquiv.subsingleton_congr
    |>.mpr hsub

/-- Prime-power Frobenius-layer equivalence for `⋀^(p^r * b)(V ⊗ J_{p^r})`. -/
noncomputable def exteriorPrimePowLayerEquiv {V : Type v} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (r b : ℕ) :
    BottomLayer (exteriorPower.map (p ^ r * b)
        (1 + (JordanBlock.shift R (p ^ r)).lTensor V) - 1) 0 ≃ₗ[R]
      TruncatedSymmetricAlgebra.frobTwist R ↥(⋀[R]^b V) (p ^ r) :=
  (BottomLayer.equiv _ (tensorCyclicIndExt_intertwine hp hp0 r (p ^ r * b) V) 0).trans
    (@PrimePowCyclicAlg.cyclicIndLayerEquiv _ _ (exteriorPrimePowCyclicAlg R) V _ _ _ hp hp0 r b
      (exteriorPower_free_finite b).1 (exteriorPower_free_finite b).2)

/-- Naturality of `exteriorPrimePowLayerEquiv` for an arbitrary `f : V₁ →ₗ[R] V₂`. -/
theorem exteriorPrimePowLayerEquiv_natural {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    [Module.Free R V₁] [Module.Finite R V₁] [Module.Free R V₂] [Module.Finite R V₂]
    (r b : ℕ) (f : V₁ →ₗ[R] V₂) :
    (exteriorPrimePowLayerEquiv (R := R) (V := V₂) hp hp0 r b).toLinearMap ∘ₗ
        BottomLayer.map
          (comm_exteriorPower_lTensor_rTensor (p ^ r * b) f (JordanBlock.shift R (p ^ r))) 0 =
      TruncatedSymmetricAlgebra.frobTwistMap R (p ^ r) (exteriorPower.map b f) ∘ₗ
        (exteriorPrimePowLayerEquiv (R := R) (V := V₁) hp hp0 r b).toLinearMap := by
  have hcommPi : exteriorPower.map (p ^ r * b) (LinearMap.piMap fun _ : Fin (p ^ r) => f) ∘ₗ
        (exteriorPower.map (p ^ r * b) (cyclicInd (p ^ r) 1) - 1) =
      (exteriorPower.map (p ^ r * b) (cyclicInd (p ^ r) 1) - 1) ∘ₗ
        exteriorPower.map (p ^ r * b) (LinearMap.piMap fun _ : Fin (p ^ r) => f) :=
    intertwine_sub_one_iff.mpr (by rw [← exteriorPower.map_comp, piMap_comp_cyclicInd,
      exteriorPower.map_comp])
  exact comp_square (bottomLayer_equiv_natural _ _ _ _ _ hcommPi
      (tensorCyclicIndExt_natural hp hp0 r (p ^ r * b) f) 0)
    (@PrimePowCyclicAlg.cyclicIndLayerEquiv_natural _ _ (exteriorPrimePowCyclicAlg R)
      (exteriorPrimePowCyclicAlg R) V₁ V₂ _ _ _ _ _ hp hp0 r b
      (exteriorPower_free_finite b).1 (exteriorPower_free_finite b).2
      (exteriorPower_free_finite b).1 (exteriorPower_free_finite b).2
      (fun c => exteriorPower.map c f) _ hcommPi
      (ExteriorAlgebra.piHomogeneousEquiv_naturality R _ (fun _ => f) (p ^ r * b)))

end ExteriorExports

/-- All-primes, all-prime-powers exterior `HasLayerParity` transfer.

Note: At `p = 2`, `HasLayerParity 2` inspects only layer `0` (`c = 1`), and `HasParity 2 _ ε` is
non-vacuous specifically when `ε` is even (asserting `2`-freeness on layer `0`). -/
theorem hasLayerParity_exteriorPower_tensor_primePow {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {p r a ε : ℕ} (hp : p.Prime)
    (hp0 : (p : K) = 0) {g : Module.End K V} (hg : IsNilpotent (g - 1))
    (hpar : p ^ r ∣ a → HasParity p (exteriorPower.map (a / p ^ r) g - 1) ε) :
    HasLayerParity p
      (exteriorPower.map a (1 + (JordanBlock.shift K (p ^ r)).lTensor V) - 1)
      (exteriorPower.map a (g.rTensor _)) ε :=
  (exteriorPrimePowCyclicAlg K).hasLayerParity_tensor_primePow hp hp0
    (fun b => (exteriorPower_free_finite (R := K) (V := V) b).2)
    (comm_exteriorPower_lTensor_rTensor a g (JordanBlock.shift K (p ^ r))) hg
    (exteriorPower.mapEquiv a (tensorCyclicIndEquiv (R := K) hp hp0 r V))
    (tensorCyclicIndExt_intertwine hp hp0 r a V)
    (tensorCyclicIndExt_natural hp hp0 r a g) hpar

end Core
