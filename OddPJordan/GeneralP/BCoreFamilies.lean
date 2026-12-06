module

public import JordanCore.Exterior
public import JordanCore.Layers
public import OddPJordan.Engine.GradedExpAlg
public import OddPJordan.GeneralP.SymPKoszul

import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.Orbit
import JordanCore.PolySym
import JordanCore.TensorJordan
import OddPJordan.Engine.ExtSplitting
import OddPJordan.Engine.VerP
import OddPJordan.GeneralP.CommutingCC
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Finite

set_option linter.style.header false

/-!
# OddPJordan.GeneralP.BCoreFamilies

Exact `c = p - 1` degree-`p` commuting layer theorem (`bottomLayer_extMap_p_sub_one`),
equivariant exterior duality (`extMap_tensor_jordanBlock_dual_equiv`), simultaneous exterior
retraction (`wedge_retract_of_choose_ne_zero_forall`), `HasLayerParity` closure laws, and
unconditional `(B_core)` / `P(d)` families (`bCore_deg3_all_d`, `bCore_degP_of_split`,
`bCore_degP_sq_sub`, `bCore_degP_sq_add`, and their full `P(d)` consequences).
-/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

/-! ### Private Helpers: Exact `c = p - 1` Koszul Walk -/

section PSubOneHelpers

variable {K : Type*} [Field K]

private lemma bottomLayer_ker_pi_of_split
    {X Y F W : Type*}
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (p : ℕ) (hp3 : 3 ≤ p)
    {uPX uAX : Module.End K X} {uAY : Module.End K Y} {fF : Module.End K F}
    (hcommX : Commute (uPX - 1) uAX)
    (π : X →ₗ[K] Y) (hπ_surj : Function.Surjective π)
    (hπP : ∀ x, π (uPX x) = π x) (hπA : ∀ x, π (uAX x) = uAY (π x))
    (e : X ≃ₗ[K] W × F)
    (heP : ∀ x, e (uPX x) = LinearMap.prodMap 1 fF (e x))
    (hfFp : (fF - 1) ^ p = 0) (hfF_free : ∀ c, c ≠ p → blockCount fF c = 0)
    (S : Submodule K Y) (hS_inv : ∀ y ∈ S, uAY y ∈ S)
    (hπ_fix : ∀ w, π (e.symm (w, 0)) ∈ S)
    (hπ_fix_bij : Function.Bijective fun w : W ↦ (⟨π (e.symm (w, 0)), hπ_fix w⟩ : S)) :
    let K0 := LinearMap.ker π
    have hK0_P : ∀ x ∈ K0, uPX x ∈ K0 := fun x hx ↦ by rw [LinearMap.mem_ker, hπP, LinearMap.mem_ker.mp hx]
    have hK0_A : ∀ x ∈ K0, uAX x ∈ K0 := fun x hx ↦ by rw [LinearMap.mem_ker, hπA, LinearMap.mem_ker.mp hx, map_zero]
    let uPK0 : Module.End K K0 := uPX.restrict hK0_P
    let uAK0 : Module.End K K0 := uAX.restrict hK0_A
    have hcommK0 : Commute (uPK0 - 1) uAK0 := LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa [uPK0, uAK0] using LinearMap.congr_fun hcommX.eq x.1
    (∀ c', 1 ≤ c' → c' ≤ p - 2 → finrank K (BottomLayer (uPK0 - 1) c') = 0) ∧
    ∃ eQ : BottomLayer (uPK0 - 1) (p - 1) ≃ₗ[K] (Y ⧸ S),
      ∀ z, eQ (bottomLayerMap (uPK0 - 1) uAK0 hcommK0 (p - 1) z) =
        Submodule.mapQ S S uAY hS_inv (eQ z) := by
  classical
  intro K0 hK0_P hK0_A uPK0 uAK0 hcommK0
  let DX := uPX - 1; let DF := fF - 1; let DK := uPK0 - 1
  have hkrF := (free_module_rank_ker_range hfFp hfF_free).2.2
  have heD : ∀ k x, e ((DX ^ k) x) = (if k = 0 then (e x).1 else 0, (DF ^ k) (e x).2) := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change e (uPX _ - _) = _; rw [map_sub, heP, ih]; ext <;> simp [DF]
  have hDK_pow : ∀ k (x : K0), ((DK ^ k) x : X) = (DX ^ k) x.1 := fun k ↦ by
    induction k with | zero => intro _; rfl | succ k ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; change uPX _ - _ = DX _; rw [ih]; rfl
  have hDX_mem : ∀ x : X, DX x ∈ K0 := fun x ↦ by rw [LinearMap.mem_ker]; change π (uPX x - x) = 0; rw [map_sub, hπP, sub_self]
  have hDX_pow_mem : ∀ k (x : X), 1 ≤ k → (DX ^ k) x ∈ K0 := fun k x hk ↦ by
    rw [show k = 1 + (k - 1) by omega, pow_add, pow_one, Module.End.mul_apply]; exact hDX_mem _
  have him_top : ∀ x : X, DX x = 0 → (e x).1 = 0 → ∃ y : X, (DX ^ (p - 1)) y = x := fun x hx0 he1 ↦ by
    have hker1 : (e x).2 ∈ LinearMap.ker (DF ^ 1) := by
      rw [LinearMap.mem_ker, pow_one]; have := congrArg Prod.snd (heD 1 x); simpa [hx0] using this.symm
    rw [← hkrF 1 (by omega)] at hker1; obtain ⟨f, hf⟩ := hker1
    refine ⟨e.symm (0, f), e.injective ?_⟩
    rw [heD (p - 1), if_neg (by omega), e.apply_symm_apply]; exact Prod.ext he1.symm hf
  have hvan : ∀ c', 1 ≤ c' → c' ≤ p - 2 → finrank K (BottomLayer DK c') = 0 := fun c' hc1 hcp ↦ by
    suffices hsub : Subsingleton (BottomLayer DK c') from Module.finrank_zero_of_subsingleton
    refine ⟨fun a b ↦ ?_⟩; suffices ∀ z : BottomLayer DK c', z = 0 from (this a).trans (this b).symm
    intro z; rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨x, hx1, ⟨x₀, hx₀⟩⟩, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]; refine ⟨hx1, ?_⟩
    have hxD0 : DX x.1 = 0 := by have := congrArg Subtype.val (LinearMap.mem_ker.mp hx1); simpa [hDK_pow 1 x] using this
    have he1 : (e x.1).1 = 0 := by
      by_cases hc : c' = 1
      · obtain ⟨f, hf⟩ : (e x.1).2 ∈ LinearMap.range (DF ^ (p - 1)) := by
          rw [hkrF 1 (by omega), LinearMap.mem_ker, pow_one]
          have := congrArg Prod.snd (heD 1 x.1); simpa [hxD0] using this.symm
        have hπf : π (e.symm (0, (e x.1).2)) = 0 := by
          have : e.symm (0, (e x.1).2) = (DX ^ (p - 1)) (e.symm (0, f)) := e.injective <| by
            rw [heD (p - 1), if_neg (by omega), e.apply_symm_apply, e.apply_symm_apply]; exact Prod.ext rfl hf.symm
          rw [this]; exact hDX_pow_mem (p - 1) _ (by omega)
        have hπ0 : π (e.symm ((e x.1).1, 0)) = 0 := by
          have hx_eq : x.1 = e.symm ((e x.1).1, 0) + e.symm (0, (e x.1).2) := e.injective (by simp)
          have hkx : π x.1 = 0 := LinearMap.mem_ker.mp x.2
          rw [hx_eq, map_add, hπf, add_zero] at hkx; exact hkx
        exact hπ_fix_bij.1 (Subtype.ext (hπ0.trans (by simp : (0 : Y) = π (e.symm (0, 0)))))
      · have hx_eq := congrArg (fun v : K0 ↦ (e v.1).1) hx₀.symm
        rw [hDK_pow, heD (c' - 1), if_neg (by omega)] at hx_eq; exact hx_eq
    obtain ⟨y, hy⟩ := him_top x.1 hxD0 he1
    refine ⟨(DK ^ (p - 2 - c')) ⟨DX y, hDX_mem y⟩, Subtype.ext ?_⟩
    rw [← Module.End.mul_apply, ← pow_add, hDK_pow, show c' + (p - 2 - c') = p - 2 by omega]
    rw [show (DX ^ (p - 2)) (DX y) = (DX ^ (p - 1)) y by rw [← Module.End.mul_apply, ← pow_succ, show p - 2 + 1 = p - 1 by omega]]
    exact hy
  have hmem_num : ∀ x : X, (⟨(DX ^ (p - 1)) x, hDX_pow_mem (p - 1) x (by omega)⟩ : K0) ∈ layerNum DK (p - 1) := fun x ↦
    ⟨LinearMap.mem_ker.mpr (Subtype.ext <| by
        change DX ((DX ^ (p - 1)) x) = 0; rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
        exact e.injective (by rw [heD p, if_neg (by omega), hfFp, map_zero]; rfl)),
     ⟨⟨DX x, hDX_mem x⟩, Subtype.ext <| by
        rw [hDK_pow, ← Module.End.mul_apply, ← pow_succ, show p - 1 - 1 + 1 = p - 1 by omega]⟩⟩
  let Φ0 (x : X) : BottomLayer DK (p - 1) := Submodule.Quotient.mk ⟨⟨(DX ^ (p - 1)) x, hDX_pow_mem (p - 1) x (by omega)⟩, hmem_num x⟩
  have hΦ_eq : ∀ x₁ x₂ : X, π x₁ = π x₂ → Φ0 x₁ = Φ0 x₂ := fun x₁ x₂ hπ ↦ by
    rw [Submodule.Quotient.eq]; refine ⟨(hmem_num (x₁ - x₂)).1, ⟨⟨x₁ - x₂, by rw [LinearMap.mem_ker, map_sub, hπ, sub_self]⟩, Subtype.ext ?_⟩⟩
    rw [hDK_pow]; exact (map_sub (DX ^ (p - 1)) x₁ x₂).symm
  let ΦY : Y →ₗ[K] BottomLayer DK (p - 1) :=
    { toFun := fun y ↦ Φ0 (Classical.choose (hπ_surj y))
      map_add' := fun y₁ y₂ ↦ by
        rw [hΦ_eq _ (Classical.choose (hπ_surj y₁) + Classical.choose (hπ_surj y₂))
          (by rw [Classical.choose_spec (hπ_surj _), map_add, Classical.choose_spec (hπ_surj _), Classical.choose_spec (hπ_surj _)])]
        rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (Subtype.ext (map_add (DX ^ (p - 1)) _ _))
      map_smul' := fun r y ↦ by
        rw [hΦ_eq _ (r • Classical.choose (hπ_surj y))
          (by rw [Classical.choose_spec (hπ_surj _), map_smul, Classical.choose_spec (hπ_surj _)])]
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (Subtype.ext (map_smul (DX ^ (p - 1)) r _)) }
  have hΦY_apply : ∀ x : X, ΦY (π x) = Φ0 x := fun x ↦ hΦ_eq _ x (Classical.choose_spec (hπ_surj (π x)))
  have hkerΦ : LinearMap.ker ΦY = S := by
    ext y; rw [LinearMap.mem_ker]; obtain ⟨x, rfl⟩ := hπ_surj y; rw [hΦY_apply]
    constructor
    · intro h0; rw [Submodule.Quotient.mk_eq_zero] at h0; obtain ⟨k, hk⟩ := h0.2
      have hker_f : (e (x - k.1)).2 ∈ LinearMap.ker (DF ^ (p - 1)) := by
        rw [LinearMap.mem_ker]; have := congrArg Prod.snd (heD (p - 1) (x - k.1))
        have hsub0 : (DX ^ (p - 1)) (x - k.1) = 0 := by rw [map_sub, ← hDK_pow, congrArg Subtype.val hk, sub_self]
        simpa [hsub0] using this.symm
      rw [← hkrF (p - 1) (by omega), show p - (p - 1) = 1 by omega, pow_one] at hker_f
      obtain ⟨f, hf⟩ := hker_f
      have hx_split : x - k.1 = e.symm ((e (x - k.1)).1, 0) + DX (e.symm (0, f)) := e.injective <| by
        rw [map_add, e.apply_symm_apply, heD 1, if_neg one_ne_zero, e.apply_symm_apply, pow_one, hf]; ext <;> simp
      have hπeq : π x = π (e.symm ((e (x - k.1)).1, 0)) := by
        have := congrArg π hx_split
        rw [map_sub, LinearMap.mem_ker.mp k.2, sub_zero, map_add, LinearMap.mem_ker.mp (hDX_mem _), add_zero] at this
        exact this
      rw [hπeq]; exact hπ_fix _
    · intro hy; obtain ⟨w, hw⟩ := hπ_fix_bij.2 ⟨π x, hy⟩
      rw [hΦ_eq x (e.symm (w, 0)) (congrArg Subtype.val hw).symm, Submodule.Quotient.mk_eq_zero]
      have h0 : (DX ^ (p - 1)) (e.symm (w, 0)) = 0 := e.injective (by rw [heD (p - 1), if_neg (by omega), e.apply_symm_apply, map_zero]; rfl)
      exact ⟨(hmem_num _).1, ⟨0, Subtype.ext (by rw [map_zero]; exact h0.symm)⟩⟩
  have hΦ_surj : Function.Surjective ΦY := fun z ↦ by
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨x, hx1, ⟨x₀, hx₀⟩⟩, rfl⟩
    have hxD0 : DX x.1 = 0 := by have := congrArg Subtype.val (LinearMap.mem_ker.mp hx1); simpa [hDK_pow 1 x] using this
    have he1 : (e x.1).1 = 0 := by
      have h := congrArg (fun v : K0 ↦ (e v.1).1) hx₀.symm; rw [hDK_pow, heD (p - 2), if_neg (by omega)] at h; exact h
    obtain ⟨y, hy⟩ := him_top x.1 hxD0 he1
    exact ⟨π y, by rw [hΦY_apply]; congr 1; exact Subtype.ext (Subtype.ext hy)⟩
  let eQuot : (Y ⧸ S) ≃ₗ[K] BottomLayer DK (p - 1) := LinearEquiv.ofBijective
    (Submodule.liftQ S ΦY (by rw [← hkerΦ]))
    ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hkerΦ, Submodule.mkQ_map_self],
     fun z ↦ let ⟨y, hy⟩ := hΦ_surj z; ⟨Submodule.Quotient.mk y, hy⟩⟩
  refine ⟨hvan, eQuot.symm, fun z ↦ eQuot.injective ?_⟩
  rw [eQuot.apply_symm_apply]
  rcases Submodule.Quotient.mk_surjective _ (eQuot.symm z) with ⟨y, hy⟩
  rw [← hy, show z = eQuot (Submodule.Quotient.mk y) from eQuot.symm.injective (by rw [eQuot.symm_apply_apply, hy])]
  obtain ⟨x, rfl⟩ := hπ_surj y
  change bottomLayerMap DK uAK0 hcommK0 (p - 1) (ΦY (π x)) = ΦY (uAY (π x))
  rw [hΦY_apply, ← hπA, hΦY_apply, bottomLayerMap_mkQ]; congr 1; apply Subtype.ext; apply Subtype.ext
  exact (LinearMap.congr_fun (hcommX.pow_left (p - 1)).eq x).symm

private def prodBlockIdx (w p : ℕ) (hp : 1 ≤ p) :
    (Fin w × Fin p) ≃ Fin (w * (p - 1) + w) where
  toFun ij := if h : ij.2.1 < p - 1
    then ⟨ij.1.1 * (p - 1) + ij.2.1, by have := Nat.mul_le_mul_right (p - 1) (Nat.le_pred_of_lt ij.1.2); have : (w - 1) * (p - 1) + (p - 1) = w * (p - 1) := by rw [← add_one_mul, Nat.sub_add_cancel (by have := ij.1.2; omega)]; omega⟩
    else ⟨w * (p - 1) + ij.1.1, by have := ij.1.2; omega⟩
  invFun k := if h : k.1 < w * (p - 1)
    then (⟨k.1 / (p - 1), (Nat.div_lt_iff_lt_mul (by by_contra h0; have : p - 1 = 0 := by omega; simp [this] at h)).mpr h⟩,
          ⟨k.1 % (p - 1), lt_trans (Nat.mod_lt _ (by by_contra h0; have : p - 1 = 0 := by omega; simp [this] at h)) (by omega)⟩)
    else (⟨k.1 - w * (p - 1), by have := k.2; omega⟩, ⟨p - 1, by omega⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    by_cases h : j.1 < p - 1
    · have hp1 : 0 < p - 1 := by omega
      have hlt : i.1 * (p - 1) + j.1 < w * (p - 1) := by
        have := Nat.mul_le_mul_right (p - 1) (Nat.le_pred_of_lt i.2)
        have : (w - 1) * (p - 1) + (p - 1) = w * (p - 1) := by rw [← add_one_mul, Nat.sub_add_cancel (by have := i.2; omega)]
        omega
      simp only [h, ↓reduceDIte, hlt]
      exact Prod.ext (Fin.ext (by rw [Nat.mul_add_div hp1, Nat.div_eq_of_lt h, add_zero]))
        (Fin.ext (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]))
    · have hge : ¬ w * (p - 1) + i.1 < w * (p - 1) := by omega
      simp only [h, ↓reduceDIte, hge]
      exact Prod.ext (Fin.ext (Nat.add_sub_cancel_left _ _)) (Fin.ext (by have := j.2; omega))
  right_inv k := by
    by_cases h : k.1 < w * (p - 1)
    · have hp1 : 0 < p - 1 := by by_contra h0; have : p - 1 = 0 := by omega; simp [this] at h
      simp only [h, ↓reduceDIte, Nat.mod_lt _ hp1]; exact Fin.ext (by rw [mul_comm, Nat.div_add_mod])
    · simp only [h, ↓reduceDIte, lt_irrefl]; exact Fin.ext (by omega)

private def prodSubIdx (w c : ℕ) : (Fin w × Fin c) ≃ Fin (w * c) where
  toFun ij := ⟨ij.1.1 * c + ij.2.1, by
    have := Nat.mul_le_mul_right c (Nat.le_pred_of_lt ij.1.2)
    have : (w - 1) * c + c = w * c := by rw [← add_one_mul, Nat.sub_add_cancel (by have := ij.1.2; omega)]
    omega⟩
  invFun k := (⟨k.1 / c, (Nat.div_lt_iff_lt_mul (by by_contra h0; have : c = 0 := by omega; simp [this] at k; exact k.elim0)).mpr k.2⟩,
               ⟨k.1 % c, Nat.mod_lt _ (by by_contra h0; have : c = 0 := by omega; simp [this] at k; exact k.elim0)⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    have hc : 0 < c := by have := j.2; omega
    exact Prod.ext (Fin.ext (by rw [Nat.mul_add_div hc, Nat.div_eq_of_lt j.2, add_zero]))
      (Fin.ext (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]))
  right_inv k := Fin.ext (by rw [mul_comm, Nat.div_add_mod])

private noncomputable def prodBlockEquiv (K : Type*) [Field K] (w p : ℕ) (hp : 1 ≤ p) :
    ((Fin w → K) ⊗[K] (Fin p → K)) ≃ₗ[K] (Fin (w * (p - 1) + w) → K) :=
  (prodFunEquivTensor K (Fin w) (Fin p)).symm.trans (LinearEquiv.funCongrLeft K K (prodBlockIdx w p hp).symm)

private noncomputable def prodSubEquiv (K : Type*) [Field K] (w c : ℕ) :
    ((Fin w → K) ⊗[K] (Fin c → K)) ≃ₗ[K] (Fin (w * c) → K) :=
  (prodFunEquivTensor K (Fin w) (Fin c)).symm.trans (LinearEquiv.funCongrLeft K K (prodSubIdx w c).symm)

private lemma prodBlock_blockTriangular (w p : ℕ) (hp : 1 ≤ p) :
    let m := w * (p - 1); let eB := prodBlockEquiv K w p hp; let eA := prodSubEquiv K w (p - 1)
    let uPB := eB.conj (TensorProduct.map 1 (jordanBlock K p))
    let uAB := eB.conj (TensorProduct.map (jordanBlock K w) 1)
    let uPA := eA.conj (TensorProduct.map 1 (jordanBlock K (p - 1)))
    let uAA := eA.conj (TensorProduct.map (jordanBlock K w) 1)
    (∀ v, uPB (subIncl K m w v) = subIncl K m w (uPA v)) ∧
    (∀ v, uAB (subIncl K m w v) = subIncl K m w (uAA v)) ∧
    (∀ v, quotProj K m w (uPB v) = quotProj K m w v) ∧
    (∀ v, quotProj K m w (uAB v) = jordanBlock K w (quotProj K m w v)) := by
  intro m eB eA uPB uAB uPA uAA
  let liftL : (Fin (p - 1) → K) →ₗ[K] (Fin p → K) :=
    { toFun := fun f j ↦ if h : j.1 < p - 1 then f ⟨j.1, h⟩ else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp }
  have hsub_t : ∀ (u : Fin w → K) (f : Fin (p - 1) → K),
      subIncl K m w (eA (u ⊗ₜ[K] f)) = eB (u ⊗ₜ[K] liftL f) := fun u f ↦ funext fun k ↦ by
    simp only [subIncl, LinearMap.coe_mk, AddHom.coe_mk, eA, eB, prodSubEquiv, prodBlockEquiv,
      LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, prodFunEquivTensor]
    by_cases hk : k.1 < m
    · have hp1 : 0 < p - 1 := by by_contra h0; have : p - 1 = 0 := by omega; simp [m, this] at hk
      simp only [hk, ↓reduceDIte, prodBlockIdx, prodSubIdx, liftL, LinearMap.coe_mk, AddHom.coe_mk,
        Nat.mod_lt _ hp1]; rfl
    · simp only [hk, ↓reduceDIte, prodBlockIdx, liftL, LinearMap.coe_mk, AddHom.coe_mk, lt_irrefl]; simp
  have hquot_t : ∀ (u : Fin w → K) (g : Fin p → K),
      quotProj K m w (eB (u ⊗ₜ[K] g)) = g ⟨p - 1, by omega⟩ • u := fun u g ↦ funext fun i ↦ by
    change eB (u ⊗ₜ[K] g) ⟨m + i.1, by omega⟩ = g ⟨p - 1, by omega⟩ * u i
    simp only [eB, prodBlockEquiv, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
      prodBlockIdx, show ¬ m + i.1 < m by omega, ↓reduceDIte, Nat.add_sub_cancel_left]; rfl
  have hliftJ : ∀ f : Fin (p - 1) → K, jordanBlock K p (liftL f) = liftL (jordanBlock K (p - 1) f) := fun f ↦ funext fun j ↦ by
    simp only [jordanBlock, shift, liftL, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj : j.1 < p - 1
    · simp only [hj, ↓reduceDIte]
      by_cases hj1 : j.1 + 1 < p - 1
      · simp [hj1, show j.1 + 1 < p by omega]
      · simp [hj1, show j.1 + 1 < p by omega]
    · simp [hj, show ¬ j.1 + 1 < p by have := j.2; omega]
  have hsub_all : ∀ (gA : Module.End K (Fin w → K)) (gC : Module.End K (Fin (p - 1) → K))
      (gC' : Module.End K (Fin p → K)) (hg : ∀ f, gC' (liftL f) = liftL (gC f)) (v : Fin m → K),
      eB.conj (TensorProduct.map gA gC') (subIncl K m w v) = subIncl K m w (eA.conj (TensorProduct.map gA gC) v) := by
    intro gA gC gC' hg v
    rw [show v = eA (eA.symm v) from (eA.apply_symm_apply v).symm]
    induction eA.symm v using TensorProduct.inductionOn with
    | tmul u f => simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hsub_t, eB.symm_apply_apply, eA.symm_apply_apply, TensorProduct.map_tmul, hg]
    | add _ _ hx hy => simp [map_add, hx, hy]
  refine ⟨hsub_all 1 (jordanBlock K (p - 1)) (jordanBlock K p) hliftJ,
          hsub_all (jordanBlock K w) 1 1 (fun _ ↦ rfl), ?_, ?_⟩
  · intro v; rw [show v = eB (eB.symm v) from (eB.apply_symm_apply v).symm]
    induction eB.symm v using TensorProduct.inductionOn with
    | tmul u g =>
      simp only [uPB, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, eB.symm_apply_apply, TensorProduct.map_tmul, Module.End.one_apply, hquot_t]
      congr 1; simp [jordanBlock, shift]
    | add _ _ hx hy => simp [map_add, hx, hy]
  · intro v; rw [show v = eB (eB.symm v) from (eB.apply_symm_apply v).symm]
    induction eB.symm v using TensorProduct.inductionOn with
    | tmul u g =>
      simp only [uAB, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, eB.symm_apply_apply, TensorProduct.map_tmul, Module.End.one_apply, hquot_t, map_smul]
    | add _ _ hx hy => simp [map_add, hx, hy]

private lemma cycEquivPrime (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ e : (Fin p → K) ≃ₗ[K] (ZMod p → K), ∀ v, e (jordanBlock K p v) = cycOp K p (e v) := by
  have hp1 : p ^ 1 = p := pow_one p
  have h : ∀ {q : ℕ} (hq : p ^ 1 = q), ∃ e : (Fin q → K) ≃ₗ[K] (ZMod q → K), ∀ v, e (jordanBlock K q v) = cycOp K q (e v) := by
    rintro _ rfl; exact ⟨cycOpEquiv K p 1, cycOpEquiv_map p 1⟩
  exact h hp1

private lemma polyDeg_tensor_prime_decomp (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) :
    let hp : p.Prime := Fact.out; let m := w * (p - 1)
    let uPB := (prodBlockEquiv K w p hp.one_le).conj (TensorProduct.map 1 (jordanBlock K p))
    (∀ r, 1 ≤ r → r < p → (polyDegAct K uPB r - 1) ^ p = 0 ∧ ∀ c, c ≠ p → blockCount (polyDegAct K uPB r) c = 0) ∧
    ∃ (F : Type _) (_ : AddCommGroup F) (_ : Module K F) (_ : FiniteDimensional K F)
      (fF : Module.End K F) (e : PolyDeg K (Fin (m + w)) p ≃ₗ[K] ((Fin w → K) × F)),
      (∀ z, e (polyDegAct K uPB p z) = LinearMap.prodMap 1 fF (e z)) ∧
      (fF - 1) ^ p = 0 ∧ (∀ c, c ≠ p → blockCount fF c = 0) ∧
      ∃ c₀ : K, c₀ ≠ 0 ∧ ∀ v : Fin w → K, polyDegQuot K m w p (e.symm (v, 0)) = frobEmb K w p (c₀ • v) := by
  classical
  intro hp m uPB; haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨eC, heC⟩ := cycEquivPrime (K := K) p
  let eProd : (Fin (m + w) → K) ≃ₗ[K] (Fin w × ZMod p → K) :=
    (prodBlockEquiv K w p hp.one_le).symm.trans ((TensorProduct.congr (LinearEquiv.refl K _) eC).trans (prodFunEquivTensor K (Fin w) (ZMod p)).symm)
  let σ : Equiv.Perm (Fin w × ZMod p) :=
    { toFun := fun ia ↦ (ia.1, ia.2 + 1), invFun := fun ia ↦ (ia.1, ia.2 - 1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (sub_add_cancel _ _) }
  have hσ_pow : ∀ t ia, (σ ^ t) ia = (ia.1, ia.2 + (t : ZMod p)) := fun t ↦ by
    induction t with | zero => intro _; simp | succ t ih => intro ia; rw [pow_succ', Equiv.Perm.mul_apply, ih]; exact Prod.ext rfl (by rw [Nat.cast_succ, add_assoc])
  have heProd_map : ∀ v x, eProd (uPB v) x = eProd v (σ.symm x) := fun v ⟨i, a⟩ ↦ by
    have hz : ∀ z : (Fin w → K) ⊗[K] (Fin p → K),
        ((TensorProduct.congr (LinearEquiv.refl K _) eC).trans (prodFunEquivTensor K (Fin w) (ZMod p)).symm)
          (TensorProduct.map 1 (jordanBlock K p) z) (i, a) =
        ((TensorProduct.congr (LinearEquiv.refl K _) eC).trans (prodFunEquivTensor K (Fin w) (ZMod p)).symm) z (i, a - 1) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul u g => change eC (jordanBlock K p g) a * u i = eC g (a - 1) * u i; rw [heC]; rfl
      | add _ _ hx hy => simp [map_add, hx, hy]
    simpa [eProd, uPB, LinearEquiv.conj_apply] using hz ((prodBlockEquiv K w p hp.one_le).symm v)
  have hfix_const : ∀ {k t : ℕ} (ht0 : 0 < t) (htp : t < p)
      (α : {α : Fin w × ZMod p → Fin (k + 1) // ∑ x, (α x).1 = k}),
      (monIdxPermOn (k + 1) k σ ^ t) α = α → ∀ i a, α.1 (i, a) = α.1 (i, 0) := fun {k t} ht0 htp α hfix i a ↦ by
    have hstep : ∀ n : ℕ, ∀ b : ZMod p, α.1 (i, b - ((n * t : ℕ) : ZMod p)) = α.1 (i, b) := fun n ↦ by
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro b; have h1 := congrFun (congrArg Subtype.val hfix) (i, b - ((n * t : ℕ) : ZMod p))
        rw [monIdxPermOn_pow] at h1
        have hsym : (σ ^ t).symm (i, b - ((n * t : ℕ) : ZMod p)) = (i, b - (((n + 1) * t : ℕ) : ZMod p)) :=
          (σ ^ t).injective (by rw [Equiv.apply_symm_apply, hσ_pow]; exact Prod.ext rfl (by push_cast; ring))
        rw [hsym] at h1; exact h1.trans (ih b)
    have htne : (t : ZMod p) ≠ 0 := by intro h0; have := Nat.le_of_dvd ht0 ((ZMod.natCast_eq_zero_iff t p).mp h0); omega
    let n : ℕ := ((-a) * (t : ZMod p)⁻¹).val
    have hn : (0 : ZMod p) - ((n * t : ℕ) : ZMod p) = a := by
      rw [Nat.cast_mul, show (n : ZMod p) = (-a) * (t : ZMod p)⁻¹ from ZMod.natCast_zmod_val _, mul_assoc, inv_mul_cancel₀ htne, mul_one, zero_sub, neg_neg]
    rw [← hn]; exact hstep n 0
  have hpart1 : ∀ r, 1 ≤ r → r < p → (polyDegAct K uPB r - 1) ^ p = 0 ∧ ∀ c, c ≠ p → blockCount (polyDegAct K uPB r) c = 0 := fun r hr1 hrp ↦ by
    let τ := monIdxPermOn (r + 1) r σ
    have hτp : τ ^ p = 1 := Equiv.ext fun α ↦ Subtype.ext <| funext fun ⟨i, a⟩ ↦ by
      rw [monIdxPermOn_pow]; congr 1; exact (σ ^ p).injective (by rw [Equiv.apply_symm_apply, hσ_pow, ZMod.natCast_self, add_zero]; rfl)
    have hfree := permOp_free_of_free_action (K := K) p 1 τ (by simpa using hτp) fun α t ht hstab ↦ by
      have hconst := hfix_const ht (by simpa using t.2) α hstab
      have hsum : r = p * ∑ i : Fin w, (α.1 (i, 0)).1 := by
        rw [← α.2, Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [hconst i]; simp [ZMod.card]
      have := Nat.le_of_dvd hr1 ⟨_, hsum⟩; omega
    have hmap : ∀ f, polyDegPermModel K eProd r (polyDegAct K uPB r f) = permOp K τ (polyDegPermModel K eProd r f) := fun f ↦
      funext fun α ↦ polyDegPermModel_map K eProd σ heProd_map r f α
    rw [pow_one] at hfree
    refine ⟨LinearMap.ext fun f ↦ (polyDegPermModel K eProd r).injective ?_, fun c hc ↦ by
      rw [blockCount_conj _ _ (polyDegPermModel K eProd r) hmap c]; exact hfree.2 c hc⟩
    have hp_conj : ∀ k f, polyDegPermModel K eProd r (((polyDegAct K uPB r - 1) ^ k) f) =
        ((permOp K τ - 1) ^ k) (polyDegPermModel K eProd r f) := fun k ↦ by
      induction k with | zero => intro _; rfl | succ k ih => intro f; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; change polyDegPermModel K eProd r (polyDegAct K uPB r _ - _) = _; rw [map_sub, hmap, ih]; rfl
    rw [hp_conj, hfree.1]; simp
  let normIdx (i₀ : Fin w) : {α : Fin w × ZMod p → Fin (p + 1) // ∑ x, (α x).1 = p} :=
    ⟨fun ia ↦ if ia.1 = i₀ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩
  have hnorm_inj : Function.Injective normIdx := fun i₁ i₂ h ↦ by
    have hv := congrFun (congrArg Subtype.val h) (i₁, 0); simp only [normIdx, ↓reduceIte] at hv
    by_contra hne; simp only [hne, ↓reduceIte] at hv; exact absurd (congrArg Fin.val hv) (by decide)
  let τp := monIdxPermOn (p + 1) p σ
  have hnorm_fix : ∀ i₀, τp (normIdx i₀) = normIdx i₀ := fun i₀ ↦ Subtype.ext <| funext fun ⟨_, _⟩ ↦ rfl
  let isNorm α := ∃ i₀, α = normIdx i₀
  let FreeIdx := {α // ¬ isNorm α}
  let τF : Equiv.Perm FreeIdx :=
    { toFun := fun x ↦ ⟨τp x.1, fun ⟨i₀, hi⟩ ↦ x.2 ⟨i₀, τp.injective (hi.trans (hnorm_fix i₀).symm)⟩⟩
      invFun := fun x ↦ ⟨τp.symm x.1, fun ⟨i₀, hi⟩ ↦ x.2 ⟨i₀, by rw [← Equiv.apply_symm_apply τp x.1, hi, hnorm_fix]⟩⟩
      left_inv := fun x ↦ Subtype.ext (τp.symm_apply_apply x.1), right_inv := fun x ↦ Subtype.ext (τp.apply_symm_apply x.1) }
  have hτF_pow : ∀ t (x : FreeIdx), ((τF ^ t) x).1 = (τp ^ t) x.1 := fun t ↦ by
    induction t with | zero => intro _; rfl | succ t ih => intro x; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact congrArg τp (ih x)
  have hτF_free := permOp_free_of_free_action (K := K) p 1 τF
    (Equiv.ext fun x ↦ Subtype.ext (by rw [hτF_pow, pow_one]; ext ⟨i, a⟩; rw [monIdxPermOn_pow]; congr 1; exact (σ ^ p).injective (by rw [Equiv.apply_symm_apply, hσ_pow, ZMod.natCast_self, add_zero]; rfl)))
    fun x t ht hstab ↦ by
      have hconst := hfix_const ht (by simpa using t.2) x.1 (by rw [← hτF_pow, hstab])
      have hsum1 : ∑ i : Fin w, (x.1.1 (i, 0)).1 = 1 := Nat.eq_of_mul_eq_mul_left hp.pos <| by
        rw [mul_one, ← x.1.2, Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [hconst i]; simp [ZMod.card]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin w, 0 < (x.1.1 (i₀, 0)).1 := by by_contra hall; push Not at hall; simp [fun i ↦ Nat.le_zero.mp (hall i)] at hsum1
      have hi₀1 : (x.1.1 (i₀, 0)).1 = 1 := le_antisymm (hsum1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)) hi₀
      refine x.2 ⟨i₀, Subtype.ext <| funext fun ⟨i, a⟩ ↦ Fin.ext ?_⟩
      rw [hconst i a]; simp only [normIdx]; by_cases hi : i = i₀
      · subst hi; simp [hi₀1]
      · simp only [hi, ↓reduceIte]
        have hs := Finset.add_sum_erase (s := Finset.univ) (f := fun j : Fin w ↦ (x.1.1 (j, 0)).1) (Finset.mem_univ i₀)
        rw [hi₀1, hsum1] at hs; exact Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ Finset.univ.erase i₀, (x.1.1 (j, 0)).1 = 0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  let eSplit : ({α : Fin w × ZMod p → Fin (p + 1) // ∑ x, (α x).1 = p} → K) ≃ₗ[K] ((Fin w → K) × (FreeIdx → K)) :=
    { toFun := fun v ↦ (fun i ↦ v (normIdx i), fun x ↦ v x.1)
      invFun := fun fg α ↦ if h : isNorm α then fg.1 (Classical.choose h) else fg.2 ⟨α, h⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ by by_cases h : isNorm α <;> [simp only [h, ↓reduceDIte, ← Classical.choose_spec h]; simp [h]]
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext (funext fun i ↦ by have h : isNorm (normIdx i) := ⟨i, rfl⟩; simp only [h, ↓reduceDIte]; congr 1; exact hnorm_inj (Classical.choose_spec h).symm) (funext fun x ↦ by simp [x.2]) }
  let eTot := (polyDegPermModel K eProd p).trans eSplit
  have hcyc_top : ∀ a : ZMod p, eC.symm (Pi.single a 1) ⟨p - 1, by omega⟩ = eC.symm (Pi.single 0 1) ⟨p - 1, by omega⟩ := by
    have hstep : ∀ n : ℕ, eC.symm (Pi.single (n : ZMod p) 1) ⟨p - 1, by omega⟩ = eC.symm (Pi.single 0 1) ⟨p - 1, by omega⟩ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : eC.symm (Pi.single ((n + 1 : ℕ) : ZMod p) 1) = jordanBlock K p (eC.symm (Pi.single (n : ZMod p) 1)) :=
          eC.injective (by rw [eC.apply_symm_apply, heC, eC.apply_symm_apply, cycOp_single, Nat.cast_succ])
        rw [h1, ← ih]; simp [jordanBlock, shift]
    intro a; simpa [ZMod.natCast_zmod_val] using hstep a.val
  let c1 : K := eC.symm (Pi.single (0 : ZMod p) 1) ⟨p - 1, by omega⟩
  have hc1_ne : c1 ≠ 0 := fun h0 ↦ by
    have hall : ∀ g : ZMod p → K, eC.symm g ⟨p - 1, by omega⟩ = 0 := fun g ↦ by
      rw [show g = ∑ a : ZMod p, g a • Pi.single a (1 : K) from funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
      simp [Finset.sum_apply, hcyc_top, c1, h0]
    have h := hall (eC (Pi.single ⟨p - 1, by omega⟩ 1)); rw [eC.symm_apply_apply, Pi.single_eq_same] at h; exact one_ne_zero h
  refine ⟨hpart1, FreeIdx → K, inferInstance, inferInstance, inferInstance, permOp K τF, eTot, ?_, by simpa using hτF_free.1, by simpa using hτF_free.2, c1 ^ p, pow_ne_zero p hc1_ne, ?_⟩
  · intro z; refine Prod.ext (funext fun i ↦ ?_) (funext fun x ↦ ?_)
    · change polyDegPermModel K eProd p (polyDegAct K uPB p z) (normIdx i) = polyDegPermModel K eProd p z (normIdx i)
      rw [polyDegPermModel_map K eProd σ heProd_map p z (normIdx i)]; congr 1
    · change polyDegPermModel K eProd p (polyDegAct K uPB p z) x.1 = polyDegPermModel K eProd p z (τp.symm x.1)
      rw [polyDegPermModel_map K eProd σ heProd_map p z x.1]; rfl
  · intro v; apply Subtype.ext
    rw [show v = ∑ i : Fin w, v i • Pi.single i (1 : K) from funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply],
      show (∑ i : Fin w, v i • Pi.single i (1 : K), (0 : FreeIdx → K)) = ∑ i : Fin w, v i • (Pi.single i (1 : K), (0 : FreeIdx → K)) by ext <;> simp,
      Finset.smul_sum, map_sum, map_sum, map_sum, Submodule.coe_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [map_smul, map_smul, smul_comm, map_smul, SetLike.val_smul, SetLike.val_smul]; congr 1
    have hsing : eSplit.symm (Pi.single i₀ (1 : K), 0) = Pi.single (normIdx i₀) 1 := funext fun α ↦ by
      dsimp only [eSplit, LinearEquiv.coe_symm_mk]; by_cases h : isNorm α
      · simp only [h, ↓reduceDIte, Pi.single_apply]
        have hiff : Classical.choose h = i₀ ↔ α = normIdx i₀ := ⟨fun h0 ↦ (Classical.choose_spec h).trans (by rw [h0]), fun hα ↦ hnorm_inj ((Classical.choose_spec h).symm.trans hα)⟩
        simp [hiff]
      · simp [h, Pi.single_eq_of_ne (show α ≠ normIdx i₀ from fun hα ↦ h ⟨i₀, hα⟩)]
    have hval : (eTot.symm (Pi.single i₀ 1, 0)).1 = polyHom K eProd.symm.toLinearMap (∏ a : ZMod p, MvPolynomial.X (i₀, a)) := by
      change (polyHom K eProd.symm.toLinearMap ((polyDegEquivFunOn K (Fin w × ZMod p) p).symm (eSplit.symm (Pi.single i₀ 1, 0))).1) = _
      rw [hsing]; congr 1
      change (∑ α, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1) (Pi.single (normIdx i₀) (1 : K) α)) = _
      rw [Finset.sum_eq_single (normIdx i₀) (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      have hprod : ∀ s : Finset (ZMod p), (∏ a ∈ s, (MvPolynomial.X (i₀, a) : MvPolynomial (Fin w × ZMod p) K)) =
          MvPolynomial.monomial (∑ a ∈ s, Finsupp.single (i₀, a) 1) 1 := fun s ↦ by
        induction s using Finset.induction_on with | empty => simp | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hprod Finset.univ]; congr 1; ext ⟨i, a⟩
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, normIdx, Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hi : i = i₀
      · subst hi; simp [Finset.sum_eq_single a]
      · simp [hi, Finset.sum_eq_zero]
    have hq_e : ∀ a : ZMod p, quotProj K m w (eProd.symm (Pi.single (i₀, a) 1)) = c1 • Pi.single i₀ 1 := fun a ↦ by
      have h1 : prodFunEquivTensor K (Fin w) (ZMod p) (Pi.single (i₀, a) (1 : K)) = Pi.single i₀ (1 : K) ⊗ₜ[K] Pi.single a (1 : K) :=
        (prodFunEquivTensor K (Fin w) (ZMod p)).symm.injective (by rw [LinearEquiv.symm_apply_apply]; funext ⟨i, b⟩; change Pi.single (i₀, a) (1 : K) (i, b) = Pi.single a (1 : K) b * Pi.single i₀ (1 : K) i; simp only [Pi.single_apply, Prod.mk.injEq]; by_cases h1 : i = i₀ <;> by_cases h2 : b = a <;> simp [h1, h2])
      change quotProj K m w (prodBlockEquiv K w p hp.one_le ((TensorProduct.congr (LinearEquiv.refl K _) eC.symm) (prodFunEquivTensor K (Fin w) (ZMod p) (Pi.single (i₀, a) 1)))) = _
      rw [h1, TensorProduct.congr_tmul, LinearEquiv.refl_apply]; funext i
      change (prodBlockEquiv K w p hp.one_le (Pi.single i₀ 1 ⊗ₜ[K] eC.symm (Pi.single a 1))) ⟨m + i.1, by omega⟩ = c1 * Pi.single i₀ 1 i
      simp only [prodBlockEquiv, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, prodBlockIdx, show ¬ m + i.1 < m by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      change eC.symm (Pi.single a 1) ⟨p - 1, by omega⟩ * Pi.single i₀ 1 i = _; rw [hcyc_top a]
    change polyHom K (quotProj K m w) (eTot.symm (Pi.single i₀ 1, 0)).1 = (frobEmb K w p (c1 ^ p • Pi.single i₀ 1)).1
    rw [hval, ← AlgHom.comp_apply, ← polyHom_comp, map_prod]
    have hX : ∀ a : ZMod p, polyHom K ((quotProj K m w).comp eProd.symm.toLinearMap) (MvPolynomial.X (i₀, a)) = MvPolynomial.C c1 * MvPolynomial.X i₀ := fun a ↦ by
      simp only [polyHom, MvPolynomial.aeval_X, LinearMap.comp_apply, LinearEquiv.coe_coe, hq_e a, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀ (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [MvPolynomial.C_mul']
    simp_rw [hX]; rw [Finset.prod_const, Finset.card_univ, ZMod.card, mul_pow, ← map_pow, MvPolynomial.C_mul', frobEmb_val]
    rw [Finset.sum_eq_single i₀ (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma koszulSub_walk_equiv (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (w : ℕ) :
    let hp : p.Prime := Fact.out; let m := w * (p - 1)
    let uPB := (prodBlockEquiv K w p hp.one_le).conj (TensorProduct.map 1 (jordanBlock K p))
    let uAB := (prodBlockEquiv K w p hp.one_le).conj (TensorProduct.map (jordanBlock K w) 1)
    let uPA := (prodSubEquiv K w (p - 1)).conj (TensorProduct.map 1 (jordanBlock K (p - 1)))
    let uAA := (prodSubEquiv K w (p - 1)).conj (TensorProduct.map (jordanBlock K w) 1)
    let K0 := LinearMap.ker (polyDegQuot K m w p)
    have hK0_P : ∀ x ∈ K0, polyDegAct K uPB p x ∈ K0 := fun x hx ↦ by
      rw [LinearMap.mem_ker, (koszulSub_exact K hp.one_le uPB uPA 1 (prodBlock_blockTriangular w p hp.one_le).1 (prodBlock_blockTriangular w p hp.one_le).2.2.1).2.1, LinearMap.mem_ker.mp hx, map_zero]
    have hK0_A : ∀ x ∈ K0, polyDegAct K uAB p x ∈ K0 := fun x hx ↦ by
      rw [LinearMap.mem_ker, (koszulSub_exact K hp.one_le uAB uAA (jordanBlock K w) (prodBlock_blockTriangular w p hp.one_le).2.1 (prodBlock_blockTriangular w p hp.one_le).2.2.2).2.1, LinearMap.mem_ker.mp hx, map_zero]
    have hcommK0 : Commute ((polyDegAct K uPB p).restrict hK0_P - 1) ((polyDegAct K uAB p).restrict hK0_A) := LinearMap.ext fun x ↦ Subtype.ext <| by
      have hcommB : Commute uPB uAB := by
        rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply (prodBlockEquiv K w p hp.one_le).symm.injective
        simp only [uPB, uAB, Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        induction (prodBlockEquiv K w p hp.one_le).symm v using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
      have hpc : Commute (polyDegAct K uPB p) (polyDegAct K uAB p) := by
        rw [Commute, SemiconjBy, ← polyDegAct_mul, ← polyDegAct_mul, hcommB.eq]
      exact LinearMap.congr_fun (hpc.sub_left (Commute.one_left _)).eq x.1
    have hcommE : Commute (extMap p uPA - 1) (extMap p uAA) := by
      have hcommA : Commute uPA uAA := by
        rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply (prodSubEquiv K w (p - 1)).symm.injective
        simp only [uPA, uAA, Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        induction (prodSubEquiv K w (p - 1)).symm v using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
      exact (by rw [Commute, SemiconjBy, ← extMap_mul, ← extMap_mul, hcommA.eq] : Commute (extMap p uPA) (extMap p uAA)).sub_left (Commute.one_left _)
    ∀ c', 1 ≤ c' → c' ≤ p - 1 →
      LayerEquiv (extMap p uPA - 1) (extMap p uAA) hcommE c'
        ((polyDegAct K uPB p).restrict hK0_P - 1) ((polyDegAct K uAB p).restrict hK0_A) hcommK0 c' := by
  intro hp m uPB uAB uPA uAA K0 hK0_P hK0_A hcommK0 hcommE
  have htri := prodBlock_blockTriangular (K := K) w p hp.one_le
  have hexP := koszulSub_exact K hp.one_le uPB uPA 1 htri.1 htri.2.2.1
  have hexA := koszulSub_exact K hp.one_le uAB uAA (jordanBlock K w) htri.2.1 htri.2.2.2
  have hcommB : Commute uPB uAB := LinearMap.ext fun v ↦ (prodBlockEquiv K w p hp.one_le).symm.injective <| by
    simp only [uPB, uAB, Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    induction (prodBlockEquiv K w p hp.one_le).symm v using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
  have hcommA : Commute uPA uAA := LinearMap.ext fun v ↦ (prodSubEquiv K w (p - 1)).symm.injective <| by
    simp only [uPA, uAA, Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    induction (prodSubEquiv K w (p - 1)).symm v using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
  have hcommK : ∀ b, Commute (koszulSubAct K uPB uPA p b - 1) (koszulSubAct K uAB uAA p b) := fun b ↦
    (Commute.sub_left (by
      rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro f ω
      simp only [koszulSubAct, Module.End.mul_apply, TensorProduct.map_tmul]
      congr 1
      · exact LinearMap.congr_fun (by rw [← polyDegAct_mul, ← polyDegAct_mul, hcommB.eq]) f
      · exact LinearMap.congr_fun (by rw [← extMap_mul, ← extMap_mul, hcommA.eq]) ω) (Commute.one_left _))
  have hfreeK : ∀ b, 1 ≤ b → b ≤ p - 1 →
      (koszulSubAct K uPB uPA p b - 1) ^ p = 0 ∧ ∀ c, c ≠ p → blockCount (koszulSubAct K uPB uPA p b) c = 0 := fun b hb1 hbp ↦ by
    have hpoly := (polyDeg_tensor_prime_decomp (K := K) p w).1 (p - b) (by omega) (by omega)
    have huPA_p : uPA ^ p = 1 := LinearMap.ext fun v ↦ (prodSubEquiv K w (p - 1)).symm.injective <| by
      have hp1 : ∀ t z, ((TensorProduct.map (1 : Module.End K (Fin w → K)) (jordanBlock K (p - 1))) ^ t) z =
          TensorProduct.map 1 (jordanBlock K (p - 1) ^ t) z := fun t ↦ by
        induction t with | zero => intro z; simp | succ t ih => intro z; rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; induction z using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
      have hconj : ∀ t v, (prodSubEquiv K w (p - 1)).symm ((uPA ^ t) v) = ((TensorProduct.map 1 (jordanBlock K (p - 1))) ^ t) ((prodSubEquiv K w (p - 1)).symm v) := fun t ↦ by
        induction t with | zero => intro _; rfl | succ t ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; simp [uPA, LinearEquiv.conj_apply]
      rw [hconj, hp1, jordanBlock_pow_prime_pow (K := K) p (Nat.sub_le p 1) (N := 1)]; simp
    have hext_p : (extMap b uPA - 1) ^ p = 0 := by rw [sub_one_pow_prime_pow p _ 1, pow_one, extMap_pow, huPA_p, extMap_one, sub_self]
    refine ⟨tensorMap_sub_one_pow_prime p hpoly.1 hext_p, fun c hc ↦ ?_⟩
    have hbc := blockCount_tensor_of_free_left p 1 (polyDegAct K uPB (p - b)) (by simpa using hpoly.1)
      (by simpa using hpoly.2) (extMap b uPA) (by rw [pow_one, extMap_pow, huPA_p, extMap_one]) c
    simpa [hc] using hbc
  have hwalk : ∀ k (hk : k ≤ p - 1) (c' : ℕ), 1 ≤ c' → c' ≤ p - 1 →
      let cFlip := if Even k then c' else p - c'
      let Im := LinearMap.range (koszulSubDiff K m w p (k + 1) (Nat.succ_pos k) (by omega))
      have hImP : ∀ x ∈ Im, koszulSubAct K uPB uPA p k x ∈ Im := fun _ ⟨y, hy⟩ ↦ ⟨koszulSubAct K uPB uPA p (k + 1) y, by rw [hexP.1 _ (Nat.succ_pos k) (by omega), hy]⟩
      have hImA : ∀ x ∈ Im, koszulSubAct K uAB uAA p k x ∈ Im := fun _ ⟨y, hy⟩ ↦ ⟨koszulSubAct K uAB uAA p (k + 1) y, by rw [hexA.1 _ (Nat.succ_pos k) (by omega), hy]⟩
      have hImC : Commute ((koszulSubAct K uPB uPA p k).restrict hImP - 1) ((koszulSubAct K uAB uAA p k).restrict hImA) :=
        LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hcommK k).eq x.1)
      LayerEquiv ((koszulSubAct K uPB uPA p k).restrict hImP - 1) ((koszulSubAct K uAB uAA p k).restrict hImA) hImC cFlip
        ((polyDegAct K uPB p).restrict hK0_P - 1) ((polyDegAct K uAB p).restrict hK0_A) hcommK0 c' := by
    intro k; induction k with
    | zero =>
      intro _ c' _ _
      let e0 : LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.one_le) ≃ₗ[K] K0 :=
        LinearEquiv.ofBijective
          { toFun := fun x ↦ ⟨koszulSubZeroEquiv K m w p x.1, by rw [hexP.2.2.2.1]; obtain ⟨y, hy⟩ := x.2; exact ⟨y, congrArg _ hy⟩⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
          ⟨fun _ _ h ↦ Subtype.ext ((koszulSubZeroEquiv K m w p).injective (congrArg Subtype.val h)),
           fun ⟨z, hz⟩ ↦ by
             rw [hexP.2.2.2.1] at hz; obtain ⟨y, hy⟩ := hz
             exact ⟨⟨koszulSubDiff K m w p 1 le_rfl hp.one_le y, ⟨y, rfl⟩⟩, Subtype.ext hy⟩⟩
      have he0P : ∀ x, e0 (((koszulSubAct K uPB uPA p 0).restrict _ - 1) x) = ((polyDegAct K uPB p).restrict hK0_P - 1) (e0 x) := fun x ↦ Subtype.ext <| by
        change koszulSubZeroEquiv K m w p (koszulSubAct K uPB uPA p 0 x.1 - x.1) = polyDegAct K uPB p (koszulSubZeroEquiv K m w p x.1) - koszulSubZeroEquiv K m w p x.1
        rw [map_sub]; congr 1; induction x.1 using TensorProduct.inductionOn with
        | tmul f ω => simp [koszulSubAct, koszulSubZeroEquiv, extMap_zero]
        | add _ _ hx hy => simp [map_add, hx, hy]
      have he0A : ∀ x, e0 ((koszulSubAct K uAB uAA p 0).restrict _ x) = (polyDegAct K uAB p).restrict hK0_A (e0 x) := fun x ↦ Subtype.ext <| by
        change koszulSubZeroEquiv K m w p (koszulSubAct K uAB uAA p 0 x.1) = polyDegAct K uAB p (koszulSubZeroEquiv K m w p x.1)
        induction x.1 using TensorProduct.inductionOn with
        | tmul f ω => simp [koszulSubAct, koszulSubZeroEquiv, extMap_zero]
        | add _ _ hx hy => simp [map_add, hx, hy]
      simpa using LayerEquiv.ofEquiv e0 he0P he0A c'
    | succ k ih =>
      intro hk c' hc1 hcp
      have hflip_rng : 1 ≤ (if Even k then c' else p - c') ∧ (if Even k then c' else p - c') ≤ p - 1 := by split_ifs <;> omega
      have hflip_step : p - (if Even k then c' else p - c') = if Even (k + 1) then c' else p - c' := by
        by_cases he : Even k <;> simp [he, Nat.even_add_one]; omega
      let ImK := LinearMap.range (koszulSubDiff K m w p (k + 1) (Nat.succ_pos k) (by omega))
      let KerK := LinearMap.ker (koszulSubDiff K m w p (k + 1) (Nat.succ_pos k) (by omega))
      have hKerP : ∀ x ∈ KerK, koszulSubAct K uPB uPA p (k + 1) x ∈ KerK := fun x hx ↦ by
        rw [LinearMap.mem_ker, hexP.1 _ (Nat.succ_pos k) (by omega), LinearMap.mem_ker.mp hx, map_zero]
      have hKerA : ∀ x ∈ KerK, koszulSubAct K uAB uAA p (k + 1) x ∈ KerK := fun x hx ↦ by
        rw [LinearMap.mem_ker, hexA.1 _ (Nat.succ_pos k) (by omega), LinearMap.mem_ker.mp hx, map_zero]
      have hKerC : Commute ((koszulSubAct K uPB uPA p (k + 1)).restrict hKerP - 1) ((koszulSubAct K uAB uAA p (k + 1)).restrict hKerA) :=
        LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hcommK (k + 1)).eq x.1)
      have hfree := hfreeK (k + 1) (Nat.succ_pos k) hk
      have hHeller : LayerEquiv _ _ _ (if Even k then c' else p - c')
          ((koszulSubAct K uPB uPA p (k + 1)).restrict hKerP - 1) ((koszulSubAct K uAB uAA p (k + 1)).restrict hKerA) hKerC
          (p - (if Even k then c' else p - c')) :=
        bottomLayer_heller_equiv p hKerC (hcommK (k + 1)) _ KerK.subtype (koszulSubDiff K m w p (k + 1) (Nat.succ_pos k) (by omega)).rangeRestrict
          Subtype.val_injective LinearMap.rangeRestrict_surjective (by ext x; simp [KerK, LinearMap.mem_ker])
          (fun _ ↦ rfl) (fun x ↦ Subtype.ext (hexA.1 _ (Nat.succ_pos k) (by omega) x))
          (fun _ ↦ rfl) (fun x ↦ Subtype.ext (hexP.1 _ (Nat.succ_pos k) (by omega) x))
          hfree.1 hfree.2 hflip_rng.1 hflip_rng.2
      have hker_eq := hexP.2.2.2.2.1 (k + 1) (Nat.succ_pos k) (by omega)
      let eNext : LinearMap.range (koszulSubDiff K m w p (k + 2) (Nat.succ_pos _) (by omega)) ≃ₗ[K] KerK :=
        LinearEquiv.ofBijective
          { toFun := fun x ↦ ⟨koszulSubCongr K (Nat.add_sub_cancel (k + 1) 1) x.1, by rw [hker_eq]; obtain ⟨y, hy⟩ := x.2; exact ⟨y, congrArg _ hy⟩⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
          ⟨fun _ _ h ↦ Subtype.ext ((koszulSubCongr K (Nat.add_sub_cancel (k + 1) 1)).injective (congrArg Subtype.val h)),
           fun ⟨z, hz⟩ ↦ by rw [hker_eq] at hz; obtain ⟨y, hy⟩ := hz; exact ⟨⟨koszulSubDiff K m w p (k + 2) (Nat.succ_pos _) (by omega) y, ⟨y, rfl⟩⟩, Subtype.ext hy⟩⟩
      have heNext : ∀ (vB : Module.End K (Fin (m + w) → K)) (vA : Module.End K (Fin m → K)) x,
          koszulSubCongr K (Nat.add_sub_cancel (k + 1) 1) (koszulSubAct K vB vA p (k + 1 + 1 - 1) x) =
            koszulSubAct K vB vA p (k + 1) (koszulSubCongr K (Nat.add_sub_cancel (k + 1) 1) x) := fun vB vA x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul f ω =>
          simp only [koszulSubAct, koszulSubCongr, TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
          congr 1; exact Subtype.ext rfl
        | add _ _ hx hy => simp [map_add, hx, hy]
      have hstep_eq : LayerEquiv _ _ _ (if Even (k + 1) then c' else p - c')
          ((koszulSubAct K uPB uPA p (k + 1)).restrict hKerP - 1) ((koszulSubAct K uAB uAA p (k + 1)).restrict hKerA) hKerC
          (if Even (k + 1) then c' else p - c') :=
        LayerEquiv.ofEquiv eNext
          (fun x ↦ Subtype.ext (by change koszulSubCongr K _ (koszulSubAct K uPB uPA p _ x.1 - x.1) = _; rw [map_sub, heNext]; rfl))
          (fun x ↦ Subtype.ext (heNext uAB uAA x.1)) _
      rw [← hflip_step] at hstep_eq
      exact hstep_eq.trans (hHeller.symm.trans (ih (by omega) c' hc1 hcp))
  intro c' hc1 hcp
  have hp_even : Even (p - 1) := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t, by omega⟩
  have htop_eq := hwalk (p - 1) le_rfl c' hc1 hcp
  simp only [hp_even, ↓reduceIte] at htop_eq
  have hd_inj : Function.Injective (koszulSubDiff K m w p (p - 1 + 1) (Nat.succ_pos _) (by rw [Nat.sub_add_cancel hp.one_le])) := by
    rw [← LinearMap.ker_eq_bot]
    have h0 : ∀ {r' : ℕ} (h : r' = p), LinearMap.ker (koszulSubDiff K m w p r' (by omega) (by omega)) = ⊥ := by rintro _ rfl; exact hexP.2.2.2.2.2
    exact h0 (Nat.sub_add_cancel hp.one_le)
  let eTop : (⋀[K]^p (Fin m → K)) ≃ₗ[K] LinearMap.range (koszulSubDiff K m w p (p - 1 + 1) (Nat.succ_pos _) (by omega)) :=
    ((koszulSubTopEquiv K m w p).symm.trans (koszulSubCongr K (Nat.sub_add_cancel hp.one_le).symm)).trans
      (LinearEquiv.ofInjective _ hd_inj)
  have heTop : ∀ (vB : Module.End K (Fin (m + w) → K)) (vA : Module.End K (Fin m → K)) z,
      koszulSubAct K vB vA p (p - 1) (eTop z).1 = (eTop (extMap p vA z)).1 := fun vB vA z ↦ by
    have h1 : ∀ z', koszulSubAct K vB vA p p ((koszulSubTopEquiv K m w p).symm z') = (koszulSubTopEquiv K m w p).symm (extMap p vA z') := fun z' ↦ by
      apply (koszulSubTopEquiv K m w p).injective; rw [LinearEquiv.apply_symm_apply]
      generalize (koszulSubTopEquiv K m w p).symm z' = y; induction y using TensorProduct.inductionOn with
      | tmul f ω =>
        have hf1 : (polyDegAct K vB (p - p) f).1 = f.1 := by
          have : ∀ {d : ℕ} (h : d = 0) (g : PolyDeg K (Fin (m + w)) d), (polyDegAct K vB d g).1 = g.1 := by
            rintro _ rfl g; rw [MvPolynomial.mem_homogeneousSubmodule_zero_iff] at g; obtain ⟨c, hc⟩ := g.2; rw [← hc]; simp [polyDegAct, polyAct, polyHom]
          exact this (Nat.sub_self p) f
        simp only [koszulSubAct, koszulSubTopEquiv, LinearEquiv.trans_apply, TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul, map_smul]; congr 1
        exact congrArg (fun g : PolyDeg K (Fin (m + w)) (p - p) ↦ g.1.coeff 0) (Subtype.ext hf1)
      | add _ _ hx hy => simp [map_add, hx, hy]
    have h2 : ∀ y, koszulSubCongr K (Nat.sub_add_cancel hp.one_le).symm (koszulSubAct K vB vA p p y) =
        koszulSubAct K vB vA p (p - 1 + 1) (koszulSubCongr K (Nat.sub_add_cancel hp.one_le).symm y) := fun y ↦ by
      induction y using TensorProduct.inductionOn with | tmul _ _ => rfl | add _ _ hx hy => simp [map_add, hx, hy]
    change koszulSubAct K vB vA p (p - 1) (koszulSubDiff K m w p _ _ _ _) = koszulSubDiff K m w p _ _ _ _
    rw [← (koszulSub_exact K hp.one_le vB vA _ _ _).1]
    · congr 1; rw [← h1, ← h2]
    all_goals first | exact htri.1 | exact htri.2.2.1 | exact htri.2.1 | exact htri.2.2.2
  exact (LayerEquiv.ofEquiv eTop
    (fun z ↦ Subtype.ext (by change (eTop (extMap p uPA z - z)).1 = _; rw [map_sub, ← heTop uPB uPA]; rfl))
    (fun z ↦ Subtype.ext (heTop uAB uAA z).symm) c').trans htop_eq

end PSubOneHelpers

/-! ### Private Helpers: Duality, Degree-1 Layer, Exterior Retraction, and Lucas Closure -/

section GeneralHelpers

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private lemma extMap_one_add_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {D : Module.End K M} (hD : D ^ p = 0) (r : ℕ) :
    (extMap r (1 + D) - 1) ^ p = 0 := by
  have h1p : (1 + D) ^ p = 1 := by
    rw [(Commute.one_left D).add_pow_prime_of_charP (K := K) p, one_pow, hD, add_zero]
  rw [show p = p ^ 1 from (pow_one p).symm, sub_one_pow_prime_pow p _ 1, pow_one, extMap_pow, h1p, extMap_one, sub_self]

private lemma exists_dual_inv_jordanBlock_equiv (d : ℕ) :
    ∃ (uInv : Module.End K (Fin d → K)) (θ : Module.Dual K (Fin d → K) ≃ₗ[K] (Fin d → K)),
      uInv * jordanBlock K d = 1 ∧ jordanBlock K d * uInv = 1 ∧
      ∀ φ, θ (uInv.dualMap φ) = jordanBlock K d (θ φ) := by
  obtain ⟨ux, hux⟩ := isUnit_of_isUnipotent (isUnipotent_jordanBlock K d)
  let uInv : Module.End K (Fin d → K) := (ux⁻¹ : (Module.End K (Fin d → K))ˣ)
  have hl : uInv * jordanBlock K d = 1 := by simp [uInv, ← hux]
  have hr : jordanBlock K d * uInv = 1 := by simp [uInv, ← hux]
  have huInv : IsUnipotent uInv := by
    obtain ⟨N, hN⟩ := isUnipotent_jordanBlock (K := K) d
    refine ⟨N, ?_⟩
    have hcomm : Commute (-uInv) (jordanBlock K d - 1) := by
      rw [Commute, SemiconjBy, neg_mul, mul_neg, mul_sub, sub_mul, hl, hr, mul_one, one_mul]
    rw [show uInv - 1 = (-uInv) * (jordanBlock K d - 1) by rw [neg_mul, mul_sub, hl, mul_one]; abel,
      hcomm.mul_pow, hN, mul_zero]
  have hunip : IsUnipotent uInv.dualMap := by
    obtain ⟨N, hN⟩ := huInv; refine ⟨N, ?_⟩
    have hdp : ∀ k, (uInv.dualMap - 1) ^ k = ((uInv - 1) ^ k).dualMap := fun k ↦ by
      induction k with
      | zero => ext _ _; simp
      | succ k ih => rw [pow_succ', pow_succ, ih]; ext _ _; simp
    rw [hdp, hN]; ext _ _; simp
  obtain ⟨θ, hθ⟩ := exists_linearEquiv_of_blockCount_eq hunip (isUnipotent_jordanBlock K d)
    fun m ↦ blockCount_dual_inv_eq hr hl m
  exact ⟨uInv, θ, hl, hr, hθ⟩

private lemma lTensor_shift_layer_equiv (w : ℕ) {c : ℕ} (hc1 : 1 ≤ c) :
    ∃ e : (Fin w → K) ≃ₗ[K] BottomLayer (LinearMap.lTensor (Fin w → K) (shift K c)) c,
      ∀ v, e (jordanBlock K w v) =
        bottomLayerMap (LinearMap.lTensor (Fin w → K) (shift K c))
          (LinearMap.rTensor (Fin c → K) (jordanBlock K w))
          (commute_tensor_jordanBlock w c) c (e v) := by
  let D := LinearMap.lTensor (Fin w → K) (shift K c)
  have hDp : ∀ k, D ^ k = LinearMap.lTensor (Fin w → K) (shift K c ^ k) := fun k ↦ by
    induction k with | zero => exact TensorProduct.ext' fun _ _ ↦ by simp | succ k ih => exact TensorProduct.ext' fun _ _ ↦ by rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; simp [D]
  have hmem : ∀ v : Fin w → K, (v ⊗ₜ[K] Pi.single (⟨0, hc1⟩ : Fin c) (1 : K)) ∈ layerNum D c := fun v ↦
    ⟨LinearMap.mem_ker.mpr (by change v ⊗ₜ[K] shift K c (Pi.single ⟨0, hc1⟩ 1) = 0; rw [show shift K c (Pi.single ⟨0, hc1⟩ (1 : K)) = 0 from funext fun i ↦ by rw [shift_apply_val]; split_ifs with h <;> [exact Pi.single_eq_of_ne (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega) 1; rfl], TensorProduct.tmul_zero]),
     ⟨v ⊗ₜ[K] Pi.single ⟨c - 1, by omega⟩ 1, by
        rw [hDp]; change v ⊗ₜ[K] (shift K c ^ (c - 1)) (Pi.single ⟨c - 1, by omega⟩ 1) = _
        congr 1; funext i; rw [shift_pow_apply]; split_ifs with h
        · have hi0 : i = ⟨0, hc1⟩ := Fin.ext (by omega)
          subst hi0; rw [show (⟨0 + (c - 1), h⟩ : Fin c) = ⟨c - 1, by omega⟩ from Fin.ext (by dsimp; omega), Pi.single_eq_same, Pi.single_eq_same]
        · exact (Pi.single_eq_of_ne (fun hi0 ↦ h (by rw [hi0]; dsimp; omega))).symm⟩⟩
  let φ : (Fin w → K) →ₗ[K] BottomLayer D c :=
    { toFun := fun v ↦ Submodule.Quotient.mk ⟨v ⊗ₜ[K] Pi.single ⟨0, hc1⟩ 1, hmem v⟩
      map_add' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (TensorProduct.add_tmul _ _ _)
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (TensorProduct.smul_tmul' _ _ _) }
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun v hv ↦ by
    rw [Submodule.Quotient.mk_eq_zero] at hv
    have h0 : v ⊗ₜ[K] Pi.single (⟨0, hc1⟩ : Fin c) (1 : K) = 0 := by
      have := hv.2; rw [hDp, shift_pow_self, LinearMap.lTensor_zero, LinearMap.range_zero, Submodule.mem_bot] at this; exact this
    have h1 := congrArg (TensorProduct.piScalarRight K K (Fin w → K) (Fin c)) h0
    have h2 := congrFun h1 ⟨0, hc1⟩; simpa using h2
  have hfin : finrank K (Fin w → K) = finrank K (BottomLayer D c) := by
    have hbl := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + D) hc1
    rw [add_sub_cancel_left] at hbl; rw [hbl, show (1 + D : Module.End K _) = TensorProduct.map 1 (jordanBlock K c) from TensorProduct.ext' fun _ _ ↦ by simp [D, jordanBlock, TensorProduct.tmul_add],
      blockCount_tensor_id_left, blockCount_jordanBlock K hc1, if_pos rfl, mul_one]
  exact ⟨LinearEquiv.ofBijective φ ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hφ_inj⟩, fun _ ↦ rfl⟩

private noncomputable def wedgeMulMap {a b : ℕ} (hba : b ≤ a) :
    (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) →ₗ[K] (⋀[K]^a M) :=
  TensorProduct.lift ((exteriorPower.wedge K M b (a - b)).compr₂ (extCastEquiv (Nat.add_sub_of_le hba)).toLinearMap)

private lemma wedgeMulMap_naturality {a b : ℕ} (hba : b ≤ a) (f : Module.End K M) (z : (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M)) :
    wedgeMulMap hba (TensorProduct.map (extMap b f) (extMap (a - b) f) z) = extMap a f (wedgeMulMap hba z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [wedgeMulMap, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.compr₂_apply, LinearEquiv.coe_coe]
    rw [← extCastEquiv_extMap, extMap_wedge]
  | add _ _ hx hy => simp [map_add, hx, hy]

private abbrev ShuffleSub (a b : ℕ) := {s : Finset (Fin a) // s.card = b}

private noncomputable def shuffleEquivL {a b : ℕ} (s : ShuffleSub a b) : Fin b ≃ {k : Fin a // k ∈ s.1} :=
  (finCongr s.2.symm).trans s.1.equivFin.symm

private noncomputable def shuffleEquivR {a b : ℕ} (s : ShuffleSub a b) : Fin (a - b) ≃ {k : Fin a // k ∉ s.1} :=
  ((finCongr (by have := Finset.card_compl s.1; simp only [Fintype.card_fin, s.2] at this; exact this).symm).trans s.1ᶜ.equivFin.symm).trans
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)

private noncomputable def shufflePerm {a b : ℕ} (hba : b ≤ a) (s : ShuffleSub a b) : Equiv.Perm (Fin a) :=
  ((finCongr (Nat.add_sub_of_le hba).symm).trans finSumFinEquiv.symm).trans
    ((Equiv.sumCongr (shuffleEquivL s) (shuffleEquivR s)).trans (Equiv.sumCompl (· ∈ s.1)))

private noncomputable def shuffleTerm {a b : ℕ} (hba : b ≤ a) (s : ShuffleSub a b) (v : Fin a → M) :
    (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) :=
  (Equiv.Perm.sign (shufflePerm hba s)) •
    (exteriorPower.ιMulti K b (fun j ↦ v (shuffleEquivL s j).1) ⊗ₜ[K]
      exteriorPower.ιMulti K (a - b) (fun j ↦ v (shuffleEquivR s j).1))

private lemma shuffleTerm_update {a b : ℕ} (hba : b ≤ a) (s : ShuffleSub a b) (v : Fin a → M) (k : Fin a) :
    (∀ x y : M, shuffleTerm (K := K) hba s (Function.update v k (x + y)) =
      shuffleTerm hba s (Function.update v k x) + shuffleTerm hba s (Function.update v k y)) ∧
    (∀ (r : K) (x : M), shuffleTerm (K := K) hba s (Function.update v k (r • x)) =
      r • shuffleTerm hba s (Function.update v k x)) := by
  by_cases hk : k ∈ s.1
  · let j₀ := (shuffleEquivL s).symm ⟨k, hk⟩
    have hj₀ : (shuffleEquivL s j₀).1 = k := congrArg Subtype.val ((shuffleEquivL s).apply_symm_apply ⟨k, hk⟩)
    have hL : ∀ w, (fun j ↦ Function.update v k w (shuffleEquivL s j).1) = Function.update (fun j ↦ v (shuffleEquivL s j).1) j₀ w := fun w ↦ funext fun j ↦ by
      by_cases hjj : j = j₀
      · subst hjj; simp [hj₀]
      · rw [Function.update_of_ne (fun h ↦ hjj ((shuffleEquivL s).injective (Subtype.ext (h.trans hj₀.symm)))), Function.update_of_ne hjj]
    have hR : ∀ w, (fun j ↦ Function.update v k w (shuffleEquivR s j).1) = (fun j ↦ v (shuffleEquivR s j).1) := fun w ↦
      funext fun j ↦ Function.update_of_ne (fun h ↦ (shuffleEquivR s j).2 (h ▸ hk)) _ _
    exact ⟨fun x y ↦ by dsimp only [shuffleTerm]; rw [← smul_add, hL, hL, hL, hR, hR, hR, (exteriorPower.ιMulti K b).map_update_add, TensorProduct.add_tmul],
           fun r x ↦ by dsimp only [shuffleTerm]; rw [smul_comm, hL, hL, hR, hR, (exteriorPower.ιMulti K b).map_update_smul, TensorProduct.smul_tmul']⟩
  · let j₀ := (shuffleEquivR s).symm ⟨k, hk⟩
    have hj₀ : (shuffleEquivR s j₀).1 = k := congrArg Subtype.val ((shuffleEquivR s).apply_symm_apply ⟨k, hk⟩)
    have hL : ∀ w, (fun j ↦ Function.update v k w (shuffleEquivL s j).1) = (fun j ↦ v (shuffleEquivL s j).1) := fun w ↦
      funext fun j ↦ Function.update_of_ne (fun h ↦ hk (h ▸ (shuffleEquivL s j).2)) _ _
    have hR : ∀ w, (fun j ↦ Function.update v k w (shuffleEquivR s j).1) = Function.update (fun j ↦ v (shuffleEquivR s j).1) j₀ w := fun w ↦ funext fun j ↦ by
      by_cases hjj : j = j₀
      · subst hjj; simp [hj₀]
      · rw [Function.update_of_ne (fun h ↦ hjj ((shuffleEquivR s).injective (Subtype.ext (h.trans hj₀.symm)))), Function.update_of_ne hjj]
    exact ⟨fun x y ↦ by dsimp only [shuffleTerm]; rw [← smul_add, hL, hL, hL, hR, hR, hR, (exteriorPower.ιMulti K (a - b)).map_update_add, TensorProduct.tmul_add],
           fun r x ↦ by dsimp only [shuffleTerm]; rw [smul_comm, hL, hL, hR, hR, (exteriorPower.ιMulti K (a - b)).map_update_smul, TensorProduct.tmul_smul]⟩

private lemma shuffleTerm_swap_and_fix {a b : ℕ} (hba : b ≤ a) (v : Fin a → M) {i j : Fin a}
    (hv : v i = v j) (hij : i ≠ j) :
    let sw : ShuffleSub a b → ShuffleSub a b := fun s ↦ ⟨s.1.map (Equiv.swap i j).toEmbedding, by rw [Finset.card_map, s.2]⟩
    (∀ s, shuffleTerm (K := K) hba (sw s) v = -shuffleTerm hba s v) ∧
    (∀ s, sw s = s → shuffleTerm (K := K) hba s v = 0) := by
  classical
  intro sw; let swP := Equiv.swap i j
  have hsw_v : ∀ k, v (swP k) = v k := fun k ↦ by
    by_cases hi : k = i
    · subst hi; simp [swP, hv]
    · by_cases hj : k = j <;> [(subst hj; simp [swP, hv]); simp [swP, Equiv.swap_apply_of_ne_of_ne hi hj]]
  have hsum := Nat.add_sub_of_le hba
  have hσL : ∀ (s : ShuffleSub a b) (k : Fin b), shufflePerm hba s (Fin.cast hsum (Fin.castAdd (a - b) k)) = (shuffleEquivL s k).1 := fun s k ↦ by
    simp only [shufflePerm, Equiv.trans_apply, finCongr_apply]
    rw [show Fin.cast hsum.symm (Fin.cast hsum (Fin.castAdd (a - b) k)) = Fin.castAdd (a - b) k from Fin.ext rfl,
      show finSumFinEquiv.symm (Fin.castAdd (a - b) k) = Sum.inl k from finSumFinEquiv.injective (by simp)]; rfl
  have hσR : ∀ (s : ShuffleSub a b) (k : Fin (a - b)), shufflePerm hba s (Fin.cast hsum (Fin.natAdd b k)) = (shuffleEquivR s k).1 := fun s k ↦ by
    simp only [shufflePerm, Equiv.trans_apply, finCongr_apply]
    rw [show Fin.cast hsum.symm (Fin.cast hsum (Fin.natAdd b k)) = Fin.natAdd b k from Fin.ext rfl,
      show finSumFinEquiv.symm (Fin.natAdd b k) = Sum.inr k from finSumFinEquiv.injective (by simp)]; rfl
  refine ⟨fun s ↦ ?_, fun s hfix ↦ ?_⟩
  · let τ₁ : Equiv.Perm (Fin b) := (shuffleEquivL s).trans ((Equiv.subtypeEquiv swP fun k ↦ by
      simp only [sw, Finset.mem_map, Equiv.coe_toEmbedding]; exact ⟨fun hk ↦ ⟨k, hk, rfl⟩, fun ⟨_, hm, h⟩ ↦ swP.injective h ▸ hm⟩).trans (shuffleEquivL (sw s)).symm)
    let τ₂ : Equiv.Perm (Fin (a - b)) := (shuffleEquivR s).trans ((Equiv.subtypeEquiv swP fun k ↦ by
      simp only [sw, Finset.mem_map, Equiv.coe_toEmbedding]; exact ⟨fun hk ⟨_, hm, h⟩ ↦ hk (swP.injective h ▸ hm), fun h hk ↦ h ⟨k, hk, rfl⟩⟩).trans (shuffleEquivR (sw s)).symm)
    have hτ₁ : ∀ k, (shuffleEquivL (sw s) (τ₁ k)).1 = swP (shuffleEquivL s k).1 := fun k ↦ by dsimp [τ₁]; rw [Equiv.apply_symm_apply]; rfl
    have hτ₂ : ∀ k, (shuffleEquivR (sw s) (τ₂ k)).1 = swP (shuffleEquivR s k).1 := fun k ↦ by dsimp [τ₂]; rw [Equiv.apply_symm_apply]; rfl
    let eAB : Fin a ≃ Fin b ⊕ Fin (a - b) := (finCongr hsum.symm).trans finSumFinEquiv.symm
    let τ : Equiv.Perm (Fin a) := Equiv.permCongr eAB.symm (Equiv.sumCongr τ₁ τ₂)
    have hpeq : swP * shufflePerm hba s = shufflePerm hba (sw s) * τ := by
      ext k; rw [← eAB.symm_apply_apply k]; generalize eAB k = sAB; rcases sAB with k₁ | k₂
      · simp only [Equiv.Perm.mul_apply, τ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inl]
        exact (hσL s k₁ ▸ (hσL (sw s) (τ₁ k₁) ▸ hτ₁ k₁).symm).symm
      · simp only [Equiv.Perm.mul_apply, τ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inr]
        exact (hσR s k₂ ▸ (hσR (sw s) (τ₂ k₂) ▸ hτ₂ k₂).symm).symm
    have hsgn : Equiv.Perm.sign (shufflePerm hba (sw s)) = -(Equiv.Perm.sign (shufflePerm hba s) * (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂)) := by
      have h1 := congrArg Equiv.Perm.sign hpeq
      rw [map_mul, map_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr] at h1
      have h2 := congrArg (· * (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂)) h1.symm
      rw [mul_assoc, Int.units_mul_self, mul_one] at h2; simpa [neg_mul] using h2
    have hι₁ : exteriorPower.ιMulti K b (fun k ↦ v (shuffleEquivL s k).1) = Equiv.Perm.sign τ₁ • exteriorPower.ιMulti K b (fun k ↦ v (shuffleEquivL (sw s) k).1) := by
      rw [← (exteriorPower.ιMulti K b).map_perm]; congr 1; funext k; simp [hτ₁, hsw_v]
    have hι₂ : exteriorPower.ιMulti K (a - b) (fun k ↦ v (shuffleEquivR s k).1) = Equiv.Perm.sign τ₂ • exteriorPower.ιMulti K (a - b) (fun k ↦ v (shuffleEquivR (sw s) k).1) := by
      rw [← (exteriorPower.ιMulti K (a - b)).map_perm]; congr 1; funext k; simp [hτ₂, hsw_v]
    dsimp only [shuffleTerm]; rw [hι₁, hι₂, hsgn]
    simp only [Units.smul_def, Units.val_neg, Units.val_mul, neg_zsmul, ← Int.cast_smul_eq_zsmul K,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, Int.cast_mul]; ring_nf
  · dsimp only [shuffleTerm]; by_cases hi : i ∈ s.1
    · have hj : j ∈ s.1 := by have : swP i ∈ (sw s).1 := Finset.mem_map_of_mem _ hi; rw [hfix] at this; simpa [swP] using this
      have h0 := (exteriorPower.ιMulti K b).map_eq_zero_of_eq (fun k ↦ v (shuffleEquivL s k).1)
        (i := (shuffleEquivL s).symm ⟨i, hi⟩) (j := (shuffleEquivL s).symm ⟨j, hj⟩)
        (by simp [congrArg Subtype.val ((shuffleEquivL s).apply_symm_apply _), hv])
        (fun h ↦ hij (by simpa using congrArg (fun k ↦ (shuffleEquivL s k).1) h))
      rw [h0, TensorProduct.zero_tmul, smul_zero]
    · have hj : j ∉ s.1 := fun hj ↦ by have : swP j ∈ (sw s).1 := Finset.mem_map_of_mem _ hj; rw [hfix] at this; exact hi (by simpa [swP] using this)
      have h0 := (exteriorPower.ιMulti K (a - b)).map_eq_zero_of_eq (fun k ↦ v (shuffleEquivR s k).1)
        (i := (shuffleEquivR s).symm ⟨i, hi⟩) (j := (shuffleEquivR s).symm ⟨j, hj⟩)
        (by simp [congrArg Subtype.val ((shuffleEquivR s).apply_symm_apply _), hv])
        (fun h ↦ hij (by simpa using congrArg (fun k ↦ (shuffleEquivR s k).1) h))
      rw [h0, TensorProduct.tmul_zero, smul_zero]

private noncomputable def shuffleCoprod {a b : ℕ} (hba : b ≤ a) :
    (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) := by
  classical
  refine exteriorPower.alternatingMapLinearEquiv (AlternatingMap.mk (MultilinearMap.mk'
    (fun v ↦ ∑ s : ShuffleSub a b, shuffleTerm (K := K) hba s v)
    (fun v k x y ↦ by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ (shuffleTerm_update hba s v k).1 x y)
    (fun v k r x ↦ by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ ↦ (shuffleTerm_update hba s v k).2 r x))
    fun v i j hv hij ↦ ?_)
  let swP := Equiv.swap i j
  let sw : ShuffleSub a b → ShuffleSub a b := fun s ↦ ⟨s.1.map swP.toEmbedding, by rw [Finset.card_map, s.2]⟩
  have hinv : ∀ s, sw (sw s) = s := fun s ↦ Subtype.ext <| by ext k; simp [sw, swP]
  obtain ⟨hsw, hfix⟩ := shuffleTerm_swap_and_fix (K := K) hba v hv hij
  let P₁ := Finset.univ.filter fun s : ShuffleSub a b ↦ i ∈ s.1 ∧ j ∉ s.1
  let P₂ := Finset.univ.filter fun s : ShuffleSub a b ↦ i ∉ s.1 ∧ j ∈ s.1
  let P₀ := Finset.univ.filter fun s : ShuffleSub a b ↦ sw s = s
  have hpart : (Finset.univ : Finset (ShuffleSub a b)) = P₁ ∪ P₂ ∪ P₀ := by
    ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, P₁, P₂, P₀, true_iff]
    by_cases hi : i ∈ s.1 <;> by_cases hj : j ∈ s.1
    · right; apply Subtype.ext; ext k; simp only [sw, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ by by_cases h1 : m = i <;> [simpa [h1, swP] using hj; by_cases h2 : m = j <;> [simpa [h2, swP] using hi; rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]]],
        fun hk ↦ ⟨swP k, by by_cases h1 : k = i <;> [simpa [h1, swP] using hj; by_cases h2 : k = j <;> [simpa [h2, swP] using hi; rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]]], by simp [swP]⟩⟩
    · exact Or.inl (Or.inl ⟨hi, hj⟩)
    · exact Or.inl (Or.inr ⟨hi, hj⟩)
    · right; apply Subtype.ext; ext k; simp only [sw, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ by rwa [Equiv.swap_apply_of_ne_of_ne (fun h' ↦ hi (h' ▸ hm)) (fun h' ↦ hj (h' ▸ hm))],
        fun hk ↦ ⟨k, hk, Equiv.swap_apply_of_ne_of_ne (fun h' ↦ hi (h' ▸ hk)) (fun h' ↦ hj (h' ▸ hk))⟩⟩
  have hd12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hd120 : Disjoint (P₁ ∪ P₂) P₀ := Finset.disjoint_left.mpr fun s h12 h0 ↦ by
    have hf := (Finset.mem_filter.mp h0).2; rcases Finset.mem_union.mp h12 with h1 | h2
    · have : swP i ∈ (sw s).1 := Finset.mem_map_of_mem _ (Finset.mem_filter.mp h1).2.1; rw [hf] at this; exact (Finset.mem_filter.mp h1).2.2 (by simpa [swP] using this)
    · have : swP j ∈ (sw s).1 := Finset.mem_map_of_mem _ (Finset.mem_filter.mp h2).2.2; rw [hf] at this; exact (Finset.mem_filter.mp h2).2.1 (by simpa [swP] using this)
  change ∑ s : ShuffleSub a b, shuffleTerm hba s v = 0
  rw [hpart, Finset.sum_union hd120, Finset.sum_union hd12, Finset.sum_eq_zero fun s hs ↦ hfix s (Finset.mem_filter.mp hs).2, add_zero]
  have hsum2 : ∑ s ∈ P₂, shuffleTerm (K := K) hba s v = -(∑ s ∈ P₁, shuffleTerm (K := K) hba s v) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun s _ ↦ sw s) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ by have := congrArg sw h; rwa [hinv, hinv] at this) (fun s hs ↦ ⟨sw s, ?_, hinv s⟩) (fun s _ ↦ (hsw s).symm)).symm
    · have ⟨hi, hj⟩ := (Finset.mem_filter.mp hs).2; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun h ↦ ?_, Finset.mem_map.mpr ⟨i, hi, by simp [swP]⟩⟩
      obtain ⟨m, hm, hEq⟩ := Finset.mem_map.mp h; exact hj ((swP.injective (by simpa [swP] using hEq)) ▸ hm)
    · have ⟨hi, hj⟩ := (Finset.mem_filter.mp hs).2; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨j, hj, by simp [swP]⟩, fun h ↦ ?_⟩
      obtain ⟨m, hm, hEq⟩ := Finset.mem_map.mp h; exact hi ((swP.injective (by simpa [swP] using hEq)) ▸ hm)
  rw [hsum2, add_neg_cancel]

private lemma shuffleCoprod_props {a b : ℕ} (hba : b ≤ a) :
    (∀ (f : Module.End K M) x, shuffleCoprod (K := K) hba (extMap a f x) =
      TensorProduct.map (extMap b f) (extMap (a - b) f) (shuffleCoprod hba x)) ∧
    (∀ x, wedgeMulMap hba (shuffleCoprod (K := K) hba x) = (a.choose b : K) • x) := by
  classical
  have hsum := Nat.add_sub_of_le hba
  refine ⟨fun f ↦ LinearMap.congr_fun <| exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_,
          LinearMap.congr_fun <| exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_⟩
  · simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, extMap, exteriorPower.map_apply_ιMulti, shuffleCoprod, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.coe_mk, MultilinearMap.coe_mk', map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [shuffleTerm]; rw [Units.smul_def, Units.smul_def, map_zsmul, TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]; rfl
  · simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, shuffleCoprod, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.coe_mk, MultilinearMap.coe_mk', map_sum]
    have hterm : ∀ s : ShuffleSub a b, wedgeMulMap hba (shuffleTerm (K := K) hba s v) = exteriorPower.ιMulti K a v := fun s ↦ by
      dsimp only [shuffleTerm, wedgeMulMap]; rw [Units.smul_def, map_zsmul, ← Units.smul_def, TensorProduct.lift.tmul, LinearMap.compr₂_apply, exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe, extCastEquiv_ιMulti]
      have hcv : Fin.append (fun j ↦ v (shuffleEquivL s j).1) (fun j ↦ v (shuffleEquivR s j).1) ∘ Fin.cast hsum.symm = v ∘ shufflePerm hba s := by
        funext k; simp only [Function.comp_apply]
        simpa using Fin.addCases (motive := fun x ↦ Fin.append (fun j ↦ v (shuffleEquivL s j).1) (fun j ↦ v (shuffleEquivR s j).1) x = v (shufflePerm hba s (Fin.cast hsum x)))
          (fun j ↦ by simp [shufflePerm, show finSumFinEquiv.symm (Fin.castAdd (a - b) j) = Sum.inl j from finSumFinEquiv.injective (by simp)])
          (fun j ↦ by simp [shufflePerm, show finSumFinEquiv.symm (Fin.natAdd b j) = Sum.inr j from finSumFinEquiv.injective (by simp)]) (Fin.cast hsum.symm k)
      rw [hcv, (exteriorPower.ιMulti K a).map_perm, ← mul_smul, Int.units_mul_self, one_smul]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_const, Finset.card_univ, Fintype.card_subtype,
      show (Finset.univ.filter fun x : Finset (Fin a) ↦ x.card = b) = Finset.powersetCard b Finset.univ from by ext; simp [Finset.mem_powersetCard],
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

private lemma choose_mul_prime_pow_modEq (p : ℕ) [Fact p.Prime] (m r j : ℕ) :
    (m * p ^ j).choose (r * p ^ j) ≡ m.choose r [MOD p] := by
  have hp : p.Prime := Fact.out
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (m := m * p ^ (j + 1)) (n := r * p ^ (j + 1))
    rw [pow_succ, ← mul_assoc, ← mul_assoc, Nat.mul_mod_left, Nat.mul_mod_left, Nat.choose_self, one_mul,
      Nat.mul_div_cancel _ hp.pos, Nat.mul_div_cancel _ hp.pos] at h1
    exact h1.trans ih

private lemma lucasClosure (p : ℕ) [Fact p.Prime] (d : ℕ) (𝒜 : Set ℕ)
    (hlow : ∀ a, a < p → a ≤ d → a ∈ 𝒜) (hsym : ∀ a, a ≤ d → a ∈ 𝒜 → d - a ∈ 𝒜)
    (hadd : ∀ a b, b ≤ a → a ≤ d → b ∈ 𝒜 → (a - b) ∈ 𝒜 → ¬ p ∣ a.choose b → a ∈ 𝒜)
    (hpow : ∀ j, 1 ≤ j → 2 * p ^ j ≤ d → p ^ j ∈ 𝒜) : ∀ a, a ≤ d → a ∈ 𝒜 := by
  have hp : p.Prime := Fact.out
  have hle : ∀ a, 2 * a ≤ d → a ∈ 𝒜 := fun a ↦ by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro hhalf; have ha : a ≤ d := by omega
      by_cases hlt : a < p
      · exact hlow a hlt ha
      · by_cases hdvd : p ∣ a
        · have hfac : ∀ t, 0 < t → ∃ j m, 1 ≤ m ∧ ¬ p ∣ m ∧ t = m * p ^ j := fun t ↦ by
            induction t using Nat.strong_induction_on with
            | h t iht =>
              intro ht; by_cases hpt : p ∣ t
              · obtain ⟨t', rfl⟩ := hpt
                obtain ⟨j, m, hm1, hpm, hEq⟩ := iht t' (by nlinarith [hp.two_le]) (by nlinarith [hp.two_le])
                exact ⟨j + 1, m, hm1, hpm, by rw [hEq]; ring⟩
              · exact ⟨0, t, ht, hpt, by simp⟩
          obtain ⟨j, m, hm1, hpm, ha_eq⟩ := hfac a (by have := hp.two_le; omega)
          have hj1 : 1 ≤ j := by by_contra h0; have hj0 : j = 0 := by omega; rw [hj0, pow_zero, mul_one] at ha_eq; exact hpm (ha_eq ▸ hdvd)
          by_cases hm1' : m = 1
          · rw [ha_eq, hm1', one_mul]; exact hpow j hj1 (by rw [ha_eq, hm1', one_mul] at hhalf; omega)
          · have hpj : 0 < p ^ j := pow_pos hp.pos j
            by_cases hmp : m < p
            · refine hadd a (p ^ j) (by rw [ha_eq]; nlinarith) ha (ih _ (by rw [ha_eq]; nlinarith) (by omega)) (ih _ (by omega) (by omega)) fun hd ↦ ?_
              have hmod : a.choose (p ^ j) ≡ m [MOD p] := by rw [ha_eq]; simpa using choose_mul_prime_pow_modEq p m 1 j
              exact hpm (Nat.dvd_iff_mod_eq_zero.mpr (hmod.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hd)))
            · let r := m % p; have hr0 : 0 < r := by by_contra h0; exact hpm (Nat.dvd_of_mod_eq_zero (by omega))
              have hrp : r < p := Nat.mod_lt m hp.pos; have hba : r * p ^ j < a := by rw [ha_eq]; exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hrp (not_lt.mp hmp)) hpj
              refine hadd a (r * p ^ j) hba.le ha (ih _ hba (by omega)) (ih _ (by omega) (by omega)) fun hd ↦ ?_
              have hmod := (ha_eq ▸ choose_mul_prime_pow_modEq p m r j).trans (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p))
              rw [Nat.mod_eq_of_lt hrp, Nat.div_eq_of_lt hrp, Nat.choose_zero_right, Nat.choose_self, mul_one] at hmod
              have h10 := hmod.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hd); rw [Nat.mod_eq_of_lt hp.one_lt] at h10; exact one_ne_zero h10
        · let b := a % p; have hb0 : 0 < b := by by_contra h0; exact hdvd (Nat.dvd_of_mod_eq_zero (by omega))
          have hbp : b < p := Nat.mod_lt a hp.pos; have hba : b < a := lt_of_lt_of_le hbp (not_lt.mp hlt)
          refine hadd a b hba.le ha (ih b hba (by omega)) (ih (a - b) (by omega) (by omega)) fun hd ↦ ?_
          have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (m := a) (n := b)
          rw [Nat.mod_eq_of_lt hbp, Nat.div_eq_of_lt hbp, Nat.choose_zero_right, Nat.choose_self, mul_one] at hmod
          have h10 := hmod.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hd); rw [Nat.mod_eq_of_lt hp.one_lt] at h10; exact one_ne_zero h10
  intro a ha; by_cases hhalf : 2 * a ≤ d
  · exact hle a hhalf
  · rw [← Nat.sub_sub_self ha]; exact hsym (d - a) (Nat.sub_le d a) (hle (d - a) (by omega))

private lemma exists_prime_pow_lt_le_mul {p d : ℕ} (hp : 2 ≤ p) (hd : p < d) :
    ∃ i : ℕ, 1 ≤ i ∧ p ^ i < d ∧ d ≤ p * p ^ i := by
  have hex : ∃ n, d ≤ p ^ n := ⟨d, le_of_lt (Nat.lt_pow_self (by omega))⟩
  let N := Nat.find hex; have hN := Nat.find_spec hex
  have hN2 : 2 ≤ N := by by_contra h; rcases (by omega : N = 0 ∨ N = 1) with h0 | h1 <;> [rw [h0, pow_zero] at hN; rw [h1, pow_one] at hN] <;> omega
  exact ⟨N - 1, by omega, not_le.mp (Nat.find_min hex (by omega)), by rwa [← pow_succ', Nat.sub_add_cancel (by omega)]⟩

private lemma exists_prime_pow_bracket {p i w : ℕ} (hp : 2 ≤ p) (hw : 1 < w) (hwi : w ≤ p ^ i) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ i ∧ p ^ N / p < w ∧ w ≤ p ^ N := by
  have hex : ∃ n, w ≤ p ^ n := ⟨i, hwi⟩
  let N := Nat.find hex; have hN := Nat.find_spec hex
  have hN1 : 1 ≤ N := by by_contra h; have h0 : N = 0 := by omega; rw [h0, pow_zero] at hN; omega
  have hdiv : p ^ N / p = p ^ (N - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ]; exact Nat.mul_div_cancel _ (by omega)
  exact ⟨N, hN1, Nat.find_min' hex hwi, by rw [hdiv]; exact not_le.mp (Nat.find_min hex (by omega)), hN⟩

private lemma hasParity_extMap_jordanBlock_prime_of_le (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hwp : w ≤ p) :
    HasParity p (extMap p (jordanBlock K w)) ((p : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  by_cases hlt : w < p
  · intro c _ hne; exact absurd (blockCount_extMap_of_finrank_lt (jordanBlock K w) (by rw [finrank_fin_fun]; exact hlt) c) hne
  · rw [show w = p by omega]; intro c _ hne
    have hbc := blockCount_extMap_finrank (isUnipotent_jordanBlock (K := K) p) c; rw [finrank_fin_fun] at hbc
    rw [hbc] at hne; rw [show c = 1 by by_contra h; simp [h] at hne, Nat.cast_add, zmod2_cast_odd hp_odd]; decide

end GeneralHelpers

public section

/-! ### 1. Exact `c = p - 1` Degree-`p` Layer, Exterior Duality, and Simultaneous Retraction -/

section CorePrimitives

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- **Exact `c = p - 1` Degree-`p` Layer Theorem**: for any odd prime `p`, char-`p` field `K`,
and `M = J_w ⊠ J_{p - 1}^P`, all layers `F_{c'}(Λ^p M)` with `1 ≤ c' ≤ p - 2` vanish, and
`F_{p - 1}(Λ^p M) ≃ₗ[K] SymPModFrob K w p` as `K[x]`-modules. -/
theorem bottomLayer_extMap_p_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (w : ℕ)
    (hcomm : Commute (LinearMap.lTensor (Fin w → K) (shift K (p - 1)))
      (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w))) :
    (∀ c', 1 ≤ c' → c' ≤ p - 2 →
      finrank K (BottomLayer (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1) c') = 0) ∧
    ∃ e : BottomLayer (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1) (p - 1) ≃ₗ[K]
        SymPModFrob K w p,
      ∀ z, e (bottomLayerMap (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1)
          (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w)))
          (commute_exteriorPower_map_diff hcomm p) (p - 1) z) =
        symPModFrobAct (K := K) p w (e z) := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  let m := w * (p - 1)
  let uPB := (prodBlockEquiv K w p hp.one_le).conj (TensorProduct.map 1 (jordanBlock K p))
  let uAB := (prodBlockEquiv K w p hp.one_le).conj (TensorProduct.map (jordanBlock K w) 1)
  let uPA := (prodSubEquiv K w (p - 1)).conj (TensorProduct.map 1 (jordanBlock K (p - 1)))
  let uAA := (prodSubEquiv K w (p - 1)).conj (TensorProduct.map (jordanBlock K w) 1)
  have htri := prodBlock_blockTriangular (K := K) w p hp.one_le
  have hexP := koszulSub_exact K hp.one_le uPB uPA 1 htri.1 htri.2.2.1
  have hexA := koszulSub_exact K hp.one_le uAB uAA (jordanBlock K w) htri.2.1 htri.2.2.2
  obtain ⟨_, F, _, _, _, fF, eDecomp, heP, hfFp, hfF_free, c₀, hc₀, hquot_fix⟩ := polyDeg_tensor_prime_decomp (K := K) p w
  have hfrob_inj : Function.Injective (frobEmb K w p) := (injective_iff_map_eq_zero _).mpr fun v hv ↦ funext fun i ↦ by
    have h := congrArg (fun g : PolyDeg K (Fin w) p ↦ g.1.coeff (Finsupp.single i p)) hv
    rw [frobEmb_val, MvPolynomial.coeff_sum] at h
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg fun h' ↦ hji (by by_contra hne; have := congrArg (fun f : Fin w →₀ ℕ ↦ f j) h'; simp [Finsupp.single_eq_of_ne hne, hp.ne_zero] at this), smul_zero]) (fun h' ↦ absurd (Finset.mem_univ _) h')] at h
    simpa [MvPolynomial.X_pow_eq_monomial] using h
  have hbij : Function.Bijective (fun v : Fin w → K ↦ (⟨polyDegQuot K m w p (eDecomp.symm (v, 0)), by rw [hquot_fix, frobSub_eq_range_frobEmb]; exact ⟨c₀ • v, rfl⟩⟩ : frobSub K w p)) :=
    ⟨fun v₁ v₂ h ↦ smul_right_injective _ hc₀ (hfrob_inj (by simpa [hquot_fix] using congrArg Subtype.val h)),
     fun ⟨y, hy⟩ ↦ by rw [frobSub_eq_range_frobEmb] at hy; obtain ⟨v, rfl⟩ := hy; exact ⟨c₀⁻¹ • v, Subtype.ext (by rw [hquot_fix, smul_inv_smul₀ hc₀])⟩⟩
  have hcommX : Commute (polyDegAct K uPB p - 1) (polyDegAct K uAB p) := by
    have hcommB : Commute uPB uAB := LinearMap.ext fun v ↦ (prodBlockEquiv K w p hp.one_le).symm.injective <| by
      simp only [uPB, uAB, Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      induction (prodBlockEquiv K w p hp.one_le).symm v using TensorProduct.inductionOn with
      | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
    exact (by rw [Commute, SemiconjBy, ← polyDegAct_mul, ← polyDegAct_mul, hcommB.eq] : Commute (polyDegAct K uPB p) (polyDegAct K uAB p)).sub_left (Commute.one_left _)
  obtain ⟨hvanK, eK, heK⟩ := bottomLayer_ker_pi_of_split p hp3 hcommX (polyDegQuot K m w p) hexP.2.2.1
    (fun x ↦ by rw [hexP.2.1, polyDegAct_one]; rfl) hexA.2.1 eDecomp heP hfFp hfF_free (frobSub K w p)
    (fun x hx ↦ frobSub_invariant (K := K) p w ⟨x, hx, rfl⟩) (fun v ↦ by rw [hquot_fix, frobSub_eq_range_frobEmb]; exact ⟨c₀ • v, rfl⟩) hbij
  have hwalk := koszulSub_walk_equiv (K := K) p hp_odd w
  have heA_eq : ∀ c', 1 ≤ c' → c' ≤ p - 1 →
      LayerEquiv (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1)
        (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w)))
        (commute_exteriorPower_map_diff hcomm p) c'
        (extMap p uPA - 1) (extMap p uAA) _ c' := fun c' _ _ ↦
    LayerEquiv.ofEquiv (extMapLinearEquiv p (prodSubEquiv K w (p - 1)))
      (fun z ↦ by
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
        congr 1; exact extMapLinearEquiv_naturality p (prodSubEquiv K w (p - 1))
          (fun v ↦ by simp only [uPA, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; congr 1; induction v using TensorProduct.inductionOn with | tmul _ _ => simp [jordanBlock, TensorProduct.tmul_add] | add _ _ hx hy => simp [map_add, hx, hy]) z)
      (fun z ↦ extMapLinearEquiv_naturality p (prodSubEquiv K w (p - 1)) (fun v ↦ by simp [uAA, LinearEquiv.conj_apply]) z) c'
  refine ⟨fun c' hc1 hcp ↦ by rw [((heA_eq c' hc1 (by omega)).trans (hwalk c' hc1 (by omega))).finrank_eq, hvanK c' hc1 hcp], ?_⟩
  obtain ⟨eW, heW⟩ := (heA_eq (p - 1) (by omega) le_rfl).trans (hwalk (p - 1) (by omega) le_rfl)
  exact ⟨eW.trans eK, fun z ↦ by simp [heW, heK]; rfl⟩

/-- **`(1 + D, x)`-equivariant Hodge duality on `J_w ⊠ J_c^P`**: for every `r ≤ w * c`,
`⋀^r(J_w ⊠ J_c^P) ≃ₗ[K] ⋀^(w * c - r)(J_w ⊠ J_c^P)` intertwining BOTH `extMap · (1 + D)` and
`extMap · x`. -/
theorem extMap_tensor_jordanBlock_dual_equiv (w c r : ℕ) (hr : r ≤ w * c) :
    let M := (Fin w → K) ⊗[K] (Fin c → K)
    let D := LinearMap.lTensor (Fin w → K) (shift K c)
    let x := LinearMap.rTensor (Fin c → K) (jordanBlock K w)
    ∃ e : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^(w * c - r) M),
      (∀ z, e (extMap r (1 + D) z) = extMap (w * c - r) (1 + D) (e z)) ∧
      (∀ z, e (extMap r x z) = extMap (w * c - r) x (e z)) := by
  dsimp only
  let M := (Fin w → K) ⊗[K] (Fin c → K)
  let D : Module.End K M := LinearMap.lTensor (Fin w → K) (shift K c)
  let x : Module.End K M := LinearMap.rTensor (Fin c → K) (jordanBlock K w)
  have hrs : r + (w * c - r) = finrank K M := by rw [Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun, Nat.add_sub_of_le hr]
  let vol := (Module.finBasis K M).exteriorPowerTopEquiv
  let W := exteriorPower.wedgePairing vol hrs
  let eW : (⋀[K]^r M) ≃ₗ[K] Module.Dual K (⋀[K]^(w * c - r) M) := LinearEquiv.ofBijective W (inferInstance : W.IsPerfPair).bijective_left
  have hW_inv : ∀ (u uInv : Module.End K M), IsUnipotent u → u * uInv = 1 →
      ∀ z, eW (extMap r u z) = (extMap (w * c - r) uInv).dualMap (eW z) := fun u uInv hu hur z ↦ by
    have hcomp : W.compl₁₂ (extMap r u) (extMap (w * c - r) u) = W := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro a
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro b
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply, W, exteriorPower.wedgePairing, LinearMap.compr₂_apply, exteriorPower.wedge_ιMulti, extMap, exteriorPower.map_apply_ιMulti]
      rw [show Fin.append (u ∘ a) (u ∘ b) = u ∘ Fin.append a b from funext fun t ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) t]
      exact (by rintro _ rfl vol' h1; change vol' (exteriorPower.ιMulti K _ (u ∘ _)) = _; rw [← exteriorPower.map_apply_ιMulti, ← extMap, h1, Module.End.one_apply] :
        ∀ {n} (h : r + (w * c - r) = n) (vol' : (⋀[K]^n M) ≃ₗ[K] K), extMap n u = 1 →
          (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K)) (exteriorPower.ιMulti K _ (u ∘ Fin.append a b)) = (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K)) (exteriorPower.ιMulti K _ (Fin.append a b))) hrs vol (extMap_finrank_eq_one hu)
    apply LinearMap.ext; intro b; change W (extMap r u z) b = W z (extMap (w * c - r) uInv b)
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun hcomp z) (extMap (w * c - r) uInv b)
    rwa [LinearMap.compl₁₂_apply, ← Module.End.mul_apply, ← extMap_mul, hur, extMap_one, Module.End.one_apply] at h1
  obtain ⟨uW_inv, θW, _, hW_r, hθW⟩ := exists_dual_inv_jordanBlock_equiv (K := K) w
  obtain ⟨uC_inv, θC, _, hC_r, hθC⟩ := exists_dual_inv_jordanBlock_equiv (K := K) c
  let eDist := TensorProduct.dualDistribEquiv K (Fin w → K) (Fin c → K)
  let θM : Module.Dual K M ≃ₗ[K] M := eDist.symm.trans (TensorProduct.congr θW θC)
  have h1D_eq : (1 + D : Module.End K M) = TensorProduct.map 1 (jordanBlock K c) := TensorProduct.ext' fun _ _ ↦ by simp [D, jordanBlock, TensorProduct.tmul_add]
  have hθM_map : ∀ (f g f' g' : _), (∀ φ, θW (f.dualMap φ) = f' (θW φ)) → (∀ ψ, θC (g.dualMap ψ) = g' (θC ψ)) →
      ∀ α, θM ((TensorProduct.map f g).dualMap α) = TensorProduct.map f' g' (θM α) := fun f g f' g' hf hg α ↦ by
    set z := eDist.symm α; rw [← eDist.apply_symm_apply α]; change θM ((TensorProduct.map f g).dualMap (eDist z)) = _
    induction z using TensorProduct.inductionOn with
    | tmul φ ψ =>
      have hd : (TensorProduct.map f g).dualMap (eDist (φ ⊗ₜ[K] ψ)) = eDist (f.dualMap φ ⊗ₜ[K] g.dualMap ψ) := TensorProduct.ext' fun _ _ ↦ rfl
      rw [hd]; simp [θM, hf, hg]
    | add _ _ hx hy => simp [map_add, hx, hy]
  obtain ⟨eDual, heDual⟩ := exists_extDualEquiv (K := K) (M := M) (w * c - r)
  let e := eW.trans (eDual.trans (extMapLinearEquiv (w * c - r) θM))
  refine ⟨e, fun z ↦ ?_, fun z ↦ ?_⟩
  · change extMapLinearEquiv (w * c - r) θM (eDual (eW (extMap r (1 + D) z))) = _
    rw [hW_inv (1 + D) (TensorProduct.map 1 uC_inv) (h1D_eq ▸ isUnipotent_tensorMap isUnipotent_one (isUnipotent_jordanBlock K c))
        (by rw [h1D_eq]; exact TensorProduct.ext' fun a b ↦ by simp [LinearMap.congr_fun hC_r b]) z,
      heDual, extMapLinearEquiv_naturality (w * c - r) θM (fun α ↦ by rw [h1D_eq]; exact hθM_map 1 uC_inv 1 (jordanBlock K c) (fun _ ↦ rfl) hθC α)]
  · change extMapLinearEquiv (w * c - r) θM (eDual (eW (extMap r x z))) = _
    rw [hW_inv x (TensorProduct.map uW_inv 1) (isUnipotent_tensorMap (isUnipotent_jordanBlock K w) isUnipotent_one)
        (TensorProduct.ext' fun a b ↦ by simp [x, LinearMap.congr_fun hW_r a]) z,
      heDual, extMapLinearEquiv_naturality (w * c - r) θM (hθM_map uW_inv 1 (jordanBlock K w) 1 hθW (fun _ ↦ rfl))]

/-- Simultaneous functorial exterior direct-summand retract when `(a.choose b : K) ≠ 0`. -/
theorem wedge_retract_of_choose_ne_zero_forall {a b : ℕ} (hba : b ≤ a) (hch : (a.choose b : K) ≠ 0) :
    ∃ (ι : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M))
      (π : (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) →ₗ[K] (⋀[K]^a M)),
      (∀ x, π (ι x) = x) ∧
      (∀ (f : Module.End K M) x, ι (extMap a f x) = TensorProduct.map (extMap b f) (extMap (a - b) f) (ι x)) ∧
      (∀ (f : Module.End K M) y, π (TensorProduct.map (extMap b f) (extMap (a - b) f) y) = extMap a f (π y)) :=
  let ⟨hnat, hmul⟩ := shuffleCoprod_props (K := K) (M := M) hba
  ⟨(a.choose b : K)⁻¹ • shuffleCoprod hba, wedgeMulMap hba,
    fun x ↦ by simp [hmul, smul_smul, inv_mul_cancel₀ hch],
    fun f x ↦ by simp [hnat], wedgeMulMap_naturality hba⟩

end CorePrimitives

/-! ### 2. `HasLayerParity` Closure Laws and Layer-Split Bridge -/

section LayerParityClosure

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem hasLayerParity_extMap_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) (hM : Commute DM xM) (hN : Commute DN xN)
    (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) (σ : ZMod 2) (n : ℕ)
    (hFM : ∀ a ≤ n, HasLayerParity p (extMap a (1 + DM) - 1) (extMap a xM) (commute_exteriorPower_map_diff hM a) ((a : ZMod 2) * σ + 1))
    (hFN : ∀ b ≤ n, HasLayerParity p (extMap b (1 + DN) - 1) (extMap b xN) (commute_exteriorPower_map_diff hN b) ((b : ZMod 2) * σ + 1)) :
    HasLayerParity p (extMap n (1 + LinearMap.prodMap DM DN) - 1) (extMap n (LinearMap.prodMap xM xN))
      (commute_exteriorPower_map_diff (commute_prodMap hM hN) n) ((n : ZMod 2) * σ + 1) :=
  hasLayerParity_expProd p hp_odd σ n (fun a _ ↦ extMap_one_add_sub_one_pow_prime p hDM a)
    (fun b _ ↦ extMap_one_add_sub_one_pow_prime p hDN b)
    (fun a ↦ commute_exteriorPower_map_diff hM a) (fun b ↦ commute_exteriorPower_map_diff hN b)
    (commute_exteriorPower_map_diff (commute_prodMap hM hN) n)
    (fun a _ ↦ isUnipotent_extMap hxM a) (fun b _ ↦ isUnipotent_extMap hxN b)
    (extProdEquiv K M N n)
    (fun z ↦ by
      have h1 : (1 + LinearMap.prodMap DM DN : Module.End K (M × N)) = LinearMap.prodMap (1 + DM) (1 + DN) := LinearMap.ext fun ⟨_, _⟩ ↦ rfl
      have h2 : (LinearMap.piMap fun i : Fin (n + 1) ↦ tensorDiff (extMap i.1 (1 + DM) - 1) (extMap (n - i.1) (1 + DN) - 1)) z =
          (LinearMap.piMap fun i : Fin (n + 1) ↦ TensorProduct.map (extMap i.1 (1 + DM)) (extMap (n - i.1) (1 + DN))) z - z := funext fun i ↦ by
        simp [LinearMap.piMap, tensorDiff]
      rw [h2, map_sub, extProdEquiv_naturality, ← h1]; rfl)
    (extProdEquiv_naturality xM xN n) hFM hFN

/-- **Equivariant Lucas Closure Step on `HasLayerParity`** when `¬ p ∣ a.choose b`. -/
theorem hasLayerParity_extMap_of_choose_not_dvd [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} (hDM : DM ^ p = 0) (hM : Commute DM xM) (hxM : IsUnipotent xM)
    (σ : ZMod 2) {a b : ℕ} (hba : b ≤ a) (hch : ¬ p ∣ a.choose b)
    (hb : HasLayerParity p (extMap b (1 + DM) - 1) (extMap b xM) (commute_exteriorPower_map_diff hM b) ((b : ZMod 2) * σ + 1))
    (hab : HasLayerParity p (extMap (a - b) (1 + DM) - 1) (extMap (a - b) xM) (commute_exteriorPower_map_diff hM (a - b)) (((a - b : ℕ) : ZMod 2) * σ + 1)) :
    HasLayerParity p (extMap a (1 + DM) - 1) (extMap a xM) (commute_exteriorPower_map_diff hM a) ((a : ZMod 2) * σ + 1) := by
  obtain ⟨ι, π, hπι, hι_nat, hπ_nat⟩ := wedge_retract_of_choose_ne_zero_forall (K := K) (M := M) hba
    fun h0 ↦ hch ((CharP.cast_eq_zero_iff K p _).mp h0)
  have hten := hasLayerParity_tensor p hp_odd (extMap_one_add_sub_one_pow_prime p hDM b)
    (extMap_one_add_sub_one_pow_prime p hDM (a - b)) (commute_exteriorPower_map_diff hM b)
    (commute_exteriorPower_map_diff hM (a - b)) (isUnipotent_extMap hxM b) (isUnipotent_extMap hxM (a - b)) hb hab
  have hpar : ((b : ZMod 2) * σ + 1) + (((a - b : ℕ) : ZMod 2) * σ + 1) + 1 = (a : ZMod 2) * σ + 1 := by
    have hs : (b : ZMod 2) + ((a - b : ℕ) : ZMod 2) = (a : ZMod 2) := by rw [← Nat.cast_add, Nat.add_sub_of_le hba]
    calc _ = ((b : ZMod 2) + ((a - b : ℕ) : ZMod 2)) * σ + 1 + (1 + 1) := by ring
      _ = (a : ZMod 2) * σ + 1 := by rw [hs, zmod2_add_self, add_zero]
  rw [hpar] at hten; intro c' hc1 hcp d hd hne; refine hten c' hc1 hcp d hd ?_
  have hle := blockCount_bottomLayerMap_of_retract (commute_exteriorPower_map_diff hM a)
    (commute_tensorDiff_tensorMap (commute_exteriorPower_map_diff hM b) (commute_exteriorPower_map_diff hM (a - b)))
    ι π (LinearMap.ext hπι) (fun v ↦ by simp [tensorDiff, map_sub, hι_nat (1 + DM)])
    (fun w ↦ by simp [tensorDiff, map_sub, hπ_nat (1 + DM)]) (hι_nat xM) (hπ_nat xM) c' d
  omega

/-- For `r < p`, `HasLayerParity` passes from `M` to `⋀^r M`. -/
theorem hasLayerParity_extMap_lt_prime [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} (hDM : DM ^ p = 0) (hM : Commute DM xM) (hxM : IsUnipotent xM)
    (σ : ZMod 2) (h1 : HasLayerParity p DM xM hM (σ + 1)) {r : ℕ} (hr : r < p) :
    HasLayerParity p (extMap r (1 + DM) - 1) (extMap r xM) (commute_exteriorPower_map_diff hM r)
      ((r : ZMod 2) * σ + 1) := by
  induction r with
  | zero =>
    refine hasLayerParity_of_zero_equiv (commute_exteriorPower_map_diff hM 0) (exteriorPower.zeroEquiv K M)
      (fun _ ↦ by simp [extMap_zero]) (fun z ↦ by simp [extMap_zero]) fun c _ hne ↦ ?_
    rw [blockCount_one, finrank_self] at hne; rw [show c = 1 by by_contra h; simp [h] at hne]; simp
  | succ k ih =>
    have h1ext : HasLayerParity p (extMap 1 (1 + DM) - 1) (extMap 1 xM) (commute_exteriorPower_map_diff hM 1) ((1 : ZMod 2) * σ + 1) := by
      rw [one_mul]; refine hasLayerParity_conj _ hM (exteriorPower.oneEquiv K M) (fun z ↦ ?_) (fun z ↦ ?_) h1
      · change exteriorPower.oneEquiv K M (extMap 1 (1 + DM) z - z) = DM (exteriorPower.oneEquiv K M z)
        rw [map_sub, show exteriorPower.oneEquiv K M (extMap 1 (1 + DM) z) = (1 + DM) (exteriorPower.oneEquiv K M z) from
          LinearMap.congr_fun (exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by simp [extMap]) z]; simp
      · exact LinearMap.congr_fun (exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by simp [extMap]) z
    by_cases hk0 : k = 0
    · subst hk0; simpa using h1ext
    · exact hasLayerParity_extMap_of_choose_not_dvd p hp_odd hDM hM hxM σ (b := 1) (by omega)
        (by rw [Nat.choose_one_right]; exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hr)
        (by simpa using h1ext) (by simpa using ih (by omega))

theorem hasLayerParity_tensor_jordanBlock_one (p : ℕ) [Fact p.Prime] [CharP K p] (w c : ℕ) (hcp : c ≤ p) :
    HasLayerParity p (LinearMap.lTensor (Fin w → K) (shift K c))
      (LinearMap.rTensor (Fin c → K) (jordanBlock K w))
      (commute_tensor_jordanBlock w c) (((w + c : ℕ) : ZMod 2) + 1) := by
  intro c' hc1 _ d _ hne
  by_cases hc_eq : c' = c
  · subst hc_eq; obtain ⟨he, hnat⟩ := lTensor_shift_layer_equiv (K := K) w hc1
    rw [← blockCount_conj _ _ he hnat d] at hne
    by_cases hw0 : w = 0
    · subst hw0; exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [blockCount_jordanBlock K (by omega : 0 < w) d] at hne
      rw [show d = w by by_contra h; simp [h] at hne, Nat.cast_add]
      calc (w : ZMod 2) = (w : ZMod 2) + ((c' : ZMod 2) + (c' : ZMod 2)) + (1 + 1) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
        _ = (w : ZMod 2) + (c' : ZMod 2) + 1 + (c' : ZMod 2) + 1 := by ring
  · have hfin : finrank K (BottomLayer (LinearMap.lTensor (Fin w → K) (shift K c)) c') = 0 := by
      have hbl := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + LinearMap.lTensor (Fin w → K) (shift K c)) hc1
      rw [add_sub_cancel_left] at hbl
      rw [hbl, show (1 + LinearMap.lTensor (Fin w → K) (shift K c) : Module.End K _) = TensorProduct.map 1 (jordanBlock K c) from
        TensorProduct.ext' fun _ _ ↦ by simp [jordanBlock, TensorProduct.tmul_add], blockCount_tensor_id_left]
      by_cases hc0 : c = 0
      · subst hc0; rw [blockCount_of_subsingleton, mul_zero]
      · rw [blockCount_jordanBlock K (by omega : 0 < c) c', if_neg hc_eq, mul_zero]
    haveI : Subsingleton (BottomLayer (LinearMap.lTensor (Fin w → K) (shift K c)) c') := Module.finrank_zero_iff.mp hfin
    exact absurd (blockCount_of_subsingleton _ d) hne

theorem hasLayerParity_extMap_tensor_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (w c r : ℕ) (hcp : c ≤ p) (hr : r < p) :
    HasLayerParity p (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap r (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w c) r)
      ((r : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) :=
  hasLayerParity_extMap_lt_prime p hp_odd (lTensor_shift_pow_prime p w c hcp) (commute_tensor_jordanBlock w c)
    (isUnipotent_tensorMap (isUnipotent_jordanBlock K w) isUnipotent_one) _ (hasLayerParity_tensor_jordanBlock_one p w c hcp) hr

theorem hasLayerParity_extMap_tensor_of_gt (p : ℕ) [Fact p.Prime] [CharP K p]
    (w c r : ℕ) (hgt : w * c < r) (ε : ZMod 2) :
    HasLayerParity p (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap r (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w c) r) ε := by
  haveI : Subsingleton (⋀[K]^r ((Fin w → K) ⊗[K] (Fin c → K))) := Module.finrank_zero_iff.mp <| by
    rw [exteriorPower.finrank_eq, Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun]; exact Nat.choose_eq_zero_of_lt hgt
  exact hasLayerParity_of_subsingleton p _ _ _ ε

theorem hasLayerParity_extMap_tensor_dual (p : ℕ) [Fact p.Prime] [CharP K p]
    (w c r : ℕ) (hr : r ≤ w * c)
    (hdual : HasLayerParity p (extMap (w * c - r) (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap (w * c - r) (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w c) (w * c - r))
      (((w * c - r : ℕ) : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1)) :
    HasLayerParity p (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap r (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w c) r)
      ((r : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) := by
  obtain ⟨e, heD, hex⟩ := extMap_tensor_jordanBlock_dual_equiv (K := K) w c r hr
  have hpar : (((w * c - r : ℕ) : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) = ((r : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) := by
    have hwc : ((w * c : ℕ) : ZMod 2) * ((w + c : ℕ) : ZMod 2) = 0 := by rw [Nat.cast_mul, Nat.cast_add]; generalize (w : ZMod 2) = a; generalize (c : ZMod 2) = b; fin_cases a <;> fin_cases b <;> decide
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
    rw [Nat.cast_sub hr, sub_eq_add_neg, hneg, add_mul, hwc, zero_add]
  rw [hpar] at hdual
  exact hasLayerParity_conj _ _ e (fun z ↦ by simp [map_sub, heD]) hex hdual

theorem hasLayerParity_extMap_tensor_prime_of_mul_lt (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) (w c : ℕ) (hcp : c ≤ p) (hmul : w * c < 2 * p) :
    HasLayerParity p (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap p (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w c) p)
      ((p : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) := by
  by_cases hlt : w * c < p
  · exact hasLayerParity_extMap_tensor_of_gt p w c p hlt _
  · exact hasLayerParity_extMap_tensor_dual p w c p (by omega)
      (hasLayerParity_extMap_tensor_lt_prime p hp_odd w c (w * c - p) hcp (by omega))

theorem hasLayerParity_extMap_tensor_c_one (p : ℕ) [Fact p.Prime] [CharP K p] (w r : ℕ)
    (hJw : HasParity p (extMap r (jordanBlock K w)) ((r : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1)) :
    HasLayerParity p (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1)
      (extMap r (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w 1) r)
      ((r : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  let e1 : ((Fin w → K) ⊗[K] (Fin 1 → K)) ≃ₗ[K] (Fin w → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.funUnique (Fin 1) K K)).trans (TensorProduct.rid K _)
  have hD0 : extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1 = 0 := by
    rw [show shift K 1 = 0 from LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i; rfl, LinearMap.lTensor_zero, add_zero, extMap_one, sub_self]
  exact hasLayerParity_of_zero_equiv (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w 1) r)
    (extMapLinearEquiv r e1) (fun _ ↦ by rw [hD0]; simp)
    (extMapLinearEquiv_naturality r e1 fun z ↦ by induction z using TensorProduct.inductionOn with | tmul _ _ => simp [e1] | add _ _ hx hy => simp [map_add, hx, hy]) hJw

theorem hasLayerParity_extMap_tensor_c_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (w : ℕ) :
    HasLayerParity p (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
      (extMap p (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w p) p)
      ((p : ZMod 2) * ((w + p : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out; intro c' hc1 hcp d _ hne
  rw [blockCount_bottomLayer_extMap_jordanBlock_prime p hp_odd w p (commute_tensor_jordanBlock w p) hc1 hcp d] at hne
  by_cases hc1' : c' = 1
  · subst hc1'; simp only [dvd_refl, and_self, ↓reduceIte, Nat.div_self hp.pos, blockCount_extMap_one] at hne
    by_cases hw0 : w = 0
    · subst hw0; exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [blockCount_jordanBlock K (by omega : 0 < w) d] at hne
      rw [show d = w by by_contra h; simp [h] at hne, Nat.cast_add, zmod2_cast_odd hp_odd, Nat.cast_one]
      calc (w : ZMod 2) = (w : ZMod 2) + (1 + 1) + (1 + 1) := by rw [zmod2_add_self, add_zero, add_zero]
        _ = 1 * ((w : ZMod 2) + 1) + 1 + 1 + 1 := by ring
  · simp [hc1'] at hne

theorem hasLayerParity_extMap_tensor_c_p_sub_one (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {N w : ℕ} (hN : 1 ≤ N) (hw_lo : p ^ N / p < w) (hw_hi : w ≤ p ^ N)
    (hsub : HasParity p (extMap p (jordanBlock K (p ^ N - w))) ((p : ZMod 2) * (((p ^ N - w) + 1 : ℕ) : ZMod 2) + 1)) :
    HasLayerParity p (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1)
      (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w (p - 1)) p)
      ((p : ZMod 2) * ((w + (p - 1) : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out; have hp_zmod : (p : ZMod 2) = 1 := zmod2_cast_odd hp_odd
  have hodd_pow : ∀ k, ((p ^ k : ℕ) : ZMod 2) = 1 := fun k ↦ by rw [Nat.cast_pow, hp_zmod, one_pow]
  obtain ⟨hvan, e, he⟩ := bottomLayer_extMap_p_sub_one (K := K) p hp_odd w (commute_tensor_jordanBlock w (p - 1))
  intro c' hc1 hcp d hd hne
  by_cases htop : c' = p - 1
  · subst htop; rw [blockCount_conj _ _ e he d] at hne
    have hd1 : 1 ≤ d := by by_contra h0; exact hd ((by omega : d = 0) ▸ dvd_zero p)
    have hpow_q : (symPModFrobAct (K := K) p w - 1) ^ (p ^ N) = 0 := by
      have hpoly : (polyDegAct K (jordanBlock K w) p - 1) ^ (p ^ N) = 0 := by
        rw [sub_one_pow_prime_pow p _ N, ← polyDegAct_pow, jordanBlock_pow_prime_pow p hw_hi, polyDegAct_one, sub_self]
      apply LinearMap.ext; intro z; rcases Submodule.Quotient.mk_surjective _ z with ⟨f, rfl⟩
      have hpm : ∀ t (g : PolyDeg K (Fin w) p), ((symPModFrobAct (K := K) p w - 1) ^ t) (Submodule.Quotient.mk g) =
          Submodule.Quotient.mk (((polyDegAct K (jordanBlock K w) p - 1) ^ t) g) := fun t ↦ by
        induction t with | zero => intro _; rfl | succ t ih => intro g; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
      rw [hpm, hpoly, LinearMap.zero_apply]; rfl
    have hd_lt : d < p ^ N := by
      by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact hd (dvd_pow_self p (by omega))
      · exact hne (blockCount_eq_zero_of_sub_one_pow_eq_zero hpow_q hgt)
    rw [symP_mod_frob_jordanBlock_blockCount p hp_odd hN hw_lo hw_hi hd1 hd_lt] at hne
    have hrhs : (p : ZMod 2) * ((w + (p - 1) : ℕ) : ZMod 2) + 1 + ((p - 1 : ℕ) : ZMod 2) + 1 = (w : ZMod 2) := by
      rw [Nat.cast_add, Nat.cast_sub hp.one_le, hp_zmod, Nat.cast_one, sub_self]
      calc 1 * ((w : ZMod 2) + 0) + 1 + 0 + 1 = (w : ZMod 2) + (1 + 1) := by ring
        _ = (w : ZMod 2) := by rw [zmod2_add_self, add_zero]
    rw [hrhs]
    by_cases hspec : d = p ^ N + p ^ N / p - w
    · rw [hspec, show p ^ N / p = p ^ (N - 1) by conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]; exact Nat.mul_div_cancel _ hp.pos,
        Nat.cast_sub (by omega), Nat.cast_add, hodd_pow N, hodd_pow (N - 1)]
      generalize (w : ZMod 2) = x; fin_cases x <;> rfl
    · rw [if_neg hspec, add_zero] at hne
      have hpar := hsub (p ^ N - d) (fun hdiv ↦ hd (by have := Nat.dvd_sub (dvd_pow_self p (by omega)) hdiv; rwa [Nat.sub_sub_self hd_lt.le] at this)) hne
      rw [Nat.cast_sub hd_lt.le, Nat.cast_add, Nat.cast_sub hw_hi, hodd_pow N, hp_zmod, Nat.cast_one] at hpar
      revert hpar; generalize (d : ZMod 2) = a; generalize (w : ZMod 2) = b; fin_cases a <;> fin_cases b <;> decide
  · haveI : Subsingleton (BottomLayer (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1) c') :=
      Module.finrank_zero_iff.mp (hvan c' hc1 (by omega))
    exact absurd (blockCount_of_subsingleton _ d) hne

theorem hasLayerParity_extMap_tensor_c_p_sub_one_le_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hwp : w ≤ p) :
    HasLayerParity p (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1)
      (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w (p - 1)) p)
      ((p : ZMod 2) * ((w + (p - 1) : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  by_cases hw1 : w ≤ 1
  · exact hasLayerParity_extMap_tensor_prime_of_mul_lt p hp_odd w (p - 1) (Nat.sub_le p 1)
      (by have := Nat.mul_le_mul_right (p - 1) hw1; have := hp.two_le; omega)
  · refine hasLayerParity_extMap_tensor_c_p_sub_one p hp_odd (N := 1) le_rfl (by rw [pow_one, Nat.div_self hp.pos]; omega) (by simpa using hwp) ?_
    intro c _ hne; exact absurd (blockCount_extMap_of_finrank_lt (jordanBlock K (p ^ 1 - w)) (by rw [finrank_fin_fun, pow_one]; omega) c) hne

/-- **Layer-Split Parity Bridge**: deduces `HasParity` for `Λ^n(J_{k p^i + r})` from
`HasLayerParity` on `J_{p^i - r} ⊠ J_k^P` and `J_r ⊠ J_{k + 1}^P`. -/
theorem hasParity_extMap_jordanBlock_of_layerSplit (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {i k r n : ℕ} (hi : 1 ≤ i) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrs : r ≤ p ^ i)
    (hLeft : ∀ a ≤ n, HasLayerParity p (extMap a (1 + LinearMap.lTensor (Fin (p ^ i - r) → K) (shift K k)) - 1)
      (extMap a (LinearMap.rTensor (Fin k → K) (jordanBlock K (p ^ i - r))))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock (p ^ i - r) k) a)
      ((a : ZMod 2) * (((p ^ i - r) + k : ℕ) : ZMod 2) + 1))
    (hRight : ∀ b ≤ n, HasLayerParity p (extMap b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
      (extMap b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock r (k + 1)) b)
      ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1)) :
    HasParity p (extMap n (jordanBlock K (k * p ^ i + r)))
      ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out; have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hs_zmod : ((p ^ i : ℕ) : ZMod 2) = 1 := by rw [Nat.cast_pow, zmod2_cast_odd hp_odd, one_pow]
  have hm_pos : 1 ≤ k * p ^ i + r := by have := Nat.mul_le_mul_right (p ^ i) hk1; have := pow_pos hp.pos i; omega
  have hm_le : k * p ^ i + r ≤ p * p ^ i := by have := Nat.mul_le_mul_right (p ^ i) (show k + 1 ≤ p by omega); rw [add_mul, one_mul] at this; omega
  let u := jordanBlock K (k * p ^ i + r)
  have hu_pow : (u - 1) ^ (p * p ^ i) = 0 := jordanBlock_sub_one_pow_eq_zero K hm_le
  have hF_pow : (extMap n u - 1) ^ (p * p ^ i) = 0 := by
    have hu1 : u ^ p ^ (i + 1) = 1 := sub_eq_zero.mp (by rw [← sub_one_pow_prime_pow p u (i + 1), pow_succ', hu_pow])
    rw [← pow_succ', sub_one_pow_prime_pow p _ (i + 1), extMap_pow, hu1, extMap_one, sub_self]
  have hD_p : (u ^ p ^ i - 1) ^ p = 0 := by rw [← sub_one_pow_prime_pow p u i, ← pow_mul, mul_comm]; exact hu_pow
  obtain ⟨eAll, heD, hex⟩ := pSplit_jordanBlock_equiv (K := K) p hk1 hkp hrs
  let σ : ZMod 2 := ((k * p ^ i + r - 1 : ℕ) : ZMod 2)
  have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
  have hσL : (((p ^ i - r) + k : ℕ) : ZMod 2) = σ := by
    dsimp [σ]; rw [Nat.cast_add, Nat.cast_sub hrs, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul, hs_zmod, mul_one, Nat.cast_one]; simp only [sub_eq_add_neg, hneg]; ring
  have hσR : ((r + (k + 1) : ℕ) : ZMod 2) = σ := by
    dsimp [σ]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul, hs_zmod, mul_one, Nat.cast_one]; simp only [sub_eq_add_neg, hneg]; ring
  have hsplit := hasLayerParity_conj (commute_exteriorPower_map_diff (commute_pSplitDiff_pSplitOp p _ _ _) n)
    (commute_exteriorPower_map_diff (commute_prodMap (commute_tensor_jordanBlock (p ^ i - r) k) (commute_tensor_jordanBlock r (k + 1))) n)
    (extMapLinearEquiv n eAll)
    (fun z ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; congr 1; exact extMapLinearEquiv_naturality n eAll (fun v ↦ by simp [heD]) z)
    (extMapLinearEquiv_naturality n eAll hex)
    (hasLayerParity_extMap_prodMap p hp_odd (lTensor_shift_pow_prime p (p ^ i - r) k (by omega))
      (lTensor_shift_pow_prime p r (k + 1) (by omega)) (commute_tensor_jordanBlock (p ^ i - r) k) (commute_tensor_jordanBlock r (k + 1))
      (isUnipotent_tensorMap (isUnipotent_jordanBlock K (p ^ i - r)) isUnipotent_one)
      (isUnipotent_tensorMap (isUnipotent_jordanBlock K r) isUnipotent_one) σ n
      (fun a ha ↦ by rw [← hσL]; exact hLeft a ha) (fun b hb ↦ by rw [← hσR]; exact hRight b hb))
  rw [show ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) = (n : ZMod 2) * σ + 1 by dsimp [σ]; push_cast; rfl,
    layer_parity_criterion p hp2 hi hF_pow]
  intro c' hc1 hc'p d hd hne
  have hcongr : ∀ {D₁ D₂ : Module.End K (⋀[K]^n (Fin (k * p ^ i + r) → K))} (hD : D₁ = D₂)
      (h₁ : Commute D₁ (extMap n u)) (h₂ : Commute D₂ (extMap n u)),
      blockCount (bottomLayerMap D₁ (extMap n u) h₁ c') d = blockCount (bottomLayerMap D₂ (extMap n u) h₂ c') d := by rintro _ _ rfl _ _; rfl
  rw [hcongr (by rw [add_sub_cancel, extMap_pow] : extMap n u ^ p ^ i - 1 = extMap n (1 + (u ^ p ^ i - 1)) - 1)
    _ (commute_exteriorPower_map_diff (commute_pow_sub_one u (p ^ i)) n),
    blockCount_bottomLayerMap_extMap_pSplit p hD_p (commute_pow_sub_one u (p ^ i))
      (isUnit_of_isUnipotent ⟨p * p ^ i, hu_pow⟩) n hc1 hc'p d] at hne
  exact hsplit c' hc1 hc'p d hd hne

end LayerParityClosure

/-! ### 3. Unconditional `(B_core)` and `P(d)` Families -/

section UnconditionalBCoreFamilies

variable {K : Type*} [Field K]

/-- **Unconditional Degree-3 `(B_core)` for ALL `d : ℕ` in Characteristic `3`**. -/
theorem bCore_deg3_all_d [CharP K 3] :
    ∀ d : ℕ, HasParity 3 (extMap 3 (jordanBlock K d)) ((3 : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩; have hodd3 : Odd 3 := ⟨1, rfl⟩
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hle3 : d ≤ 3
    · exact hasParity_extMap_jordanBlock_prime_of_le 3 hodd3 hle3
    · obtain ⟨i, hi1, hs_lt, hd_le⟩ := exists_prime_pow_lt_le_mul (p := 3) (d := d) (by omega) (by omega)
      set s := 3 ^ i; have hs_pos : 0 < s := pow_pos (by decide : 0 < 3) i
      let k := (d - 1) / s; let r := d - k * s
      have hk1 : 1 ≤ k := Nat.div_pos (by omega) hs_pos
      have hk2 : k ≤ 2 := by have := Nat.div_lt_of_lt_mul (a := d - 1) (by rw [mul_comm]; omega : d - 1 < s * 3); omega
      have hmul : k * s ≤ d - 1 := by rw [mul_comm]; exact Nat.mul_div_le (d - 1) s
      have hr1 : 1 ≤ r := by omega
      have hrs : r ≤ s := by have := Nat.lt_div_mul_add hs_pos (a := d - 1); dsimp [k] at *; omega
      have hd_eq : k * s + r = d := by omega
      have hlayer2 : ∀ w ≤ s, HasLayerParity 3 (extMap 3 (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
          (extMap 3 (LinearMap.rTensor (Fin 2 → K) (jordanBlock K w)))
          (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w 2) 3)
          ((3 : ZMod 2) * ((w + 2 : ℕ) : ZMod 2) + 1) := fun w hws ↦ by
        by_cases hw1 : w ≤ 1
        · exact hasLayerParity_extMap_tensor_c_p_sub_one_le_prime 3 hodd3 (by omega)
        · obtain ⟨N, hN1, hNi, hlo, hhi⟩ := exists_prime_pow_bracket (p := 3) (by omega) (by omega) hws
          exact hasLayerParity_extMap_tensor_c_p_sub_one 3 hodd3 hN1 hlo hhi
            (ih _ (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hNi; omega))
      have hres := hasParity_extMap_jordanBlock_of_layerSplit (K := K) 3 hodd3 (n := 3) hi1 hk1 hk2 hrs
        (fun a ha ↦ by
          by_cases ha3 : a < 3
          · exact hasLayerParity_extMap_tensor_lt_prime 3 hodd3 (s - r) k a (by omega) ha3
          · rw [show a = 3 by omega]; rcases (by omega : k = 1 ∨ k = 2) with hk' | hk' <;> rw [hk']
            · exact hasLayerParity_extMap_tensor_c_one 3 (s - r) 3 (ih (s - r) (by omega))
            · exact hlayer2 (s - r) (Nat.sub_le s r))
        (fun b hb ↦ by
          by_cases hb3 : b < 3
          · exact hasLayerParity_extMap_tensor_lt_prime 3 hodd3 r (k + 1) b (by omega) hb3
          · rw [show b = 3 by omega]; rcases (by omega : k = 1 ∨ k = 2) with hk' | hk' <;> rw [hk']
            · exact hlayer2 r hrs
            · exact hasLayerParity_extMap_tensor_c_prime 3 hodd3 r)
      rw [hd_eq] at hres
      have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
      have hpar : ((3 * (d - 1) + 1 : ℕ) : ZMod 2) = (3 : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_add, Nat.cast_one, hneg]; push_cast; rfl
      rwa [hpar] at hres

/-- For any odd prime `p` and even `d < 2 * p^2`, degree-`p` `(B_core)` implies full `P(d)`. -/
theorem hasParity_extMap_jordanBlock_of_degP_lt_two_sq (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {d : ℕ} (hd_even : Even d) (hd_lt : d < 2 * p ^ 2)
    (hb : HasParity p (extMap p (jordanBlock K d)) ((p : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1)) (r : ℕ) :
    HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out; have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hd1 : ((d + 1 : ℕ) : ZMod 2) = 1 := by rw [Nat.cast_add, zmod2_cast_even hd_even, zero_add, Nat.cast_one]
  by_cases hrd : r ≤ d
  · refine lucasClosure p d {a | HasParity p (extMap a (jordanBlock K d)) ((a + 1 : ℕ) : ZMod 2)}
      (fun a ha _ ↦ by
        have hbase : HasLayerParity p (0 : Module.End K (Fin d → K)) (jordanBlock K d) (Commute.zero_left _) (1 + 1) :=
          hasLayerParity_of_zero_equiv (Commute.zero_left _) (LinearEquiv.refl K _) (fun _ ↦ rfl) (fun _ ↦ rfl) fun c _ hne ↦ by
            by_cases hd0 : d = 0
            · subst hd0; exact absurd (blockCount_of_subsingleton _ c) hne
            · rw [blockCount_jordanBlock K (by omega : 0 < d) c] at hne
              rw [show c = d by by_contra h; simp [h] at hne, zmod2_cast_even hd_even, zmod2_add_self]
        have hlt := hasLayerParity_extMap_lt_prime p hp_odd (zero_pow hp.ne_zero) (Commute.zero_left _)
          (isUnipotent_jordanBlock K d) 1 hbase ha 1 le_rfl (by have := hp.two_le; omega)
        intro c hc hne
        have h0 : extMap a (1 + (0 : Module.End K (Fin d → K))) - 1 = 0 := by rw [add_zero, extMap_one, sub_self]
        have hbc := blockCount_bottomLayerMap_conj (commute_exteriorPower_map_diff (Commute.zero_left _) a)
          (Commute.zero_left (extMap a (jordanBlock K d))) (LinearEquiv.refl K _) (fun _ ↦ by rw [h0]; rfl) (fun _ ↦ rfl) 1 c
        rw [blockCount_conj _ _ bottomLayerZeroOneEquiv (bottomLayerZeroOneEquiv_map _ _) c] at hbc
        have hpar := hlt c hc (by rwa [hbc])
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, zmod2_add_self] using hpar)
      (fun a ha hmem c hc hne ↦ by
        rw [blockCount_extMap_compl (isUnipotent_jordanBlock K d) (by rw [finrank_fin_fun]; exact Nat.sub_add_cancel ha) c] at hne
        have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
        rw [hmem c hc hne, Nat.cast_add, Nat.cast_add, Nat.cast_sub ha, zmod2_cast_even hd_even, zero_sub, hneg])
      (fun a b hba _ hmb hmab hch c hc hne ↦ by
        obtain ⟨ι, π, hπι, hι, hπ⟩ := wedge_retract_of_choose_ne_zero_forall (K := K) (M := Fin d → K) hba
          fun h0 ↦ hch ((CharP.cast_eq_zero_iff K p _).mp h0)
        have hle := blockCount_le_of_retract ι π hπι (hι _) (hπ _) c
        have hten := hasParity_tensor_unconditional p hp2 (isUnipotent_extMap (isUnipotent_jordanBlock K d) b)
          (isUnipotent_extMap (isUnipotent_jordanBlock K d) (a - b)) hmb hmab c hc (by omega)
        rw [hten, show ((b + 1 : ℕ) : ZMod 2) + ((a - b + 1 : ℕ) : ZMod 2) + 1 = ((a + 1 : ℕ) : ZMod 2) by
          have hs : (b : ZMod 2) + ((a - b : ℕ) : ZMod 2) = (a : ZMod 2) := by rw [← Nat.cast_add, Nat.add_sub_of_le hba]
          push_cast; calc _ = ((b : ZMod 2) + ((a - b : ℕ) : ZMod 2)) + 1 + (1 + 1) := by ring
            _ = (a : ZMod 2) + 1 := by rw [hs, zmod2_add_self, add_zero]])
      (fun j hj h2pj ↦ by
        have hj1 : j = 1 := by by_contra h; have := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ j); omega
        subst hj1; rw [pow_one]
        simpa [hd1, mul_one, Nat.cast_add, Nat.cast_one] using hb) r hrd
  · intro c _ hne; exact absurd (blockCount_extMap_of_finrank_lt (jordanBlock K d) (by rw [finrank_fin_fun]; omega) c) hne

/-- Settled degree-`p` commuting pair predicate `IsSettledDegPPair p w c`. -/
@[expose] def IsSettledDegPPair (p w c : ℕ) : Prop :=
  w * c < 2 * p ∨ c = 0 ∨ (c = 1 ∧ w ≤ p) ∨ c = p ∨ (c = p - 1 ∧ w ≤ p)

theorem hasLayerParity_extMap_tensor_of_settled (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {w c : ℕ} (hcp : c ≤ p) (hset : IsSettledDegPPair p w c) :
    HasLayerParity p (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap p (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w c) p)
      ((p : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) := by
  rcases hset with hmul | rfl | ⟨rfl, hwp⟩ | rfl | ⟨rfl, hwp⟩
  · exact hasLayerParity_extMap_tensor_prime_of_mul_lt p hp_odd w c hcp hmul
  · exact hasLayerParity_extMap_tensor_of_gt p w 0 p (by simp [(Fact.out : p.Prime).pos]) _
  · exact hasLayerParity_extMap_tensor_c_one p w p (hasParity_extMap_jordanBlock_prime_of_le p hp_odd hwp)
  · exact hasLayerParity_extMap_tensor_c_prime p hp_odd w
  · exact hasLayerParity_extMap_tensor_c_p_sub_one_le_prime p hp_odd hwp

/-- **Unconditional Degree-`p` `(B_core)` for Settled Level-2 Splits `d = k * p + r`**. -/
theorem bCore_degP_of_split (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k r : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrp : r ≤ p)
    (hL : IsSettledDegPPair p (p - r) k) (hR : IsSettledDegPPair p r (k + 1)) :
    HasParity p (extMap p (jordanBlock K (k * p + r))) ((p : ZMod 2) * ((k * p + r + 1 : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  have h1 := hasParity_extMap_jordanBlock_of_layerSplit (K := K) p hp_odd (i := 1) (n := p) le_rfl hk1 hkp (by simpa using hrp)
    (fun a ha ↦ by by_cases hap : a < p; exact hasLayerParity_extMap_tensor_lt_prime p hp_odd (p ^ 1 - r) k a (by omega) hap; rw [show a = p by omega]; exact hasLayerParity_extMap_tensor_of_settled p hp_odd (by omega) (by simpa [pow_one] using hL))
    (fun b hb ↦ by by_cases hbp : b < p; exact hasLayerParity_extMap_tensor_lt_prime p hp_odd r (k + 1) b (by omega) hbp; rw [show b = p by omega]; exact hasLayerParity_extMap_tensor_of_settled p hp_odd (by omega) hR)
  rw [pow_one] at h1
  have hm_pos : 1 ≤ k * p + r := by have := Nat.mul_le_mul_right p hk1; have := hp.pos; omega
  have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
  rwa [show ((p * (k * p + r - 1) + 1 : ℕ) : ZMod 2) = (p : ZMod 2) * ((k * p + r + 1 : ℕ) : ZMod 2) + 1 by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_one, hneg]; push_cast; rfl] at h1

/-- **Unconditional Degree-`p` `(B_core)` for ALL `d = p^2 - w` (`w ≤ p`)**. -/
theorem bCore_degP_sq_sub (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {w : ℕ} (hwp : w ≤ p) :
    HasParity p (extMap p (jordanBlock K (p ^ 2 - w))) ((p : ZMod 2) * ((p ^ 2 - w + 1 : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hd_eq : (p - 1) * p + (p - w) = p ^ 2 - w := by
    have : (p - 1) * p + p = p ^ 2 := by rw [sq, ← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  rw [← hd_eq]
  exact bCore_degP_of_split p hp_odd (k := p - 1) (r := p - w) (by omega) le_rfl (Nat.sub_le p w)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))) (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

/-- **Unconditional Degree-`p` `(B_core)` for ALL `d = p^2 + w` (`w < p`)**. -/
theorem bCore_degP_sq_add (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {w : ℕ} (hwp : w < p) :
    HasParity p (extMap p (jordanBlock K (p ^ 2 + w))) ((p : ZMod 2) * ((p ^ 2 + w + 1 : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out; have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have h1 := hasParity_extMap_jordanBlock_of_layerSplit (K := K) p hp_odd (i := 2) (k := 1) (r := w) (n := p)
    (by omega) le_rfl (by omega) (le_trans hwp.le (by nlinarith))
    (fun a ha ↦ by by_cases hap : a < p; exact hasLayerParity_extMap_tensor_lt_prime p hp_odd (p ^ 2 - w) 1 a (by omega) hap; rw [show a = p by omega]; exact hasLayerParity_extMap_tensor_c_one p (p ^ 2 - w) p (bCore_degP_sq_sub p hp_odd hwp.le))
    (fun b hb ↦ by by_cases hbp : b < p; exact hasLayerParity_extMap_tensor_lt_prime p hp_odd w 2 b (by omega) hbp; rw [show b = p by omega]; exact hasLayerParity_extMap_tensor_prime_of_mul_lt p hp_odd w 2 (by omega) (by omega))
  rw [one_mul] at h1
  have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
  rwa [show ((p * (p ^ 2 + w - 1) + 1 : ℕ) : ZMod 2) = (p : ZMod 2) * ((p ^ 2 + w + 1 : ℕ) : ZMod 2) + 1 by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by have := pow_pos hp.pos 2; omega), Nat.cast_add, Nat.cast_one, hneg]; push_cast; rfl] at h1

theorem hasParity_extMap_jordanBlock_level2_settled (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {k r : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrp : r ≤ p) (heven : Even (k * p + r))
    (hL : IsSettledDegPPair p (p - r) k) (hR : IsSettledDegPPair p r (k + 1)) (n : ℕ) :
    HasParity p (extMap n (jordanBlock K (k * p + r))) ((n + 1 : ℕ) : ZMod 2) :=
  hasParity_extMap_jordanBlock_of_degP_lt_two_sq p hp_odd heven (by
    have h1 := Nat.mul_le_mul_right p hkp
    have h2 : (p - 1) * p + p = p ^ 2 := by rw [sq, ← add_one_mul, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
    have := pow_pos (Fact.out : p.Prime).pos 2; omega) (bCore_degP_of_split p hp_odd hk1 hkp hrp hL hR) n

theorem hasParity_extMap_jordanBlock_sq_sub (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hwp : w ≤ p) (heven : Even (p ^ 2 - w)) (n : ℕ) :
    HasParity p (extMap n (jordanBlock K (p ^ 2 - w))) ((n + 1 : ℕ) : ZMod 2) :=
  hasParity_extMap_jordanBlock_of_degP_lt_two_sq p hp_odd heven (by have := pow_pos (Fact.out : p.Prime).pos 2; omega)
    (bCore_degP_sq_sub p hp_odd hwp) n

theorem hasParity_extMap_jordanBlock_sq_add (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hwp : w < p) (heven : Even (p ^ 2 + w)) (n : ℕ) :
    HasParity p (extMap n (jordanBlock K (p ^ 2 + w))) ((n + 1 : ℕ) : ZMod 2) :=
  hasParity_extMap_jordanBlock_of_degP_lt_two_sq p hp_odd heven (by nlinarith [(Fact.out : p.Prime).two_le])
    (bCore_degP_sq_add p hp_odd hwp) n

/-- Unified predicate for unconditionally settled even Jordan block sizes `e` in general odd char `p`. -/
@[expose] def IsSettledEvenBlock (p e : ℕ) : Prop :=
  e < 2 * p ∨
  (∃ j, e = p ^ j - 1) ∨
  (∃ j, e = p ^ j + 1) ∨
  (∃ w, w ≤ p ∧ e = p ^ 2 - w) ∨
  (∃ w, w < p ∧ e = p ^ 2 + w) ∨
  (∃ k r, 1 ≤ k ∧ k ≤ p - 1 ∧ r ≤ p ∧ e = k * p + r ∧
    IsSettledDegPPair p (p - r) k ∧ IsSettledDegPPair p r (k + 1))

end UnconditionalBCoreFamilies

end

end OddPJordan
