module

public import JordanCore.PolySym
public import OddPJordan.Engine.GradedExpAlg

import JordanCore.Basic
import JordanCore.Orbit
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi

set_option linter.style.header false

/-! # OddPJordan.Engine.TruncSym
Graded exponential algebra structure `truncSymExpAlgData`, coordinate basis helpers, exact
`c = 1` and `c = p` `P`-layer formulas, and the general-`p` radical-splitting engine for
truncated symmetric powers `TruncSym K p M a` (reusing `JordanCore.PolySym`). -/

namespace OddPJordan

universe u

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable {K : Type*} [Field K]

private lemma add_pow_prime_of_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : Type*} [CommRing A] [Algebra K A] (x y : A) : (x + y) ^ p = x ^ p + y ^ p := by
  by_cases h : Nontrivial A
  · have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p; exact add_pow_char x y p
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp h; exact Subsingleton.elim _ _

private lemma sum_pow_prime_of_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : Type*} [CommRing A] [Algebra K A] {ι : Type*} (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical; have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_pow_prime_of_charP (K := K) p, ih]

private def cycShiftPerm (w p : ℕ) [NeZero p] : Equiv.Perm (Fin w × ZMod p) where
  toFun x := (x.1, x.2 + 1); invFun x := (x.1, x.2 - 1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _); right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

private lemma cycShiftPerm_pow_self (w p : ℕ) [NeZero p] : cycShiftPerm w p ^ p = 1 := by
  have hpow : ∀ t (x : Fin w × ZMod p), (cycShiftPerm w p ^ t) x = (x.1, x.2 + t) := fun t ↦ by
    induction t with
    | zero => intro _; simp
    | succ t ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [cycShiftPerm, Nat.cast_succ, add_assoc]
  ext ⟨i, a⟩ <;> simp [hpow]

private lemma monTruncShiftPerm_pow_self (w p a : ℕ) [NeZero p] :
    monIdxPermOn p a (cycShiftPerm w p) ^ p = 1 :=
  Equiv.ext fun α ↦ Subtype.ext <| funext fun x ↦ by rw [monIdxPermOn_pow, cycShiftPerm_pow_self]; rfl

private lemma monTruncShiftPerm_fix_iff (p : ℕ) [Fact p.Prime] [NeZero p] (w a : ℕ)
    (α : {α : Fin w × ZMod p → Fin p // ∑ x, (α x).1 = a}) :
    monIdxPermOn p a (cycShiftPerm w p) α = α ↔ ∀ i t, α.1 (i, t) = α.1 (i, 0) :=
  ⟨fun hα i t ↦ by
    have hnat : ∀ n : ℕ, α.1 (i, (n : ZMod p)) = α.1 (i, 0) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := congrArg (fun β : {β : Fin w × ZMod p → Fin p // _} ↦ β.1 (i, ((n + 1 : ℕ) : ZMod p))) hα
        change α.1 (i, ((n + 1 : ℕ) : ZMod p) - 1) = α.1 (i, ((n + 1 : ℕ) : ZMod p)) at h1
        rw [Nat.cast_succ, add_sub_cancel_right] at h1; rw [Nat.cast_succ, ← h1, ih]
    rw [← ZMod.natCast_zmod_val t]; exact hnat t.val,
   fun hc ↦ Subtype.ext <| funext fun ⟨i, t⟩ ↦ (hc i (t - 1)).trans (hc i t).symm⟩

private lemma monTruncShiftPerm_stab_eq (p : ℕ) [Fact p.Prime] [NeZero p] (w a : ℕ)
    {t : ℕ} (ht0 : 0 < t) (htp : t < p) (α : {α : Fin w × ZMod p → Fin p // ∑ x, (α x).1 = a})
    (hstab : (monIdxPermOn p a (cycShiftPerm w p) ^ t) α = α) :
    monIdxPermOn p a (cycShiftPerm w p) α = α := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, _, huv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt ht0 htp)).symm hp.one_lt
  have hpow : ∀ m : ℕ, (monIdxPermOn p a (cycShiftPerm w p) ^ (t * m)) α = α := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hstab, ih]
  rw [← show (monIdxPermOn p a (cycShiftPerm w p) ^ (t * u)) α = _ by
    rw [← Nat.div_add_mod (t * u) p, huv, pow_add, pow_mul, monTruncShiftPerm_pow_self, one_pow, one_mul, pow_one], hpow u]

private def nonFixPerm (w p a : ℕ) [NeZero p] :
    Equiv.Perm {α : {α : Fin w × ZMod p → Fin p // ∑ x, (α x).1 = a} // monIdxPermOn p a (cycShiftPerm w p) α ≠ α} where
  toFun := fun ⟨α, hα⟩ ↦ ⟨monIdxPermOn p a (cycShiftPerm w p) α, fun h ↦ hα ((monIdxPermOn p a (cycShiftPerm w p)).injective h)⟩
  invFun := fun ⟨α, hα⟩ ↦ ⟨(monIdxPermOn p a (cycShiftPerm w p)).symm α, fun h ↦ hα (by simpa using congrArg (monIdxPermOn p a (cycShiftPerm w p)) h)⟩
  left_inv := fun ⟨α, _⟩ ↦ Subtype.ext ((monIdxPermOn p a (cycShiftPerm w p)).symm_apply_apply α)
  right_inv := fun ⟨α, _⟩ ↦ Subtype.ext ((monIdxPermOn p a (cycShiftPerm w p)).apply_symm_apply α)

private lemma nonFixPerm_free (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero p] (w a : ℕ) :
    ∀ c, c ≠ p → blockCount (permOp K (nonFixPerm w p a)) c = 0 := by
  have hpow : ∀ m v, ((nonFixPerm w p a ^ m) v).1 = (monIdxPermOn p a (cycShiftPerm w p) ^ m) v.1 := fun m ↦ by
    induction m with | zero => intro _; rfl | succ m ih => intro v; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]; rfl
  have hfree := permOp_free_of_free_action (K := K) p 1 (nonFixPerm w p a)
    (by ext u; rw [pow_one, hpow, monTruncShiftPerm_pow_self]; rfl)
    (fun ⟨α, hα⟩ t ht hst ↦ hα (monTruncShiftPerm_stab_eq p w a ht (by simpa [pow_one] using t.2) α (by rw [← hpow]; exact congrArg Subtype.val hst)))
  simpa [pow_one] using hfree.2

private lemma jb_single_apply (w : ℕ) (i₀ : Fin w) :
    jordanBlock K w (Pi.single i₀ (1 : K)) =
      Pi.single i₀ 1 + if h : 0 < i₀.1 then Pi.single ⟨i₀.1 - 1, by omega⟩ 1 else 0 := by
  funext j; simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift, LinearMap.pi_apply]
  congr 1; split_ifs with h1 h2 h2
  · simp only [LinearMap.proj_apply, Pi.single_apply,
      show (⟨j.1 + 1, h1⟩ : Fin w) = i₀ ↔ j = ⟨i₀.1 - 1, by omega⟩ from
        ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩]
  · simp [Pi.single_eq_of_ne (fun h : (⟨j.1 + 1, h1⟩ : Fin w) = i₀ ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  · simp [Pi.single_eq_of_ne (fun h : j = ⟨i₀.1 - 1, by omega⟩ ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
  · rfl

private lemma xN_single_apply (p : ℕ) [NeZero p] (w : ℕ) (i : Fin w) (t : ZMod p) :
    prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)) (Pi.single (i, t) 1) =
      Pi.single (i, t) 1 + if h : 0 < i.1 then Pi.single (⟨i.1 - 1, by omega⟩, t) 1 else 0 := by
  funext ⟨j, s⟩; simp only [prodFunOp_apply, Module.End.one_apply, Pi.add_apply]
  rw [Finset.sum_eq_single i (fun j' _ hj' ↦ Finset.sum_eq_zero fun s' _ ↦ by simp [Pi.single_eq_of_ne (show (j', s') ≠ (i, t) by simp [hj'])]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single t (fun s' _ hs' ↦ by simp [Pi.single_eq_of_ne (show (i, s') ≠ (i, t) by simp [hs'])]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same, jb_single_apply w i]
  split_ifs with h
  · simp only [Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : j = i <;> by_cases h2 : j = ⟨i.1 - 1, by omega⟩ <;> by_cases h3 : s = t <;> simp [h1, h2, h3]
  · simp only [add_zero, Pi.zero_apply, Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : j = i <;> by_cases h3 : s = t <;> simp [h1, h3]

private noncomputable def eCycPrime (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (Fin p → K) ≃ₗ[K] (ZMod p → K) :=
  (LinearEquiv.funCongrLeft K K (finCongr (pow_one p))).trans
    ((cycOpEquiv K p 1).trans (LinearEquiv.funCongrLeft K K (Equiv.cast (congrArg ZMod (pow_one p))).symm))

private lemma eCycPrime_map (p : ℕ) [Fact p.Prime] [CharP K p] (v : Fin p → K) :
    eCycPrime K p (jordanBlock K p v) = cycOp K p (eCycPrime K p v) := by
  have h1 : ∀ {m : ℕ} (hm : m = p) (u : Fin p → K), LinearEquiv.funCongrLeft K K (finCongr hm) (jordanBlock K p u) =
      jordanBlock K m (LinearEquiv.funCongrLeft K K (finCongr hm) u) := by rintro _ rfl _; rfl
  have h2 : ∀ {m : ℕ} (hm : m = p) (u : ZMod m → K), LinearEquiv.funCongrLeft K K (Equiv.cast (congrArg ZMod hm)).symm (cycOp K m u) =
      cycOp K p (LinearEquiv.funCongrLeft K K (Equiv.cast (congrArg ZMod hm)).symm u) := by rintro _ rfl _; rfl
  simp only [eCycPrime, LinearEquiv.trans_apply]; rw [h1 (pow_one p) v, cycOpEquiv_map, h2 (pow_one p)]

private lemma truncAlg_exists_homog_sum (p : ℕ) {M : Type*} [AddCommGroup M] [Module K M] (z : TruncAlg K p M) :
    ∃ (s : Finset ℕ) (g : ℕ → TruncAlg K p M), (∀ i ∈ s, g i ∈ TruncSym K p M i) ∧ z = ∑ i ∈ s, g i := by
  classical; induction z using TruncAlg.induction with
  | algebraMap r => exact ⟨{0}, fun _ ↦ algebraMap K _ r, fun i hi ↦ by rw [Finset.mem_singleton.mp hi, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r TruncSym.one_mem, by simp⟩
  | ι v => exact ⟨{1}, fun _ ↦ TruncAlg.ι K p M v, fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact TruncSym.ι_mem v, by simp⟩
  | add a b ha hb =>
    obtain ⟨s₁, g₁, hm₁, rfl⟩ := ha; obtain ⟨s₂, g₂, hm₂, rfl⟩ := hb
    refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then g₁ i else 0) + (if i ∈ s₂ then g₂ i else 0), fun i _ ↦
      Submodule.add_mem _ (by split_ifs with h <;> [exact hm₁ i h; exact Submodule.zero_mem _])
        (by split_ifs with h <;> [exact hm₂ i h; exact Submodule.zero_mem _]), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      show (s₁ ∪ s₂).filter (· ∈ s₁) = s₁ by ext i; simp; tauto, show (s₁ ∪ s₂).filter (· ∈ s₂) = s₂ by ext i; simp; tauto]
  | mul a b ha hb =>
    obtain ⟨s₁, g₁, hm₁, rfl⟩ := ha; obtain ⟨s₂, g₂, hm₂, rfl⟩ := hb
    refine ⟨(s₁ ×ˢ s₂).image (fun q : ℕ × ℕ ↦ q.1 + q.2), fun k ↦ ∑ q ∈ (s₁ ×ˢ s₂).filter (fun q : ℕ × ℕ ↦ q.1 + q.2 = k), g₁ q.1 * g₂ q.2,
      fun k _ ↦ Submodule.sum_mem _ fun q hq ↦ by
        obtain ⟨hq12, hqk⟩ := Finset.mem_filter.mp hq; rw [← hqk]
        exact TruncSym.mul_mem (hm₁ q.1 (Finset.mem_product.mp hq12).1) (hm₂ q.2 (Finset.mem_product.mp hq12).2), ?_⟩
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact (Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem _ hq) _).symm

private noncomputable def normGen (K : Type*) [Field K] (p w : ℕ) [NeZero p] (i : Fin w) :
    TruncAlg K p (Fin w × ZMod p → K) :=
  ∏ t : ZMod p, TruncAlg.ι K p (Fin w × ZMod p → K) (Pi.single (i, t) 1)

private lemma normGen_P_fix (p : ℕ) [NeZero p] (w : ℕ) (i : Fin w) :
    TruncAlg.map (p := p) (permOp K (cycShiftPerm w p)) (normGen K p w i) = normGen K p w i := by
  simp only [normGen, map_prod, TruncAlg.map_ι, show ∀ t : ZMod p, permOp K (cycShiftPerm w p) (Pi.single (i, t) (1 : K)) = Pi.single (i, t + 1) 1 from fun t ↦ permOp_single _ (i, t) 1]
  exact Equiv.prod_comp (Equiv.addRight (1 : ZMod p)) fun t ↦ TruncAlg.ι K p (Fin w × ZMod p → K) (Pi.single (i, t) 1)

private lemma normGen_mem (p : ℕ) [NeZero p] (w : ℕ) (i : Fin w) :
    normGen K p w i ∈ TruncSym K p (Fin w × ZMod p → K) p := by
  simpa [ZMod.card] using TruncSym.prod_mem (p := p) Finset.univ (fun t : ZMod p ↦ TruncAlg.ι K p (Fin w × ZMod p → K) (Pi.single (i, t) 1)) (fun _ ↦ 1) (fun _ _ ↦ TruncSym.ι_mem _)

private lemma normGen_pow_p (p : ℕ) [NeZero p] (w : ℕ) (i : Fin w) : normGen K p w i ^ p = 0 := by
  dsimp only [normGen]; rw [← Finset.prod_pow]; exact Finset.prod_eq_zero (Finset.mem_univ (0 : ZMod p)) (TruncAlg.ι_pow_p K p _ _)

end PrivateHelpers

public section

/-! ### 1. Basic `TruncSym` API, Coordinate Basis Equivalences, and `ExpAlgData` -/

section TruncSymAPI

variable {K : Type*} [Field K]

@[expose] abbrev MonIdxTrunc (κ : Type*) [Fintype κ] (p a : ℕ) : Type _ := {α : κ → Fin p // ∑ i : κ, (α i).1 = a}

@[simp] theorem truncSymHom_coe {p a : ℕ} {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (x : TruncSym K p M a) : (truncSymHom (K := K) p a f x : TruncAlg K p N) = TruncAlg.map (p := p) f x.1 := rfl
@[simp] theorem truncSymMap_coe {p a : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (x : TruncSym K p M a) : (truncSymMap (K := K) p a f x : TruncAlg K p M) = TruncAlg.map (p := p) f x.1 := rfl
@[simp] theorem truncSymHom_id {p a : ℕ} {M : Type*} [AddCommGroup M] [Module K M] :
    truncSymHom (K := K) p a (LinearMap.id : M →ₗ[K] M) = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (by rw [truncSymHom_coe, TruncAlg.map_id]; rfl)
theorem truncSymHom_comp {p a : ℕ} {M N Q : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q]
    (g : N →ₗ[K] Q) (f : M →ₗ[K] N) : truncSymHom (K := K) p a (g.comp f) = (truncSymHom (K := K) p a g).comp (truncSymHom (K := K) p a f) :=
  LinearMap.ext fun x ↦ Subtype.ext (by rw [truncSymHom_coe, LinearMap.comp_apply, truncSymHom_coe, truncSymHom_coe]; exact AlgHom.congr_fun (TruncAlg.map_comp g f) x.1)

theorem truncSymMap_one_add_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] {D : Module.End K M} (hD : D ^ p = 0) (a : ℕ) :
    (truncSymMap (K := K) p a (1 + D) - 1) ^ p = 0 := by
  have h1 : (1 + D) ^ p = 1 := sub_eq_zero.mp ((by simpa [pow_one] using (sub_one_pow_prime_pow (K := K) p (1 + D) 1).symm).trans hD)
  have h2 := sub_one_pow_prime_pow (K := K) p (truncSymMap (K := K) p a (1 + D)) 1
  rw [pow_one, ← truncSymMap_pow, h1, truncSymMap_one, sub_self] at h2; exact h2

theorem isUnipotent_truncSymMap (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] {u : Module.End K M} (hu : IsUnipotent u) (a : ℕ) :
    IsUnipotent (truncSymMap (K := K) p a u) := by
  obtain ⟨e, he⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p).mp hu
  exact ⟨p ^ e, by rw [sub_one_pow_prime_pow p _ e, ← truncSymMap_pow, he, truncSymMap_one, sub_self]⟩

theorem commute_truncSymMap_diff {p : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    {D x : Module.End K M} (hDx : Commute D x) (a : ℕ) :
    Commute (truncSymMap (K := K) p a (1 + D) - 1) (truncSymMap (K := K) p a x) :=
  Commute.sub_left (by rw [Commute, SemiconjBy, ← truncSymMap_mul, ← truncSymMap_mul, (Commute.add_left (Commute.one_left x) hDx).eq]) (Commute.one_left _)

noncomputable def truncSymMapLinearEquiv (p a : ℕ) {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) : TruncSym K p M a ≃ₗ[K] TruncSym K p N a :=
  LinearEquiv.ofLinearMap (truncSymHom (K := K) p a e.toLinearMap) (truncSymHom (K := K) p a e.symm.toLinearMap)
    (by rw [← truncSymHom_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; exact truncSymHom_id)
    (by rw [← truncSymHom_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; exact truncSymHom_id)

@[simp] theorem truncSymMapLinearEquiv_coe {p a : ℕ} {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (x : TruncSym K p M a) :
    (truncSymMapLinearEquiv (K := K) p a e x : TruncAlg K p N) = TruncAlg.map (p := p) e.toLinearMap x.1 := rfl

instance finiteDimensional_truncAlg (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] : FiniteDimensional K (TruncAlg K p M) :=
  (truncAlgEquivTruncPoly (K := K) p (Module.finBasis K M)).toLinearEquiv.symm.finiteDimensional

instance finiteDimensional_truncSym (p a : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] : FiniteDimensional K (TruncSym K p M a) :=
  (truncSymCoordEquiv (K := K) p a (Module.finBasis K M)).symm.finiteDimensional

theorem finrank_truncSym_eq (p a : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M] (b : Basis κ K M) :
    finrank K (TruncSym K p M a) = Fintype.card (MonIdxTrunc κ p a) := by
  rw [(truncSymCoordEquiv (K := K) p a b).finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem subsingleton_truncSym_of_gt (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {a : ℕ} (ha : (p - 1) * finrank K M < a) : Subsingleton (TruncSym K p M a) :=
  Module.finrank_zero_iff.mp <| by
    rw [finrank_truncSym_eq p a (Module.finBasis K M)]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun α ↦ ?_⟩
    have hle : ∑ i : Fin (finrank K M), (α.1 i).1 ≤ ∑ _ : Fin (finrank K M), (p - 1) :=
      Finset.sum_le_sum fun i _ ↦ by have := (α.1 i).2; omega
    rw [α.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hle; omega

noncomputable def truncAlgCoordEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M] (b : Basis κ K M) :
    TruncAlg K p M ≃ₗ[K] ((κ → Fin p) → K) :=
  let toF : M →ₗ[K] TruncPoly K κ p := b.constr K fun i ↦ truncMk K κ p (MvPolynomial.X i)
  have htoF : ∀ v : M, toF v ^ p = 0 := fun v ↦ by
    rw [← b.sum_repr v, map_sum, sum_pow_prime_of_charP (K := K) p]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, smul_pow, Basis.constr_basis, truncMk_X_pow, smul_zero]
  (AlgEquiv.ofAlgHom (TruncAlg.lift toF htoF)
    (truncPolyLift K p (fun i ↦ TruncAlg.ι K p M (b i)) fun i ↦ TruncAlg.ι_pow_p K p M (b i))
    (truncPoly_algHom_ext K fun i ↦ by simp only [AlgHom.comp_apply, AlgHom.id_apply, truncPolyLift_truncMk_X, TruncAlg.lift_ι, toF, Basis.constr_basis])
    (TruncAlg.algHom_ext fun v ↦ by rw [← b.sum_repr v]; simp only [map_sum, map_smul, AlgHom.comp_apply, AlgHom.id_apply, TruncAlg.lift_ι, toF, Basis.constr_basis, truncPolyLift_truncMk_X])).toLinearEquiv.trans
    (truncPolyEquivFun K κ p)

@[simp] theorem truncAlgCoordEquiv_prod_ι (p : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M] (b : Basis κ K M) (α : κ → Fin p) :
    truncAlgCoordEquiv (K := K) p b (∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1) = Pi.single α 1 := by
  have hι : ∀ i : κ, (TruncAlg.lift (b.constr K fun j ↦ truncMk K κ p (MvPolynomial.X j))
      (fun v ↦ by rw [← b.sum_repr v, map_sum, sum_pow_prime_of_charP (K := K) p]
                  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, smul_pow, Basis.constr_basis, truncMk_X_pow, smul_zero]))
      (TruncAlg.ι K p M (b i)) = truncMk K κ p (MvPolynomial.X i) := fun i ↦ by rw [TruncAlg.lift_ι, Basis.constr_basis]
  funext β; change truncPolyEquivFun K κ p ((TruncAlg.lift _ _) (∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1)) β = _
  rw [map_prod]; simp_rw [map_pow, hι, truncPolyEquivFun_prod_X, Pi.single_apply]

noncomputable def truncSymMonEquiv (p a : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M] (b : Basis κ K M) :
    TruncSym K p M a ≃ₗ[K] (MonIdxTrunc κ p a → K) :=
  letI : FiniteDimensional K M := Module.Finite.of_basis b
  let invF : (MonIdxTrunc κ p a → K) →ₗ[K] TruncSym K p M a := (Pi.basisFun K _).constr K fun α ↦
    ⟨∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1, by
      have h := TruncSym.prod_mem (p := p) Finset.univ (fun i ↦ TruncAlg.ι K p M (b i) ^ (α.1 i).1) (fun i ↦ (α.1 i).1)
        fun i _ ↦ by simpa using TruncSym.pow_mem (TruncSym.ι_mem (b i)) (α.1 i).1
      rwa [α.2] at h⟩
  let toF : TruncSym K p M a →ₗ[K] (MonIdxTrunc κ p a → K) :=
    { toFun := fun x α ↦ truncAlgCoordEquiv (K := K) p b x.1 α.1, map_add' := fun _ _ ↦ funext fun _ ↦ by simp, map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hcomp : toF.comp invF = LinearMap.id := (Pi.basisFun K _).ext fun α ↦ funext fun β ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invF, Basis.constr_basis, toF, LinearMap.coe_mk, AddHom.coe_mk, truncAlgCoordEquiv_prod_ι, Pi.basisFun_apply, Pi.single_apply]
    by_cases h : β = α <;> simp [h, Subtype.ext_iff]
  have hinj : Function.Injective invF := Function.LeftInverse.injective fun v ↦ LinearMap.congr_fun hcomp v
  have hdim : finrank K (MonIdxTrunc κ p a → K) = finrank K (TruncSym K p M a) := by rw [Module.finrank_fintype_fun_eq_card, finrank_truncSym_eq p a b]
  (LinearEquiv.ofBijective invF ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩).symm

@[simp] theorem truncSymMonEquiv_symm_single (p a : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M] (b : Basis κ K M) (α : MonIdxTrunc κ p a) :
    ((truncSymMonEquiv (K := K) p a b).symm (Pi.single α 1) : TruncAlg K p M) = ∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1 := by
  rw [← Pi.basisFun_apply]; change ((Pi.basisFun K (MonIdxTrunc κ p a)).constr K _ (Pi.basisFun K _ α) : TruncAlg K p M) = _; rw [Basis.constr_basis]

theorem truncSymMonEquiv_apply (p a : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M] (b : Basis κ K M) (x : TruncSym K p M a) (α : MonIdxTrunc κ p a) :
    truncSymMonEquiv (K := K) p a b x α = truncAlgCoordEquiv (K := K) p b x.1 α.1 := by
  have hv : x = ∑ β : MonIdxTrunc κ p a, truncSymMonEquiv (K := K) p a b x β • (truncSymMonEquiv (K := K) p a b).symm (Pi.single β 1) :=
    (truncSymMonEquiv (K := K) p a b).injective <| funext fun γ ↦ by
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single γ (fun β _ h ↦ by simp [Pi.single_eq_of_ne (Ne.symm h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  conv_rhs => rw [hv]
  rw [AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_apply, Finset.sum_eq_single α
    (fun β _ h ↦ by rw [SetLike.val_smul, map_smul, Pi.smul_apply, truncSymMonEquiv_symm_single, truncAlgCoordEquiv_prod_ι, Pi.single_eq_of_ne (fun h' ↦ h (Subtype.ext h'.symm)), smul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), SetLike.val_smul, map_smul, Pi.smul_apply, truncSymMonEquiv_symm_single, truncAlgCoordEquiv_prod_ι, Pi.single_eq_same, smul_eq_mul, mul_one]

noncomputable def truncSymZeroEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M] : TruncSym K p M 0 ≃ₗ[K] K :=
  let b := Module.finBasis K M
  let α0 : MonIdxTrunc (Fin (finrank K M)) p 0 := ⟨fun _ ↦ ⟨0, (Fact.out : p.Prime).pos⟩, by simp⟩
  have hdim : finrank K K = finrank K (TruncSym K p M 0) := by
    rw [Module.finrank_self, finrank_truncSym_eq p 0 b, Fintype.card_eq_one_iff.mpr ⟨α0, fun α ↦ Subtype.ext <| funext fun i ↦ Fin.ext (Finset.sum_eq_zero_iff.mp α.2 i (Finset.mem_univ i))⟩]
  let invF : K →ₗ[K] TruncSym K p M 0 := LinearMap.toSpanSingleton K _ ⟨1, TruncSym.one_mem⟩
  have hinj : Function.Injective invF := (injective_iff_map_eq_zero invF).mpr fun c hc ↦ by
    have h1 : truncAlgCoordEquiv (K := K) p b (1 : TruncAlg K p M) α0.1 = 1 := by
      rw [show (1 : TruncAlg K p M) = ∏ i : Fin (finrank K M), TruncAlg.ι K p M (b i) ^ (α0.1 i).1 by simp [α0], truncAlgCoordEquiv_prod_ι, Pi.single_eq_same]
    simpa [invF, h1] using congrArg (fun u : TruncSym K p M 0 ↦ truncAlgCoordEquiv (K := K) p b u.1 α0.1) hc
  (LinearEquiv.ofBijective invF ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩).symm

theorem truncSymZeroEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (f : M →ₗ[K] N) (x : TruncSym K p M 0) : truncSymZeroEquiv p N (truncSymHom (K := K) p 0 f x) = truncSymZeroEquiv p M x := by
  set c := truncSymZeroEquiv p M x
  have hx : x = c • (⟨1, TruncSym.one_mem⟩ : TruncSym K p M 0) := ((truncSymZeroEquiv p M).symm_apply_apply x).symm
  rw [hx, map_smul, show truncSymHom (K := K) p 0 f ⟨1, TruncSym.one_mem⟩ = ⟨1, TruncSym.one_mem⟩ from Subtype.ext (map_one _)]
  exact (truncSymZeroEquiv p N).apply_symm_apply c

noncomputable def truncSymOneEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M] : M ≃ₗ[K] TruncSym K p M 1 :=
  have hp : p.Prime := Fact.out
  let b := Module.finBasis K M; let toF : M →ₗ[K] TruncSym K p M 1 := (TruncAlg.ι K p M).codRestrict _ TruncSym.ι_mem
  let idx (i : Fin (finrank K M)) : Fin (finrank K M) → Fin p := fun j ↦ if j = i then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩
  have hbi : ∀ i, truncAlgCoordEquiv (K := K) p b (TruncAlg.ι K p M (b i)) = Pi.single (idx i) 1 := fun i ↦ by
    rw [show TruncAlg.ι K p M (b i) = ∏ j : Fin (finrank K M), TruncAlg.ι K p M (b j) ^ (idx i j).1 by
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [idx, hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [idx], truncAlgCoordEquiv_prod_ι]
  have hinj : Function.Injective toF := (injective_iff_map_eq_zero toF).mpr fun v hv ↦ by
    rw [← b.sum_repr v]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 := congrFun (congrArg (fun z : TruncSym K p M 1 ↦ truncAlgCoordEquiv (K := K) p b z.1) hv) (idx i)
    have hι : (toF v).1 = ∑ j, b.repr v j • TruncAlg.ι K p M (b j) := by conv_lhs => rw [← b.sum_repr v]; simp [toF, map_sum, map_smul]
    rw [hι, map_sum, Finset.sum_apply] at h0
    simp only [map_smul, Pi.smul_apply, hbi, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ZeroMemClass.coe_zero, map_zero, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [fun h ↦ hji (by have := congrArg Fin.val (congrFun h j); simp [idx, hji] at this)]) (fun h ↦ absurd (Finset.mem_univ _) h), if_pos rfl] at h0
    rw [h0, zero_smul]
  LinearEquiv.ofBijective toF ⟨hinj, fun ⟨x, hx⟩ ↦ by rw [TruncSym, pow_one] at hx; obtain ⟨v, rfl⟩ := hx; exact ⟨v, rfl⟩⟩

@[simp] theorem truncSymOneEquiv_coe (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (v : M) : (truncSymOneEquiv (K := K) p M v : TruncAlg K p M) = TruncAlg.ι K p M v := rfl
theorem truncSymOneEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (f : M →ₗ[K] N) (v : M) : truncSymHom (K := K) p 1 f (truncSymOneEquiv (K := K) p M v) = truncSymOneEquiv (K := K) p N (f v) :=
  Subtype.ext (by rw [truncSymHom_coe, truncSymOneEquiv_coe, truncSymOneEquiv_coe, TruncAlg.map_ι])

noncomputable def truncSymProdLinearEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    (M N : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N] (n : ℕ) :
    (∀ i : Fin (n + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) ≃ₗ[K] TruncSym K p (M × N) n :=
  let piece (k : ℕ) (i : Fin (k + 1)) : (TruncSym K p M i.1 ⊗[K] TruncSym K p N (k - i.1)) →ₗ[K] TruncSym K p (M × N) k :=
    TensorProduct.lift (LinearMap.mk₂ K (fun x y ↦ ⟨TruncAlg.map (p := p) (LinearMap.inl K M N) x.1 * TruncAlg.map (p := p) (LinearMap.inr K M N) y.1, by
      have hm := TruncSym.mul_mem (TruncSym.map_mem (LinearMap.inl K M N) x.2) (TruncSym.map_mem (LinearMap.inr K M N) y.2)
      rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)] at hm⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp [add_mul])) (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp [mul_add])) (fun _ _ _ ↦ Subtype.ext (by simp)))
  let toF (k : ℕ) : (∀ i : Fin (k + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (k - i.1)) →ₗ[K] TruncSym K p (M × N) k := ∑ i : Fin (k + 1), (piece k i).comp (LinearMap.proj i)
  have hpm : ∀ k (i : Fin (k + 1)) z, piece k i z ∈ LinearMap.range (toF k) := fun k i z ↦
    ⟨Pi.single i z, Subtype.ext <| by simp only [toF, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum]; rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩
  have hsurj : ∀ k (x : TruncAlg K p (M × N)) (hx : x ∈ TruncSym K p (M × N) k), (⟨x, hx⟩ : TruncSym K p (M × N) k) ∈ LinearMap.range (toF k) := fun k x hx ↦ by
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => convert hpm 0 0 (⟨algebraMap K _ r, by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r TruncSym.one_mem⟩ ⊗ₜ[K] ⟨1, TruncSym.one_mem⟩) using 1; exact Subtype.ext (by simp [piece, AlgHom.commutes])
    | add _ _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    | mem_mul _ hu k y _ ih =>
      obtain ⟨⟨m, n'⟩, rfl⟩ := hu; obtain ⟨g, hg⟩ := ih
      have hsp : TruncAlg.ι K p (M × N) (m, n') = TruncAlg.map (p := p) (LinearMap.inl K M N) (TruncAlg.ι K p M m) + TruncAlg.map (p := p) (LinearMap.inr K M N) (TruncAlg.ι K p N n') := by rw [TruncAlg.map_ι, TruncAlg.map_ι, ← map_add]; rfl
      have hterm : ∀ i : Fin (k + 1), ∀ z, (⟨TruncAlg.ι K p (M × N) (m, n') * (piece k i z).1, by simpa [Nat.succ_eq_add_one, add_comm] using TruncSym.mul_mem (TruncSym.ι_mem (m, n')) (piece k i z).2⟩ : TruncSym K p (M × N) (k + 1)) ∈ LinearMap.range (toF (k + 1)) := fun i z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          let i₁ : Fin (k + 2) := ⟨i.1 + 1, by omega⟩; let i₂ : Fin (k + 2) := ⟨i.1, by omega⟩
          convert Submodule.add_mem _ (hpm (k + 1) i₁ (⟨TruncAlg.ι K p M m * a.1, by simpa [i₁, add_comm] using TruncSym.mul_mem (TruncSym.ι_mem m) a.2⟩ ⊗ₜ[K] ⟨b.1, by convert b.2 using 2; dsimp [i₁]; omega⟩))
            (hpm (k + 1) i₂ (a ⊗ₜ[K] ⟨TruncAlg.ι K p N n' * b.1, by have := TruncSym.mul_mem (TruncSym.ι_mem n') b.2; convert this using 2; dsimp [i₂]; omega⟩)) using 1
          apply Subtype.ext; change TruncAlg.ι K p (M × N) (m, n') * (TruncAlg.map (p := p) (LinearMap.inl K M N) a.1 * TruncAlg.map (p := p) (LinearMap.inr K M N) b.1) = _
          rw [hsp, add_mul]; simp only [piece, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Submodule.coe_add, map_mul]; ring
        | add u v hu hv => convert Submodule.add_mem _ hu hv using 1; apply Subtype.ext; change _ * ((piece k i u).1 + (piece k i v).1) = _; rw [mul_add]; rfl
      convert Submodule.sum_mem (LinearMap.range (toF (k + 1))) fun i (_ : i ∈ Finset.univ) ↦ hterm i (g i) using 1
      apply Subtype.ext; rw [← hg]; simp only [toF, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum, Finset.mul_sum]
  LinearEquiv.ofBijective (toF n) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (truncSymProdEquiv (K := K) p M N n).finrank_eq).mpr fun z ↦ hsurj n z.1 z.2, fun z ↦ hsurj n z.1 z.2⟩

theorem truncSymProdLinearEquiv_single (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (n : ℕ) (i : Fin (n + 1)) (u : TruncSym K p M i.1) (v : TruncSym K p N (n - i.1)) :
    (truncSymProdLinearEquiv (K := K) p M N n (LinearMap.single K _ i (u ⊗ₜ[K] v)) : TruncAlg K p (M × N)) =
      TruncAlg.map (p := p) (LinearMap.inl K M N) u.1 * TruncAlg.map (p := p) (LinearMap.inr K M N) v.1 := by
  dsimp only [truncSymProdLinearEquiv]; rw [LinearEquiv.ofBijective_apply, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

/-- Graded exponential algebra structure `ExpAlgData` on truncated symmetric algebras `TruncAlg K p M`. -/
@[expose] noncomputable def truncSymExpAlgData (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ExpAlgData K (fun M _ _ ↦ TruncAlg K p M) where
  algMap f := TruncAlg.map (p := p) f; algMap_id _ _ _ := TruncAlg.map_id; algMap_comp g f := TruncAlg.map_comp g f
  deg M _ _ n := TruncSym K p M n; finiteDimensional_deg _ _ _ _ _ := inferInstance
  one_mem_deg_zero _ _ _ := TruncSym.one_mem; mul_mem_deg hx hy := TruncSym.mul_mem hx hy
  algMap_mem_deg := fun {_ _ _ _ _ _} f {_ _} hx ↦ TruncSym.map_mem f hx
  algMap_zero_of_pos := fun {_ _ _ _ _} hz hd ↦ by
    induction hz using Submodule.pow_induction_on_left' with
    | algebraMap _ => exfalso; omega
    | add _ _ _ _ _ ih1 ih2 => rw [map_add, ih1 hd, ih2 hd, add_zero]
    | mem_mul _ hm _ _ _ _ => obtain ⟨w, rfl⟩ := hm; rw [map_mul, TruncAlg.map_ι, LinearMap.zero_apply, map_zero, zero_mul]
  degZeroEquiv M _ _ _ := truncSymZeroEquiv p M; degZeroEquiv_symm_apply _ _ _ _ _ := rfl
  prodEquiv M N _ _ _ _ _ _ n := truncSymProdLinearEquiv p M N n
  prodEquiv_single n i u v := truncSymProdLinearEquiv_single p n i u v

private lemma truncSymExpAlgData_hom_eq {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (n : ℕ) (f : M →ₗ[K] N) :
    (truncSymExpAlgData K p).hom n f = truncSymHom (K := K) p n f :=
  LinearMap.ext fun x ↦ Subtype.ext (by rw [ExpAlgData.hom_coe, truncSymHom_coe]; rfl)

/-- `HasLayerParity` on truncated symmetric powers of a direct sum `M × N` sharing a slope `σ`. -/
theorem hasLayerParity_truncSym_prodMap {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN) (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) (σ : ZMod 2) (n : ℕ)
    (hTM : ∀ a ≤ n, HasLayerParity p (truncSymMap (K := K) p a (1 + DM) - 1) (truncSymMap (K := K) p a xM) (commute_truncSymMap_diff hM a) ((a : ZMod 2) * σ + 1))
    (hTN : ∀ b ≤ n, HasLayerParity p (truncSymMap (K := K) p b (1 + DN) - 1) (truncSymMap (K := K) p b xN) (commute_truncSymMap_diff hN b) ((b : ZMod 2) * σ + 1)) :
    HasLayerParity p (truncSymMap (K := K) p n (1 + LinearMap.prodMap DM DN) - 1) (truncSymMap (K := K) p n (LinearMap.prodMap xM xN))
      (commute_truncSymMap_diff (commute_prodMap hM hN) n) ((n : ZMod 2) * σ + 1) :=
  hasLayerParity_expProd p hp_odd σ n (fun a _ ↦ truncSymMap_one_add_sub_one_pow_prime p hDM a) (fun b _ ↦ truncSymMap_one_add_sub_one_pow_prime p hDN b)
    (fun a ↦ commute_truncSymMap_diff hM a) (fun b ↦ commute_truncSymMap_diff hN b) (commute_truncSymMap_diff (commute_prodMap hM hN) n)
    (fun a _ ↦ isUnipotent_truncSymMap p hxM a) (fun b _ ↦ isUnipotent_truncSymMap p hxN b) (truncSymProdEquiv (K := K) p M N n)
    (fun z ↦ by
      rw [LinearMap.sub_apply, Module.End.one_apply, show (1 + LinearMap.prodMap DM DN : Module.End K (M × N)) = LinearMap.prodMap (1 + DM) (1 + DN) from LinearMap.ext fun ⟨_, _⟩ ↦ by simp,
        truncSymProdEquiv_naturality, ← map_sub]; congr 1; funext i; simp [LinearMap.piMap, tensorDiff])
    (fun z ↦ (truncSymProdEquiv_naturality (K := K) p xM xN n z).symm) hTM hTN

end TruncSymAPI

/-! ### 2. Exact `c = 1` and `c = p` Layer Formulas for `TruncSym` (All Primes `p`) -/

section TruncSymBaseLayers

variable {K : Type*} [Field K]

theorem hasLayerParity_truncSym_tensor_one {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (w a : ℕ) (hP : HasParity p (truncSymMap (K := K) p a (jordanBlock K w)) ((a * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity p (truncSymMap (K := K) p a (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1)
      (truncSymMap (K := K) p a (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock w 1) a) ((a : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  have hEq : ∀ {M : Type u} [AddCommGroup M] [Module K M] (f : Module.End K M), (truncSymExpAlgData K p).hom a f = truncSymMap (K := K) p a f := fun f ↦ truncSymExpAlgData_hom_eq p a f
  simpa only [hEq] using (truncSymExpAlgData K p).hasLayerParity_tensor_one p w a (by simpa only [hEq] using hP)

private lemma truncSymMonEquiv_permOp_cycShift (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero p]
    (w a : ℕ) (z : TruncSym K p (Fin w × ZMod p → K) a) :
    truncSymMonEquiv (K := K) p a (Pi.basisFun K (Fin w × ZMod p)) (truncSymMap (K := K) p a (permOp K (cycShiftPerm w p)) z) =
      permOp K (monIdxPermOn p a (cycShiftPerm w p)) (truncSymMonEquiv (K := K) p a (Pi.basisFun K (Fin w × ZMod p)) z) := by
  classical; let X := Fin w × ZMod p; let σ := cycShiftPerm w p; let bX := Pi.basisFun K X; let eC := truncSymMonEquiv (K := K) p a bX
  have h1 : ∀ α : MonIdxTrunc X p a, eC (truncSymMap (K := K) p a (permOp K σ) (eC.symm (Pi.single α 1))) = permOp K (monIdxPermOn p a σ) (Pi.single α 1) := fun α ↦ by
    rw [permOp_single]; apply eC.symm.injective; rw [LinearEquiv.symm_apply_apply]; apply Subtype.ext
    rw [truncSymMap_coe, truncSymMonEquiv_symm_single, truncSymMonEquiv_symm_single, map_prod]
    change (∏ x : X, TruncAlg.map (p := p) (permOp K σ) (TruncAlg.ι K p (X → K) (bX x) ^ (α.1 x).1)) = ∏ x : X, TruncAlg.ι K p (X → K) (bX x) ^ (α.1 (σ.symm x)).1
    rw [← Equiv.prod_comp σ (fun x ↦ TruncAlg.ι K p (X → K) (bX x) ^ (α.1 (σ.symm x)).1)]
    exact Finset.prod_congr rfl fun x _ ↦ by rw [map_pow, TruncAlg.map_ι, Equiv.symm_apply_apply, show permOp K σ (bX x) = bX (σ x) by simpa [bX] using permOp_single (K := K) σ x 1]
  have hz : z = ∑ α : MonIdxTrunc X p a, eC z α • eC.symm (Pi.single α 1) := eC.injective <| funext fun β ↦ by
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single β (fun α _ h ↦ by simp [Pi.single_eq_of_ne (Ne.symm h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  change eC (truncSymMap (K := K) p a (permOp K σ) z) = permOp K (monIdxPermOn p a σ) (eC z)
  conv_lhs => rw [hz, map_sum, map_sum]
  conv_rhs => rw [hz, map_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, map_smul, map_smul, map_smul, LinearEquiv.apply_symm_apply, h1 α]

private lemma normGen_delta_mem_range_P_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero p]
    (w : ℕ) (i : Fin w) (hi0 : 0 < i.1)
    (hP_xN : Commute (permOp K (cycShiftPerm w p) - 1) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))) :
    TruncAlg.map (p := p) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))) (normGen K p w i) -
      (normGen K p w i + normGen K p w ⟨i.1 - 1, by omega⟩) ∈
      LinearMap.range ((TruncAlg.map (p := p) (permOp K (cycShiftPerm w p))).toLinearMap - 1) := by
  classical; have hp : p.Prime := Fact.out; let X := Fin w × ZMod p; let σ := cycShiftPerm w p
  let P_lin : Module.End K (X → K) := permOp K σ; let xN : Module.End K (X → K) := prodFunOp (jordanBlock K w) 1
  let P_alg := TruncAlg.map (p := p) P_lin; let xN_alg := TruncAlg.map (p := p) xN
  have hPx : ∀ z, xN_alg (P_alg z) = P_alg (xN_alg z) := fun z ↦ by
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2
    exact LinearMap.ext fun v ↦ sub_left_inj.mp (by simpa [Module.End.mul_apply, map_sub] using (LinearMap.congr_fun hP_xN.eq v).symm)
  let bX := Pi.basisFun K X; let eC := truncSymMonEquiv (K := K) p p bX
  let δ : TruncSym K p (X → K) p := ⟨xN_alg (normGen K p w i) - (normGen K p w i + normGen K p w ⟨i.1 - 1, by omega⟩),
    Submodule.sub_mem _ (TruncSym.map_mem xN (normGen_mem p w i)) (Submodule.add_mem _ (normGen_mem p w i) (normGen_mem p w ⟨i.1 - 1, by omega⟩))⟩
  have hδ_ker : (truncSymMap (K := K) p p P_lin - 1) δ = 0 := Subtype.ext <| by
    change P_alg δ.1 - δ.1 = 0; simp only [δ, map_sub, map_add, ← hPx, normGen_P_fix, sub_self]
  have hδ_nonfix : ∀ α : MonIdxTrunc X p p, monIdxPermOn p p σ α = α → eC δ α = 0 := fun α hα ↦ by
    have hprod : xN_alg (normGen K p w i) = ∑ S ∈ (Finset.univ : Finset (ZMod p)).powerset,
        (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) * (∏ t ∈ Finset.univ \ S, TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1)) := by
      simp only [xN_alg, normGen, map_prod, TruncAlg.map_ι, xN, xN_single_apply, hi0, ↓reduceDIte, map_add]; exact Finset.prod_add _ _ Finset.univ
    have hδ_exp : δ.1 = ∑ S ∈ ((Finset.univ : Finset (ZMod p)).powerset.erase Finset.univ).erase ∅,
        (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) * (∏ t ∈ Finset.univ \ S, TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1)) := by
      have h1 := Finset.add_sum_erase _ (fun S ↦ (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) * (∏ t ∈ Finset.univ \ S, TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1))) (Finset.mem_powerset_self (Finset.univ : Finset (ZMod p)))
      have h2 := Finset.add_sum_erase _ (fun S ↦ (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) * (∏ t ∈ Finset.univ \ S, TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1))) (Finset.mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty.symm, Finset.empty_mem_powerset _⟩)
      change xN_alg (normGen K p w i) - (normGen K p w i + normGen K p w ⟨i.1 - 1, by omega⟩) = _
      rw [hprod, ← h1, ← h2]; simp only [normGen, Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.sdiff_empty, one_mul]; abel
    rw [truncSymMonEquiv_apply, hδ_exp, map_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hSneE : S ≠ ∅ := (Finset.mem_erase.mp hS).1; have hSneU : S ≠ Finset.univ := (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
    have hne_i : (⟨i.1 - 1, by omega⟩ : Fin w) ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    let βS : X → Fin p := fun x ↦ if x.1 = i ∧ x.2 ∈ S then ⟨1, hp.one_lt⟩ else if x.1 = ⟨i.1 - 1, by omega⟩ ∧ x.2 ∉ S then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩
    have hteq : (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) * (∏ t ∈ Finset.univ \ S, TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1)) =
        ∏ x : X, TruncAlg.ι K p (X → K) (bX x) ^ (βS x).1 := by
      rw [Fintype.prod_prod_type]; let fR (j : Fin w) := ∏ t : ZMod p, TruncAlg.ι K p (X → K) (bX (j, t)) ^ (βS (j, t)).1
      change _ = ∏ j : Fin w, fR j
      rw [← Finset.mul_prod_erase Finset.univ fR (Finset.mem_univ i), ← Finset.mul_prod_erase (Finset.univ.erase i) fR (Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ _⟩),
        Finset.prod_eq_one fun j hj ↦ Finset.prod_eq_one fun t _ ↦ by simp [βS, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1], mul_one]
      congr 1
      · dsimp only [fR]; rw [← Finset.prod_subset (Finset.subset_univ S) (fun t _ ht ↦ by simp [βS, ht, hne_i.symm])]; exact Finset.prod_congr rfl fun t ht ↦ by simp [βS, bX, ht]
      · dsimp only [fR]; rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ \ S)) (fun t _ ht ↦ by have htS : t ∈ S := by by_contra h; exact ht (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, h⟩); simp [βS, htS, hne_i])]
        exact Finset.prod_congr rfl fun t ht ↦ by simp [βS, bX, (Finset.mem_sdiff.mp ht).2, hne_i]
    rw [hteq, truncAlgCoordEquiv_prod_ι]; refine Pi.single_eq_of_ne (fun h ↦ ?_) 1
    obtain ⟨t₁, ht₁⟩ := Finset.nonempty_iff_ne_empty.mpr hSneE
    obtain ⟨t₂, ht₂⟩ : (Finset.univ \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
      hSneU (Finset.eq_univ_iff_forall.mpr fun t ↦ by by_contra hnt; exact Finset.notMem_empty t (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnt⟩))
    have heq := ((monTruncShiftPerm_fix_iff p w p α).mp hα i t₁).trans ((monTruncShiftPerm_fix_iff p w p α).mp hα i t₂).symm
    rw [congrFun h (i, t₁), congrFun h (i, t₂)] at heq; have := congrArg Fin.val heq; simp [βS, ht₁, (Finset.mem_sdiff.mp ht₂).2, hne_i.symm] at this
  haveI : Subsingleton (BottomLayer (permOp K (nonFixPerm w p p) - 1) 1) :=
    Module.finrank_zero_iff.mp (by rw [finrank_bottomLayer_eq_blockCount _ le_rfl, nonFixPerm_free p w p 1 hp.ne_one.symm])
  let vNF : {α : MonIdxTrunc X p p // monIdxPermOn p p σ α ≠ α} → K := fun u ↦ eC δ u.1
  have hvNF_ker : (permOp K (nonFixPerm w p p) - 1) vNF = 0 := by
    have h0 := congrArg eC hδ_ker; rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, truncSymMonEquiv_permOp_cycShift, map_zero] at h0; exact funext fun u ↦ congrFun h0 u.1
  have hv0 : (Submodule.Quotient.mk ⟨vNF, mem_layerNum_one hvNF_ker⟩ : BottomLayer (permOp K (nonFixPerm w p p) - 1) 1) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hv0; rcases hv0.2 with ⟨wNF, hwNF⟩; rw [pow_one] at hwNF
  let wF : MonIdxTrunc X p p → K := fun α ↦ if h : monIdxPermOn p p σ α = α then 0 else wNF ⟨α, h⟩
  refine ⟨(eC.symm wF).1, congrArg Subtype.val (eC.injective ?_)⟩
  rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, truncSymMonEquiv_permOp_cycShift, LinearEquiv.apply_symm_apply]
  funext α; by_cases hα : monIdxPermOn p p σ α = α
  · rw [hδ_nonfix α hα]; change wF ((monIdxPermOn p p σ).symm α) - wF α = 0
    rw [show (monIdxPermOn p p σ).symm α = α from (Equiv.symm_apply_eq _).mpr hα.symm, sub_self]
  · change wF ((monIdxPermOn p p σ).symm α) - wF α = eC δ α
    have hne' : monIdxPermOn p p σ ((monIdxPermOn p p σ).symm α) ≠ (monIdxPermOn p p σ).symm α := fun h ↦ hα (by simpa using congrArg (monIdxPermOn p p σ) h)
    simp only [wF, hne', hα, ↓reduceDIte]; exact congrFun hwNF ⟨α, hα⟩

private lemma bottomLayerHom_truncSym_subtype_injective (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) (a c : ℕ) :
    Function.Injective (bottomLayerHom (truncSymMap (K := K) p a f - 1) ((TruncAlg.map (p := p) f).toLinearMap - 1)
      (TruncSym K p M a).subtype (fun x ↦ by simp only [Submodule.coe_subtype, LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub, truncSymMap_coe, AlgHom.toLinearMap_apply]) c) := by
  have hpm : ∀ z : TruncAlg K p M, truncDegProj (K := K) p a (TruncAlg.map (p := p) f z) = truncSymMap (K := K) p a f (truncDegProj (K := K) p a z) := fun z ↦ by
    obtain ⟨s, g, hm, rfl⟩ := truncAlg_exists_homog_sum p z; rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; let x : TruncSym K p M i := ⟨g i, hm i hi⟩
    change truncDegProj (K := K) p a (TruncAlg.map (p := p) f x.1) = truncSymMap (K := K) p a f (truncDegProj (K := K) p a x.1)
    by_cases hia : i = a
    · subst hia; rw [truncDegProj_subtype, show TruncAlg.map (p := p) f x.1 = (truncSymMap (K := K) p i f x).1 from rfl, truncDegProj_subtype]
    · rw [truncDegProj_of_ne p hia, map_zero, show TruncAlg.map (p := p) f x.1 = (truncSymMap (K := K) p i f x).1 from rfl, truncDegProj_of_ne p hia]
  have hpc : ∀ u : TruncAlg K p M, truncDegProj (K := K) p a (((TruncAlg.map (p := p) f).toLinearMap - 1) u) = (truncSymMap (K := K) p a f - 1) (truncDegProj (K := K) p a u) :=
    fun u ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, AlgHom.toLinearMap_apply, hpm]
  exact Function.LeftInverse.injective (g := bottomLayerHom _ _ (truncDegProj (K := K) p a) hpc c) fun u ↦ by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨x, rfl⟩; rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (truncDegProj_subtype p a x.1))

private lemma normGen_Phi_equiv (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero p] (w : ℕ)
    (hcomm_N : Commute (permOp K (cycShiftPerm w p) - 1) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))) :
    let X := Fin w × ZMod p; let P_alg := TruncAlg.map (p := p) (permOp K (cycShiftPerm w p))
    let xN_alg := TruncAlg.map (p := p) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))
    ∃ (Φ_raw : TruncAlg K p (Fin w → K) →ₐ[K] TruncAlg K p (X → K)) (hP : ∀ z, P_alg (Φ_raw z) = Φ_raw z),
      (∀ i, Φ_raw (TruncAlg.ι K p (Fin w → K) (Pi.basisFun K (Fin w) i)) = normGen K p w i) ∧
      (∀ {k : ℕ} {z : TruncAlg K p (Fin w → K)}, z ∈ TruncSym K p (Fin w → K) k → Φ_raw z ∈ TruncSym K p (X → K) (p * k)) ∧
      (∀ z, (Submodule.Quotient.mk ⟨xN_alg (Φ_raw z), mem_layerNum_one (by
          have hPx : ∀ u, xN_alg (P_alg u) = P_alg (xN_alg u) := fun u ↦ by
            rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2
            exact LinearMap.ext fun v ↦ sub_left_inj.mp (by simpa [Module.End.mul_apply, map_sub] using (LinearMap.congr_fun hcomm_N.eq v).symm)
          rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, ← hPx, hP z, sub_self])⟩ : BottomLayer (P_alg.toLinearMap - 1) 1) =
        Submodule.Quotient.mk ⟨Φ_raw (TruncAlg.map (p := p) (jordanBlock K w) z), mem_layerNum_one (by rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, hP, sub_self])⟩) := by
  classical; let X := Fin w × ZMod p; let P_alg := TruncAlg.map (p := p) (permOp K (cycShiftPerm w p))
  let xN_alg := TruncAlg.map (p := p) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))
  have hPx : ∀ z, xN_alg (P_alg z) = P_alg (xN_alg z) := fun z ↦ by
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2
    exact LinearMap.ext fun v ↦ sub_left_inj.mp (by simpa [Module.End.mul_apply, map_sub] using (LinearMap.congr_fun hcomm_N.eq v).symm)
  let Φ_raw : TruncAlg K p (Fin w → K) →ₐ[K] TruncAlg K p (X → K) :=
    TruncAlg.lift ((Pi.basisFun K (Fin w)).constr K (normGen K p w)) fun v ↦ by
      rw [show v = ∑ i : Fin w, v i • Pi.basisFun K (Fin w) i from funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum, sum_pow_prime_of_charP (K := K) p]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, smul_pow, Basis.constr_basis, normGen_pow_p, smul_zero]
  have hP : ∀ z, P_alg (Φ_raw z) = Φ_raw z := AlgHom.congr_fun <| TruncAlg.algHom_ext fun v ↦ by
    rw [show v = ∑ i : Fin w, v i • Pi.basisFun K (Fin w) i from funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [AlgHom.comp_apply, map_smul, Φ_raw, TruncAlg.lift_ι, Basis.constr_basis, normGen_P_fix]
  let Φ_F1 : TruncAlg K p (Fin w → K) →ₐ[K] F1Alg K P_alg :=
    { toFun := fun z ↦ F1Alg.ofFixed (Φ_raw z) (by rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, hP z, sub_self])
      map_one' := F1Alg.ext (congrArg _ (Subtype.ext (map_one Φ_raw)))
      map_mul' := fun x y ↦ by rw [F1Alg.ofFixed_mul_ofFixed]; exact F1Alg.ext (congrArg _ (Subtype.ext (map_mul Φ_raw x y)))
      map_zero' := F1Alg.ext (congrArg _ (Subtype.ext (map_zero Φ_raw)))
      map_add' := fun x y ↦ F1Alg.ext <| by rw [F1Alg.add_val, F1Alg.ofFixed_val, F1Alg.ofFixed_val, F1Alg.ofFixed_val, ← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (map_add Φ_raw x y))
      commutes' := fun r ↦ F1Alg.ext <| by
        rw [Algebra.algebraMap_eq_smul_one, F1Alg.smul_val, F1Alg.one_val, F1Alg.ofFixed_val, ← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext (by rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one])) }
  have hΦ_eq : ∀ z, F1Alg.map xN_alg hPx (Φ_F1 z) = Φ_F1 (TruncAlg.map (p := p) (jordanBlock K w) z) :=
    AlgHom.congr_fun <| TruncAlg.algHom_ext fun v ↦ by
      rw [show v = ∑ i : Fin w, v i • Pi.basisFun K (Fin w) i from funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, map_smul, map_smul]; congr 1
      have hΦi : ∀ j : Fin w, Φ_raw (TruncAlg.ι K p (Fin w → K) (Pi.single j 1)) = normGen K p w j := fun j ↦ by rw [← Pi.basisFun_apply]; simp [Φ_raw]
      simp only [AlgHom.comp_apply, TruncAlg.map_ι, Φ_F1, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, F1Alg.map_ofFixed, Pi.basisFun_apply, hΦi i]
      rw [jb_single_apply w i, map_add, map_add, hΦi i]; by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte, hΦi ⟨i.1 - 1, by omega⟩]; apply F1Alg.ext
        rw [← sub_eq_zero, F1Alg.ofFixed_val, F1Alg.ofFixed_val, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        refine ⟨LinearMap.mem_ker.mpr (by change P_alg _ - _ = 0; simp only [map_sub, map_add, ← hPx, normGen_P_fix, sub_self]), ?_⟩
        obtain ⟨u, hu⟩ := normGen_delta_mem_range_P_sub_one (K := K) p w i hi0 hcomm_N; exact ⟨u, by rw [pow_one]; exact hu⟩
      · simp only [hi0, ↓reduceDIte, add_zero, map_zero]; apply F1Alg.ext; refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        simp only [xN_alg, normGen, map_prod, TruncAlg.map_ι, xN_single_apply, hi0, ↓reduceDIte, add_zero]
  have hΦ_deg : ∀ {k : ℕ} {z : TruncAlg K p (Fin w → K)}, z ∈ TruncSym K p (Fin w → K) k → Φ_raw z ∈ TruncSym K p (X → K) (p * k) := fun hz ↦ by
    induction hz using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_zero]; exact Submodule.smul_mem _ r TruncSym.one_mem
    | add _ _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | mem_mul _ hm _ _ _ ih =>
      obtain ⟨v, rfl⟩ := hm; rw [map_mul, Nat.mul_succ, add_comm]
      refine TruncSym.mul_mem ?_ ih
      rw [show v = ∑ i : Fin w, v i • Pi.basisFun K (Fin w) i from funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum]
      exact Submodule.sum_mem _ fun i _ ↦ by rw [map_smul, map_smul]; exact Submodule.smul_mem _ (v i) (by simpa [Φ_raw] using normGen_mem p w i)
  exact ⟨Φ_raw, hP, fun i ↦ by simp [Φ_raw], hΦ_deg, fun z ↦ by
    have heq := congrArg F1Alg.val (hΦ_eq z); simp only [Φ_F1, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, F1Alg.map_ofFixed, F1Alg.ofFixed_val] at heq; exact heq⟩

private lemma blockCount_bottomLayer_truncSym_cycShift_one_mul (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero p]
    (w b d : ℕ)
    (hcomm_N : Commute (permOp K (cycShiftPerm w p) - 1) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))))
    (hcomm_N_a : Commute (truncSymMap (K := K) p (p * b) (permOp K (cycShiftPerm w p)) - 1)
      (truncSymMap (K := K) p (p * b) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))))
    (hbl_all : finrank K (BottomLayer (truncSymMap (K := K) p (p * b) (permOp K (cycShiftPerm w p)) - 1) 1) =
      Fintype.card {α : MonIdxTrunc (Fin w × ZMod p) p (p * b) // monIdxPermOn p (p * b) (cycShiftPerm w p) α = α}) :
    blockCount (bottomLayerMap (truncSymMap (K := K) p (p * b) (permOp K (cycShiftPerm w p)) - 1)
        (truncSymMap (K := K) p (p * b) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))) hcomm_N_a 1) d =
      blockCount (truncSymMap (K := K) p b (jordanBlock K w)) d := by
  classical; have hp : p.Prime := Fact.out; let bX := Pi.basisFun K (Fin w × ZMod p)
  let eC := truncSymMonEquiv (K := K) p (p * b) bX; let σ_a := monIdxPermOn p (p * b) (cycShiftPerm w p)
  obtain ⟨Φ_raw, hP, hΦ_gen, hΦ_deg, hΦ_layer⟩ := normGen_Phi_equiv (K := K) p w hcomm_N
  let ψ : TruncSym K p (Fin w → K) b →ₗ[K] BottomLayer (truncSymMap (K := K) p (p * b) (permOp K (cycShiftPerm w p)) - 1) 1 :=
    { toFun := fun z ↦ Submodule.Quotient.mk ⟨⟨Φ_raw z.1, hΦ_deg z.2⟩, mem_layerNum_one (Subtype.ext (sub_eq_zero.mpr (hP z.1)))⟩
      map_add' := fun x y ↦ by rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (Subtype.ext (map_add Φ_raw x.1 y.1)))
      map_smul' := fun r x ↦ by rw [← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (Subtype.ext (map_smul Φ_raw r x.1))) }
  have hψ_inj : Function.Injective ψ := by
    let eW := truncSymMonEquiv (K := K) p b (Pi.basisFun K (Fin w))
    refine (injective_iff_map_eq_zero ψ).mpr fun z hz ↦ ?_
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hz; rw [Submodule.Quotient.mk_eq_zero] at hz
    rcases hz.2 with ⟨y, hy⟩; rw [pow_one] at hy
    let liftIdx (β : MonIdxTrunc (Fin w) p b) : MonIdxTrunc (Fin w × ZMod p) p (p * b) :=
      ⟨fun x ↦ β.1 x.1, by rw [Fintype.sum_prod_type]; simp [Finset.sum_const, ZMod.card, ← Finset.mul_sum, β.2]⟩
    have hΦ_coord : ∀ β : MonIdxTrunc (Fin w) p b, eC ⟨Φ_raw (eW.symm (Pi.single β 1)).1, hΦ_deg (eW.symm (Pi.single β 1)).2⟩ = Pi.single (liftIdx β) 1 := fun β ↦
      eC.symm.injective <| Subtype.ext <| by
        rw [LinearEquiv.symm_apply_apply, truncSymMonEquiv_symm_single]; change Φ_raw (eW.symm (Pi.single β 1)).1 = _
        rw [truncSymMonEquiv_symm_single, map_prod, Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, hΦ_gen i, normGen, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun t _ ↦ by simp [bX, liftIdx]
    apply eW.injective; funext β
    have h0 : eC ((truncSymMap (K := K) p (p * b) (permOp K (cycShiftPerm w p)) - 1) y) (liftIdx β) = 0 := by
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, truncSymMonEquiv_permOp_cycShift]
      change eC y (σ_a.symm (liftIdx β)) - eC y (liftIdx β) = 0; rw [show σ_a.symm (liftIdx β) = liftIdx β from (Equiv.symm_apply_eq _).mpr (Subtype.ext rfl), sub_self]
    rw [hy] at h0
    have hz_exp : z = ∑ γ : MonIdxTrunc (Fin w) p b, eW z γ • eW.symm (Pi.single γ 1) := eW.injective <| funext fun γ ↦ by
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single γ (fun δ _ h ↦ by simp [Pi.single_eq_of_ne (Ne.symm h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hΦz : (⟨Φ_raw z.1, hΦ_deg z.2⟩ : TruncSym K p (Fin w × ZMod p → K) (p * b)) =
        ∑ γ : MonIdxTrunc (Fin w) p b, eW z γ • ⟨Φ_raw (eW.symm (Pi.single γ 1)).1, hΦ_deg (eW.symm (Pi.single γ 1)).2⟩ := Subtype.ext <| by conv_lhs => rw [hz_exp]; simp [map_sum, map_smul]
    rw [hΦz, map_sum, Finset.sum_apply, Finset.sum_eq_single β (fun γ _ h ↦ by rw [map_smul, Pi.smul_apply, hΦ_coord γ, Pi.single_eq_of_ne (fun h' ↦ h (Subtype.ext <| funext fun i ↦ (congrFun (congrArg Subtype.val h') (i, 0)).symm)), smul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h),
      map_smul, Pi.smul_apply, hΦ_coord β, Pi.single_eq_same, smul_eq_mul, mul_one] at h0; simpa using h0
  have hcard : Fintype.card {α : MonIdxTrunc (Fin w × ZMod p) p (p * b) // σ_a α = α} = Fintype.card (MonIdxTrunc (Fin w) p b) :=
    Fintype.card_congr
      { toFun := fun ⟨α, hα⟩ ↦ ⟨fun i ↦ α.1 (i, 0), by
          have hs := α.2; rw [Fintype.sum_prod_type] at hs
          simp_rw [fun i ↦ show ∑ t : ZMod p, (α.1 (i, t)).1 = p * (α.1 (i, 0)).1 by simp_rw [(monTruncShiftPerm_fix_iff p w (p * b) α).mp hα i, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul], ← Finset.mul_sum] at hs
          exact Nat.eq_of_mul_eq_mul_left hp.pos hs⟩
        invFun := fun β ↦ ⟨⟨fun x ↦ β.1 x.1, by rw [Fintype.sum_prod_type]; simp [Finset.sum_const, ZMod.card, ← Finset.mul_sum, β.2]⟩, Subtype.ext rfl⟩
        left_inv := fun ⟨α, hα⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun ⟨i, t⟩ ↦ ((monTruncShiftPerm_fix_iff p w (p * b) α).mp hα i t).symm
        right_inv := fun _ ↦ rfl }
  have hdim : finrank K (TruncSym K p (Fin w → K) b) = finrank K (BottomLayer (truncSymMap (K := K) p (p * b) (permOp K (cycShiftPerm w p)) - 1) 1) := by
    rw [hbl_all, hcard, finrank_truncSym_eq p b (Pi.basisFun K (Fin w))]
  let eψ := LinearEquiv.ofBijective ψ ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hψ_inj⟩
  exact (blockCount_conj _ _ eψ (fun z ↦ bottomLayerHom_truncSym_subtype_injective p (permOp K (cycShiftPerm w p)) (p * b) 1 <|
    (congrArg Submodule.Quotient.mk (Subtype.ext (by change Φ_raw (truncSymMap (K := K) p b (jordanBlock K w) z).1 = _; rw [truncSymMap_coe]))).trans
      ((hΦ_layer z.1).symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext (by change (truncSymMap (K := K) p (p * b) _ ⟨Φ_raw z.1, hΦ_deg z.2⟩).1 = _; rw [truncSymMap_coe]))).symm)) d).symm

/-- **Exact `c = p` `P`-layer formula for `TruncSym`** (all primes `p`, all `w`, all degrees `a`). -/
theorem blockCount_bottomLayer_truncSym_jordanBlock_prime (p : ℕ) [Fact p.Prime] [CharP K p] (w a : ℕ)
    (hcomm : Commute (LinearMap.lTensor (Fin w → K) (shift K p)) (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap (truncSymMap (K := K) p a (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
        (truncSymMap (K := K) p a (LinearMap.rTensor (Fin p → K) (jordanBlock K w))) (commute_truncSymMap_diff hcomm a) c') d =
      if c' = 1 ∧ p ∣ a then blockCount (truncSymMap (K := K) p (a / p) (jordanBlock K w)) d else 0 := by
  classical; have hp : p.Prime := Fact.out; haveI : NeZero p := ⟨hp.ne_zero⟩
  let X := Fin w × ZMod p; let σ := cycShiftPerm w p
  let P_lin : Module.End K (X → K) := permOp K σ; let xN : Module.End K (X → K) := prodFunOp (jordanBlock K w) 1
  have hP_eq : P_lin = prodFunOp (1 : Module.End K (Fin w → K)) (cycOp K p) := LinearMap.ext fun u ↦ funext fun ⟨i, t⟩ ↦ by
    simp only [P_lin, permOp_apply, prodFunOp_apply, Module.End.one_apply, cycOp_apply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hj)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (t - 1) (fun s _ hs ↦ by simp [Pi.single_eq_of_ne (Ne.symm hs)]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [σ, cycShiftPerm]
  let eSpace : ((Fin w → K) ⊗[K] (Fin p → K)) ≃ₗ[K] (X → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) (eCycPrime K p)).trans (prodFunEquivTensor K (Fin w) (ZMod p)).symm
  have heSpace_P : ∀ z, eSpace ((1 + LinearMap.lTensor (Fin w → K) (shift K p)) z) = P_lin (eSpace z) := fun z ↦
    (prodFunEquivTensor K (Fin w) (ZMod p)).injective <| by
      rw [hP_eq, prodFunEquivTensor_map]; simp only [eSpace, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.lTensor_tmul, map_add, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.map_tmul]; rw [← TensorProduct.tmul_add, ← map_add, ← eCycPrime_map]; simp [jordanBlock]
      | add _ _ hx hy => simp only [map_add, hx, hy]
  have heSpace_x : ∀ z, eSpace (LinearMap.rTensor (Fin p → K) (jordanBlock K w) z) = xN (eSpace z) := fun z ↦
    (prodFunEquivTensor K (Fin w) (ZMod p)).injective <| by
      rw [prodFunEquivTensor_map]; simp only [eSpace, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      induction z using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
  have hcomm_N : Commute (P_lin - 1) xN := LinearMap.ext fun u ↦ by
    have hP_sub : ∀ z, eSpace (LinearMap.lTensor (Fin w → K) (shift K p) z) = (P_lin - 1) (eSpace z) := fun z ↦
      eq_sub_of_add_eq' (by simpa [LinearMap.add_apply, Module.End.one_apply, map_add] using heSpace_P z)
    simp only [Module.End.mul_apply]; rw [← eSpace.apply_symm_apply u, ← hP_sub, ← heSpace_x, ← heSpace_x, ← hP_sub, LinearMap.congr_fun hcomm.eq (eSpace.symm u)]
  have hcomm_N_a : Commute (truncSymMap (K := K) p a P_lin - 1) (truncSymMap (K := K) p a xN) := by
    have h1 := commute_truncSymMap_diff (p := p) hcomm_N a; rwa [add_sub_cancel] at h1
  let eT := truncSymMapLinearEquiv (K := K) p a eSpace
  rw [blockCount_bottomLayerMap_conj (commute_truncSymMap_diff hcomm a) hcomm_N_a eT
    (fun z ↦ Subtype.ext <| by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub, truncSymMap_coe, eT, truncSymMapLinearEquiv_coe]; congr 1; rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2; exact LinearMap.ext heSpace_P)
    (fun z ↦ Subtype.ext <| by simp only [eT, truncSymMapLinearEquiv_coe, truncSymMap_coe]; rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2; exact LinearMap.ext heSpace_x) c' d]
  let eC := truncSymMonEquiv (K := K) p a (Pi.basisFun K X); let σ_a := monIdxPermOn p a σ
  let Fix := {α : MonIdxTrunc X p a // σ_a α = α}; let NonFix := {α : MonIdxTrunc X p a // σ_a α ≠ α}
  let eSplit : (MonIdxTrunc X p a → K) ≃ₗ[K] ((Fix → K) × (NonFix → K)) :=
    { toFun := fun f ↦ (fun α ↦ f α.1, fun α ↦ f α.1), invFun := fun fg α ↦ if h : σ_a α = α then fg.1 ⟨α, h⟩ else fg.2 ⟨α, h⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun f ↦ funext fun α ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun ⟨_, h⟩ ↦ by simp [h]) (funext fun ⟨_, h⟩ ↦ by simp [h]) }
  have hbl_all : finrank K (BottomLayer (truncSymMap (K := K) p a P_lin - 1) c') = if c' = 1 then Fintype.card Fix else 0 := by
    have heD : ∀ z, (eC.trans eSplit) ((truncSymMap (K := K) p a P_lin - 1) z) =
        LinearMap.prodMap (0 : Module.End K (Fix → K)) (permOp K (nonFixPerm w p a) - 1) ((eC.trans eSplit) z) := fun z ↦ by
      simp only [LinearEquiv.trans_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub, truncSymMonEquiv_permOp_cycShift]
      refine Prod.ext (funext fun ⟨α, hα⟩ ↦ ?_) (funext fun _ ↦ rfl)
      change eC z (σ_a.symm α) - eC z α = 0; rw [show σ_a.symm α = α from (Equiv.symm_apply_eq _).mpr hα.symm, sub_self]
    have hpf : finrank K (BottomLayer (LinearMap.prodMap (0 : Module.End K (Fix → K)) (permOp K (nonFixPerm w p a) - 1)) c') =
        finrank K (BottomLayer (0 : Module.End K (Fix → K)) c') + finrank K (BottomLayer (permOp K (nonFixPerm w p a) - 1) c') := by
      have h1 := finrank_bottomLayer_eq_blockCount (LinearMap.prodMap (1 : Module.End K (Fix → K)) (permOp K (nonFixPerm w p a))) hc1
      rw [show LinearMap.prodMap (1 : Module.End K (Fix → K)) (permOp K (nonFixPerm w p a)) - 1 = LinearMap.prodMap 0 (permOp K (nonFixPerm w p a) - 1) from LinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp] at h1
      rw [h1, blockCount_prodMap, ← finrank_bottomLayer_eq_blockCount _ hc1, ← finrank_bottomLayer_eq_blockCount _ hc1, sub_self]
    rw [(bottomLayerEquiv _ _ (eC.trans eSplit) heD c').finrank_eq, hpf, finrank_bottomLayer_eq_blockCount _ hc1, nonFixPerm_free p w a c' (by omega), add_zero]
    have h0 := finrank_bottomLayer_eq_blockCount (K := K) (u := (1 : Module.End K (Fix → K))) hc1
    rw [sub_self] at h0; rw [h0, blockCount_one, Module.finrank_fintype_fun_eq_card]
  by_cases hcond : c' = 1 ∧ p ∣ a
  · rcases hcond with ⟨rfl, ⟨b, rfl⟩⟩; simp only [true_and, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left b hp.pos]
    exact blockCount_bottomLayer_truncSym_cycShift_one_mul p w b d hcomm_N hcomm_N_a (by simpa only [↓reduceIte] using hbl_all)
  · simp only [hcond, ↓reduceIte]
    haveI : Subsingleton (BottomLayer (truncSymMap (K := K) p a P_lin - 1) c') := Module.finrank_zero_iff.mp <| by
      rw [hbl_all]; by_cases hc1' : c' = 1
      · subst hc1'; simp only [↓reduceIte]; refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨α, hα⟩ ↦ hcond ⟨rfl, ?_⟩⟩
        have hs := α.2; rw [Fintype.sum_prod_type] at hs
        simp_rw [fun i ↦ show ∑ t : ZMod p, (α.1 (i, t)).1 = p * (α.1 (i, 0)).1 by simp_rw [(monTruncShiftPerm_fix_iff p w a α).mp hα i, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul], ← Finset.mul_sum] at hs
        exact ⟨∑ i : Fin w, (α.1 (i, 0)).1, hs.symm⟩
      · simp only [hc1', ↓reduceIte]
    exact blockCount_of_subsingleton _ d

/-- `c = p`: `HasLayerParity` on `T^a(J_w ⊠ J_p^P)` from `HasParity` on `T^{a / p}(J_w)`. -/
theorem hasLayerParity_truncSym_tensor_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (w a : ℕ) (hP : p ∣ a → HasParity p (truncSymMap (K := K) p (a / p) (jordanBlock K w)) (((a / p) * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity p (truncSymMap (K := K) p a (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
      (truncSymMap (K := K) p a (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock w p) a) ((a : ZMod 2) * ((w + p : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out; have hp_zmod : (p : ZMod 2) = 1 := zmod2_cast_odd hp_odd
  intro c' hc1 hcp d hd hne
  rw [blockCount_bottomLayer_truncSym_jordanBlock_prime p w a (commute_tensor_jordanBlock w p) hc1 hcp d] at hne
  by_cases hcond : c' = 1 ∧ p ∣ a
  · rcases hcond with ⟨rfl, hpa⟩; simp only [true_and, hpa, ↓reduceIte] at hne
    rw [hP hpa d hd hne]; rcases hpa with ⟨b, rfl⟩; rw [Nat.mul_div_cancel_left b hp.pos] at hne ⊢
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    by_cases hw0 : w = 0
    · subst hw0; by_cases hb0 : b = 0
      · subst hb0; simp [h2]
      · haveI : Subsingleton (TruncSym K p (Fin 0 → K) b) := subsingleton_truncSym_of_gt p (by rw [finrank_fin_fun]; omega)
        exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one, Nat.cast_mul, hp_zmod, one_mul, Nat.cast_add, hp_zmod]
      have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
      simp only [sub_eq_add_neg, hneg]
      calc (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 = (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 + (1 + 1) := by rw [h2, add_zero]
        _ = (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 + 1 + 1 := by ring
  · simp only [hcond, ↓reduceIte] at hne; exact absurd rfl hne

/-- Specialized `w = 1, c = p` dimension formula: `finrank F_{c'}(T^a(J_p^P)) = 1` iff `c' = 1 ∧ p ∣ a ∧ a / p < p`. -/
theorem finrank_bottomLayer_truncSym_shift_prime (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ)
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    finrank K (BottomLayer (truncSymMap (K := K) p a (1 + shift K p) - 1) c') =
      if c' = 1 ∧ p ∣ a ∧ a / p < p then 1 else 0 := by
  let e1 : ((Fin 1 → K) ⊗[K] (Fin p → K)) ≃ₗ[K] (Fin p → K) :=
    (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K) (LinearEquiv.refl K _)).trans (TensorProduct.lid K _)
  have he1_D : ∀ z, e1 (LinearMap.lTensor (Fin 1 → K) (shift K p) z) = shift K p (e1 z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with | tmul _ _ => simp [e1, map_smul] | add _ _ hx hy => simp [map_add, hx, hy]
  have hT_D : ∀ z, truncSymMapLinearEquiv (K := K) p a e1 ((truncSymMap (K := K) p a (1 + LinearMap.lTensor (Fin 1 → K) (shift K p)) - 1) z) =
      (truncSymMap (K := K) p a (1 + shift K p) - 1) (truncSymMapLinearEquiv (K := K) p a e1 z) := fun z ↦ Subtype.ext <| by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, truncSymMapLinearEquiv_coe, Submodule.coe_sub, truncSymMap_coe]
    congr 1; rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2; exact LinearMap.ext fun v ↦ by simp [he1_D]
  rw [← (bottomLayerEquiv _ _ (truncSymMapLinearEquiv (K := K) p a e1) hT_D c').finrank_eq]
  have hjb1 : jordanBlock K 1 = 1 := LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i; simp [jordanBlock, shift]
  have h1x : LinearMap.rTensor (Fin p → K) (jordanBlock K 1) = 1 := by rw [hjb1]; exact TensorProduct.ext' fun _ _ ↦ by simp
  have hbl_one : bottomLayerMap (truncSymMap (K := K) p a (1 + LinearMap.lTensor (Fin 1 → K) (shift K p)) - 1)
      (truncSymMap (K := K) p a (LinearMap.rTensor (Fin p → K) (jordanBlock K 1)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock 1 p) a) c' = 1 := LinearMap.ext fun z ↦ by
    induction z using Submodule.Quotient.induction_on with | H _ => rw [bottomLayerMap_mkQ, Module.End.one_apply]; exact congrArg _ (Subtype.ext (by simp [h1x, truncSymMap_one]))
  rw [show finrank K (BottomLayer _ c') = blockCount (bottomLayerMap _ _ (commute_truncSymMap_diff (commute_tensor_jordanBlock 1 p) a) c') 1 by rw [hbl_one, blockCount_one]; simp,
    blockCount_bottomLayer_truncSym_jordanBlock_prime p 1 a (commute_tensor_jordanBlock 1 p) hc1 hcp 1, hjb1, truncSymMap_one, blockCount_one]
  simp only [↓reduceIte, finrank_truncSym_eq p (a / p) (Pi.basisFun K (Fin 1))]
  by_cases h1 : c' = 1 ∧ p ∣ a
  · simp only [h1, ↓reduceIte, true_and]; by_cases hlt : a / p < p
    · simp only [hlt, ↓reduceIte]; exact Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ ⟨a / p, hlt⟩, by simp⟩, fun α ↦ Subtype.ext <| funext fun i ↦ by fin_cases i; exact Fin.ext (by simpa using α.2)⟩
    · simp only [hlt, ↓reduceIte]; exact Fintype.card_eq_zero_iff.mpr ⟨fun α ↦ hlt ((show (α.1 0).1 = a / p by simpa using α.2) ▸ (α.1 0).2)⟩
  · simp only [h1, show ¬ (c' = 1 ∧ p ∣ a ∧ a / p < p) from fun h ↦ h1 ⟨h.1, h.2.1⟩, ↓reduceIte]

end TruncSymBaseLayers

/-! ### 3. General-`p` Block-LDU Splitting Interface & General-`p` Single-Block Lemmas -/

section TruncSymSplittingEngine

variable {K : Type*} [Field K]

@[expose] def TruncSymSingleBlockSubOne (K : Type*) [Field K] (p : ℕ) : Prop :=
  ∀ (a : ℕ), 1 ≤ a → a ≤ p → ∀ (ρ : Module.End K (Fin a → K)), IsInRad p (shift K a) (shift K a) ρ → ∀ n : ℕ,
    IsNegligible (truncSymMap (K := K) p n (1 + shift K a) - 1) (truncSymMap (K := K) p n (1 + shift K a) - 1) (truncSymMap (K := K) p n (1 + ρ) - 1)

@[expose] def TruncSymSingleBlockMap (K : Type u) [Field K] (p : ℕ) : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module K N] [FiniteDimensional K N] {a : ℕ}, 1 ≤ a → a ≤ p →
    ∀ {DN : Module.End K N}, DN ^ p = 0 → ∀ {T : (Fin a → K) →ₗ[K] N}, IsInRad p (shift K a) DN T → ∀ {m : ℕ}, 1 ≤ m →
      IsNegligible (truncSymMap (K := K) p m (1 + shift K a) - 1) (truncSymMap (K := K) p m (1 + DN) - 1) (truncSymHom (K := K) p m T)

theorem truncSym_theoremA_of_singleBlock {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D ρ : Module.End K M} (hD : D ^ p = 0) (hρ : IsInRad p D D ρ) (n : ℕ) :
    let Dn := truncSymMap (K := K) p n (1 + D) - 1
    IsNegligible Dn Dn (truncSymMap (K := K) p n (1 + ρ) - 1) ∧
    ∀ (hcomm : Commute Dn (truncSymMap (K := K) p n (1 + ρ))) (c : ℕ), 1 ≤ c → c ≤ p - 1 →
      bottomLayerMap Dn (truncSymMap (K := K) p n (1 + ρ)) hcomm c = 1 :=
  theoremA_of_expAlg (truncSymExpAlgData K p) p
    (by simpa only [ExpAlgData.SingleBlockSubOne, truncSymExpAlgData_hom_eq] using hSub)
    (by simpa only [ExpAlgData.SingleBlockMap, truncSymExpAlgData_hom_eq] using hMap)
    (truncSymMap (K := K) p n) hD hρ n (truncSymMap_one_add_sub_one_pow_prime p hD n)
    (fun _ _ e ↦ ⟨truncSymMapLinearEquiv (K := K) p n e, fun f w ↦ Subtype.ext <| by
      rw [truncSymExpAlgData_hom_eq]
      change TruncAlg.map (p := p) e.toLinearMap (TruncAlg.map (p := p) f w.1) = TruncAlg.map (p := p) (e.conj f) (TruncAlg.map (p := p) e.toLinearMap w.1)
      rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2; exact LinearMap.ext fun v ↦ by simp [LinearEquiv.conj_apply]⟩)

theorem truncSym_corollaryB_of_singleBlock {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ) {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    ∃ e : BottomLayer (truncSymMap (K := K) p n (1 + D) - 1) c' ≃ₗ[K] BottomLayer (truncSymMap (K := K) p n (1 + pSplitDiff p D) - 1) c',
      ∀ v, e (bottomLayerMap (truncSymMap (K := K) p n (1 + D) - 1) (truncSymMap (K := K) p n x) (commute_truncSymMap_diff hDx n) c' v) =
        bottomLayerMap (truncSymMap (K := K) p n (1 + pSplitDiff p D) - 1) (truncSymMap (K := K) p n (pSplitOp p D x hDx))
          (commute_truncSymMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c' (e v) :=
  corollaryB_of_theoremA p hD hDx hx (truncSymMap (K := K) p n) (truncSymMap (K := K) p n)
    (fun f g ↦ truncSymMap_mul p n f g) (commute_truncSymMap_diff hDx n) (fun hy ↦ commute_truncSymMap_diff hy n)
    (fun hρ ↦ (truncSym_theoremA_of_singleBlock p hSub hMap (pSplitDiff_pow_prime p D) hρ n).2)
    (fun φ ↦ ⟨truncSymMapLinearEquiv (K := K) p n φ, fun f w ↦ Subtype.ext <| by
      simp only [truncSymMapLinearEquiv_coe, truncSymMap_coe]; rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      congr 2; exact LinearMap.ext fun v ↦ by simp [LinearEquiv.conj_apply]⟩) hc1 hcp

theorem blockCount_bottomLayerMap_truncSym_pSplit_of_singleBlock {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ) {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap (truncSymMap (K := K) p n (1 + D) - 1) (truncSymMap (K := K) p n x) (commute_truncSymMap_diff hDx n) c') d =
    blockCount (bottomLayerMap (truncSymMap (K := K) p n (1 + pSplitDiff p D) - 1) (truncSymMap (K := K) p n (pSplitOp p D x hDx))
      (commute_truncSymMap_diff (commute_pSplitDiff_pSplitOp p D x hDx) n) c') d :=
  let ⟨e, he⟩ := truncSym_corollaryB_of_singleBlock p hSub hMap hD hDx hx n hc1 hcp; blockCount_conj _ _ e he d

theorem hasParity_truncSym_jordanBlock_of_layerSplit_of_singleBlock {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (hSub : TruncSymSingleBlockSubOne K p) (hMap : TruncSymSingleBlockMap K p)
    {i k r n : ℕ} (hi : 1 ≤ i) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrs : r ≤ p ^ i)
    (hLeft : ∀ a ≤ n, HasLayerParity p (truncSymMap (K := K) p a (1 + LinearMap.lTensor (Fin (p ^ i - r) → K) (shift K k)) - 1)
      (truncSymMap (K := K) p a (LinearMap.rTensor (Fin k → K) (jordanBlock K (p ^ i - r))))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock (p ^ i - r) k) a) ((a : ZMod 2) * (((p ^ i - r) + k : ℕ) : ZMod 2) + 1))
    (hRight : ∀ b ≤ n, HasLayerParity p (truncSymMap (K := K) p b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
      (truncSymMap (K := K) p b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock r (k + 1)) b) ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1)) :
    HasParity p (truncSymMap (K := K) p n (jordanBlock K (k * p ^ i + r))) ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) := by
  have hEq : ∀ {M : Type u} [AddCommGroup M] [Module K M] (a : ℕ) (f : Module.End K M), (truncSymExpAlgData K p).hom a f = truncSymMap (K := K) p a f := fun a f ↦ truncSymExpAlgData_hom_eq p a f
  simpa only [hEq] using (truncSymExpAlgData K p).hasParity_jordanBlock_of_layerSplit_of_singleBlock p hp_odd
    (by simpa only [ExpAlgData.SingleBlockSubOne, truncSymExpAlgData_hom_eq] using hSub)
    (by simpa only [ExpAlgData.SingleBlockMap, truncSymExpAlgData_hom_eq] using hMap)
    hi hk1 hkp hrs (fun a ha ↦ by simpa only [hEq] using hLeft a ha) (fun b hb ↦ by simpa only [hEq] using hRight b hb)

theorem singleBlock_rad_truncSymMap_sub_one_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {ρ : Module.End K (Fin 1 → K)} (hρ : IsInRad p (shift K 1) (shift K 1) ρ) (n : ℕ) :
    IsNegligible (truncSymMap (K := K) p n (1 + shift K 1) - 1) (truncSymMap (K := K) p n (1 + shift K 1) - 1) (truncSymMap (K := K) p n (1 + ρ) - 1) := by
  have hρ0 : ρ = 0 := by simpa [pow_one] using (rad_jordanBlock_strictUpper p le_rfl (le_of_lt (Fact.out : p.Prime).one_lt) hρ).2
  rw [hρ0, add_zero, truncSymMap_one, sub_self]; exact isNegligible_zero _ _

theorem singleBlock_rad_truncSymHom_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N] {DN : Module.End K N} (hDN : DN ^ p = 0)
    {T : (Fin 1 → K) →ₗ[K] N} (hT : IsInRad p (shift K 1) DN T) {m : ℕ} (hm : 1 ≤ m) :
    IsNegligible (truncSymMap (K := K) p m (1 + shift K 1) - 1) (truncSymMap (K := K) p m (1 + DN) - 1) (truncSymHom (K := K) p m T) := by
  have hp : p.Prime := Fact.out; have hs1 : shift K 1 = 0 := LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i; rfl
  have hDM : (truncSymMap (K := K) p m (1 + shift K 1) - 1) ^ p = 0 := truncSymMap_one_add_sub_one_pow_prime p (by rw [hs1, zero_pow hp.ne_zero]) m
  have hcomm : ∀ x, truncSymHom (K := K) p m T ((truncSymMap (K := K) p m (1 + shift K 1) - 1) x) = (truncSymMap (K := K) p m (1 + DN) - 1) (truncSymHom (K := K) p m T x) := fun x ↦ Subtype.ext <| by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub, truncSymHom_coe]; congr 1
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2; exact LinearMap.ext fun v ↦ by simp [hT.1]
  rw [isNegligible_iff_bottomLayerHom_zero p hDM (truncSymMap_one_add_sub_one_pow_prime p hDN m) hcomm]; intro c hc1 hcp
  by_cases hmp : p ≤ m
  · haveI : Subsingleton (TruncSym K p (Fin 1 → K) m) := subsingleton_truncSym_of_gt p (by rw [finrank_fin_fun]; omega)
    exact LinearMap.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
  · by_cases hc1' : c = 1
    · subst hc1'; let e0 : Fin 1 → K := Pi.single 0 1; let v : N := T e0
      have hv_ker : DN v = 0 := by have := hT.1 e0; rw [hs1, LinearMap.zero_apply, map_zero] at this; exact this.symm
      obtain ⟨y, hy⟩ : ∃ y : N, DN y = v := by
        have hz := LinearMap.congr_fun (hT.2 1 le_rfl (le_of_lt hp.one_lt)) (Submodule.Quotient.mk ⟨e0, mem_layerNum_one (by rw [hs1]; rfl)⟩)
        simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hz
        rcases hz.2 with ⟨y, hy⟩; exact ⟨y, by simpa [pow_one] using hy⟩
      let yv : TruncSym K p N m := ⟨TruncAlg.ι K p N y * TruncAlg.ι K p N v ^ (m - 1), by
        simpa [mul_one, show 1 + (m - 1) = m by omega] using TruncSym.mul_mem (TruncSym.ι_mem (p := p) y) (TruncSym.pow_mem (TruncSym.ι_mem (p := p) v) (m - 1))⟩
      have hpre : ((truncSymMap (K := K) p m (1 + DN) - 1) yv : TruncAlg K p N) = TruncAlg.ι K p N v ^ m := by
        change TruncAlg.map (p := p) (1 + DN) (TruncAlg.ι K p N y * TruncAlg.ι K p N v ^ (m - 1)) - _ = _
        rw [map_mul, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, show (1 + DN) y = y + v by simp [hy], show (1 + DN) v = v by simp [hv_ker], map_add, add_mul, add_sub_cancel_left]
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      refine LinearMap.ext fun z ↦ ?_; rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, _⟩, rfl⟩
      rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      let b1 := Pi.basisFun K (Fin 1); let αm : MonIdxTrunc (Fin 1) p m := ⟨fun _ ↦ ⟨m, by omega⟩, by simp⟩
      have hu_span : u.1 = truncSymMonEquiv (K := K) p m b1 u αm • TruncAlg.ι K p (Fin 1 → K) e0 ^ m := by
        have huniq : ∀ β : MonIdxTrunc (Fin 1) p m, β = αm := fun β ↦ Subtype.ext <| funext fun i ↦ by fin_cases i; exact Fin.ext (by simpa using β.2)
        have hval := congrArg Subtype.val ((truncSymMonEquiv (K := K) p m b1).injective <| funext fun β ↦ by rw [huniq β, map_smul, LinearEquiv.apply_symm_apply]; simp)
        rw [SetLike.val_smul, truncSymMonEquiv_symm_single] at hval; simpa [αm, b1, e0] using hval
      refine ⟨LinearMap.mem_ker.mpr (by change _ = 0; rw [← hcomm u, show (truncSymMap (K := K) p m (1 + shift K 1) - 1) u = 0 by rw [hs1, add_zero, truncSymMap_one, sub_self]; rfl, map_zero]),
        ⟨truncSymMonEquiv (K := K) p m b1 u αm • yv, Subtype.ext <| by
          change (((truncSymMap (K := K) p m (1 + DN) - 1) ^ 1) (_ • yv) : TruncAlg K p N) = _
          rw [pow_one, map_smul, SetLike.val_smul, hpre, truncSymHom_coe, hu_span, map_smul, map_pow, TruncAlg.map_ι]⟩⟩
    · have h0 : truncSymMap (K := K) p m (1 + shift K 1) - 1 = 0 := by rw [hs1, add_zero, truncSymMap_one, sub_self]
      have hbl := finrank_bottomLayer_eq_blockCount (K := K) (u := (1 : Module.End K (TruncSym K p (Fin 1 → K) m))) hc1; rw [sub_self] at hbl
      haveI : Subsingleton (BottomLayer (truncSymMap (K := K) p m (1 + shift K 1) - 1) c) := Module.finrank_zero_iff.mp (by rw [h0, hbl, blockCount_one]; simp [hc1'])
      exact LinearMap.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]

theorem singleBlock_rad_truncSymMap_sub_one_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {ρ : Module.End K (Fin p → K)} (hρ : IsInRad p (shift K p) (shift K p) ρ) (n : ℕ) :
    IsNegligible (truncSymMap (K := K) p n (1 + shift K p) - 1) (truncSymMap (K := K) p n (1 + shift K p) - 1) (truncSymMap (K := K) p n (1 + ρ) - 1) := by
  have hp : p.Prime := Fact.out; have hD_p := truncSymMap_one_add_sub_one_pow_prime (K := K) p (shift_pow_self K p) n
  have hcomm_diff : Commute (truncSymMap (K := K) p n (1 + shift K p) - 1) (truncSymMap (K := K) p n (1 + ρ)) :=
    commute_truncSymMap_diff (Commute.add_right (Commute.one_right _) (LinearMap.ext fun v ↦ (hρ.1 v).symm)) n
  have hcomm_sub : ∀ x, (truncSymMap (K := K) p n (1 + ρ) - 1) ((truncSymMap (K := K) p n (1 + shift K p) - 1) x) =
      (truncSymMap (K := K) p n (1 + shift K p) - 1) ((truncSymMap (K := K) p n (1 + ρ) - 1) x) := fun x ↦
    (LinearMap.congr_fun (Commute.sub_right hcomm_diff (Commute.one_right _)).eq x).symm
  rw [isNegligible_iff_bottomLayerHom_zero p hD_p hD_p hcomm_sub]; intro c hc1 hcp
  have hdim : finrank K (BottomLayer (truncSymMap (K := K) p n (1 + shift K p) - 1) c) ≤ 1 := by
    rw [finrank_bottomLayer_truncSym_shift_prime p n hc1 hcp]; split_ifs <;> omega
  have hbl_one := eq_one_of_isUnipotent_of_finrank_le_one (isUnipotent_bottomLayerMap hcomm_diff
    (isUnipotent_truncSymMap p ⟨p, by simpa using (rad_jordanBlock_strictUpper p (le_of_lt hp.one_lt) le_rfl hρ).2⟩ n) c) hdim
  refine LinearMap.ext fun z ↦ ?_; rcases Submodule.Quotient.mk_surjective _ z with ⟨u, rfl⟩
  have h1 := LinearMap.congr_fun hbl_one (Submodule.Quotient.mk u)
  rw [bottomLayerMap_mkQ, Module.End.one_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at h1
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]; exact h1

end TruncSymSplittingEngine

end

end OddPJordan
