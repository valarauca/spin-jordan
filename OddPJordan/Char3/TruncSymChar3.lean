module

public import OddPJordan.Engine.TruncSym
public import OddPJordan.Engine.VerPMonoidal

import JordanCore.Basic
import JordanCore.Layers
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.IntervalCases

set_option linter.style.header false

/-! # OddPJordan.Char3.TruncSymChar3
Characteristic-`3` single-block radical lemmas (`a = 2, 3`), unconditional char-`3` Theorem A
(`truncSym_theoremA_char3`), Corollary B (`truncSym_corollaryB_char3`), and the layer-split parity
bridge (`hasParity_truncSym_jordanBlock_of_layerSplit_char3`) for truncated symmetric powers. -/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable {K : Type*} [Field K] [CharP K 3]

private lemma three_eq_zero_alg {A : Type*} [CommRing A] [Algebra K A] : (3 : A) = 0 := by
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap K A) h3

private lemma two_ne_zero_char3 : (2 : K) ≠ 0 := fun h2 ↦
  one_ne_zero (calc (1 : K) = 3 - 2 := by norm_num
    _ = 0 := by rw [show (3 : K) = 0 by exact_mod_cast CharP.cast_eq_zero K 3, h2, sub_self])

omit [CharP K 3] in
private lemma blHom_zero_of_apply_zero {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {DV : Module.End K V} {DW : Module.End K W} {f : V →ₗ[K] W} (hcomm : ∀ x, f (DV x) = DW (f x)) (c : ℕ)
    (hzero : ∀ u ∈ layerNum DV c, f u = 0) : bottomLayerHom DV DW f hcomm c = 0 := LinearMap.ext fun z ↦ by
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  have h0 := hzero u hu
  exact ⟨LinearMap.mem_ker.mpr (by change DW (f u) = 0; rw [h0, map_zero]), ⟨0, by change (DW ^ c) 0 = f u; rw [map_zero, h0]⟩⟩

omit [CharP K 3] in
private lemma blHom_zero_of_finrank_zero {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] {DV : Module.End K V} {DW : Module.End K W} {f : V →ₗ[K] W}
    (hcomm : ∀ x, f (DV x) = DW (f x)) (c : ℕ) (h0 : finrank K (BottomLayer DV c) = 0) :
    bottomLayerHom DV DW f hcomm c = 0 := by
  haveI : Subsingleton (BottomLayer DV c) := Module.finrank_zero_iff.mp h0
  exact LinearMap.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]

omit [CharP K 3] in
private lemma blHom_congr {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {DV : Module.End K V} {DW : Module.End K W} {f₁ f₂ : V →ₗ[K] W} (h : f₁ = f₂)
    (h₁ : ∀ x, f₁ (DV x) = DW (f₁ x)) (h₂ : ∀ x, f₂ (DV x) = DW (f₂ x)) (c : ℕ) :
    bottomLayerHom DV DW f₁ h₁ c = bottomLayerHom DV DW f₂ h₂ c := by subst h; rfl

omit [CharP K 3] in
private lemma truncSymHom_comm_diff {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {DM : Module.End K M} {DN : Module.End K N} {T : M →ₗ[K] N} (hT : ∀ v, T ((1 + DM) v) = (1 + DN) (T v)) (m : ℕ) (x : TruncSym K 3 M m) :
    truncSymHom (K := K) 3 m T ((truncSymMap (K := K) 3 m (1 + DM) - 1) x) =
      (truncSymMap (K := K) 3 m (1 + DN) - 1) (truncSymHom (K := K) 3 m T x) := Subtype.ext <| by
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub, truncSymHom_coe]
  congr 1; rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2; exact LinearMap.ext hT

omit [CharP K 3] in
private lemma shift2_e0 : (1 + shift K 2) (Pi.single 0 (1 : K)) = Pi.single 0 1 := funext fun i ↦ by fin_cases i <;> simp [shift]
omit [CharP K 3] in
private lemma shift2_e1 : (1 + shift K 2) (Pi.single 1 (1 : K)) = Pi.single 1 1 + Pi.single 0 1 := funext fun i ↦ by fin_cases i <;> simp [shift]

private lemma finrank_bl_J2_two {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    finrank K (BottomLayer (truncSymMap (K := K) 3 2 (1 + shift K 2) - 1) c) = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let b2 := Pi.basisFun K (Fin 2); let e0 : Fin 2 → K := Pi.single 0 1; let e1 : Fin 2 → K := Pi.single 1 1
  let x0 := TruncAlg.ι K 3 (Fin 2 → K) e0; let x1 := TruncAlg.ι K 3 (Fin 2 → K) e1
  let D2 : Module.End K (TruncSym K 3 (Fin 2 → K) 2) := truncSymMap (K := K) 3 2 (1 + shift K 2) - 1
  let v11 : TruncSym K 3 (Fin 2 → K) 2 := ⟨x1 ^ 2, by simpa using TruncSym.pow_mem (TruncSym.ι_mem (p := 3) e1) 2⟩
  have hD2_sq : ((D2 ^ 2) v11 : TruncAlg K 3 (Fin 2 → K)) = 2 * x0 ^ 2 := by
    have hs1 : (D2 v11 : TruncAlg K 3 (Fin 2 → K)) = 2 * x0 * x1 + x0 ^ 2 := by
      change TruncAlg.map (p := 3) (1 + shift K 2) (x1 ^ 2) - x1 ^ 2 = _; rw [map_pow, TruncAlg.map_ι, shift2_e1, map_add]; ring
    change TruncAlg.map (p := 3) (1 + shift K 2) (D2 v11).1 - (D2 v11).1 = 2 * x0 ^ 2
    rw [hs1, map_add, map_mul, map_mul, map_ofNat, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, shift2_e0, shift2_e1, map_add]; ring
  have hne0 : (D2 ^ 2) v11 ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun z : TruncSym K 3 (Fin 2 → K) 2 ↦ truncAlgCoordEquiv (K := K) 3 b2 z.1 (fun i ↦ if i = 0 then ⟨2, by omega⟩ else ⟨0, by omega⟩)) h0
    rw [hD2_sq, ZeroMemClass.coe_zero, map_zero, Pi.zero_apply, show (2 : TruncAlg K 3 (Fin 2 → K)) * x0 ^ 2 = (2 : K) • x0 ^ 2 by rw [Algebra.smul_def, map_ofNat],
      show x0 ^ 2 = ∏ i : Fin 2, TruncAlg.ι K 3 (Fin 2 → K) (b2 i) ^ ((fun j : Fin 2 ↦ if j = 0 then (⟨2, by omega⟩ : Fin 3) else ⟨0, by omega⟩) i).1 by rw [Fin.prod_univ_two]; simp [x0, e0, b2],
      map_smul, Pi.smul_apply, truncAlgCoordEquiv_prod_ι, Pi.single_eq_same, smul_eq_mul, mul_one] at hv
    exact two_ne_zero_char3 hv
  have hdim3 : finrank K (TruncSym K 3 (Fin 2 → K) 2) = 3 := by
    rw [finrank_truncSym_eq 3 2 b2]
    let f : Fin 3 → MonIdxTrunc (Fin 2) 3 2 := fun j ↦ ⟨fun i ↦ if i = 0 then ⟨j.1, j.2⟩ else ⟨2 - j.1, by omega⟩, by rw [Fin.sum_univ_two]; simp; omega⟩
    rw [← Fintype.card_congr (Equiv.ofBijective f ⟨fun j₁ j₂ h ↦ Fin.ext (by simpa [f] using congrArg (fun β : MonIdxTrunc (Fin 2) 3 2 ↦ (β.1 0).1) h),
      fun α ↦ ⟨⟨(α.1 0).1, (α.1 0).2⟩, Subtype.ext <| funext fun i ↦ Fin.ext <| by have : (α.1 0).1 + (α.1 1).1 = 2 := by simpa [Fin.sum_univ_two] using α.2; fin_cases i <;> simp [f] <;> omega⟩⟩), Fintype.card_fin]
  have hD2_3 : D2 ^ 3 = 0 := truncSymMap_one_add_sub_one_pow_prime 3 (shift_pow_eq_zero_of_le K (by omega)) 2
  have hbc3_pos : 1 ≤ blockCount (truncSymMap (K := K) 3 2 (1 + shift K 2)) 3 := by
    rw [← finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 3)]
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨Submodule.Quotient.mk ⟨(D2 ^ 2) v11,
      ⟨LinearMap.mem_ker.mpr (by rw [← Module.End.mul_apply, ← pow_succ', hD2_3, LinearMap.zero_apply]), ⟨v11, rfl⟩⟩⟩, fun h0 ↦ ?_⟩
    rw [Submodule.Quotient.mk_eq_zero] at h0; rcases h0.2 with ⟨w, hw⟩; have hw' : (D2 ^ 3) w = (D2 ^ 2) v11 := hw; rw [hD2_3, LinearMap.zero_apply] at hw'; exact hne0 hw'.symm
  have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hD2_3
  rw [hdim3, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  rw [finrank_bottomLayer_eq_blockCount _ hc1]; interval_cases c <;> omega

private lemma truncSym_J2_three_struct :
    let e0 : Fin 2 → K := Pi.single 0 1; let e1 : Fin 2 → K := Pi.single 1 1; let D3 := truncSymMap (K := K) 3 3 (1 + shift K 2) - 1
    (∀ u ∈ LinearMap.ker D3, ∃ r : K, u.1 = r • (TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 2 * TruncAlg.ι K 3 (Fin 2 → K) e1)) ∧
    finrank K (BottomLayer D3 1) = 0 ∧ finrank K (BottomLayer D3 2) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; intro e0 e1 D3
  let b2 := Pi.basisFun K (Fin 2); let eM := truncSymMonEquiv (K := K) 3 3 b2
  let x0 := TruncAlg.ι K 3 (Fin 2 → K) e0; let x1 := TruncAlg.ι K 3 (Fin 2 → K) e1
  let α21 : MonIdxTrunc (Fin 2) 3 3 := ⟨fun i ↦ if i = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩, by rw [Fin.sum_univ_two]; simp⟩
  let α12 : MonIdxTrunc (Fin 2) 3 3 := ⟨fun i ↦ if i = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩, by rw [Fin.sum_univ_two]; simp⟩
  have hne : α21 ≠ α12 := fun h ↦ by have := congrArg (fun β : MonIdxTrunc (Fin 2) 3 3 ↦ (β.1 0).1) h; simp [α21, α12] at this
  have hall : ∀ α : MonIdxTrunc (Fin 2) 3 3, α = α21 ∨ α = α12 := fun α ↦ by
    have hs : (α.1 0).1 + (α.1 1).1 = 3 := by simpa [Fin.sum_univ_two] using α.2; have := (α.1 0).2; have := (α.1 1).2
    rcases (show (α.1 0).1 = 2 ∧ (α.1 1).1 = 1 ∨ (α.1 0).1 = 1 ∧ (α.1 1).1 = 2 by omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl (Subtype.ext <| funext fun i ↦ Fin.ext <| by fin_cases i <;> simp [α21, ha, hb])
    · exact Or.inr (Subtype.ext <| funext fun i ↦ Fin.ext <| by fin_cases i <;> simp [α12, ha, hb])
  let v21 := eM.symm (Pi.single α21 1); let v12 := eM.symm (Pi.single α12 1)
  have hv21 : v21.1 = x0 ^ 2 * x1 := by rw [truncSymMonEquiv_symm_single, Fin.prod_univ_two]; simp [α21, b2, x0, x1, e0, e1]
  have hv12 : v12.1 = x0 * x1 ^ 2 := by rw [truncSymMonEquiv_symm_single, Fin.prod_univ_two]; simp [α12, b2, x0, x1, e0, e1]
  have hD_v21 : D3 v21 = 0 := Subtype.ext <| by
    change TruncAlg.map (p := 3) (1 + shift K 2) v21.1 - v21.1 = 0
    rw [hv21, map_mul, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, shift2_e0, shift2_e1, map_add]
    calc x0 ^ 2 * (x1 + x0) - x0 ^ 2 * x1 = x0 ^ 3 := by ring
      _ = 0 := TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0
  have hD_v12 : D3 v12 = (2 : K) • v21 := Subtype.ext <| by
    change TruncAlg.map (p := 3) (1 + shift K 2) v12.1 - v12.1 = (2 : K) • v21.1
    rw [hv12, hv21, map_mul, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, shift2_e0, shift2_e1, map_add, Algebra.smul_def, map_ofNat]
    calc x0 * (x1 + x0) ^ 2 - x0 * x1 ^ 2 = 2 * (x0 ^ 2 * x1) + x0 ^ 3 := by ring
      _ = 2 * (x0 ^ 2 * x1) := by rw [TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0, add_zero]
  have hdec : ∀ u : TruncSym K 3 (Fin 2 → K) 3, u = eM u α21 • v21 + eM u α12 • v12 := fun u ↦
    eM.injective <| funext fun α ↦ by rcases hall α with rfl | rfl <;> simp [v21, v12, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
  have hv21_ne : v21 ≠ 0 := fun h ↦ by have := congrArg (fun z ↦ eM z α21) h; simp [v21] at this
  have hker : ∀ u ∈ LinearMap.ker D3, ∃ r : K, u.1 = r • (x0 ^ 2 * x1) := fun u hu ↦ by
    have h0 := LinearMap.mem_ker.mp hu; conv_lhs at h0 => rw [hdec u]
    rw [map_add, map_smul, map_smul, hD_v21, smul_zero, zero_add, hD_v12, smul_smul] at h0
    have hc12 : eM u α12 = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv21_ne)).resolve_right two_ne_zero_char3
    exact ⟨eM u α21, by conv_lhs => rw [hdec u, hc12, zero_smul, add_zero]; rw [SetLike.val_smul, hv21]⟩
  have hD3_sq : D3 ^ 2 = 0 := LinearMap.ext fun u ↦ by
    conv_lhs => rw [hdec u]
    rw [pow_two, Module.End.mul_apply, map_add, map_smul, map_smul, hD_v21, smul_zero, zero_add, hD_v12, map_smul, map_smul, hD_v21, smul_zero, smul_zero, LinearMap.zero_apply]
  have hbc2_pos : 1 ≤ blockCount (truncSymMap (K := K) 3 3 (1 + shift K 2)) 2 := by
    rw [← finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2)]
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨Submodule.Quotient.mk ⟨(2 : K) • v21,
      ⟨LinearMap.mem_ker.mpr (by rw [map_smul, hD_v21, smul_zero]), ⟨v12, by rw [pow_one, hD_v12]⟩⟩⟩, fun h0 ↦ ?_⟩
    rw [Submodule.Quotient.mk_eq_zero] at h0; rcases h0.2 with ⟨w, hw⟩; rw [hD3_sq, LinearMap.zero_apply] at hw
    exact (smul_ne_zero two_ne_zero_char3 hv21_ne) hw.symm
  have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hD3_sq
  rw [finrank_truncSym_eq 3 3 b2, show Fintype.card (MonIdxTrunc (Fin 2) 3 3) = Finset.univ.card from rfl,
    show (Finset.univ : Finset (MonIdxTrunc (Fin 2) 3 3)) = {α21, α12} by ext α; simp [hall α], Finset.card_pair hne,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  exact ⟨hker, by rw [finrank_bottomLayer_eq_blockCount _ le_rfl]; omega, by rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2)]; omega⟩

private lemma truncSym_J2_four_struct :
    let e0 : Fin 2 → K := Pi.single 0 1; let e1 : Fin 2 → K := Pi.single 1 1; let D4 := truncSymMap (K := K) 3 4 (1 + shift K 2) - 1
    (∀ u : TruncSym K 3 (Fin 2 → K) 4, ∃ r : K, u.1 = r • (TruncAlg.ι K 3 (Fin 2 → K) e0 ^ 2 * TruncAlg.ι K 3 (Fin 2 → K) e1 ^ 2)) ∧
    finrank K (BottomLayer D4 2) = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; intro e0 e1 D4
  let b2 := Pi.basisFun K (Fin 2); let eM := truncSymMonEquiv (K := K) 3 4 b2
  let x0 := TruncAlg.ι K 3 (Fin 2 → K) e0; let x1 := TruncAlg.ι K 3 (Fin 2 → K) e1
  let α22 : MonIdxTrunc (Fin 2) 3 4 := ⟨fun _ ↦ ⟨2, by omega⟩, by rw [Fin.sum_univ_two]; simp⟩
  have huniq : ∀ α : MonIdxTrunc (Fin 2) 3 4, α = α22 := fun α ↦ by
    have : (α.1 0).1 + (α.1 1).1 = 4 := by simpa [Fin.sum_univ_two] using α.2; have := (α.1 0).2; have := (α.1 1).2
    exact Subtype.ext <| funext fun i ↦ Fin.ext <| by fin_cases i <;> simp [α22] <;> omega
  have hspan : ∀ u : TruncSym K 3 (Fin 2 → K) 4, ∃ r : K, u.1 = r • (x0 ^ 2 * x1 ^ 2) := fun u ↦ ⟨eM u α22, by
    have hval := congrArg Subtype.val (eM.injective <| funext fun α ↦ by rw [huniq α]; simp)
    rw [SetLike.val_smul, truncSymMonEquiv_symm_single, Fin.prod_univ_two] at hval; simpa [α22, b2, x0, x1, e0, e1] using hval⟩
  have hD4_zero : D4 = 0 := LinearMap.ext fun u ↦ Subtype.ext <| by
    obtain ⟨r, hr⟩ := hspan u; change TruncAlg.map (p := 3) (1 + shift K 2) u.1 - u.1 = 0
    rw [hr, map_smul, map_mul, map_pow, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, shift2_e0, shift2_e1, map_add,
      show x0 ^ 2 * (x1 + x0) ^ 2 = x0 ^ 2 * x1 ^ 2 from
        calc x0 ^ 2 * (x1 + x0) ^ 2 = x0 ^ 2 * x1 ^ 2 + (2 * x1 + x0) * x0 ^ 3 := by ring
          _ = x0 ^ 2 * x1 ^ 2 := by rw [TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0, mul_zero, add_zero], sub_self]
  exact ⟨hspan, by rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2), sub_eq_zero.mp hD4_zero, blockCount_one]; simp⟩

private lemma singleBlock_rad_truncSymMap_sub_one_two_char3
    {ρ : Module.End K (Fin 2 → K)} (hρ : IsInRad 3 (shift K 2) (shift K 2) ρ) (n : ℕ) :
    IsNegligible (truncSymMap (K := K) 3 n (1 + shift K 2) - 1)
      (truncSymMap (K := K) 3 n (1 + shift K 2) - 1) (truncSymMap (K := K) 3 n (1 + ρ) - 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hD_p := truncSymMap_one_add_sub_one_pow_prime (K := K) 3 (shift_pow_eq_zero_of_le K (by omega)) n
  have hcomm_sub : ∀ x, (truncSymMap (K := K) 3 n (1 + ρ) - 1) ((truncSymMap (K := K) 3 n (1 + shift K 2) - 1) x) =
      (truncSymMap (K := K) 3 n (1 + shift K 2) - 1) ((truncSymMap (K := K) 3 n (1 + ρ) - 1) x) := fun x ↦
    (LinearMap.congr_fun (Commute.sub_right (commute_truncSymMap_diff (p := 3)
      (Commute.add_right (Commute.one_right _) (LinearMap.ext fun v ↦ (hρ.1 v).symm)) n) (Commute.one_right _)).eq x).symm
  rw [isNegligible_iff_bottomLayerHom_zero 3 hD_p hD_p hcomm_sub]; intro c hc1 hcp; have hc2 : c ≤ 2 := by omega
  let e0 : Fin 2 → K := Pi.single 0 1; let e1 : Fin 2 → K := Pi.single 1 1
  have hρ_e0 : ρ e0 = 0 := funext fun i ↦ (rad_jordanBlock_strictUpper 3 (by omega) (by omega) hρ).1 0 i (Nat.zero_le _)
  obtain ⟨β, hβ⟩ : ∃ β : K, ρ e1 = β • e0 := ⟨ρ e1 0, funext fun j ↦ by fin_cases j <;> simp [e0, (rad_jordanBlock_strictUpper 3 (by omega) (by omega) hρ).1 1 1 le_rfl]⟩
  have h1ρ0 : (1 + ρ) e0 = e0 := by simp [hρ_e0]; have h1ρ1 : (1 + ρ) e1 = e1 + β • e0 := by simp [hβ]
  match n with
  | 0 => exact blHom_zero_of_apply_zero hcomm_sub c fun u _ ↦ (truncSymZeroEquiv 3 (Fin 2 → K)).injective (by rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, truncSymZeroEquiv_map, sub_self, map_zero])
  | 1 =>
    refine blHom_zero_of_apply_zero hcomm_sub c fun u hu ↦ ?_
    let v := (truncSymOneEquiv (K := K) 3 (Fin 2 → K)).symm u; have hv : truncSymOneEquiv (K := K) 3 (Fin 2 → K) v = u := LinearEquiv.apply_symm_apply _ u
    have hv_ker : shift K 2 v = 0 := (truncSymOneEquiv (K := K) 3 (Fin 2 → K)).injective <| by
      have h0 := LinearMap.mem_ker.mp hu.1; rw [← hv, LinearMap.sub_apply, Module.End.one_apply, truncSymOneEquiv_map] at h0
      simpa using (show truncSymOneEquiv (K := K) 3 (Fin 2 → K) ((1 + shift K 2) v - v) = 0 by rw [map_sub]; exact h0)
    have hv_eq : v = v 0 • e0 := funext fun j ↦ by have hv1 : v 1 = 0 := by simpa [shift] using congrFun hv_ker 0; fin_cases j <;> simp [e0, hv1]
    rw [← hv, LinearMap.sub_apply, Module.End.one_apply, truncSymOneEquiv_map, show (1 + ρ) v = v by conv_lhs => rw [hv_eq, map_smul, h1ρ0]; exact hv_eq.symm, sub_self]
  | 2 => exact blHom_zero_of_finrank_zero hcomm_sub c (finrank_bl_J2_two hc1 hc2)
  | 3 =>
    refine blHom_zero_of_apply_zero hcomm_sub c fun u hu ↦ Subtype.ext <| ?_
    obtain ⟨r, hr⟩ := truncSym_J2_three_struct.1 u hu.1; change TruncAlg.map (p := 3) (1 + ρ) u.1 - u.1 = 0
    rw [hr, map_smul, map_mul, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, h1ρ0, h1ρ1, map_add, map_smul,
      mul_add, mul_smul_comm, ← pow_succ, TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0, smul_zero, add_zero, sub_self]
  | 4 =>
    refine blHom_zero_of_apply_zero hcomm_sub c fun u _ ↦ Subtype.ext <| ?_
    obtain ⟨r, hr⟩ := truncSym_J2_four_struct.1 u; change TruncAlg.map (p := 3) (1 + ρ) u.1 - u.1 = 0
    rw [hr, map_smul, map_mul, map_pow, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, h1ρ0, h1ρ1, map_add, map_smul, Algebra.smul_def]
    set x0 := TruncAlg.ι K 3 (Fin 2 → K) e0; set x1 := TruncAlg.ι K 3 (Fin 2 → K) e1; set b := algebraMap K (TruncAlg K 3 (Fin 2 → K)) β
    rw [show x0 ^ 2 * (x1 + b * x0) ^ 2 = x0 ^ 2 * x1 ^ 2 from
      calc x0 ^ 2 * (x1 + b * x0) ^ 2 = x0 ^ 2 * x1 ^ 2 + (2 * b * x1 + b ^ 2 * x0) * x0 ^ 3 := by ring
        _ = x0 ^ 2 * x1 ^ 2 := by rw [TruncAlg.ι_pow_p K 3 (Fin 2 → K) e0, mul_zero, add_zero], sub_self]
  | m + 5 =>
    haveI : Subsingleton (TruncSym K 3 (Fin 2 → K) (m + 5)) := subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
    exact blHom_zero_of_finrank_zero hcomm_sub c Module.finrank_zero_of_subsingleton

private lemma singleBlock_rad_truncSymHom_two_three_char3 {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} {T : (Fin 2 → K) →ₗ[K] N}
    (hcomm : ∀ x, truncSymHom (K := K) 3 3 T ((truncSymMap (K := K) 3 3 (1 + shift K 2) - 1) x) = (truncSymMap (K := K) 3 3 (1 + DN) - 1) (truncSymHom (K := K) 3 3 T x))
    {z u v w : N} (hTe0 : T (Pi.single 0 1) = v) (hTe1 : T (Pi.single 1 1) = u + w) (hDz : DN z = u) (hDu : DN u = v) (hDv : DN v = 0) (hDw : DN w = 0) :
    bottomLayerHom (truncSymMap (K := K) 3 3 (1 + shift K 2) - 1) (truncSymMap (K := K) 3 3 (1 + DN) - 1) (truncSymHom (K := K) 3 3 T) hcomm 2 = 0 := by
  let Z := TruncAlg.ι K 3 N z; let U := TruncAlg.ι K 3 N u; let V := TruncAlg.ι K 3 N v; let W := TruncAlg.ι K 3 N w
  let P := TruncAlg.map (p := 3) (1 + DN); let DN3 : Module.End K (TruncSym K 3 N 3) := truncSymMap (K := K) 3 3 (1 + DN) - 1
  have hPZ : P Z = Z + U := by simp [P, Z, U, hDz]; have hPU : P U = U + V := by simp [P, U, V, hDu]
  have hPV : P V = V := by simp [P, V, hDv]; have hPW : P W = W := by simp [P, W, hDw]
  let Y3 : TruncSym K 3 N 3 := ⟨Z ^ 2 * V + Z ^ 2 * U + 2 * U ^ 2 * W, Submodule.add_mem _
    (Submodule.add_mem _ (by simpa using TruncSym.mul_mem (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) z) 2) (TruncSym.ι_mem (p := 3) v))
      (by simpa using TruncSym.mul_mem (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) z) 2) (TruncSym.ι_mem (p := 3) u)))
    (by rw [mul_assoc, show (2 : TruncAlg K 3 N) * (U ^ 2 * W) = (2 : K) • (U ^ 2 * W) by rw [Algebra.smul_def, map_ofNat]]
        exact Submodule.smul_mem _ _ (by simpa using TruncSym.mul_mem (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) u) 2) (TruncSym.ι_mem (p := 3) w)))⟩
  have hD2_Y3 : ((DN3 ^ 2) Y3 : TruncAlg K 3 N) = V ^ 2 * (U + W) := by
    rw [show ((DN3 ^ 2) Y3 : TruncAlg K 3 N) = P (P Y3.1) - 2 * P Y3.1 + Y3.1 by change P (P Y3.1 - Y3.1) - (P Y3.1 - Y3.1) = _; rw [map_sub]; ring]
    have hPY : P Y3.1 = (Z + U) ^ 2 * V + (Z + U) ^ 2 * (U + V) + 2 * (U + V) ^ 2 * W := by dsimp [Y3]; simp only [map_add, map_mul, map_pow, map_ofNat, hPZ, hPU, hPV, hPW]
    have hPPY : P (P Y3.1) = (Z + 2 * U + V) ^ 2 * V + (Z + 2 * U + V) ^ 2 * (U + 2 * V) + 2 * (U + 2 * V) ^ 2 * W := by rw [hPY]; simp only [map_add, map_mul, map_pow, map_ofNat, hPZ, hPU, hPV, hPW]; ring
    rw [hPPY, hPY]; exact sub_eq_zero.mp (calc _ = 3 * (2 * Z * U * V + 2 * Z * V ^ 2 + 4 * U ^ 2 * V + 4 * U * V ^ 2 + V ^ 2 * W + V ^ 3) + 2 * U ^ 3 := by ring
      _ = 0 := by rw [three_eq_zero_alg (K := K), TruncAlg.ι_pow_p K 3 N u]; ring)
  refine LinearMap.ext fun y ↦ ?_; rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨x, hx⟩, rfl⟩
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨r, hr⟩ := truncSym_J2_three_struct.1 x hx.1
  exact ⟨LinearMap.mem_ker.mpr (by change DN3 _ = 0; rw [← hcomm x, LinearMap.mem_ker.mp hx.1, map_zero]),
    ⟨r • Y3, Subtype.ext <| by change ((DN3 ^ 2) (r • Y3) : TruncAlg K 3 N) = _; rw [map_smul, SetLike.val_smul, hD2_Y3, truncSymHom_coe, hr, map_smul, map_mul, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, hTe0, hTe1, map_add]⟩⟩

private lemma singleBlock_rad_truncSymHom_two_four_char3 {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} {T : (Fin 2 → K) →ₗ[K] N}
    (hcomm : ∀ x, truncSymHom (K := K) 3 4 T ((truncSymMap (K := K) 3 4 (1 + shift K 2) - 1) x) = (truncSymMap (K := K) 3 4 (1 + DN) - 1) (truncSymHom (K := K) 3 4 T x))
    {z u v w : N} (hTe0 : T (Pi.single 0 1) = v) (hTe1 : T (Pi.single 1 1) = u + w) (hDz : DN z = u) (hDu : DN u = v) (hDv : DN v = 0) (hDw : DN w = 0) :
    bottomLayerHom (truncSymMap (K := K) 3 4 (1 + shift K 2) - 1) (truncSymMap (K := K) 3 4 (1 + DN) - 1) (truncSymHom (K := K) 3 4 T) hcomm 1 = 0 := by
  let Z := TruncAlg.ι K 3 N z; let U := TruncAlg.ι K 3 N u; let V := TruncAlg.ι K 3 N v; let W := TruncAlg.ι K 3 N w
  let P := TruncAlg.map (p := 3) (1 + DN); let DN4 : Module.End K (TruncSym K 3 N 4) := truncSymMap (K := K) 3 4 (1 + DN) - 1
  have hPZ : P Z = Z + U := by simp [P, Z, U, hDz]; have hPU : P U = U + V := by simp [P, U, V, hDu]
  have hPV : P V = V := by simp [P, V, hDv]; have hPW : P W = W := by simp [P, W, hDw]
  let Y4 : TruncSym K 3 N 4 := ⟨Z * U * V ^ 2 + U ^ 2 * V * W + U * V * W ^ 2, Submodule.add_mem _
    (Submodule.add_mem _ (by simpa using TruncSym.mul_mem (TruncSym.mul_mem (TruncSym.ι_mem (p := 3) z) (TruncSym.ι_mem (p := 3) u)) (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) v) 2))
      (by simpa using TruncSym.mul_mem (TruncSym.mul_mem (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) u) 2) (TruncSym.ι_mem (p := 3) v)) (TruncSym.ι_mem (p := 3) w)))
    (by simpa using TruncSym.mul_mem (TruncSym.mul_mem (TruncSym.ι_mem (p := 3) u) (TruncSym.ι_mem (p := 3) v)) (TruncSym.pow_mem (TruncSym.ι_mem (p := 3) w) 2))⟩
  have hD_Y4 : (DN4 Y4 : TruncAlg K 3 N) = V ^ 2 * (U + W) ^ 2 := by
    change P Y4.1 - Y4.1 = _; dsimp [Y4]; simp only [map_add, map_mul, map_pow, hPZ, hPU, hPV, hPW]
    calc _ = V ^ 2 * (U + W) ^ 2 + (Z + U + W) * V ^ 3 := by ring
      _ = V ^ 2 * (U + W) ^ 2 := by rw [TruncAlg.ι_pow_p K 3 N v, mul_zero, add_zero]
  refine LinearMap.ext fun y ↦ ?_; rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨x, hx⟩, rfl⟩
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]; obtain ⟨r, hr⟩ := truncSym_J2_four_struct.1 x
  exact ⟨LinearMap.mem_ker.mpr (by change DN4 _ = 0; rw [← hcomm x, LinearMap.mem_ker.mp hx.1, map_zero]),
    ⟨r • Y4, Subtype.ext <| by change ((DN4 ^ 1) (r • Y4) : TruncAlg K 3 N) = _; rw [pow_one, map_smul, SetLike.val_smul, hD_Y4, truncSymHom_coe, hr, map_smul, map_mul, map_pow, map_pow, TruncAlg.map_ι, TruncAlg.map_ι, hTe0, hTe1, map_add]⟩⟩

private lemma singleBlock_rad_truncSymHom_two_char3 {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} (hDN : DN ^ 3 = 0) {T : (Fin 2 → K) →ₗ[K] N} (hT : IsInRad 3 (shift K 2) DN T) {m : ℕ} (hm : 1 ≤ m) :
    IsNegligible (truncSymMap (K := K) 3 m (1 + shift K 2) - 1) (truncSymMap (K := K) 3 m (1 + DN) - 1) (truncSymHom (K := K) 3 m T) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hDM := truncSymMap_one_add_sub_one_pow_prime (K := K) 3 (shift_pow_eq_zero_of_le K (by omega)) m
  have hcomm := truncSymHom_comm_diff (fun v ↦ by simp [hT.1]) m
  rw [isNegligible_iff_bottomLayerHom_zero 3 hDM (truncSymMap_one_add_sub_one_pow_prime 3 hDN m) hcomm]; intro c hc1 hcp; have hc2 : c ≤ 2 := by omega
  let e0 : Fin 2 → K := Pi.single 0 1; let e1 : Fin 2 → K := Pi.single 1 1
  have hs0 : shift K 2 e0 = 0 := funext fun j ↦ by fin_cases j <;> simp [e0, shift]
  have hs1 : shift K 2 e1 = e0 := funext fun j ↦ by fin_cases j <;> simp [e0, e1, shift]
  have hdec : ∃ z u v w : N, T e0 = v ∧ T e1 = u + w ∧ DN z = u ∧ DN u = v ∧ DN v = 0 ∧ DN w = 0 := by
    have hv_ker : DN (T e0) = 0 := by rw [← hT.1, hs0, map_zero]
    have hz := LinearMap.congr_fun (hT.2 2 (by omega) (by omega)) (Submodule.Quotient.mk ⟨e0, ⟨LinearMap.mem_ker.mpr hs0, ⟨e1, by simpa [pow_one] using hs1⟩⟩⟩)
    simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hz; rcases hz.2 with ⟨z, hz⟩
    have hD2z : DN (DN z) = T e0 := by simpa [pow_two, Module.End.mul_apply] using hz
    exact ⟨z, DN z, T e0, T e1 - DN z, rfl, (add_sub_cancel (DN z) (T e1)).symm, rfl, hD2z, hv_ker, by rw [map_sub, ← hT.1, hs1, hD2z, sub_self]⟩
  match m with
  | 0 => omega
  | 1 =>
    let eM := truncSymOneEquiv (K := K) 3 (Fin 2 → K); let eN := truncSymOneEquiv (K := K) 3 N
    have heM : ∀ a, eM (shift K 2 a) = (truncSymMap (K := K) 3 1 (1 + shift K 2) - 1) (eM a) := fun a ↦ by rw [LinearMap.sub_apply, Module.End.one_apply, truncSymOneEquiv_map, LinearMap.add_apply, Module.End.one_apply, map_add, add_sub_cancel_left]
    have heN : ∀ b, eN (DN b) = (truncSymMap (K := K) 3 1 (1 + DN) - 1) (eN b) := fun b ↦ by rw [LinearMap.sub_apply, Module.End.one_apply, truncSymOneEquiv_map, LinearMap.add_apply, Module.End.one_apply, map_add, add_sub_cancel_left]
    have hpM : ∀ t a, eM ((shift K 2 ^ t) a) = ((truncSymMap (K := K) 3 1 (1 + shift K 2) - 1) ^ t) (eM a) := fun t ↦ by induction t with | zero => intro _; rfl | succ t ih => intro a; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, heM, ih]
    have hpN : ∀ t b, eN ((DN ^ t) b) = ((truncSymMap (K := K) 3 1 (1 + DN) - 1) ^ t) (eN b) := fun t ↦ by induction t with | zero => intro _; rfl | succ t ih => intro b; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, heN, ih]
    refine LinearMap.ext fun y ↦ ?_; rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨x, hx⟩, rfl⟩
    rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    let v := eM.symm x; have hv : eM v = x := eM.apply_symm_apply x
    have hv_ln : v ∈ layerNum (shift K 2) c := ⟨LinearMap.mem_ker.mpr (eM.injective (by rw [map_zero, heM, hv]; exact LinearMap.mem_ker.mp hx.1)),
      let ⟨w, hw⟩ := hx.2; ⟨eM.symm w, eM.injective (by rw [hpM, eM.apply_symm_apply, hw, hv])⟩⟩
    have h0 := LinearMap.congr_fun (hT.2 c hc1 (by omega)) (Submodule.Quotient.mk ⟨v, hv_ln⟩)
    simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at h0
    refine ⟨LinearMap.mem_ker.mpr (by change _ = 0; rw [← hv, truncSymOneEquiv_map, ← heN, LinearMap.mem_ker.mp h0.1, map_zero]),
      let ⟨w, hw⟩ := h0.2; ⟨eN w, by change ((truncSymMap (K := K) 3 1 (1 + DN) - 1) ^ c) (eN w) = _; rw [← hpN, hw, ← truncSymOneEquiv_map, hv]⟩⟩
  | 2 => exact blHom_zero_of_finrank_zero hcomm c (finrank_bl_J2_two hc1 hc2)
  | 3 =>
    by_cases hc1' : c = 1
    · subst hc1'; exact blHom_zero_of_finrank_zero hcomm 1 truncSym_J2_three_struct.2.1
    · obtain rfl : c = 2 := by omega; obtain ⟨_, _, _, _, h1, h2, h3, h4, h5, h6⟩ := hdec; exact singleBlock_rad_truncSymHom_two_three_char3 hcomm h1 h2 h3 h4 h5 h6
  | 4 =>
    by_cases hc1' : c = 1
    · subst hc1'; obtain ⟨_, _, _, _, h1, h2, h3, h4, h5, h6⟩ := hdec; exact singleBlock_rad_truncSymHom_two_four_char3 hcomm h1 h2 h3 h4 h5 h6
    · obtain rfl : c = 2 := by omega; exact blHom_zero_of_finrank_zero hcomm 2 truncSym_J2_four_struct.2
  | k + 5 =>
    haveI : Subsingleton (TruncSym K 3 (Fin 2 → K) (k + 5)) := subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
    exact blHom_zero_of_finrank_zero hcomm c Module.finrank_zero_of_subsingleton

private lemma singleBlock_rad_truncSymHom_three_char3 {N : Type*} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DN : Module.End K N} (hDN : DN ^ 3 = 0) {T : (Fin 3 → K) →ₗ[K] N} (hT : IsInRad 3 (shift K 3) DN T) {m : ℕ} (hm : 1 ≤ m) :
    IsNegligible (truncSymMap (K := K) 3 m (1 + shift K 3) - 1) (truncSymMap (K := K) 3 m (1 + DN) - 1) (truncSymHom (K := K) 3 m T) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcomm := truncSymHom_comm_diff (fun v ↦ by simp [hT.1]) m
  rw [isNegligible_iff_bottomLayerHom_zero 3 (truncSymMap_one_add_sub_one_pow_prime 3 (shift_pow_self K 3) m) (truncSymMap_one_add_sub_one_pow_prime 3 hDN m) hcomm]
  intro c hc1 hcp; by_cases hcond : c = 1 ∧ 3 ∣ m ∧ m / 3 < 3
  · rcases hcond with ⟨rfl, ⟨b, rfl⟩, hlt⟩
    have hb1 : 1 ≤ b := by omega; have hb2 : b ≤ 2 := by rw [Nat.mul_div_cancel_left b (by omega)] at hlt; omega
    let e0 : Fin 3 → K := Pi.single 0 1; let e2 : Fin 3 → K := Pi.single 2 1
    have hTe0 : T e0 = 0 := by
      have hz := LinearMap.congr_fun (hT.2 3 (by omega) le_rfl) (Submodule.Quotient.mk ⟨e0,
        ⟨LinearMap.mem_ker.mpr (funext fun i ↦ by fin_cases i <;> simp [e0, shift]),
         ⟨e2, by rw [pow_two, Module.End.mul_apply]; funext i; fin_cases i <;> simp [e0, e2, shift]⟩⟩⟩)
      simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hz
      rcases hz.2 with ⟨w, hw⟩; rw [hDN, LinearMap.zero_apply] at hw; exact hw.symm
    let q : (Fin 3 → K) →ₗ[K] (Fin 2 → K) := { toFun := fun v j ↦ v j.succ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let lift2 : (Fin 2 → K) →ₗ[K] (Fin 3 → K) := { toFun := fun w ↦ Fin.cons 0 w, map_add' := fun _ _ ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ rfl) i, map_smul' := fun _ _ ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ rfl) i }
    let Tbar : (Fin 2 → K) →ₗ[K] N := T.comp lift2
    have hTf : T = Tbar.comp q := LinearMap.ext fun v ↦ by
      conv_lhs => rw [show v = v 0 • e0 + lift2 (q v) from funext fun i ↦ Fin.cases (by simp [e0, lift2]) (fun j ↦ by simp [e0, lift2, q]) i, map_add, map_smul, hTe0, smul_zero, zero_add]; rfl
    have hq_c : ∀ v, q ((1 + shift K 3) v) = (1 + shift K 2) (q v) := fun v ↦ funext fun j ↦ by fin_cases j <;> simp [q, shift]
    have hTb_c : ∀ w, Tbar ((1 + shift K 2) w) = (1 + DN) (Tbar w) := fun w ↦ by
      have h3 : T ((1 + shift K 3) (lift2 w)) = (1 + DN) (T (lift2 w)) := by simp [hT.1]
      rw [hTf] at h3; simpa [hq_c, show q (lift2 w) = w from rfl] using h3
    have hqT := truncSymHom_comm_diff hq_c (3 * b); have hTbT := truncSymHom_comm_diff hTb_c (3 * b)
    rw [blHom_congr (by rw [← truncSymHom_comp, hTf]) hcomm (fun x ↦ by simp [hqT, hTbT]) 1, ← bottomLayerHom_comp _ hTbT _ hqT 1]
    haveI : Subsingleton (BottomLayer (truncSymMap (K := K) 3 (3 * b) (1 + shift K 2) - 1) 1) := by
      interval_cases b
      · exact Module.finrank_zero_iff.mp truncSym_J2_three_struct.2.1
      · haveI : Subsingleton (TruncSym K 3 (Fin 2 → K) (3 * 2)) := subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega); infer_instance
    exact LinearMap.ext fun z ↦ by rw [LinearMap.comp_apply, Subsingleton.elim (bottomLayerHom _ _ _ hqT 1 z) 0, map_zero, LinearMap.zero_apply]
  · exact blHom_zero_of_finrank_zero hcomm c (by rw [finrank_bottomLayer_truncSym_shift_prime 3 m hc1 hcp]; simp only [hcond, ↓reduceIte])

end PrivateHelpers

public section

variable {K : Type*} [Field K] [CharP K 3]

/-- Char-`3` instantiation of `TruncSymSingleBlockSubOne`. -/
theorem truncSymSingleBlockSubOne_char3 : TruncSymSingleBlockSubOne K 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; intro a ha1 ha3 ρ hρ n
  interval_cases a
  · exact singleBlock_rad_truncSymMap_sub_one_one 3 hρ n
  · exact singleBlock_rad_truncSymMap_sub_one_two_char3 hρ n
  · exact singleBlock_rad_truncSymMap_sub_one_prime 3 hρ n

/-- Char-`3` instantiation of `TruncSymSingleBlockMap`. -/
theorem truncSymSingleBlockMap_char3 : TruncSymSingleBlockMap K 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; intro N _ _ _ a ha1 ha3 DN hDN T hT m hm
  interval_cases a
  · exact singleBlock_rad_truncSymHom_one 3 hDN hT hm
  · exact singleBlock_rad_truncSymHom_two_char3 hDN hT hm
  · exact singleBlock_rad_truncSymHom_three_char3 hDN hT hm

/-- **Theorem A (Radical Lemma) for `TruncSym` in Characteristic `3`**. -/
theorem truncSym_theoremA_char3 {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D ρ : Module.End K M} (hD : D ^ 3 = 0) (hρ : IsInRad 3 D D ρ) (n : ℕ) :
    let Dn := truncSymMap (K := K) 3 n (1 + D) - 1
    IsNegligible Dn Dn (truncSymMap (K := K) 3 n (1 + ρ) - 1) ∧
    ∀ (hcomm : Commute Dn (truncSymMap (K := K) 3 n (1 + ρ))) (c : ℕ), 1 ≤ c → c ≤ 2 →
      bottomLayerMap Dn (truncSymMap (K := K) 3 n (1 + ρ)) hcomm c = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact truncSym_theoremA_of_singleBlock 3 truncSymSingleBlockSubOne_char3 truncSymSingleBlockMap_char3 hD hρ n

/-- **Corollary B (Layer Splitting) for `TruncSym` in Characteristic `3`**. -/
theorem truncSym_corollaryB_char3 {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D x : Module.End K M} (hD : D ^ 3 = 0) (hDx : Commute D x) (hx : IsUnit x) (n : ℕ) {c' : ℕ} (hc1 : 1 ≤ c') (hc2 : c' ≤ 2) :
    ∃ e : BottomLayer (truncSymMap (K := K) 3 n (1 + D) - 1) c' ≃ₗ[K] BottomLayer (truncSymMap (K := K) 3 n (1 + pSplitDiff 3 D) - 1) c',
      ∀ v, e (bottomLayerMap (truncSymMap (K := K) 3 n (1 + D) - 1) (truncSymMap (K := K) 3 n x) (commute_truncSymMap_diff hDx n) c' v) =
        bottomLayerMap (truncSymMap (K := K) 3 n (1 + pSplitDiff 3 D) - 1) (truncSymMap (K := K) 3 n (pSplitOp 3 D x hDx))
          (commute_truncSymMap_diff (commute_pSplitDiff_pSplitOp 3 D x hDx) n) c' (e v) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact truncSym_corollaryB_of_singleBlock 3 truncSymSingleBlockSubOne_char3 truncSymSingleBlockMap_char3 hD hDx hx n hc1 hc2

/-- **Layer-Split Parity Bridge for `TruncSym` in Characteristic `3`**. -/
theorem hasParity_truncSym_jordanBlock_of_layerSplit_char3
    {i k r n : ℕ} (hi : 1 ≤ i) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hrs : r ≤ 3 ^ i)
    (hLeft : ∀ a ≤ n, HasLayerParity 3 (truncSymMap (K := K) 3 a (1 + LinearMap.lTensor (Fin (3 ^ i - r) → K) (shift K k)) - 1)
      (truncSymMap (K := K) 3 a (LinearMap.rTensor (Fin k → K) (jordanBlock K (3 ^ i - r))))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock (3 ^ i - r) k) a) ((a : ZMod 2) * (((3 ^ i - r) + k : ℕ) : ZMod 2) + 1))
    (hRight : ∀ b ≤ n, HasLayerParity 3 (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
      (truncSymMap (K := K) 3 b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock r (k + 1)) b) ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1)) :
    HasParity 3 (truncSymMap (K := K) 3 n (jordanBlock K (k * 3 ^ i + r))) ((n * (k * 3 ^ i + r - 1) + 1 : ℕ) : ZMod 2) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact hasParity_truncSym_jordanBlock_of_layerSplit_of_singleBlock 3 ⟨1, rfl⟩
    truncSymSingleBlockSubOne_char3 truncSymSingleBlockMap_char3 hi hk1 hk2 hrs hLeft hRight

end

end OddPJordan
