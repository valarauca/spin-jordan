module

public import OddPJordan.Engine.VerP
public import OddPJordan.Engine.VerPMonoidal
public import Mathlib.RingTheory.GradedAlgebra.Basic

import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.TensorJordan
import JordanCore.Layers
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi

set_option linter.style.header false

/-! # OddPJordan.Engine.GradedExpAlg
Jacobson radical `IsInRad`, commuting layer parity `HasLayerParity`, first-layer algebra `F1Alg`,
bundled `ℕ`-graded unipotent algebras `GradedUnipAlg` / `GradedUnipAlgHom` (with char-3 `Ver3Alg`
compatibility), and the functor-generic exponential graded algebra splitting engine `ExpAlgData`
(`piMap_rad_sub_one_isNegligible`, universe-polymorphic Theorem A, Corollary B, and layer-split parity bridge). -/

namespace OddPJordan

universe u v w

open Module JordanCore
open scoped TensorProduct
section PrivateHelpers
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
private lemma bottomLayerHom_zero (DM : Module.End K M) (DN : Module.End K N) (c : ℕ) : bottomLayerHom DM DN (0 : M →ₗ[K] N) (fun _ ↦ by simp) c = 0 :=
  LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.zero_mem _
private lemma bottomLayerHom_add {DM : Module.End K M} {DN : Module.End K N} (f g : M →ₗ[K] N) (hf : ∀ x, f (DM x) = DN (f x)) (hg : ∀ x, g (DM x) = DN (g x)) (c : ℕ) : bottomLayerHom DM DN (f + g) (fun x ↦ by simp [hf x, hg x]) c = bottomLayerHom DM DN f hf c + bottomLayerHom DM DN g hg c :=
  LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; simp only [bottomLayerHom_mkQ, LinearMap.add_apply, ← Submodule.Quotient.mk_add]; rfl
private lemma single_zero_mem_layerNum_shift {a : ℕ} (ha : 1 ≤ a) : Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha⟩ (1 : K) ∈ layerNum (shift K a) a := by
  refine ⟨LinearMap.mem_ker.mpr (funext fun i ↦ by rw [shift_apply_val]; split_ifs with h; · exact Pi.single_eq_of_ne (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega); · rfl),
    ⟨Pi.single (M := fun _ : Fin a ↦ K) ⟨a - 1, by omega⟩ 1, funext fun i ↦ by
      rw [shift_pow_apply]; split_ifs with h
      · have hi0 : i = ⟨0, ha⟩ := Fin.ext (by omega); subst hi0
        rw [show (⟨0 + (a - 1), h⟩ : Fin a) = ⟨a - 1, by omega⟩ from Fin.ext (by dsimp; omega), Pi.single_eq_same, Pi.single_eq_same]
      · exact (Pi.single_eq_of_ne (fun hi0 ↦ h (by rw [hi0]; dsimp; omega))).symm⟩⟩
private lemma prodMap_pow_eq (f : Module.End K M) (g : Module.End K N) (k : ℕ) : LinearMap.prodMap f g ^ k = LinearMap.prodMap (f ^ k) (g ^ k) := by
  induction k with | zero => ext ⟨_, _⟩ <;> rfl | succ k ih => rw [pow_succ', pow_succ', pow_succ', ih]; ext ⟨_, _⟩ <;> rfl
private lemma blockCount_bottomLayerMap_zero_of_two_le [FiniteDimensional K M] (x : Module.End K M) (h : Commute (0 : Module.End K M) x) {c : ℕ} (hc : 2 ≤ c) (d : ℕ) : blockCount (bottomLayerMap (0 : Module.End K M) x h c) d = 0 := by
  haveI : Subsingleton (BottomLayer (0 : Module.End K M) c) := ⟨fun a b ↦ by
    rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨_, _, ⟨_, hw⟩⟩, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨_, _, ⟨_, hw'⟩⟩, rfl⟩
    rw [zero_pow (by omega : c - 1 ≠ 0), LinearMap.zero_apply] at hw hw'; congr 1; exact Subtype.ext (hw.symm.trans hw')⟩
  exact blockCount_of_subsingleton _ d
private lemma hasParity_jordanBlock_small (p : ℕ) {a : ℕ} (ha1 : 1 ≤ a) : HasParity p (jordanBlock K a) (a : ZMod 2) := fun m _ hm ↦ by
  rw [blockCount_jordanBlock K ha1 m] at hm; rw [show m = a by split_ifs at hm with h <;> [exact h; exact absurd rfl hm]]
private lemma commute_conj_equiv {D x : Module.End K M} {DN : Module.End K N} (hDx : Commute D x) (φ : M ≃ₗ[K] N) (hφ : ∀ v, φ (D v) = DN (φ v)) : Commute DN (φ.conj x) := by
  have hφs : ∀ w, φ.symm (DN w) = D (φ.symm w) := fun w ↦ φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  exact LinearMap.ext fun w ↦ by
    have h := LinearMap.congr_fun hDx.eq (φ.symm w)
    simp only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢; rw [hφs, ← h, hφ]
private lemma piMap_shift_pow_eq_zero {ι : Type*} {a : ι → ℕ} {p : ℕ} (ha : ∀ i, a i ≤ p) : (LinearMap.piMap fun i : ι ↦ shift K (a i)) ^ p = 0 := by
  have hpow : ∀ m (v : ∀ i, Fin (a i) → K) i, ((LinearMap.piMap fun j ↦ shift K (a j)) ^ m) v i = (shift K (a i) ^ m) (v i) := fun m ↦ by
    induction m with | zero => intro _ _; rfl | succ m ih => intro v i; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
  exact LinearMap.ext fun v ↦ funext fun i ↦ by rw [hpow, shift_pow_eq_zero_of_le K (ha i)]; rfl
private lemma pi_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] (v : ∀ i, Q i) : v = ∑ i : ι, LinearMap.single K Q i (v i) :=
  funext fun j ↦ by rw [Finset.sum_apply, Finset.sum_eq_single j]; · simp; · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]; · intro h; exact absurd (Finset.mem_univ j) h
private def leftShear (T : M →ₗ[K] N) : Module.End K (M × N) :=
  ⟨⟨fun xy ↦ (xy.1, xy.2 + T xy.1), fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)⟩, fun _ _ ↦ Prod.ext rfl (by simp [map_smul])⟩
private def rightShear (U : N →ₗ[K] M) : Module.End K (M × N) :=
  ⟨⟨fun xy ↦ (xy.1 + U xy.2, xy.2), fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl⟩, fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl⟩
end PrivateHelpers

public section

/-! ### 1. Jacobson Radical `IsInRad` and Block Negligibility -/
section RadicalAndPiNegligibility
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
@[expose] def IsInRad (p : ℕ) (DM : Module.End K M) (DN : Module.End K N) (f : M →ₗ[K] N) : Prop :=
  ∃ h : ∀ x, f (DM x) = DN (f x), ∀ c, 1 ≤ c → c ≤ p → bottomLayerHom DM DN f h c = 0
theorem isInRad_zero (p : ℕ) (DM : Module.End K M) (DN : Module.End K N) : IsInRad p DM DN (0 : M →ₗ[K] N) :=
  ⟨fun _ ↦ by simp, fun c _ _ ↦ bottomLayerHom_zero DM DN c⟩
theorem isInRad_add {p : ℕ} {DM : Module.End K M} {DN : Module.End K N} {f g : M →ₗ[K] N} (hf : IsInRad p DM DN f) (hg : IsInRad p DM DN g) : IsInRad p DM DN (f + g) := by
  rcases hf with ⟨hfc, hf0⟩; rcases hg with ⟨hgc, hg0⟩
  exact ⟨fun x ↦ by simp [hfc x, hgc x], fun c hc1 hcp ↦ by rw [bottomLayerHom_add f g hfc hgc c, hf0 c hc1 hcp, hg0 c hc1 hcp, add_zero]⟩
theorem isInRad_neg {p : ℕ} {DM : Module.End K M} {DN : Module.End K N} {f : M →ₗ[K] N} (hf : IsInRad p DM DN f) : IsInRad p DM DN (-f) := by
  rcases hf with ⟨hfc, hf0⟩; have hnc : ∀ x, (-f) (DM x) = DN ((-f) x) := fun x ↦ by simp [hfc x]
  refine ⟨hnc, fun c hc1 hcp ↦ ?_⟩; have h := bottomLayerHom_add (-f) f hnc hfc c
  have h0 : bottomLayerHom DM DN (-f + f) (fun x ↦ by simp) c = 0 := LinearMap.ext fun z ↦ by
    rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    convert Submodule.zero_mem (layerDen DN c); exact Subtype.ext (by simp)
  rw [h0, hf0 c hc1 hcp, add_zero] at h; exact h.symm
theorem isInRad_sub {p : ℕ} {DM : Module.End K M} {DN : Module.End K N} {f g : M →ₗ[K] N} (hf : IsInRad p DM DN f) (hg : IsInRad p DM DN g) : IsInRad p DM DN (f - g) := by rw [sub_eq_add_neg]; exact isInRad_add hf (isInRad_neg hg)
theorem isInRad_comp_left {p : ℕ} {P : Type*} [AddCommGroup P] [Module K P] {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    {f : M →ₗ[K] N} {g : N →ₗ[K] P} (hg : ∀ y, g (DN y) = DP (g y)) (hf : IsInRad p DM DN f) : IsInRad p DM DP (g.comp f) := by
  rcases hf with ⟨hfc, hf0⟩; exact ⟨fun x ↦ by simp [hfc x, hg], fun c hc1 hcp ↦ by rw [← bottomLayerHom_comp g hg f hfc c, hf0 c hc1 hcp, LinearMap.comp_zero]⟩
theorem isInRad_comp_right {p : ℕ} {P : Type*} [AddCommGroup P] [Module K P] {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    {f : M →ₗ[K] N} {g : N →ₗ[K] P} (hf : ∀ x, f (DM x) = DN (f x)) (hg : IsInRad p DN DP g) : IsInRad p DM DP (g.comp f) := by
  rcases hg with ⟨hgc, hg0⟩; exact ⟨fun x ↦ by simp [hf x, hgc], fun c hc1 hcp ↦ by rw [← bottomLayerHom_comp g hgc f hf c, hg0 c hc1 hcp, LinearMap.zero_comp]⟩
theorem isInRad_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) {f : M →ₗ[K] N} (hf : IsInRad p DM DN f) : IsNegligible DM DN f := by
  rcases hf with ⟨hcomm, h0⟩; exact (isNegligible_iff_bottomLayerHom_zero p hDM hDN hcomm).mpr fun c hc1 hcp ↦ h0 c hc1 (by omega)
theorem rad_jordanBlock_strictUpper (p : ℕ) [Fact p.Prime] {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {ρ : Module.End K (Fin a → K)} (hρ : IsInRad p (shift K a) (shift K a) ρ) :
    (∀ (j i : Fin a), j.1 ≤ i.1 → ρ (Pi.single (M := fun _ : Fin a ↦ K) j 1) i = 0) ∧ ρ ^ a = 0 := by
  rcases hρ with ⟨hcomm, h0⟩
  have hsh : ∀ j : Fin a, shift K a (Pi.single (M := fun _ : Fin a ↦ K) j 1) =
      if h : 0 < j.1 then Pi.single (M := fun _ : Fin a ↦ K) ⟨j.1 - 1, by omega⟩ 1 else 0 := fun j ↦ funext fun i ↦ by
    rw [shift_apply_val]; split_ifs with h1 h2
    · by_cases heq : i.1 + 1 = j.1
      · rw [show (⟨i.1 + 1, h1⟩ : Fin a) = j from Fin.ext heq, Pi.single_eq_same, show i = ⟨j.1 - 1, by omega⟩ from Fin.ext (by dsimp; omega), Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne (fun h ↦ heq (congrArg Fin.val h)), Pi.single_eq_of_ne (fun h ↦ heq (by have := congrArg Fin.val h; dsimp at this; omega))]
    · exact Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    · exact (Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)).symm
    · rfl
  have he0 : ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) = 0 := by
    have hFa := LinearMap.congr_fun (h0 a ha1 hap) (Submodule.Quotient.mk ⟨_, single_zero_mem_layerNum_shift ha1⟩)
    simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hFa
    have hr : ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) ∈ LinearMap.range (shift K a ^ a) := hFa.2
    rw [shift_pow_self, LinearMap.range_zero, Submodule.mem_bot] at hr; exact hr
  have hup : ∀ (n : ℕ) (hn : n < a) (i : Fin a), n ≤ i.1 → ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n, hn⟩ 1) i = 0 := by
    intro n; induction n with
    | zero => intro _ i _; rw [he0]; rfl
    | succ n ih =>
      intro hn i hle
      have h1 := congrFun (by rw [← hcomm, hsh]; simp : shift K a (ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n + 1, hn⟩ 1)) = ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n, by omega⟩ 1)) ⟨i.1 - 1, by omega⟩
      rw [shift_apply_val] at h1; have hlt : i.1 - 1 + 1 < a := by omega
      simp only [hlt, ↓reduceDIte, show (⟨i.1 - 1 + 1, hlt⟩ : Fin a) = i from Fin.ext (by dsimp; omega)] at h1
      rw [h1]; exact ih (by omega) ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
  refine ⟨fun j i hji ↦ hup j.1 j.2 i hji, LinearMap.ext fun v ↦ funext fun i ↦ ?_⟩
  have hpow : ∀ (t : ℕ) (v : Fin a → K) (i : Fin a), a ≤ i.1 + t → ((ρ ^ t) v) i = 0 := by
    intro t; induction t with
    | zero => intro _ i hi; exfalso; have := i.2; omega
    | succ t ih =>
      intro v i hi; rw [pow_succ', Module.End.mul_apply]
      have hv : (ρ ^ t) v = ∑ j : Fin a, ((ρ ^ t) v j) • Pi.single (M := fun _ : Fin a ↦ K) j (1 : K) :=
        funext fun j ↦ by rw [Finset.sum_apply, Finset.sum_eq_single j]; · simp; · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]; · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hv, map_sum, Finset.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]; by_cases hji : j.1 ≤ i.1; · rw [hup j.1 j.2 i hji, mul_zero]; · rw [ih v j (by omega), zero_mul]
  exact hpow a v i (by omega)
theorem isNegligible_pi_of_blocks {ι : Type*} [Finite ι] [DecidableEq ι] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    {D : ∀ i, Module.End K (Q i)} {f : Module.End K (∀ i, Q i)}
    (hblock : ∀ i j, IsNegligible (D i) (D j) ((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i)))) :
    IsNegligible (LinearMap.piMap D) (LinearMap.piMap D) f := by
  haveI : Fintype ι := Fintype.ofFinite ι
  have hdecomp : f = ∑ i : ι, ∑ j : ι, (LinearMap.single K Q j).comp (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp (LinearMap.proj i)) := by
    apply LinearMap.ext; intro v; funext j
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    simp_rw [show ∀ i : ι, (∑ j' : ι, LinearMap.single K Q j' (f (LinearMap.single K Q i (v i)) j') j) = f (LinearMap.single K Q i (v i)) j from fun i ↦ by
      rw [Finset.sum_eq_single j]; · simp; · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]; · intro h; exact absurd (Finset.mem_univ _) h]
    conv_lhs => rw [pi_sum_single (K := K) v, map_sum]; rw [Finset.sum_apply]
  rw [hdecomp]
  have hsum : ∀ s : Finset ι, IsNegligible (LinearMap.piMap D) (LinearMap.piMap D)
      (∑ i ∈ s, ∑ j : ι, (LinearMap.single K Q j).comp (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp (LinearMap.proj i))) := fun s ↦ by
    classical; induction s using Finset.induction_on with
    | empty => simp [isNegligible_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]; refine isNegligible_add ?_ ih
      have hinner : ∀ t : Finset ι, IsNegligible (LinearMap.piMap D) (LinearMap.piMap D)
          (∑ j ∈ t, (LinearMap.single K Q j).comp (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp (LinearMap.proj i))) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp [isNegligible_zero]
        | insert j t hj iht =>
          rw [Finset.sum_insert hj]
          exact isNegligible_add (isNegligible_comp_left (isNegligible_comp_right (hblock i j) (fun _ ↦ rfl))
            (fun y ↦ funext fun r ↦ by by_cases hr : r = j; · subst hr; simp [LinearMap.piMap]; · simp [LinearMap.piMap, Pi.single_eq_of_ne hr])) iht
      exact hinner Finset.univ
  exact hsum Finset.univ
end RadicalAndPiNegligibility

/-! ### 2. Commuting Layer Parity (`HasLayerParity`) -/
section LayerParityPrimitives
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
@[expose] def HasLayerParity [FiniteDimensional K M] (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) (ε : ZMod 2) : Prop :=
  ∀ c', 1 ≤ c' → c' ≤ p - 1 → HasParity p (bottomLayerMap D x hDx c') (ε + (c' : ZMod 2) + 1)
theorem hasLayerParity_conj [FiniteDimensional K M] [FiniteDimensional K N] {p : ℕ}
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN)
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v))
    {ε : ZMod 2} (h : HasLayerParity p DN xN hN ε) : HasLayerParity p DM xM hM ε :=
  fun c' hc1 hcp d hd hne ↦ h c' hc1 hcp d hd (by rwa [← blockCount_bottomLayerMap_conj hM hN e heD hex c' d])
theorem hasLayerParity_congr_ops [FiniteDimensional K M] {p : ℕ} {D₁ D₂ x₁ x₂ : Module.End K M} (hD : D₁ = D₂) (hx : x₁ = x₂) (h₁ : Commute D₁ x₁) (h₂ : Commute D₂ x₂) {ε : ZMod 2} (h : HasLayerParity p D₂ x₂ h₂ ε) : HasLayerParity p D₁ x₁ h₁ ε := by subst hD; subst hx; exact h
theorem hasLayerParity_of_subsingleton [FiniteDimensional K M] [Subsingleton M] (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) (ε : ZMod 2) : HasLayerParity p D x hDx ε := fun c' _ _ d _ hne ↦ by
  haveI : Subsingleton (BottomLayer D c') := ⟨fun a b ↦ by
    rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, _⟩, rfl⟩; rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, _⟩, rfl⟩
    congr 1; exact Subtype.ext (Subsingleton.elim u v)⟩
  exact absurd (blockCount_of_subsingleton _ d) hne
theorem hasLayerParity_piMap {ι : Type*} [Finite ι] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    {p : ℕ} {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i))
    {ε : ZMod 2} (h : ∀ i, HasLayerParity p (D i) (x i) (hDx i) ε) :
    HasLayerParity p (LinearMap.piMap D) (LinearMap.piMap x) (commute_piMap hDx) ε := by
  haveI : Fintype ι := Fintype.ofFinite ι; intro c' hc1 hcp d hd hne
  rw [blockCount_bottomLayerMap_piMap hDx c' d] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne; exact h i c' hc1 hcp d hd hi
theorem hasLayerParity_tensor [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {DM xM : Module.End K M} {DN xN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) (hM : Commute DM xM) (hN : Commute DN xN) (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) {ε₁ ε₂ : ZMod 2} (h₁ : HasLayerParity p DM xM hM ε₁) (h₂ : HasLayerParity p DN xN hN ε₂) : HasLayerParity p (tensorDiff DM DN) (TensorProduct.map xM xN) (commute_tensorDiff_tensorMap hM hN) (ε₁ + ε₂ + 1) := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  intro c hc1 hcp d hd hne; rw [blockCount_bottomLayerMap_tensor p hDM hDN hM hN hc1 hcp d] at hne
  obtain ⟨a, ha, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨b, hb, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_ne; rw [Finset.mem_Icc] at ha hb
  have hc_par : (c : ZMod 2) = (a : ZMod 2) + (b : ZMod 2) + 1 :=
    hasParity_tensor_unconditional p hp2 (isUnipotent_jordanBlock K a) (isUnipotent_jordanBlock K b)
      (hasParity_jordanBlock_small p ha.1) (hasParity_jordanBlock_small p hb.1) c
      (Nat.not_dvd_of_pos_of_lt hc1 (by omega)) (left_ne_zero_of_mul hprod)
  have hd_par := hasParity_tensor_unconditional p hp2 (isUnipotent_bottomLayerMap hM hxM a)
    (isUnipotent_bottomLayerMap hN hxN b) (h₁ a ha.1 ha.2) (h₂ b hb.1 hb.2) d hd (right_ne_zero_of_mul hprod)
  rw [hd_par, hc_par]; ring
theorem hasLayerParity_expProd (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (σ : ZMod 2) (n : ℕ)
    {FM FN : ℕ → Type*} [∀ a, AddCommGroup (FM a)] [∀ a, Module K (FM a)] [∀ a, FiniteDimensional K (FM a)]
    [∀ b, AddCommGroup (FN b)] [∀ b, Module K (FN b)] [∀ b, FiniteDimensional K (FN b)]
    {FMN : Type*} [AddCommGroup FMN] [Module K FMN] [FiniteDimensional K FMN]
    {DM xM : ∀ a, Module.End K (FM a)} {DN xN : ∀ b, Module.End K (FN b)} {DMN xMN : Module.End K FMN}
    (hDM : ∀ a ≤ n, DM a ^ p = 0) (hDN : ∀ b ≤ n, DN b ^ p = 0) (hM : ∀ a, Commute (DM a) (xM a)) (hN : ∀ b, Commute (DN b) (xN b)) (hMN : Commute DMN xMN)
    (hxM : ∀ a ≤ n, IsUnipotent (xM a)) (hxN : ∀ b ≤ n, IsUnipotent (xN b))
    (eProd : (∀ i : Fin (n + 1), FM i.1 ⊗[K] FN (n - i.1)) ≃ₗ[K] FMN)
    (heD : ∀ z, eProd (LinearMap.piMap (fun i ↦ tensorDiff (DM i.1) (DN (n - i.1))) z) = DMN (eProd z))
    (hex : ∀ z, eProd (LinearMap.piMap (fun i ↦ TensorProduct.map (xM i.1) (xN (n - i.1))) z) = xMN (eProd z))
    (hFM : ∀ a ≤ n, HasLayerParity p (DM a) (xM a) (hM a) ((a : ZMod 2) * σ + 1))
    (hFN : ∀ b ≤ n, HasLayerParity p (DN b) (xN b) (hN b) ((b : ZMod 2) * σ + 1)) :
    HasLayerParity p DMN xMN hMN ((n : ZMod 2) * σ + 1) := by
  let hQ := fun i : Fin (n + 1) ↦ commute_tensorDiff_tensorMap (hM i.1) (hN (n - i.1))
  have hpi := hasLayerParity_piMap hQ fun i ↦ by
    have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    have hten := hasLayerParity_tensor p hp_odd (hDM i.1 hi) (hDN (n - i.1) (Nat.sub_le n i.1))
      (hM i.1) (hN (n - i.1)) (hxM i.1 hi) (hxN (n - i.1) (Nat.sub_le n i.1)) (hFM i.1 hi) (hFN (n - i.1) (Nat.sub_le n i.1))
    rwa [show ((i.1 : ZMod 2) * σ + 1) + (((n - i.1 : ℕ) : ZMod 2) * σ + 1) + 1 = (n : ZMod 2) * σ + 1 from by
      calc _ = ((i.1 : ZMod 2) + ((n - i.1 : ℕ) : ZMod 2)) * σ + 1 + (1 + 1) := by ring
        _ = (n : ZMod 2) * σ + 1 := by rw [← Nat.cast_add, Nat.add_sub_of_le hi, zmod2_add_self, add_zero]] at hten
  exact hasLayerParity_conj hMN (commute_piMap hQ) eProd.symm
    (fun z ↦ eProd.injective (by rw [eProd.apply_symm_apply, heD, eProd.apply_symm_apply]))
    (fun z ↦ eProd.injective (by rw [eProd.apply_symm_apply, hex, eProd.apply_symm_apply])) hpi
theorem hasLayerParity_of_zero_equiv [FiniteDimensional K M] [FiniteDimensional K N] {p : ℕ}
    {DM xM : Module.End K M} {xN : Module.End K N} (hM : Commute DM xM) (e : M ≃ₗ[K] N)
    (heD : ∀ v, e (DM v) = 0) (hex : ∀ v, e (xM v) = xN (e v)) {ε : ZMod 2} (hP : HasParity p xN ε) : HasLayerParity p DM xM hM ε := by
  have h0comm : Commute (0 : Module.End K N) xN := Commute.zero_left _
  refine hasLayerParity_conj hM h0comm e heD hex fun c' hc1 _ d hd hne ↦ ?_
  by_cases hc1' : c' = 1
  · subst hc1'; rw [blockCount_conj _ _ bottomLayerZeroOneEquiv (bottomLayerZeroOneEquiv_map xN h0comm) d] at hne
    rw [hP d hd hne, Nat.cast_one, add_assoc, zmod2_add_self, add_zero]
  · exact absurd (blockCount_bottomLayerMap_zero_of_two_le xN h0comm (by omega) d) hne
theorem commute_tensor_jordanBlock (w c : ℕ) : Commute (LinearMap.lTensor (Fin w → K) (shift K c)) (LinearMap.rTensor (Fin c → K) (jordanBlock K w)) := by
  rw [Commute, SemiconjBy]; exact TensorProduct.ext' fun _ _ ↦ by simp
theorem lTensor_shift_pow_prime (p w c : ℕ) (hcp : c ≤ p) : (LinearMap.lTensor (Fin w → K) (shift K c)) ^ p = 0 := by
  have hpow : ∀ t, (LinearMap.lTensor (Fin w → K) (shift K c)) ^ t = LinearMap.lTensor (Fin w → K) (shift K c ^ t) := fun t ↦ by
    induction t with | zero => exact TensorProduct.ext' fun _ _ ↦ by simp | succ t ih => exact TensorProduct.ext' fun _ _ ↦ by rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; simp
  rw [hpow, shift_pow_eq_zero_of_le K hcp, LinearMap.lTensor_zero]
end LayerParityPrimitives

/-! ### 3. First-Layer Algebra `F1Alg K P` -/
@[expose] structure F1Alg (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R] (P : R →ₐ[K] R) where
  val : BottomLayer (P.toLinearMap - 1) 1

namespace F1Alg
variable {K R S : Type*} [Field K] [Ring R] [Algebra K R] [Ring S] [Algebra K S]
@[ext] theorem ext {P : R →ₐ[K] R} {x y : F1Alg K P} (h : x.val = y.val) : x = y := by cases x; cases y; congr
noncomputable instance (P : R →ₐ[K] R) : AddCommGroup (F1Alg K P) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩; nsmul n x := ⟨n • x.val⟩; zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _); nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _); zsmul_zero' _ := ext (zero_zsmul _); zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val); add_comm _ _ := ext (add_comm _ _); neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
noncomputable instance (P : R →ₐ[K] R) : Module K (F1Alg K P) where
  smul r x := ⟨r • x.val⟩; one_smul _ := ext (one_smul K _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _); zero_smul _ := ext (zero_smul K _)
noncomputable def ofFixed {P : R →ₐ[K] R} (x : R) (hx : (P.toLinearMap - 1) x = 0) : F1Alg K P := ⟨Submodule.Quotient.mk ⟨x, mem_layerNum_one hx⟩⟩
noncomputable instance (P : R →ₐ[K] R) : One (F1Alg K P) := ⟨ofFixed 1 (by simp)⟩
noncomputable instance (P : R →ₐ[K] R) : Mul (F1Alg K P) := ⟨fun x y ↦ ⟨verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P) x.val y.val⟩⟩
@[simp] theorem zero_val {P : R →ₐ[K] R} : (0 : F1Alg K P).val = 0 := rfl
@[simp] theorem add_val {P : R →ₐ[K] R} (x y : F1Alg K P) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val {P : R →ₐ[K] R} (x : F1Alg K P) : (-x).val = -x.val := rfl
@[simp] theorem sub_val {P : R →ₐ[K] R} (x y : F1Alg K P) : (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val {P : R →ₐ[K] R} (r : K) (x : F1Alg K P) : (r • x).val = r • x.val := rfl
@[simp] theorem mul_val {P : R →ₐ[K] R} (x y : F1Alg K P) : (x * y).val = verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P) x.val y.val := rfl
@[simp] theorem ofFixed_val {P : R →ₐ[K] R} (x : R) (hx : (P.toLinearMap - 1) x = 0) : (ofFixed x hx).val = Submodule.Quotient.mk ⟨x, mem_layerNum_one hx⟩ := rfl
@[simp] theorem one_val (P : R →ₐ[K] R) : (1 : F1Alg K P).val = Submodule.Quotient.mk ⟨1, mem_layerNum_one (by simp)⟩ := rfl
theorem ofFixed_mul_ofFixed {P : R →ₐ[K] R} {x y : R} (hx : (P.toLinearMap - 1) x = 0) (hy : (P.toLinearMap - 1) y = 0) : ofFixed x hx * ofFixed y hy = ofFixed (x * y) (by have hB := isUnipBilin_algMul P x y; rw [hx, hy] at hB; simpa using hB) :=
  ext (verPBilin11_mk (LinearMap.mul K R) (isUnipBilin_algMul P) _ _)
noncomputable instance (P : R →ₐ[K] R) : Ring (F1Alg K P) where
  left_distrib _ _ _ := ext (by simp [map_add]); right_distrib _ _ _ := ext (by simp [map_add]); zero_mul _ := ext (by simp); mul_zero _ := ext (by simp)
  one_mul x := ext <| by rw [mul_val, one_val]; rcases Submodule.Quotient.mk_surjective _ x.val with ⟨m, hm⟩; rw [← hm, verPBilin11_mk]; exact congrArg _ (Subtype.ext (one_mul m.1))
  mul_one x := ext <| by rw [mul_val, one_val]; rcases Submodule.Quotient.mk_surjective _ x.val with ⟨m, hm⟩; rw [← hm, verPBilin11_mk]; exact congrArg _ (Subtype.ext (mul_one m.1))
  mul_assoc x y z := ext <| verPBilin_assoc_111 (isUnipBilin_algMul P) (isUnipBilin_algMul P) (isUnipBilin_algMul P) (isUnipBilin_algMul P) (fun a b c ↦ mul_assoc a b c) x.val y.val z.val
theorem ofFixed_pow {P : R →ₐ[K] R} {x : R} (hx : (P.toLinearMap - 1) x = 0) : ∀ n : ℕ, ofFixed x hx ^ n = ofFixed (x ^ n) (by simp [map_pow, sub_eq_zero.mp hx]) := fun n ↦ by
  induction n with | zero => rw [pow_zero]; exact ext (congrArg _ (Subtype.ext (pow_zero x).symm)) | succ n ih => rw [pow_succ, ih, ofFixed_mul_ofFixed]; exact ext (congrArg _ (Subtype.ext (pow_succ x n).symm))
noncomputable instance {C : Type*} [CommRing C] [Algebra K C] (P : C →ₐ[K] C) : CommRing (F1Alg K P) where
  mul_comm x y := ext <| by
    rw [mul_val, mul_val]; rcases Submodule.Quotient.mk_surjective _ x.val with ⟨m, hm⟩; rcases Submodule.Quotient.mk_surjective _ y.val with ⟨n, hn⟩
    rw [← hm, ← hn, verPBilin11_mk, verPBilin11_mk]; exact congrArg _ (Subtype.ext (mul_comm m.1 n.1))
noncomputable instance (P : R →ₐ[K] R) : Algebra K (F1Alg K P) := Algebra.ofModule (fun _ _ _ ↦ ext (by simp)) (fun _ _ _ ↦ ext (by simp))
noncomputable def map {PR : R →ₐ[K] R} {PS : S →ₐ[K] S} (φ : R →ₐ[K] S) (hφ : ∀ x, φ (PR x) = PS (φ x)) : F1Alg K PR →ₐ[K] F1Alg K PS :=
  have hD : ∀ x, φ.toLinearMap ((PR.toLinearMap - 1) x) = (PS.toLinearMap - 1) (φ.toLinearMap x) := fun x ↦ by simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, Module.End.one_apply, map_sub, hφ]
  { toFun := fun z ↦ ⟨bottomLayerHom (PR.toLinearMap - 1) (PS.toLinearMap - 1) φ.toLinearMap hD 1 z.val⟩
    map_one' := ext <| by rw [one_val, one_val, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (map_one φ))
    map_mul' := fun x y ↦ ext <| verPBilin11_comp (isUnipBilin_algMul PR) (isUnipBilin_algMul PS) φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b) x.val y.val
    map_zero' := ext (by simp); map_add' := fun _ _ ↦ ext (by simp)
    commutes' := fun r ↦ ext <| by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_val, smul_val, one_val, one_val, map_smul, bottomLayerHom_mkQ]
      exact congrArg (r • ·) (congrArg _ (Subtype.ext (map_one φ))) }
@[simp] theorem map_ofFixed {PR : R →ₐ[K] R} {PS : S →ₐ[K] S} (φ : R →ₐ[K] S) (hφ : ∀ x, φ (PR x) = PS (φ x)) (x : R) (hx : (PR.toLinearMap - 1) x = 0) : map φ hφ (ofFixed x hx) = ofFixed (φ x) (by rw [sub_eq_zero]; simpa [← hφ] using congrArg φ (sub_eq_zero.mp hx)) := ext (bottomLayerHom_mkQ _ _ _ _ 1 _)
end F1Alg

/-! ### 4. Bundled `ℕ`-Graded Unipotent Algebras (`GradedUnipAlg`, `GradedUnipAlgHom`) -/
@[expose] structure GradedUnipAlg (K : Type u) [Field K] where
  carrier : Type v; [ring : Ring carrier]; [alg : Algebra K carrier]
  deg : ℕ → Submodule K carrier; [graded : GradedAlgebra deg]
  P : carrier →ₐ[K] carrier; map_deg : ∀ n (x : deg n), P x.1 ∈ deg n
attribute [instance] GradedUnipAlg.ring GradedUnipAlg.alg GradedUnipAlg.graded
@[expose] structure GradedUnipAlgHom {K : Type u} [Field K] (A : GradedUnipAlg.{u, v} K) (B : GradedUnipAlg.{u, w} K) where
  toAlgHom : A.carrier →ₐ[K] B.carrier; map_P : ∀ x, toAlgHom (A.P x) = B.P (toAlgHom x); map_deg : ∀ n (x : A.deg n), toAlgHom x.1 ∈ B.deg n

namespace GradedUnipAlg
variable {K : Type u} [Field K] (A : GradedUnipAlg.{u, v} K)
noncomputable def degProj (n : ℕ) : A.carrier →ₗ[K] A.deg n :=
  (DirectSum.component K ℕ (fun i ↦ A.deg i) n).comp (DirectSum.decomposeLinearEquiv A.deg).toLinearMap
@[simp] theorem degProj_subtype (n : ℕ) (x : A.deg n) : A.degProj n x.1 = x := by change (DirectSum.decompose A.deg x.1) n = x; rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
theorem degProj_of_ne {m n : ℕ} (hmn : m ≠ n) (x : A.deg m) : A.degProj n x.1 = 0 := by change (DirectSum.decompose A.deg x.1) n = 0; rw [DirectSum.decompose_coe]; exact DirectSum.of_eq_of_ne _ _ _ hmn.symm
def endDeg (n : ℕ) : Module.End K (A.deg n) where
  toFun x := ⟨A.P x.1, A.map_deg n x⟩; map_add' _ _ := Subtype.ext (map_add A.P _ _); map_smul' _ _ := Subtype.ext (map_smul A.P _ _)
@[simp] theorem endDeg_coe (n : ℕ) (x : A.deg n) : (A.endDeg n x : A.carrier) = A.P x.1 := rfl
theorem degProj_comm_algHom {A : GradedUnipAlg.{u, v} K} {B : GradedUnipAlg.{u, w} K} (φ : GradedUnipAlgHom A B) (n : ℕ) (z : A.carrier) : (B.degProj n (φ.toAlgHom z) : B.carrier) = φ.toAlgHom (A.degProj n z).1 := by
  induction z using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | homogeneous j xj =>
    by_cases hj : j = n
    · subst hj; rw [A.degProj_subtype]; exact congrArg Subtype.val (B.degProj_subtype j ⟨φ.toAlgHom xj.1, φ.map_deg j xj⟩)
    · rw [A.degProj_of_ne hj, ZeroMemClass.coe_zero, map_zero]; exact congrArg Subtype.val (B.degProj_of_ne hj ⟨φ.toAlgHom xj.1, φ.map_deg j xj⟩)
  | add _ _ hz₁ hz₂ => simp only [map_add, Submodule.coe_add, hz₁, hz₂]
theorem degProj_comm_sub_one (n : ℕ) (z : A.carrier) : A.degProj n ((A.P.toLinearMap - 1) z) = (A.endDeg n - 1) (A.degProj n z) := Subtype.ext <| by
  simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_sub, Submodule.coe_sub, endDeg_coe]
  exact congrArg (· - (A.degProj n z).1) (degProj_comm_algHom ⟨A.P, fun _ ↦ rfl, A.map_deg⟩ n z)
theorem subtype_comm_sub_one (n : ℕ) (x : A.deg n) : (A.deg n).subtype ((A.endDeg n - 1) x) = (A.P.toLinearMap - 1) ((A.deg n).subtype x) := rfl
noncomputable def subBL (n c : ℕ) : BottomLayer (A.endDeg n - 1) c →ₗ[K] BottomLayer (A.P.toLinearMap - 1) c :=
  bottomLayerHom (A.endDeg n - 1) (A.P.toLinearMap - 1) (A.deg n).subtype (A.subtype_comm_sub_one n) c
noncomputable def projBL (n c : ℕ) : BottomLayer (A.P.toLinearMap - 1) c →ₗ[K] BottomLayer (A.endDeg n - 1) c :=
  bottomLayerHom (A.P.toLinearMap - 1) (A.endDeg n - 1) (A.degProj n) (A.degProj_comm_sub_one n) c
@[simp] theorem projBL_subBL (n c : ℕ) (u : BottomLayer (A.endDeg n - 1) c) : A.projBL n c (A.subBL n c u) = u := by
  rcases Submodule.Quotient.mk_surjective _ u with ⟨x, rfl⟩; dsimp only [projBL, subBL]; rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (A.degProj_subtype n x.1))
theorem projBL_subBL_of_ne {m n : ℕ} (hmn : m ≠ n) (c : ℕ) (u : BottomLayer (A.endDeg m - 1) c) : A.projBL n c (A.subBL m c u) = 0 := by
  rcases Submodule.Quotient.mk_surjective _ u with ⟨x, rfl⟩; dsimp only [projBL, subBL]; rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ, Submodule.Quotient.mk_eq_zero]
  have h0 : A.degProj n ((A.deg m).subtype x.1) = 0 := A.degProj_of_ne hmn x.1; exact ⟨LinearMap.mem_ker.mpr (by rw [h0, map_zero]), ⟨0, by rw [map_zero, h0]⟩⟩
theorem subBL_injective (n c : ℕ) : Function.Injective (A.subBL n c) := Function.LeftInverse.injective (A.projBL_subBL n c)
noncomputable def mulBilin (a b : ℕ) : A.deg a →ₗ[K] A.deg b →ₗ[K] A.deg (a + b) :=
  LinearMap.mk₂ K (fun x y ↦ ⟨x.1 * y.1, SetLike.GradedMul.mul_mem x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))
theorem isUnipBilin_mul (a b : ℕ) : IsUnipBilin (A.endDeg a - 1) (A.endDeg b - 1) (A.endDeg (a + b) - 1) (A.mulBilin a b) :=
  fun x y ↦ Subtype.ext (isUnipBilin_algMul A.P x.1 y.1)
section Char3
variable [CharP K 3]
def IsHomogVer3 (d : ℕ) (par : Bool) (z : Ver3Alg K A.P) : Prop :=
  if par then ∃ u : BottomLayer (A.endDeg d - 1) 1, z = ⟨A.subBL d 1 u, 0⟩ else ∃ u : BottomLayer (A.endDeg d - 1) 2, z = ⟨0, A.subBL d 2 u⟩
theorem IsHomogVer3.zero (d : ℕ) (par : Bool) : A.IsHomogVer3 d par 0 := by cases par <;> exact ⟨0, Ver3Alg.ext (by simp) (by simp)⟩
theorem IsHomogVer3.add {A : GradedUnipAlg.{u, v} K} {d : ℕ} {par : Bool} {x y : Ver3Alg K A.P} (hx : A.IsHomogVer3 d par x) (hy : A.IsHomogVer3 d par y) : A.IsHomogVer3 d par (x + y) := by
  cases par <;> (rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩; exact ⟨u + v, Ver3Alg.ext (by simp) (by simp)⟩)
theorem IsHomogVer3.smul {A : GradedUnipAlg.{u, v} K} {d : ℕ} {par : Bool} {x : Ver3Alg K A.P} (c : K) (hx : A.IsHomogVer3 d par x) : A.IsHomogVer3 d par (c • x) := by
  cases par <;> (rcases hx with ⟨u, rfl⟩; exact ⟨c • u, Ver3Alg.ext (by simp) (by simp)⟩)
theorem IsHomogVer3.one : A.IsHomogVer3 0 true 1 :=
  ⟨Submodule.Quotient.mk ⟨⟨1, SetLike.GradedOne.one_mem⟩, mem_layerNum_one (Subtype.ext (by simp))⟩,
    Ver3Alg.ext (by rw [Ver3Alg.one_even, subBL, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (Ver3Alg.oneLayer_val A.P))) (by simp)⟩
theorem IsHomogVer3.mul {A : GradedUnipAlg.{u, v} K} {d₁ d₂ : ℕ} {p₁ p₂ : Bool} {x y : Ver3Alg K A.P} (hx : A.IsHomogVer3 d₁ p₁ x) (hy : A.IsHomogVer3 d₂ p₂ y) : A.IsHomogVer3 (d₁ + d₂) (p₁ == p₂) (x * y) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have hB := A.isUnipBilin_mul d₁ d₂; have hR := isUnipBilin_algMul A.P
  have hc : ∀ u v, (A.deg (d₁ + d₂)).subtype (A.mulBilin d₁ d₂ u v) = LinearMap.mul K A.carrier ((A.deg d₁).subtype u) ((A.deg d₂).subtype v) := fun _ _ ↦ rfl
  cases p₁ <;> cases p₂ <;> rcases hx with ⟨u, rfl⟩ <;> rcases hy with ⟨v, rfl⟩
  · exact ⟨ver3Bilin22 (A.mulBilin d₁ d₂) hB u v, Ver3Alg.ext (by simp only [Ver3Alg.mul_even, map_zero, zero_add]; exact (ver3Bilin22_comp hB hR _ (A.subtype_comm_sub_one d₁) _ (A.subtype_comm_sub_one d₂) _ (A.subtype_comm_sub_one (d₁ + d₂)) hc u v).symm) (by simp)⟩
  · exact ⟨verPBilinc1 3 (A.mulBilin d₁ d₂) hB (by decide) (by decide) u v, Ver3Alg.ext (by simp) (by simp only [Ver3Alg.mul_odd, map_zero, zero_add]; exact (verPBilinc1_comp 3 hB hR (by decide) (by decide) _ (A.subtype_comm_sub_one d₁) _ (A.subtype_comm_sub_one d₂) _ (A.subtype_comm_sub_one (d₁ + d₂)) hc u v).symm)⟩
  · exact ⟨verPBilin1c 3 (A.mulBilin d₁ d₂) hB (by decide) (by decide) u v, Ver3Alg.ext (by simp) (by simp only [Ver3Alg.mul_odd, map_zero, add_zero]; exact (verPBilin1c_comp 3 hB hR (by decide) (by decide) _ (A.subtype_comm_sub_one d₁) _ (A.subtype_comm_sub_one d₂) _ (A.subtype_comm_sub_one (d₁ + d₂)) hc u v).symm)⟩
  · exact ⟨verPBilin11 (A.mulBilin d₁ d₂) hB u v, Ver3Alg.ext (by simp only [Ver3Alg.mul_even, map_zero, add_zero]; exact (verPBilin11_comp hB hR _ (A.subtype_comm_sub_one d₁) _ (A.subtype_comm_sub_one d₂) _ (A.subtype_comm_sub_one (d₁ + d₂)) hc u v).symm) (by simp)⟩
private lemma projBL_comp_subtype {A₁ A₂ A : GradedUnipAlg K} {d₁ d₂ d c : ℕ} (m : A₁.deg d₁ ⊗[K] A₂.deg d₂ →ₗ[K] A.deg d) (hmD : ∀ z, m (tensorDiff (A₁.endDeg d₁ - 1) (A₂.endDeg d₂ - 1) z) = (A.endDeg d - 1) (m z)) (z : BottomLayer (tensorDiff (A₁.endDeg d₁ - 1) (A₂.endDeg d₂ - 1)) c) : A.projBL d c (bottomLayerHom _ _ ((A.deg d).subtype.comp m) (fun w ↦ by rw [LinearMap.comp_apply, hmD]; rfl) c z) = bottomLayerHom _ _ m hmD c z := by
  rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩; dsimp only [projBL]; simp only [bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (A.degProj_subtype d (m x.1)))
section MulCompat
variable {A₁ A₂ A : GradedUnipAlg K} (φ₁ : A₁.carrier →ₐ[K] A.carrier) (hφ₁P : ∀ x, φ₁ (A₁.P x) = A.P (φ₁ x))
  (φ₂ : A₂.carrier →ₐ[K] A.carrier) (hφ₂P : ∀ y, φ₂ (A₂.P y) = A.P (φ₂ y)) {d₁ d₂ d : ℕ} (m : A₁.deg d₁ ⊗[K] A₂.deg d₂ →ₗ[K] A.deg d)
  (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : A.carrier) = φ₁ x.1 * φ₂ y.1) (hmD : ∀ z, m (tensorDiff (A₁.endDeg d₁ - 1) (A₂.endDeg d₂ - 1) z) = (A.endDeg d - 1) (m z))
theorem projBL_mul_even_even (u : BottomLayer (A₁.endDeg d₁ - 1) 1) (v : BottomLayer (A₂.endDeg d₂ - 1) 1) : A.projBL d 1 ((Ver3Alg.map φ₁ hφ₁P ⟨A₁.subBL d₁ 1 u, 0⟩ * Ver3Alg.map φ₂ hφ₂P ⟨A₂.subBL d₂ 1 v, 0⟩).even) = bottomLayerHom _ _ m hmD 1 (ver3TensorMap₁ _ _ (u ⊗ₜ[K] v, 0)) := by
  rw [← projBL_comp_subtype m hmD]; congr 1
  simp only [Ver3Alg.mul_even, Ver3Alg.map_even, Ver3Alg.map_odd, map_zero, add_zero, ver3TensorMap₁_apply, TensorProduct.lift.tmul, subBL, ← LinearMap.comp_apply, bottomLayerHom_comp]
  exact (verPBilin11_comp (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul A.P) (φ₁.toLinearMap.comp (A₁.deg d₁).subtype) _ (φ₂.toLinearMap.comp (A₂.deg d₂).subtype) _ ((A.deg d).subtype.comp m) _ hm_val u v).symm
theorem projBL_mul_odd_odd (u : BottomLayer (A₁.endDeg d₁ - 1) 2) (v : BottomLayer (A₂.endDeg d₂ - 1) 2) : A.projBL d 1 ((Ver3Alg.map φ₁ hφ₁P ⟨0, A₁.subBL d₁ 2 u⟩ * Ver3Alg.map φ₂ hφ₂P ⟨0, A₂.subBL d₂ 2 v⟩).even) = bottomLayerHom _ _ m hmD 1 (ver3TensorMap₁ _ _ (0, u ⊗ₜ[K] v)) := by
  rw [← projBL_comp_subtype m hmD]; congr 1
  simp only [Ver3Alg.mul_even, Ver3Alg.map_even, Ver3Alg.map_odd, map_zero, zero_add, ver3TensorMap₁_apply, TensorProduct.lift.tmul, subBL, ← LinearMap.comp_apply, bottomLayerHom_comp]
  exact (ver3Bilin22_comp (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul A.P) (φ₁.toLinearMap.comp (A₁.deg d₁).subtype) _ (φ₂.toLinearMap.comp (A₂.deg d₂).subtype) _ ((A.deg d).subtype.comp m) _ hm_val u v).symm
theorem projBL_mul_even_odd (u : BottomLayer (A₁.endDeg d₁ - 1) 1) (v : BottomLayer (A₂.endDeg d₂ - 1) 2) : A.projBL d 2 ((Ver3Alg.map φ₁ hφ₁P ⟨A₁.subBL d₁ 1 u, 0⟩ * Ver3Alg.map φ₂ hφ₂P ⟨0, A₂.subBL d₂ 2 v⟩).odd) = bottomLayerHom _ _ m hmD 2 (ver3TensorMap₂ _ _ (u ⊗ₜ[K] v, 0)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; rw [← projBL_comp_subtype m hmD]; congr 1
  simp only [Ver3Alg.mul_odd, Ver3Alg.map_even, Ver3Alg.map_odd, map_zero, add_zero, ver3TensorMap₂_apply, TensorProduct.lift.tmul, subBL, ← LinearMap.comp_apply, bottomLayerHom_comp]
  exact (verPBilin1c_comp 3 (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul A.P) (by decide) (by decide) (φ₁.toLinearMap.comp (A₁.deg d₁).subtype) _ (φ₂.toLinearMap.comp (A₂.deg d₂).subtype) _ ((A.deg d).subtype.comp m) _ hm_val u v).symm
theorem projBL_mul_odd_even (u : BottomLayer (A₁.endDeg d₁ - 1) 2) (v : BottomLayer (A₂.endDeg d₂ - 1) 1) : A.projBL d 2 ((Ver3Alg.map φ₁ hφ₁P ⟨0, A₁.subBL d₁ 2 u⟩ * Ver3Alg.map φ₂ hφ₂P ⟨A₂.subBL d₂ 1 v, 0⟩).odd) = bottomLayerHom _ _ m hmD 2 (ver3TensorMap₂ _ _ (0, u ⊗ₜ[K] v)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; rw [← projBL_comp_subtype m hmD]; congr 1
  simp only [Ver3Alg.mul_odd, Ver3Alg.map_even, Ver3Alg.map_odd, map_zero, zero_add, ver3TensorMap₂_apply, TensorProduct.lift.tmul, subBL, ← LinearMap.comp_apply, bottomLayerHom_comp]
  exact (verPBilinc1_comp 3 (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul A.P) (by decide) (by decide) (φ₁.toLinearMap.comp (A₁.deg d₁).subtype) _ (φ₂.toLinearMap.comp (A₂.deg d₂).subtype) _ ((A.deg d).subtype.comp m) _ hm_val u v).symm
end MulCompat
noncomputable def ver3Proj₁ (n : ℕ) {D : Module.End K (A.deg n)} (hD : ∀ x, (A.endDeg n - 1) x = D x) : Ver3Alg K A.P →ₗ[K] BottomLayer D 1 :=
  (bottomLayerHom (A.endDeg n - 1) D LinearMap.id hD 1).comp ((A.projBL n 1).comp ⟨⟨Ver3Alg.even, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
noncomputable def ver3Proj₂ (n : ℕ) {D : Module.End K (A.deg n)} (hD : ∀ x, (A.endDeg n - 1) x = D x) : Ver3Alg K A.P →ₗ[K] BottomLayer D 2 :=
  (bottomLayerHom (A.endDeg n - 1) D LinearMap.id hD 2).comp ((A.projBL n 2).comp ⟨⟨Ver3Alg.odd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
theorem ver3Proj₁_mk_homog (n : ℕ) {D : Module.End K (A.deg n)} (hD : ∀ x, (A.endDeg n - 1) x = D x) (u : A.deg n) (hu : u.1 ∈ layerNum (A.P.toLinearMap - 1) 1) (hu' : u ∈ layerNum D 1) (w) : A.ver3Proj₁ n hD ⟨Submodule.Quotient.mk ⟨u.1, hu⟩, w⟩ = Submodule.Quotient.mk ⟨u, hu'⟩ := by
  dsimp only [ver3Proj₁, projBL, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (A.degProj_subtype n u))
theorem ver3Proj₂_mk_homog (n : ℕ) {D : Module.End K (A.deg n)} (hD : ∀ x, (A.endDeg n - 1) x = D x) (w) (u : A.deg n) (hu : u.1 ∈ layerNum (A.P.toLinearMap - 1) 2) (hu' : u ∈ layerNum D 2) : A.ver3Proj₂ n hD ⟨w, Submodule.Quotient.mk ⟨u.1, hu⟩⟩ = Submodule.Quotient.mk ⟨u, hu'⟩ := by
  dsimp only [ver3Proj₂, projBL, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (A.degProj_subtype n u))
theorem ver3Proj₁_natural {A₁ : GradedUnipAlg.{u, v} K} {A₂ : GradedUnipAlg.{u, w} K} (φ : GradedUnipAlgHom A₁ A₂) (n : ℕ)
    {D₁ : Module.End K (A₁.deg n)} (hD₁ : ∀ x, (A₁.endDeg n - 1) x = D₁ x) {D₂ : Module.End K (A₂.deg n)} (hD₂ : ∀ y, (A₂.endDeg n - 1) y = D₂ y)
    (f : A₁.deg n →ₗ[K] A₂.deg n) (hf : ∀ x, (f x : A₂.carrier) = φ.toAlgHom x.1) (hfD : ∀ x, f (D₁ x) = D₂ (f x)) (z : Ver3Alg K A₁.P) :
    bottomLayerHom D₁ D₂ f hfD 1 (A₁.ver3Proj₁ n hD₁ z) = A₂.ver3Proj₁ n hD₂ (Ver3Alg.map φ.toAlgHom φ.map_P z) := by
  dsimp only [ver3Proj₁, projBL, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; rw [Ver3Alg.map_even]
  rcases Submodule.Quotient.mk_surjective _ z.even with ⟨u, hu⟩; rw [← hu]; simp only [bottomLayerHom_mkQ]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_)); change (f (A₁.degProj n u.1) : A₂.carrier) = _; rw [hf]; exact (degProj_comm_algHom φ n u.1).symm
theorem ver3Proj₂_natural {A₁ : GradedUnipAlg.{u, v} K} {A₂ : GradedUnipAlg.{u, w} K} (φ : GradedUnipAlgHom A₁ A₂) (n : ℕ)
    {D₁ : Module.End K (A₁.deg n)} (hD₁ : ∀ x, (A₁.endDeg n - 1) x = D₁ x) {D₂ : Module.End K (A₂.deg n)} (hD₂ : ∀ y, (A₂.endDeg n - 1) y = D₂ y)
    (f : A₁.deg n →ₗ[K] A₂.deg n) (hf : ∀ x, (f x : A₂.carrier) = φ.toAlgHom x.1) (hfD : ∀ x, f (D₁ x) = D₂ (f x)) (z : Ver3Alg K A₁.P) :
    bottomLayerHom D₁ D₂ f hfD 2 (A₁.ver3Proj₂ n hD₁ z) = A₂.ver3Proj₂ n hD₂ (Ver3Alg.map φ.toAlgHom φ.map_P z) := by
  dsimp only [ver3Proj₂, projBL, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; rw [Ver3Alg.map_odd]
  rcases Submodule.Quotient.mk_surjective _ z.odd with ⟨u, hu⟩; rw [← hu]; simp only [bottomLayerHom_mkQ]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_)); change (f (A₁.degProj n u.1) : A₂.carrier) = _; rw [hf]; exact (degProj_comm_algHom φ n u.1).symm
end Char3
end GradedUnipAlg

/-! ### 5. Graded Exponential Algebra Functors (`ExpAlgData`) & Radical-Splitting Engine -/
@[expose] structure ExpAlgData (K : Type u) [Field K]
    (Alg : ∀ (M : Type u) [AddCommGroup M] [Module K M], Type u)
    [∀ (M : Type u) [AddCommGroup M] [Module K M], Ring (Alg M)]
    [∀ (M : Type u) [AddCommGroup M] [Module K M], Algebra K (Alg M)] where
  deg : ∀ (M : Type u) [AddCommGroup M] [Module K M], ℕ → Submodule K (Alg M)
  finiteDimensional_deg : ∀ (M : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M] (n : ℕ), FiniteDimensional K (deg M n)
  one_mem_deg_zero : ∀ (M : Type u) [AddCommGroup M] [Module K M], (1 : Alg M) ∈ deg M 0
  mul_mem_deg : ∀ {M : Type u} [AddCommGroup M] [Module K M] {m n : ℕ} {a b : Alg M}, a ∈ deg M m → b ∈ deg M n → a * b ∈ deg M (m + n)
  algMap : ∀ {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N], (M →ₗ[K] N) → (Alg M →ₐ[K] Alg N)
  algMap_id : ∀ (M : Type u) [AddCommGroup M] [Module K M], algMap (LinearMap.id : M →ₗ[K] M) = AlgHom.id K (Alg M)
  algMap_comp : ∀ {M N P : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] (g : N →ₗ[K] P) (f : M →ₗ[K] N),
    algMap (g.comp f) = (algMap g).comp (algMap f)
  algMap_mem_deg : ∀ {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) {n : ℕ} {x : Alg M}, x ∈ deg M n → algMap f x ∈ deg N n
  algMap_zero_of_pos : ∀ {M : Type u} [AddCommGroup M] [Module K M] {d : ℕ} {z : Alg M}, z ∈ deg M d → 1 ≤ d → algMap (0 : M →ₗ[K] M) z = 0
  degZeroEquiv : ∀ (M : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M], deg M 0 ≃ₗ[K] K
  degZeroEquiv_symm_apply : ∀ (M : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M] (c : K), (degZeroEquiv M).symm c = c • ⟨1, one_mem_deg_zero M⟩
  prodEquiv : ∀ (M N : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N] (n : ℕ),
    (∀ i : Fin (n + 1), deg M i.1 ⊗[K] deg N (n - i.1)) ≃ₗ[K] deg (M × N) n
  prodEquiv_single : ∀ {M N : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (n : ℕ) (i : Fin (n + 1)) (u : deg M i.1) (v : deg N (n - i.1)),
    (prodEquiv M N n (LinearMap.single K _ i (u ⊗ₜ[K] v)) : Alg (M × N)) = algMap (LinearMap.inl K M N) u.1 * algMap (LinearMap.inr K M N) v.1

namespace ExpAlgData
variable {K : Type u} [Field K] {Alg : ∀ (M : Type u) [AddCommGroup M] [Module K M], Type u}
  [∀ (M : Type u) [AddCommGroup M] [Module K M], Ring (Alg M)] [∀ (M : Type u) [AddCommGroup M] [Module K M], Algebra K (Alg M)]
  (F : ExpAlgData K Alg) {M N P : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
instance instFiniteDimensionalDeg (M : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M] (n : ℕ) : FiniteDimensional K (F.deg M n) := F.finiteDimensional_deg M n
def hom (n : ℕ) (f : M →ₗ[K] N) : F.deg M n →ₗ[K] F.deg N n where
  toFun x := ⟨F.algMap f x.1, F.algMap_mem_deg f x.2⟩; map_add' _ _ := Subtype.ext (map_add _ _ _); map_smul' _ _ := Subtype.ext (map_smul _ _ _)
@[simp] theorem hom_coe (n : ℕ) (f : M →ₗ[K] N) (x : F.deg M n) : (F.hom n f x : Alg N) = F.algMap f x.1 := rfl
theorem hom_id (n : ℕ) : F.hom n (LinearMap.id : M →ₗ[K] M) = LinearMap.id := LinearMap.ext fun _ ↦ Subtype.ext (by rw [hom_coe, F.algMap_id, AlgHom.id_apply]; rfl)
theorem hom_one (n : ℕ) : F.hom n (1 : Module.End K M) = 1 := by simpa [Module.End.one_eq_id] using F.hom_id (M := M) n
theorem hom_comp (n : ℕ) (g : N →ₗ[K] P) (f : M →ₗ[K] N) : F.hom n (g.comp f) = (F.hom n g).comp (F.hom n f) := LinearMap.ext fun _ ↦ Subtype.ext (by simp [hom_coe, F.algMap_comp])
theorem hom_mul (n : ℕ) (g f : Module.End K M) : F.hom n (g * f) = F.hom n g * F.hom n f := F.hom_comp n g f
theorem hom_pow (n : ℕ) (f : Module.End K M) (k : ℕ) : F.hom n (f ^ k) = F.hom n f ^ k := by
  induction k with | zero => rw [pow_zero, pow_zero, F.hom_one] | succ k ih => rw [pow_succ, pow_succ, F.hom_mul, ih]
def mapEquiv (n : ℕ) (e : M ≃ₗ[K] N) : F.deg M n ≃ₗ[K] F.deg N n :=
  LinearEquiv.ofLinear (F.hom n e.toLinearMap) (F.hom n e.symm.toLinearMap)
    (by rw [← F.hom_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, F.hom_id])
    (by rw [← F.hom_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, F.hom_id])
@[simp] theorem mapEquiv_coe (n : ℕ) (e : M ≃ₗ[K] N) (x : F.deg M n) : (F.mapEquiv n e x : Alg N) = F.algMap e.toLinearMap x.1 := rfl
theorem mapEquiv_conj {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ v, e (f v) = g (e v)) (n : ℕ) (x : F.deg M n) : F.mapEquiv n e (F.hom n f x) = F.hom n g (F.mapEquiv n e x) := Subtype.ext <| by simp only [mapEquiv_coe, hom_coe, ← AlgHom.comp_apply, ← F.algMap_comp]; congr 2; exact LinearMap.ext he
theorem mapEquiv_conj_sub_one {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ v, e (f v) = g (e v)) (n : ℕ) (x : F.deg M n) : F.mapEquiv n e ((F.hom n f - 1) x) = (F.hom n g - 1) (F.mapEquiv n e x) := by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, F.mapEquiv_conj e he n]
def cast {a b : ℕ} (h : a = b) : F.deg M a ≃ₗ[K] F.deg M b := LinearEquiv.ofEq _ _ (congrArg (F.deg M) h)
@[simp] theorem cast_coe {a b : ℕ} (h : a = b) (x : F.deg M a) : (F.cast h x : Alg M) = x.1 := by subst h; rfl
def mul (a b : ℕ) : F.deg M a →ₗ[K] F.deg M b →ₗ[K] F.deg M (a + b) :=
  LinearMap.mk₂ K (fun x y ↦ ⟨x.1 * y.1, F.mul_mem_deg x.2 y.2⟩) (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))
@[simp] theorem mul_coe (a b : ℕ) (x : F.deg M a) (y : F.deg M b) : (F.mul a b x y : Alg M) = x.1 * y.1 := rfl
theorem commute_diff {D x : Module.End K M} (hDx : Commute D x) (n : ℕ) : Commute (F.hom n (1 + D) - 1) (F.hom n x) :=
  Commute.sub_left (by rw [Commute, SemiconjBy, ← F.hom_mul, ← F.hom_mul, (Commute.add_left (Commute.one_left x) hDx).eq]) (Commute.one_left _)
theorem one_add_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] {D : Module.End K M} (hD : D ^ p = 0) (n : ℕ) : (F.hom n (1 + D) - 1) ^ p = 0 := by
  have h1D : (1 + D) ^ p = 1 := sub_eq_zero.mp ((by simpa [pow_one] using (sub_one_pow_prime_pow (K := K) p (1 + D) 1).symm).trans hD)
  rw [← pow_one p, sub_one_pow_prime_pow p _ 1, pow_one, ← F.hom_pow, h1D, F.hom_one, sub_self]
theorem isUnipotent_hom (p : ℕ) [Fact p.Prime] [CharP K p] {x : Module.End K M} (hx : IsUnipotent x) (n : ℕ) : IsUnipotent (F.hom n x) := by
  obtain ⟨k, hk⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p).mp hx
  exact ⟨p ^ k, by rw [sub_one_pow_prime_pow p _ k, ← F.hom_pow, hk, F.hom_one, sub_self]⟩
theorem prodEquiv_naturality {M' N' : Type u} [FiniteDimensional K M] [FiniteDimensional K N] [AddCommGroup M'] [Module K M'] [FiniteDimensional K M'] [AddCommGroup N'] [Module K N'] [FiniteDimensional K N'] (f : M →ₗ[K] M') (g : N →ₗ[K] N') (n : ℕ) (z : ∀ i : Fin (n + 1), F.deg M i.1 ⊗[K] F.deg N (n - i.1)) : F.hom n (LinearMap.prodMap f g) (F.prodEquiv M N n z) = F.prodEquiv M' N' n (LinearMap.piMap (fun i : Fin (n + 1) ↦ TensorProduct.map (F.hom i.1 f) (F.hom (n - i.1) g)) z) := by
  conv_lhs => rw [pi_sum_single (K := K) z, map_sum, map_sum]
  conv_rhs => rw [pi_sum_single (K := K) z, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show LinearMap.piMap (fun t : Fin (n + 1) ↦ TensorProduct.map (F.hom t.1 f) (F.hom (n - t.1) g)) (LinearMap.single K _ i (z i)) =
      LinearMap.single K _ i (TensorProduct.map (F.hom i.1 f) (F.hom (n - i.1) g) (z i)) from funext fun j ↦ by
        by_cases h : j = i; · subst h; simp [LinearMap.piMap]; · simp [LinearMap.piMap, Pi.single_eq_of_ne h]]
  induction z i using TensorProduct.inductionOn with
  | tmul u v =>
    apply Subtype.ext; rw [hom_coe, F.prodEquiv_single, map_mul, TensorProduct.map_tmul, F.prodEquiv_single]
    congr 1 <;> (rw [← AlgHom.comp_apply, ← F.algMap_comp, hom_coe, ← AlgHom.comp_apply, ← F.algMap_comp]; congr 2; exact LinearMap.ext fun _ ↦ by simp)
  | add _ _ ha hb => simp only [map_add, ha, hb]
theorem prodEquiv_diff [FiniteDimensional K M] [FiniteDimensional K N] (DM : Module.End K M) (DN : Module.End K N) (n : ℕ) (z : ∀ i : Fin (n + 1), F.deg M i.1 ⊗[K] F.deg N (n - i.1)) : (F.hom n (1 + LinearMap.prodMap DM DN) - 1) (F.prodEquiv M N n z) =
      F.prodEquiv M N n (LinearMap.piMap (fun i : Fin (n + 1) ↦ tensorDiff (F.hom i.1 (1 + DM) - 1) (F.hom (n - i.1) (1 + DN) - 1)) z) := by
  rw [LinearMap.sub_apply, Module.End.one_apply, show (1 + LinearMap.prodMap DM DN : Module.End K (M × N)) = LinearMap.prodMap (1 + DM) (1 + DN) from LinearMap.ext fun ⟨_, _⟩ ↦ by simp,
    F.prodEquiv_naturality, ← map_sub]; congr 1; funext i; simp [LinearMap.piMap, tensorDiff]
def SingleBlockSubOne (p : ℕ) : Prop :=
  ∀ (a : ℕ), 1 ≤ a → a ≤ p → ∀ (ρ : Module.End K (Fin a → K)), IsInRad p (shift K a) (shift K a) ρ →
    ∀ n : ℕ, IsNegligible (F.hom n (1 + shift K a) - 1) (F.hom n (1 + shift K a) - 1) (F.hom n (1 + ρ) - 1)
def SingleBlockMap (p : ℕ) : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module K N] [FiniteDimensional K N] {a : ℕ}, 1 ≤ a → a ≤ p →
    ∀ {DN : Module.End K N}, DN ^ p = 0 → ∀ {T : (Fin a → K) →ₗ[K] N}, IsInRad p (shift K a) DN T →
      ∀ {m : ℕ}, 1 ≤ m → IsNegligible (F.hom m (1 + shift K a) - 1) (F.hom m (1 + DN) - 1) (F.hom m T)
private lemma prodMap_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) {f : Module.End K M} {g : Module.End K N}
    (hf : ∀ i, IsNegligible (F.hom i (1 + DM) - 1) (F.hom i (1 + DM) - 1) (F.hom i f - 1))
    (hg : ∀ j, IsNegligible (F.hom j (1 + DN) - 1) (F.hom j (1 + DN) - 1) (F.hom j g - 1)) (n : ℕ) :
    IsNegligible (F.hom n (1 + LinearMap.prodMap DM DN) - 1) (F.hom n (1 + LinearMap.prodMap DM DN) - 1) (F.hom n (LinearMap.prodMap f g) - 1) := by
  let DP := fun i : Fin (n + 1) ↦ tensorDiff (F.hom i.1 (1 + DM) - 1) (F.hom (n - i.1) (1 + DN) - 1)
  let G := fun i : Fin (n + 1) ↦ TensorProduct.map (F.hom i.1 f) (F.hom (n - i.1) g) - 1
  have hG : ∀ i, IsNegligible (DP i) (DP i) (G i) := fun i ↦ by
    have hgc : ∀ v, F.hom (n - i.1) g (F.hom (n - i.1) (1 + DN) v) = F.hom (n - i.1) (1 + DN) (F.hom (n - i.1) g v) := fun v ↦ by
      have h := (hg (n - i.1)).1 v; simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at h
      rw [← sub_eq_zero]; calc _ = (F.hom (n - i.1) g (F.hom (n - i.1) (1 + DN) v) - F.hom (n - i.1) (1 + DN) v - (F.hom (n - i.1) g v - v)) -
        (F.hom (n - i.1) (1 + DN) (F.hom (n - i.1) g v) - F.hom (n - i.1) g v - (F.hom (n - i.1) (1 + DN) v - v)) := by abel
        _ = 0 := sub_eq_zero.mpr h
    rw [show G i = (LinearMap.rTensor (F.deg N (n - i.1)) (F.hom i.1 f - 1)).comp (LinearMap.lTensor (F.deg M i.1) (F.hom (n - i.1) g)) + LinearMap.lTensor (F.deg M i.1) (F.hom (n - i.1) g - 1) from
      TensorProduct.ext' fun _ _ ↦ by simp only [G, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, Module.End.one_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel]
    exact isNegligible_add (isNegligible_comp_right (isNegligible_tensor_right p (F.one_add_sub_one_pow_prime p hDN (n - i.1)) (hf i.1)) fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul _ _ => simp only [DP, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel, TensorProduct.map_tmul, LinearMap.lTensor_tmul, map_sub, hgc]
      | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]) (isNegligible_tensor_left p (F.one_add_sub_one_pow_prime p hDM i.1) (hg (n - i.1)))
  have hpi : IsNegligible (LinearMap.piMap DP) (LinearMap.piMap DP) (LinearMap.piMap G) := isNegligible_pi_of_blocks fun i j ↦ by
    by_cases hji : j = i
    · subst hji; convert hG j; exact LinearMap.ext fun _ ↦ by simp [LinearMap.piMap]
    · convert isNegligible_zero (DP i) (DP j); exact LinearMap.ext fun _ ↦ by simp [LinearMap.piMap, Pi.single_eq_of_ne hji]
  rw [show F.hom n (LinearMap.prodMap f g) - 1 = (F.prodEquiv M N n).conj (LinearMap.piMap G) from LinearMap.ext fun v ↦ by
    obtain ⟨z, rfl⟩ := (F.prodEquiv M N n).surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.sub_apply, Module.End.one_apply]
    rw [F.prodEquiv_naturality, ← map_sub]; rfl]
  exact isNegligible_conj (F.prodEquiv M N n) (fun w ↦ (F.prodEquiv_diff DM DN n w).symm) hpi
private lemma offDiag_block_formula [FiniteDimensional K M] [FiniteDimensional K N] (T : M →ₗ[K] N) (n : ℕ) (i : Fin (n + 1)) (u : F.deg M i.1) (v : F.deg N (n - i.1)) : let eMM := F.prodEquiv M M i.1
    F.hom n (leftShear T) (F.prodEquiv M N n (LinearMap.single K _ i (u ⊗ₜ[K] v))) =
      ∑ k : Fin (i.1 + 1), F.prodEquiv M N n (LinearMap.single K _ ⟨k.1, by omega⟩
        ((LinearMap.lTensor (F.deg M k.1) ((F.cast (by omega : i.1 - k.1 + (n - i.1) = n - k.1)).toLinearMap.comp (TensorProduct.lift (F.mul (i.1 - k.1) (n - i.1))))).comp
          ((TensorProduct.assoc K (F.deg M k.1) (F.deg N (i.1 - k.1)) (F.deg N (n - i.1))).toLinearMap.comp
            (LinearMap.rTensor (F.deg N (n - i.1)) (LinearMap.lTensor (F.deg M k.1) (F.hom (i.1 - k.1) T))))
          (((eMM.symm (F.hom i.1 (LinearMap.prod LinearMap.id LinearMap.id) u)) k) ⊗ₜ[K] v))) := by
  intro eMM; apply Subtype.ext; rw [hom_coe, F.prodEquiv_single, map_mul, AddSubmonoidClass.coe_finsetSum]
  have h1 : F.algMap (leftShear T) (F.algMap (LinearMap.inl K M N) u.1) = (F.hom i.1 (LinearMap.prodMap LinearMap.id T) (F.hom i.1 (LinearMap.prod LinearMap.id LinearMap.id) u) : Alg (M × N)) := by
    rw [hom_coe, hom_coe, ← AlgHom.comp_apply, ← F.algMap_comp, ← AlgHom.comp_apply, ← F.algMap_comp]; congr 2; exact LinearMap.ext fun _ ↦ Prod.ext rfl (by simp [leftShear])
  have h2 : F.algMap (leftShear T) (F.algMap (LinearMap.inr K M N) v.1) = F.algMap (LinearMap.inr K M N) v.1 := by
    rw [← AlgHom.comp_apply, ← F.algMap_comp]; congr 2; exact LinearMap.ext fun _ ↦ Prod.ext rfl (by simp [leftShear])
  have hu : F.hom i.1 (LinearMap.prod LinearMap.id LinearMap.id) u = ∑ k : Fin (i.1 + 1), eMM (LinearMap.single K _ k (eMM.symm (F.hom i.1 (LinearMap.prod LinearMap.id LinearMap.id) u) k)) := by
    conv_lhs => rw [← eMM.apply_symm_apply (F.hom i.1 _ u), pi_sum_single (K := K) (eMM.symm _), map_sum]
  rw [h1, h2]; conv_lhs => rw [hu, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [F.prodEquiv_naturality]
  rw [show LinearMap.piMap (fun t : Fin (i.1 + 1) ↦ TensorProduct.map (F.hom t.1 LinearMap.id) (F.hom (i.1 - t.1) T)) (LinearMap.single K _ k _) =
      LinearMap.single K _ k (LinearMap.lTensor (F.deg M k.1) (F.hom (i.1 - k.1) T) (eMM.symm (F.hom i.1 (LinearMap.prod LinearMap.id LinearMap.id) u) k)) from
      funext fun j ↦ by by_cases h : j = k; · subst h; simp [LinearMap.piMap, LinearMap.lTensor, F.hom_id]; · simp [LinearMap.piMap, Pi.single_eq_of_ne h]]
  set w := eMM.symm (F.hom i.1 (LinearMap.prod LinearMap.id LinearMap.id) u) k
  induction w using TensorProduct.inductionOn with
  | tmul u₁ u₂ => simp only [LinearMap.lTensor_tmul, F.prodEquiv_single, LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, LinearEquiv.coe_coe, TensorProduct.lift.tmul, cast_coe, mul_coe, hom_coe]; rw [mul_assoc, ← map_mul]
  | add _ _ ha hb => simp only [map_add, TensorProduct.add_tmul, Submodule.coe_add, add_mul, ha, hb]
private lemma offDiag_coprod_top [FiniteDimensional K M] (m : ℕ) (u : F.deg M m) : (F.prodEquiv M M m).symm (F.hom m (LinearMap.prod LinearMap.id LinearMap.id) u) ⟨m, Nat.lt_succ_self m⟩ =
      u ⊗ₜ[K] (⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero M⟩ : F.deg M (m - m)) := by
  let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id; let eMM := F.prodEquiv M M m
  have h1 : F.hom m (LinearMap.fst K M M) (F.hom m diagM u) = u := by
    rw [← LinearMap.comp_apply, ← F.hom_comp, show (LinearMap.fst K M M).comp diagM = LinearMap.id from LinearMap.ext fun _ ↦ rfl, F.hom_id]; rfl
  have hsum : F.hom m diagM u = ∑ k : Fin (m + 1), eMM (LinearMap.single K _ k (eMM.symm (F.hom m diagM u) k)) := by
    conv_lhs => rw [← eMM.apply_symm_apply (F.hom m diagM u), pi_sum_single (K := K) (eMM.symm _), map_sum]
  have hkill : ∀ k : Fin (m + 1), k.1 < m → F.hom m (LinearMap.fst K M M) (eMM (LinearMap.single K _ k (eMM.symm (F.hom m diagM u) k))) = 0 := fun k hk ↦ by
    induction (eMM.symm (F.hom m diagM u) k) using TensorProduct.inductionOn with
    | tmul _ u₂ =>
      apply Subtype.ext; rw [hom_coe, F.prodEquiv_single, map_mul, ZeroMemClass.coe_zero]
      rw [show F.algMap (LinearMap.fst K M M) (F.algMap (LinearMap.inr K M M) u₂.1) = 0 by
        rw [← AlgHom.comp_apply, ← F.algMap_comp, show (LinearMap.fst K M M).comp (LinearMap.inr K M M) = 0 from LinearMap.ext fun _ ↦ rfl]; exact F.algMap_zero_of_pos u₂.2 (by omega), mul_zero]
    | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
  have h0 : ∀ y : F.deg M (m - m), ∃ c : K, y = c • ⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero M⟩ := fun y ↦ by
    let y0 : F.deg M 0 := F.cast (Nat.sub_self m) y; refine ⟨F.degZeroEquiv M y0, Subtype.ext ?_⟩
    simpa [y0] using congrArg Subtype.val ((LinearEquiv.symm_apply_apply (F.degZeroEquiv M) y0).symm.trans (F.degZeroEquiv_symm_apply M _))
  have htop : ∀ t : F.deg M m ⊗[K] F.deg M (m - m), ∃ w : F.deg M m, t = w ⊗ₜ[K] ⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero M⟩ := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b => obtain ⟨c, rfl⟩ := h0 b; exact ⟨c • a, (TensorProduct.smul_tmul c a _).symm⟩
    | add _ _ hx hy => obtain ⟨wx, rfl⟩ := hx; obtain ⟨wy, rfl⟩ := hy; exact ⟨wx + wy, (TensorProduct.add_tmul wx wy _).symm⟩
  obtain ⟨w, hw⟩ := htop (eMM.symm (F.hom m diagM u) ⟨m, Nat.lt_succ_self m⟩)
  rw [hsum, map_sum, Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩] at h1
  · rw [hw] at h1 ⊢
    rw [show F.hom m (LinearMap.fst K M M) (eMM (LinearMap.single K _ ⟨m, Nat.lt_succ_self m⟩ (w ⊗ₜ[K] ⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero M⟩))) = w from
      Subtype.ext (by rw [hom_coe, F.prodEquiv_single, map_mul, map_one, map_one, mul_one, ← AlgHom.comp_apply, ← F.algMap_comp,
        show (LinearMap.fst K M M).comp (LinearMap.inl K M M) = LinearMap.id from LinearMap.ext fun _ ↦ rfl, F.algMap_id, AlgHom.id_apply])] at h1; rw [h1]
  · intro k _ hk; exact hkill k (by have := k.2; have : k.1 ≠ m := fun h ↦ hk (Fin.ext h); omega)
  · intro h; exact absurd (Finset.mem_univ _) h
private lemma offDiag_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p] (hMap : F.SingleBlockMap p) [FiniteDimensional K N] {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p) {DN : Module.End K N} (hDN : DN ^ p = 0)
    {T : (Fin a → K) →ₗ[K] N} (hT : IsInRad p (shift K a) DN T) (n : ℕ) :
    IsNegligible (F.hom n (1 + LinearMap.prodMap (shift K a) DN) - 1) (F.hom n (1 + LinearMap.prodMap (shift K a) DN) - 1) (F.hom n (leftShear T) - 1) := by
  let DX : Module.End K (Fin a → K) := shift K a
  have hDX_t := F.one_add_sub_one_pow_prime p (shift_pow_eq_zero_of_le K hap); have hDN_t := F.one_add_sub_one_pow_prime p hDN
  let diagX : (Fin a → K) →ₗ[K] (Fin a → K) × (Fin a → K) := LinearMap.prod LinearMap.id LinearMap.id
  let DP := fun i : Fin (n + 1) ↦ tensorDiff (F.hom i.1 (1 + DX) - 1) (F.hom (n - i.1) (1 + DN) - 1)
  let G : Module.End K (∀ i : Fin (n + 1), F.deg (Fin a → K) i.1 ⊗[K] F.deg N (n - i.1)) :=
    (F.prodEquiv (Fin a → K) N n).symm.toLinearMap.comp ((F.hom n (leftShear T) - 1).comp (F.prodEquiv (Fin a → K) N n).toLinearMap)
  suffices hG : IsNegligible (LinearMap.piMap DP) (LinearMap.piMap DP) G by
    rw [show F.hom n (leftShear T) - 1 = (F.prodEquiv (Fin a → K) N n).conj G from LinearMap.ext fun _ ↦ by simp [G, LinearEquiv.conj_apply]]
    exact isNegligible_conj (F.prodEquiv (Fin a → K) N n) (fun w ↦ (F.prodEquiv_diff DX DN n w).symm) hG
  refine isNegligible_pi_of_blocks fun i j ↦ ?_
  let eXX := F.prodEquiv (Fin a → K) (Fin a → K) i.1
  let coprod (k : Fin (i.1 + 1)) := (LinearMap.proj (R := K) k).comp (eXX.symm.toLinearMap.comp (F.hom i.1 diagX))
  by_cases hji : j.1 < i.1
  · let kFin : Fin (i.1 + 1) := ⟨j.1, by omega⟩
    let leftMap : (F.deg (Fin a → K) j.1 ⊗[K] F.deg N (i.1 - j.1)) ⊗[K] F.deg N (n - i.1) →ₗ[K] F.deg (Fin a → K) j.1 ⊗[K] F.deg N (n - j.1) :=
      (LinearMap.lTensor (F.deg (Fin a → K) j.1) ((F.cast (by omega : i.1 - j.1 + (n - i.1) = n - j.1)).toLinearMap.comp (TensorProduct.lift (F.mul (i.1 - j.1) (n - i.1))))).comp
        (TensorProduct.assoc K (F.deg (Fin a → K) j.1) (F.deg N (i.1 - j.1)) (F.deg N (n - i.1))).toLinearMap
    let midMap := LinearMap.rTensor (F.deg N (n - i.1)) (LinearMap.lTensor (F.deg (Fin a → K) j.1) (F.hom (i.1 - j.1) T))
    let rightMap := LinearMap.rTensor (F.deg N (n - i.1)) (coprod kFin)
    have hblk : (LinearMap.proj j).comp (G.comp (LinearMap.single K _ i)) = leftMap.comp (midMap.comp rightMap) := TensorProduct.ext' fun u v ↦ by
      have hne : j ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, G, LinearEquiv.coe_coe, LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.symm_apply_apply, LinearMap.single_apply, Pi.single_eq_of_ne hne, sub_zero]
      change (F.prodEquiv (Fin a → K) N n).symm (F.hom n (leftShear T) (F.prodEquiv (Fin a → K) N n (LinearMap.single K _ i (u ⊗ₜ[K] v)))) j = _
      rw [F.offDiag_block_formula T n i u v, map_sum, Finset.sum_apply, Finset.sum_eq_single kFin]
      · simp [leftMap, midMap, rightMap, kFin, coprod, eXX, diagX]
      · intro k _ hk; rw [LinearEquiv.symm_apply_apply]; simp [Pi.single_eq_of_ne (fun h ↦ hk (Fin.ext (by have := congrArg Fin.val h; dsimp [kFin] at this ⊢; omega)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcoprod : ∀ u, coprod kFin (F.hom i.1 (1 + DX) u) = TensorProduct.map (F.hom j.1 (1 + DX)) (F.hom (i.1 - j.1) (1 + DX)) (coprod kFin u) := fun u ↦ by
      have hnat : F.hom i.1 diagX (F.hom i.1 (1 + DX) u) = F.hom i.1 (LinearMap.prodMap (1 + DX) (1 + DX)) (F.hom i.1 diagX u) :=
        LinearMap.congr_fun (by rw [← F.hom_comp, ← F.hom_comp]; congr 1; exact LinearMap.ext fun _ ↦ Prod.ext rfl rfl) u
      exact congrFun (eXX.injective (by rw [eXX.apply_symm_apply, hnat, ← F.prodEquiv_naturality, eXX.apply_symm_apply]) :
        eXX.symm (F.hom i.1 diagX (F.hom i.1 (1 + DX) u)) = LinearMap.piMap (fun t : Fin (i.1 + 1) ↦ TensorProduct.map (F.hom t.1 (1 + DX)) (F.hom (i.1 - t.1) (1 + DX))) (eXX.symm (F.hom i.1 diagX u))) kFin
    have hright : ∀ x, rightMap (DP i x) = tensorDiff (tensorDiff (F.hom j.1 (1 + DX) - 1) (F.hom (i.1 - j.1) (1 + DX) - 1)) (F.hom (n - i.1) (1 + DN) - 1) (rightMap x) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul _ _ => simp only [rightMap, DP, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel, TensorProduct.map_tmul, LinearMap.rTensor_tmul, map_sub, hcoprod]
      | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have hleft : ∀ x, leftMap (tensorDiff (tensorDiff (F.hom j.1 (1 + DX) - 1) (F.hom (i.1 - j.1) (1 + DN) - 1)) (F.hom (n - i.1) (1 + DN) - 1) x) = DP j (leftMap x) := fun x ↦ by
      have hcm : ∀ u₂ v, F.cast (by omega : i.1 - j.1 + (n - i.1) = n - j.1) (F.mul (i.1 - j.1) (n - i.1) (F.hom (i.1 - j.1) (1 + DN) u₂) (F.hom (n - i.1) (1 + DN) v)) =
          F.hom (n - j.1) (1 + DN) (F.cast (by omega) (F.mul (i.1 - j.1) (n - i.1) u₂ v)) := fun _ _ ↦ Subtype.ext (by simp [cast_coe, mul_coe, hom_coe, map_mul])
      induction x using TensorProduct.inductionOn with
      | tmul u _ => induction u using TensorProduct.inductionOn with
        | tmul _ _ => simp only [leftMap, DP, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.lift.tmul, map_sub, hcm]
        | add _ _ ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha, hb]
      | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    rw [hblk]; exact isNegligible_comp_left (isNegligible_comp_right (isNegligible_tensor_right p (hDN_t (n - i.1))
      (isNegligible_tensor_left p (hDX_t j.1) (hMap ha1 hap hDN hT (by omega)))) hright) hleft
  · rw [show (LinearMap.proj j).comp (G.comp (LinearMap.single K _ i)) = 0 from TensorProduct.ext' fun u v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, G, LinearEquiv.coe_coe, LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.symm_apply_apply, LinearMap.zero_apply]
      rw [F.offDiag_block_formula T n i u v, map_sum, Finset.sum_apply]
      by_cases hij : j = i
      · subst hij; rw [Finset.sum_eq_single ⟨j.1, Nat.lt_succ_self j.1⟩]
        · simp only [LinearEquiv.symm_apply_apply, LinearMap.single_apply, Pi.single_eq_same, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul, F.offDiag_coprod_top j.1 u, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, TensorProduct.lift.tmul]
          rw [show F.cast (by omega : j.1 - j.1 + (n - j.1) = n - j.1) (F.mul (j.1 - j.1) (n - j.1) (F.hom (j.1 - j.1) T ⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero _⟩) v) = v from Subtype.ext (by rw [cast_coe, mul_coe, hom_coe, map_one, one_mul]), sub_self]
        · intro k _ hk; rw [LinearEquiv.symm_apply_apply]; simp [Pi.single_eq_of_ne (fun h ↦ hk (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [LinearMap.single_apply, Pi.single_eq_of_ne hij, sub_zero]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [LinearEquiv.symm_apply_apply]; simp [Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; have := k.2; omega)]]
    exact isNegligible_zero _ _
private lemma mul_sub_one_isNegligible {D f g : Module.End K M} {n : ℕ} (hf : IsNegligible (F.hom n (1 + D) - 1) (F.hom n (1 + D) - 1) (F.hom n f - 1)) (hg : IsNegligible (F.hom n (1 + D) - 1) (F.hom n (1 + D) - 1) (F.hom n g - 1)) : IsNegligible (F.hom n (1 + D) - 1) (F.hom n (1 + D) - 1) (F.hom n (f * g) - 1) := by
  rw [show F.hom n (f * g) - 1 = (F.hom n f).comp (F.hom n g - 1) + (F.hom n f - 1) from LinearMap.ext fun _ ↦ by rw [F.hom_mul]; simp]
  exact isNegligible_add (isNegligible_comp_left hg fun x ↦ by
    have h := hf.1 x; simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at h ⊢
    rw [← sub_eq_zero]; calc _ = (F.hom n f (F.hom n (1 + D) x) - F.hom n (1 + D) x - (F.hom n f x - x)) -
      (F.hom n (1 + D) (F.hom n f x) - F.hom n f x - (F.hom n (1 + D) x - x)) := by abel
      _ = 0 := sub_eq_zero.mpr h) hf
private lemma rightShear_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p] (hMap : F.SingleBlockMap p)
    {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ p)
    (U_R : (∀ j : Fin k, Fin (a j.succ) → K) →ₗ[K] (Fin (a 0) → K))
    (hUR : IsInRad p (LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ)) (shift K (a 0)) U_R) (n : ℕ) :
    IsNegligible (F.hom n (1 + LinearMap.prodMap (shift K (a 0)) (LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ))) - 1)
      (F.hom n (1 + LinearMap.prodMap (shift K (a 0)) (LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ))) - 1)
      (F.hom n (rightShear U_R) - 1) := by
  let Head := Fin (a 0) → K; let Tail := ∀ j : Fin k, Fin (a j.succ) → K
  let DX : Module.End K Head := shift K (a 0); let DY : Module.End K Tail := LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ)
  let D1XY := 1 + LinearMap.prodMap DX DY
  have hmkR_add : ∀ U₁ U₂ : Tail →ₗ[K] Head, rightShear (U₁ + U₂) = rightShear U₁ * rightShear U₂ := fun _ _ ↦
    LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [rightShear]; abel) rfl
  have hUR_sum : U_R = ∑ t : Fin k, (U_R.comp (LinearMap.single K _ t)).comp (LinearMap.proj t) :=
    LinearMap.ext fun y ↦ by conv_lhs => rw [pi_sum_single (K := K) y, map_sum]; rfl
  have hsingle : ∀ t : Fin k, IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1)
      (F.hom n (rightShear ((U_R.comp (LinearMap.single K _ t)).comp (LinearMap.proj t))) - 1) := fun t ↦ by
    let Y' := ∀ s : {s : Fin k // s ≠ t}, Fin (a s.1.succ) → K; let DY' : Module.End K Y' := LinearMap.piMap fun s ↦ shift K (a s.1.succ)
    let eIso : (Head × Tail) ≃ₗ[K] (Fin (a t.succ) → K) × (Head × Y') :=
      { toFun := fun ⟨x, y⟩ ↦ (y t, (x, fun s ↦ y s.1)); invFun := fun ⟨yt, ⟨x, y'⟩⟩ ↦ (x, fun j ↦ if h : j = t then h ▸ yt else y' ⟨j, h⟩)
        map_add' := fun _ _ ↦ rfl; map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun j ↦ by dsimp; split_ifs with h; · subst h; rfl; · rfl)
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ Prod.ext (by simp) (Prod.ext rfl (funext fun s ↦ by simp [s.2])) }
    have hDY'_p : (LinearMap.prodMap DX DY') ^ p = 0 := by
      rw [prodMap_pow_eq, shift_pow_eq_zero_of_le K (ha 0).2, piMap_shift_pow_eq_zero (fun s ↦ (ha s.1.succ).2)]; ext ⟨_, _⟩ <;> rfl
    let Tt : (Fin (a t.succ) → K) →ₗ[K] (Head × Y') := (LinearMap.inl K Head Y').comp (U_R.comp (LinearMap.single K _ t))
    have hTt : IsInRad p (shift K (a t.succ)) (LinearMap.prodMap DX DY') Tt :=
      isInRad_comp_left (fun _ ↦ Prod.ext rfl (by simp)) (isInRad_comp_right (fun _ ↦ funext fun j ↦ by
        by_cases hj : j = t; · subst hj; simp [LinearMap.piMap]; · simp [LinearMap.piMap, Pi.single_eq_of_ne hj]) hUR)
    have hneg := F.offDiag_sub_one_isNegligible p hMap (ha t.succ).1 (ha t.succ).2 hDY'_p hTt n
    rw [show F.hom n (rightShear ((U_R.comp (LinearMap.single K _ t)).comp (LinearMap.proj t))) - 1 = (F.mapEquiv n eIso).symm.conj (F.hom n (leftShear Tt) - 1) from
      LinearMap.ext fun w ↦ (F.mapEquiv n eIso).injective (by
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact F.mapEquiv_conj_sub_one eIso (fun ⟨_, _⟩ ↦ Prod.ext rfl (Prod.ext (by simp [eIso, rightShear, leftShear, Tt]) (by simp [eIso, rightShear, leftShear, Tt]))) n w)]
    exact isNegligible_conj (F.mapEquiv n eIso).symm (fun w ↦ (F.mapEquiv n eIso).injective (by
      rw [LinearEquiv.apply_symm_apply, F.mapEquiv_conj_sub_one eIso (fun ⟨_, _⟩ ↦ by simp [D1XY, eIso, DX, DY, DY']) n, LinearEquiv.apply_symm_apply])) hneg
  have hfold : ∀ s : Finset (Fin k), IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1)
      (F.hom n (rightShear (∑ t ∈ s, (U_R.comp (LinearMap.single K _ t)).comp (LinearMap.proj t))) - 1) := fun s ↦ by
    classical; induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, show rightShear (0 : Tail →ₗ[K] Head) = 1 from LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [rightShear]) rfl, F.hom_one, sub_self]; exact isNegligible_zero _ _
    | insert t s ht ih => rw [Finset.sum_insert ht, hmkR_add]; exact F.mul_sub_one_isNegligible (hsingle t) ih
  have hfin := hfold Finset.univ; rwa [← hUR_sum] at hfin
/-- **Core LDU Radical-Negligibility Theorem** for any graded exponential algebra functor `F`. -/
theorem piMap_rad_sub_one_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p] (hSub : F.SingleBlockSubOne p) (hMap : F.SingleBlockMap p) : ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i ∧ a i ≤ p) →
      ∀ (ρ : Module.End K (∀ i : Fin k, Fin (a i) → K)),
        IsInRad p (LinearMap.piMap fun i ↦ shift K (a i)) (LinearMap.piMap fun i ↦ shift K (a i)) ρ →
        ∀ n : ℕ, IsNegligible (F.hom n (1 + LinearMap.piMap fun i ↦ shift K (a i)) - 1)
          (F.hom n (1 + LinearMap.piMap fun i ↦ shift K (a i)) - 1) (F.hom n (1 + ρ) - 1) := by
  intro k; induction k with
  | zero => intro a _ ρ _ n; rw [show (1 + ρ : Module.End K (∀ i : Fin 0, Fin (a i) → K)) = 1 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, F.hom_one, sub_self]; exact isNegligible_zero _ _
  | succ k ih =>
    intro a ha ρ hρ n; let Head := Fin (a 0) → K; let Tail := ∀ j : Fin k, Fin (a j.succ) → K
    let DX : Module.End K Head := shift K (a 0); let DY : Module.End K Tail := LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ)
    let D := LinearMap.piMap fun i : Fin (k + 1) ↦ shift K (a i)
    have hDX_p : DX ^ p = 0 := shift_pow_eq_zero_of_le K (ha 0).2; have hDY_p : DY ^ p = 0 := piMap_shift_pow_eq_zero (fun j ↦ (ha j.succ).2)
    let eSplit : (∀ i : Fin (k + 1), Fin (a i) → K) ≃ₗ[K] (Head × Tail) :=
      { toFun := fun v ↦ (v 0, fun j ↦ v j.succ); invFun := fun xy ↦ Fin.cons xy.1 xy.2; map_add' := fun _ _ ↦ rfl; map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i; right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heD : ∀ v, eSplit (D v) = LinearMap.prodMap DX DY (eSplit v) := fun _ ↦ rfl
    have heDs : ∀ z, eSplit.symm (LinearMap.prodMap DX DY z) = D (eSplit.symm z) := fun z ↦ eSplit.injective (by rw [eSplit.apply_symm_apply, heD, eSplit.apply_symm_apply])
    let ρ' : Module.End K (Head × Tail) := eSplit.conj ρ
    have hρ' : IsInRad p (LinearMap.prodMap DX DY) (LinearMap.prodMap DX DY) ρ' := isInRad_comp_right heDs (isInRad_comp_left heD hρ)
    let r₀₀ := (LinearMap.fst K Head Tail).comp (ρ'.comp (LinearMap.inl K Head Tail)); let B := (LinearMap.fst K Head Tail).comp (ρ'.comp (LinearMap.inr K Head Tail))
    let C := (LinearMap.snd K Head Tail).comp (ρ'.comp (LinearMap.inl K Head Tail)); let r₁₁ := (LinearMap.snd K Head Tail).comp (ρ'.comp (LinearMap.inr K Head Tail))
    have hr₀₀ : IsInRad p DX DX r₀₀ := isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ')
    have hB : IsInRad p DY DX B := isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ')
    have hC : IsInRad p DX DY C := isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ')
    have hr₁₁ : IsInRad p DY DY r₁₁ := isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ')
    have hneg_pow : (-r₀₀) ^ a 0 = 0 := by rw [neg_pow, (rad_jordanBlock_strictUpper p (ha 0).1 (ha 0).2 hr₀₀).2, mul_zero]
    let A : Module.End K Head := 1 + r₀₀; let Ainv : Module.End K Head := ∑ t ∈ Finset.range (a 0), (-r₀₀) ^ t
    have hA_l : Ainv * A = 1 := by have hg := geom_sum_mul (-r₀₀) (a 0); rw [hneg_pow, zero_sub] at hg; rw [show Ainv * A = -(Ainv * (-r₀₀ - 1)) by rw [← mul_neg]; congr 1; abel, hg, neg_neg]
    have hA_r : A * Ainv = 1 := by have hg := mul_geom_sum (-r₀₀) (a 0); rw [hneg_pow, zero_sub] at hg; rw [show A * Ainv = -((-r₀₀ - 1) * Ainv) by rw [← neg_mul]; congr 1; abel, hg, neg_neg]
    have hAinv_c : ∀ x, Ainv (DX x) = DX (Ainv x) := fun x ↦ by
      have hp : ∀ t v, ((-r₀₀) ^ t) (DX v) = DX (((-r₀₀) ^ t) v) := fun t ↦ by
        induction t with | zero => intro _; rfl | succ t iht => intro v; rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, iht]; rcases hr₀₀ with ⟨hc, _⟩; simp [hc]
      simp only [Ainv, LinearMap.sum_apply, map_sum]; exact Finset.sum_congr rfl fun t _ ↦ hp t x
    let T_L := C.comp Ainv; let U_R := Ainv.comp B; let S_rad := r₁₁ - C.comp U_R
    have hTL : IsInRad p DX DY T_L := isInRad_comp_right hAinv_c hC; have hUR : IsInRad p DY DX U_R := isInRad_comp_left hAinv_c hB
    have hS : IsInRad p DY DY S_rad := isInRad_sub hr₁₁ (isInRad_comp_left hC.1 hUR)
    have hLDU : 1 + ρ' = leftShear T_L * (LinearMap.prodMap A 1 * (LinearMap.prodMap 1 (1 + S_rad) * rightShear U_R)) := LinearMap.ext fun ⟨x, y⟩ ↦ by
      have hρxy : ρ' (x, y) = (r₀₀ x + B y, C x + r₁₁ y) := by
        conv_lhs => rw [show (x, y) = LinearMap.inl K Head Tail x + LinearMap.inr K Head Tail y from Prod.ext (by simp) (by simp), map_add]; exact Prod.ext rfl rfl
      have hAr : ∀ u, A (Ainv u) = u := fun u ↦ by rw [← Module.End.mul_apply, hA_r, Module.End.one_apply]
      have hAl : ∀ u, Ainv (A u) = u := fun u ↦ by rw [← Module.End.mul_apply, hA_l, Module.End.one_apply]
      refine Prod.ext ?_ ?_ <;> (simp only [LinearMap.add_apply, Module.End.one_apply, hρxy, Prod.fst_add, Prod.snd_add, Module.End.mul_apply, leftShear, rightShear, LinearMap.prodMap_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, T_L, U_R, S_rad, LinearMap.sub_apply, LinearMap.comp_apply, hAr, hAl, A]; abel)
    let D1XY := 1 + LinearMap.prodMap DX DY
    have hNeg_prod : IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1) (F.hom n (1 + ρ') - 1) := by
      rw [hLDU]; exact F.mul_sub_one_isNegligible (F.offDiag_sub_one_isNegligible p hMap (ha 0).1 (ha 0).2 hDY_p hTL n)
        (F.mul_sub_one_isNegligible (F.prodMap_sub_one_isNegligible p hDX_p hDY_p (fun i ↦ hSub (a 0) (ha 0).1 (ha 0).2 r₀₀ hr₀₀ i) (fun j ↦ by rw [F.hom_one, sub_self]; exact isNegligible_zero _ _) n)
          (F.mul_sub_one_isNegligible (F.prodMap_sub_one_isNegligible p hDX_p hDY_p (fun i ↦ by rw [F.hom_one, sub_self]; exact isNegligible_zero _ _) (fun j ↦ ih (fun t ↦ a t.succ) (fun t ↦ ha t.succ) S_rad hS j) n)
            (F.rightShear_sub_one_isNegligible p hMap a ha U_R hUR n)))
    rw [show F.hom n (1 + ρ) - 1 = (F.mapEquiv n eSplit).symm.conj (F.hom n (1 + ρ') - 1) from LinearMap.ext fun w ↦ (F.mapEquiv n eSplit).injective (by
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact F.mapEquiv_conj_sub_one eSplit (fun _ ↦ by simp [ρ', LinearEquiv.conj_apply]) n w)]
    exact isNegligible_conj (F.mapEquiv n eSplit).symm (fun w ↦ (F.mapEquiv n eSplit).injective (by
      rw [LinearEquiv.apply_symm_apply, F.mapEquiv_conj_sub_one (f := 1 + D) (g := D1XY) eSplit (fun _ ↦ by simp [heD, D1XY]) n, LinearEquiv.apply_symm_apply])) hNeg_prod
theorem hasLayerParity_prodMap (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN) (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) (σ : ZMod 2) (n : ℕ)
    (hFM : ∀ a ≤ n, HasLayerParity p (F.hom a (1 + DM) - 1) (F.hom a xM) (F.commute_diff hM a) ((a : ZMod 2) * σ + 1))
    (hFN : ∀ b ≤ n, HasLayerParity p (F.hom b (1 + DN) - 1) (F.hom b xN) (F.commute_diff hN b) ((b : ZMod 2) * σ + 1)) :
    HasLayerParity p (F.hom n (1 + LinearMap.prodMap DM DN) - 1) (F.hom n (LinearMap.prodMap xM xN)) (F.commute_diff (commute_prodMap hM hN) n) ((n : ZMod 2) * σ + 1) :=
  hasLayerParity_expProd p hp_odd σ n (fun a _ ↦ F.one_add_sub_one_pow_prime p hDM a) (fun b _ ↦ F.one_add_sub_one_pow_prime p hDN b)
    (fun a ↦ F.commute_diff hM a) (fun b ↦ F.commute_diff hN b) (F.commute_diff (commute_prodMap hM hN) n)
    (fun a _ ↦ F.isUnipotent_hom p hxM a) (fun b _ ↦ F.isUnipotent_hom p hxN b) (F.prodEquiv M N n)
    (fun z ↦ (F.prodEquiv_diff DM DN n z).symm) (fun z ↦ (F.prodEquiv_naturality xM xN n z).symm) hFM hFN
theorem hasLayerParity_conj_hom {p : ℕ} [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN) (e : M ≃ₗ[K] N)
    (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) (n : ℕ) {ε : ZMod 2}
    (h : HasLayerParity p (F.hom n (1 + DN) - 1) (F.hom n xN) (F.commute_diff hN n) ε) :
    HasLayerParity p (F.hom n (1 + DM) - 1) (F.hom n xM) (F.commute_diff hM n) ε :=
  hasLayerParity_conj (F.commute_diff hM n) (F.commute_diff hN n) (F.mapEquiv n e)
    (F.mapEquiv_conj_sub_one e (fun _ ↦ by simp [heD]) n) (F.mapEquiv_conj e hex n) h
theorem hasLayerParity_tensor_one (p w a : ℕ) (hP : HasParity p (F.hom a (jordanBlock K w)) ((a * (w - 1) + 1 : ℕ) : ZMod 2)) : HasLayerParity p (F.hom a (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1) (F.hom a (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w)))
      (F.commute_diff (commute_tensor_jordanBlock w 1) a) ((a : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  let e1 : ((Fin w → K) ⊗[K] (Fin 1 → K)) ≃ₗ[K] (Fin w → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.funUnique (Fin 1) K K)).trans (TensorProduct.rid K _)
  have hs1 : shift K 1 = 0 := LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i; rfl
  have hex : ∀ z, e1 (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w) z) = jordanBlock K w (e1 z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with | tmul _ _ => simp [e1, map_smul] | add _ _ hx hy => simp [map_add, hx, hy]
  have heD : ∀ z, F.mapEquiv a e1 ((F.hom a (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1) z) = 0 := fun _ ↦ by
    rw [hs1, LinearMap.lTensor_zero, add_zero, F.hom_one, sub_self, LinearMap.zero_apply, map_zero]
  by_cases hw : w = 0
  · subst hw; by_cases ha : a = 0
    · subst ha; simpa using hasLayerParity_of_zero_equiv (F.commute_diff (commute_tensor_jordanBlock 0 1) 0) (F.mapEquiv 0 e1) heD (F.mapEquiv_conj e1 hex 0) hP
    · haveI : Subsingleton (F.deg (Fin 0 → K) a) := ⟨fun x y ↦ Subtype.ext (by
        have h0 : ∀ z : F.deg (Fin 0 → K) a, z.1 = 0 := fun z ↦ by
          rw [← AlgHom.id_apply K z.1, ← F.algMap_id, show (LinearMap.id : (Fin 0 → K) →ₗ[K] (Fin 0 → K)) = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _]
          exact F.algMap_zero_of_pos z.2 (by omega)
        rw [h0 x, h0 y])⟩
      haveI : Subsingleton (F.deg ((Fin 0 → K) ⊗[K] (Fin 1 → K)) a) := (F.mapEquiv a e1).injective.subsingleton
      exact hasLayerParity_of_subsingleton _ _ _ _ _
  · have hpar : ((a * (w - 1) + 1 : ℕ) : ZMod 2) = (a : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_add, Nat.cast_one]
      have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl; simp only [sub_eq_add_neg, hneg]
    rw [← hpar]; exact hasLayerParity_of_zero_equiv (F.commute_diff (commute_tensor_jordanBlock w 1) a) (F.mapEquiv a e1) heD (F.mapEquiv_conj e1 hex a) hP
end ExpAlgData

/-! ### 6. Universe-Polymorphic Theorem A, Corollary B, and Layer-Split Parity Bridge -/
section UniversePolymorphicSplitting
variable {K : Type u} [Field K] {Alg : ∀ (M : Type u) [AddCommGroup M] [Module K M], Type u}
  [∀ (M : Type u) [AddCommGroup M] [Module K M], Ring (Alg M)] [∀ (M : Type u) [AddCommGroup M] [Module K M], Algebra K (Alg M)]
theorem theoremA_of_expAlg (F : ExpAlgData K Alg) (p : ℕ) [Fact p.Prime] [CharP K p] (hSub : F.SingleBlockSubOne p) (hMap : F.SingleBlockMap p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] {objM : Type*} [AddCommGroup objM] [Module K objM] [FiniteDimensional K objM]
    (mapM : Module.End K M → Module.End K objM) {D ρ : Module.End K M} (hD : D ^ p = 0) (hρ : IsInRad p D D ρ) (n : ℕ) (hDn_p : (mapM (1 + D) - 1) ^ p = 0)
    (heF : ∀ (k : ℕ) (a : Fin k → ℕ) (e : M ≃ₗ[K] (∀ i : Fin k, Fin (a i) → K)),
      ∃ eF : objM ≃ₗ[K] F.deg (∀ i : Fin k, Fin (a i) → K) n, ∀ (f : Module.End K M) (w : objM), eF (mapM f w) = F.hom n (e.conj f) (eF w)) :
    let Dn := mapM (1 + D) - 1
    IsNegligible Dn Dn (mapM (1 + ρ) - 1) ∧ ∀ (hcomm : Commute Dn (mapM (1 + ρ))) (c : ℕ), 1 ≤ c → c ≤ p - 1 → bottomLayerMap Dn (mapM (1 + ρ)) hcomm c = 1 := by
  obtain ⟨k, a, eJ, ha, heJ_D⟩ := exists_piMap_shift_of_pow_eq_zero hD
  let DJ : Module.End K (∀ i : Fin k, Fin (a i) → K) := LinearMap.piMap fun i ↦ shift K (a i); let ρJ := eJ.conj ρ
  have heJ_Ds : ∀ w, eJ.symm (DJ w) = D (eJ.symm w) := fun w ↦ eJ.injective (by rw [eJ.apply_symm_apply, heJ_D, eJ.apply_symm_apply])
  have hnegJ := F.piMap_rad_sub_one_isNegligible p hSub hMap k a (fun i ↦ ⟨(ha i).1, (ha i).2⟩) ρJ (isInRad_comp_right heJ_Ds (isInRad_comp_left heJ_D hρ)) n
  obtain ⟨eF, heF_map⟩ := heF k a eJ
  have hneg : IsNegligible (mapM (1 + D) - 1) (mapM (1 + D) - 1) (mapM (1 + ρ) - 1) := by
    rw [show mapM (1 + ρ) - 1 = eF.symm.conj (F.hom n (1 + ρJ) - 1) from LinearMap.ext fun w ↦ eF.injective (by
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub]
      rw [heF_map (1 + ρ) w, show eJ.conj (1 + ρ) = 1 + ρJ from LinearMap.ext fun _ ↦ by simp [ρJ, LinearEquiv.conj_apply]]; rfl)]
    exact isNegligible_conj eF.symm (fun w ↦ eF.injective (by
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.apply_symm_apply]
      rw [heF_map (1 + D) (eF.symm w), show eJ.conj (1 + D) = 1 + DJ from LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply, heJ_D], LinearEquiv.apply_symm_apply])) hnegJ
  refine ⟨hneg, fun hcomm c hc1 hcp ↦ LinearMap.ext fun z ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
  have hz := LinearMap.congr_fun ((isNegligible_iff_bottomLayerHom_zero p hDn_p hDn_p hneg.1).mp hneg c hc1 hcp) (Submodule.Quotient.mk ⟨v, hv⟩)
  simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, LinearMap.sub_apply, Module.End.one_apply, Submodule.Quotient.mk_eq_zero] at hz
  rw [bottomLayerMap_mkQ, Module.End.one_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]; exact hz
theorem corollaryB_of_theoremA (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x)
    {objM objS : Type*} [AddCommGroup objM] [Module K objM] [FiniteDimensional K objM] [AddCommGroup objS] [Module K objS] [FiniteDimensional K objS]
    (mapM : Module.End K M → Module.End K objM) (mapS : Module.End K (PSplitSpace p D) → Module.End K objS)
    (hmapS_mul : ∀ f g, mapS (f * g) = mapS f * mapS g) (hcommM : Commute (mapM (1 + D) - 1) (mapM x))
    (hcommS : ∀ {y : Module.End K (PSplitSpace p D)}, Commute (pSplitDiff p D) y → Commute (mapS (1 + pSplitDiff p D) - 1) (mapS y))
    (hThmA : ∀ {ρ : Module.End K (PSplitSpace p D)}, IsInRad p (pSplitDiff p D) (pSplitDiff p D) ρ →
      ∀ (hcomm : Commute (mapS (1 + pSplitDiff p D) - 1) (mapS (1 + ρ))) (c : ℕ), 1 ≤ c → c ≤ p - 1 → bottomLayerMap (mapS (1 + pSplitDiff p D) - 1) (mapS (1 + ρ)) hcomm c = 1)
    (heF : ∀ φ : M ≃ₗ[K] PSplitSpace p D, ∃ eF : objM ≃ₗ[K] objS, ∀ (f : Module.End K M) (w : objM), eF (mapM f w) = mapS (φ.conj f) (eF w))
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    ∃ e : BottomLayer (mapM (1 + D) - 1) c' ≃ₗ[K] BottomLayer (mapS (1 + pSplitDiff p D) - 1) c',
      ∀ v, e (bottomLayerMap (mapM (1 + D) - 1) (mapM x) hcommM c' v) =
        bottomLayerMap (mapS (1 + pSplitDiff p D) - 1) (mapS (pSplitOp p D x hDx)) (hcommS (commute_pSplitDiff_pSplitOp p D x hDx)) c' (e v) := by
  obtain ⟨φ, hφ, hsplit⟩ := exists_pSplit_equiv p hD; rcases hx with ⟨ux, hux⟩
  let xInv : Module.End K M := (ux⁻¹ : (Module.End K M)ˣ); have hx_l : xInv * x = 1 := by simp [xInv, ← hux]; have hx_r : x * xInv = 1 := by simp [xInv, ← hux]
  have hDxInv : Commute D xInv := by have h := congrArg (fun f ↦ xInv * f * xInv) hDx.eq; simp only [mul_assoc] at h; rw [hx_r, mul_one, ← mul_assoc, hx_l, one_mul] at h; exact h.symm
  let D0 := pSplitDiff p D; let x0 := pSplitOp p D x hDx; let x' := φ.conj x; let x'Inv := φ.conj xInv
  have hx'_r : x' * x'Inv = 1 := LinearMap.ext fun w ↦ by
    simp only [x', x'Inv, Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Module.End.one_apply]
    rw [← Module.End.mul_apply, hx_r, Module.End.one_apply, φ.apply_symm_apply]
  have hDx' := commute_conj_equiv hDx φ hφ; have hDx'Inv := commute_conj_equiv hDxInv φ hφ; have hDx0 := commute_pSplitDiff_pSplitOp p D x hDx
  have hdiff_rad : IsInRad p D0 D0 (x' - x0) := ⟨fun w ↦ by simp [(LinearMap.congr_fun hDx'.eq w).symm, (LinearMap.congr_fun hDx0.eq w).symm], fun c hc1' hcp' ↦ hsplit x hDx c hc1' hcp'⟩
  let ρ : Module.End K (PSplitSpace p D) := x'Inv.comp (-(x' - x0))
  have hρ_rad : IsInRad p D0 D0 ρ := isInRad_comp_left (fun w ↦ (LinearMap.congr_fun hDx'Inv.eq w).symm) (isInRad_neg hdiff_rad)
  have hx0_eq : x0 = x' * (1 + ρ) := by change x0 = x' * (1 + x'Inv * -(x' - x0)); rw [mul_add, mul_one, ← mul_assoc, hx'_r, one_mul]; abel
  have hA := hThmA hρ_rad (hcommS (Commute.add_right (Commute.one_right D0) (LinearMap.ext fun w ↦ (hρ_rad.1 w).symm))) c' hc1 hcp
  have hlayer_eq : bottomLayerMap (mapS (1 + D0) - 1) (mapS x') (hcommS hDx') c' = bottomLayerMap (mapS (1 + D0) - 1) (mapS x0) (hcommS hDx0) c' := by
    have hmul : mapS x0 = (mapS x').comp (mapS (1 + ρ)) := by rw [hx0_eq, hmapS_mul]; rfl
    refine LinearMap.ext fun z ↦ ?_; rcases Submodule.Quotient.mk_surjective _ z with ⟨u, rfl⟩
    have hstep := LinearMap.congr_fun hA (Submodule.Quotient.mk u); rw [bottomLayerMap_mkQ, Module.End.one_apply] at hstep
    have h2 := congrArg (bottomLayerMap (mapS (1 + D0) - 1) (mapS x') (hcommS hDx') c') hstep; rw [bottomLayerMap_mkQ, bottomLayerMap_mkQ] at h2
    rw [bottomLayerMap_mkQ, ← h2]; congr 1; exact Subtype.ext (LinearMap.congr_fun hmul u.1).symm
  obtain ⟨eF, heF_map⟩ := heF φ
  have heF_D : ∀ w, eF ((mapM (1 + D) - 1) w) = (mapS (1 + D0) - 1) (eF w) := fun w ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, heF_map (1 + D) w, show φ.conj (1 + D) = 1 + D0 from LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply, hφ]]
  exact ⟨bottomLayerEquiv _ _ eF heF_D c', fun v ↦ by rw [bottomLayerEquiv_map hcommM (hcommS hDx') eF heF_D (heF_map x) c' v, hlayer_eq]⟩
theorem ExpAlgData.hasParity_jordanBlock_of_layerSplit_of_singleBlock (F : ExpAlgData K Alg) (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hSub : F.SingleBlockSubOne p) (hMap : F.SingleBlockMap p)
    {i k r n : ℕ} (hi : 1 ≤ i) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrs : r ≤ p ^ i)
    (hLeft : ∀ a ≤ n, HasLayerParity p (F.hom a (1 + LinearMap.lTensor (Fin (p ^ i - r) → K) (shift K k)) - 1)
      (F.hom a (LinearMap.rTensor (Fin k → K) (jordanBlock K (p ^ i - r)))) (F.commute_diff (commute_tensor_jordanBlock (p ^ i - r) k) a) ((a : ZMod 2) * (((p ^ i - r) + k : ℕ) : ZMod 2) + 1))
    (hRight : ∀ b ≤ n, HasLayerParity p (F.hom b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
      (F.hom b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r))) (F.commute_diff (commute_tensor_jordanBlock r (k + 1)) b) ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1)) :
    HasParity p (F.hom n (jordanBlock K (k * p ^ i + r))) ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out; have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hs_zmod : ((p ^ i : ℕ) : ZMod 2) = 1 := by rw [Nat.cast_pow, zmod2_cast_odd hp_odd, one_pow]
  have hm_pos : 1 ≤ k * p ^ i + r := by have := Nat.mul_le_mul_right (p ^ i) hk1; have := pow_pos hp.pos i; omega
  have hm_le : k * p ^ i + r ≤ p * p ^ i := by have := Nat.mul_le_mul_right (p ^ i) (show k + 1 ≤ p by omega); rw [add_mul, one_mul] at this; omega
  let u := jordanBlock K (k * p ^ i + r); have hu_pow : (u - 1) ^ (p * p ^ i) = 0 := jordanBlock_sub_one_pow_eq_zero K hm_le
  have hF_pow : (F.hom n u - 1) ^ (p * p ^ i) = 0 := by
    have hu1 : u ^ p ^ (i + 1) = 1 := sub_eq_zero.mp (by rw [← sub_one_pow_prime_pow p u (i + 1), pow_succ', hu_pow])
    rw [← pow_succ', sub_one_pow_prime_pow p _ (i + 1), ← F.hom_pow, hu1, F.hom_one, sub_self]
  have hD_p : (u ^ p ^ i - 1) ^ p = 0 := by rw [← sub_one_pow_prime_pow p u i, ← pow_mul, mul_comm]; exact hu_pow
  obtain ⟨eAll, heD, hex⟩ := pSplit_jordanBlock_equiv (K := K) p hk1 hkp hrs
  let σ : ZMod 2 := ((k * p ^ i + r - 1 : ℕ) : ZMod 2); have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
  have hσL : (((p ^ i - r) + k : ℕ) : ZMod 2) = σ := by dsimp [σ]; rw [Nat.cast_add, Nat.cast_sub hrs, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul, hs_zmod, mul_one, Nat.cast_one]; simp only [sub_eq_add_neg, hneg]; ring
  have hσR : ((r + (k + 1) : ℕ) : ZMod 2) = σ := by dsimp [σ]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul, hs_zmod, mul_one, Nat.cast_one]; simp only [sub_eq_add_neg, hneg]; ring
  have hsplit := F.hasLayerParity_conj_hom (commute_pSplitDiff_pSplitOp p _ _ _) (commute_prodMap (commute_tensor_jordanBlock (p ^ i - r) k) (commute_tensor_jordanBlock r (k + 1))) eAll heD hex n
    (F.hasLayerParity_prodMap p hp_odd (lTensor_shift_pow_prime p (p ^ i - r) k (by omega)) (lTensor_shift_pow_prime p r (k + 1) (by omega))
      (commute_tensor_jordanBlock (p ^ i - r) k) (commute_tensor_jordanBlock r (k + 1)) (isUnipotent_tensorMap (isUnipotent_jordanBlock K (p ^ i - r)) isUnipotent_one)
      (isUnipotent_tensorMap (isUnipotent_jordanBlock K r) isUnipotent_one) σ n (fun a ha ↦ by rw [← hσL]; exact hLeft a ha) (fun b hb ↦ by rw [← hσR]; exact hRight b hb))
  rw [show ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) = (n : ZMod 2) * σ + 1 by dsimp [σ]; push_cast; rfl, layer_parity_criterion p hp2 hi hF_pow]
  intro c' hc1 hc'p d hd hne
  obtain ⟨eB, heB⟩ := corollaryB_of_theoremA p hD_p (commute_pow_sub_one u (p ^ i)) (isUnit_of_isUnipotent ⟨p * p ^ i, hu_pow⟩) (F.hom n) (F.hom n) (F.hom_mul n)
    (F.commute_diff (commute_pow_sub_one u (p ^ i)) n) (fun hy ↦ F.commute_diff hy n)
    (fun {ρ} hρ ↦ (theoremA_of_expAlg F p hSub hMap (F.hom n) (pSplitDiff_pow_prime p _) hρ n (F.one_add_sub_one_pow_prime p (pSplitDiff_pow_prime p _) n)
      (fun k' a' e' ↦ ⟨F.mapEquiv n e', fun f w ↦ F.mapEquiv_conj e' (fun _ ↦ by simp [LinearEquiv.conj_apply]) n w⟩)).2)
    (fun φ ↦ ⟨F.mapEquiv n φ, fun f w ↦ F.mapEquiv_conj φ (fun _ ↦ by simp [LinearEquiv.conj_apply]) n w⟩) hc1 hc'p
  have hcongr : ∀ {D₁ D₂ : Module.End K (F.deg (Fin (k * p ^ i + r) → K) n)} (hD : D₁ = D₂) (h₁ : Commute D₁ (F.hom n u)) (h₂ : Commute D₂ (F.hom n u)),
      blockCount (bottomLayerMap D₁ (F.hom n u) h₁ c') d = blockCount (bottomLayerMap D₂ (F.hom n u) h₂ c') d := by rintro D₁ _ rfl _ _; rfl
  rw [hcongr (by rw [add_sub_cancel, F.hom_pow] : F.hom n u ^ p ^ i - 1 = F.hom n (1 + (u ^ p ^ i - 1)) - 1) _ (F.commute_diff (commute_pow_sub_one u (p ^ i)) n), blockCount_conj _ _ eB heB d] at hne
  exact hsplit c' hc1 hc'p d hd hne
end UniversePolymorphicSplitting
end

end OddPJordan
