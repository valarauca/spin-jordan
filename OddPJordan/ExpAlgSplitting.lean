module

public import OddPJordan.Theorem3And67
public import OddPJordan.VerPAndGreenRecurrence

set_option linter.style.header false

/-!
# Exponential Graded Algebra Radical Splitting & Layer-Parity Engine

Unified, functor-generic formalization of the radical-negligibility and layer-splitting machinery
shared by exterior powers (`⋀^n M`) and truncated symmetric powers (`T_p^n M`), and more generally
any graded exponential `K`-algebra functor `F : ExpAlgData K Alg`:

1. **Jacobson Radical & Block Negligibility** (`IsInRad`, `rad_jordanBlock_strictUpper`,
   `isNegligible_pi_of_blocks`).
2. **Commuting Layer Parity (`HasLayerParity`) & `PSplitSpace` of Jordan Blocks**
   (`hasLayerParity_conj`, `hasLayerParity_piMap`, `hasLayerParity_tensor`,
   `hasLayerParity_expProd`, `hasLayerParity_of_zero_equiv`, `pSplit_jordanBlock_equiv`).
3. **Graded Exponential Algebra Functors (`ExpAlgData`)**: abstract interface capturing graded
   associative algebras `Alg M` with functorial `AlgHom`s, degree submodules `deg M n`, degree-`0`
   triviality, and exponential product equivalence
   `⨁_{i=0}^n deg M i ⊗ deg N (n - i) ≃ deg (M × N) n`.
4. **Generic Radical-Splitting Engine**: proves `prodMap`, off-diagonal shear, multiplicative
   closure, right shear, LDU `piMap` radical negligibility (`piMap_rad_sub_one_isNegligible`),
   universe-polymorphic **Theorem A** (`theoremA_of_expAlg`), universe-polymorphic
   **Corollary B** (`corollaryB_of_theoremA`), and the **Layer-Split Parity Bridge**
   (`ExpAlgData.hasParity_jordanBlock_of_layerSplit_of_singleBlock`) once for all exponential
   graded algebra functors.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

/-! ### 1. Jacobson Radical `IsInRad` and Block Negligibility -/

section RadicalAndPiNegligibility

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- A `P`-equivariant morphism `f : M →ₗ[K] N` lies in the Jacobson radical `rad_P(M, N)`
when it commutes with `DM, DN` and vanishes on EVERY `P`-layer `F_1, …, F_p`. -/
def IsInRad (p : ℕ) (DM : Module.End K M) (DN : Module.End K N) (f : M →ₗ[K] N) : Prop :=
  ∃ h : ∀ x, f (DM x) = DN (f x), ∀ c, 1 ≤ c → c ≤ p → bottomLayerHom DM DN f h c = 0

lemma isInRad_zero (p : ℕ) (DM : Module.End K M) (DN : Module.End K N) :
    IsInRad p DM DN (0 : M →ₗ[K] N) :=
  ⟨fun _ ↦ by simp, fun c _ _ ↦ bottomLayerHom_zero DM DN c⟩

lemma isInRad_add {p : ℕ} {DM : Module.End K M} {DN : Module.End K N} {f g : M →ₗ[K] N}
    (hf : IsInRad p DM DN f) (hg : IsInRad p DM DN g) :
    IsInRad p DM DN (f + g) := by
  rcases hf with ⟨hf_c, hf_0⟩; rcases hg with ⟨hg_c, hg_0⟩
  refine ⟨fun x ↦ by simp [hf_c x, hg_c x], fun c hc1 hcp ↦ ?_⟩
  rw [bottomLayerHom_add f g hf_c hg_c c, hf_0 c hc1 hcp, hg_0 c hc1 hcp, add_zero]

lemma isInRad_neg {p : ℕ} {DM : Module.End K M} {DN : Module.End K N} {f : M →ₗ[K] N}
    (hf : IsInRad p DM DN f) :
    IsInRad p DM DN (-f) := by
  rcases hf with ⟨hf_c, hf_0⟩
  have hneg_c : ∀ x, (-f) (DM x) = DN ((-f) x) := fun x ↦ by simp [hf_c x]
  refine ⟨hneg_c, fun c hc1 hcp ↦ ?_⟩
  have h := bottomLayerHom_add (-f) f hneg_c hf_c c
  have h0 : bottomLayerHom DM DN (-f + f) (fun x ↦ by simp) c = 0 := by
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    convert Submodule.zero_mem (layerDen DN c)
    exact Subtype.ext (by simp)
  rw [h0, hf_0 c hc1 hcp, add_zero] at h
  exact h.symm

lemma isInRad_sub {p : ℕ} {DM : Module.End K M} {DN : Module.End K N} {f g : M →ₗ[K] N}
    (hf : IsInRad p DM DN f) (hg : IsInRad p DM DN g) :
    IsInRad p DM DN (f - g) := by
  rw [sub_eq_add_neg]; exact isInRad_add hf (isInRad_neg hg)

lemma isInRad_comp_left {p : ℕ} {P : Type*} [AddCommGroup P] [Module K P]
    {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    {f : M →ₗ[K] N} {g : N →ₗ[K] P}
    (hg : ∀ y, g (DN y) = DP (g y)) (hf : IsInRad p DM DN f) :
    IsInRad p DM DP (g.comp f) := by
  rcases hf with ⟨hf_c, hf_0⟩
  refine ⟨fun x ↦ by simp [hf_c x, hg], fun c hc1 hcp ↦ ?_⟩
  rw [← bottomLayerHom_comp g hg f hf_c c, hf_0 c hc1 hcp, LinearMap.comp_zero]

lemma isInRad_comp_right {p : ℕ} {P : Type*} [AddCommGroup P] [Module K P]
    {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    {f : M →ₗ[K] N} {g : N →ₗ[K] P}
    (hf : ∀ x, f (DM x) = DN (f x)) (hg : IsInRad p DN DP g) :
    IsInRad p DM DP (g.comp f) := by
  rcases hg with ⟨hg_c, hg_0⟩
  refine ⟨fun x ↦ by simp [hf x, hg_c], fun c hc1 hcp ↦ ?_⟩
  rw [← bottomLayerHom_comp g hg_c f hf c, hg_0 c hc1 hcp, LinearMap.zero_comp]

lemma isInRad_isNegligible (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    {f : M →ₗ[K] N} (hf : IsInRad p DM DN f) :
    IsNegligible DM DN f := by
  rcases hf with ⟨hcomm, h0⟩
  exact (isNegligible_iff_bottomLayerHom_zero p hDM hDN hcomm).mpr fun c hc1 hcp ↦
    h0 c hc1 (by omega)

/-- Any `shift`-commuting endomorphism `ρ` of `Fin a → K` (`1 ≤ a ≤ p`) in `IsInRad` is strictly
upper triangular (`ρ (e_j) i = 0` for `j ≤ i`), hence satisfies `ρ ^ a = 0`. -/
lemma rad_jordanBlock_strictUpper (p : ℕ) [Fact p.Prime] {a : ℕ} (ha1 : 1 ≤ a)
    (hap : a ≤ p) {ρ : Module.End K (Fin a → K)} (hρ : IsInRad p (shift K a) (shift K a) ρ) :
    (∀ (j i : Fin a), j.1 ≤ i.1 → ρ (Pi.single (M := fun _ : Fin a ↦ K) j 1) i = 0) ∧
    ρ ^ a = 0 := by
  rcases hρ with ⟨hcomm, h0⟩
  have hshift_single : ∀ (j : Fin a), shift K a (Pi.single (M := fun _ : Fin a ↦ K) j 1) =
      if h : 0 < j.1 then Pi.single (M := fun _ : Fin a ↦ K) ⟨j.1 - 1, by omega⟩ 1 else 0 := by
    intro j; funext i
    rw [show shift K a = shift K a ^ 1 from (pow_one _).symm, shift_pow_apply]
    split_ifs with h1 h2
    · by_cases heq : i.1 + 1 = j.1
      · have hL : (⟨i.1 + 1, h1⟩ : Fin a) = j := Fin.ext heq
        have hR : i = (⟨j.1 - 1, by omega⟩ : Fin a) := Fin.ext (by dsimp; omega)
        rw [hL, Pi.single_eq_same, hR, Pi.single_eq_same]
      · have hL : (⟨i.1 + 1, h1⟩ : Fin a) ≠ j := fun h ↦ heq (congrArg Fin.val h)
        have hR : i ≠ (⟨j.1 - 1, by omega⟩ : Fin a) := fun h ↦
          heq (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [Pi.single_eq_of_ne hL, Pi.single_eq_of_ne hR]
    · have hL : (⟨i.1 + 1, h1⟩ : Fin a) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hL]
    · have hR : i ≠ (⟨j.1 - 1, by omega⟩ : Fin a) := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hR]
    · rfl
  have he0_zero : ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) = 0 := by
    have hmem : Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ (1 : K) ∈ layerNum (shift K a) a :=
      single_zero_mem_layerNum_shift ha1
    have hFa := LinearMap.congr_fun (h0 a ha1 hap) (Submodule.Quotient.mk ⟨_, hmem⟩)
    simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hFa
    rw [layerDen, Submodule.mem_comap] at hFa
    have hrange : ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨0, ha1⟩ 1) ∈
        LinearMap.range (shift K a ^ a) := hFa.2
    rw [shift_pow_self, LinearMap.range_zero, Submodule.mem_bot] at hrange
    exact hrange
  have hupper : ∀ (n : ℕ) (hn : n < a) (i : Fin a), n ≤ i.1 →
      ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n, hn⟩ 1) i = 0 := by
    intro n
    induction n with
    | zero => intro _ i _; rw [he0_zero]; rfl
    | succ n ih =>
      intro hn i hle
      have hshift_eq : shift K a (ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n + 1, hn⟩ 1)) =
          ρ (Pi.single (M := fun _ : Fin a ↦ K) ⟨n, by omega⟩ 1) := by
        rw [← hcomm, hshift_single]; simp
      have h1 := congrFun hshift_eq ⟨i.1 - 1, by omega⟩
      rw [show shift K a = shift K a ^ 1 from (pow_one _).symm, shift_pow_apply] at h1
      have hlt : i.1 - 1 + 1 < a := by omega
      simp only [hlt, ↓reduceDIte] at h1
      have hidx : (⟨i.1 - 1 + 1, hlt⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      rw [h1]
      exact ih (by omega) ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
  refine ⟨fun j i hji ↦ hupper j.1 j.2 i hji, ?_⟩
  have hpow_upper : ∀ (t : ℕ) (v : Fin a → K) (i : Fin a), a ≤ i.1 + t → ((ρ ^ t) v) i = 0 := by
    intro t
    induction t with
    | zero => intro v i hi; exfalso; have := i.2; omega
    | succ t ih =>
      intro v i hi
      rw [pow_succ', Module.End.mul_apply]
      have hv : (ρ ^ t) v = ∑ j : Fin a, ((ρ ^ t) v j) •
          Pi.single (M := fun _ : Fin a ↦ K) j (1 : K) := by
        funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hv, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hji : j.1 ≤ i.1
      · rw [hupper j.1 j.2 i hji, mul_zero]
      · rw [ih v j (by omega), zero_mul]
  apply LinearMap.ext; intro v; funext i
  exact hpow_upper a v i (by omega)

/-- Block-matrix negligibility on a finite direct sum `∀ i, Q i`. -/
lemma isNegligible_pi_of_blocks {ι : Type*} [Finite ι] [DecidableEq ι]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    [∀ i, FiniteDimensional K (Q i)]
    {D : ∀ i, Module.End K (Q i)} {f : Module.End K (∀ i, Q i)}
    (hblock : ∀ i j, IsNegligible (D i) (D j)
      ((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i)))) :
    IsNegligible (LinearMap.piMap D) (LinearMap.piMap D) f := by
  have : Fintype ι := Fintype.ofFinite ι
  have hdecomp : f = ∑ i : ι, ∑ j : ι,
      (LinearMap.single K Q j).comp
        (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp (LinearMap.proj i)) := by
    apply LinearMap.ext; intro v; funext j
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have hinner : ∀ i : ι,
        (∑ j' : ι, LinearMap.single K Q j' (f (LinearMap.single K Q i (v i)) j') j) =
        f (LinearMap.single K Q i (v i)) j := fun i ↦ by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_eq : ∑ i : ι,
        (∑ j' : ι, (LinearMap.single K Q j') ((f ((LinearMap.single K Q i) (v i))) j') j) =
        ∑ i : ι, f (LinearMap.single K Q i (v i)) j :=
      Finset.sum_congr rfl fun i _ ↦ hinner i
    rw [hsum_eq]
    have hv : v = ∑ i : ι, LinearMap.single K Q i (v i) := by
      funext t; rw [Finset.sum_apply, Finset.sum_eq_single t]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hv, map_sum]
    rw [Finset.sum_apply]
  rw [hdecomp]
  have hsum_neg : ∀ s : Finset ι,
      IsNegligible (LinearMap.piMap D) (LinearMap.piMap D)
        (∑ i ∈ s, ∑ j : ι, (LinearMap.single K Q j).comp
          (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp
            (LinearMap.proj i))) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [isNegligible_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine isNegligible_add ?_ ih
      have hinner_neg : ∀ t : Finset ι,
          IsNegligible (LinearMap.piMap D) (LinearMap.piMap D)
            (∑ j ∈ t, (LinearMap.single K Q j).comp
              (((LinearMap.proj j).comp (f.comp (LinearMap.single K Q i))).comp
                (LinearMap.proj i))) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [isNegligible_zero]
        | insert j t hj iht =>
          rw [Finset.sum_insert hj]
          refine isNegligible_add ?_ iht
          refine isNegligible_comp_left
            (isNegligible_comp_right (hblock i j) (fun _ ↦ rfl)) (fun y ↦ ?_)
          funext r
          by_cases hr : r = j
          · subst hr; simp [LinearMap.piMap]
          · simp [LinearMap.piMap, Pi.single_eq_of_ne hr]
      exact hinner_neg Finset.univ
  exact hsum_neg Finset.univ

end RadicalAndPiNegligibility

/-! ### 2. Commuting Layer Parity (`HasLayerParity`) & `PSplitSpace` of Jordan Blocks -/

section LayerParityPrimitives

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Commuting layer-parity property `HasLayerParity p D x hDx ε`: for every non-free `P`-layer
`1 ≤ c' ≤ p - 1`, `bottomLayerMap D x hDx c'` has parity `ε + c' + 1` modulo `2`. -/
def HasLayerParity [FiniteDimensional K M] (p : ℕ)
    (D x : Module.End K M) (hDx : Commute D x) (ε : ZMod 2) : Prop :=
  ∀ c', 1 ≤ c' → c' ≤ p - 1 → HasParity p (bottomLayerMap D x hDx c') (ε + (c' : ZMod 2) + 1)

/-- Conjugacy invariance of `HasLayerParity`. -/
lemma hasLayerParity_conj [FiniteDimensional K M] [FiniteDimensional K N]
    {p : ℕ} {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (e : M ≃ₗ[K] N)
    (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v))
    {ε : ZMod 2} (h : HasLayerParity p DN xN hN ε) :
    HasLayerParity p DM xM hM ε := fun c' hc1 hcp d hd hne ↦ by
  refine h c' hc1 hcp d hd ?_
  rwa [← blockCount_conj' _ _ (bottomLayerEquiv DM DN e heD c')
    (bottomLayerEquiv_map hM hN e heD hex c') d]

/-- Operator-equality congruence for `HasLayerParity`. -/
lemma hasLayerParity_congr_ops [FiniteDimensional K M] {p : ℕ}
    {D₁ D₂ x₁ x₂ : Module.End K M} (hD : D₁ = D₂) (hx : x₁ = x₂)
    (h₁ : Commute D₁ x₁) (h₂ : Commute D₂ x₂) {ε : ZMod 2}
    (h : HasLayerParity p D₂ x₂ h₂ ε) :
    HasLayerParity p D₁ x₁ h₁ ε := by
  subst hD; subst hx; exact h

/-- `HasLayerParity` holds vacuously on any subsingleton space. -/
lemma hasLayerParity_of_subsingleton [FiniteDimensional K M] [Subsingleton M]
    (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) (ε : ZMod 2) :
    HasLayerParity p D x hDx ε := fun c' _ _ d _ hne ↦ by
  have _ : Subsingleton (BottomLayer D c') := by
    refine ⟨fun a b ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu⟩, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv⟩, rfl⟩
    congr 1; exact Subtype.ext (Subsingleton.elim u v)
  exact absurd (blockCount_of_subsingleton _ d) hne

/-- `HasLayerParity` is preserved by finite direct sums (`LinearMap.piMap`). -/
lemma hasLayerParity_piMap {ι : Type*} [Finite ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    {p : ℕ} {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i))
    {ε : ZMod 2} (h : ∀ i, HasLayerParity p (D i) (x i) (hDx i) ε) :
    HasLayerParity p (LinearMap.piMap D) (LinearMap.piMap x) (commute_piMap hDx) ε := by
  have : Fintype ι := Fintype.ofFinite ι
  intro c' hc1 hcp d hd hne
  rw [blockCount_bottomLayerMap_piMap hDx c' d] at hne
  have hex : ∃ i : ι, blockCount (bottomLayerMap (D i) (x i) (hDx i) c') d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero fun i _ ↦ hall i)
  obtain ⟨i, hi⟩ := hex
  exact h i c' hc1 hcp d hd hi

/-- Unipotency passes to every `P`-layer `bottomLayerMap D x hDx c`. -/
lemma isUnipotent_bottomLayerMap {DM xM : Module.End K M} (hM : Commute DM xM)
    (hxM : IsUnipotent xM) (c : ℕ) :
    IsUnipotent (bottomLayerMap DM xM hM c) := by
  rcases hxM with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hpow : ∀ t (z : BottomLayer DM c),
      ((bottomLayerMap DM xM hM c - 1) ^ t) z =
      bottomLayerHom DM DM ((xM - 1) ^ t) (fun v ↦ by
        have h1 : Commute DM (xM - 1) := Commute.sub_right hM (Commute.one_right DM)
        exact (LinearMap.congr_fun (Commute.pow_right h1 t).eq v).symm) c z := by
    intro t; induction t with
    | zero =>
      intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
      simp [bottomLayerHom_mkQ]
    | succ t iht =>
      intro z
      rw [pow_succ', Module.End.mul_apply, iht]
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
      simp only [bottomLayerHom_mkQ, LinearMap.sub_apply, Module.End.one_apply,
        bottomLayerMap_mkQ, ← Submodule.Quotient.mk_sub]
      congr 1; apply Subtype.ext
      simp [pow_succ', Module.End.mul_apply]
  apply LinearMap.ext; intro z
  rw [hpow k z]
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  convert Submodule.zero_mem (layerDen DM c)
  exact Subtype.ext (show ((xM - 1) ^ k) v = 0 by rw [hk]; rfl)

/-- `HasLayerParity` is multiplicative under tensor products (shifts parity by `ε₁ + ε₂ + 1`). -/
lemma hasLayerParity_tensor [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN)
    (hxM : IsUnipotent xM) (hxN : IsUnipotent xN)
    {ε₁ ε₂ : ZMod 2} (h₁ : HasLayerParity p DM xM hM ε₁) (h₂ : HasLayerParity p DN xN hN ε₂) :
    HasLayerParity p (tensorDiff DM DN) (TensorProduct.map xM xN)
      (commute_tensorDiff_tensorMap hM hN) (ε₁ + ε₂ + 1) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hlaw := tensorParityLaw_unconditional (K := K) p hp_odd
  intro c hc1 hcp d hd hne
  rw [blockCount_bottomLayerMap_tensor p hDM hDN hM hN hc1 hcp d] at hne
  have hex : ∃ a ∈ Finset.Icc 1 (p - 1), ∃ b ∈ Finset.Icc 1 (p - 1),
      blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c *
        blockCount (TensorProduct.map (bottomLayerMap DM xM hM a)
          (bottomLayerMap DN xN hN b)) d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ hall a ha b hb)
  obtain ⟨a, ha, b, hb, hprod⟩ := hex
  rw [Finset.mem_Icc] at ha hb
  have h1pos : 0 < blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c :=
    Nat.pos_of_ne_zero (left_ne_zero_of_mul hprod)
  have h2ne : blockCount (TensorProduct.map (bottomLayerMap DM xM hM a)
      (bottomLayerMap DN xN hN b)) d ≠ 0 := right_ne_zero_of_mul hprod
  have handvd : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt ha.1 (by omega)
  have hbndvd : ¬ p ∣ b := Nat.not_dvd_of_pos_of_lt hb.1 (by omega)
  have hcndvd : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc1 (by omega)
  have hc_par : (c : ZMod 2) = ((a + b - 1 : ℕ) : ZMod 2) :=
    hlaw a b c handvd hbndvd hcndvd h1pos
  have hd_par := hasParity_tensor_unconditional p hp2
    (isUnipotent_bottomLayerMap hM hxM a) (isUnipotent_bottomLayerMap hN hxN b)
    (h₁ a ha.1 ha.2) (h₂ b hb.1 hb.2) d hd h2ne
  rw [hd_par, hc_par, Nat.cast_sub (by omega : 1 ≤ a + b), Nat.cast_add, Nat.cast_one]
  have hsub : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
  rw [hsub]
  ring

/-- Generic exponential-product `HasLayerParity` transfer across any direct-sum tensor equivalence
`(∀ i : Fin (n + 1), FM i.1 ⊗ FN (n - i.1)) ≃ₗ[K] FMN` (covers both `⋀^n(M × N)` and
`T_p^n(M × N)` across arbitrary universes). -/
lemma hasLayerParity_expProd (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (σ : ZMod 2) (n : ℕ)
    {FM FN : ℕ → Type*}
    [∀ a, AddCommGroup (FM a)] [∀ a, Module K (FM a)] [∀ a, FiniteDimensional K (FM a)]
    [∀ b, AddCommGroup (FN b)] [∀ b, Module K (FN b)] [∀ b, FiniteDimensional K (FN b)]
    {FMN : Type*} [AddCommGroup FMN] [Module K FMN] [FiniteDimensional K FMN]
    {DM xM : ∀ a, Module.End K (FM a)} {DN xN : ∀ b, Module.End K (FN b)}
    {DMN xMN : Module.End K FMN}
    (hDM : ∀ a ≤ n, DM a ^ p = 0) (hDN : ∀ b ≤ n, DN b ^ p = 0)
    (hM : ∀ a, Commute (DM a) (xM a)) (hN : ∀ b, Commute (DN b) (xN b))
    (hMN : Commute DMN xMN)
    (hxM : ∀ a ≤ n, IsUnipotent (xM a)) (hxN : ∀ b ≤ n, IsUnipotent (xN b))
    (eProd : (∀ i : Fin (n + 1), FM i.1 ⊗[K] FN (n - i.1)) ≃ₗ[K] FMN)
    (heD : ∀ z, eProd (LinearMap.piMap (fun i ↦ tensorDiff (DM i.1) (DN (n - i.1))) z) =
      DMN (eProd z))
    (hex : ∀ z, eProd (LinearMap.piMap (fun i ↦ TensorProduct.map (xM i.1) (xN (n - i.1))) z) =
      xMN (eProd z))
    (hFM : ∀ a ≤ n, HasLayerParity p (DM a) (xM a) (hM a) ((a : ZMod 2) * σ + 1))
    (hFN : ∀ b ≤ n, HasLayerParity p (DN b) (xN b) (hN b) ((b : ZMod 2) * σ + 1)) :
    HasLayerParity p DMN xMN hMN ((n : ZMod 2) * σ + 1) := by
  let Q := fun i : Fin (n + 1) ↦ FM i.1 ⊗[K] FN (n - i.1)
  let DQ : ∀ i, Module.End K (Q i) := fun i ↦ tensorDiff (DM i.1) (DN (n - i.1))
  let xQ : ∀ i, Module.End K (Q i) := fun i ↦ TensorProduct.map (xM i.1) (xN (n - i.1))
  have hQ_comm : ∀ i, Commute (DQ i) (xQ i) := fun i ↦
    commute_tensorDiff_tensorMap (hM i.1) (hN (n - i.1))
  have hpi : HasLayerParity p (LinearMap.piMap DQ) (LinearMap.piMap xQ)
      (commute_piMap hQ_comm) ((n : ZMod 2) * σ + 1) := by
    refine hasLayerParity_piMap hQ_comm fun i ↦ ?_
    have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    have hten := hasLayerParity_tensor p hp_odd
      (hDM i.1 hi_le) (hDN (n - i.1) (Nat.sub_le n i.1))
      (hM i.1) (hN (n - i.1))
      (hxM i.1 hi_le) (hxN (n - i.1) (Nat.sub_le n i.1))
      (hFM i.1 hi_le) (hFN (n - i.1) (Nat.sub_le n i.1))
    have hpar : ((i.1 : ZMod 2) * σ + 1) + (((n - i.1 : ℕ) : ZMod 2) * σ + 1) + 1 =
        (n : ZMod 2) * σ + 1 := by
      have hsum : ((i.1 : ZMod 2) + ((n - i.1 : ℕ) : ZMod 2)) = (n : ZMod 2) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hi_le]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      calc ((i.1 : ZMod 2) * σ + 1) + (((n - i.1 : ℕ) : ZMod 2) * σ + 1) + 1
          = ((i.1 : ZMod 2) + ((n - i.1 : ℕ) : ZMod 2)) * σ + 1 + (1 + 1) := by ring
        _ = (n : ZMod 2) * σ + 1 := by rw [hsum, h2, add_zero]
    rwa [hpar] at hten
  refine hasLayerParity_conj hMN (commute_piMap hQ_comm) eProd.symm (fun z ↦ ?_) (fun z ↦ ?_) hpi
  · apply eProd.injective
    rw [LinearEquiv.apply_symm_apply, heD, LinearEquiv.apply_symm_apply]
  · apply eProd.injective
    rw [LinearEquiv.apply_symm_apply, hex, LinearEquiv.apply_symm_apply]

/-- Generic `c = 1` (`D = 0`) layer-parity transfer: if `D = 0` on `N` and `e : M ≃ₗ[K] N`
intertwines `(DM, xM)` with `(0, xN)`, then `HasParity p xN ε` yields
`HasLayerParity p DM xM _ ε`. -/
lemma hasLayerParity_of_zero_equiv [FiniteDimensional K M] [FiniteDimensional K N]
    {p : ℕ} {DM xM : Module.End K M} {xN : Module.End K N}
    (hM : Commute DM xM) (e : M ≃ₗ[K] N)
    (heD : ∀ v, e (DM v) = 0) (hex : ∀ v, e (xM v) = xN (e v))
    {ε : ZMod 2} (hP : HasParity p xN ε) :
    HasLayerParity p DM xM hM ε := by
  have h0comm : Commute (0 : Module.End K N) xN := Commute.zero_left _
  refine hasLayerParity_conj hM h0comm e heD hex ?_
  intro c' hc1 _ d hd hne
  by_cases hc1' : c' = 1
  · subst hc1'
    rw [blockCount_conj' _ _ bottomLayerZeroOneEquiv
      (bottomLayerZeroOneEquiv_map xN h0comm) d] at hne
    have hpar := hP d hd hne
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [hpar, Nat.cast_one, add_assoc, h2, add_zero]
  · exact absurd (blockCount_bottomLayerMap_zero_of_two_le xN h0comm (by omega) d) hne

/-- Commutation of `1 ⊗ shift c` and `jordanBlock w ⊗ 1`. -/
lemma commute_tensor_jordanBlock (w c : ℕ) :
    Commute (LinearMap.lTensor (Fin w → K) (shift K c))
      (LinearMap.rTensor (Fin c → K) (jordanBlock K w)) := by
  rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro u v; simp

/-- `(1 ⊗ shift c) ^ p = 0` whenever `c ≤ p`. -/
lemma lTensor_shift_pow_prime (p w c : ℕ) (hcp : c ≤ p) :
    (LinearMap.lTensor (Fin w → K) (shift K c)) ^ p = 0 := by
  have hpow : ∀ t, (LinearMap.lTensor (Fin w → K) (shift K c)) ^ t =
      LinearMap.lTensor (Fin w → K) (shift K c ^ t) := fun t ↦ by
    induction t with
    | zero => apply TensorProduct.ext'; intro u v; simp
    | succ t ih =>
      apply TensorProduct.ext'; intro u v
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih]
      simp
  rw [hpow, shift_pow_eq_zero_of_le K hcp, LinearMap.lTensor_zero]

/-- Explicit `P`-split equivalence for a Jordan block `J_{k*s + r}` (`s = p^i`, `1 ≤ k ≤ p - 1`,
`r ≤ s`): `PSplitSpace p (J_m^s - 1) ≃ₗ[K] (J_{s - r} ⊠ J_k^P) × (J_r ⊠ J_{k + 1}^P)`
intertwining both `pSplitDiff` and `pSplitOp`. -/
theorem pSplit_jordanBlock_equiv (p : ℕ) [Fact p.Prime] [CharP K p]
    {i k r : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrs : r ≤ p ^ i) :
    let s := p ^ i
    let m := k * s + r
    ∃ eAll : PSplitSpace p (jordanBlock K m ^ s - 1) ≃ₗ[K]
        (((Fin (s - r) → K) ⊗[K] (Fin k → K)) × ((Fin r → K) ⊗[K] (Fin (k + 1) → K))),
      (∀ v, eAll (pSplitDiff p (jordanBlock K m ^ s - 1) v) =
        LinearMap.prodMap (LinearMap.lTensor (Fin (s - r) → K) (shift K k))
          (LinearMap.lTensor (Fin r → K) (shift K (k + 1))) (eAll v)) ∧
      (∀ v, eAll (pSplitOp p (jordanBlock K m ^ s - 1) (jordanBlock K m)
          (commute_pow_sub_one (jordanBlock K m) s) v) =
        LinearMap.prodMap (LinearMap.rTensor (Fin k → K) (jordanBlock K (s - r)))
          (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)) (eAll v)) := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  set s := p ^ i with hs_def
  set m := k * s + r with hm_def
  have hlayer_len : ∀ c : Fin p,
      min s (m - c.1 * s) - min s (m - (c.1 + 1) * s) =
        if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0 := fun c ↦ by
    by_cases hck : c.1 + 1 = k
    · simp only [hck, ↓reduceIte]
      have h1 : m - c.1 * s = s + r := by
        have : c.1 * s + s = k * s := by rw [← hck, add_mul, one_mul]
        omega
      have h2 : m - k * s = r := by omega
      rw [h1, h2, min_eq_left (by omega : s ≤ s + r), min_eq_right hrs]
    · simp only [hck, ↓reduceIte]
      by_cases hck1 : c.1 + 1 = k + 1
      · simp only [hck1, ↓reduceIte]
        have hc_eq : c.1 = k := by omega
        rw [hc_eq]
        have h1 : m - k * s = r := by omega
        have h2 : m - (k + 1) * s = 0 := by rw [add_mul, one_mul]; omega
        rw [h1, h2, min_eq_right hrs, Nat.min_zero, Nat.sub_zero]
      · simp only [hck1, ↓reduceIte]
        by_cases hlt : c.1 + 1 < k
        · have h1 : s ≤ m - c.1 * s := by
            have : (c.1 + 1) * s ≤ k * s := Nat.mul_le_mul_right s hlt.le
            rw [add_mul, one_mul] at this; omega
          have h2 : s ≤ m - (c.1 + 1) * s := by
            have hle2 : (c.1 + 2) * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
            have hmul : (c.1 + 2) * s = (c.1 + 1) * s + s := by ring
            omega
          rw [min_eq_left h1, min_eq_left h2, Nat.sub_self]
        · have hge : k + 2 ≤ c.1 + 1 := by omega
          have h1 : m - c.1 * s = 0 := by
            have : (k + 1) * s ≤ c.1 * s := Nat.mul_le_mul_right s (by omega)
            rw [add_mul, one_mul] at this; omega
          have h2 : m - (c.1 + 1) * s = 0 := by
            have : (k + 1) * s ≤ (c.1 + 1) * s := Nat.mul_le_mul_right s (by omega)
            rw [add_mul, one_mul] at this; omega
          rw [h1, h2, Nat.min_zero, Nat.sub_self]
  have hD_eq : jordanBlock K m ^ s - 1 = shift K m ^ s := by
    have h := sub_one_pow_prime_pow p (jordanBlock K m) i
    rw [jordanBlock_sub_one] at h; exact h.symm
  have hlayer_equiv : ∀ c : Fin p,
      ∃ e : BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1) ≃ₗ[K]
          (Fin (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0) → K),
        ∀ w, e (bottomLayerMap (jordanBlock K m ^ s - 1) (jordanBlock K m)
            (commute_pow_sub_one (jordanBlock K m) s) (c.1 + 1) w) =
          jordanBlock K (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0)
            (e w) := by
    intro c
    have hlen' : min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s) =
        if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0 := by
      simpa using hlayer_len c
    have hcomm_s : Commute (shift K m ^ s) (jordanBlock K m) := by
      rw [← hD_eq]; exact commute_pow_sub_one (jordanBlock K m) s
    let e1 : BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1) ≃ₗ[K]
        BottomLayer (shift K m ^ s) (c.1 + 1) :=
      bottomLayerEquiv _ _ (LinearEquiv.refl K _) (fun v ↦ by rw [hD_eq]; rfl) (c.1 + 1)
    let e2 := bottomLayerJordanBlockEquiv (K := K) m s (c.1 + 1)
    let e3 : (Fin (min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s)) → K) ≃ₗ[K]
        (Fin (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0) → K) :=
      LinearEquiv.funCongrLeft K K (finCongr hlen'.symm)
    refine ⟨(e1.trans e2).trans e3, fun w ↦ ?_⟩
    have h1 := bottomLayerEquiv_map (commute_pow_sub_one (jordanBlock K m) s) hcomm_s
      (LinearEquiv.refl K _) (fun v ↦ by rw [hD_eq]; rfl) (fun _ ↦ rfl) (c.1 + 1) w
    have h2 := bottomLayerJordanBlockEquiv_map (K := K) m s (c.1 + 1) hcomm_s (e1 w)
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, h1, h2]
    funext t
    change (jordanBlock K _ (e2 (e1 w))) (finCongr hlen'.symm t) =
      jordanBlock K _ (fun j ↦ e2 (e1 w) (finCongr hlen'.symm j)) t
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply]
    congr 1
    rw [show shift K (min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s)) =
        shift K (min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s)) ^ 1 from
        (pow_one _).symm,
      show shift K (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0) =
        shift K (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0) ^ 1 from
        (pow_one _).symm,
      shift_pow_apply, shift_pow_apply]
    by_cases ht : t.1 + 1 < (if c.1 + 1 = k then s - r else if c.1 + 1 = k + 1 then r else 0)
    · have ht' : t.1 + 1 < min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s) := by omega
      simp only [finCongr_apply, Fin.val_cast, ht, ht', ↓reduceDIte]
      congr 1
    · have ht' : ¬ t.1 + 1 < min s (m - (c.1 + 1 - 1) * s) - min s (m - (c.1 + 1) * s) := by omega
      simp only [finCongr_apply, Fin.val_cast, ht, ht', ↓reduceDIte]
  choose eLayer heLayer using hlayer_equiv
  let cK : Fin p := ⟨k - 1, by omega⟩
  let cK1 : Fin p := ⟨k, by omega⟩
  have hcK_eq : cK.1 + 1 = k := by dsimp [cK]; omega
  have hcK1_eq : cK1.1 + 1 = k + 1 := rfl
  have hcK_ne : cK ≠ cK1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [cK, cK1] at this; omega
  let eK_fin : (Fin (if cK.1 + 1 = k then s - r else if cK.1 + 1 = k + 1 then r else 0) → K) ≃ₗ[K]
      (Fin (s - r) → K) :=
    LinearEquiv.funCongrLeft K K (finCongr (by simp [hcK_eq]))
  let eK1_fin :
      (Fin (if cK1.1 + 1 = k then s - r else if cK1.1 + 1 = k + 1 then r else 0) → K) ≃ₗ[K]
      (Fin r → K) :=
    LinearEquiv.funCongrLeft K K (finCongr (by simp [hcK1_eq]))
  let eK_P : (Fin (cK.1 + 1) → K) ≃ₗ[K] (Fin k → K) :=
    LinearEquiv.funCongrLeft K K (finCongr hcK_eq.symm)
  let eK1_P : (Fin (cK1.1 + 1) → K) ≃ₗ[K] (Fin (k + 1) → K) :=
    LinearEquiv.funCongrLeft K K (finCongr hcK1_eq.symm)
  let eK : (BottomLayer (jordanBlock K m ^ s - 1) (cK.1 + 1) ⊗[K] (Fin (cK.1 + 1) → K)) ≃ₗ[K]
      ((Fin (s - r) → K) ⊗[K] (Fin k → K)) :=
    TensorProduct.congr ((eLayer cK).trans eK_fin) eK_P
  let eK1 : (BottomLayer (jordanBlock K m ^ s - 1) (cK1.1 + 1) ⊗[K] (Fin (cK1.1 + 1) → K)) ≃ₗ[K]
      ((Fin r → K) ⊗[K] (Fin (k + 1) → K)) :=
    TensorProduct.congr ((eLayer cK1).trans eK1_fin) eK1_P
  have hother_sub : ∀ c : Fin p, c ≠ cK → c ≠ cK1 →
      Subsingleton
        (BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1) ⊗[K] (Fin (c.1 + 1) → K)) := by
    intro c hc1 hc2
    have hne1 : c.1 + 1 ≠ k := fun h ↦ hc1 (Fin.ext (by dsimp [cK]; omega))
    have hne2 : c.1 ≠ k := fun h ↦ hc2 (Fin.ext h)
    have hdim0 : finrank K (BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1)) = 0 := by
      rw [(eLayer c).finrank_eq]; simp [hne1, hne2]
    have _ : Subsingleton (BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1)) :=
      Module.finrank_zero_iff.mp hdim0
    infer_instance
  let eAll : PSplitSpace p (jordanBlock K m ^ s - 1) ≃ₗ[K]
      (((Fin (s - r) → K) ⊗[K] (Fin k → K)) × ((Fin r → K) ⊗[K] (Fin (k + 1) → K))) :=
    { toFun := fun v ↦ (eK (v cK), eK1 (v cK1))
      invFun := fun xy c ↦
        if h1 : c = cK then h1 ▸ eK.symm xy.1
        else if h2 : c = cK1 then h2 ▸ eK1.symm xy.2
        else 0
      map_add' := fun _ _ ↦ by ext <;> simp [map_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul]
      left_inv := fun v ↦ by
        funext c
        by_cases h1 : c = cK
        · subst h1; simp
        · by_cases h2 : c = cK1
          · subst h2; simp [h1]
          · simp only [h1, h2, ↓reduceDIte]
            have _ := hother_sub c h1 h2; exact Subsingleton.elim _ _
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp [hcK_ne.symm] }
  have hfunCongr_shift : ∀ {a b : ℕ} (hab : a = b) (v : Fin a → K),
      LinearEquiv.funCongrLeft K K (finCongr hab.symm) (shift K a v) =
        shift K b (LinearEquiv.funCongrLeft K K (finCongr hab.symm) v) := by
    rintro a _ rfl v; rfl
  have hfunCongr_jb : ∀ {a b : ℕ} (hab : a = b) (v : Fin a → K),
      LinearEquiv.funCongrLeft K K (finCongr hab.symm) (jordanBlock K a v) =
        jordanBlock K b (LinearEquiv.funCongrLeft K K (finCongr hab.symm) v) := by
    rintro a _ rfl v; rfl
  refine ⟨eAll, fun v ↦ ?_, fun v ↦ ?_⟩
  · refine Prod.ext ?_ ?_
    · change eK (LinearMap.lTensor _ (shift K (cK.1 + 1)) (v cK)) =
        LinearMap.lTensor _ (shift K k) (eK (v cK))
      induction v cK using TensorProduct.inductionOn with
      | tmul u w =>
        simp only [eK, LinearMap.lTensor_tmul, TensorProduct.congr_tmul, eK_P,
          hfunCongr_shift hcK_eq]
      | add a b ha hb => simp [map_add, ha, hb]
    · change eK1 (LinearMap.lTensor _ (shift K (cK1.1 + 1)) (v cK1)) =
        LinearMap.lTensor _ (shift K (k + 1)) (eK1 (v cK1))
      induction v cK1 using TensorProduct.inductionOn with
      | tmul u w =>
        simp only [eK1, LinearMap.lTensor_tmul, TensorProduct.congr_tmul, eK1_P,
          hfunCongr_shift hcK1_eq]
      | add a b ha hb => simp [map_add, ha, hb]
  · refine Prod.ext ?_ ?_
    · change eK (LinearMap.rTensor _ (bottomLayerMap _ _ _ (cK.1 + 1)) (v cK)) =
        LinearMap.rTensor _ (jordanBlock K (s - r)) (eK (v cK))
      induction v cK using TensorProduct.inductionOn with
      | tmul u w =>
        simp only [eK, LinearMap.rTensor_tmul, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
          heLayer cK u, eK_fin]
        congr 1; exact hfunCongr_jb (by simp [hcK_eq]) _
      | add a b ha hb => simp [map_add, ha, hb]
    · change eK1 (LinearMap.rTensor _ (bottomLayerMap _ _ _ (cK1.1 + 1)) (v cK1)) =
        LinearMap.rTensor _ (jordanBlock K r) (eK1 (v cK1))
      induction v cK1 using TensorProduct.inductionOn with
      | tmul u w =>
        simp only [eK1, LinearMap.rTensor_tmul, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
          heLayer cK1 u, eK1_fin]
        congr 1
        exact hfunCongr_jb (by simp [hcK1_eq]) _
      | add a b ha hb => simp [map_add, ha, hb]

end LayerParityPrimitives

/-! ### 3. Graded Exponential Algebra Functors (`ExpAlgData`) -/

section ExpAlgFunctorSection

universe u

/-- Interface for a graded exponential `K`-algebra functor `M ↦ Alg M = ⨁_{n ≥ 0} deg M n`
(instantiated by both exterior algebras `⋀^• M` and truncated symmetric algebras `T_p^• M`). -/
structure ExpAlgData (K : Type u) [Field K]
    (Alg : ∀ (M : Type u) [AddCommGroup M] [Module K M], Type u)
    [∀ (M : Type u) [AddCommGroup M] [Module K M], Ring (Alg M)]
    [∀ (M : Type u) [AddCommGroup M] [Module K M], Algebra K (Alg M)] where
  deg : ∀ (M : Type u) [AddCommGroup M] [Module K M], ℕ → Submodule K (Alg M)
  finiteDimensional_deg : ∀ (M : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (n : ℕ), FiniteDimensional K (deg M n)
  one_mem_deg_zero : ∀ (M : Type u) [AddCommGroup M] [Module K M], (1 : Alg M) ∈ deg M 0
  mul_mem_deg : ∀ {M : Type u} [AddCommGroup M] [Module K M] {m n : ℕ} {a b : Alg M},
    a ∈ deg M m → b ∈ deg M n → a * b ∈ deg M (m + n)
  algMap : ∀ {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N],
    (M →ₗ[K] N) → (Alg M →ₐ[K] Alg N)
  algMap_id : ∀ (M : Type u) [AddCommGroup M] [Module K M],
    algMap (LinearMap.id : M →ₗ[K] M) = AlgHom.id K (Alg M)
  algMap_comp : ∀ {M N P : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module K P] (g : N →ₗ[K] P) (f : M →ₗ[K] N),
    algMap (g.comp f) = (algMap g).comp (algMap f)
  algMap_mem_deg : ∀ {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) {n : ℕ} {x : Alg M}, x ∈ deg M n → algMap f x ∈ deg N n
  algMap_zero_of_pos : ∀ {M : Type u} [AddCommGroup M] [Module K M] {d : ℕ} {z : Alg M},
    z ∈ deg M d → 1 ≤ d → algMap (0 : M →ₗ[K] M) z = 0
  degZeroEquiv : ∀ (M : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
    deg M 0 ≃ₗ[K] K
  degZeroEquiv_symm_apply : ∀ (M : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (c : K), (degZeroEquiv M).symm c = c • ⟨1, one_mem_deg_zero M⟩
  prodEquiv : ∀ (M N : Type u) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (n : ℕ),
    (∀ i : Fin (n + 1), deg M i.1 ⊗[K] deg N (n - i.1)) ≃ₗ[K] deg (M × N) n
  prodEquiv_single : ∀ {M N : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (n : ℕ) (i : Fin (n + 1))
    (u : deg M i.1) (v : deg N (n - i.1)),
    (prodEquiv M N n (LinearMap.single K _ i (u ⊗ₜ[K] v)) : Alg (M × N)) =
      algMap (LinearMap.inl K M N) u.1 * algMap (LinearMap.inr K M N) v.1

namespace ExpAlgData

variable {K : Type u} [Field K]
variable {Alg : ∀ (M : Type u) [AddCommGroup M] [Module K M], Type u}
variable [∀ (M : Type u) [AddCommGroup M] [Module K M], Ring (Alg M)]
variable [∀ (M : Type u) [AddCommGroup M] [Module K M], Algebra K (Alg M)]

instance instFiniteDimensionalDeg (F : ExpAlgData K Alg) (M : Type u)
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (n : ℕ) :
    FiniteDimensional K (F.deg M n) :=
  F.finiteDimensional_deg M n

/-- Degree-`n` functorial linear map `F.hom n f : F.deg M n →ₗ[K] F.deg N n`. -/
def hom (F : ExpAlgData K Alg) {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (n : ℕ) (f : M →ₗ[K] N) :
    F.deg M n →ₗ[K] F.deg N n where
  toFun x := ⟨F.algMap f x.1, F.algMap_mem_deg f x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp] lemma hom_coe (F : ExpAlgData K Alg) {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (n : ℕ) (f : M →ₗ[K] N) (x : F.deg M n) :
    (F.hom n f x : Alg N) = F.algMap f x.1 := rfl

lemma hom_id (F : ExpAlgData K Alg) {M : Type u} [AddCommGroup M] [Module K M] (n : ℕ) :
    F.hom n (LinearMap.id : M →ₗ[K] M) = LinearMap.id := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [hom_coe, F.algMap_id, AlgHom.id_apply]; rfl

lemma hom_one (F : ExpAlgData K Alg) {M : Type u} [AddCommGroup M] [Module K M] (n : ℕ) :
    F.hom n (1 : Module.End K M) = 1 := by
  simpa [Module.End.one_eq_id] using F.hom_id (M := M) n

lemma hom_comp (F : ExpAlgData K Alg) {M N P : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    (n : ℕ) (g : N →ₗ[K] P) (f : M →ₗ[K] N) :
    F.hom n (g.comp f) = (F.hom n g).comp (F.hom n f) := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  simp only [hom_coe, LinearMap.comp_apply, F.algMap_comp, AlgHom.comp_apply]

lemma hom_mul (F : ExpAlgData K Alg) {M : Type u} [AddCommGroup M] [Module K M]
    (n : ℕ) (g f : Module.End K M) :
    F.hom n (g * f) = F.hom n g * F.hom n f :=
  F.hom_comp n g f

lemma hom_pow (F : ExpAlgData K Alg) {M : Type u} [AddCommGroup M] [Module K M]
    (n : ℕ) (f : Module.End K M) (k : ℕ) :
    F.hom n (f ^ k) = F.hom n f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, F.hom_one]
  | succ k ih => rw [pow_succ, pow_succ, F.hom_mul, ih]

/-- Functorial linear equivalence `F.mapEquiv n e : F.deg M n ≃ₗ[K] F.deg N n`. -/
def mapEquiv (F : ExpAlgData K Alg) {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (n : ℕ) (e : M ≃ₗ[K] N) :
    F.deg M n ≃ₗ[K] F.deg N n :=
  LinearEquiv.ofLinearMap (F.hom n e.toLinearMap) (F.hom n e.symm.toLinearMap)
    (by rw [← F.hom_comp, LinearEquiv.comp_coe, e.symm_trans_self]; exact F.hom_id n)
    (by rw [← F.hom_comp, LinearEquiv.comp_coe, e.self_trans_symm]; exact F.hom_id n)

@[simp] lemma mapEquiv_coe (F : ExpAlgData K Alg) {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (n : ℕ) (e : M ≃ₗ[K] N) (x : F.deg M n) :
    (F.mapEquiv n e x : Alg N) = F.algMap e.toLinearMap x.1 := rfl

lemma mapEquiv_conj (F : ExpAlgData K Alg) {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N}
    (he : ∀ v, e (f v) = g (e v)) (n : ℕ) (w : F.deg M n) :
    F.mapEquiv n e (F.hom n f w) = F.hom n g (F.mapEquiv n e w) := by
  apply Subtype.ext
  simp only [mapEquiv_coe, hom_coe, ← AlgHom.comp_apply, ← F.algMap_comp]
  congr 2; apply LinearMap.ext; exact he

lemma mapEquiv_conj_sub_one (F : ExpAlgData K Alg) {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N}
    (he : ∀ v, e (f v) = g (e v)) (n : ℕ) (w : F.deg M n) :
    F.mapEquiv n e ((F.hom n f - 1) w) = (F.hom n g - 1) (F.mapEquiv n e w) := by
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, F.mapEquiv_conj e he n w]

/-- Degree cast equivalence `F.cast h : F.deg M a ≃ₗ[K] F.deg M b`. -/
def cast (F : ExpAlgData K Alg) {M : Type u} [AddCommGroup M] [Module K M]
    {a b : ℕ} (h : a = b) : F.deg M a ≃ₗ[K] F.deg M b :=
  LinearEquiv.ofEq _ _ (congrArg (F.deg M) h)

@[simp] lemma cast_coe (F : ExpAlgData K Alg) {M : Type u} [AddCommGroup M] [Module K M]
    {a b : ℕ} (h : a = b) (x : F.deg M a) : (F.cast h x : Alg M) = x.1 := rfl

/-- Graded multiplication `F.mul a b : F.deg M a →ₗ[K] F.deg M b →ₗ[K] F.deg M (a + b)`. -/
def mul (F : ExpAlgData K Alg) {M : Type u} [AddCommGroup M] [Module K M] (a b : ℕ) :
    F.deg M a →ₗ[K] F.deg M b →ₗ[K] F.deg M (a + b) where
  toFun x :=
    { toFun := fun y ↦ ⟨x.1 * y.1, F.mul_mem_deg x.2 y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm _ _ _) }
  map_add' _ _ := by apply LinearMap.ext; intro _; exact Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := by apply LinearMap.ext; intro _; exact Subtype.ext (smul_mul_assoc _ _ _)

@[simp] lemma mul_coe (F : ExpAlgData K Alg) {M : Type u} [AddCommGroup M] [Module K M]
    (a b : ℕ) (x : F.deg M a) (y : F.deg M b) :
    (F.mul a b x y : Alg M) = x.1 * y.1 := rfl

lemma commute_diff (F : ExpAlgData K Alg) {M : Type u} [AddCommGroup M] [Module K M]
    {D x : Module.End K M} (hDx : Commute D x) (n : ℕ) :
    Commute (F.hom n (1 + D) - 1) (F.hom n x) := by
  have h1 : Commute (1 + D) x := Commute.add_left (Commute.one_left x) hDx
  have h2 : Commute (F.hom n (1 + D)) (F.hom n x) := by
    rw [Commute, SemiconjBy, ← F.hom_mul, ← F.hom_mul, h1.eq]
  exact Commute.sub_left h2 (Commute.one_left _)

lemma one_add_sub_one_pow_prime (F : ExpAlgData K Alg) (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type u} [AddCommGroup M] [Module K M] {D : Module.End K M} (hD : D ^ p = 0) (n : ℕ) :
    (F.hom n (1 + D) - 1) ^ p = 0 := by
  have h1D : (1 + D) ^ p = 1 := by
    have h := sub_one_pow_prime_pow p (1 + D) 1
    rw [pow_one, add_sub_cancel_left, hD] at h
    exact sub_eq_zero.mp h.symm
  rw [← pow_one p, sub_one_pow_prime_pow p _ 1, pow_one, ← F.hom_pow, h1D, F.hom_one, sub_self]

lemma isUnipotent_hom (F : ExpAlgData K Alg) (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type u} [AddCommGroup M] [Module K M] {x : Module.End K M} (hx : IsUnipotent x) (n : ℕ) :
    IsUnipotent (F.hom n x) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hx
  have hle : k ≤ p ^ k := Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)
  have hpow : (x - 1) ^ (p ^ k) = 0 := by
    rw [show p ^ k = k + (p ^ k - k) by omega, pow_add, hk, zero_mul]
  have hx1 : x ^ (p ^ k) = 1 := by
    have h := sub_one_pow_prime_pow p x k
    rw [hpow] at h
    exact sub_eq_zero.mp h.symm
  refine ⟨p ^ k, ?_⟩
  rw [sub_one_pow_prime_pow p _ k, ← F.hom_pow, hx1, F.hom_one, sub_self]

lemma prodEquiv_naturality (F : ExpAlgData K Alg) {M N M' N' : Type u}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
    [AddCommGroup N'] [Module K N'] [FiniteDimensional K N']
    (f : M →ₗ[K] M') (g : N →ₗ[K] N') (n : ℕ)
    (z : ∀ i : Fin (n + 1), F.deg M i.1 ⊗[K] F.deg N (n - i.1)) :
    F.hom n (LinearMap.prodMap f g) (F.prodEquiv M N n z) =
      F.prodEquiv M' N' n
        (LinearMap.piMap (fun i : Fin (n + 1) ↦
          TensorProduct.map (F.hom i.1 f) (F.hom (n - i.1) g)) z) := by
  have hz : z = ∑ i : Fin (n + 1), LinearMap.single K _ i (z i) := by
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ j) h
  conv_lhs => rw [hz, map_sum, map_sum]
  conv_rhs => rw [hz, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : LinearMap.piMap (fun t : Fin (n + 1) ↦
        TensorProduct.map (F.hom t.1 f) (F.hom (n - t.1) g))
      (LinearMap.single K _ i (z i)) =
      LinearMap.single K _ i (TensorProduct.map (F.hom i.1 f) (F.hom (n - i.1) g) (z i)) := by
    funext j; by_cases hji : j = i
    · subst hji; simp [LinearMap.piMap]
    · simp [LinearMap.piMap, Pi.single_eq_of_ne hji]
  rw [hpi]
  induction z i using TensorProduct.inductionOn with
  | tmul u v =>
    apply Subtype.ext
    rw [hom_coe, F.prodEquiv_single, map_mul, TensorProduct.map_tmul, F.prodEquiv_single]
    congr 1
    · rw [← AlgHom.comp_apply, ← F.algMap_comp, hom_coe, ← AlgHom.comp_apply, ← F.algMap_comp]
      congr 2; apply LinearMap.ext; intro _; simp
    · rw [← AlgHom.comp_apply, ← F.algMap_comp, hom_coe, ← AlgHom.comp_apply, ← F.algMap_comp]
      congr 2; apply LinearMap.ext; intro _; simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]

lemma prodEquiv_diff (F : ExpAlgData K Alg) {M N : Type u}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (DM : Module.End K M) (DN : Module.End K N) (n : ℕ)
    (z : ∀ i : Fin (n + 1), F.deg M i.1 ⊗[K] F.deg N (n - i.1)) :
    (F.hom n (1 + LinearMap.prodMap DM DN) - 1) (F.prodEquiv M N n z) =
      F.prodEquiv M N n (LinearMap.piMap (fun i : Fin (n + 1) ↦
        tensorDiff (F.hom i.1 (1 + DM) - 1) (F.hom (n - i.1) (1 + DN) - 1)) z) := by
  have h1 : (1 + LinearMap.prodMap DM DN : Module.End K (M × N)) =
      LinearMap.prodMap (1 + DM) (1 + DN) := by
    apply LinearMap.ext; rintro ⟨_, _⟩; simp
  rw [LinearMap.sub_apply, Module.End.one_apply, h1, F.prodEquiv_naturality, ← map_sub]
  congr 1; funext i
  simp [LinearMap.piMap, tensorDiff]

/-- Single-block `sub_one` radical hypothesis for an exponential algebra functor `F`. -/
def SingleBlockSubOne (F : ExpAlgData K Alg) (p : ℕ) : Prop :=
  ∀ (a : ℕ), 1 ≤ a → a ≤ p →
    ∀ (ρ : Module.End K (Fin a → K)), IsInRad p (shift K a) (shift K a) ρ →
      ∀ n : ℕ,
        IsNegligible (F.hom n (1 + shift K a) - 1) (F.hom n (1 + shift K a) - 1)
          (F.hom n (1 + ρ) - 1)

/-- Single-block functorial map radical hypothesis for an exponential algebra functor `F`. -/
def SingleBlockMap (F : ExpAlgData K Alg) (p : ℕ) : Prop :=
  ∀ {N : Type u} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {a : ℕ}, 1 ≤ a → a ≤ p →
    ∀ {DN : Module.End K N}, DN ^ p = 0 →
      ∀ {T : (Fin a → K) →ₗ[K] N}, IsInRad p (shift K a) DN T →
        ∀ {m : ℕ}, 1 ≤ m →
          IsNegligible (F.hom m (1 + shift K a) - 1) (F.hom m (1 + DN) - 1) (F.hom m T)

/-! ### 4. Generic Radical-Splitting Engine on `ExpAlgData` -/

private lemma prodMap_sub_one_isNegligible (F : ExpAlgData K Alg)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    {f : Module.End K M} {g : Module.End K N}
    (hf : ∀ i, IsNegligible (F.hom i (1 + DM) - 1) (F.hom i (1 + DM) - 1) (F.hom i f - 1))
    (hg : ∀ j, IsNegligible (F.hom j (1 + DN) - 1) (F.hom j (1 + DN) - 1) (F.hom j g - 1))
    (n : ℕ) :
    IsNegligible (F.hom n (1 + LinearMap.prodMap DM DN) - 1)
      (F.hom n (1 + LinearMap.prodMap DM DN) - 1)
      (F.hom n (LinearMap.prodMap f g) - 1) := by
  let DP : ∀ i : Fin (n + 1), Module.End K (F.deg M i.1 ⊗[K] F.deg N (n - i.1)) :=
    fun i ↦ tensorDiff (F.hom i.1 (1 + DM) - 1) (F.hom (n - i.1) (1 + DN) - 1)
  let G : ∀ i : Fin (n + 1), Module.End K (F.deg M i.1 ⊗[K] F.deg N (n - i.1)) :=
    fun i ↦ TensorProduct.map (F.hom i.1 f) (F.hom (n - i.1) g) - 1
  have hG_neg : ∀ i, IsNegligible (DP i) (DP i) (G i) := fun i ↦ by
    have hsplit : G i =
        (LinearMap.rTensor (F.deg N (n - i.1)) (F.hom i.1 f - 1)).comp
          (LinearMap.lTensor (F.deg M i.1) (F.hom (n - i.1) g)) +
        LinearMap.lTensor (F.deg M i.1) (F.hom (n - i.1) g - 1) := by
      apply TensorProduct.ext'; intro u v
      simp only [G, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        Module.End.one_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    rw [hsplit]
    have hcomm_g : ∀ x, LinearMap.lTensor (F.deg M i.1) (F.hom (n - i.1) g) (DP i x) =
        DP i (LinearMap.lTensor (F.deg M i.1) (F.hom (n - i.1) g) x) := by
      have hg_comm : ∀ v, F.hom (n - i.1) g (F.hom (n - i.1) (1 + DN) v) =
          F.hom (n - i.1) (1 + DN) (F.hom (n - i.1) g v) := fun v ↦ by
        have h := (hg (n - i.1)).1 v
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at h
        rw [← sub_eq_zero]
        calc F.hom (n - i.1) g (F.hom (n - i.1) (1 + DN) v) -
              F.hom (n - i.1) (1 + DN) (F.hom (n - i.1) g v)
            = (F.hom (n - i.1) g (F.hom (n - i.1) (1 + DN) v) -
                F.hom (n - i.1) (1 + DN) v - (F.hom (n - i.1) g v - v)) -
              (F.hom (n - i.1) (1 + DN) (F.hom (n - i.1) g v) -
                F.hom (n - i.1) g v - (F.hom (n - i.1) (1 + DN) v - v)) := by abel
          _ = 0 := sub_eq_zero.mpr h
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [DP, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel,
          TensorProduct.map_tmul, LinearMap.lTensor_tmul, map_sub, hg_comm]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have h1 := isNegligible_tensor_right p (F.one_add_sub_one_pow_prime p hDN (n - i.1)) (hf i.1)
    have h2 := isNegligible_tensor_left p (F.one_add_sub_one_pow_prime p hDM i.1) (hg (n - i.1))
    exact isNegligible_add (isNegligible_comp_right h1 hcomm_g) h2
  have hpi : IsNegligible (LinearMap.piMap DP) (LinearMap.piMap DP) (LinearMap.piMap G) := by
    refine isNegligible_pi_of_blocks fun i j ↦ ?_
    by_cases hji : j = i
    · subst hji
      have hblk : (LinearMap.proj j).comp ((LinearMap.piMap G).comp (LinearMap.single K _ j)) =
          G j := by
        apply LinearMap.ext; intro x; simp [LinearMap.piMap]
      rw [hblk]; exact hG_neg j
    · have hblk : (LinearMap.proj j).comp ((LinearMap.piMap G).comp (LinearMap.single K _ i)) =
          0 := by
        apply LinearMap.ext; intro x; simp [LinearMap.piMap, Pi.single_eq_of_ne hji]
      rw [hblk]; exact isNegligible_zero _ _
  have hconj : F.hom n (LinearMap.prodMap f g) - 1 =
      (F.prodEquiv M N n).conj (LinearMap.piMap G) := by
    apply LinearMap.ext; intro v
    obtain ⟨z, rfl⟩ := (F.prodEquiv M N n).surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.sub_apply, Module.End.one_apply]
    rw [F.prodEquiv_naturality, ← map_sub]
    congr 1
  rw [hconj]
  exact isNegligible_conj (F.prodEquiv M N n) (fun w ↦ (F.prodEquiv_diff DM DN n w).symm) hpi

private lemma offDiag_block_formula (F : ExpAlgData K Alg)
    {M N : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (T : M →ₗ[K] N) (n : ℕ) (i : Fin (n + 1))
    (u : F.deg M i.1) (v : F.deg N (n - i.1)) :
    let φT : Module.End K (M × N) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id
    let eMM := F.prodEquiv M M i.1
    F.hom n φT (F.prodEquiv M N n (LinearMap.single K _ i (u ⊗ₜ[K] v))) =
      ∑ k : Fin (i.1 + 1),
        F.prodEquiv M N n (LinearMap.single K _ ⟨k.1, by omega⟩
          ((LinearMap.lTensor (F.deg M k.1)
            ((F.cast (by omega : i.1 - k.1 + (n - i.1) = n - k.1)).toLinearMap.comp
              (TensorProduct.lift (F.mul (i.1 - k.1) (n - i.1))))).comp
            ((TensorProduct.assoc K (F.deg M k.1) (F.deg N (i.1 - k.1))
                (F.deg N (n - i.1))).toLinearMap.comp
              (LinearMap.rTensor (F.deg N (n - i.1))
                (LinearMap.lTensor (F.deg M k.1) (F.hom (i.1 - k.1) T))))
            (((eMM.symm (F.hom i.1 diagM u)) k) ⊗ₜ[K] v))) := by
  intro φT diagM eMM
  apply Subtype.ext
  rw [hom_coe, F.prodEquiv_single, map_mul, AddSubmonoidClass.coe_finsetSum]
  have h1 : F.algMap φT (F.algMap (LinearMap.inl K M N) u.1) =
      (F.hom i.1 (LinearMap.prodMap LinearMap.id T) (F.hom i.1 diagM u) : Alg (M × N)) := by
    rw [hom_coe, hom_coe, ← AlgHom.comp_apply, ← F.algMap_comp, ← AlgHom.comp_apply,
      ← F.algMap_comp]
    congr 2; apply LinearMap.ext; intro m; exact Prod.ext rfl (by simp [φT, diagM])
  have h2 : F.algMap φT (F.algMap (LinearMap.inr K M N) v.1) =
      F.algMap (LinearMap.inr K M N) v.1 := by
    rw [← AlgHom.comp_apply, ← F.algMap_comp]
    congr 2; apply LinearMap.ext; intro y; exact Prod.ext rfl (by simp [φT])
  rw [h1, h2]
  have hu_decomp : F.hom i.1 diagM u =
      ∑ k : Fin (i.1 + 1), eMM (LinearMap.single K _ k (eMM.symm (F.hom i.1 diagM u) k)) := by
    have hsum : eMM.symm (F.hom i.1 diagM u) =
        ∑ k : Fin (i.1 + 1), LinearMap.single K _ k (eMM.symm (F.hom i.1 diagM u) k) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [← eMM.apply_symm_apply (F.hom i.1 diagM u), hsum, map_sum]
  conv_lhs => rw [hu_decomp, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [F.prodEquiv_naturality]
  have hpi : LinearMap.piMap (fun t : Fin (i.1 + 1) ↦
        TensorProduct.map (F.hom t.1 (LinearMap.id : M →ₗ[K] M)) (F.hom (i.1 - t.1) T))
      (LinearMap.single K _ k (eMM.symm (F.hom i.1 diagM u) k)) =
      LinearMap.single K _ k (LinearMap.lTensor (F.deg M k.1) (F.hom (i.1 - k.1) T)
        (eMM.symm (F.hom i.1 diagM u) k)) := by
    funext j; by_cases hjk : j = k
    · subst hjk; simp [LinearMap.piMap, LinearMap.lTensor, F.hom_id]
    · simp [LinearMap.piMap, Pi.single_eq_of_ne hjk]
  rw [hpi]
  set w := eMM.symm (F.hom i.1 diagM u) k
  induction w using TensorProduct.inductionOn with
  | tmul u₁ u₂ =>
    simp only [LinearMap.lTensor_tmul, F.prodEquiv_single, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, LinearEquiv.coe_coe,
      TensorProduct.lift.tmul, cast_coe, mul_coe, hom_coe]
    rw [mul_assoc, ← map_mul]
  | add a b ha hb =>
    simp only [map_add, TensorProduct.add_tmul, Submodule.coe_add, add_mul, ha, hb]

private lemma offDiag_coprod_top (F : ExpAlgData K Alg)
    {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (m : ℕ) (u : F.deg M m) :
    let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id
    let eMM := F.prodEquiv M M m
    eMM.symm (F.hom m diagM u) ⟨m, Nat.lt_succ_self m⟩ =
      u ⊗ₜ[K] (⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero M⟩ : F.deg M (m - m)) := by
  intro diagM eMM
  have h1 : F.hom m (LinearMap.fst K M M) (F.hom m diagM u) = u := by
    rw [← LinearMap.comp_apply, ← F.hom_comp]
    have hcomp : (LinearMap.fst K M M).comp diagM = LinearMap.id := by
      apply LinearMap.ext; intro x; rfl
    rw [hcomp, F.hom_id]; rfl
  have hsum : F.hom m diagM u =
      ∑ k : Fin (m + 1), eMM (LinearMap.single K _ k (eMM.symm (F.hom m diagM u) k)) := by
    have hs : eMM.symm (F.hom m diagM u) =
        ∑ k : Fin (m + 1), LinearMap.single K _ k (eMM.symm (F.hom m diagM u) k) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [← eMM.apply_symm_apply (F.hom m diagM u), hs, map_sum]
  have hkill : ∀ k : Fin (m + 1), k.1 < m →
      F.hom m (LinearMap.fst K M M)
        (eMM (LinearMap.single K _ k (eMM.symm (F.hom m diagM u) k))) = 0 := by
    intro k hk
    induction (eMM.symm (F.hom m diagM u) k) using TensorProduct.inductionOn with
    | tmul u₁ u₂ =>
      apply Subtype.ext
      rw [hom_coe, F.prodEquiv_single, map_mul, ZeroMemClass.coe_zero]
      have hzero : F.algMap (LinearMap.fst K M M) (F.algMap (LinearMap.inr K M M) u₂.1) = 0 := by
        rw [← AlgHom.comp_apply, ← F.algMap_comp]
        have hcomp : (LinearMap.fst K M M).comp (LinearMap.inr K M M) = 0 := by
          apply LinearMap.ext; intro _; rfl
        rw [hcomp]
        exact F.algMap_zero_of_pos u₂.2 (by omega)
      rw [hzero, mul_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
  have htop_pair : ∀ t : F.deg M m ⊗[K] F.deg M (m - m),
      ∃ w : F.deg M m,
        t = w ⊗ₜ[K] (⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero M⟩ : F.deg M (m - m)) := by
    intro t
    have h0 : ∀ y : F.deg M (m - m),
        ∃ c : K, y = c • ⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero M⟩ := fun y ↦ by
      have hsub : m - m = 0 := Nat.sub_self m
      let y0 : F.deg M 0 := F.cast hsub y
      let c := F.degZeroEquiv M y0
      refine ⟨c, Subtype.ext ?_⟩
      have hy0 : y0 = c • ⟨1, F.one_mem_deg_zero M⟩ := by
        rw [← F.degZeroEquiv_symm_apply M c]
        exact (LinearEquiv.symm_apply_apply (F.degZeroEquiv M) y0).symm
      have := congrArg Subtype.val hy0
      simpa [y0] using this
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨c, rfl⟩ := h0 b
      exact ⟨c • a, (TensorProduct.smul_tmul c a _).symm⟩
    | add x y hx hy =>
      obtain ⟨wx, rfl⟩ := hx; obtain ⟨wy, rfl⟩ := hy
      exact ⟨wx + wy, (TensorProduct.add_tmul wx wy _).symm⟩
  obtain ⟨w, hw⟩ := htop_pair (eMM.symm (F.hom m diagM u) ⟨m, Nat.lt_succ_self m⟩)
  rw [hsum, map_sum, Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩] at h1
  · rw [hw] at h1 ⊢
    have htop_eval : F.hom m (LinearMap.fst K M M)
        (eMM (LinearMap.single K _ ⟨m, Nat.lt_succ_self m⟩
          (w ⊗ₜ[K] ⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero M⟩))) = w := by
      apply Subtype.ext
      rw [hom_coe, F.prodEquiv_single, map_mul, map_one, map_one, mul_one,
        ← AlgHom.comp_apply, ← F.algMap_comp]
      have hcomp : (LinearMap.fst K M M).comp (LinearMap.inl K M M) = LinearMap.id := by
        apply LinearMap.ext; intro _; rfl
      rw [hcomp, F.algMap_id, AlgHom.id_apply]
    rw [htop_eval] at h1
    rw [h1]
  · intro k _ hk
    exact hkill k (by have := k.2; have : k.1 ≠ m := fun h ↦ hk (Fin.ext h); omega)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma offDiag_upper_block_zero (F : ExpAlgData K Alg)
    {M N : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (T : M →ₗ[K] N) (n : ℕ) (i j : Fin (n + 1)) (hij_le : i.1 ≤ j.1) :
    let φT : Module.End K (M × N) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let G : Module.End K (∀ t : Fin (n + 1), F.deg M t.1 ⊗[K] F.deg N (n - t.1)) :=
      (F.prodEquiv M N n).symm.toLinearMap.comp
        ((F.hom n φT - 1).comp (F.prodEquiv M N n).toLinearMap)
    (LinearMap.proj j).comp (G.comp (LinearMap.single K _ i)) = 0 := by
  intro φT G
  apply TensorProduct.ext'; intro u v
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, G, LinearEquiv.coe_coe,
    LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.symm_apply_apply,
    LinearMap.zero_apply]
  rw [F.offDiag_block_formula T n i u v, map_sum, Finset.sum_apply]
  by_cases hij : j = i
  · subst hij
    rw [Finset.sum_eq_single ⟨j.1, Nat.lt_succ_self j.1⟩]
    · simp only [LinearEquiv.symm_apply_apply, LinearMap.single_apply, Pi.single_eq_same,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul]
      rw [F.offDiag_coprod_top j.1 u]
      simp only [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.lift.tmul]
      have h1 : F.cast (by omega : j.1 - j.1 + (n - j.1) = n - j.1)
          (F.mul (j.1 - j.1) (n - j.1)
            (F.hom (j.1 - j.1) T
              ⟨1, by rw [Nat.sub_self]; exact F.one_mem_deg_zero M⟩) v) = v := by
        apply Subtype.ext
        rw [cast_coe, mul_coe, hom_coe, map_one, one_mul]
      rw [h1, sub_self]
    · intro k _ hk
      rw [LinearEquiv.symm_apply_apply]
      have hne : j ≠ (⟨k.1, by omega⟩ : Fin (n + 1)) := fun h ↦
        hk (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [LinearMap.single_apply, Pi.single_eq_of_ne hij, sub_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearEquiv.symm_apply_apply]
    have hne' : j ≠ (⟨k.1, by omega⟩ : Fin (n + 1)) := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; have := k.2; omega
    simp [Pi.single_eq_of_ne hne']

private lemma offDiag_left_comm (F : ExpAlgData K Alg)
    {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {a b c d : ℕ} (h : b + c = d) (DM : Module.End K M) (DN : Module.End K N) :
    let leftMap :
        (F.deg M a ⊗[K] F.deg N b) ⊗[K] F.deg N c →ₗ[K] F.deg M a ⊗[K] F.deg N d :=
      (LinearMap.lTensor (F.deg M a)
        ((F.cast h).toLinearMap.comp (TensorProduct.lift (F.mul b c)))).comp
        (TensorProduct.assoc K (F.deg M a) (F.deg N b) (F.deg N c)).toLinearMap
    ∀ x, leftMap (tensorDiff (tensorDiff (F.hom a (1 + DM) - 1) (F.hom b (1 + DN) - 1))
        (F.hom c (1 + DN) - 1) x) =
      tensorDiff (F.hom a (1 + DM) - 1) (F.hom d (1 + DN) - 1) (leftMap x) := by
  intro leftMap x
  have hcast_mul : ∀ (u₂ : F.deg N b) (v : F.deg N c),
      F.cast h (F.mul b c (F.hom b (1 + DN) u₂) (F.hom c (1 + DN) v)) =
        F.hom d (1 + DN) (F.cast h (F.mul b c u₂ v)) := fun u₂ v ↦ by
    apply Subtype.ext
    simp only [cast_coe, mul_coe, hom_coe, map_mul]
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    induction u using TensorProduct.inductionOn with
    | tmul u₁ u₂ =>
      simp only [leftMap, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel,
        LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
        map_sub, hcast_mul]
    | add a' b' ha hb => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha, hb]
  | add a' b' ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

private lemma offDiag_coprod_comm (F : ExpAlgData K Alg)
    {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (DM : Module.End K M) (m : ℕ) (k : Fin (m + 1)) (u : F.deg M m) :
    let diagM : M →ₗ[K] M × M := LinearMap.prod LinearMap.id LinearMap.id
    let eMM := F.prodEquiv M M m
    let coprod := (LinearMap.proj (R := K) k).comp (eMM.symm.toLinearMap.comp (F.hom m diagM))
    coprod ((F.hom m (1 + DM) - 1) u) =
      tensorDiff (F.hom k.1 (1 + DM) - 1) (F.hom (m - k.1) (1 + DM) - 1) (coprod u) := by
  intro diagM eMM coprod
  have hdiag_comm : diagM.comp (1 + DM) = (LinearMap.prodMap (1 + DM) (1 + DM)).comp diagM := by
    apply LinearMap.ext; intro x; ext <;> simp [diagM]
  have hnat : F.hom m diagM (F.hom m (1 + DM) u) =
      F.hom m (LinearMap.prodMap (1 + DM) (1 + DM)) (F.hom m diagM u) := by
    have h : (F.hom m diagM).comp (F.hom m (1 + DM)) =
        (F.hom m (LinearMap.prodMap (1 + DM) (1 + DM))).comp (F.hom m diagM) := by
      rw [← F.hom_comp, ← F.hom_comp, hdiag_comm]
    exact LinearMap.congr_fun h u
  have h1 := F.prodEquiv_diff DM DM m (eMM.symm (F.hom m diagM u))
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 : (1 + LinearMap.prodMap DM DM : Module.End K (M × M)) =
      LinearMap.prodMap (1 + DM) (1 + DM) := by
    apply LinearMap.ext; rintro ⟨_, _⟩; simp
  rw [h2] at h1
  have h3 : eMM.symm (F.hom m diagM ((F.hom m (1 + DM) - 1) u)) =
      LinearMap.piMap (fun t : Fin (m + 1) ↦
        tensorDiff (F.hom t.1 (1 + DM) - 1) (F.hom (m - t.1) (1 + DM) - 1))
        (eMM.symm (F.hom m diagM u)) := by
    apply eMM.injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      hnat, ← h1]
    simp
  exact congrFun h3 k

private lemma offDiag_sub_one_isNegligible (F : ExpAlgData K Alg)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hMap : F.SingleBlockMap p)
    {N : Type u} [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {a : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    {DN : Module.End K N} (hDN : DN ^ p = 0)
    {T : (Fin a → K) →ₗ[K] N} (hT : IsInRad p (shift K a) DN T) (n : ℕ) :
    let φT : Module.End K ((Fin a → K) × N) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    IsNegligible (F.hom n (1 + LinearMap.prodMap (shift K a) DN) - 1)
      (F.hom n (1 + LinearMap.prodMap (shift K a) DN) - 1)
      (F.hom n φT - 1) := by
  intro φT
  let DX : Module.End K (Fin a → K) := shift K a
  have hDX : DX ^ p = 0 := shift_pow_eq_zero_of_le K hap
  have hDX_t : ∀ i, (F.hom i (1 + DX) - 1) ^ p = 0 := F.one_add_sub_one_pow_prime p hDX
  have hDN_t : ∀ j, (F.hom j (1 + DN) - 1) ^ p = 0 := F.one_add_sub_one_pow_prime p hDN
  let diagX : (Fin a → K) →ₗ[K] (Fin a → K) × (Fin a → K) :=
    LinearMap.prod LinearMap.id LinearMap.id
  let DP := fun i : Fin (n + 1) ↦
    tensorDiff (F.hom i.1 (1 + DX) - 1) (F.hom (n - i.1) (1 + DN) - 1)
  let G : Module.End K (∀ i : Fin (n + 1),
      F.deg (Fin a → K) i.1 ⊗[K] F.deg N (n - i.1)) :=
    (F.prodEquiv (Fin a → K) N n).symm.toLinearMap.comp
      ((F.hom n φT - 1).comp (F.prodEquiv (Fin a → K) N n).toLinearMap)
  suffices hG : IsNegligible (LinearMap.piMap DP) (LinearMap.piMap DP) G by
    have hconj : F.hom n φT - 1 = (F.prodEquiv (Fin a → K) N n).conj G := by
      apply LinearMap.ext; intro v; simp [G, LinearEquiv.conj_apply]
    rw [hconj]
    exact isNegligible_conj (F.prodEquiv (Fin a → K) N n)
      (fun w ↦ (F.prodEquiv_diff DX DN n w).symm) hG
  refine isNegligible_pi_of_blocks fun i j ↦ ?_
  let eXX := F.prodEquiv (Fin a → K) (Fin a → K) i.1
  let coprod (k : Fin (i.1 + 1)) :
      F.deg (Fin a → K) i.1 →ₗ[K] F.deg (Fin a → K) k.1 ⊗[K] F.deg (Fin a → K) (i.1 - k.1) :=
    (LinearMap.proj k).comp (eXX.symm.toLinearMap.comp (F.hom i.1 diagX))
  have hcoprod_comm : ∀ (k : Fin (i.1 + 1)) (u : F.deg (Fin a → K) i.1),
      coprod k ((F.hom i.1 (1 + DX) - 1) u) =
        tensorDiff (F.hom k.1 (1 + DX) - 1) (F.hom (i.1 - k.1) (1 + DX) - 1) (coprod k u) :=
    fun k u ↦ F.offDiag_coprod_comm DX i.1 k u
  by_cases hji : j.1 < i.1
  · let kFin : Fin (i.1 + 1) := ⟨j.1, by omega⟩
    let blk : (F.deg (Fin a → K) i.1 ⊗[K] F.deg N (n - i.1)) →ₗ[K]
        (F.deg (Fin a → K) j.1 ⊗[K] F.deg N (n - j.1)) :=
      (LinearMap.lTensor (F.deg (Fin a → K) j.1)
        ((F.cast (by omega : i.1 - j.1 + (n - i.1) = n - j.1)).toLinearMap.comp
          (TensorProduct.lift (F.mul (i.1 - j.1) (n - i.1))))).comp
      ((TensorProduct.assoc K (F.deg (Fin a → K) j.1) (F.deg N (i.1 - j.1))
          (F.deg N (n - i.1))).toLinearMap.comp
        ((LinearMap.rTensor (F.deg N (n - i.1))
          (LinearMap.lTensor (F.deg (Fin a → K) j.1) (F.hom (i.1 - j.1) T))).comp
        (LinearMap.rTensor (F.deg N (n - i.1)) (coprod kFin))))
    have hblk_eq : (LinearMap.proj j).comp (G.comp (LinearMap.single K _ i)) = blk := by
      apply TensorProduct.ext'; intro u v
      have hne : j ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, G, LinearEquiv.coe_coe,
        LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.symm_apply_apply,
        LinearMap.single_apply, Pi.single_eq_of_ne hne, sub_zero]
      change (F.prodEquiv (Fin a → K) N n).symm
          (F.hom n φT (F.prodEquiv (Fin a → K) N n (LinearMap.single K _ i (u ⊗ₜ[K] v)))) j =
        blk (u ⊗ₜ[K] v)
      rw [F.offDiag_block_formula T n i u v, map_sum, Finset.sum_apply, Finset.sum_eq_single kFin]
      · simp [blk, kFin, coprod, eXX, diagX]
      · intro k _ hk
        rw [LinearEquiv.symm_apply_apply]
        have hne' : j ≠ (⟨k.1, by omega⟩ : Fin (n + 1)) := fun h ↦
          hk (Fin.ext (by have := congrArg Fin.val h; dsimp [kFin] at this ⊢; omega))
        simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hblk_eq]
    have hT_neg : IsNegligible (F.hom (i.1 - j.1) (1 + DX) - 1)
        (F.hom (i.1 - j.1) (1 + DN) - 1) (F.hom (i.1 - j.1) T) :=
      hMap ha1 hap hDN hT (by omega)
    have hmid_neg : IsNegligible
        (tensorDiff (tensorDiff (F.hom j.1 (1 + DX) - 1) (F.hom (i.1 - j.1) (1 + DX) - 1))
          (F.hom (n - i.1) (1 + DN) - 1))
        (tensorDiff (tensorDiff (F.hom j.1 (1 + DX) - 1) (F.hom (i.1 - j.1) (1 + DN) - 1))
          (F.hom (n - i.1) (1 + DN) - 1))
        (LinearMap.rTensor (F.deg N (n - i.1))
          (LinearMap.lTensor (F.deg (Fin a → K) j.1) (F.hom (i.1 - j.1) T))) :=
      isNegligible_tensor_right p (hDN_t (n - i.1))
        (isNegligible_tensor_left p (hDX_t j.1) hT_neg)
    have hright_comm : ∀ x, LinearMap.rTensor (F.deg N (n - i.1)) (coprod kFin) (DP i x) =
        tensorDiff (tensorDiff (F.hom j.1 (1 + DX) - 1) (F.hom (i.1 - j.1) (1 + DX) - 1))
          (F.hom (n - i.1) (1 + DN) - 1)
          (LinearMap.rTensor (F.deg N (n - i.1)) (coprod kFin) x) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul u v =>
        have hact : coprod kFin (F.hom i.1 (1 + DX) u) =
            TensorProduct.map (F.hom j.1 (1 + DX)) (F.hom (i.1 - j.1) (1 + DX))
              (coprod kFin u) := by
          have hc := hcoprod_comm kFin u
          simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, tensorDiff,
            add_sub_cancel] at hc
          exact sub_left_inj.mp hc
        simp only [DP, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel,
          LinearMap.rTensor_tmul, TensorProduct.map_tmul, map_sub, hact]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    let leftMap :
        (F.deg (Fin a → K) j.1 ⊗[K] F.deg N (i.1 - j.1)) ⊗[K] F.deg N (n - i.1) →ₗ[K]
          F.deg (Fin a → K) j.1 ⊗[K] F.deg N (n - j.1) :=
      (LinearMap.lTensor (F.deg (Fin a → K) j.1)
        ((F.cast (by omega : i.1 - j.1 + (n - i.1) = n - j.1)).toLinearMap.comp
          (TensorProduct.lift (F.mul (i.1 - j.1) (n - i.1))))).comp
        (TensorProduct.assoc K (F.deg (Fin a → K) j.1) (F.deg N (i.1 - j.1))
          (F.deg N (n - i.1))).toLinearMap
    have hleft_comm := F.offDiag_left_comm (a := j.1)
      (by omega : i.1 - j.1 + (n - i.1) = n - j.1) DX DN
    have hcomp1 : blk = leftMap.comp
        ((LinearMap.rTensor (F.deg N (n - i.1))
          (LinearMap.lTensor (F.deg (Fin a → K) j.1) (F.hom (i.1 - j.1) T))).comp
        (LinearMap.rTensor (F.deg N (n - i.1)) (coprod kFin))) := by
      simp [blk, leftMap, LinearMap.comp_assoc]
    rw [hcomp1]
    exact isNegligible_comp_left (isNegligible_comp_right hmid_neg hright_comm) hleft_comm
  · rw [F.offDiag_upper_block_zero T n i j (by omega)]
    exact isNegligible_zero _ _

private lemma mul_sub_one_isNegligible (F : ExpAlgData K Alg)
    {M : Type u} [AddCommGroup M] [Module K M] {D f g : Module.End K M} {n : ℕ}
    (hf : IsNegligible (F.hom n (1 + D) - 1) (F.hom n (1 + D) - 1) (F.hom n f - 1))
    (hg : IsNegligible (F.hom n (1 + D) - 1) (F.hom n (1 + D) - 1) (F.hom n g - 1)) :
    IsNegligible (F.hom n (1 + D) - 1) (F.hom n (1 + D) - 1) (F.hom n (f * g) - 1) := by
  have hsplit : F.hom n (f * g) - 1 = (F.hom n f).comp (F.hom n g - 1) + (F.hom n f - 1) := by
    apply LinearMap.ext; intro x; rw [F.hom_mul]; simp
  rw [hsplit]
  have hf_comm : ∀ x, F.hom n f ((F.hom n (1 + D) - 1) x) =
      (F.hom n (1 + D) - 1) (F.hom n f x) := fun x ↦ by
    have h := hf.1 x
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at h ⊢
    rw [← sub_eq_zero]
    calc F.hom n f (F.hom n (1 + D) x) - F.hom n f x -
          (F.hom n (1 + D) (F.hom n f x) - F.hom n f x)
        = F.hom n f (F.hom n (1 + D) x) - F.hom n (1 + D) x - (F.hom n f x - x) -
          (F.hom n (1 + D) (F.hom n f x) - F.hom n f x - (F.hom n (1 + D) x - x)) := by abel
      _ = 0 := sub_eq_zero.mpr h
  exact isNegligible_add (isNegligible_comp_left hg hf_comm) hf

private abbrev HeadBlock (K : Type u) [Field K] {k : ℕ} (a : Fin (k + 1) → ℕ) :=
  Fin (a 0) → K

private abbrev TailBlocks (K : Type u) [Field K] {k : ℕ} (a : Fin (k + 1) → ℕ) :=
  ∀ j : Fin k, Fin (a j.succ) → K

private lemma rightShear_sub_one_isNegligible (F : ExpAlgData K Alg)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hMap : F.SingleBlockMap p)
    {k : ℕ} (a : Fin (k + 1) → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ p)
    (U_R : TailBlocks K a →ₗ[K] HeadBlock K a)
    (hUR_rad : IsInRad p (LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ))
      (shift K (a 0)) U_R) (n : ℕ) :
    let DX : Module.End K (HeadBlock K a) := shift K (a 0)
    let DY : Module.End K (TailBlocks K a) := LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ)
    let D1XY : Module.End K (HeadBlock K a × TailBlocks K a) := 1 + LinearMap.prodMap DX DY
    let fR : Module.End K (HeadBlock K a × TailBlocks K a) :=
      { toFun := fun xy ↦ (xy.1 + U_R xy.2, xy.2)
        map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl
        map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl }
    IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1) (F.hom n fR - 1) := by
  intro DX DY D1XY fR
  have hDX_p : DX ^ p = 0 := shift_pow_eq_zero_of_le K (ha 0).2
  let mkR (U : TailBlocks K a →ₗ[K] HeadBlock K a) :
      Module.End K (HeadBlock K a × TailBlocks K a) :=
    { toFun := fun xy ↦ (xy.1 + U xy.2, xy.2)
      map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl }
  have hmkR_add : ∀ U₁ U₂, mkR (U₁ + U₂) = mkR U₁ * mkR U₂ := fun U₁ U₂ ↦ by
    apply LinearMap.ext; rintro ⟨x, y⟩; exact Prod.ext (by simp [mkR]; abel) rfl
  have hmkR_zero : mkR 0 = 1 := by
    apply LinearMap.ext; rintro ⟨x, y⟩; exact Prod.ext (by simp [mkR]) rfl
  have hUR_sum : U_R = ∑ t : Fin k,
      (U_R.comp (LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t)).comp
        (LinearMap.proj t) := by
    apply LinearMap.ext; intro y
    have hy : y = ∑ t : Fin k,
        LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t (y t) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hy, map_sum]
    rw [LinearMap.sum_apply]; rfl
  have hsingle_neg : ∀ t : Fin k,
      IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1)
        (F.hom n (mkR ((U_R.comp (LinearMap.single K _ t)).comp (LinearMap.proj t))) - 1) := by
    intro t
    let Y' := ∀ s : {s : Fin k // s ≠ t}, Fin (a s.1.succ) → K
    let DY' : Module.End K Y' := LinearMap.piMap fun s ↦ shift K (a s.1.succ)
    let eIso : (HeadBlock K a × TailBlocks K a) ≃ₗ[K]
        (Fin (a t.succ) → K) × (HeadBlock K a × Y') :=
      { toFun := fun ⟨x, y⟩ ↦ (y t, (x, fun s ↦ y s.1))
        invFun := fun ⟨yt, ⟨x, y'⟩⟩ ↦
          (x, fun j ↦ if h : j = t then h ▸ yt else y' ⟨j, h⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨x, y⟩ ↦ by
          refine Prod.ext rfl (funext fun j ↦ ?_)
          dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨yt, ⟨x, y'⟩⟩ ↦
          Prod.ext (by simp) (Prod.ext rfl (funext fun s ↦ by simp [s.2])) }
    have heIso_D : ∀ z, eIso (LinearMap.prodMap DX DY z) =
        LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY') (eIso z) := by
      rintro ⟨x, y⟩; rfl
    have hDY'_p : (LinearMap.prodMap DX DY') ^ p = 0 := by
      rw [prodMap_pow_eq, hDX_p]
      have h2 : DY' ^ p = 0 := by
        have hpow : ∀ m (v : Y') (s : {s : Fin k // s ≠ t}),
            (DY' ^ m) v s = (shift K (a s.1.succ) ^ m) (v s) := by
          intro m; induction m with
          | zero => intro v s; rfl
          | succ m ihm =>
            intro v s; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
              ← ihm]; rfl
        apply LinearMap.ext; intro v; funext s
        rw [hpow, shift_pow_eq_zero_of_le K (ha s.1.succ).2]; rfl
      rw [h2]; ext ⟨_, _⟩ <;> rfl
    let Tt : (Fin (a t.succ) → K) →ₗ[K] (HeadBlock K a × Y') :=
      (LinearMap.inl K (HeadBlock K a) Y').comp
        (U_R.comp (LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t))
    have hTt_rad : IsInRad p (shift K (a t.succ)) (LinearMap.prodMap DX DY') Tt :=
      isInRad_comp_left (fun _ ↦ Prod.ext rfl (by simp))
        (isInRad_comp_right (fun z ↦ by
          funext j; by_cases hj : j = t
          · subst hj; simp [LinearMap.piMap]
          · simp [LinearMap.piMap, Pi.single_eq_of_ne hj]) hUR_rad)
    let φt : Module.End K ((Fin (a t.succ) → K) × (HeadBlock K a × Y')) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + Tt xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let D_iso := 1 + LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY')
    have hneg_iso : IsNegligible (F.hom n D_iso - 1) (F.hom n D_iso - 1) (F.hom n φt - 1) :=
      F.offDiag_sub_one_isNegligible p hMap (ha t.succ).1 (ha t.succ).2 hDY'_p hTt_rad n
    have hconj_eq : F.hom n (mkR ((U_R.comp
          (LinearMap.single K (fun j : Fin k ↦ Fin (a j.succ) → K) t)).comp
        (LinearMap.proj t))) - 1 =
        (F.mapEquiv n eIso).symm.conj (F.hom n φt - 1) := by
      apply LinearMap.ext; intro w
      apply (F.mapEquiv n eIso).injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact F.mapEquiv_conj_sub_one eIso (fun ⟨x, y⟩ ↦
        Prod.ext rfl (Prod.ext (by simp [eIso, mkR, φt, Tt]) (by simp [eIso, mkR, φt, Tt]))) n w
    rw [hconj_eq]
    refine isNegligible_conj (F.mapEquiv n eIso).symm (fun w ↦ ?_) hneg_iso
    apply (F.mapEquiv n eIso).injective
    rw [LinearEquiv.apply_symm_apply,
      F.mapEquiv_conj_sub_one (f := D1XY)
        (g := 1 + LinearMap.prodMap (shift K (a t.succ)) (LinearMap.prodMap DX DY')) eIso
        (fun z ↦ by
          simp only [LinearMap.add_apply, Module.End.one_apply, map_add, heIso_D, D1XY]) n,
      LinearEquiv.apply_symm_apply]
  have hfold : ∀ s : Finset (Fin k),
      IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1)
        (F.hom n (mkR (∑ t ∈ s, (U_R.comp (LinearMap.single K _ t)).comp
          (LinearMap.proj t))) - 1) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, hmkR_zero, F.hom_one, sub_self]
      exact isNegligible_zero _ _
    | insert t s ht ihs =>
      rw [Finset.sum_insert ht, hmkR_add]
      exact F.mul_sub_one_isNegligible (hsingle_neg t) ihs
  have hfin := hfold Finset.univ
  rw [← hUR_sum] at hfin
  exact hfin

/-- **Core LDU Radical-Negligibility Theorem** for any graded exponential algebra functor `F`:
given `SingleBlockSubOne` and `SingleBlockMap`, for every direct sum of `C_p`-Jordan blocks
`∀ i : Fin k, Fin (a i) → K` (`1 ≤ a i ≤ p`) and every radical endomorphism `ρ`,
`F.hom n (1 + ρ) - 1` is trace-negligible for all `n : ℕ`. -/
theorem piMap_rad_sub_one_isNegligible (F : ExpAlgData K Alg)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hSub : F.SingleBlockSubOne p) (hMap : F.SingleBlockMap p) :
    ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i ∧ a i ≤ p) →
      ∀ (ρ : Module.End K (∀ i : Fin k, Fin (a i) → K)),
        IsInRad p (LinearMap.piMap fun i ↦ shift K (a i))
          (LinearMap.piMap fun i ↦ shift K (a i)) ρ →
        ∀ n : ℕ,
          IsNegligible
            (F.hom n (1 + LinearMap.piMap fun i ↦ shift K (a i)) - 1)
            (F.hom n (1 + LinearMap.piMap fun i ↦ shift K (a i)) - 1)
            (F.hom n (1 + ρ) - 1) := by
  intro k
  induction k with
  | zero =>
    intro a _ ρ _ n
    have _ : Subsingleton (∀ i : Fin 0, Fin (a i) → K) := inferInstance
    have h0 : 1 + ρ = (1 : Module.End K (∀ i : Fin 0, Fin (a i) → K)) := by
      apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
    rw [h0, F.hom_one, sub_self]
    exact isNegligible_zero _ _
  | succ k ih =>
    intro a ha ρ hρ n
    let DX : Module.End K (HeadBlock K a) := shift K (a 0)
    let DY : Module.End K (TailBlocks K a) := LinearMap.piMap fun j : Fin k ↦ shift K (a j.succ)
    let D := LinearMap.piMap fun i : Fin (k + 1) ↦ shift K (a i)
    have hDX_p : DX ^ p = 0 := shift_pow_eq_zero_of_le K (ha 0).2
    have hDY_p : DY ^ p = 0 := by
      have hpow : ∀ t (v : TailBlocks K a) (j : Fin k),
          (DY ^ t) v j = (shift K (a j.succ) ^ t) (v j) := by
        intro t; induction t with
        | zero => intro v j; rfl
        | succ t iht =>
          intro v j; rw [pow_succ', pow_succ', Module.End.mul_apply,
            Module.End.mul_apply, ← iht]; rfl
      apply LinearMap.ext; intro v; funext j
      rw [hpow, shift_pow_eq_zero_of_le K (ha j.succ).2]; rfl
    let eSplit : (∀ i : Fin (k + 1), Fin (a i) → K) ≃ₗ[K] (HeadBlock K a × TailBlocks K a) :=
      { toFun := fun v ↦ (v 0, fun j ↦ v j.succ)
        invFun := fun xy ↦ Fin.cons xy.1 xy.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heSplit_D : ∀ v, eSplit (D v) = LinearMap.prodMap DX DY (eSplit v) := fun _ ↦ rfl
    have heSplit_D_symm : ∀ z, eSplit.symm (LinearMap.prodMap DX DY z) = D (eSplit.symm z) :=
      fun z ↦ eSplit.injective (by rw [eSplit.apply_symm_apply, heSplit_D, eSplit.apply_symm_apply])
    let ρ' : Module.End K (HeadBlock K a × TailBlocks K a) := eSplit.conj ρ
    have hρ'_rad : IsInRad p (LinearMap.prodMap DX DY) (LinearMap.prodMap DX DY) ρ' :=
      isInRad_comp_right heSplit_D_symm (isInRad_comp_left heSplit_D hρ)
    let r₀₀ : Module.End K (HeadBlock K a) :=
      (LinearMap.fst K (HeadBlock K a) (TailBlocks K a)).comp
        (ρ'.comp (LinearMap.inl K (HeadBlock K a) (TailBlocks K a)))
    let B : TailBlocks K a →ₗ[K] HeadBlock K a :=
      (LinearMap.fst K (HeadBlock K a) (TailBlocks K a)).comp
        (ρ'.comp (LinearMap.inr K (HeadBlock K a) (TailBlocks K a)))
    let C : HeadBlock K a →ₗ[K] TailBlocks K a :=
      (LinearMap.snd K (HeadBlock K a) (TailBlocks K a)).comp
        (ρ'.comp (LinearMap.inl K (HeadBlock K a) (TailBlocks K a)))
    let r₁₁ : Module.End K (TailBlocks K a) :=
      (LinearMap.snd K (HeadBlock K a) (TailBlocks K a)).comp
        (ρ'.comp (LinearMap.inr K (HeadBlock K a) (TailBlocks K a)))
    have hr₀₀ : IsInRad p DX DX r₀₀ :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hB : IsInRad p DY DX B :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hC : IsInRad p DX DY C :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hr₁₁ : IsInRad p DY DY r₁₁ :=
      isInRad_comp_left (fun _ ↦ rfl) (isInRad_comp_right (fun _ ↦ by ext <;> simp) hρ'_rad)
    have hr₀₀_nilp : r₀₀ ^ (a 0) = 0 := (rad_jordanBlock_strictUpper p (ha 0).1 (ha 0).2 hr₀₀).2
    let A : Module.End K (HeadBlock K a) := 1 + r₀₀
    let Ainv : Module.End K (HeadBlock K a) := ∑ t ∈ Finset.range (a 0), (-r₀₀) ^ t
    have hA_inv_left : Ainv * A = 1 := by
      have hgeom := geom_sum_mul (-r₀₀) (a 0)
      have hneg_pow : (-r₀₀) ^ (a 0) = 0 := by rw [neg_pow, hr₀₀_nilp, mul_zero]
      rw [hneg_pow, zero_sub] at hgeom
      have h2 : Ainv * (1 + r₀₀) = -(Ainv * (-r₀₀ - 1)) := by rw [← mul_neg]; congr 1; abel
      rw [h2, hgeom, neg_neg]
    have hA_inv_right : A * Ainv = 1 := by
      have hgeom := mul_geom_sum (-r₀₀) (a 0)
      have hneg_pow : (-r₀₀) ^ (a 0) = 0 := by rw [neg_pow, hr₀₀_nilp, mul_zero]
      rw [hneg_pow, zero_sub] at hgeom
      have h2 : (1 + r₀₀) * Ainv = -((-r₀₀ - 1) * Ainv) := by rw [← neg_mul]; congr 1; abel
      rw [h2, hgeom, neg_neg]
    have hAinv_comm : ∀ x, Ainv (DX x) = DX (Ainv x) := fun x ↦ by
      have hpow_comm : ∀ t (v : HeadBlock K a),
          ((-r₀₀) ^ t) (DX v) = DX (((-r₀₀) ^ t) v) := fun t ↦ by
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro v; rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, iht]
          rcases hr₀₀ with ⟨hc, _⟩; simp [hc]
      simp only [Ainv, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ hpow_comm t x
    let T_L : HeadBlock K a →ₗ[K] TailBlocks K a := C.comp Ainv
    let U_R : TailBlocks K a →ₗ[K] HeadBlock K a := Ainv.comp B
    let S_rad : Module.End K (TailBlocks K a) := r₁₁ - C.comp U_R
    have hTL_rad : IsInRad p DX DY T_L := isInRad_comp_right hAinv_comm hC
    have hUR_rad : IsInRad p DY DX U_R := isInRad_comp_left hAinv_comm hB
    have hS_rad : IsInRad p DY DY S_rad := isInRad_sub hr₁₁ (isInRad_comp_left hC.1 hUR_rad)
    let fL : Module.End K (HeadBlock K a × TailBlocks K a) :=
      { toFun := fun xy ↦ (xy.1, xy.2 + T_L xy.1)
        map_add' := fun _ _ ↦ Prod.ext rfl (by simp [map_add]; abel)
        map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [map_smul]) }
    let fM : Module.End K (HeadBlock K a × TailBlocks K a) := LinearMap.prodMap A 1
    let fS : Module.End K (HeadBlock K a × TailBlocks K a) := LinearMap.prodMap 1 (1 + S_rad)
    let fR : Module.End K (HeadBlock K a × TailBlocks K a) :=
      { toFun := fun xy ↦ (xy.1 + U_R xy.2, xy.2)
        map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]; abel) rfl
        map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) rfl }
    have hLDU : (1 + ρ') = fL * (fM * (fS * fR)) := by
      apply LinearMap.ext; rintro ⟨x, y⟩
      have hρxy : ρ' (x, y) = (r₀₀ x + B y, C x + r₁₁ y) := by
        have hdecomp : (x, y) = LinearMap.inl K (HeadBlock K a) (TailBlocks K a) x +
            LinearMap.inr K (HeadBlock K a) (TailBlocks K a) y :=
          Prod.ext (by simp) (by simp)
        conv_lhs => rw [hdecomp, map_add]
        exact Prod.ext rfl rfl
      have hA_Ainv : ∀ u : HeadBlock K a, A (Ainv u) = u := fun u ↦ by
        rw [← Module.End.mul_apply, hA_inv_right, Module.End.one_apply]
      have hAinv_A : ∀ u : HeadBlock K a, Ainv (A u) = u := fun u ↦ by
        rw [← Module.End.mul_apply, hA_inv_left, Module.End.one_apply]
      refine Prod.ext ?_ ?_
      · simp only [LinearMap.add_apply, Module.End.one_apply, hρxy, Prod.fst_add,
          Module.End.mul_apply, fL, fM, fS, fR, LinearMap.prodMap_apply, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, U_R, LinearMap.comp_apply, hA_Ainv, A]
        abel
      · simp only [LinearMap.add_apply, Module.End.one_apply, hρxy, Prod.snd_add,
          Module.End.mul_apply, fL, fM, fS, fR, LinearMap.prodMap_apply, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, T_L, U_R, S_rad, LinearMap.sub_apply, LinearMap.comp_apply,
          hA_Ainv, hAinv_A]
        abel
    let D1XY : Module.End K (HeadBlock K a × TailBlocks K a) := 1 + LinearMap.prodMap DX DY
    have hNeg_L : IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1) (F.hom n fL - 1) :=
      F.offDiag_sub_one_isNegligible p hMap (ha 0).1 (ha 0).2 hDY_p hTL_rad n
    have hNeg_M : IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1) (F.hom n fM - 1) :=
      F.prodMap_sub_one_isNegligible p hDX_p hDY_p
        (fun i ↦ hSub (a 0) (ha 0).1 (ha 0).2 r₀₀ hr₀₀ i)
        (fun j ↦ by rw [F.hom_one, sub_self]; exact isNegligible_zero _ _) n
    have hNeg_S : IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1) (F.hom n fS - 1) :=
      F.prodMap_sub_one_isNegligible p hDX_p hDY_p
        (fun i ↦ by rw [F.hom_one, sub_self]; exact isNegligible_zero _ _)
        (fun j ↦ ih (fun t ↦ a t.succ) (fun t ↦ ha t.succ) S_rad hS_rad j) n
    have hNeg_R : IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1) (F.hom n fR - 1) :=
      F.rightShear_sub_one_isNegligible p hMap a ha U_R hUR_rad n
    have hNeg_prod : IsNegligible (F.hom n D1XY - 1) (F.hom n D1XY - 1)
        (F.hom n (1 + ρ') - 1) := by
      rw [hLDU]
      exact F.mul_sub_one_isNegligible hNeg_L
        (F.mul_sub_one_isNegligible hNeg_M (F.mul_sub_one_isNegligible hNeg_S hNeg_R))
    have hconj_eq : F.hom n (1 + ρ) - 1 =
        (F.mapEquiv n eSplit).symm.conj (F.hom n (1 + ρ') - 1) := by
      apply LinearMap.ext; intro w
      apply (F.mapEquiv n eSplit).injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact F.mapEquiv_conj_sub_one eSplit (fun v ↦ by
        simp only [LinearMap.add_apply, Module.End.one_apply, map_add, ρ', LinearEquiv.conj_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]) n w
    rw [hconj_eq]
    refine isNegligible_conj (F.mapEquiv n eSplit).symm (fun w ↦ ?_) hNeg_prod
    apply (F.mapEquiv n eSplit).injective
    rw [LinearEquiv.apply_symm_apply,
      F.mapEquiv_conj_sub_one (f := 1 + D) (g := D1XY) eSplit (fun v ↦ by
        simp only [LinearMap.add_apply, Module.End.one_apply, map_add, heSplit_D, D1XY]) n,
      LinearEquiv.apply_symm_apply]

/-- `HasLayerParity` for `F.hom n` on a direct sum `M × N` sharing a common slope `σ`. -/
lemma hasLayerParity_prodMap (F : ExpAlgData K Alg)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {M N : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN)
    (hxM : IsUnipotent xM) (hxN : IsUnipotent xN)
    (σ : ZMod 2) (n : ℕ)
    (hFM : ∀ a ≤ n, HasLayerParity p (F.hom a (1 + DM) - 1) (F.hom a xM)
      (F.commute_diff hM a) ((a : ZMod 2) * σ + 1))
    (hFN : ∀ b ≤ n, HasLayerParity p (F.hom b (1 + DN) - 1) (F.hom b xN)
      (F.commute_diff hN b) ((b : ZMod 2) * σ + 1)) :
    HasLayerParity p (F.hom n (1 + LinearMap.prodMap DM DN) - 1)
      (F.hom n (LinearMap.prodMap xM xN))
      (F.commute_diff (commute_prodMap hM hN) n) ((n : ZMod 2) * σ + 1) := by
  exact hasLayerParity_expProd p hp_odd σ n
    (fun a _ ↦ F.one_add_sub_one_pow_prime p hDM a)
    (fun b _ ↦ F.one_add_sub_one_pow_prime p hDN b)
    (fun a ↦ F.commute_diff hM a) (fun b ↦ F.commute_diff hN b)
    (F.commute_diff (commute_prodMap hM hN) n)
    (fun a _ ↦ F.isUnipotent_hom p hxM a) (fun b _ ↦ F.isUnipotent_hom p hxN b)
    (F.prodEquiv M N n)
    (fun z ↦ (F.prodEquiv_diff DM DN n z).symm)
    (fun z ↦ (F.prodEquiv_naturality xM xN n z).symm)
    hFM hFN

/-- `HasLayerParity` for `F.hom n` transfers across a `(D, x)`-equivariant equivalence. -/
lemma hasLayerParity_conj_hom (F : ExpAlgData K Alg)
    {p : ℕ} {M N : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (e : M ≃ₗ[K] N)
    (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v))
    (n : ℕ) {ε : ZMod 2}
    (h : HasLayerParity p (F.hom n (1 + DN) - 1) (F.hom n xN) (F.commute_diff hN n) ε) :
    HasLayerParity p (F.hom n (1 + DM) - 1) (F.hom n xM) (F.commute_diff hM n) ε := by
  exact hasLayerParity_conj (F.commute_diff hM n) (F.commute_diff hN n) (F.mapEquiv n e)
    (F.mapEquiv_conj_sub_one e (fun v ↦ by simp [heD]) n)
    (F.mapEquiv_conj e hex n) h

/-- `c = 1` layer parity for `F.hom a` on `J_w ⊠ J_1^P` from `HasParity` on `F.hom a (J_w)`. -/
lemma hasLayerParity_tensor_one (F : ExpAlgData K Alg) (p : ℕ) (w a : ℕ)
    (hP : HasParity p (F.hom a (jordanBlock K w)) ((a * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity p
      (F.hom a (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1)
      (F.hom a (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w)))
      (F.commute_diff (commute_tensor_jordanBlock w 1) a)
      ((a : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  let e1 : ((Fin w → K) ⊗[K] (Fin 1 → K)) ≃ₗ[K] (Fin w → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.funUnique (Fin 1) K K)).trans
      (TensorProduct.rid K (Fin w → K))
  have hs1 : shift K 1 = 0 := by apply LinearMap.ext; intro u; funext i; fin_cases i; rfl
  have hex : ∀ z, e1 (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w) z) =
      jordanBlock K w (e1 z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [e1, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  have heD : ∀ z, F.mapEquiv a e1
      ((F.hom a (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1) z) = 0 := fun z ↦ by
    have h1 : (1 + LinearMap.lTensor (Fin w → K) (shift K 1) :
        Module.End K ((Fin w → K) ⊗[K] (Fin 1 → K))) = 1 := by
      rw [hs1, LinearMap.lTensor_zero, add_zero]
    rw [h1, F.hom_one, sub_self, LinearMap.zero_apply, map_zero]
  by_cases hw : w = 0
  · subst hw
    by_cases ha : a = 0
    · subst ha
      have hpar_eq : ((0 * (0 - 1) + 1 : ℕ) : ZMod 2) =
          ((0 : ℕ) : ZMod 2) * ((0 + 1 : ℕ) : ZMod 2) + 1 := by simp
      rw [← hpar_eq]
      exact hasLayerParity_of_zero_equiv (F.commute_diff (commute_tensor_jordanBlock 0 1) 0)
        (F.mapEquiv 0 e1) heD (F.mapEquiv_conj e1 hex 0) hP
    · have hsub0 : Subsingleton (F.deg (Fin 0 → K) a) := by
        refine ⟨fun x y ↦ Subtype.ext ?_⟩
        have hid0 : (LinearMap.id : (Fin 0 → K) →ₗ[K] (Fin 0 → K)) = 0 := by
          apply LinearMap.ext; intro v; exact Subsingleton.elim _ _
        have hx : x.1 = 0 := by
          have h1 : F.algMap (LinearMap.id : (Fin 0 → K) →ₗ[K] (Fin 0 → K)) x.1 = x.1 := by
            rw [F.algMap_id]; rfl
          rw [← h1, hid0]; exact F.algMap_zero_of_pos x.2 (by omega)
        have hy : y.1 = 0 := by
          have h1 : F.algMap (LinearMap.id : (Fin 0 → K) →ₗ[K] (Fin 0 → K)) y.1 = y.1 := by
            rw [F.algMap_id]; rfl
          rw [← h1, hid0]; exact F.algMap_zero_of_pos y.2 (by omega)
        rw [hx, hy]
      have : Subsingleton (F.deg ((Fin 0 → K) ⊗[K] (Fin 1 → K)) a) :=
        (F.mapEquiv a e1).injective.subsingleton
      exact hasLayerParity_of_subsingleton _ _ _ _ _
  · have hpar_eq : ((a * (w - 1) + 1 : ℕ) : ZMod 2) =
        (a : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_add, Nat.cast_one]
      have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
      simp only [sub_eq_add_neg, hneg]
    rw [← hpar_eq]
    exact hasLayerParity_of_zero_equiv (F.commute_diff (commute_tensor_jordanBlock w 1) a)
      (F.mapEquiv a e1) heD (F.mapEquiv_conj e1 hex a) hP

end ExpAlgData

/-! ### 5. Universe-Polymorphic Theorem A, Corollary B, and Layer-Split Parity Bridge -/

section UniversePolymorphicSplitting

variable {K : Type u} [Field K]
variable {Alg : ∀ (M : Type u) [AddCommGroup M] [Module K M], Type u}
variable [∀ (M : Type u) [AddCommGroup M] [Module K M], Ring (Alg M)]
variable [∀ (M : Type u) [AddCommGroup M] [Module K M], Algebra K (Alg M)]

/-- **Universe-Polymorphic Theorem A**: lifts `F.piMap_rad_sub_one_isNegligible` to ANY
finite-dimensional `M : Type*` (in an arbitrary universe) equipped with a degree-`n` functorial
space `objM` and operator action `mapM` conjugate to `F.deg (∀ i, Fin (a i) → K) n`. -/
theorem theoremA_of_expAlg (F : ExpAlgData K Alg)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hSub : F.SingleBlockSubOne p) (hMap : F.SingleBlockMap p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {objM : Type*} [AddCommGroup objM] [Module K objM] [FiniteDimensional K objM]
    (mapM : Module.End K M → Module.End K objM)
    {D ρ : Module.End K M} (hD : D ^ p = 0) (hρ : IsInRad p D D ρ) (n : ℕ)
    (hDn_p : (mapM (1 + D) - 1) ^ p = 0)
    (heF : ∀ (k : ℕ) (a : Fin k → ℕ) (e : M ≃ₗ[K] (∀ i : Fin k, Fin (a i) → K)),
      ∃ eF : objM ≃ₗ[K] F.deg (∀ i : Fin k, Fin (a i) → K) n,
        ∀ (f : Module.End K M) (w : objM), eF (mapM f w) = F.hom n (e.conj f) (eF w)) :
    let Dn := mapM (1 + D) - 1
    IsNegligible Dn Dn (mapM (1 + ρ) - 1) ∧
    ∀ (hcomm : Commute Dn (mapM (1 + ρ))) (c : ℕ), 1 ≤ c → c ≤ p - 1 →
      bottomLayerMap Dn (mapM (1 + ρ)) hcomm c = 1 := by
  have hM_unip : IsUnipotent (1 + D) := ⟨p, by simpa using hD⟩
  obtain ⟨k, a, eJ, ha_pos, heJ, ha_card⟩ := exists_piMap_jordanBlock hM_unip
  have hD' : ((1 + D) - 1) ^ p = 0 := by simpa using hD
  have ha_le : ∀ i, a i ≤ p := fun i ↦ by
    by_contra hgt
    have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hD' (by omega : p < a i)
    rw [ha_card (a i) (ha_pos i)] at h0
    have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦ a j = a i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    omega
  let DJ : Module.End K (∀ i : Fin k, Fin (a i) → K) := LinearMap.piMap fun i ↦ shift K (a i)
  have heJ_D : ∀ v, eJ (D v) = DJ (eJ v) := fun v ↦ by
    have h := heJ v
    have h1 : (LinearMap.piMap fun i ↦ jordanBlock K (a i)) = 1 + DJ := by
      apply LinearMap.ext; intro w; funext i; simp [DJ, jordanBlock]
    rw [h1] at h
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h
    exact add_left_cancel h
  have heJ_D_symm : ∀ w, eJ.symm (DJ w) = D (eJ.symm w) := fun w ↦
    eJ.injective (by rw [eJ.apply_symm_apply, heJ_D, eJ.apply_symm_apply])
  let ρJ : Module.End K (∀ i : Fin k, Fin (a i) → K) := eJ.conj ρ
  have hρJ : IsInRad p DJ DJ ρJ :=
    isInRad_comp_right heJ_D_symm (isInRad_comp_left heJ_D hρ)
  have hnegJ := F.piMap_rad_sub_one_isNegligible p hSub hMap k a (fun i ↦ ⟨ha_pos i, ha_le i⟩)
    ρJ hρJ n
  obtain ⟨eF, heF_map⟩ := heF k a eJ
  have heJ_conj_1D : eJ.conj (1 + D) = 1 + DJ := by
    apply LinearMap.ext; intro w
    simp [LinearEquiv.conj_apply, heJ_D]
  have heJ_conj_1ρ : eJ.conj (1 + ρ) = 1 + ρJ := by
    apply LinearMap.ext; intro w
    simp [ρJ, LinearEquiv.conj_apply]
  have hneg : IsNegligible (mapM (1 + D) - 1) (mapM (1 + D) - 1) (mapM (1 + ρ) - 1) := by
    have hconj_eq : mapM (1 + ρ) - 1 = eF.symm.conj (F.hom n (1 + ρJ) - 1) := by
      apply LinearMap.ext; intro w
      apply eF.injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub]
      rw [heF_map (1 + ρ) w, heJ_conj_1ρ]; rfl
    rw [hconj_eq]
    refine isNegligible_conj eF.symm (fun w ↦ ?_) hnegJ
    apply eF.injective
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearEquiv.apply_symm_apply]
    rw [heF_map (1 + D) (eF.symm w), heJ_conj_1D, LinearEquiv.apply_symm_apply]
  refine ⟨hneg, fun hcomm c hc1 hcp ↦ ?_⟩
  have hzero := (isNegligible_iff_bottomLayerHom_zero p hDn_p hDn_p hneg.1).mp hneg c hc1 hcp
  apply LinearMap.ext; intro z
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
  have hz := LinearMap.congr_fun hzero (Submodule.Quotient.mk ⟨v, hv⟩)
  simp only [bottomLayerHom_mkQ, LinearMap.zero_apply, LinearMap.sub_apply, Module.End.one_apply,
    Submodule.Quotient.mk_eq_zero] at hz
  rw [bottomLayerMap_mkQ, Module.End.one_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact hz

/-- **Universe-Polymorphic Corollary B (Layer Splitting)**: derives layer splitting for any
functorial endomorphism action `mapM` / `mapSplit` from Theorem A on `PSplitSpace p D`. -/
theorem corollaryB_of_theoremA (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnit x)
    {objM objS : Type*} [AddCommGroup objM] [Module K objM] [FiniteDimensional K objM]
    [AddCommGroup objS] [Module K objS] [FiniteDimensional K objS]
    (mapM : Module.End K M → Module.End K objM)
    (mapS : Module.End K (PSplitSpace p D) → Module.End K objS)
    (hmapS_mul : ∀ f g, mapS (f * g) = mapS f * mapS g)
    (hcommM : Commute (mapM (1 + D) - 1) (mapM x))
    (hcommS : ∀ {y : Module.End K (PSplitSpace p D)}, Commute (pSplitDiff p D) y →
      Commute (mapS (1 + pSplitDiff p D) - 1) (mapS y))
    (hThmA : ∀ {ρ : Module.End K (PSplitSpace p D)},
      IsInRad p (pSplitDiff p D) (pSplitDiff p D) ρ →
      ∀ (hcomm : Commute (mapS (1 + pSplitDiff p D) - 1) (mapS (1 + ρ))) (c : ℕ),
        1 ≤ c → c ≤ p - 1 →
        bottomLayerMap (mapS (1 + pSplitDiff p D) - 1) (mapS (1 + ρ)) hcomm c = 1)
    (heF : ∀ φ : M ≃ₗ[K] PSplitSpace p D,
      ∃ eF : objM ≃ₗ[K] objS,
        ∀ (f : Module.End K M) (w : objM), eF (mapM f w) = mapS (φ.conj f) (eF w))
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    ∃ e : BottomLayer (mapM (1 + D) - 1) c' ≃ₗ[K]
        BottomLayer (mapS (1 + pSplitDiff p D) - 1) c',
      ∀ v, e (bottomLayerMap (mapM (1 + D) - 1) (mapM x) hcommM c' v) =
        bottomLayerMap (mapS (1 + pSplitDiff p D) - 1) (mapS (pSplitOp p D x hDx))
          (hcommS (commute_pSplitDiff_pSplitOp p D x hDx)) c' (e v) := by
  refine (exists_pSplit_equiv p hD).elim fun φ h ↦ h.elim fun hφ hsplit ↦ ?_
  rcases hx with ⟨ux, hux⟩
  let xInv : Module.End K M := (ux⁻¹ : (Module.End K M)ˣ)
  have hx_inv_l : xInv * x = 1 := by simp [xInv, ← hux]
  have hx_inv_r : x * xInv = 1 := by simp [xInv, ← hux]
  have hDxInv : Commute D xInv := by
    have h := congrArg (fun f ↦ xInv * f * xInv) hDx.eq
    simp only [mul_assoc] at h
    rw [hx_inv_r, mul_one, ← mul_assoc, hx_inv_l, one_mul] at h
    exact h.symm
  let x0 := pSplitOp p D x hDx
  let x0Inv := pSplitOp p D xInv hDxInv
  have hx0_inv_l : x0Inv * x0 = 1 := by
    apply LinearMap.ext; intro v; funext c
    change LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D xInv hDxInv (c.1 + 1))
        (LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1)) (v c)) = v c
    have hcomp : (bottomLayerMap D xInv hDxInv (c.1 + 1)).comp (bottomLayerMap D x hDx (c.1 + 1)) =
        1 := by
      apply LinearMap.ext; intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨w, hw⟩, rfl⟩
      rw [LinearMap.comp_apply, bottomLayerMap_mkQ, bottomLayerMap_mkQ, Module.End.one_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by
        change (xInv * x) w = w; rw [hx_inv_l]; rfl))
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, Module.End.one_eq_id,
      LinearMap.rTensor_id, LinearMap.id_apply]
  have hx0_inv_r : x0 * x0Inv = 1 := by
    apply LinearMap.ext; intro v; funext c
    change LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1))
        (LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D xInv hDxInv (c.1 + 1)) (v c)) =
      v c
    have hcomp : (bottomLayerMap D x hDx (c.1 + 1)).comp (bottomLayerMap D xInv hDxInv (c.1 + 1)) =
        1 := by
      apply LinearMap.ext; intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨w, hw⟩, rfl⟩
      rw [LinearMap.comp_apply, bottomLayerMap_mkQ, bottomLayerMap_mkQ, Module.End.one_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by
        change (x * xInv) w = w; rw [hx_inv_r]; rfl))
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, Module.End.one_eq_id,
      LinearMap.rTensor_id, LinearMap.id_apply]
  have hφ_symm : ∀ w, φ.symm (pSplitDiff p D w) = D (φ.symm w) := fun w ↦
    φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  let D0 := pSplitDiff p D
  let x' := φ.conj x
  have hDx' : Commute D0 x' := by
    apply LinearMap.ext; intro w
    have h := LinearMap.congr_fun hDx.eq (φ.symm w)
    simp only [Module.End.mul_apply, x', LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at h ⊢
    rw [hφ_symm, ← h, hφ]
  have hDx0 : Commute D0 x0 := commute_pSplitDiff_pSplitOp p D x hDx
  have hDx0Inv : Commute D0 x0Inv := by
    have h := congrArg (fun f ↦ x0Inv * f * x0Inv) hDx0.eq
    simp only [mul_assoc] at h
    rw [hx0_inv_r, mul_one, ← mul_assoc, hx0_inv_l, one_mul] at h
    exact h.symm
  have hdiff_rad : IsInRad p D0 D0 (x' - x0) :=
    ⟨fun w ↦ by
        have h1 : x' (D0 w) = D0 (x' w) := (LinearMap.congr_fun hDx'.eq w).symm
        have h2 : x0 (D0 w) = D0 (x0 w) := (LinearMap.congr_fun hDx0.eq w).symm
        simp [h1, h2],
      fun c hc1' hcp' ↦ hsplit x hDx c hc1' hcp'⟩
  let ρ : Module.End K (PSplitSpace p D) := x0Inv * x' - 1
  have hρ_eq : ρ = x0Inv.comp (x' - x0) := by
    change x0Inv * x' - 1 = x0Inv * (x' - x0); rw [mul_sub, hx0_inv_l]
  have hρ_rad : IsInRad p D0 D0 ρ := by
    rw [hρ_eq]
    exact isInRad_comp_left (fun w ↦ (LinearMap.congr_fun hDx0Inv.eq w).symm) hdiff_rad
  have hx'_eq : x' = x0 * (1 + ρ) := by
    dsimp [ρ]; rw [add_sub_cancel, ← mul_assoc, hx0_inv_r, one_mul]
  have hDρ : Commute D0 (1 + ρ) := Commute.add_right (Commute.one_right D0) (by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro w; exact (hρ_rad.1 w).symm)
  have hA := hThmA hρ_rad (hcommS hDρ) c' hc1 hcp
  have hlayer_eq :
      bottomLayerMap (mapS (1 + D0) - 1) (mapS x') (hcommS hDx') c' =
      bottomLayerMap (mapS (1 + D0) - 1) (mapS x0) (hcommS hDx0) c' := by
    have hmul : mapS x' = (mapS x0).comp (mapS (1 + ρ)) := by
      rw [hx'_eq, hmapS_mul]; rfl
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
    have hstep := LinearMap.congr_fun hA (Submodule.Quotient.mk ⟨u, hu⟩)
    rw [bottomLayerMap_mkQ, Module.End.one_apply] at hstep
    have h2 := congrArg (bottomLayerMap (mapS (1 + D0) - 1) (mapS x0) (hcommS hDx0) c') hstep
    rw [bottomLayerMap_mkQ, bottomLayerMap_mkQ] at h2
    rw [bottomLayerMap_mkQ, bottomLayerMap_mkQ, ← h2]
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun hmul u
  obtain ⟨eF, heF_map⟩ := heF φ
  have hφ_1D : φ.conj (1 + D) = 1 + D0 := by
    apply LinearMap.ext; intro w
    simp [LinearEquiv.conj_apply, hφ, D0]
  have heF_D : ∀ w, eF ((mapM (1 + D) - 1) w) = (mapS (1 + D0) - 1) (eF w) := fun w ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, heF_map (1 + D) w, hφ_1D]
  have heF_x : ∀ w, eF (mapM x w) = mapS x' (eF w) := fun w ↦ heF_map x w
  refine ⟨bottomLayerEquiv _ _ eF heF_D c', fun v ↦ ?_⟩
  rw [bottomLayerEquiv_map hcommM (hcommS hDx') eF heF_D heF_x c' v, hlayer_eq]

/-- **Generic Layer-Split Parity Bridge** for any `F : ExpAlgData K Alg` given its single-block
radical lemmas (`hSub`, `hMap`). -/
theorem ExpAlgData.hasParity_jordanBlock_of_layerSplit_of_singleBlock (F : ExpAlgData K Alg)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (hSub : F.SingleBlockSubOne p) (hMap : F.SingleBlockMap p)
    {i k r n : ℕ} (hi : 1 ≤ i) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrs : r ≤ p ^ i)
    (hLeft : ∀ a ≤ n, HasLayerParity p
      (F.hom a (1 + LinearMap.lTensor (Fin (p ^ i - r) → K) (shift K k)) - 1)
      (F.hom a (LinearMap.rTensor (Fin k → K) (jordanBlock K (p ^ i - r))))
      (F.commute_diff (commute_tensor_jordanBlock (p ^ i - r) k) a)
      ((a : ZMod 2) * (((p ^ i - r) + k : ℕ) : ZMod 2) + 1))
    (hRight : ∀ b ≤ n, HasLayerParity p
      (F.hom b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
      (F.hom b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)))
      (F.commute_diff (commute_tensor_jordanBlock r (k + 1)) b)
      ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1)) :
    HasParity p (F.hom n (jordanBlock K (k * p ^ i + r)))
      ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hp_zmod : (p : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hp_odd; rw [ht]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hs_pos : 0 < p ^ i := pow_pos hp.pos i
  have hs_zmod : ((p ^ i : ℕ) : ZMod 2) = 1 := by rw [Nat.cast_pow, hp_zmod, one_pow]
  have hm_pos : 1 ≤ k * p ^ i + r := by
    have : 1 * p ^ i ≤ k * p ^ i := Nat.mul_le_mul_right (p ^ i) hk1
    omega
  have hm_le : k * p ^ i + r ≤ p * p ^ i := by
    have : (k + 1) * p ^ i ≤ p * p ^ i := Nat.mul_le_mul_right (p ^ i) (by omega)
    rw [add_mul, one_mul] at this; omega
  let u := jordanBlock K (k * p ^ i + r)
  have hu_pow : (u - 1) ^ (p * p ^ i) = 0 := jordanBlock_sub_one_pow_eq_zero hm_le
  have hps_eq : p * p ^ i = p ^ (i + 1) := by rw [pow_succ']
  have hF_pow : (F.hom n u - 1) ^ (p * p ^ i) = 0 := by
    have hu1 : u ^ (p ^ (i + 1)) = 1 := by
      have h := sub_one_pow_prime_pow p u (i + 1)
      rw [← hps_eq, hu_pow, hps_eq] at h
      exact sub_eq_zero.mp h.symm
    rw [hps_eq, sub_one_pow_prime_pow p _ (i + 1), ← F.hom_pow, hu1, F.hom_one, sub_self]
  have hD_p : (u ^ (p ^ i) - 1) ^ p = 0 := by
    have h1 := sub_one_pow_prime_pow p u i
    rw [← h1, ← pow_mul, mul_comm (p ^ i) p]
    exact hu_pow
  have hu_unit : IsUnit u := isUnit_of_isUnipotent ⟨p * p ^ i, hu_pow⟩
  obtain ⟨eAll, heAll_D, heAll_x⟩ := pSplit_jordanBlock_equiv (K := K) p hk1 hkp hrs
  let σ : ZMod 2 := ((k * p ^ i + r - 1 : ℕ) : ZMod 2)
  have hσ_left : (((p ^ i - r) + k : ℕ) : ZMod 2) = σ := by
    dsimp only [σ]
    rw [Nat.cast_add, Nat.cast_sub hrs, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul,
      hs_zmod, mul_one, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
    simp only [sub_eq_add_neg, hneg]; ring
  have hσ_right : ((r + (k + 1) : ℕ) : ZMod 2) = σ := by
    dsimp only [σ]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul,
      hs_zmod, mul_one, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
    simp only [sub_eq_add_neg, hneg]; ring
  have hprod := F.hasLayerParity_prodMap p hp_odd
    (lTensor_shift_pow_prime p (p ^ i - r) k (by omega))
    (lTensor_shift_pow_prime p r (k + 1) (by omega))
    (commute_tensor_jordanBlock (p ^ i - r) k) (commute_tensor_jordanBlock r (k + 1))
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock K (p ^ i - r)) (isUnipotent_one (K := K)))
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock K r) (isUnipotent_one (K := K)))
    σ n
    (fun a ha ↦ by rw [← hσ_left]; exact hLeft a ha)
    (fun b hb ↦ by rw [← hσ_right]; exact hRight b hb)
  have hsplit := F.hasLayerParity_conj_hom (commute_pSplitDiff_pSplitOp p _ _ _)
    (commute_prodMap (commute_tensor_jordanBlock (p ^ i - r) k)
      (commute_tensor_jordanBlock r (k + 1)))
    eAll heAll_D heAll_x n hprod
  have hcast_eq : ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) = (n : ZMod 2) * σ + 1 := by
    dsimp only [σ]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [hcast_eq, layer_parity_criterion p hp2 hi hF_pow]
  intro c' hc1 hc'p d hd hne
  have hpow_eq : F.hom n u ^ (p ^ i) - 1 = F.hom n (1 + (u ^ (p ^ i) - 1)) - 1 := by
    rw [add_sub_cancel, F.hom_pow]
  have hcongr : ∀ {D₁ D₂ : Module.End K (F.deg (Fin (k * p ^ i + r) → K) n)}
      (hD : D₁ = D₂) (h₁ : Commute D₁ (F.hom n u)) (h₂ : Commute D₂ (F.hom n u)),
      blockCount (bottomLayerMap D₁ (F.hom n u) h₁ c') d =
        blockCount (bottomLayerMap D₂ (F.hom n u) h₂ c') d := by
    rintro D₁ _ rfl _ _; rfl
  have hcorB := corollaryB_of_theoremA p hD_p (commute_pow_sub_one u (p ^ i)) hu_unit
    (F.hom n) (F.hom n) (F.hom_mul n)
    (F.commute_diff (commute_pow_sub_one u (p ^ i)) n)
    (fun hy ↦ F.commute_diff hy n)
    (fun {ρ} hρ ↦ (theoremA_of_expAlg F p hSub hMap (F.hom n) (pSplitDiff_pow_prime p _) hρ n
      (F.one_add_sub_one_pow_prime p (pSplitDiff_pow_prime p _) n)
      (fun k' a' e' ↦ ⟨F.mapEquiv n e', fun f w ↦
        F.mapEquiv_conj e' (fun v ↦ by simp [LinearEquiv.conj_apply]) n w⟩)).2)
    (fun φ ↦ ⟨F.mapEquiv n φ, fun f w ↦
      F.mapEquiv_conj φ (fun v ↦ by simp [LinearEquiv.conj_apply]) n w⟩)
    hc1 hc'p
  obtain ⟨eB, heB⟩ := hcorB
  rw [hcongr hpow_eq _ (F.commute_diff (commute_pow_sub_one u (p ^ i)) n),
    blockCount_conj' _ _ eB heB d] at hne
  exact hsplit c' hc1 hc'p d hd hne

end UniversePolymorphicSplitting

end ExpAlgFunctorSection

end OddPJordan
