module

public import JordanCore.Defs
public import JordanCore.Exterior
public import JordanCore.PolySym
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
import JordanCore.Basic
import JordanCore.KrullSchmidt
import OddPJordan.GeneralP.SymPKoszul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Barrier B-K: Exact-Functor / Koszul Barrier

Formalizes **Barrier B-K** (`results/half-spin-oddp-kgen-phi-dossier.md` §4 and
`results/half-spin-oddp-kgen-phi-extend.md` §2): no `ZMod p`-valued invariant `χ` on
finite-dimensional unipotent representations in odd prime characteristic `p` can simultaneously be
conjugacy-invariant, direct-sum-additive, tensor-multiplicative, additive on the degree-`n` Koszul
short exact sequences for `J_2`, and agree with `sdim p` on `J_1`, `J_2`, `J_p`.

Derived directly from `JordanCore.koszulSub_exact` (at `m = 2, w = 0`) and
`OddPJordan.symP_jordanBlock_le_prime` (at `w = 2`):
* `koszul_exact_jordanBlock_two`: short exactness and `J_2`-equivariance of
  `0 → Λ^2(J_2) ⊗ S^n(J_2) → J_2 ⊗ S^(n+1)(J_2) → S^(n+2)(J_2) → 0`.
* `blockCount_symMap_prime_jordanBlock_two`: `S^p(J_2) ≅ J_p ⊕ J_1` in characteristic `p`.
* `sdim_symMap_prime_jordanBlock_two`: `sdim p (S^p(J_2)) = 1` in `ZMod p`.
* `barrier_BK`: impossibility of any exact-functor `ZMod p` lift of `sdim p`.
-/

namespace OddPBarriers

open Module JordanCore OddPJordan
open scoped TensorProduct

section PrivateHelpers

variable {K : Type} [Field K]

private noncomputable def eTwoTerm2 (K : Type) [Field K] (n : ℕ) :
    ((⋀[K]^2 (Fin 2 → K)) ⊗[K] Sym[K]^n (Fin 2 → K)) ≃ₗ[K] KoszulSubTerm K 2 0 (n + 2) 2 :=
  (TensorProduct.comm K _ _).trans
    (TensorProduct.congr (symPowerEquivPolyDeg K n) (LinearEquiv.refl K _))

private noncomputable def eTwoTerm1 (K : Type) [Field K] (n : ℕ) :
    ((Fin 2 → K) ⊗[K] Sym[K]^(n + 1) (Fin 2 → K)) ≃ₗ[K] KoszulSubTerm K 2 0 (n + 2) 1 :=
  (TensorProduct.comm K _ _).trans
    (TensorProduct.congr (symPowerEquivPolyDeg K (n + 1)) (exteriorPower.oneEquiv K (Fin 2 → K)).symm)

private lemma oneEquiv_symm_naturality (u : Module.End K (Fin 2 → K)) (v : Fin 2 → K) :
    (exteriorPower.oneEquiv K (Fin 2 → K)).symm (u v) =
      exteriorPower.map 1 u ((exteriorPower.oneEquiv K (Fin 2 → K)).symm v) := by
  apply (exteriorPower.oneEquiv K (Fin 2 → K)).injective
  simpa using (LinearMap.congr_fun (exteriorPower.oneEquiv_naturality u)
    ((exteriorPower.oneEquiv K (Fin 2 → K)).symm v)).symm

private lemma eTwoTerm2_map (u : Module.End K (Fin 2 → K)) (n : ℕ)
    (w : (⋀[K]^2 (Fin 2 → K)) ⊗[K] Sym[K]^n (Fin 2 → K)) :
    eTwoTerm2 K n (TensorProduct.map (extMap 2 u) (symMap n u) w) =
      koszulSubAct K u u (n + 2) 2 (eTwoTerm2 K n w) := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => simp [eTwoTerm2, koszulSubAct, symPowerEquivPolyDeg_map, extMap]
  | add _ _ hx hy => simp [map_add, hx, hy]

private lemma eTwoTerm1_map (u : Module.End K (Fin 2 → K)) (n : ℕ)
    (z : (Fin 2 → K) ⊗[K] Sym[K]^(n + 1) (Fin 2 → K)) :
    eTwoTerm1 K n (TensorProduct.map u (symMap (n + 1) u) z) =
      koszulSubAct K u u (n + 2) 1 (eTwoTerm1 K n z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [eTwoTerm1, koszulSubAct, symPowerEquivPolyDeg_map, oneEquiv_symm_naturality]
  | add _ _ hx hy => simp [map_add, hx, hy]

private lemma koszulSubZeroEquiv_map (u : Module.End K (Fin 2 → K)) (r : ℕ)
    (z : KoszulSubTerm K 2 0 r 0) :
    koszulSubZeroEquiv K 2 0 r (koszulSubAct K u u r 0 z) =
      polyDegAct K u r (koszulSubZeroEquiv K 2 0 r z) := by
  induction z using TensorProduct.inductionOn with
  | tmul f ω =>
    have h0 : exteriorPower.map 0 u ω = ω := by simpa [extMap] using LinearMap.congr_fun (extMap_zero u) ω
    simp [koszulSubZeroEquiv, koszulSubAct, h0, map_smul]
  | add _ _ hx hy => simp [map_add, hx, hy]

private lemma finrank_symTwo (n : ℕ) : finrank K (Sym[K]^n (Fin 2 → K)) = n + 1 := by
  rw [(symPowerEquivPolyDeg K n).finrank_eq, (polyDegEquivFun K 2 n).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  have e : {α : Fin 2 → Fin (n + 1) // ∑ i : Fin 2, (α i).1 = n} ≃ Fin (n + 1) :=
    ⟨fun α ↦ α.1 0, fun k ↦ ⟨fun i ↦ if i = 0 then k else ⟨n - k.1, by omega⟩, by rw [Fin.sum_univ_two]; simp; omega⟩,
      fun α ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> [rfl; (apply Fin.ext; have h := α.2; rw [Fin.sum_univ_two] at h; dsimp; omega)],
      fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma symMap_two_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    (symMap n (jordanBlock K 2) - 1) ^ p = 0 := by
  have h1 : jordanBlock K 2 ^ p = 1 := by
    simpa [pow_one] using jordanBlock_pow_prime_pow (K := K) p (d := 2) (e := 1)
      (by simpa using (Fact.out : p.Prime).two_le)
  have h := sub_one_pow_prime_pow (K := K) p (symMap n (jordanBlock K 2)) 1
  rwa [pow_one, ← symMap_pow, h1, symMap_one, sub_self] at h

private noncomputable def polyDegOneEquiv (K : Type) [Field K] :
    (Fin 2 → K) ≃ₗ[K] PolyDeg K (Fin 2) 1 :=
  LinearEquiv.ofLinearMap (linForm K (Fin 2))
    { toFun := fun f i ↦ f.1.coeff (Finsupp.single i 1)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [AddMonoidAlgebra.coeff_add]
      map_smul' := fun r f ↦ funext fun i ↦ by simpa [Pi.smul_apply] using MvPolynomial.coeff_smul (Finsupp.single i 1) r f.1 }
    (LinearMap.ext fun f ↦ Subtype.ext <| MvPolynomial.ext _ _ fun m ↦ by
      change (∑ i : Fin 2, f.1.coeff (Finsupp.single i 1) • (MvPolynomial.X i : MvPolynomial (Fin 2) K)).coeff m = f.1.coeff m
      rw [MvPolynomial.coeff_sum]
      by_cases hm : f.1.coeff m = 0
      · rw [hm]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X']
        split_ifs with h <;> [subst h; skip] <;> simp [hm]
      · have hwt : m 0 + m 1 = 1 := by
          have := f.2 hm; rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this
          simpa [Fin.sum_univ_two] using this
        rw [Fin.sum_univ_two]
        by_cases h0 : m 0 = 1
        · have : m = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0]; omega
          subst this; simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_X']
        · have : m = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp <;> omega
          subst this; simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_X'])
    (LinearMap.ext fun v ↦ funext fun i ↦ by
      change (∑ j : Fin 2, v j • (MvPolynomial.X j : MvPolynomial (Fin 2) K)).coeff (Finsupp.single i 1) = v i
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X']
        simp [show Finsupp.single j 1 ≠ Finsupp.single i 1 from fun h ↦ hji (by
          have := congrArg (fun g : Fin 2 →₀ ℕ ↦ g j) h; by_contra hne; simp [hne] at this)])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_X'])

end PrivateHelpers

public section

variable {K : Type} [Field K]

/-- Degree-`n + 2` Koszul differential `Λ^2(K^2) ⊗ S^n(K^2) → K^2 ⊗ S^(n + 1)(K^2)` transported
from `JordanCore.koszulSubDiff` at `m = 2, w = 0`. -/
noncomputable def koszulTwoDiff (K : Type) [Field K] (n : ℕ) :
    (⋀[K]^2 (Fin 2 → K)) ⊗[K] (Sym[K]^n (Fin 2 → K)) →ₗ[K]
      (Fin 2 → K) ⊗[K] (Sym[K]^(n + 1) (Fin 2 → K)) :=
  (eTwoTerm1 K n).symm.toLinearMap.comp
    ((koszulSubDiff K 2 0 (n + 2) 2 (by decide) (by omega)).comp (eTwoTerm2 K n).toLinearMap)

/-- Degree-`n + 2` symmetric multiplication `K^2 ⊗ S^(n + 1)(K^2) → S^(n + 2)(K^2)` transported
from `JordanCore.koszulSubDiff` at `m = 2, w = 0`. -/
noncomputable def koszulTwoMul (K : Type) [Field K] (n : ℕ) :
    (Fin 2 → K) ⊗[K] (Sym[K]^(n + 1) (Fin 2 → K)) →ₗ[K] Sym[K]^(n + 2) (Fin 2 → K) :=
  (symPowerEquivPolyDeg K (n + 2)).symm.toLinearMap.comp
    ((koszulSubZeroEquiv K 2 0 (n + 2)).toLinearMap.comp
      ((koszulSubDiff K 2 0 (n + 2) 1 le_rfl (by omega)).comp (eTwoTerm1 K n).toLinearMap))

/-- **Koszul exactness for `J_2`**: for every `n : ℕ`, the `J_2`-equivariant Koszul sequence
`0 → Λ^2(J_2) ⊗ S^n(J_2) → J_2 ⊗ S^(n + 1)(J_2) → S^(n + 2)(J_2) → 0`
is short exact in every characteristic. Derived directly from `JordanCore.koszulSub_exact`. -/
theorem koszul_exact_jordanBlock_two (n : ℕ) :
    Function.Injective (koszulTwoDiff K n) ∧
      Function.Surjective (koszulTwoMul K n) ∧
      LinearMap.range (koszulTwoDiff K n) = LinearMap.ker (koszulTwoMul K n) ∧
      (∀ w, koszulTwoDiff K n
          (TensorProduct.map (extMap 2 (jordanBlock K 2)) (symMap n (jordanBlock K 2)) w) =
        TensorProduct.map (jordanBlock K 2) (symMap (n + 1) (jordanBlock K 2))
          (koszulTwoDiff K n w)) ∧
      (∀ z, koszulTwoMul K n
          (TensorProduct.map (jordanBlock K 2) (symMap (n + 1) (jordanBlock K 2)) z) =
        symMap (n + 2) (jordanBlock K 2) (koszulTwoMul K n z)) := by
  have hsub : subIncl K 2 0 = LinearMap.id := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [subIncl]
  obtain ⟨heq_diff, _, _, hker_q, hker_mid, hker_top⟩ :=
    koszulSub_exact K (m := 2) (w := 0) (r := n + 2) (by omega)
      (jordanBlock K 2) (jordanBlock K 2) (jordanBlock K 0)
      (fun v ↦ by rw [hsub]; rfl) (fun _ ↦ funext Fin.elim0)
  have hker_d2 : LinearMap.ker (koszulSubDiff K 2 0 (n + 2) 2 (by decide) (by omega)) = ⊥ := by
    cases n with
    | zero => exact hker_top
    | succ m =>
      rw [hker_mid 2 (by decide) (by omega)]
      haveI : Subsingleton (⋀[K]^3 (Fin 2 → K)) :=
        Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, finrank_fin_fun]; decide)
      rw [Submodule.eq_bot_iff]; rintro _ ⟨y, rfl⟩; rw [Subsingleton.elim y 0, map_zero]
  have hinj : Function.Injective (koszulTwoDiff K n) := by
    rw [koszulTwoDiff, LinearMap.coe_comp, LinearMap.coe_comp]
    exact (eTwoTerm1 K n).symm.injective.comp ((LinearMap.ker_eq_bot.mp hker_d2).comp (eTwoTerm2 K n).injective)
  have hsurj : Function.Surjective (koszulTwoMul K n) := by
    haveI : Subsingleton (PolyDeg K (Fin 0) (n + 2)) := by
      rw [← Module.finrank_zero_iff (R := K), (polyDegEquivFun K 0 (n + 2)).finrank_eq,
        Module.finrank_fintype_fun_eq_card]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun α ↦ by have h := α.2; simp at h⟩
    have hrange_top : LinearMap.range ((koszulSubZeroEquiv K 2 0 (n + 2)).toLinearMap.comp
        (koszulSubDiff K 2 0 (n + 2) 1 le_rfl (by omega))) = ⊤ :=
      hker_q.symm.trans (Submodule.eq_top_iff'.mpr fun _ ↦ Subsingleton.elim _ _)
    rw [koszulTwoMul, LinearMap.coe_comp, LinearMap.coe_comp, LinearMap.coe_comp]
    exact (symPowerEquivPolyDeg K (n + 2)).symm.surjective.comp
      ((LinearMap.range_eq_top.mp hrange_top).comp (eTwoTerm1 K n).surjective)
  have hexact : LinearMap.range (koszulTwoDiff K n) = LinearMap.ker (koszulTwoMul K n) := by
    have hmid1 := hker_mid 1 le_rfl (by omega)
    ext x; constructor
    · rintro ⟨w, rfl⟩; rw [LinearMap.mem_ker, koszulTwoMul, koszulTwoDiff]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      have hmem : koszulSubDiff K 2 0 (n + 2) 2 (by decide) (by omega) (eTwoTerm2 K n w) ∈
          LinearMap.ker (koszulSubDiff K 2 0 (n + 2) 1 le_rfl (by omega)) := hmid1 ▸ ⟨eTwoTerm2 K n w, rfl⟩
      rw [LinearMap.mem_ker.mp hmem, map_zero, map_zero]
    · intro hx; rw [LinearMap.mem_ker, koszulTwoMul] at hx
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
      have hker1 : eTwoTerm1 K n x ∈ LinearMap.ker (koszulSubDiff K 2 0 (n + 2) 1 le_rfl (by omega)) :=
        LinearMap.mem_ker.mpr <| (koszulSubZeroEquiv K 2 0 (n + 2)).injective
          ((symPowerEquivPolyDeg K (n + 2)).symm.injective (by simpa using hx))
      obtain ⟨y, hy⟩ := hmid1 ▸ hker1
      refine ⟨(eTwoTerm2 K n).symm y, (eTwoTerm1 K n).injective ?_⟩
      simpa [koszulTwoDiff] using hy
  refine ⟨hinj, hsurj, hexact, fun w ↦ (eTwoTerm1 K n).injective ?_, fun z ↦ (symPowerEquivPolyDeg K (n + 2)).injective ?_⟩
  · simp only [koszulTwoDiff, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, eTwoTerm2_map, eTwoTerm1_map]
    exact heq_diff 2 (by decide) (by omega) (eTwoTerm2 K n w)
  · simp only [koszulTwoMul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, eTwoTerm1_map, symPowerEquivPolyDeg_map,
      heq_diff 1 le_rfl (by omega), koszulSubZeroEquiv_map]

/-- **Jordan decomposition of `S^p(J_2)`**: `S^p(J_2) ≅ J_p ⊕ J_1` in prime characteristic `p`,
derived directly from `OddPJordan.symP_jordanBlock_le_prime` at `w = 2`. -/
theorem blockCount_symMap_prime_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    blockCount (symMap p (jordanBlock K 2)) d =
      (if d = p then 1 else 0) + (if d = 1 then 1 else 0) := by
  have hp : p.Prime := Fact.out
  have hpow := symMap_two_sub_one_pow_prime (K := K) p p
  have hlt : ∀ c, 1 ≤ c → c < p →
      blockCount (symMap p (jordanBlock K 2)) c = if c = 1 then 1 else 0 := fun c hc1 hcp ↦ by
    rw [blockCount_conj _ _ (symPowerEquivPolyDeg K p) (symPowerEquivPolyDeg_map K (jordanBlock K 2) p) c]
    exact symP_jordanBlock_le_prime p (by decide : 1 ≤ 2) hp.two_le hc1 hcp
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [hp.ne_zero]
  · rcases lt_trichotomy d p with hd_lt | rfl | hd_gt
    · rw [hlt d hd_pos hd_lt, if_neg hd_lt.ne, zero_add]
    · have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hpow
      rw [finrank_symTwo p, show Finset.Icc 1 p = insert p (insert 1 (Finset.Icc 2 (p - 1))) by
          ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hp.two_le; omega,
        Finset.sum_insert (by simp; have := hp.two_le; omega), Finset.sum_insert (by simp),
        Finset.sum_eq_zero fun c hc ↦ by
          have := Finset.mem_Icc.mp hc; rw [hlt c (by omega) (by omega), if_neg (by omega), mul_zero],
        add_zero, hlt 1 le_rfl hp.one_lt, if_pos rfl, mul_one] at hsum
      have hbp : blockCount (symMap p (jordanBlock K 2)) p = 1 := by nlinarith [hp.pos]
      rw [hbp, if_pos rfl, if_neg hp.one_lt.ne', add_zero]
    · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hpow hd_gt,
        if_neg hd_gt.ne', if_neg (by have := hp.two_le; omega)]

/-- In characteristic `p`, `sdim p (S^p(J_2)) = 1` in `ZMod p`. -/
theorem sdim_symMap_prime_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p] :
    sdim p (symMap p (jordanBlock K 2)) = 1 := by
  have hp : p.Prime := Fact.out
  rw [sdim, finrank_symTwo p, ← Finset.sum_subset (s₁ := {1, p}) (fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc; simp only [Finset.mem_Icc]; have := hp.two_le; omega)
    (fun c _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [blockCount_symMap_prime_jordanBlock_two p c]; simp [hnot.1, hnot.2]),
    Finset.sum_pair hp.one_lt.ne, blockCount_symMap_prime_jordanBlock_two p 1,
    blockCount_symMap_prime_jordanBlock_two p p]
  simp only [hp.one_lt.ne, hp.one_lt.ne', ↓reduceIte, zero_add, add_zero, Nat.cast_one, one_mul,
    ZMod.natCast_self, mul_zero]; ring

/-- **Barrier B-K (Exact-functor / Koszul barrier)**: over a field `K` of odd prime characteristic
`p`, no `ZMod p`-valued invariant `χ` on finite-dimensional unipotent representations can
simultaneously be conjugacy-invariant, direct-sum-additive, tensor-multiplicative, additive on the
canonical Koszul short exact sequences, and agree with `sdim p` on `J_1`, `J_2`, and `J_p`. -/
theorem barrier_BK (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    (χ : ∀ (M : Type) [AddCommGroup M] [Module K M] [FiniteDimensional K M], Module.End K M → ZMod p)
    (hconj : ∀ {M N : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      [AddCommGroup N] [Module K N] [FiniteDimensional K N]
      (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N),
      (∀ x, e (f x) = g (e x)) → χ M f = χ N g)
    (hadd : ∀ {M N : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      [AddCommGroup N] [Module K N] [FiniteDimensional K N]
      (f : Module.End K M) (g : Module.End K N),
      χ (M × N) (LinearMap.prodMap f g) = χ M f + χ N g)
    (hmul : ∀ {M N : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      [AddCommGroup N] [Module K N] [FiniteDimensional K N]
      (f : Module.End K M) (g : Module.End K N),
      χ (M ⊗[K] N) (TensorProduct.map f g) = χ M f * χ N g)
    (hses : ∀ n : ℕ,
      χ ((Fin 2 → K) ⊗[K] Sym[K]^(n + 1) (Fin 2 → K))
          (TensorProduct.map (jordanBlock K 2) (symMap (n + 1) (jordanBlock K 2))) =
        χ ((⋀[K]^2 (Fin 2 → K)) ⊗[K] Sym[K]^n (Fin 2 → K))
          (TensorProduct.map (extMap 2 (jordanBlock K 2)) (symMap n (jordanBlock K 2))) +
        χ (Sym[K]^(n + 2) (Fin 2 → K)) (symMap (n + 2) (jordanBlock K 2)))
    (hJ1 : χ (Fin 1 → K) (jordanBlock K 1) = sdim p (jordanBlock K 1))
    (hJ2 : χ (Fin 2 → K) (jordanBlock K 2) = sdim p (jordanBlock K 2))
    (hJp : χ (Fin p → K) (jordanBlock K p) = sdim p (jordanBlock K p)) :
    False := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hvJ1 : χ (Fin 1 → K) (jordanBlock K 1) = 1 := by rw [hJ1, sdim_jordanBlock p one_pos]; norm_num
  have hvJ2 : χ (Fin 2 → K) (jordanBlock K 2) = -2 := by rw [hJ2, sdim_jordanBlock p (by decide : 0 < 2)]; norm_num
  have hvJp : χ (Fin p → K) (jordanBlock K p) = 0 := by rw [hJp, sdim_jordanBlock p hp.pos, ZMod.natCast_self, mul_zero]
  have hvExt2 : χ (⋀[K]^2 (Fin 2 → K)) (extMap 2 (jordanBlock K 2)) = 1 := by
    obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq
      (isUnipotent_extMap (isUnipotent_jordanBlock K 2) 2) (isUnipotent_jordanBlock K 1)
      fun d ↦ by
        have h := blockCount_extMap_finrank (isUnipotent_jordanBlock K 2) d
        rw [finrank_fin_fun] at h; rw [h, blockCount_jordanBlock K one_pos d]
    rw [hconj _ _ e he, hvJ1]
  let s : ℕ → ZMod p := fun n ↦ χ (Sym[K]^n (Fin 2 → K)) (symMap n (jordanBlock K 2))
  have hs0 : s 0 = 1 := by
    have h1 : symMap 0 (jordanBlock K 2) = 1 :=
      eq_one_of_isUnipotent_of_finrank_le_one ⟨p, symMap_two_sub_one_pow_prime p 0⟩ (by rw [finrank_symTwo 0])
    obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq ⟨p, symMap_two_sub_one_pow_prime p 0⟩
      (isUnipotent_jordanBlock K 1) fun d ↦ by
        rw [h1, blockCount_one, finrank_symTwo 0, blockCount_jordanBlock K one_pos d]
    rw [show s 0 = _ from rfl, hconj _ _ e he, hvJ1]
  have hs1 : s 1 = -2 := by
    let e1 := (symPowerEquivPolyDeg K 1).trans (polyDegOneEquiv K).symm
    have he1 : ∀ x, e1 (symMap 1 (jordanBlock K 2) x) = jordanBlock K 2 (e1 x) := fun x ↦
      (polyDegOneEquiv K).injective <| Subtype.ext <| by
        simp only [e1, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, symPowerEquivPolyDeg_map]
        have hact := polyAct_linForm K (jordanBlock K 2) ((polyDegOneEquiv K).symm (symPowerEquivPolyDeg K 1 x))
        rwa [show linForm K (Fin 2) ((polyDegOneEquiv K).symm (symPowerEquivPolyDeg K 1 x)) =
          symPowerEquivPolyDeg K 1 x from (polyDegOneEquiv K).apply_symm_apply _] at hact
    rw [show s 1 = _ from rfl, hconj _ _ e1 he1, hvJ2]
  have hrec : ∀ n, s (n + 2) = -2 * s (n + 1) - s n := fun n ↦ by
    have _ := koszul_exact_jordanBlock_two (K := K) n
    have hEq := hses n; rw [hmul, hmul, hvJ2, hvExt2, one_mul] at hEq
    change (-2 : ZMod p) * s (n + 1) = s n + s (n + 2) at hEq; linear_combination -hEq
  have hs_formula : ∀ n, s n = (-1 : ZMod p) ^ n * ((n + 1 : ℕ) : ZMod p) := fun n ↦ by
    have hpair : ∀ k, s k = (-1 : ZMod p) ^ k * ((k + 1 : ℕ) : ZMod p) ∧
        s (k + 1) = (-1 : ZMod p) ^ (k + 1) * ((k + 2 : ℕ) : ZMod p) := fun k ↦ by
      induction k with
      | zero => exact ⟨by simpa using hs0, by simpa using hs1⟩
      | succ k ih => exact ⟨ih.2, by rw [hrec k, ih.1, ih.2]; push_cast; ring⟩
    exact (hpair n).1
  have hsp_koszul : s p = -1 := by
    rw [hs_formula p, hodd.neg_one_pow, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add, mul_one]
  have hsp_direct : s p = 1 := by
    obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq ⟨p, symMap_two_sub_one_pow_prime p p⟩
      (isUnipotent_prodMap (isUnipotent_jordanBlock K p) (isUnipotent_jordanBlock K 1)) fun d ↦ by
        rw [blockCount_symMap_prime_jordanBlock_two p d, blockCount_prodMap,
          blockCount_jordanBlock K hp.pos d, blockCount_jordanBlock K one_pos d]
    rw [show s p = _ from rfl, hconj _ _ e he, hadd, hvJp, hvJ1, zero_add]
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
    have : (-1 : ZMod p) = 1 := hsp_koszul.symm.trans hsp_direct
    have h2 : (2 : ZMod p) = 0 := by linear_combination -this
    simpa using h2)
  have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le; omega

end

end OddPBarriers
