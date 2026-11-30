module

public import SpinJordan.Defs
public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.Category.FGModuleCat.Cyclic
public import TauCeti.RingTheory.Polynomial.Truncated.Module

set_option linter.style.header false

/-!
# Bridge: `blockCount` is the Krull-Schmidt multiplicity of `K[X]/(X^d)`

Let `A = K[X]/(Xⁿ)` and `M_i = A ⧸ (x^i)`, a cyclic right `A`-module, written by TauCeti
(`v4.35.0+patch1`, 040e460) as the quotient of `Aᵐᵒᵖ` by `op (x^i)`. TauCeti proves that every
finitely generated right `A`-module is a finite direct sum of the `M_i` with `0 < i ≤ n`
(`TauCeti.exists_linearEquiv_directSum_quotient_span_op_root_X_pow_pow`), that each `M_i` is
indecomposable (`TauCeti.isIndecomposableModule_quotient_span_op_root_X_pow_pow`), and Krull-Schmidt
(`TauCeti.exists_equiv_linearEquiv_of_directSum`).

A unipotent `T` with `(T - 1)ⁿ = 0` makes `M` a right `A`-module with `x` acting as `T - 1`, and
the summand `M_d` is the Jordan block `J_d`. This file proves that `blockCount T d` is the number
of summands `M_d` in any such decomposition (`blockCount_eq_card_of_linearEquiv`), and that a
decomposition exists (`exists_blockCount_eq_card`). In particular the number of summands `M_d`
does not depend on the decomposition, which is the Krull-Schmidt multiplicity of `M_d`.

The rank of `x^i` on `M_j` is `j - min i j`, by TauCeti's
`TauCeti.FGModuleCat.finrank_ker_smul_op_root_pow` and
`AdjoinRoot.finrank_quotient_span_op_root_X_pow_pow`.
-/

@[expose] public section

namespace SpinJordan

open Module Polynomial MulOpposite
open scoped DirectSum

section PiMap

variable {K : Type*} [Field K]

/-- The rank of a product of endomorphisms is the sum of the ranks. -/
theorem finrank_range_piMap {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    (g : ∀ i, P i →ₗ[K] P i) :
    finrank K (LinearMap.range (LinearMap.piMap g)) =
      ∑ i, finrank K (LinearMap.range (g i)) := by
  have hcomp : LinearMap.piMap g = LinearMap.piMap (fun i ↦ (LinearMap.range (g i)).subtype) ∘ₗ
      LinearMap.piMap (fun i ↦ (g i).rangeRestrict) := by
    ext x i
    simp
  have hsurj : LinearMap.range (LinearMap.piMap (fun i ↦ (g i).rangeRestrict)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    choose x hx using fun i ↦ (g i).surjective_rangeRestrict (y i)
    exact ⟨x, funext hx⟩
  have hinj : Function.Injective
      (LinearMap.piMap (fun i ↦ (LinearMap.range (g i)).subtype)) := by
    intro x y hxy
    funext i
    exact Subtype.ext (congr_fun hxy i)
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ hsurj, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_pi_fintype]

/-- Conjugate endomorphisms have ranges of the same dimension. -/
theorem finrank_range_eq_of_conj {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (A : Module.End K M) (B : Module.End K N) (e : M ≃ₗ[K] N)
    (h : e.toLinearMap ∘ₗ A = B ∘ₗ e.toLinearMap) :
    finrank K (LinearMap.range B) = finrank K (LinearMap.range A) := by
  have hB : B = e.toLinearMap ∘ₗ A ∘ₗ e.symm.toLinearMap := by
    rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc]
    simp
  rw [hB, LinearMap.range_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr e.symm.surjective, Submodule.map_top]
  exact LinearEquiv.finrank_map_eq e _

end PiMap

section Truncated

variable {K : Type*} [Field K] {n : ℕ}

/-- The cyclic right module `M_i = A ⧸ (x^i)` over `A = K[X]/(Xⁿ)`, in TauCeti's form. -/
abbrev cyc (K : Type*) [Field K] (n i : ℕ) : Type _ :=
  (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ ⧸ Ideal.span {op (AdjoinRoot.root (X ^ n : K[X]) ^ i)}

/-- The rank of `x^i` on `M_j` is `j - i`. -/
theorem finrank_range_smul_cyc {i j : ℕ} (hj : j ≤ n) :
    finrank K (LinearMap.range (DistribSMul.toLinearMap K (cyc K n j)
      (op (AdjoinRoot.root (X ^ n : K[X]) ^ i)))) = j - i := by
  have := (monic_X_pow n).finite_adjoinRoot (R := K)
  have h₁ := LinearMap.finrank_range_add_finrank_ker
    (DistribSMul.toLinearMap K (cyc K n j) (op (AdjoinRoot.root (X ^ n : K[X]) ^ i)))
  rw [AdjoinRoot.finrank_quotient_span_op_root_X_pow_pow hj,
    TauCeti.FGModuleCat.finrank_ker_smul_op_root_pow hj] at h₁
  omega

variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- `Σ_j (e_j - (d - 1)) - Σ_j (e_j - d)` minus `Σ_j (e_j - d) - Σ_j (e_j - (d + 1))` counts the
`j` with `e_j = d`. -/
theorem sum_tsub_count {k : ℕ} (e : Fin k → ℕ) {d : ℕ} (hd : 0 < d) :
    ((∑ j, (e j - (d - 1))) - ∑ j, (e j - d)) - ((∑ j, (e j - d)) - ∑ j, (e j - (d + 1))) =
      (Finset.univ.filter fun j ↦ e j = d).card := by
  have h1 : (∑ j, (e j - (d - 1))) - ∑ j, (e j - d) = ∑ j, (if d ≤ e j then 1 else 0) := by
    rw [← Finset.sum_tsub_distrib _ (fun j _ ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> omega
  have h2 : (∑ j, (e j - d)) - ∑ j, (e j - (d + 1)) = ∑ j, (if d + 1 ≤ e j then 1 else 0) := by
    rw [← Finset.sum_tsub_distrib _ (fun j _ ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> omega
  rw [h1, h2, ← Finset.sum_tsub_distrib _ (fun j _ ↦ by split_ifs <;> omega),
    Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> omega

omit [FiniteDimensional K M] in
/-- **`blockCount` counts the summands `M_d`.** If `M ≅ ⨁_j M_(e_j)` over `K`, with `x` acting
as `T - 1`, then `blockCount T d` is the number of `j` with `e_j = d`, for `d > 0`. -/
theorem blockCount_eq_card_of_linearEquiv (T : Module.End K M) {k : ℕ} (e : Fin k → ℕ)
    (he : ∀ j, e j ≤ n) (f : M ≃ₗ[K] ⨁ j, cyc K n (e j))
    (hf : ∀ m, f ((T - 1) m) = op (AdjoinRoot.root (X ^ n : K[X])) • f m) {d : ℕ} (hd : 0 < d) :
    blockCount T d = (Finset.univ.filter fun j ↦ e j = d).card := by
  have := (monic_X_pow n).finite_adjoinRoot (R := K)
  let x := op (AdjoinRoot.root (X ^ n : K[X]))
  let f' : M ≃ₗ[K] ∀ j, cyc K n (e j) := f.trans (DirectSum.linearEquivFunOnFintype K _ _)
  have hf' : ∀ m j, f' ((T - 1) m) j = x • f' m j := fun m j ↦ by
    simp only [f', LinearEquiv.trans_apply, DirectSum.linearEquivFunOnFintype_apply, hf m]
    rfl
  have hfi : ∀ i m j, f' (((T - 1) ^ i) m) j = x ^ i • f' m j := fun i ↦ by
    induction i with
    | zero => intro m j; simp
    | succ i ih =>
      intro m j
      rw [pow_succ, Module.End.mul_apply, ih, hf', pow_succ, mul_smul]
  have hr : ∀ i, rankSeq T i = ∑ j, (e j - i) := fun i ↦ by
    have hconj : f'.toLinearMap ∘ₗ (T - 1) ^ i =
        LinearMap.piMap (fun j ↦ DistribSMul.toLinearMap K (cyc K n (e j)) (x ^ i)) ∘ₗ
          f'.toLinearMap := by
      ext m j
      simp [hfi]
    rw [rankSeq, ← finrank_range_eq_of_conj _ _ f' hconj, finrank_range_piMap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show x ^ i = op (AdjoinRoot.root (X ^ n : K[X]) ^ i) by rw [op_pow]]
    exact finrank_range_smul_cyc (he j)
  simp only [blockCount, hr]
  exact sum_tsub_count e hd

omit [FiniteDimensional K M] in
/-- **The multiplicity of `M_d` does not depend on the decomposition** (Krull-Schmidt for
`K[X]/(Xⁿ)`-modules with `x` acting as `T - 1`). Both counts equal `blockCount T d`. TauCeti
proves the general statement as `TauCeti.exists_equiv_linearEquiv_of_directSum`. -/
theorem card_filter_eq_of_linearEquiv (T : Module.End K M) {k k' : ℕ} (e : Fin k → ℕ)
    (e' : Fin k' → ℕ) (he : ∀ j, e j ≤ n) (he' : ∀ j, e' j ≤ n)
    (f : M ≃ₗ[K] ⨁ j, cyc K n (e j)) (f' : M ≃ₗ[K] ⨁ j, cyc K n (e' j))
    (hf : ∀ m, f ((T - 1) m) = op (AdjoinRoot.root (X ^ n : K[X])) • f m)
    (hf' : ∀ m, f' ((T - 1) m) = op (AdjoinRoot.root (X ^ n : K[X])) • f' m) {d : ℕ}
    (hd : 0 < d) :
    (Finset.univ.filter fun j ↦ e j = d).card = (Finset.univ.filter fun j ↦ e' j = d).card := by
  rw [← blockCount_eq_card_of_linearEquiv T e he f hf hd,
    blockCount_eq_card_of_linearEquiv T e' he' f' hf' hd]

/-- The summands `M_i`, `0 < i ≤ n`, are indecomposable (TauCeti's
`isIndecomposableModule_quotient_span_op_root_X_pow_pow`). -/
theorem isIndecomposableModule_cyc {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    TauCeti.IsIndecomposableModule (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ (cyc K n i) :=
  TauCeti.isIndecomposableModule_quotient_span_op_root_X_pow_pow hi hin

omit [FiniteDimensional K M] in
open scoped IsMulCommutative in
/-- The action of `A = K[X]/(Xⁿ)` on `M` with `x ↦ N`, for `Nⁿ = 0`. It factors through the
commutative subalgebra `K[N]` of `End M`. -/
noncomputable def truncAction (N : Module.End K M) (hN : N ^ n = 0) :
    (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ →ₐ[K] Module.End K M :=
  (Algebra.adjoin K ({N} : Set (Module.End K M))).val.comp
    ((AdjoinRoot.liftAlgHom (X ^ n : K[X]) (Algebra.ofId K _)
      (⟨N, Algebra.self_mem_adjoin_singleton K N⟩ : Algebra.adjoin K ({N} : Set (Module.End K M)))
      (by
        rw [eval₂_X_pow]
        exact Subtype.ext (by simp [hN]))).comp
      (AlgEquiv.toOpposite K (AdjoinRoot (X ^ n : K[X]))).symm.toAlgHom)

omit [FiniteDimensional K M] in
/-- `truncAction` sends `x` to `N`. -/
theorem truncAction_root (N : Module.End K M) (hN : N ^ n = 0) :
    truncAction N hN (op (AdjoinRoot.root (X ^ n : K[X]))) = N := by
  simp [truncAction, AdjoinRoot.liftAlgHom_root]

/-- **Existence of the decomposition** (TauCeti's
`exists_linearEquiv_directSum_quotient_span_op_root_X_pow_pow`). For `(T - 1)ⁿ = 0`, `M` is a
direct sum of cyclic modules `M_(e_j)`, `0 < e_j ≤ n`, with `x` acting as `T - 1`, and
`blockCount T d` is the number of summands `M_d`. -/
theorem exists_blockCount_eq_card (T : Module.End K M) (hT : (T - 1) ^ n = 0) :
    ∃ (k : ℕ) (e : Fin k → ℕ) (f : M ≃ₗ[K] ⨁ j, cyc K n (e j)), (∀ j, 0 < e j ∧ e j ≤ n) ∧
      (∀ m, f ((T - 1) m) = op (AdjoinRoot.root (X ^ n : K[X])) • f m) ∧
      ∀ d, 0 < d → blockCount T d = (Finset.univ.filter fun j ↦ e j = d).card := by
  have := (monic_X_pow n).finite_adjoinRoot (R := K)
  let ρ := truncAction (T - 1) hT
  let _ : Module (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ M := Module.compHom M ρ.toRingHom
  have hsmul : ∀ (a : (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ) (m : M), a • m = ρ a m := fun _ _ ↦ rfl
  have : IsScalarTower K (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ M :=
    ⟨fun c a m ↦ by rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have : Module.Finite (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ M :=
    Module.Finite.of_restrictScalars_finite K _ M
  obtain ⟨k, e, he, ⟨g⟩⟩ := TauCeti.exists_linearEquiv_directSum_quotient_span_op_root_X_pow_pow
    (K := K) (n := n) M
  let f : M ≃ₗ[K] ⨁ j, cyc K n (e j) := g.restrictScalars K
  have hf : ∀ m, f ((T - 1) m) = op (AdjoinRoot.root (X ^ n : K[X])) • f m := fun m ↦ by
    have : (T - 1) m = op (AdjoinRoot.root (X ^ n : K[X])) • m := by
      rw [hsmul, truncAction_root]
    simp only [f, LinearEquiv.restrictScalars_apply, this, map_smul]
  exact ⟨k, e, f, he, hf, fun d hd ↦
    blockCount_eq_card_of_linearEquiv T e (fun j ↦ (he j).2) f hf hd⟩

end Truncated

end SpinJordan
