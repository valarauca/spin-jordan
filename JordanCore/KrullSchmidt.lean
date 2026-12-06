module

public import JordanCore.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DirectSum.Module
import TauCeti.Algebra.Category.FGModuleCat.Cyclic
import TauCeti.RingTheory.Polynomial.Truncated.Module

set_option linter.style.header false

/-!
# JordanCore.KrullSchmidt

Krull–Schmidt cyclic decomposition for unipotent/nilpotent endomorphisms via `TauCeti`,
conjugacy-from-`blockCount`, Jordan-block direct-sum extraction, and the bundled `NilpMod`
block-matrix reduction engine (`equiv_pi_shift`, `hom_pi_iff_blocks`).
-/

namespace JordanCore

open Module Polynomial MulOpposite
open scoped DirectSum TensorProduct

/-- Cyclic right module `M_i = (K[X]/(X^n))ᵐᵒᵖ / (x^i)` in TauCeti's representation. -/
private abbrev cyc (K : Type*) [Field K] (n i : ℕ) : Type _ :=
  (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ ⧸ Ideal.span {op (AdjoinRoot.root (X ^ n : K[X]) ^ i)}

private lemma finrank_range_smul_cyc {K : Type*} [Field K] {n i j : ℕ} (hj : j ≤ n) :
    finrank K (LinearMap.range (DistribSMul.toLinearMap K (cyc K n j)
      (op (AdjoinRoot.root (X ^ n : K[X]) ^ i)))) = j - i := by
  have := (monic_X_pow n).finite_adjoinRoot (R := K)
  have h₁ := LinearMap.finrank_range_add_finrank_ker
    (DistribSMul.toLinearMap K (cyc K n j) (op (AdjoinRoot.root (X ^ n : K[X]) ^ i)))
  rw [AdjoinRoot.finrank_quotient_span_op_root_X_pow_pow hj,
    TauCeti.FGModuleCat.finrank_ker_smul_op_root_pow hj] at h₁
  omega

private lemma sum_tsub_count {k : ℕ} (e : Fin k → ℕ) {d : ℕ} (hd : 0 < d) :
    ((∑ j, (e j - (d - 1))) - ∑ j, (e j - d)) - ((∑ j, (e j - d)) - ∑ j, (e j - (d + 1))) =
      (Finset.univ.filter fun j ↦ e j = d).card := by
  have h1 : (∑ j, (e j - (d - 1))) - ∑ j, (e j - d) = ∑ j, (if d ≤ e j then 1 else 0) := by
    rw [← Finset.sum_tsub_distrib _ (fun j _ ↦ by omega)]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
  have h2 : (∑ j, (e j - d)) - ∑ j, (e j - (d + 1)) = ∑ j, (if d + 1 ≤ e j then 1 else 0) := by
    rw [← Finset.sum_tsub_distrib _ (fun j _ ↦ by omega)]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
  rw [h1, h2, ← Finset.sum_tsub_distrib _ (fun j _ ↦ by split_ifs <;> omega), Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega

open scoped IsMulCommutative in
private noncomputable def truncAction {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {n : ℕ} (N : Module.End K M) (hN : N ^ n = 0) :
    (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ →ₐ[K] Module.End K M :=
  (Algebra.adjoin K ({N} : Set (Module.End K M))).val.comp
    ((AdjoinRoot.liftAlgHom (X ^ n : K[X]) (Algebra.ofId K _)
      (⟨N, Algebra.self_mem_adjoin_singleton K N⟩ : Algebra.adjoin K ({N} : Set (Module.End K M)))
      (by rw [eval₂_X_pow]; exact Subtype.ext (by simp [hN]))).comp
      (AlgEquiv.toOpposite K (AdjoinRoot (X ^ n : K[X]))).symm.toAlgHom)

private lemma truncAction_root {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {n : ℕ} (N : Module.End K M) (hN : N ^ n = 0) :
    truncAction N hN (op (AdjoinRoot.root (X ^ n : K[X]))) = N := by
  simp [truncAction, AdjoinRoot.liftAlgHom_root]

private lemma exists_cyc_decomp {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {n : ℕ} (T : Module.End K M) (hT : (T - 1) ^ n = 0) :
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
    have : (T - 1) m = op (AdjoinRoot.root (X ^ n : K[X])) • m := by rw [hsmul, truncAction_root]
    simp only [f, LinearEquiv.restrictScalars_apply, this, map_smul]
  refine ⟨k, e, f, he, hf, fun d hd ↦ ?_⟩
  let x := op (AdjoinRoot.root (X ^ n : K[X]))
  let f' : M ≃ₗ[K] ∀ j, cyc K n (e j) := f.trans (DirectSum.linearEquivFunOnFintype K _ _)
  have hfi : ∀ i m j, f' (((T - 1) ^ i) m) j = x ^ i • f' m j := fun i ↦ by
    induction i with
    | zero => intro m j; simp
    | succ i ih => intro m j; rw [pow_succ, Module.End.mul_apply, ih]; simp [f', hf, pow_succ, mul_smul]
  have hr : ∀ i, rankSeq T i = ∑ j, (e j - i) := fun i ↦ by
    have hconj : f'.toLinearMap ∘ₗ (T - 1) ^ i =
        LinearMap.piMap (fun j ↦ DistribSMul.toLinearMap K (cyc K n (e j)) (x ^ i)) ∘ₗ f'.toLinearMap := by
      ext m j; simp [hfi]
    rw [rankSeq, ← finrank_range_eq_of_conj _ _ f' hconj, finrank_range_piMap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show x ^ i = op (AdjoinRoot.root (X ^ n : K[X]) ^ i) by rw [op_pow]]
    exact finrank_range_smul_cyc (he j).2
  simp only [blockCount, hr]; exact sum_tsub_count e hd

private lemma cyc_cast_eq {K : Type*} [Field K] {n : ℕ} {ι : Type*} (a : ι → ℕ)
    {i j : ι} {m : ℕ} (hij : i = j) (h1 : a i = m) (h2 : m = a j) (v : ∀ k, cyc K n (a k)) :
    (h2 ▸ (h1 ▸ v i : cyc K n m) : cyc K n (a j)) = v j := by subst hij; subst h1; rfl

public section

variable {K M N M' N' : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']

/-- Two unipotent endomorphisms on finite-dimensional spaces with identical `blockCount` are conjugate. -/
theorem exists_linearEquiv_of_blockCount_eq [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g)
    (hbc : ∀ d, blockCount f d = blockCount g d) :
    ∃ e : M ≃ₗ[K] N, ∀ x, e (f x) = g (e x) := by
  classical
  set n := max (finrank K M) (finrank K N)
  have hfn : (f - 1) ^ n = 0 := by
    rw [← Nat.sub_add_cancel (le_max_left (finrank K M) (finrank K N)), pow_add,
      sub_one_pow_finrank_of_isUnipotent hf, mul_zero]
  have hgn : (g - 1) ^ n = 0 := by
    rw [← Nat.sub_add_cancel (le_max_right (finrank K M) (finrank K N)), pow_add,
      sub_one_pow_finrank_of_isUnipotent hg, mul_zero]
  obtain ⟨k₁, a, e₁, ha, hfe₁, hc₁⟩ := exists_cyc_decomp f hfn
  obtain ⟨k₂, b, e₂, hb, hge₂, hc₂⟩ := exists_cyc_decomp g hgn
  have hcard : ∀ d : ℕ, Fintype.card {j : Fin k₁ // a j = d} = Fintype.card {j : Fin k₂ // b j = d} := fun d ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [Finset.filter_eq_empty_iff.mpr fun j _ ↦ (ha j).1.ne',
            Finset.filter_eq_empty_iff.mpr fun j _ ↦ (hb j).1.ne']
    · rw [← hc₁ d hd, ← hc₂ d hd, hbc d]
  let φ := fun d ↦ Fintype.equivOfCardEq (hcard d)
  let σ : Fin k₁ ≃ Fin k₂ :=
    (Equiv.sigmaFiberEquiv a).symm.trans ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv b))
  have hσ : ∀ j, b (σ j) = a j := fun j ↦ (φ (a j) ⟨j, rfl⟩).2
  have hσ' : ∀ j, a (σ.symm j) = b j := fun j ↦ by simpa using (hσ (σ.symm j)).symm
  let e₁' := e₁.trans (DirectSum.linearEquivFunOnFintype K _ _)
  let e₂' := e₂.trans (DirectSum.linearEquivFunOnFintype K _ _)
  let eMid : (∀ j, cyc K n (a j)) ≃ₗ[K] (∀ j, cyc K n (b j)) :=
    { toFun := fun v j ↦ hσ' j ▸ v (σ.symm j)
      invFun := fun w j ↦ (hσ j).symm ▸ w (σ j)
      map_add' := fun u v ↦ funext fun j ↦ by cases hσ' j; rfl
      map_smul' := fun c v ↦ funext fun j ↦ by cases hσ' j; rfl
      left_inv := fun v ↦ funext fun j ↦ cyc_cast_eq a (σ.symm_apply_apply j) (hσ' (σ j)) (hσ j).symm v
      right_inv := fun w ↦ funext fun j ↦ cyc_cast_eq b (σ.apply_symm_apply j) (hσ (σ.symm j)).symm (hσ' j) w }
  refine ⟨e₁'.trans (eMid.trans e₂'.symm), fun x ↦ ?_⟩
  have hsub : (e₁'.trans (eMid.trans e₂'.symm)) ((f - 1) x) = (g - 1) ((e₁'.trans (eMid.trans e₂'.symm)) x) := by
    apply e₂'.injective; funext j
    have hf1 : e₁' ((f - 1) x) (σ.symm j) = op (AdjoinRoot.root (X ^ n : K[X])) • e₁' x (σ.symm j) := by
      simp [e₁', hfe₁]
    have hg1 : ∀ y, e₂' ((g - 1) y) j = op (AdjoinRoot.root (X ^ n : K[X])) • e₂' y j := fun y ↦ by
      simp [e₂', hge₂]
    simp only [LinearEquiv.trans_apply, e₂'.apply_symm_apply, hg1]
    change hσ' j ▸ (e₁' ((f - 1) x) (σ.symm j)) = op (AdjoinRoot.root (X ^ n : K[X])) • (hσ' j ▸ e₁' x (σ.symm j))
    rw [hf1]; cases hσ' j; rfl
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at hsub
  exact sub_eq_sub_iff_add_eq_add.mp hsub |> fun h ↦ by simpa using h

/-- Every unipotent endomorphism is conjugate to a finite direct sum of positive-size Jordan blocks. -/
theorem exists_piMap_jordanBlock [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) :
    ∃ (k : ℕ) (a : Fin k → ℕ) (e : M ≃ₗ[K] ∀ i, Fin (a i) → K),
      (∀ i, 0 < a i) ∧
      (∀ x, e (f x) = LinearMap.piMap (fun i ↦ jordanBlock K (a i)) (e x)) ∧
      ∀ d, 0 < d → blockCount f d = (Finset.univ.filter fun i ↦ a i = d).card := by
  classical
  obtain ⟨k, a, _, ha, _, hcard⟩ := exists_cyc_decomp f (sub_one_pow_finrank_of_isUnipotent hf)
  have hbc : ∀ d, blockCount f d = blockCount (LinearMap.piMap fun i ↦ jordanBlock K (a i)) d := fun d ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [hcard d hd, blockCount_piMap, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [blockCount_jordanBlock K (ha i).1]; split_ifs <;> simp_all [eq_comm]
  obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq hf
    (isUnipotent_piMap fun i ↦ isUnipotent_jordanBlock K (a i)) hbc
  exact ⟨k, a, e, fun i ↦ (ha i).1, he, hcard⟩

/-- Jordan normal form for `(f - 1) ^ n = 0`: every block satisfies `0 < a i ≤ n`. -/
theorem exists_piMap_jordanBlock_of_pow_eq_zero [FiniteDimensional K M]
    {f : Module.End K M} {n : ℕ} (hpow : (f - 1) ^ n = 0) :
    ∃ (k : ℕ) (a : Fin k → ℕ) (e : M ≃ₗ[K] ∀ i, Fin (a i) → K),
      (∀ i, 0 < a i ∧ a i ≤ n) ∧
      (∀ x, e (f x) = LinearMap.piMap (fun i ↦ jordanBlock K (a i)) (e x)) ∧
      ∀ d, 0 < d → blockCount f d = (Finset.univ.filter fun i ↦ a i = d).card := by
  obtain ⟨k, a, e, hapos, he, hcard⟩ := exists_piMap_jordanBlock (K := K) ⟨n, hpow⟩
  refine ⟨k, a, e, fun i ↦ ⟨hapos i, ?_⟩, he, hcard⟩
  by_contra hgt
  have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hpow (not_le.mp hgt)
  rw [hcard (a i) (hapos i)] at h0
  exact absurd (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩) (by omega)

/-- Nilpotent Jordan normal form: any `D` with `D ^ n = 0` is conjugate to `⨁ shift K (a i)` (`1 ≤ a i ≤ n`). -/
theorem exists_piMap_shift_of_pow_eq_zero [FiniteDimensional K M]
    {D : Module.End K M} {n : ℕ} (hD : D ^ n = 0) :
    ∃ (k : ℕ) (a : Fin k → ℕ) (e : M ≃ₗ[K] ∀ i, Fin (a i) → K),
      (∀ i, 0 < a i ∧ a i ≤ n) ∧
      (∀ x, e (D x) = LinearMap.piMap (fun i ↦ shift K (a i)) (e x)) := by
  obtain ⟨k, a, e, ha, he, _⟩ := exists_piMap_jordanBlock_of_pow_eq_zero (f := 1 + D) (by simpa using hD)
  refine ⟨k, a, e, ha, fun x ↦ ?_⟩
  have h1 := he x
  simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h1
  have h2 : LinearMap.piMap (fun i ↦ jordanBlock K (a i)) (e x) =
      e x + LinearMap.piMap (fun i ↦ shift K (a i)) (e x) := by funext i; simp [jordanBlock]
  rw [h2] at h1; exact add_left_cancel h1

/-- Extract a single `J_d` direct summand whenever `0 < blockCount f d`. -/
theorem exists_prodMap_jordanBlock_of_blockCount_pos [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) {d : ℕ} (hd : 0 < blockCount f d) :
    ∃ (R : Type _) (_ : AddCommGroup R) (_ : Module K R) (_ : FiniteDimensional K R)
      (g : Module.End K R) (e : M ≃ₗ[K] (Fin d → K) × R),
      IsUnipotent g ∧ ∀ x, e (f x) = LinearMap.prodMap (jordanBlock K d) g (e x) := by
  classical
  have hd_pos : 0 < d := by by_contra h; rw [show d = 0 by omega] at hd; simp at hd
  obtain ⟨k, a, e0, ha, he0, hcard⟩ := exists_piMap_jordanBlock hf
  rw [hcard d hd_pos] at hd
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hd
  have hai0 : a i0 = d := (Finset.mem_filter.mp hi0).2
  let R := ∀ j : {j : Fin k // j ≠ i0}, Fin (a j.1) → K
  let g : Module.End K R := LinearMap.piMap fun j ↦ jordanBlock K (a j.1)
  let eSplit : (∀ i : Fin k, Fin (a i) → K) ≃ₗ[K] (Fin d → K) × R :=
    { toFun := fun v ↦ (hai0 ▸ v i0, fun j ↦ v j.1)
      invFun := fun p i ↦ if h : i = i0 then (h ▸ (hai0.symm ▸ p.1)) else p.2 ⟨i, h⟩
      map_add' := fun u v ↦ Prod.ext (by cases hai0; rfl) rfl
      map_smul' := fun c v ↦ Prod.ext (by cases hai0; rfl) rfl
      left_inv := fun v ↦ funext fun i ↦ by by_cases h : i = i0 <;> (try subst h; cases hai0); simp [h]
      right_inv := fun ⟨u, w⟩ ↦ Prod.ext (by cases hai0; simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  refine ⟨R, inferInstance, inferInstance, inferInstance, g, e0.trans eSplit,
    isUnipotent_piMap fun j ↦ isUnipotent_jordanBlock K (a j.1), fun x ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, he0]
  refine Prod.ext ?_ (funext fun j ↦ rfl)
  change hai0 ▸ jordanBlock K (a i0) (e0 x i0) = jordanBlock K d (hai0 ▸ e0 x i0)
  cases hai0; rfl

/-- Block-matrix extraction for a `NilpMod` morphism between `Pi` direct sums of shifts. -/
def piBlockHom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {a : ι → ℕ} {b : κ → ℕ}
    (f : (∀ i, Fin (a i) → K) →ₗ[K] (∀ j, Fin (b j) → K)) (j : κ) (i : ι) :
    (Fin (a i) → K) →ₗ[K] (Fin (b j) → K) :=
  (LinearMap.proj j).comp (f.comp (LinearMap.single K (fun i ↦ Fin (a i) → K) i))

theorem piBlockHom_intertwine {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {a : ι → ℕ} {b : κ → ℕ}
    {f : (∀ i, Fin (a i) → K) →ₗ[K] (∀ j, Fin (b j) → K)}
    (hf : ∀ v, f (LinearMap.piMap (fun i ↦ shift K (a i)) v) =
      LinearMap.piMap (fun j ↦ shift K (b j)) (f v)) (j : κ) (i : ι) (x : Fin (a i) → K) :
    piBlockHom f j i (shift K (a i) x) = shift K (b j) (piBlockHom f j i x) := by
  have h1 := congr_fun (hf (Pi.single i x)) j
  have hs : LinearMap.piMap (fun l ↦ shift K (a l)) (Pi.single i x) = Pi.single i (shift K (a i) x) := by
    funext l; by_cases h : l = i <;> simp [h]
  simpa [piBlockHom, hs] using h1

theorem piBlockHom_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {a : ι → ℕ} {b : κ → ℕ}
    (f : (∀ i, Fin (a i) → K) →ₗ[K] (∀ j, Fin (b j) → K)) (v : ∀ i, Fin (a i) → K) (j : κ) :
    f v j = ∑ i, piBlockHom f j i (v i) := by
  have hv : v = ∑ i, Pi.single i (v i) := by funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  rfl

/-- Tensor-product `blockCount` invariance under conjugacy of both factors. -/
theorem blockCount_tensor_conj [FiniteDimensional K M] [FiniteDimensional K N]
    [FiniteDimensional K M'] [FiniteDimensional K N']
    {f : Module.End K M} {f' : Module.End K M'} {g : Module.End K N} {g' : Module.End K N'}
    (eM : M ≃ₗ[K] M') (heM : ∀ x, eM (f x) = f' (eM x))
    (eN : N ≃ₗ[K] N') (heN : ∀ y, eN (g y) = g' (eN y)) (d : ℕ) :
    blockCount (TensorProduct.map f g) d = blockCount (TensorProduct.map f' g') d :=
  blockCount_conj _ _ (TensorProduct.congr eM eN) (fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n => simp [heM, heN]
    | add x y hx hy => simp [map_add, hx, hy]) d

theorem blockCount_tensor_congr [FiniteDimensional K M] [FiniteDimensional K N]
    [FiniteDimensional K M'] [FiniteDimensional K N']
    {f : Module.End K M} {f' : Module.End K M'} {g : Module.End K N} {g' : Module.End K N'}
    (hf : IsUnipotent f) (hf' : IsUnipotent f') (hg : IsUnipotent g) (hg' : IsUnipotent g')
    (h1 : ∀ c, blockCount f c = blockCount f' c) (h2 : ∀ c, blockCount g c = blockCount g' c)
    (d : ℕ) : blockCount (TensorProduct.map f g) d = blockCount (TensorProduct.map f' g') d := by
  obtain ⟨eM, heM⟩ := exists_linearEquiv_of_blockCount_eq hf hf' h1
  obtain ⟨eN, heN⟩ := exists_linearEquiv_of_blockCount_eq hg hg' h2
  exact blockCount_tensor_conj eM heM eN heN d

theorem blockCount_tensor_comm [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (d : ℕ) :
    blockCount (TensorProduct.map f g) d = blockCount (TensorProduct.map g f) d :=
  blockCount_conj _ _ (TensorProduct.comm K M N) (fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n => rfl
    | add x y hx hy => simp [map_add, hx, hy]) d

theorem blockCount_tensor_piMap_right [FiniteDimensional K M] {ι : Type*} [Fintype ι]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    [∀ i, FiniteDimensional K (P i)] (f : Module.End K M) (g : ∀ i, Module.End K (P i)) (d : ℕ) :
    blockCount (TensorProduct.map f (LinearMap.piMap g)) d =
      ∑ i, blockCount (TensorProduct.map f (g i)) d := by
  let e1 : M ⊗[K] (∀ i, P i) ≃ₗ[K] M ⊗[K] (⨁ i, P i) :=
    TensorProduct.congr (LinearEquiv.refl K M) (DirectSum.linearEquivFunOnFintype K _ _).symm
  let e2 : M ⊗[K] (⨁ i, P i) ≃ₗ[K] ⨁ i, (M ⊗[K] P i) :=
    TensorProduct.directSumRight K M P
  let e3 : (⨁ i, (M ⊗[K] P i)) ≃ₗ[K] ∀ i, (M ⊗[K] P i) :=
    DirectSum.linearEquivFunOnFintype K _ _
  let eTot := e1.trans (e2.trans e3)
  rw [blockCount_conj _ (LinearMap.piMap fun i ↦ TensorProduct.map f (g i)) eTot (fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m v => funext i; simp [eTot, e1, e2, e3]
    | add x y hx hy => simp [map_add, hx, hy]) d, blockCount_piMap]

theorem blockCount_tensor_piMap_left [FiniteDimensional K N] {ι : Type*} [Fintype ι]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    [∀ i, FiniteDimensional K (P i)] (f : ∀ i, Module.End K (P i)) (g : Module.End K N) (d : ℕ) :
    blockCount (TensorProduct.map (LinearMap.piMap f) g) d =
      ∑ i, blockCount (TensorProduct.map (f i) g) d := by
  rw [blockCount_tensor_comm, blockCount_tensor_piMap_right]
  exact Finset.sum_congr rfl fun i _ ↦ blockCount_tensor_comm g (f i) d

theorem blockCount_tensor_prodMap_right [FiniteDimensional K M] [FiniteDimensional K N]
    [FiniteDimensional K N'] (f : Module.End K M) (g₁ : Module.End K N) (g₂ : Module.End K N')
    (d : ℕ) :
    blockCount (TensorProduct.map f (LinearMap.prodMap g₁ g₂)) d =
      blockCount (TensorProduct.map f g₁) d + blockCount (TensorProduct.map f g₂) d := by
  rw [blockCount_conj _ (LinearMap.prodMap (TensorProduct.map f g₁) (TensorProduct.map f g₂))
    (TensorProduct.prodRight K K M N N') (fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul m p => rfl
      | add x y hx hy => simp [map_add, hx, hy]) d, blockCount_prodMap]

theorem blockCount_tensor_prodMap_left [FiniteDimensional K M] [FiniteDimensional K M']
    [FiniteDimensional K N] (f₁ : Module.End K M) (f₂ : Module.End K M') (g : Module.End K N)
    (d : ℕ) :
    blockCount (TensorProduct.map (LinearMap.prodMap f₁ f₂) g) d =
      blockCount (TensorProduct.map f₁ g) d + blockCount (TensorProduct.map f₂ g) d := by
  rw [blockCount_tensor_comm, blockCount_tensor_prodMap_right,
    blockCount_tensor_comm, blockCount_tensor_comm]

/-- Induction principle reducing any conjugation- and direct-sum-invariant property of unipotent
operators to individual Jordan blocks `J_d`. -/
theorem unipotent_induction_jordanBlock (P : ∀ {V : Type*} [AddCommGroup V] [Module K V]
      [FiniteDimensional K V], Module.End K V → Prop)
    (hconj : ∀ {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {f : Module.End K V} {g : Module.End K W} (e : V ≃ₗ[K] W),
      (∀ x, e (f x) = g (e x)) → P g → P f)
    (hpi : ∀ {k : ℕ} (a : Fin k → ℕ), (∀ i, P (jordanBlock K (a i))) →
      P (LinearMap.piMap fun i ↦ jordanBlock K (a i)))
    (hJ : ∀ d, 0 < d → P (jordanBlock K d))
    [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) : P f := by
  obtain ⟨k, a, e, ha, he, _⟩ := exists_piMap_jordanBlock hf
  exact hconj e he (hpi a fun i ↦ hJ (a i) (ha i))

theorem isUnipotent_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M} (hf : IsUnipotent f) : IsUnipotent (f ^ p) := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, ?_⟩
  have hsub : f ^ p - 1 = (f - 1) ^ p := by simpa [pow_one] using (sub_one_pow_prime_pow p f 1).symm
  rw [hsub, ← pow_mul, mul_comm, pow_mul, hm, zero_pow (Fact.out : p.Prime).ne_zero]

theorem rankSeq_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    (f : Module.End K M) (j : ℕ) : rankSeq (f ^ p) j = rankSeq f (p * j) := by
  have hsub : f ^ p - 1 = (f - 1) ^ p := by simpa [pow_one] using (sub_one_pow_prime_pow p f 1).symm
  rw [rankSeq, rankSeq, hsub, ← pow_mul]

theorem rankSeq_jordanBlock_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] (d j : ℕ) :
    rankSeq ((jordanBlock K d) ^ p) j = d - p * j := by
  rw [rankSeq_pow_prime p, rankSeq_jordanBlock]

theorem blockCount_jordanBlock_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    blockCount ((jordanBlock K d) ^ p) k =
      (if k = d / p + 1 then d % p else 0) + (if k = d / p then p - d % p else 0) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdiv := Nat.div_add_mod d p
  have hmod := Nat.mod_lt d hp
  simp only [blockCount, rankSeq_jordanBlock_pow_prime]
  by_cases h1 : k = d / p + 1
  · subst h1
    have hne : d / p + 1 ≠ d / p := by omega
    simp only [↓reduceIte, hne, add_zero]
    have hA : p * (d / p + 1 - 1) = p * (d / p) := by congr 1; omega
    have hB : d ≤ p * (d / p + 1) := by nlinarith
    have hC : d ≤ p * (d / p + 1 + 1) := by nlinarith
    rw [hA, Nat.sub_eq_zero_of_le hB, Nat.sub_eq_zero_of_le hC]; omega
  · by_cases h2 : k = d / p
    · subst h2
      simp only [h1, ↓reduceIte, zero_add]
      have hA : p * (d / p - 1) ≤ d := by nlinarith
      have hB : p * (d / p) ≤ d := by nlinarith
      have hC : d ≤ p * (d / p + 1) := by nlinarith
      rw [Nat.sub_eq_zero_of_le hC]
      have hsub1 : p * (d / p) - p * (d / p - 1) = p := by
        rw [← Nat.mul_sub_left_distrib, show d / p - (d / p - 1) = 1 by omega, mul_one]
      omega
    · simp only [h1, h2, ↓reduceIte, add_zero]
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · have hA : p * (k - 1) ≤ d := by nlinarith
        have hB : p * k ≤ d := by nlinarith
        have hC : p * (k + 1) ≤ d := by nlinarith
        have s1 : p * k - p * (k - 1) = p := by
          rw [← Nat.mul_sub_left_distrib, show k - (k - 1) = 1 by omega, mul_one]
        have s2 : p * (k + 1) - p * k = p := by
          rw [← Nat.mul_sub_left_distrib, show k + 1 - k = 1 by omega, mul_one]
        omega
      · have hge2 : d / p + 2 ≤ k := by omega
        have hA : d ≤ p * (k - 1) := by nlinarith
        have hB : d ≤ p * k := by nlinarith
        have hC : d ≤ p * (k + 1) := by nlinarith
        rw [Nat.sub_eq_zero_of_le hA, Nat.sub_eq_zero_of_le hB, Nat.sub_eq_zero_of_le hC]

end

end JordanCore
