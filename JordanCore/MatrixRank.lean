module

public import JordanCore.Basic
public import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce
import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis

set_option linter.style.header false

/-!
# JordanCore.MatrixRank

Computable exact-rank and Jordan-block certificates via `TauCeti`'s Gauss–Jordan elimination
(`TauCeti.length_rowReduce_ofFn`), plus base-change invariance of `rankSeq` and `blockCount`.
-/

namespace JordanCore

open Module
open scoped TensorProduct

private noncomputable def prodBaseChangeEquiv (K₀ K U V : Type*) [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup U] [Module K₀ U] [AddCommGroup V] [Module K₀ V] :
    ((K ⊗[K₀] U) × (K ⊗[K₀] V)) ≃ₗ[K] (K ⊗[K₀] (U × V)) :=
  (TensorProduct.prodRight K₀ K K U V).symm

public section

variable {F : Type*} [Field F] [DecidableEq F]

/-- Rank of a finite matrix equals the length of `TauCeti.rowReduce`. -/
theorem matrix_rank_eq_rowReduce_length {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank = (TauCeti.rowReduce (List.ofFn A)).length :=
  (TauCeti.length_rowReduce_ofFn A).symm

/-- `rankSeq (1 + A.toLin') j = (A ^ j).rank`. -/
theorem rankSeq_one_add_toLin' {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (j : ℕ) :
    rankSeq (1 + Matrix.toLin' A) j = (A ^ j).rank := by
  rw [rankSeq, add_sub_cancel_left, ← map_pow (Matrix.toLin'AlgEquiv' (R := F) (n := Fin n)),
    Matrix.rank]
  rfl

/-- Computable rank sequence of `1 + A.toLin'` via Gauss–Jordan elimination. -/
theorem rankSeq_one_add_toLin'_eq_rowReduce {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (j : ℕ) :
    rankSeq (1 + Matrix.toLin' A) j = (TauCeti.rowReduce (List.ofFn (A ^ j))).length := by
  rw [rankSeq_one_add_toLin', matrix_rank_eq_rowReduce_length]

/-- Computable Jordan block count of `1 + A.toLin'` via Gauss–Jordan elimination. -/
theorem blockCount_one_add_toLin'_eq_rowReduce {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (d : ℕ) :
    blockCount (1 + Matrix.toLin' A) d =
      ((TauCeti.rowReduce (List.ofFn (A ^ (d - 1)))).length -
        (TauCeti.rowReduce (List.ofFn (A ^ d))).length) -
      ((TauCeti.rowReduce (List.ofFn (A ^ d))).length -
        (TauCeti.rowReduce (List.ofFn (A ^ (d + 1)))).length) := by
  simp only [blockCount, rankSeq_one_add_toLin'_eq_rowReduce]

/-- Transfer `rankSeq` of `1 + D` to its matrix in any finite basis `b`. -/
theorem rankSeq_one_add_eq_matrix_rank {M : Type*} [AddCommGroup M] [Module F M] {n : ℕ}
    (b : Module.Basis (Fin n) F M) (D : Module.End F M) (j : ℕ) :
    rankSeq (1 + D) j = ((LinearMap.toMatrix b b D) ^ j).rank := by
  rw [← rankSeq_one_add_toLin']
  refine rankSeq_conj (1 + D) (1 + Matrix.toLin' (LinearMap.toMatrix b b D)) b.equivFun ?_ j
  intro x; simp [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply]

/-- Computable `rankSeq` of `1 + D` in basis `b` via `TauCeti.rowReduce`. -/
theorem rankSeq_one_add_eq_rowReduce {M : Type*} [AddCommGroup M] [Module F M] {n : ℕ}
    (b : Module.Basis (Fin n) F M) (D : Module.End F M) (j : ℕ) :
    rankSeq (1 + D) j = (TauCeti.rowReduce (List.ofFn ((LinearMap.toMatrix b b D) ^ j))).length := by
  rw [rankSeq_one_add_eq_matrix_rank b D j, matrix_rank_eq_rowReduce_length]

/-- Extension of scalars along a field extension preserves the rank of a linear map. -/
theorem finrank_range_baseChange {K₀ K M₀ N₀ : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup M₀] [Module K₀ M₀] [FiniteDimensional K₀ M₀]
    [AddCommGroup N₀] [Module K₀ N₀] [FiniteDimensional K₀ N₀]
    (g : M₀ →ₗ[K₀] N₀) :
    finrank K (LinearMap.range (g.baseChange K)) = finrank K₀ (LinearMap.range g) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range g)
  let eM := Submodule.prodEquivOfIsCompl C (LinearMap.ker g) hC.symm
  let eN := Submodule.prodEquivOfIsCompl (LinearMap.range g) D hD
  have hC_inj : Function.Injective (g.comp C.subtype) := by
    rw [injective_iff_map_eq_zero]; rintro ⟨c, hc⟩ hgc
    have hmem : c ∈ LinearMap.ker g ⊓ C := ⟨hgc, hc⟩
    rw [hC.disjoint.eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
  have hC_surj : Function.Surjective (g.rangeRestrict.comp C.subtype) := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp (hC.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ _)
    exact ⟨⟨c, hc⟩, Subtype.ext (by simp [LinearMap.mem_ker.mp hk])⟩
  let isoC : C ≃ₗ[K₀] LinearMap.range g :=
    LinearEquiv.ofBijective (g.rangeRestrict.comp C.subtype)
      ⟨fun _ _ h ↦ hC_inj (congrArg Subtype.val h), hC_surj⟩
  let eM_K := (prodBaseChangeEquiv K₀ K C (LinearMap.ker g)).trans (eM.baseChange K₀ K _ _)
  let eN_K := (prodBaseChangeEquiv K₀ K (LinearMap.range g) D).trans (eN.baseChange K₀ K _ _)
  let model : ((K ⊗[K₀] C) × (K ⊗[K₀] LinearMap.ker g)) →ₗ[K]
      ((K ⊗[K₀] LinearMap.range g) × (K ⊗[K₀] D)) :=
    LinearMap.prodMap (isoC.baseChange K₀ K _ _).toLinearMap 0
  have hconj : eN_K.toLinearMap.comp model = (g.baseChange K).comp eM_K.toLinearMap := by
    ext ⟨x, y⟩
    have hx : eN_K (model (x, 0)) = (g.baseChange K) (eM_K (x, 0)) := by
      induction x using TensorProduct.inductionOn with
      | tmul a c =>
        simp only [model, LinearMap.prodMap_apply, map_zero, eN_K, eM_K, prodBaseChangeEquiv,
          LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
        congr 1; change eN (isoC c, 0) = g (eM (c, 0))
        simp [eN, eM, isoC]
      | add u v hu hv =>
        have h1 : (u + v, (0 : K ⊗[K₀] LinearMap.ker g)) = (u, 0) + (v, 0) := by simp
        rw [h1, map_add, map_add, map_add, map_add, hu, hv]
    have hy : eN_K (model (0, y)) = (g.baseChange K) (eM_K (0, y)) := by
      induction y using TensorProduct.inductionOn with
      | tmul a k =>
        simp only [model, LinearMap.prodMap_apply, map_zero, eM_K, prodBaseChangeEquiv,
          LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
        have hg0 : g (eM (0, k)) = 0 := by
          change g (0 + k.1) = 0; rw [zero_add, LinearMap.mem_ker.mp k.2]
        rw [hg0, TensorProduct.tmul_zero]
      | add u v hu hv =>
        have h1 : ((0 : K ⊗[K₀] C), u + v) = (0, u) + (0, v) := by simp
        rw [h1, map_add, map_add, map_add, map_add, hu, hv]
    have hs : (x, y) = (x, 0) + (0, y) := by simp
    change eN_K (model (x, y)) = (g.baseChange K) (eM_K (x, y))
    rw [hs, map_add, map_add, map_add, map_add, hx, hy]
  have hrm : LinearMap.range (g.baseChange K) = Submodule.map eN_K.toLinearMap (LinearMap.range model) := by
    rw [← LinearMap.range_comp, hconj, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr eM_K.surjective)]
  rw [hrm, LinearEquiv.finrank_map_eq]
  have hmod_r : finrank K (LinearMap.range model) = finrank K (K ⊗[K₀] LinearMap.range g) := by
    let eR : (K ⊗[K₀] LinearMap.range g) ≃ₗ[K] LinearMap.range model :=
      LinearEquiv.ofBijective
        { toFun := fun v ↦ ⟨(v, 0), ⟨((isoC.baseChange K₀ K _ _).symm v, 0), by simp [model]⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp)
          map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
        ⟨fun _ _ h ↦ (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).1,
         fun ⟨_, ⟨⟨a, b⟩, hab⟩⟩ ↦ ⟨(isoC.baseChange K₀ K _ _) a, Subtype.ext (by simpa [model] using hab)⟩⟩
    exact eR.finrank_eq.symm
  rw [hmod_r, Module.finrank_baseChange]

/-- Base-change invariance of `rankSeq` for any endomorphism. -/
theorem rankSeq_baseChange {K₀ K M₀ : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup M₀] [Module K₀ M₀] [FiniteDimensional K₀ M₀]
    (f : Module.End K₀ M₀) (j : ℕ) :
    rankSeq (f.baseChange K) j = rankSeq f j := by
  have hpow : (f.baseChange K - 1) ^ j = ((f - 1) ^ j).baseChange K := by
    have h1 : f.baseChange K - 1 = (f - 1).baseChange K := by
      ext z; induction z using TensorProduct.inductionOn with
      | tmul a m => simp [TensorProduct.tmul_sub]
      | add x y hx hy => simp [map_add, hx, hy]
    rw [h1]; induction j with
    | zero => ext z; induction z using TensorProduct.inductionOn with
      | tmul a m => simp
      | add x y hx hy => simp [map_add, hx, hy]
    | succ j ih =>
      rw [pow_succ', ih, pow_succ']; ext z; induction z using TensorProduct.inductionOn with
      | tmul a m => simp
      | add x y hx hy => simp [map_add, hx, hy]
  rw [rankSeq, hpow, finrank_range_baseChange]; rfl

/-- Base-change invariance of `blockCount` for any endomorphism. -/
theorem blockCount_baseChange {K₀ K M₀ : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup M₀] [Module K₀ M₀] [FiniteDimensional K₀ M₀]
    (f : Module.End K₀ M₀) (d : ℕ) :
    blockCount (f.baseChange K) d = blockCount f d := by
  simp only [blockCount, rankSeq_baseChange]

/-- Matrix base-change invariance of `rankSeq` along any ring homomorphism `φ : K₀ →+* K`. -/
theorem rankSeq_mapMatrix {K₀ K : Type*} [Field K₀] [Field K] (φ : K₀ →+* K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K₀) (j : ℕ) :
    rankSeq (Matrix.toLin' (A.map φ)) j = rankSeq (Matrix.toLin' A) j := by
  letI : Algebra K₀ K := φ.toAlgebra
  let e : (K ⊗[K₀] (Fin n → K₀)) ≃ₗ[K] (Fin n → K) :=
    (TensorProduct.piScalarRight K₀ K K (Fin n)).trans
      (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.rid K₀ K |> fun r ↦
        { toFun := fun z ↦ r z, invFun := fun c ↦ c ⊗ₜ[K₀] 1
          map_add' := fun _ _ ↦ map_add r _ _
          map_smul' := fun c z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul a b => simp [r, smul_eq_mul, mul_assoc]
            | add x y hx hy => simp [map_add, hx, hy]
          left_inv := fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul a b => simp [r, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
            | add x y hx hy => simp [map_add, hx, hy]
          right_inv := fun c ↦ by simp [r] })
  have he : ∀ z, e ((Matrix.toLin' A).baseChange K z) = Matrix.toLin' (A.map φ) (e z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      funext i; simp only [e, LinearMap.baseChange_tmul, LinearEquiv.trans_apply,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
      simp [Finset.mul_sum, Algebra.smul_def, mul_left_comm]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [← rankSeq_baseChange (K := K) (Matrix.toLin' A) j, rankSeq_conj _ _ e he]

end

end JordanCore
