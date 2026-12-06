module

public import JordanCore.Defs
public import JordanCore.PolySym
public import Mathlib.LinearAlgebra.Determinant
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.TensorJordan
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Barrier: Failure of `(SPLIT)` on the `SL_2`-Tilting Module `T(p)`

Formalizes the `(SPLIT)` counterexample (`results/half-spin-oddp-ar-referee.md` §3.3) on top of
`JordanCore.PolySym` (`PolyDeg K (Fin 2)` and `symPowerEquivPolyDeg`):
* `symContract`, `symIncl`, `symContract_comp_symIncl`: Euler identity `π ∘ ι = (n + 2) • id`.
* `blockCount_symMap_pred_jordanBlock_two`: `Sym^(p - 1)(J_2) ≅ J_p` in characteristic `p`.
* `splitRho`, `barrier_SPLIT_counterexample`: on `T(p) = Sym^(p - 1)(K^2) ⊗ K^2`, `x = 1 + ρ`
  commutes with all of `SL_2(K)`, has `(x - 1)^2 = 0`, `x^p = 1`, Jordan type `2 J_1 ⊕ (p - 1) J_2`,
  and `sdim p x = 4 ≠ 0 = sdim p 1`, while `u_T = Sym^(p - 1)(J_2) ⊗ J_2 ∈ I_p`.
-/

namespace OddPBarriers

open Module JordanCore MvPolynomial
open scoped TensorProduct

section PrivatePolyModel

variable {K : Type} [Field K]

private lemma pderiv_isHomogeneous {n : ℕ} (i : Fin 2) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsHomogeneous (n + 1)) : (MvPolynomial.pderiv i f).IsHomogeneous n := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hwt := hf (left_ne_zero_of_mul hm)
  simp only [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Pi.one_apply,
    smul_eq_mul, mul_one, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hwt ⊢
  omega

private lemma euler_identity_fin2 {n : ℕ} (f : PolyDeg K (Fin 2) n) :
    MvPolynomial.X 0 * MvPolynomial.pderiv 0 f.1 +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 f.1 = (n : K) • f.1 := by
  conv_lhs => rw [f.1.as_sum]
  conv_rhs => rw [f.1.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.X_mul_pderiv_monomial, ← add_nsmul]
  have hwt := f.2 (MvPolynomial.mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Fin.sum_univ_two, Pi.one_apply, smul_eq_mul, mul_one] at hwt
  rw [hwt, ← Nat.cast_smul_eq_nsmul K]

private noncomputable def polyContract (K : Type) [Field K] (n : ℕ) :
    PolyDeg K (Fin 2) (n + 1) ⊗[K] (Fin 2 → K) →ₗ[K] PolyDeg K (Fin 2) n :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun f v ↦ ⟨v 0 • MvPolynomial.pderiv 1 f.1 - v 1 • MvPolynomial.pderiv 0 f.1,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (pderiv_isHomogeneous 1 f.2))
        (Submodule.smul_mem _ _ (pderiv_isHomogeneous 0 f.2))⟩)
    (fun f₁ f₂ v ↦ Subtype.ext (by simp [map_add, smul_add]; abel))
    (fun c f v ↦ Subtype.ext (by simp [map_smul, smul_sub, smul_comm c]))
    (fun f v₁ v₂ ↦ Subtype.ext (by simp [add_smul]; abel))
    (fun c f v ↦ Subtype.ext (by simp [smul_sub, mul_smul]))

private noncomputable def polyIncl (K : Type) [Field K] (n : ℕ) :
    PolyDeg K (Fin 2) n →ₗ[K] PolyDeg K (Fin 2) (n + 1) ⊗[K] (Fin 2 → K) where
  toFun f :=
    (⟨MvPolynomial.X 1 * f.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul f.2⟩ :
        PolyDeg K (Fin 2) (n + 1)) ⊗ₜ[K] Pi.single 0 1 -
    (⟨MvPolynomial.X 0 * f.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul f.2⟩ :
        PolyDeg K (Fin 2) (n + 1)) ⊗ₜ[K] Pi.single 1 1
  map_add' f₁ f₂ := by
    have h1 : (⟨MvPolynomial.X 1 * (f₁.1 + f₂.1), by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul (f₁ + f₂).2⟩ :
        PolyDeg K (Fin 2) (n + 1)) =
      ⟨MvPolynomial.X 1 * f₁.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul f₁.2⟩ +
      ⟨MvPolynomial.X 1 * f₂.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul f₂.2⟩ :=
      Subtype.ext (mul_add _ _ _)
    have h0 : (⟨MvPolynomial.X 0 * (f₁.1 + f₂.1), by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul (f₁ + f₂).2⟩ :
        PolyDeg K (Fin 2) (n + 1)) =
      ⟨MvPolynomial.X 0 * f₁.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul f₁.2⟩ +
      ⟨MvPolynomial.X 0 * f₂.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul f₂.2⟩ :=
      Subtype.ext (mul_add _ _ _)
    change _ ⊗ₜ _ - _ ⊗ₜ _ = _
    rw [h1, h0, TensorProduct.add_tmul, TensorProduct.add_tmul]; abel
  map_smul' c f := by
    have h1 : (⟨MvPolynomial.X 1 * (c • f.1), by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul (c • f).2⟩ :
        PolyDeg K (Fin 2) (n + 1)) =
      c • ⟨MvPolynomial.X 1 * f.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul f.2⟩ :=
      Subtype.ext (mul_smul_comm c _ _)
    have h0 : (⟨MvPolynomial.X 0 * (c • f.1), by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul (c • f).2⟩ :
        PolyDeg K (Fin 2) (n + 1)) =
      c • ⟨MvPolynomial.X 0 * f.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul f.2⟩ :=
      Subtype.ext (mul_smul_comm c _ _)
    change _ ⊗ₜ _ - _ ⊗ₜ _ = c • _
    rw [h1, h0, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_sub]

private lemma polyContract_comp_polyIncl (n : ℕ) :
    (polyContract K n).comp (polyIncl K n) = ((n + 2 : ℕ) : K) • LinearMap.id := by
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, polyIncl, polyContract,
    LinearMap.coe_mk, AddHom.coe_mk, map_sub, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    Submodule.coe_sub, SetLike.val_smul]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne Fin.zero_ne_one,
    Pi.single_eq_of_ne Fin.zero_ne_one.symm, one_smul, zero_smul, sub_zero, zero_sub, sub_neg_eq_add,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul]
  have he := euler_identity_fin2 f
  have hcast : ((n + 2 : ℕ) : K) = (n : K) + 2 := by push_cast; rfl
  rw [hcast, add_smul, two_smul, ← he]; abel

private lemma polyIncl_injective (n : ℕ) : Function.Injective (polyIncl K n) := by
  let proj0 : PolyDeg K (Fin 2) (n + 1) ⊗[K] (Fin 2 → K) →ₗ[K] PolyDeg K (Fin 2) (n + 1) :=
    (TensorProduct.rid K _).toLinearMap.comp
      (TensorProduct.map LinearMap.id (LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 0))
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ Subtype.ext ?_
  have h1 := congrArg (fun x ↦ (proj0 x).1) hf
  simp only [proj0, polyIncl, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_sub,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.proj_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne Fin.zero_ne_one, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, one_smul, zero_smul, sub_zero, Submodule.coe_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (MvPolynomial.X_ne_zero (1 : Fin 2))

private lemma det_fin2_formula (g : Module.End K (Fin 2 → K)) :
    LinearMap.det g = g (Pi.single 0 1) 0 * g (Pi.single 1 1) 1 -
      g (Pi.single 1 1) 0 * g (Pi.single 0 1) 1 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun K (Fin 2)), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private lemma polyAct_X_fin2 (g : Module.End K (Fin 2 → K)) (i : Fin 2) :
    polyAct K g (MvPolynomial.X i) =
      g (Pi.single i 1) 0 • MvPolynomial.X 0 + g (Pi.single i 1) 1 • MvPolynomial.X 1 := by
  simp [polyAct, polyHom, Fin.sum_univ_two]

private lemma polyContract_naturality (n : ℕ) (g : Module.End K (Fin 2 → K))
    (z : PolyDeg K (Fin 2) (n + 1) ⊗[K] (Fin 2 → K)) :
    polyContract K n (TensorProduct.map (polyDegAct K g (n + 1)) g z) =
      LinearMap.det g • polyDegAct K g n (polyContract K n z) := by
  have hpoly : ∀ (f : MvPolynomial (Fin 2) K) (v : Fin 2 → K),
      g v 0 • MvPolynomial.pderiv 1 (polyAct K g f) - g v 1 • MvPolynomial.pderiv 0 (polyAct K g f) =
        LinearMap.det g • polyAct K g (v 0 • MvPolynomial.pderiv 1 f - v 1 • MvPolynomial.pderiv 0 f) := by
    intro f v
    have hgv : ∀ k : Fin 2, g v k = v 0 * g (Pi.single 0 1) k + v 1 * g (Pi.single 1 1) k := fun k ↦ by
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := funext fun j ↦ by fin_cases j <;> simp
      conv_lhs => rw [hv]
      simp [map_add, map_smul]
    induction f using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.pderiv_C, AlgHom.commutes]
    | add p q hp hq =>
      simp only [map_add, map_sub, map_smul, smul_add, smul_sub] at hp hq ⊢
      linear_combination hp + hq
    | mul_X p i ih =>
      have hX : g v 0 • MvPolynomial.pderiv 1 (polyAct K g (MvPolynomial.X i)) -
          g v 1 • MvPolynomial.pderiv 0 (polyAct K g (MvPolynomial.X i)) =
          LinearMap.det g • polyAct K g
            (v 0 • MvPolynomial.pderiv 1 (MvPolynomial.X i) -
              v 1 • MvPolynomial.pderiv 0 (MvPolynomial.X i)) := by
        fin_cases i <;>
          simp only [polyAct_X_fin2, map_add, map_smul, MvPolynomial.pderiv_X_self,
            MvPolynomial.pderiv_X_of_ne Fin.zero_ne_one,
            MvPolynomial.pderiv_X_of_ne Fin.zero_ne_one.symm, smul_zero, add_zero, zero_add,
            sub_zero, zero_sub, map_neg, map_one, det_fin2_formula, hgv] <;>
          simp only [Algebra.smul_def, map_mul, map_sub, map_add, map_neg] <;> ring
      simp only [map_mul, MvPolynomial.pderiv_mul, map_sub, map_add, map_smul, smul_add, smul_sub]
      calc g v 0 • (MvPolynomial.pderiv 1 (polyAct K g p) * polyAct K g (MvPolynomial.X i)) +
              g v 0 • (polyAct K g p * MvPolynomial.pderiv 1 (polyAct K g (MvPolynomial.X i))) -
            (g v 1 • (MvPolynomial.pderiv 0 (polyAct K g p) * polyAct K g (MvPolynomial.X i)) +
              g v 1 • (polyAct K g p * MvPolynomial.pderiv 0 (polyAct K g (MvPolynomial.X i))))
          = (g v 0 • MvPolynomial.pderiv 1 (polyAct K g p) -
              g v 1 • MvPolynomial.pderiv 0 (polyAct K g p)) * polyAct K g (MvPolynomial.X i) +
            polyAct K g p * (g v 0 • MvPolynomial.pderiv 1 (polyAct K g (MvPolynomial.X i)) -
              g v 1 • MvPolynomial.pderiv 0 (polyAct K g (MvPolynomial.X i))) := by
            simp only [Algebra.smul_def]; ring
        _ = _ := by
            rw [ih, hX]; simp only [map_sub, map_smul, Algebra.smul_def]; ring
  induction z using TensorProduct.inductionOn with
  | tmul f v => exact Subtype.ext (hpoly f.1 v)
  | add x y hx hy => simp [map_add, hx, hy, smul_add]

private lemma polyIncl_naturality (n : ℕ) (g : Module.End K (Fin 2 → K)) (hdet : LinearMap.det g = 1)
    (f : PolyDeg K (Fin 2) n) :
    TensorProduct.map (polyDegAct K g (n + 1)) g (polyIncl K n f) =
      polyIncl K n (polyDegAct K g n f) := by
  have hge : ∀ i : Fin 2, g (Pi.single i 1) =
      g (Pi.single i 1) 0 • Pi.single 0 1 + g (Pi.single i 1) 1 • Pi.single 1 1 := fun i ↦
    funext fun j ↦ by fin_cases j <;> simp
  let a := g (Pi.single 0 1) 0; let b := g (Pi.single 0 1) 1
  let c := g (Pi.single 1 1) 0; let d := g (Pi.single 1 1) 1
  have had : a * d - c * b = 1 := by simpa [a, b, c, d, det_fin2_formula] using hdet
  let x0 : PolyDeg K (Fin 2) (n + 1) :=
    ⟨MvPolynomial.X 0 * polyAct K g f.1,
      by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul (polyDegAct K g n f).2⟩
  let x1 : PolyDeg K (Fin 2) (n + 1) :=
    ⟨MvPolynomial.X 1 * polyAct K g f.1,
      by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul (polyDegAct K g n f).2⟩
  have h1 : polyDegAct K g (n + 1)
      ⟨MvPolynomial.X 1 * f.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul f.2⟩ =
      c • x0 + d • x1 := Subtype.ext <| by
    change polyAct K g (MvPolynomial.X 1 * f.1) = _
    rw [map_mul, polyAct_X_fin2, add_mul, smul_mul_assoc, smul_mul_assoc]; rfl
  have h0 : polyDegAct K g (n + 1)
      ⟨MvPolynomial.X 0 * f.1, by simpa [add_comm] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul f.2⟩ =
      a • x0 + b • x1 := Subtype.ext <| by
    change polyAct K g (MvPolynomial.X 0 * f.1) = _
    rw [map_mul, polyAct_X_fin2, add_mul, smul_mul_assoc, smul_mul_assoc]; rfl
  simp only [polyIncl, LinearMap.coe_mk, AddHom.coe_mk, map_sub, TensorProduct.map_tmul, h1, h0,
    hge 0, hge 1]
  change (c • x0 + d • x1) ⊗ₜ[K] (a • Pi.single 0 1 + b • Pi.single 1 1) -
    (a • x0 + b • x1) ⊗ₜ[K] (c • Pi.single 0 1 + d • Pi.single 1 1) =
    x1 ⊗ₜ[K] Pi.single 0 1 - x0 ⊗ₜ[K] Pi.single 1 1
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul]
  have hc0 : (a * d - c * b) • (x1 ⊗ₜ[K] Pi.single 0 1) -
      (a * d - c * b) • (x0 ⊗ₜ[K] Pi.single 1 1) =
      x1 ⊗ₜ[K] Pi.single 0 1 - x0 ⊗ₜ[K] Pi.single 1 1 := by rw [had, one_smul, one_smul]
  rw [← hc0, sub_smul, sub_smul]
  have hmul_comm : ∀ (r s : K) (z : PolyDeg K (Fin 2) (n + 1) ⊗[K] (Fin 2 → K)), (r * s) • z = (s * r) • z :=
    fun r s z ↦ by rw [mul_comm]
  rw [hmul_comm a c, hmul_comm b d, hmul_comm a d, hmul_comm c b]; abel

private lemma polyContract_surjective (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2) :
    Function.Surjective (polyContract K (p - 2)) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (polyDegBasis K (Fin 2) (p - 2)).span_eq,
    Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  let a := (α.1 0).1; let k := (α.1 1).1
  have hak : a + k = p - 2 := by simpa [a, k, Fin.sum_univ_two] using α.2
  have hk_ne : ((k + 1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff K p (k + 1)).mp h0
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega) hdvd
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 (k + 1)
  have hm_hom : (MvPolynomial.monomial m (1 : K)).IsHomogeneous (p - 2 + 1) :=
    MvPolynomial.isHomogeneous_monomial (R := K) _ (by
      rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_two]; simp [m]; omega)
  refine ⟨((k + 1 : ℕ) : K)⁻¹ • (⟨MvPolynomial.monomial m 1, hm_hom⟩ ⊗ₜ[K] Pi.single 0 1), ?_⟩
  apply Subtype.ext
  simp only [map_smul, polyContract, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne Fin.zero_ne_one.symm, one_smul, zero_smul, sub_zero,
    SetLike.val_smul, MvPolynomial.pderiv_monomial, one_mul, polyDegBasis_val]
  have hm1 : m 1 = k + 1 := by simp [m]
  have hsub : m - Finsupp.single 1 1 = Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1 := by
    ext i; fin_cases i <;> simp [m, a, k]
  rw [hm1, hsub, MvPolynomial.smul_monomial, smul_eq_mul, inv_mul_cancel₀ hk_ne]

private lemma finrank_polyDeg_fin2 (n : ℕ) : finrank K (PolyDeg K (Fin 2) n) = n + 1 := by
  let eIdx : {α : Fin 2 → Fin (n + 1) // ∑ i : Fin 2, (α i).1 = n} ≃ Fin (n + 1) :=
    { toFun := fun α ↦ α.1 1
      invFun := fun k ↦ ⟨![⟨n - k.1, by have := k.2; omega⟩, k], by have := k.2; simp [Fin.sum_univ_two]; omega⟩
      left_inv := fun α ↦ Subtype.ext <| funext fun i ↦ by
        have h := α.2; simp only [Fin.sum_univ_two] at h
        fin_cases i <;> exact Fin.ext (by simp; omega)
      right_inv := fun k ↦ rfl }
  rw [(polyDegEquivFun K 2 n).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_congr eIdx, Fintype.card_fin]

private lemma blockCount_polyDegAct_pred_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    blockCount (polyDegAct K (jordanBlock K 2) (p - 1)) d = if d = p then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set u := polyDegAct K (jordanBlock K 2) (p - 1)
  have hu_pow : u ^ p = 1 := by
    rw [← polyDegAct_pow, ← pow_one p, jordanBlock_pow_prime_pow p (by simpa using hp.two_le),
      polyDegAct_one]
  have hu_unip : IsUnipotent u :=
    ⟨p, by rw [← pow_one p, sub_one_pow_prime_pow p u 1, pow_one, hu_pow, sub_self]⟩
  have hfin : finrank K (PolyDeg K (Fin 2) (p - 1)) = p := by
    rw [finrank_polyDeg_fin2, Nat.sub_add_cancel hp.pos]
  have hX0 : polyAct K (jordanBlock K 2) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    rw [polyAct_X_fin2]; simp [jordanBlock, shift]
  have hX1 : polyAct K (jordanBlock K 2) (MvPolynomial.X 1) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [polyAct_X_fin2]; simp [jordanBlock, shift]
  let mkMon (j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (p - 1 - j) + Finsupp.single 1 j
  have hmon_eq : ∀ j, j ≤ p - 1 →
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (p - 1 - j) * MvPolynomial.X 1 ^ j =
        MvPolynomial.monomial (mkMon j) 1 := fun j _ ↦ by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hact_mon : ∀ (j i : ℕ), j ≤ p - 1 → i ≤ p - 1 →
      (polyAct K (jordanBlock K 2) (MvPolynomial.monomial (mkMon j) 1)).coeff (mkMon i) =
        if i ≤ j then (j.choose i : K) else 0 := fun j i hj hi ↦ by
    rw [← hmon_eq j hj, map_mul, map_pow, map_pow, hX0, hX1, add_comm (MvPolynomial.X 0),
      add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ t ∈ Finset.range (j + 1),
        (MvPolynomial.X 0 ^ (p - 1 - j) * (MvPolynomial.X 1 ^ t * MvPolynomial.X 0 ^ (j - t) *
          (j.choose t : MvPolynomial (Fin 2) K))).coeff (mkMon i) =
        if t = i then (j.choose i : K) else 0 := fun t ht ↦ by
      have ht_le : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have heq : MvPolynomial.X 0 ^ (p - 1 - j) *
          (MvPolynomial.X 1 ^ t * MvPolynomial.X 0 ^ (j - t) * (j.choose t : MvPolynomial (Fin 2) K)) =
          MvPolynomial.monomial (mkMon t) (j.choose t : K) := by
        rw [show (j.choose t : MvPolynomial (Fin 2) K) = MvPolynomial.C (j.choose t : K) by simp,
          show MvPolynomial.X 0 ^ (p - 1 - j) * (MvPolynomial.X 1 ^ t * MvPolynomial.X 0 ^ (j - t) *
            MvPolynomial.C (j.choose t : K)) =
            MvPolynomial.C (j.choose t : K) * (MvPolynomial.X 0 ^ (p - 1 - j + (j - t)) * MvPolynomial.X 1 ^ t) by
            rw [pow_add]; ring,
          show p - 1 - j + (j - t) = p - 1 - t by omega, hmon_eq t (by omega),
          MvPolynomial.C_mul_monomial, mul_one]
      rw [heq, MvPolynomial.coeff_monomial]
      have hiff : mkMon t = mkMon i ↔ t = i :=
        ⟨fun h ↦ by simpa [mkMon] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h, fun h ↦ h ▸ rfl⟩
      by_cases hti : t = i <;> simp [hti, hiff]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', Finset.mem_range]; split_ifs <;> omega
  let e0 : PolyDeg K (Fin 2) (p - 1) :=
    ⟨MvPolynomial.monomial (mkMon 0) 1, MvPolynomial.isHomogeneous_monomial (R := K) _ (by
      rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_two]; simp [mkMon])⟩
  have he0_ker : e0 ∈ LinearMap.ker (u - 1) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    apply Subtype.ext; change polyAct K (jordanBlock K 2) (MvPolynomial.monomial (mkMon 0) 1) = _
    rw [← hmon_eq 0 (Nat.zero_le _), pow_zero, mul_one, map_pow, hX0]
  have hker_eq : LinearMap.ker (u - 1) = Submodule.span K {e0} := by
    apply le_antisymm
    · intro f hf
      have huf : polyAct K (jordanBlock K 2) f.1 = f.1 := congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp hf))
      have hf_sum : f.1 = ∑ j : Fin p, f.1.coeff (mkMon j.1) • MvPolynomial.monomial (mkMon j.1) 1 := by
        ext m; rw [MvPolynomial.coeff_sum]
        by_cases hm : m 0 + m 1 = p - 1
        · let j₀ : Fin p := ⟨m 1, by omega⟩
          have hm_eq : mkMon j₀.1 = m := by ext i; fin_cases i <;> simp [mkMon, j₀]; omega
          rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
                rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg fun h ↦ hj (Fin.ext (by
                  have := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) (h.trans hm_eq.symm); simpa [mkMon] using this)), smul_zero])
              (fun h ↦ absurd (Finset.mem_univ j₀) h), hm_eq, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
            if_pos rfl, smul_eq_mul, mul_one]
        · have hf0 : f.1.coeff m = 0 := by
            by_contra hne; have hwt := f.2 hne
            simp only [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_two, Pi.one_apply, smul_eq_mul, mul_one] at hwt; exact hm hwt
          rw [hf0]; exact (Finset.sum_eq_zero fun j _ ↦ by
            have := j.2
            rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg fun h ↦ hm (by
              rw [← h]; simp [mkMon]; omega), smul_zero]).symm
      have hzero_hi : ∀ t : ℕ, ∀ j : Fin p, p - 1 - t ≤ j.1 → 1 ≤ j.1 → f.1.coeff (mkMon j.1) = 0 := fun t ↦ by
        induction t with
        | zero =>
          intro j hj hj1
          have hjeq : j.1 = p - 1 := by have := j.2; omega
          have hcoeff := congrArg (fun g : MvPolynomial (Fin 2) K ↦ g.coeff (mkMon (p - 2))) huf
          conv_lhs at hcoeff => rw [hf_sum]
          rw [map_sum, MvPolynomial.coeff_sum] at hcoeff
          have hsum : ∑ l : Fin p, (polyAct K (jordanBlock K 2) (f.1.coeff (mkMon l.1) • MvPolynomial.monomial (mkMon l.1) 1)).coeff (mkMon (p - 2)) =
              f.1.coeff (mkMon (p - 2)) + f.1.coeff (mkMon (p - 1)) * ((p - 1 : ℕ) : K) := by
            have h1 : ∀ l : Fin p, (polyAct K (jordanBlock K 2) (f.1.coeff (mkMon l.1) • MvPolynomial.monomial (mkMon l.1) 1)).coeff (mkMon (p - 2)) =
                if l.1 = p - 2 then f.1.coeff (mkMon (p - 2))
                else if l.1 = p - 1 then f.1.coeff (mkMon (p - 1)) * ((p - 1 : ℕ) : K) else 0 := fun l ↦ by
              have hl_lt := l.2
              rw [map_smul, MvPolynomial.coeff_smul, hact_mon l.1 (p - 2) (by omega) (by omega), smul_eq_mul]
              by_cases hl1 : l.1 = p - 2
              · rw [if_pos hl1, if_pos (by omega), hl1, Nat.choose_self, Nat.cast_one, mul_one]
              · rw [if_neg hl1]; by_cases hl2 : l.1 = p - 1
                · rw [if_pos hl2, if_pos (by omega), hl2, ← Nat.choose_symm (by omega : p - 2 ≤ p - 1),
                    show p - 1 - (p - 2) = 1 by omega, Nat.choose_one_right]
                · have hlt : ¬ p - 2 ≤ l.1 := by have := l.2; omega
                  rw [if_neg hl2, if_neg hlt, mul_zero]
            simp_rw [h1]
            let j1 : Fin p := ⟨p - 2, by omega⟩; let j2 : Fin p := ⟨p - 1, by omega⟩
            rw [← Finset.sum_subset (Finset.subset_univ ({j1, j2} : Finset (Fin p))) (fun l _ hl ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                  rw [if_neg fun h ↦ hl.1 (Fin.ext h), if_neg fun h ↦ hl.2 (Fin.ext h)]),
              Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega)]
            simp [j1, j2, show p - 1 ≠ p - 2 by omega]
          rw [hsum] at hcoeff
          have hmul0 : f.1.coeff (mkMon (p - 1)) * ((p - 1 : ℕ) : K) = 0 := by linear_combination hcoeff
          have hp1_ne : ((p - 1 : ℕ) : K) ≠ 0 := fun h0 ↦
            Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff K p (p - 1)).mp h0)
          rw [hjeq]; exact (mul_eq_zero.mp hmul0).resolve_right hp1_ne
        | succ t ih =>
          intro j hj hj1
          by_cases hgt : p - 1 - t ≤ j.1
          · exact ih j hgt hj1
          · have hjeq : j.1 = p - 1 - (t + 1) := by omega
            have hj_lt := j.2
            have hcoeff := congrArg (fun g : MvPolynomial (Fin 2) K ↦ g.coeff (mkMon (j.1 - 1))) huf
            conv_lhs at hcoeff => rw [hf_sum]
            rw [map_sum, MvPolynomial.coeff_sum] at hcoeff
            have h1 : ∀ l : Fin p, (polyAct K (jordanBlock K 2) (f.1.coeff (mkMon l.1) • MvPolynomial.monomial (mkMon l.1) 1)).coeff (mkMon (j.1 - 1)) =
                if l.1 = j.1 - 1 then f.1.coeff (mkMon (j.1 - 1))
                else if l.1 = j.1 then f.1.coeff (mkMon j.1) * (j.1 : K) else 0 := fun l ↦ by
              have hl_lt := l.2
              rw [map_smul, MvPolynomial.coeff_smul, hact_mon l.1 (j.1 - 1) (by omega) (by omega), smul_eq_mul]
              by_cases hl1 : l.1 = j.1 - 1
              · rw [if_pos hl1, if_pos (by omega), hl1, Nat.choose_self, Nat.cast_one, mul_one]
              · rw [if_neg hl1]; by_cases hl2 : l.1 = j.1
                · rw [if_pos hl2, if_pos (by omega), hl2, ← Nat.choose_symm (by omega : j.1 - 1 ≤ j.1),
                    show j.1 - (j.1 - 1) = 1 by omega, Nat.choose_one_right]
                · rw [if_neg hl2]; by_cases hlt : j.1 - 1 ≤ l.1
                  · rw [ih l (by omega) (by omega), zero_mul]
                  · rw [if_neg hlt, mul_zero]
            simp_rw [h1] at hcoeff
            let j1 : Fin p := ⟨j.1 - 1, by omega⟩
            rw [← Finset.sum_subset (Finset.subset_univ ({j1, j} : Finset (Fin p))) (fun l _ hl ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                  rw [if_neg fun h ↦ hl.1 (Fin.ext h), if_neg fun h ↦ hl.2 (Fin.ext h)]),
              Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega)] at hcoeff
            simp only [j1, ↓reduceIte, show j.1 ≠ j.1 - 1 by omega] at hcoeff
            have hmul0 : f.1.coeff (mkMon j.1) * (j.1 : K) = 0 := by linear_combination hcoeff
            have hj_ne : (j.1 : K) ≠ 0 := fun h0 ↦
              Nat.not_dvd_of_pos_of_lt (by omega) j.2 ((CharP.cast_eq_zero_iff K p j.1).mp h0)
            exact (mul_eq_zero.mp hmul0).resolve_right hj_ne
      refine Submodule.mem_span_singleton.mpr ⟨f.1.coeff (mkMon 0), Subtype.ext ?_⟩
      rw [hf_sum, Finset.sum_eq_single (⟨0, hp.pos⟩ : Fin p)
        (fun j _ hj ↦ by rw [hzero_hi (p - 1) j (by omega) (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)), zero_smul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; rfl
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0_ker)
  have hker_dim : finrank K (LinearMap.ker (u - 1)) = 1 := by
    rw [hker_eq]
    exact finrank_span_singleton fun h0 ↦ one_ne_zero (by
      have := congrArg (fun g : PolyDeg K (Fin 2) (p - 1) ↦ g.1.coeff (mkMon 0)) h0
      simpa [e0] using this)
  rw [blockCount_eq_single_of_finrank_ker_eq_one hu_unip hker_dim d, hfin]

private lemma blockCount_symMap_congr_deg {a b : ℕ} (h : a = b) (f : Module.End K (Fin 2 → K))
    (d : ℕ) : blockCount (symMap a f) d = blockCount (symMap b f) d := by subst h; rfl

end PrivatePolyModel

public section

variable {K : Type} [Field K]

/-- Canonical `SL_2(K)`-equivariant contraction `Sym^(n + 1)(K^2) ⊗ K^2 → Sym^n(K^2)`,
transported from `PolyDeg K (Fin 2)` via `symPowerEquivPolyDeg`. -/
@[expose] noncomputable def symContract (K : Type) [Field K] (n : ℕ) :
    (Sym[K]^(n + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K) →ₗ[K] Sym[K]^n (Fin 2 → K) :=
  (symPowerEquivPolyDeg K n).symm.toLinearMap.comp
    ((polyContract K n).comp (TensorProduct.map (symPowerEquivPolyDeg K (n + 1)).toLinearMap LinearMap.id))

/-- Canonical `SL_2(K)`-equivariant inclusion `Sym^n(K^2) → Sym^(n + 1)(K^2) ⊗ K^2`,
transported from `PolyDeg K (Fin 2)` via `symPowerEquivPolyDeg`. -/
@[expose] noncomputable def symIncl (K : Type) [Field K] (n : ℕ) :
    Sym[K]^n (Fin 2 → K) →ₗ[K] (Sym[K]^(n + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K) :=
  (TensorProduct.map (symPowerEquivPolyDeg K (n + 1)).symm.toLinearMap LinearMap.id).comp
    ((polyIncl K n).comp (symPowerEquivPolyDeg K n).toLinearMap)

/-- **Euler contraction identity**: `symContract K n ∘ symIncl K n = ((n + 2 : ℕ) : K) • id`. -/
theorem symContract_comp_symIncl (n : ℕ) :
    (symContract K n).comp (symIncl K n) = ((n + 2 : ℕ) : K) • LinearMap.id := by
  refine LinearMap.ext fun z ↦ ?_
  have hmid : TensorProduct.map (symPowerEquivPolyDeg K (n + 1)).toLinearMap (LinearMap.id : Module.End K (Fin 2 → K))
      (TensorProduct.map (symPowerEquivPolyDeg K (n + 1)).symm.toLinearMap LinearMap.id
        (polyIncl K n (symPowerEquivPolyDeg K n z))) = polyIncl K n (symPowerEquivPolyDeg K n z) := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]
  simp only [symContract, symIncl, LinearMap.comp_apply, LinearEquiv.coe_coe, hmid]
  have h := LinearMap.congr_fun (polyContract_comp_polyIncl (K := K) n) (symPowerEquivPolyDeg K n z)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [h, map_smul, LinearEquiv.symm_apply_apply]; rfl

/-- In characteristic `p`, `Sym^(p - 1)(J_2)` is a single Jordan block `J_p`. -/
theorem blockCount_symMap_pred_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    blockCount (symMap (p - 1) (jordanBlock K 2)) d = if d = p then 1 else 0 := by
  rw [blockCount_conj _ _ (symPowerEquivPolyDeg K (p - 1))
    (symPowerEquivPolyDeg_map K (jordanBlock K 2) (p - 1)) d]
  exact blockCount_polyDegAct_pred_jordanBlock_two p d

/-- The `SL_2(K)`-equivariant square-zero endomorphism `ρ = ι ∘ π` on
`T(p) = Sym^(p - 1)(K^2) ⊗ K^2` (`results/half-spin-oddp-ar-referee.md` §3.3). -/
@[expose] noncomputable def splitRho (K : Type) [Field K] (p : ℕ) :
    Module.End K ((Sym[K]^(p - 2 + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K)) :=
  (symIncl K (p - 2)).comp (symContract K (p - 2))

/-- **Barrier: `(SPLIT)` fails on the `SL_2`-tilting module `T(p)`**
(`results/half-spin-oddp-ar-referee.md` §3.3):
over any field `K` of odd prime characteristic `p`, `x := 1 + splitRho K p` on
`T(p) = Sym^(p - 1)(K^2) ⊗ K^2` commutes with all of `SL_2(K)`, satisfies `(x - 1)^2 = 0` and
`x^p = 1`, has Jordan type `2 J_1 ⊕ (p - 1) J_2` with `sdim p x = 4 ≠ 0 = sdim p 1`,
while `u_T = Sym^(p - 1)(J_2) ⊗ J_2 ∈ I_p`. -/
theorem barrier_SPLIT_counterexample (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2) :
    let x := (1 : Module.End K ((Sym[K]^(p - 2 + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K))) +
      splitRho K p
    let uT := TensorProduct.map (symMap (p - 2 + 1) (jordanBlock K 2)) (jordanBlock K 2)
    (∀ g : Module.End K (Fin 2 → K), LinearMap.det g = 1 →
      TensorProduct.map (symMap (p - 2 + 1) g) g * x =
        x * TensorProduct.map (symMap (p - 2 + 1) g) g) ∧
    (x - 1) ^ 2 = 0 ∧
    IsUnipotent x ∧
    x ^ p = 1 ∧
    blockCount x 2 = p - 1 ∧
    blockCount x 1 = 2 ∧
    (∀ d, 3 ≤ d → blockCount x d = 0) ∧
    sdim p x = (4 : ZMod p) ∧
    sdim p (1 : Module.End K ((Sym[K]^(p - 2 + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K))) = 0 ∧
    sdim p x ≠ sdim p (1 : Module.End K ((Sym[K]^(p - 2 + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K))) ∧
    InIp p uT ∧
    sdim p uT = 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_eq : p - 2 + 1 = p - 1 := by omega
  let T := (Sym[K]^(p - 2 + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K)
  set ρ : Module.End K T := splitRho K p
  set x : Module.End K T := 1 + ρ
  set uT : Module.End K T := TensorProduct.map (symMap (p - 2 + 1) (jordanBlock K 2)) (jordanBlock K 2)
  have hpi_iota : (symContract K (p - 2)).comp (symIncl K (p - 2)) = 0 := by
    rw [symContract_comp_symIncl, show p - 2 + 2 = p by omega, CharP.cast_eq_zero K p, zero_smul]
  have hx_sq : (x - 1) ^ 2 = 0 := by
    rw [add_sub_cancel_left, sq]; dsimp [ρ, splitRho]
    rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc (symContract K (p - 2)),
      hpi_iota, LinearMap.zero_comp, LinearMap.comp_zero]
  have hx_unip : IsUnipotent x := ⟨2, hx_sq⟩
  have hx_pow_p : x ^ p = 1 := by
    have hsub : x ^ p - 1 = (x - 1) ^ p := by simpa [pow_one] using (sub_one_pow_prime_pow p x 1).symm
    exact sub_eq_zero.mp (hsub.trans (by rw [show p = 2 + (p - 2) by omega, pow_add, hx_sq, zero_mul]))
  have hcomm : ∀ g : Module.End K (Fin 2 → K), LinearMap.det g = 1 →
      TensorProduct.map (symMap (p - 2 + 1) g) g * x =
        x * TensorProduct.map (symMap (p - 2 + 1) g) g := by
    intro g hdet
    let eS := symPowerEquivPolyDeg K (p - 2)
    let eT : T ≃ₗ[K] PolyDeg K (Fin 2) (p - 2 + 1) ⊗[K] (Fin 2 → K) :=
      TensorProduct.congr (symPowerEquivPolyDeg K (p - 2 + 1)) (LinearEquiv.refl K _)
    have heT_g : ∀ z, eT (TensorProduct.map (symMap (p - 2 + 1) g) g z) =
        TensorProduct.map (polyDegAct K g (p - 2 + 1)) g (eT z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul u v => simp [eT, symPowerEquivPolyDeg_map]
      | add _ _ hx hy => simp [map_add, hx, hy]
    have hcomm_ρ : TensorProduct.map (symMap (p - 2 + 1) g) g * ρ =
        ρ * TensorProduct.map (symMap (p - 2 + 1) g) g := LinearMap.ext fun z ↦ eT.injective <| by
      change eT (TensorProduct.map (symMap (p - 2 + 1) g) g (symIncl K (p - 2) (symContract K (p - 2) z))) =
        eT (symIncl K (p - 2) (symContract K (p - 2) (TensorProduct.map (symMap (p - 2 + 1) g) g z)))
      have hρ_eT : ∀ w, eT (symIncl K (p - 2) (symContract K (p - 2) w)) =
          polyIncl K (p - 2) (polyContract K (p - 2) (eT w)) := fun w ↦ by
        simp only [symIncl, symContract, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply]
        change eT (eT.symm (polyIncl K (p - 2) (polyContract K (p - 2) (eT w)))) = _
        exact eT.apply_symm_apply _
      rw [heT_g, hρ_eT, hρ_eT, heT_g, polyContract_naturality (p - 2) g (eT z), hdet, one_smul,
        polyIncl_naturality (p - 2) g hdet]
    calc TensorProduct.map (symMap (p - 2 + 1) g) g * (1 + ρ)
        = TensorProduct.map (symMap (p - 2 + 1) g) g +
            TensorProduct.map (symMap (p - 2 + 1) g) g * ρ := by rw [mul_add, mul_one]
      _ = TensorProduct.map (symMap (p - 2 + 1) g) g +
            ρ * TensorProduct.map (symMap (p - 2 + 1) g) g := by rw [hcomm_ρ]
      _ = (1 + ρ) * TensorProduct.map (symMap (p - 2 + 1) g) g := by rw [add_mul, one_mul]
  have hdimT : finrank K T = 2 * p := by
    rw [Module.finrank_tensorProduct, (symPowerEquivPolyDeg K (p - 2 + 1)).finrank_eq,
      finrank_polyDeg_fin2, finrank_fin_fun]; omega
  have hrank_ρ : rankSeq x 1 = p - 1 := by
    have hsurj : Function.Surjective (symContract K (p - 2)) := by
      let eT : T ≃ₗ[K] PolyDeg K (Fin 2) (p - 2 + 1) ⊗[K] (Fin 2 → K) :=
        TensorProduct.congr (symPowerEquivPolyDeg K (p - 2 + 1)) (LinearEquiv.refl K _)
      exact ((symPowerEquivPolyDeg K (p - 2)).symm.surjective.comp
        ((polyContract_surjective p hp_odd).comp eT.surjective))
    have hinj : Function.Injective (symIncl K (p - 2)) := by
      let eT : PolyDeg K (Fin 2) (p - 2 + 1) ⊗[K] (Fin 2 → K) ≃ₗ[K] T :=
        TensorProduct.congr (symPowerEquivPolyDeg K (p - 2 + 1)).symm (LinearEquiv.refl K _)
      exact (eT.injective.comp ((polyIncl_injective (p - 2)).comp (symPowerEquivPolyDeg K (p - 2)).injective))
    rw [rankSeq, pow_one, add_sub_cancel_left]
    change finrank K (LinearMap.range ((symIncl K (p - 2)).comp (symContract K (p - 2)))) = p - 1
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top,
      LinearMap.finrank_range_of_inj hinj, (symPowerEquivPolyDeg K (p - 2)).finrank_eq,
      finrank_polyDeg_fin2]; omega
  have hbc2 : blockCount x 2 = p - 1 := by simp [blockCount_of_sq_zero hx_sq 2, hrank_ρ]
  have hbc1 : blockCount x 1 = 2 := by rw [blockCount_of_sq_zero hx_sq 1, if_pos rfl, hdimT, hrank_ρ]; omega
  have hbc_ge3 : ∀ d, 3 ≤ d → blockCount x d = 0 := fun d hd ↦ by
    rw [blockCount_of_sq_zero hx_sq d, if_neg (by omega), if_neg (by omega)]
  have hsdim_x : sdim p x = (4 : ZMod p) := by
    rw [sdim_of_sq_zero p hx_sq, hdimT, hrank_ρ, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := eq_neg_of_add_eq_zero_left <| by
      rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel hp.pos, ZMod.natCast_self]
    rw [hp1]; ring
  have hsdim_1 : sdim p (1 : Module.End K T) = 0 := by
    rw [sdim_one, hdimT, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hsdim_ne : sdim p x ≠ sdim p (1 : Module.End K T) := by
    rw [hsdim_x, hsdim_1]; intro h4
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4)
    have hle := Nat.le_of_dvd (by decide) hdvd
    rcases (by omega : p = 3 ∨ p = 4) with rfl | rfl
    · exact absurd hdvd (by decide)
    · exact absurd hp (by decide)
  have hsym_unip : IsUnipotent (symMap (p - 2 + 1) (jordanBlock K 2)) :=
    ⟨p, by rw [← pow_one p, sub_one_pow_prime_pow p _ 1, pow_one, ← symMap_pow, ← pow_one p,
      jordanBlock_pow_prime_pow p (by simpa using hp.two_le), symMap_one, sub_self]⟩
  have huT_inIp : InIp p uT := fun d hd ↦ by
    rw [blockCount_tensor_congr hsym_unip (isUnipotent_jordanBlock K p)
      (isUnipotent_jordanBlock K 2) (isUnipotent_jordanBlock K 2)
      (fun c ↦ by rw [blockCount_symMap_congr_deg hp_eq, blockCount_symMap_pred_jordanBlock_two p c,
        blockCount_jordanBlock K hp.pos c]) (fun _ ↦ rfl) d,
      blockCount_tensor_comm]
    exact inIp_tensor_jordanBlock_prime p (isUnipotent_jordanBlock K 2) d hd
  exact ⟨hcomm, hx_sq, hx_unip, hx_pow_p, hbc2, hbc1, hbc_ge3, hsdim_x, hsdim_1, hsdim_ne,
    huT_inIp, sdim_eq_zero_of_inIp p huT_inIp⟩

end

end OddPBarriers
