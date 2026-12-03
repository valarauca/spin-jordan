module

public import OddPBarrier.Koszul

set_option linter.style.header false

/-!
# Barrier: Failure of `(SPLIT)` on the `SL_2`-Tilting Module `T(p)`

Formalizes the **exact `(SPLIT)` counterexample** (`results/half-spin-oddp-ar-referee.md` §3.3,
`4e66299`, accepted in `papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`):

Over any field `K` of odd prime characteristic `p`, consider the `2p`-dimensional `SL_2(K)`-module
`T(p) := Sym[K]^(p - 1) (Fin 2 → K) ⊗[K] (Fin 2 → K)` (which is `SL_2`-tilting: on `u = J_2`,
`Sym^(p - 1)(J_2) ≅ J_p`, so `T(p)|_u ≅ J_p ⊗ J_2 ≅ J_p ⊕ J_p ∈ I_p`).

Using the canonical `SL_2`-equivariant Koszul inclusion
`ι : Sym[K]^(p - 2) (K^2) ↪ Sym[K]^(p - 1) (K^2) ⊗ K^2`
and the symplectic Euler contraction
`π : Sym[K]^(p - 1) (K^2) ⊗ K^2 ↠ Sym[K]^(p - 2) (K^2)`,
the composite `ρ := ι ∘ₗ π` satisfies:
1. **`rho_sl2_equivariant`**: `ρ` commutes with every `g ∈ SL_2(K)` (`LinearMap.det g = 1`).
2. **`rho_sq_zero`**: `π ∘ₗ ι = (p : K) • id = 0` in characteristic `p`, so `ρ ^ 2 = 0`.
3. **`finrank_range_rho`**: `ι` is injective and `π` is surjective, so `rank ρ = p - 1`.
4. **`barrier_SPLIT_counterexample`**: setting `x := 1 + ρ`:
   * `x` commutes with all of `SL_2(K)`, is unipotent, and satisfies `x ^ p = 1`;
   * `x` has Jordan type `J_2^{⊕ (p - 1)} ⊕ J_1^{⊕ 2}` (`blockCount x 2 = p - 1`,
     `blockCount x 1 = 2`, `blockCount x d = 0` for `d ≥ 3`);
   * `sdim p x = (4 : ZMod p) ≠ 0 = sdim p 1` (the split value `x^split = 1`), whereas the
     `SL_2`-unipotent action `u_T = symMap (p - 1) J_2 ⊗ J_2` lies in `I_p` (`sdim p u_T = 0`).

Consequence: no argument using only "`SL_2`-tilting restriction, a commuting `C_p`-action, and
the central `-I` trace" can prove `(CC)` / `(SPLIT)`.
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan
open scoped TensorProduct

section SymplecticContraction

variable {K : Type} [Field K]

/-- Standard symplectic form `ω(u, v) = u 0 * v 1 - u 1 * v 0` on `Fin 2 → K`. -/
def sympForm (K : Type) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K where
  toFun u :=
    { toFun := fun v ↦ u 0 * v 1 - u 1 * v 0
      map_add' := fun v₁ v₂ ↦ by simp; ring
      map_smul' := fun c v ↦ by simp; ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by simp; ring
  map_smul' c u := LinearMap.ext fun v ↦ by simp; ring

@[simp]
lemma sympForm_apply (u v : Fin 2 → K) :
    sympForm K u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- `sympForm` scales by `LinearMap.det g`: `ω(g u, g v) = det g * ω(u, v)`. -/
lemma sympForm_map (g : Module.End K (Fin 2 → K)) (u v : Fin 2 → K) :
    sympForm K (g u) (g v) = LinearMap.det g * sympForm K u v := by
  let b := Pi.basisFun K (Fin 2)
  have hdet : LinearMap.det g =
      g (b 0) 0 * g (b 1) 1 - g (b 1) 0 * g (b 0) 1 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_repr]
  have hgu : g u = u 0 • g (b 0) + u 1 • g (b 1) := by
    have hu : u = u 0 • b 0 + u 1 • b 1 := by
      ext i; fin_cases i <;> simp [b]
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul]
  have hgv : g v = v 0 • g (b 0) + v 1 • g (b 1) := by
    have hv : v = v 0 • b 0 + v 1 • b 1 := by
      ext i; fin_cases i <;> simp [b]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  rw [hgu, hgv, hdet]
  simp only [sympForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Helper linear map `Sym^(n + 1)(K^2) → Sym^n(K^2)` contracting with a fixed vector `v : K^2`
via `sympForm K v`: `(⨂ₛ i, w i) ↦ ∑ j, ω(v, w j) • (⨂ₛ i, w (j.succAbove i))`. -/
noncomputable def symContractStep (K : Type) [Field K] (n : ℕ) (v : Fin 2 → K) :
    Sym[K]^(n + 1) (Fin 2 → K) →ₗ[K] Sym[K]^n (Fin 2 → K) :=
  let ml : MultilinearMap K (fun _ : Fin (n + 1) ↦ Fin 2 → K) (Sym[K]^n (Fin 2 → K)) :=
    { toFun := fun w ↦ ∑ j : Fin (n + 1),
        sympForm K v (w j) • (⨂ₛ[K] i : Fin n, w (j.succAbove i))
      map_update_add' := fun w k x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk
          have hcomp : ∀ u : Fin 2 → K,
              (fun i : Fin n ↦ Function.update w j u (j.succAbove i)) =
                fun i : Fin n ↦ w (j.succAbove i) := fun u ↦
            funext fun i ↦ Function.update_of_ne (Fin.succAbove_ne j i) u w
          change sympForm K v (Function.update w j (x + y) j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w j (x + y) (j.succAbove i)) =
            sympForm K v (Function.update w j x j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w j x (j.succAbove i)) +
            sympForm K v (Function.update w j y j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w j y (j.succAbove i))
          rw [Function.update_self, Function.update_self, Function.update_self, map_add,
            hcomp (x + y), hcomp x, hcomp y, add_smul]
        · obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq (Ne.symm hjk)
          have hupd : ∀ u : Fin 2 → K,
              (fun i : Fin n ↦ Function.update w k u (j.succAbove i)) =
                Function.update (fun i : Fin n ↦ w (j.succAbove i)) i₀ u := fun u ↦ by
            funext i
            by_cases hi : i = i₀
            · subst hi; simp [hi₀]
            · have hne : j.succAbove i ≠ k := by
                rw [← hi₀]
                exact fun h ↦ hi (Fin.succAbove_right_injective h)
              simp [hi, Function.update_of_ne hne]
          have hneq : Function.update w k (x + y) j = w j := Function.update_of_ne hjk _ w
          have hneq1 : Function.update w k x j = w j := Function.update_of_ne hjk _ w
          have hneq2 : Function.update w k y j = w j := Function.update_of_ne hjk _ w
          change sympForm K v (Function.update w k (x + y) j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w k (x + y) (j.succAbove i)) =
            sympForm K v (Function.update w k x j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w k x (j.succAbove i)) +
            sympForm K v (Function.update w k y j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w k y (j.succAbove i))
          rw [hneq, hneq1, hneq2, hupd (x + y), hupd x, hupd y,
            (SymmetricPower.tprod K).map_update_add, smul_add]
      map_update_smul' := fun w k c x ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk
          have hcomp : ∀ u : Fin 2 → K,
              (fun i : Fin n ↦ Function.update w j u (j.succAbove i)) =
                fun i : Fin n ↦ w (j.succAbove i) := fun u ↦
            funext fun i ↦ Function.update_of_ne (Fin.succAbove_ne j i) u w
          change sympForm K v (Function.update w j (c • x) j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w j (c • x) (j.succAbove i)) =
            c • (sympForm K v (Function.update w j x j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w j x (j.succAbove i)))
          rw [Function.update_self, Function.update_self, map_smul, smul_eq_mul, hcomp (c • x),
            hcomp x, mul_smul]
        · obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq (Ne.symm hjk)
          have hupd : ∀ u : Fin 2 → K,
              (fun i : Fin n ↦ Function.update w k u (j.succAbove i)) =
                Function.update (fun i : Fin n ↦ w (j.succAbove i)) i₀ u := fun u ↦ by
            funext i
            by_cases hi : i = i₀
            · subst hi; simp [hi₀]
            · have hne : j.succAbove i ≠ k := by
                rw [← hi₀]
                exact fun h ↦ hi (Fin.succAbove_right_injective h)
              simp [hi, Function.update_of_ne hne]
          have hneq : Function.update w k (c • x) j = w j := Function.update_of_ne hjk _ w
          have hneq1 : Function.update w k x j = w j := Function.update_of_ne hjk _ w
          change sympForm K v (Function.update w k (c • x) j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w k (c • x) (j.succAbove i)) =
            c • (sympForm K v (Function.update w k x j) •
              SymmetricPower.tprod K (fun i ↦ Function.update w k x (j.succAbove i)))
          rw [hneq, hneq1, hupd (c • x), hupd x, (SymmetricPower.tprod K).map_update_smul,
            smul_comm] }
  SymmetricPower.lift ml fun e ↦ MultilinearMap.ext fun w ↦ by
    simp only [MultilinearMap.domDomCongr_apply]
    change ∑ j : Fin (n + 1), sympForm K v (w (e j)) •
        (⨂ₛ[K] i : Fin n, w (e (j.succAbove i))) =
      ∑ j : Fin (n + 1), sympForm K v (w j) • (⨂ₛ[K] i : Fin n, w (j.succAbove i))
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    congr 1
    let f1 : Fin n ≃ {x : Fin (n + 1) // x ≠ j} :=
      Equiv.ofBijective (fun i ↦ ⟨j.succAbove i, Fin.succAbove_ne j i⟩)
        ⟨fun i₁ i₂ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq hx; ⟨i, Subtype.ext hi⟩⟩
    let f2 : {x : Fin (n + 1) // x ≠ j} ≃ {y : Fin (n + 1) // y ≠ e j} :=
      { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
        invFun := fun y ↦ ⟨e.symm y.1, fun h ↦
          y.2 ((e.apply_symm_apply y.1).symm.trans (congrArg e h))⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    let f3 : Fin n ≃ {y : Fin (n + 1) // y ≠ e j} :=
      Equiv.ofBijective (fun i ↦ ⟨(e j).succAbove i, Fin.succAbove_ne (e j) i⟩)
        ⟨fun i₁ i₂ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq hy; ⟨i, Subtype.ext hi⟩⟩
    let σ : Equiv.Perm (Fin n) := f1.trans (f2.trans f3.symm)
    have hfun : (fun i : Fin n ↦ w (e (j.succAbove i))) =
        (fun i : Fin n ↦ w ((e j).succAbove i)) ∘ σ := by
      funext i
      have hval : (e j).succAbove (σ i) = e (j.succAbove i) :=
        congrArg Subtype.val (f3.apply_symm_apply (f2 (f1 i)))
      simp [hval]
    change SymmetricPower.tprod K (fun i ↦ w (e (j.succAbove i))) =
      SymmetricPower.tprod K (fun i ↦ w ((e j).succAbove i))
    rw [hfun]
    exact SymmetricPower.tprod_equiv (R := K) σ (fun i ↦ w ((e j).succAbove i))

@[simp]
lemma symContractStep_tprod (n : ℕ) (v : Fin 2 → K) (w : Fin (n + 1) → Fin 2 → K) :
    symContractStep K n v (⨂ₛ[K] i, w i) =
      ∑ j : Fin (n + 1), sympForm K v (w j) • (⨂ₛ[K] i : Fin n, w (j.succAbove i)) :=
  SymmetricPower.lift_tprod _ _ w

/-- The canonical `SL_2(K)`-equivariant contraction
`Sym^(n + 1)(K^2) ⊗ K^2 → Sym^n(K^2)`, sending
`(w_0 ⊙ ⋯ ⊙ w_n) ⊗ v ↦ ∑ j, ω(v, w_j) • ⊙_{i ≠ j} w_i`. -/
noncomputable def symContract (K : Type) [Field K] (n : ℕ) :
    (Sym[K]^(n + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K) →ₗ[K] Sym[K]^n (Fin 2 → K) :=
  (TensorProduct.lift
    { toFun := symContractStep K n
      map_add' := fun v₁ v₂ ↦ SymmetricPower.ext fun w ↦ by
        simp only [LinearMap.add_apply, symContractStep_tprod, map_add, LinearMap.add_apply,
          add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ SymmetricPower.ext fun w ↦ by
        simp only [LinearMap.smul_apply, RingHom.id_apply, symContractStep_tprod, map_smul,
          LinearMap.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }).comp
    (TensorProduct.comm K (Sym[K]^(n + 1) (Fin 2 → K)) (Fin 2 → K)).toLinearMap

@[simp]
lemma symContract_tprod_tmul (n : ℕ) (w : Fin (n + 1) → Fin 2 → K) (v : Fin 2 → K) :
    symContract K n ((⨂ₛ[K] i, w i) ⊗ₜ v) =
      ∑ j : Fin (n + 1), sympForm K v (w j) • (⨂ₛ[K] i : Fin n, w (j.succAbove i)) := by
  simp [symContract]

/-- `symContract` is `SL_2(K)`-equivariant (scales by `det g` for general `g`). -/
lemma symContract_naturality (n : ℕ) (g : Module.End K (Fin 2 → K))
    (z : (Sym[K]^(n + 1)(Fin 2 → K)) ⊗[K] (Fin 2 → K)) :
    symContract K n (TensorProduct.map (symMap (n + 1) g) g z) =
      LinearMap.det g • symMap n g (symContract K n z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x v =>
    have hx : ((symContract K n).comp (TensorProduct.map (symMap (n + 1) g) g)).comp
          (TensorProduct.mk K (Sym[K]^(n + 1)(Fin 2 → K)) (Fin 2 → K) |>.flip v) =
        (LinearMap.det g • ((symMap n g).comp (symContract K n))).comp
          (TensorProduct.mk K (Sym[K]^(n + 1)(Fin 2 → K)) (Fin 2 → K) |>.flip v) := by
      apply SymmetricPower.ext
      intro w
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        TensorProduct.map_tmul, symMap, SymmetricPower.map_tprod, symContract_tprod_tmul,
        LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, sympForm_map, mul_smul]
    exact LinearMap.congr_fun hx x
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, smul_add]

/-- The canonical `SL_2(K)`-equivariant inclusion `Sym^n(K^2) → Sym^(n + 1)(K^2) ⊗ K^2` obtained
from `koszulDiff` by fixing `ω = e_0 ∧ e_1 ∈ Λ^2(K^2)` and swapping tensor factors:
`z ↦ (e_1 · z) ⊗ e_0 - (e_0 · z) ⊗ e_1`. -/
noncomputable def symIncl (K : Type) [Field K] (n : ℕ) :
    Sym[K]^n (Fin 2 → K) →ₗ[K] (Sym[K]^(n + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K) :=
  let ω : ⋀[K]^2 (Fin 2 → K) := exteriorPower.ιMulti K 2 (Pi.basisFun K (Fin 2))
  ((TensorProduct.comm K (Fin 2 → K) (Sym[K]^(n + 1) (Fin 2 → K))).toLinearMap.comp
    (koszulDiff K (Fin 2 → K) n)).comp
    (TensorProduct.mk K (⋀[K]^2 (Fin 2 → K)) (Sym[K]^n(Fin 2 → K)) ω)

lemma symIncl_apply (n : ℕ) (z : Sym[K]^n(Fin 2 → K)) :
    symIncl K n z =
      symMul K (Fin 2 → K) n (Pi.basisFun K (Fin 2) 1 ⊗ₜ z) ⊗ₜ Pi.basisFun K (Fin 2) 0 -
      symMul K (Fin 2 → K) n (Pi.basisFun K (Fin 2) 0 ⊗ₜ z) ⊗ₜ Pi.basisFun K (Fin 2) 1 := by
  simp [symIncl, koszulDiff_tmul_ιMulti]

/-- `symIncl` is injective (immediate from `koszul_exact_jordanBlock_two`). -/
lemma symIncl_injective (n : ℕ) : Function.Injective (symIncl K n) := by
  have hkd := (koszul_exact_jordanBlock_two (K := K) n).1
  intro z₁ z₂ h
  have h1 : koszulDiff K (Fin 2 → K) n
      (exteriorPower.ιMulti K 2 (Pi.basisFun K (Fin 2)) ⊗ₜ z₁) =
      koszulDiff K (Fin 2 → K) n
      (exteriorPower.ιMulti K 2 (Pi.basisFun K (Fin 2)) ⊗ₜ z₂) :=
    (TensorProduct.comm K (Fin 2 → K) (Sym[K]^(n + 1) (Fin 2 → K))).injective h
  have h2 := hkd h1
  let ω : ⋀[K]^2 (Fin 2 → K) := exteriorPower.ιMulti K 2 (Pi.basisFun K (Fin 2))
  let b2 := (Pi.basisFun K (Fin 2)).exteriorPower 2
  let topIdx : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, Fintype.card_fin 2⟩
  have hω_top : ω = b2 topIdx := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    dsimp only [ω, b2, topIdx]
    apply congrArg (exteriorPower.ιMulti K 2)
    funext j
    simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    have hord := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin 2)))
      (Fintype.card_fin 2) (fun _ ↦ Finset.mem_univ _) strictMono_id
    exact congrArg (Pi.basisFun K (Fin 2)) (congrFun hord j)
  let φ : Module.Dual K (⋀[K]^2 (Fin 2 → K)) := b2.coord topIdx
  have hφ : φ ω = 1 := by
    rw [hω_top]
    simp [φ, b2.coord_apply, b2.repr_self]
  have happ : TensorProduct.lid K (Sym[K]^n (Fin 2 → K))
      (TensorProduct.map φ LinearMap.id (ω ⊗ₜ z₁)) =
      TensorProduct.lid K (Sym[K]^n (Fin 2 → K))
      (TensorProduct.map φ LinearMap.id (ω ⊗ₜ z₂)) :=
    congrArg (fun t ↦ TensorProduct.lid K (Sym[K]^n (Fin 2 → K))
      (TensorProduct.map φ LinearMap.id t)) h2
  simpa [hφ] using happ

/-- `symIncl` is `SL_2(K)`-equivariant (`det g = 1`). -/
lemma symIncl_naturality (n : ℕ) (g : Module.End K (Fin 2 → K)) (hdet : LinearMap.det g = 1)
    (z : Sym[K]^n(Fin 2 → K)) :
    TensorProduct.map (symMap (n + 1) g) g (symIncl K n z) = symIncl K n (symMap n g z) := by
  let b := Pi.basisFun K (Fin 2)
  let ω : ⋀[K]^2 (Fin 2 → K) := exteriorPower.ιMulti K 2 b
  have hω_fix : extMap 2 g ω = ω := by
    have hdet' : LinearMap.det g = g (b 0) 0 * g (b 1) 1 - g (b 1) 0 * g (b 0) 1 := by
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_repr]
    have hg0 : g (b 0) = g (b 0) 0 • b 0 + g (b 0) 1 • b 1 := by
      ext i; fin_cases i <;> simp [b]
    have hg1 : g (b 1) = g (b 1) 0 • b 0 + g (b 1) 1 • b 1 := by
      ext i; fin_cases i <;> simp [b]
    have hfun : (g ∘ b) = ![g (b 0), g (b 1)] := by
      funext i; fin_cases i <;> rfl
    have hb_vec : (b : Fin 2 → Fin 2 → K) = ![b 0, b 1] := by
      funext i; fin_cases i <;> rfl
    have hswap : exteriorPower.ιMulti K 2 ![b 1, b 0] = -ω := by
      have h := (exteriorPower.ιMulti K 2).map_perm (b : Fin 2 → Fin 2 → K) (Equiv.swap 0 1)
      have hsw : ((b : Fin 2 → Fin 2 → K) ∘ Equiv.swap (0 : Fin 2) 1) = ![b 1, b 0] := by
        funext i; fin_cases i <;> simp
      rw [hsw, Equiv.Perm.sign_swap Fin.zero_ne_one] at h
      simpa [ω] using h
    have h00 : exteriorPower.ιMulti K 2 ![b 0, b 0] = 0 :=
      (exteriorPower.ιMulti K 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl Fin.zero_ne_one
    have h11 : exteriorPower.ιMulti K 2 ![b 1, b 1] = 0 :=
      (exteriorPower.ιMulti K 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl Fin.zero_ne_one
    have hexp : ∀ u₁ u₂ : Fin 2 → K,
        exteriorPower.ιMulti K 2 ![u₁ + u₂, g (b 1)] =
          exteriorPower.ιMulti K 2 ![u₁, g (b 1)] + exteriorPower.ιMulti K 2 ![u₂, g (b 1)] := by
      intro u₁ u₂
      have h := (exteriorPower.ιMulti K 2).map_update_add ![u₁, g (b 1)] 0 u₁ u₂
      have h0 : Function.update ![u₁, g (b 1)] 0 (u₁ + u₂) = ![u₁ + u₂, g (b 1)] := by
        funext i; fin_cases i <;> simp
      have h1 : Function.update ![u₁, g (b 1)] 0 u₁ = ![u₁, g (b 1)] := by
        funext i; fin_cases i <;> simp
      have h2 : Function.update ![u₁, g (b 1)] 0 u₂ = ![u₂, g (b 1)] := by
        funext i; fin_cases i <;> simp
      rw [h0, h1, h2] at h; exact h
    have hexp_r : ∀ v u₁ u₂ : Fin 2 → K,
        exteriorPower.ιMulti K 2 ![v, u₁ + u₂] =
          exteriorPower.ιMulti K 2 ![v, u₁] + exteriorPower.ιMulti K 2 ![v, u₂] := by
      intro v u₁ u₂
      have h := (exteriorPower.ιMulti K 2).map_update_add ![v, u₁] 1 u₁ u₂
      have h0 : Function.update ![v, u₁] 1 (u₁ + u₂) = ![v, u₁ + u₂] := by
        funext i; fin_cases i <;> simp
      have h1 : Function.update ![v, u₁] 1 u₁ = ![v, u₁] := by
        funext i; fin_cases i <;> simp
      have h2 : Function.update ![v, u₁] 1 u₂ = ![v, u₂] := by
        funext i; fin_cases i <;> simp
      rw [h0, h1, h2] at h; exact h
    have hsmul_l : ∀ (c : K) (u v : Fin 2 → K),
        exteriorPower.ιMulti K 2 ![c • u, v] = c • exteriorPower.ιMulti K 2 ![u, v] := by
      intro c u v
      have h := (exteriorPower.ιMulti K 2).map_update_smul ![u, v] 0 c u
      have h0 : Function.update ![u, v] 0 (c • u) = ![c • u, v] := by
        funext i; fin_cases i <;> simp
      have h1 : Function.update ![u, v] 0 u = ![u, v] := by
        funext i; fin_cases i <;> simp
      rw [h0, h1] at h; exact h
    have hsmul_r : ∀ (c : K) (u v : Fin 2 → K),
        exteriorPower.ιMulti K 2 ![u, c • v] = c • exteriorPower.ιMulti K 2 ![u, v] := by
      intro c u v
      have h := (exteriorPower.ιMulti K 2).map_update_smul ![u, v] 1 c v
      have h0 : Function.update ![u, v] 1 (c • v) = ![u, c • v] := by
        funext i; fin_cases i <;> simp
      have h1 : Function.update ![u, v] 1 v = ![u, v] := by
        funext i; fin_cases i <;> simp
      rw [h0, h1] at h; exact h
    rw [extMap, exteriorPower.map_apply_ιMulti, hfun]
    rw [hg0, hexp, hsmul_l, hsmul_l, hg1, hexp_r, hexp_r, hsmul_r, hsmul_r, hsmul_r, hsmul_r,
      h00, h11, hswap, ← hb_vec]
    change g (b 0) 0 • (g (b 1) 0 • 0 + g (b 1) 1 • ω) +
      g (b 0) 1 • (g (b 1) 0 • (-ω) + g (b 1) 1 • 0) = ω
    have hcomb : g (b 0) 0 • (g (b 1) 0 • (0 : ⋀[K]^2 (Fin 2 → K)) + g (b 1) 1 • ω) +
        g (b 0) 1 • (g (b 1) 0 • (-ω) + g (b 1) 1 • 0) =
        (g (b 0) 0 * g (b 1) 1 - g (b 1) 0 * g (b 0) 1) • ω := by
      simp only [smul_zero, zero_add, add_zero, smul_neg, smul_smul, sub_smul]
      rw [mul_comm (g (b 0) 1) (g (b 1) 0), sub_eq_add_neg]
    rw [hcomb, ← hdet', hdet, one_smul]
  have hkd := koszulDiff_naturality g n (ω ⊗ₜ z)
  rw [TensorProduct.map_tmul, hω_fix] at hkd
  have hcomm : ∀ y : (Fin 2 → K) ⊗[K] (Sym[K]^(n + 1) (Fin 2 → K)),
      TensorProduct.map (symMap (n + 1) g) g (TensorProduct.comm K _ _ y) =
      TensorProduct.comm K _ _ (TensorProduct.map g (symMap (n + 1) g) y) := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => simp [map_add, ha, hb]
  change TensorProduct.map (symMap (n + 1) g) g
      (TensorProduct.comm K _ _ (koszulDiff K (Fin 2 → K) n (ω ⊗ₜ z))) =
    TensorProduct.comm K _ _ (koszulDiff K (Fin 2 → K) n (ω ⊗ₜ symMap n g z))
  rw [hcomm, ← hkd]

/-- **Euler contraction identity**: `symContract K n ∘ symIncl K n = ((n + 2 : ℕ) : K) • id`.
In characteristic `p`, taking `n = p - 2` gives `symContract ∘ symIncl = 0`. -/
theorem symContract_comp_symIncl (n : ℕ) :
    (symContract K n).comp (symIncl K n) = ((n + 2 : ℕ) : K) • LinearMap.id := by
  apply SymmetricPower.ext
  intro w
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, symIncl_apply, map_sub,
    symMul_tmul_tprod, symContract_tprod_tmul]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.succAbove_zero, Fin.cons_succ, sympForm_apply, Pi.basisFun_apply,
    Pi.single_apply]
  have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  simp only [↓reduceIte, h01, h10, mul_one, mul_zero, one_mul, zero_mul, sub_zero, zero_sub,
    one_smul, neg_smul]
  have htail : ∀ j : Fin n,
      (w j 1 • (⨂ₛ[K] i : Fin n,
          Fin.cons (α := fun _ ↦ Fin 2 → K) (Pi.single 1 1) w (j.succ.succAbove i))) -
      (-(w j 0) • (⨂ₛ[K] i : Fin n,
          Fin.cons (α := fun _ ↦ Fin 2 → K) (Pi.single 0 1) w (j.succ.succAbove i))) =
      ⨂ₛ[K] i : Fin n, w i := by
    intro j
    rcases n with _ | m
    · exact j.elim0
    rw [neg_smul, sub_neg_eq_add]
    let v₀ : Fin (m + 1) → (Fin 2 → K) :=
      fun i ↦ Fin.cons (α := fun _ ↦ Fin 2 → K) (w j) w (j.succ.succAbove i)
    have hupd : ∀ u : Fin 2 → K,
        (fun i : Fin (m + 1) ↦ Fin.cons (α := fun _ ↦ Fin 2 → K) u w (j.succ.succAbove i)) =
          Function.update v₀ 0 u := fun u ↦ by
      funext i
      refine Fin.cases ?_ ?_ i
      · have h0 : j.succ.succAbove (0 : Fin (m + 1)) = 0 :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
        simp [h0]
      · intro k
        have hsucc : j.succ.succAbove k.succ = (j.succAbove k).succ := Fin.succ_succAbove_succ j k
        simp [v₀, hsucc, Fin.succ_ne_zero]
    have hcomb : w j 1 • (Pi.single (1 : Fin 2) (1 : K) : Fin 2 → K) +
        w j 0 • (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) = w j := by
      ext t; fin_cases t <;> simp
    change w j 1 • SymmetricPower.tprod K _ + w j 0 • SymmetricPower.tprod K _ =
      SymmetricPower.tprod K w
    rw [hupd (Pi.single 1 1), hupd (Pi.single 0 1),
      ← (SymmetricPower.tprod K).map_update_smul, ← (SymmetricPower.tprod K).map_update_smul,
      ← (SymmetricPower.tprod K).map_update_add, hcomb]
    have hv₀_eq : Function.update v₀ 0 (w j) = v₀ := by
      rw [← hupd (w j)]
    rw [hv₀_eq]
    let σ : Equiv.Perm (Fin (m + 1)) :=
      Equiv.ofBijective (Fin.cases j j.succAbove)
        ⟨fun a b h ↦ by
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · rfl
          · simp only [Fin.cases_zero, Fin.cases_succ] at h
            exact absurd h.symm (Fin.succAbove_ne j b')
          · simp only [Fin.cases_zero, Fin.cases_succ] at h
            exact absurd h (Fin.succAbove_ne j a')
          · simp only [Fin.cases_succ] at h
            exact congrArg Fin.succ (Fin.succAbove_right_injective h),
         fun x ↦ by
          by_cases hxj : x = j
          · exact ⟨0, by simp [hxj]⟩
          · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hxj
            exact ⟨k.succ, by simp [hk]⟩⟩
    have hv₀_perm : v₀ = w ∘ σ := by
      funext i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · have h0 : j.succ.succAbove (0 : Fin (m + 1)) = 0 :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
        change Fin.cons (α := fun _ ↦ Fin 2 → K) (w j) w (j.succ.succAbove 0) =
          w (Fin.cases j j.succAbove 0)
        simp [h0]
      · have hsucc : j.succ.succAbove k.succ = (j.succAbove k).succ := Fin.succ_succAbove_succ j k
        change Fin.cons (α := fun _ ↦ Fin 2 → K) (w j) w (j.succ.succAbove k.succ) =
          w (Fin.cases j j.succAbove k.succ)
        simp [hsucc]
    rw [hv₀_perm]
    exact SymmetricPower.tprod_equiv (R := K) σ w
  have hdiff :
      (⨂ₛ[K] i, w i) +
        ∑ x : Fin n, w x 1 • (⨂ₛ[K] i : Fin n,
          Fin.cons (α := fun _ ↦ Fin 2 → K) (Pi.single 1 1) w (x.succ.succAbove i)) -
      (-((⨂ₛ[K] i, w i)) +
        ∑ x : Fin n, -(w x 0) • (⨂ₛ[K] i : Fin n,
          Fin.cons (α := fun _ ↦ Fin 2 → K) (Pi.single 0 1) w (x.succ.succAbove i))) =
      ((n + 2 : ℕ) : K) • (⨂ₛ[K] i, w i) := by
    calc _ = ((⨂ₛ[K] i, w i) + (⨂ₛ[K] i, w i)) +
            ∑ x : Fin n,
              (w x 1 • (⨂ₛ[K] i : Fin n,
                  Fin.cons (α := fun _ ↦ Fin 2 → K) (Pi.single 1 1) w (x.succ.succAbove i)) -
               -(w x 0) • (⨂ₛ[K] i : Fin n,
                  Fin.cons (α := fun _ ↦ Fin 2 → K) (Pi.single 0 1) w (x.succ.succAbove i))) := by
          rw [Finset.sum_sub_distrib]
          abel
      _ = ((⨂ₛ[K] i, w i) + (⨂ₛ[K] i, w i)) + ∑ _x : Fin n, (⨂ₛ[K] i, w i) := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ htail j
      _ = ((n + 2 : ℕ) : K) • (⨂ₛ[K] i, w i) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K]
          push_cast
          module
  simp_rw [← neg_smul]
  exact hdiff

/-- Explicit action of `symContract K n` on `symTwoBasis K (n + 1) ⟨k + 1, _⟩ ⊗ e_0`:
it sends it to `((k + 1 : ℕ) : K) • symTwoBasis K n k`. -/
lemma symContract_symTwoBasis_succ_zero (n : ℕ) (k : Fin (n + 1)) :
    symContract K n (symTwoBasis K (n + 1) ⟨k.1 + 1, by omega⟩ ⊗ₜ Pi.basisFun K (Fin 2) 0) =
      ((k.1 + 1 : ℕ) : K) • symTwoBasis K n k := by
  rw [symTwoBasis_eq_tprod, symContract_tprod_tmul]
  let g : Fin (n + 1) → Fin 2 := fun j ↦ if j.1 < k.1 + 1 then (1 : Fin 2) else 0
  have hterm : ∀ j : Fin (n + 1),
      sympForm K (Pi.basisFun K (Fin 2) 0) (Pi.basisFun K (Fin 2) (g j)) •
        (⨂ₛ[K] i : Fin n, Pi.basisFun K (Fin 2) (g (j.succAbove i))) =
      if j.1 < k.1 + 1 then symTwoBasis K n k else 0 := fun j ↦ by
    by_cases hj : j.1 < k.1 + 1
    · have hgj : g j = 1 := by simp only [g, hj, ↓reduceIte]
      have hω : sympForm K (Pi.basisFun K (Fin 2) 0) (Pi.basisFun K (Fin 2) (g j)) = 1 := by
        rw [hgj]; simp [sympForm_apply, Pi.basisFun_apply]
      simp only [hj, ↓reduceIte, hω, one_smul]
      rw [tprod_basisFun_eq_symTwoBasis]
      congr 1
      ext
      dsimp
      have hcard : Fintype.card {i : Fin n // g (j.succAbove i) = 1} = Fintype.card (Fin k.1) :=
        Fintype.card_congr
          { toFun := fun i ↦ ⟨if (j.succAbove i.1).1 < j.1 then (j.succAbove i.1).1
              else (j.succAbove i.1).1 - 1, by
              have hi := i.2
              dsimp [g] at hi
              split_ifs at hi with hlt
              · split_ifs with hlt2
                · omega
                · have hne := Fin.succAbove_ne j i.1
                  have hne' : (j.succAbove i.1).1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
                  omega
              · exact absurd hi (by decide)⟩
            invFun := fun t ↦
              if ht : t.1 < j.1 then
                let x : Fin (n + 1) := ⟨t.1, by have := k.2; omega⟩
                have hxne : x ≠ j := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [x] at this; omega
                let i := (Fin.exists_succAbove_eq hxne).choose
                have hi : j.succAbove i = x := (Fin.exists_succAbove_eq hxne).choose_spec
                ⟨i, by rw [hi]; dsimp [g, x]; simp only [show t.1 < k.1 + 1 by omega, ↓reduceIte]⟩
              else
                let x : Fin (n + 1) := ⟨t.1 + 1, by have := k.2; omega⟩
                have hxne : x ≠ j := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [x] at this; omega
                let i := (Fin.exists_succAbove_eq hxne).choose
                have hi : j.succAbove i = x := (Fin.exists_succAbove_eq hxne).choose_spec
                ⟨i, by
                  rw [hi]
                  dsimp [g, x]
                  simp only [show t.1 + 1 < k.1 + 1 by omega, ↓reduceIte]⟩
            left_inv := fun i ↦ by
              apply Subtype.ext
              apply Fin.succAbove_right_injective (p := j)
              by_cases hlt : (j.succAbove i.1).1 < j.1
              · simp only [hlt, ↓reduceIte, ↓reduceDIte]
                have hxne : (⟨(j.succAbove i.1).1, by have := k.2; omega⟩ : Fin (n + 1)) ≠ j :=
                  fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
                have hi := (Fin.exists_succAbove_eq hxne).choose_spec
                rw [hi]
              · simp only [hlt, ↓reduceIte]
                have hne : (j.succAbove i.1).1 ≠ j.1 := fun h ↦
                  Fin.succAbove_ne j i.1 (Fin.ext h)
                have hnot : ¬ (j.succAbove i.1).1 - 1 < j.1 := by omega
                simp only [hnot, ↓reduceDIte]
                have hxne : (⟨(j.succAbove i.1).1 - 1 + 1, by have := k.2; omega⟩ : Fin (n + 1)) ≠
                    j := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
                have hi := (Fin.exists_succAbove_eq hxne).choose_spec
                rw [hi]
                exact Fin.ext (by dsimp; omega)
            right_inv := fun t ↦ by
              apply Fin.ext
              by_cases ht : t.1 < j.1
              · simp only [ht, ↓reduceDIte]
                have hxne : (⟨t.1, by have := k.2; omega⟩ : Fin (n + 1)) ≠ j := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                have hi := (Fin.exists_succAbove_eq hxne).choose_spec
                rw [hi]
                simp [ht]
              · simp only [ht, ↓reduceDIte]
                have hxne : (⟨t.1 + 1, by have := k.2; omega⟩ : Fin (n + 1)) ≠ j := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                have hi := (Fin.exists_succAbove_eq hxne).choose_spec
                rw [hi]
                have hnot : ¬ t.1 + 1 < j.1 := by omega
                simp [hnot] }
      rw [Fintype.card_subtype, Fintype.card_fin] at hcard
      exact hcard
    · have hgj : g j = 0 := by simp only [g, hj, ↓reduceIte]
      have hω : sympForm K (Pi.basisFun K (Fin 2) 0) (Pi.basisFun K (Fin 2) (g j)) = 0 := by
        rw [hgj]; simp [sympForm_apply, Pi.basisFun_apply]
      rw [hω, zero_smul]
      simp only [hj, ↓reduceIte]
  change ∑ j : Fin (n + 1), sympForm K (Pi.basisFun K (Fin 2) 0)
      (Pi.basisFun K (Fin 2) (g j)) •
      (⨂ₛ[K] i : Fin n, Pi.basisFun K (Fin 2) (g (j.succAbove i))) = _
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ j.1 < k.1 + 1)).card =
      k.1 + 1 := by
    have hbij : Fintype.card {j : Fin (n + 1) // j.1 < k.1 + 1} = Fintype.card (Fin (k.1 + 1)) :=
      Fintype.card_congr
        { toFun := fun j ↦ ⟨j.1.1, j.2⟩
          invFun := fun i ↦ ⟨⟨i.1, by have := k.2; omega⟩, i.2⟩
          left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
          right_inv := fun _ ↦ Fin.ext rfl }
    rw [Fintype.card_subtype, Fintype.card_fin] at hbij
    exact hbij
  rw [hcard, Nat.cast_smul_eq_nsmul]

/-- In characteristic `p`, `symContract K (p - 2)` is surjective onto `Sym^(p - 2)(K^2)`. -/
lemma symContract_surjective (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2) :
    Function.Surjective (symContract K (p - 2)) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (symTwoBasis K (p - 2)).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have hne : ((k.1 + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ k.1 + 1 := (CharP.cast_eq_zero_iff K p _).mp h0
    have hle : p ≤ k.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    have := k.2
    omega
  refine ⟨((k.1 + 1 : ℕ) : K)⁻¹ •
      (symTwoBasis K (p - 2 + 1) ⟨k.1 + 1, by omega⟩ ⊗ₜ Pi.basisFun K (Fin 2) 0), ?_⟩
  rw [map_smul, symContract_symTwoBasis_succ_zero, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- In characteristic `p`, `Sym^(p - 1)(J_2)` is a single Jordan block `J_p`. -/
theorem blockCount_symMap_pred_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    blockCount (symMap (p - 1) (jordanBlock K 2)) d = if d = p then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hunip : IsUnipotent (symMap (p - 1) (jordanBlock K 2)) := by
    rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
    refine ⟨1, ?_⟩
    have hpow : ∀ n, (symMap (p - 1) (jordanBlock K 2)) ^ n =
        symMap (p - 1) ((jordanBlock K 2) ^ n) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, pow_zero]
        apply SymmetricPower.ext
        intro w
        simp [symMap]
      | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        apply SymmetricPower.ext
        intro w
        simp [symMap, Module.End.mul_apply]
    rw [pow_one, hpow p]
    have hj2p : (jordanBlock K 2) ^ p = 1 := by
      have hsub := sub_one_pow_prime_pow p (e := 1) (jordanBlock K 2)
      rw [pow_one, jordanBlock_sub_one] at hsub
      have hshift : shift K 2 ^ p = 0 := by
        refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
        rw [shift_pow_apply]
        simp [not_lt.mpr (by omega : 2 ≤ i.1 + p)]
      rw [hshift] at hsub
      exact sub_eq_zero.mp hsub.symm
    rw [hj2p]
    apply SymmetricPower.ext
    intro w
    simp [symMap]
  let B := symTwoBasis K (p - 1)
  have hfin : finrank K (Sym[K]^(p - 1) (Fin 2 → K)) = p := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
    omega
  have hker : finrank K (LinearMap.ker (symMap (p - 1) (jordanBlock K 2) - 1)) = 1 := by
    let eKer : K ≃ₗ[K] LinearMap.ker (symMap (p - 1) (jordanBlock K 2) - 1) :=
      { toFun := fun c ↦ ⟨c • B ⟨0, by omega⟩, by
          rw [LinearMap.mem_ker, map_smul, LinearMap.sub_apply, Module.End.one_apply]
          have h0 : symMap (p - 1) (jordanBlock K 2) (B ⟨0, by omega⟩) = B ⟨0, by omega⟩ := by
            change symMap (p - 1) (jordanBlock K 2) (symTwoBasis K (p - 1) ⟨0, by omega⟩) = _
            rw [symMap_jordanBlock_two_symTwoBasis]
            simp [B]
          rw [h0, sub_self, smul_zero]⟩
        map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
        map_smul' := fun r a ↦ Subtype.ext (mul_smul r a _)
        invFun := fun v ↦ B.repr v.1 ⟨0, by omega⟩
        left_inv := fun c ↦ by simp
        right_inv := fun v ↦ by
          apply Subtype.ext
          apply B.repr.injective
          ext j
          have hv : (symMap (p - 1) (jordanBlock K 2) - 1) v.1 = 0 := LinearMap.mem_ker.mp v.2
          have hzero : ∀ r : ℕ, (hr : 1 ≤ r) → (hrp : r < p) →
              B.repr v.1 ⟨p - r, by omega⟩ = 0 := by
            intro r
            induction r using Nat.strong_induction_on with
            | h r ih =>
              intro hr hrp
              have hcoord := congrArg (fun x ↦ B.repr x ⟨p - r - 1, by omega⟩) hv
              rw [map_zero, Finsupp.zero_apply, ← B.sum_repr v.1, map_sum, map_sum,
                Finsupp.coe_finsetSum, Finset.sum_apply] at hcoord
              have hterm : ∀ k : Fin (p - 1 + 1),
                  B.repr ((symMap (p - 1) (jordanBlock K 2) - 1) (B.repr v.1 k • B k))
                      ⟨p - r - 1, by omega⟩ =
                    if k.1 = p - r then ((k.1 : ℕ) : K) * B.repr v.1 k else 0 := fun k ↦ by
                rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
                have hdiff : (symMap (p - 1) (jordanBlock K 2) - 1) (B k) =
                    ∑ t : Fin k.1, ((k.1.choose t.1 : ℕ) : K) • B ⟨t.1, by have := k.2; omega⟩ := by
                  change symMap (p - 1) (jordanBlock K 2) (symTwoBasis K (p - 1) k) - B k = _
                  rw [symMap_jordanBlock_two_symTwoBasis, Fin.sum_univ_castSucc]
                  simp [B]
                rw [hdiff, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
                by_cases hkeq : k.1 = p - r
                · simp only [hkeq, ↓reduceIte]
                  rw [Finset.sum_eq_single (⟨p - r - 1, by omega⟩ : Fin k.1)]
                  · have hfin_eq : (⟨p - r - 1, by have := k.2; omega⟩ : Fin (p - 1 + 1)) =
                        ⟨p - r - 1, by omega⟩ := Fin.ext rfl
                    rw [map_smul, Finsupp.smul_apply, hfin_eq, B.repr_self, Finsupp.single_eq_same,
                      smul_eq_mul, mul_one, mul_comm]
                    dsimp only
                    have hch : (p - r).choose (p - r - 1) = p - r := by
                      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ p - r)
                      rw [ht, Nat.add_sub_cancel, Nat.choose_succ_self_right]
                    rw [hch]
                  · intro t _ htne
                    rw [map_smul, Finsupp.smul_apply, B.repr_self]
                    have hne : (⟨t.1, by have := k.2; omega⟩ : Fin (p - 1 + 1)) ≠
                        ⟨p - r - 1, by omega⟩ := fun h ↦ by
                      have := congrArg Fin.val h; dsimp at this
                      exact htne (Fin.ext this)
                    rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
                · simp only [hkeq, ↓reduceIte]
                  by_cases hkgt : p - r < k.1
                  · have hk_zero : B.repr v.1 k = 0 := by
                      have hsub : k = ⟨p - (p - k.1), by have := k.2; omega⟩ := by
                        apply Fin.ext; dsimp; have := k.2; omega
                      rw [hsub]
                      exact ih (p - k.1) (by omega) (by have := k.2; omega) (by omega)
                    rw [hk_zero, zero_mul]
                  · have hsum0 : ∑ t : Fin k.1,
                        B.repr (((k.1.choose t.1 : ℕ) : K) • B ⟨t.1, by have := k.2; omega⟩)
                          ⟨p - r - 1, by omega⟩ = 0 := by
                      refine Finset.sum_eq_zero fun t _ ↦ ?_
                      rw [map_smul, Finsupp.smul_apply, B.repr_self]
                      have hne : (⟨t.1, by have := k.2; omega⟩ : Fin (p - 1 + 1)) ≠
                          ⟨p - r - 1, by omega⟩ := fun h ↦ by
                        have := congrArg Fin.val h; dsimp at this
                        have := t.2; omega
                      rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
                    rw [hsum0, mul_zero]
              simp_rw [hterm] at hcoord
              rw [Finset.sum_eq_single (⟨p - r, by omega⟩ : Fin (p - 1 + 1))] at hcoord
              · simp only [↓reduceIte] at hcoord
                have hne : ((p - r : ℕ) : K) ≠ 0 := by
                  intro h0
                  have hdvd : p ∣ p - r := (CharP.cast_eq_zero_iff K p _).mp h0
                  have hle : p ≤ p - r := Nat.le_of_dvd (by omega) hdvd
                  omega
                exact (mul_eq_zero.mp hcoord).resolve_left hne
              · intro k _ hkne
                have : k.1 ≠ p - r := fun h ↦ hkne (Fin.ext h)
                simp [this]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
          by_cases hj0 : j.1 = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hjeq]
            simp
          · have hj_zero : B.repr v.1 j = 0 := by
              have hjeq : j = ⟨p - (p - j.1), by have := j.2; omega⟩ := by
                apply Fin.ext; dsimp; have := j.2; omega
              rw [hjeq]
              exact hzero (p - j.1) (by have := j.2; omega) (by omega)
            have hne : (⟨0, by omega⟩ : Fin (p - 1 + 1)) ≠ j := fun h ↦
              hj0 (congrArg Fin.val h).symm
            rw [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_eq_of_ne hne.symm,
              smul_zero, hj_zero] }
    rw [← eKer.finrank_eq, finrank_self]
  rw [blockCount_eq_single_of_finrank_ker_eq_one hunip hker d, hfin]

end SymplecticContraction

section SplitBarrier

variable {K : Type} [Field K]

/-- The `SL_2(K)`-equivariant square-zero endomorphism `ρ = ι ∘ π` on
`T(p) = Sym^(p - 1)(K^2) ⊗ K^2` (`results/half-spin-oddp-ar-referee.md` §3.3, `4e66299`). -/
noncomputable def splitRho (K : Type) [Field K] (p : ℕ) :
    Module.End K ((Sym[K]^(p - 2 + 1) (Fin 2 → K)) ⊗[K] (Fin 2 → K)) :=
  (symIncl K (p - 2)).comp (symContract K (p - 2))

private lemma blockCount_symMap_congr_deg {K : Type} [Field K] {a b : ℕ} (h : a = b)
    (f : Module.End K (Fin 2 → K)) (d : ℕ) :
    blockCount (symMap a f) d = blockCount (symMap b f) d := by
  subst h; rfl

private lemma isUnipotent_symMap_jordanBlock_two {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (n : ℕ) : IsUnipotent (symMap n (jordanBlock K 2)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
  refine ⟨1, ?_⟩
  have hpow : ∀ m, (symMap n (jordanBlock K 2)) ^ m = symMap n ((jordanBlock K 2) ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]; apply SymmetricPower.ext; intro w; simp [symMap]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]; apply SymmetricPower.ext; intro w
      simp [symMap, Module.End.mul_apply]
  rw [pow_one, hpow p]
  have hj2p : (jordanBlock K 2) ^ p = 1 := by
    have hsub := sub_one_pow_prime_pow p (e := 1) (jordanBlock K 2)
    rw [pow_one, jordanBlock_sub_one] at hsub
    have hshift : shift K 2 ^ p = 0 := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      rw [shift_pow_apply]; simp [not_lt.mpr (by omega : 2 ≤ i.1 + p)]
    rw [hshift] at hsub
    exact sub_eq_zero.mp hsub.symm
  rw [hj2p]; apply SymmetricPower.ext; intro w; simp [symMap]

/-- **Barrier: `(SPLIT)` fails on the `SL_2`-tilting module `T(p)`**
(`results/half-spin-oddp-ar-referee.md` §3.3, `4e66299`, accepted in
`papers/oddp-parity-note/oddp-parity-note.md` §7, `a392de0`):

Over any field `K` of odd prime characteristic `p`, on the `2p`-dimensional `SL_2(K)`-module
`T(p) = Sym^(p - 1)(K^2) ⊗ K^2`, the operator `x := 1 + splitRho K p` satisfies:
1. `x` commutes with every `g ∈ SL_2(K)` (`LinearMap.det g = 1`);
2. `(x - 1) ^ 2 = 0`, `IsUnipotent x`, and `x ^ p = 1`;
3. `blockCount x 2 = p - 1`, `blockCount x 1 = 2`, and `blockCount x d = 0` for `d ≥ 3`;
4. `sdim p x = (4 : ZMod p) ≠ 0 = sdim p (1 : Module.End K _)`
   (so `sdim(T(p), x) ≠ sdim(T(p), x^split)`);
5. On `u = J_2 ∈ SL_2(K)`, the `SL_2`-action `u_T = symMap (p - 1) J_2 ⊗ J_2` satisfies
   `InIp p u_T` and `sdim p u_T = 0`. -/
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
  let ρ : Module.End K T := splitRho K p
  let x : Module.End K T := 1 + ρ
  let uT : Module.End K T :=
    TensorProduct.map (symMap (p - 2 + 1) (jordanBlock K 2)) (jordanBlock K 2)
  have hpi_iota : (symContract K (p - 2)).comp (symIncl K (p - 2)) = 0 := by
    rw [symContract_comp_symIncl, show p - 2 + 2 = p by omega, CharP.cast_eq_zero K p, zero_smul]
  have hρ_sq : ρ ^ 2 = 0 := by
    rw [sq, Module.End.mul_eq_comp]
    change ((symIncl K (p - 2)).comp (symContract K (p - 2))).comp
        ((symIncl K (p - 2)).comp (symContract K (p - 2))) = 0
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (symContract K (p - 2)), hpi_iota,
      LinearMap.zero_comp, LinearMap.comp_zero]
  have hx_sub : x - 1 = ρ := add_sub_cancel_left 1 ρ
  have hx_sq : (x - 1) ^ 2 = 0 := by rw [hx_sub]; exact hρ_sq
  have hx_unip : IsUnipotent x := ⟨2, hx_sq⟩
  have hx_pow_p : x ^ p = 1 := by
    have hsub : x ^ p - 1 = (x - 1) ^ p := by
      simpa [pow_one] using (sub_one_pow_prime_pow p (e := 1) x).symm
    have h0 : (x - 1) ^ p = 0 := by
      calc (x - 1) ^ p = (x - 1) ^ (2 + (p - 2)) := congrArg ((x - 1) ^ ·) (by omega)
        _ = (x - 1) ^ 2 * (x - 1) ^ (p - 2) := pow_add _ _ _
        _ = 0 := by rw [hx_sq, zero_mul]
    exact sub_eq_zero.mp (hsub.trans h0)
  have hcomm : ∀ g : Module.End K (Fin 2 → K), LinearMap.det g = 1 →
      TensorProduct.map (symMap (p - 2 + 1) g) g * x =
        x * TensorProduct.map (symMap (p - 2 + 1) g) g := by
    intro g hdet
    have hcomm_ρ : TensorProduct.map (symMap (p - 2 + 1) g) g * ρ =
        ρ * TensorProduct.map (symMap (p - 2 + 1) g) g := by
      refine LinearMap.ext fun z ↦ ?_
      change TensorProduct.map (symMap (p - 2 + 1) g) g
          (symIncl K (p - 2) (symContract K (p - 2) z)) =
        symIncl K (p - 2) (symContract K (p - 2) (TensorProduct.map (symMap (p - 2 + 1) g) g z))
      rw [symIncl_naturality (p - 2) g hdet, symContract_naturality (p - 2) g z, hdet, one_smul]
    calc TensorProduct.map (symMap (p - 2 + 1) g) g * (1 + ρ)
        = TensorProduct.map (symMap (p - 2 + 1) g) g +
            TensorProduct.map (symMap (p - 2 + 1) g) g * ρ := by rw [mul_add, mul_one]
      _ = TensorProduct.map (symMap (p - 2 + 1) g) g +
            ρ * TensorProduct.map (symMap (p - 2 + 1) g) g := by rw [hcomm_ρ]
      _ = (1 + ρ) * TensorProduct.map (symMap (p - 2 + 1) g) g := by rw [add_mul, one_mul]
  have hdimT : finrank K T = 2 * p := by
    dsimp [T]
    rw [Module.finrank_tensorProduct, Module.finrank_eq_card_basis (symTwoBasis K (p - 2 + 1)),
      Fintype.card_fin, finrank_fin_fun]
    omega
  have hrank_ρ : rankSeq x 1 = p - 1 := by
    have hrange : LinearMap.range ((x - 1) ^ 1) = LinearMap.range (symIncl K (p - 2)) := by
      rw [pow_one, hx_sub]
      change LinearMap.range ((symIncl K (p - 2)).comp (symContract K (p - 2))) = _
      rw [LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (symContract_surjective p hp_odd), Submodule.map_top]
    rw [rankSeq, hrange, LinearMap.finrank_range_of_inj (symIncl_injective (p - 2)),
      Module.finrank_eq_card_basis (symTwoBasis K (p - 2)), Fintype.card_fin]
    omega
  have hsq := blockCount_of_sq_zero hx_sq
  have hbc2 : blockCount x 2 = p - 1 := hsq.2.1.trans hrank_ρ
  have hbc1 : blockCount x 1 = 2 := by
    rw [hsq.1, hdimT, hrank_ρ]
    omega
  have hbc_ge3 : ∀ d, 3 ≤ d → blockCount x d = 0 := hsq.2.2
  have hsdim_x : sdim p x = (4 : ZMod p) := by
    rw [sdim_of_sq_zero p hx_sq (by rw [hdimT]; omega), hdimT, hrank_ρ]
    have h1 : ((2 * p : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have h2 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
      simpa only [Nat.cast_one] using eq_neg_of_add_eq_zero_left this
    rw [h1, h2]
    ring
  have hsdim_1 : sdim p (1 : Module.End K T) = 0 := by
    rw [sdim_one, hdimT, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hsdim_ne : sdim p x ≠ sdim p (1 : Module.End K T) := by
    rw [hsdim_x, hsdim_1]
    intro h4
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4)
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have : p = 3 ∨ p = 4 := by omega
    rcases this with rfl | rfl
    · exact absurd hdvd (by decide)
    · exact absurd hp (by decide)
  have huT_inIp : InIp p uT := by
    have hbc_sym : ∀ d, blockCount (symMap (p - 2 + 1) (jordanBlock K 2)) d =
        blockCount (jordanBlock K p) d := fun d ↦ by
      rw [blockCount_symMap_congr_deg hp_eq (jordanBlock K 2) d,
        blockCount_symMap_pred_jordanBlock_two (K := K) p d, blockCount_jordanBlock K hp.pos d]
    have hsym_unip : IsUnipotent (symMap (p - 2 + 1) (jordanBlock K 2)) :=
      isUnipotent_symMap_jordanBlock_two p (p - 2 + 1)
    have hj2_unip : IsUnipotent (jordanBlock K 2) := ⟨2, by
      rw [jordanBlock_sub_one]
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      rw [shift_pow_apply]; simp [not_lt.mpr (by omega : 2 ≤ i.1 + 2)]⟩
    have hjp_unip : IsUnipotent (jordanBlock K p) := ⟨p, by
      rw [jordanBlock_sub_one]
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      rw [shift_pow_apply]; simp [not_lt.mpr (by omega : p ≤ i.1 + p)]⟩
    intro d hd
    have hcongr := blockCount_tensor_congr hsym_unip hjp_unip hj2_unip hj2_unip hbc_sym
      (fun _ ↦ rfl) d
    rw [hcongr, blockCount_tensor_comm]
    exact inIp_tensor_jordanBlock_prime p hj2_unip d hd
  have huT_sdim : sdim p uT = 0 := sdim_eq_zero_of_inIp p huT_inIp
  exact ⟨hcomm, hx_sq, hx_unip, hx_pow_p, hbc2, hbc1, hbc_ge3, hsdim_x, hsdim_1, hsdim_ne,
    huT_inIp, huT_sdim⟩

end SplitBarrier

end OddPBarrier
