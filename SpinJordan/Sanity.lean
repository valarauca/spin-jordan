module

public import SpinJordan.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option linter.style.header false

/-!
# Sanity checks on the definitions

Proved facts showing that the definitions of `SpinJordan/Defs.lean` mean what their docstrings
say, and that the hypotheses of `SpinJordan/Statements.lean` can be met.

* `rankSeq_jordanBlock` and `blockCount_jordanBlock` : `J_d` has rank sequence `j ↦ d - j` and
  exactly one Jordan block, of size `d`. This pins down `rankSeq` and `blockCount`.
* `isRegularUnipotent_jordanBlock` : `J_d` is regular unipotent.
* `dualProd_wPiece`, `wPiece_snd`, `wPiece_fst_apply_jordanBlock` : `W(d)` preserves the quadratic
  form `(φ, x) ↦ φ x`, and acts as `J_d` on `K^d` and as `φ ↦ φ ∘ J_d⁻¹` on `K^d*`.
* `IsSpinAction.polarBilin_map` : a spin action of `g` forces `g ∈ Sp(V, b)`.
* The case `ℓ = 1`. For `q(x, y) = x y` on `K²`, `gammaTwo` is a spin module, the regular
  unipotent `uTwo : (x, y) ↦ (x + y, y)` has the unipotent spin action `tTwo`, with shift
  `μ(x, y) = y`, and `tTwo` is one block `J_2`. This is the case `a = 0` of
  `blockCount_isSpinAction_of_pow_two`.
* `AlgebraicClosure (ZMod 2)` meets the field hypotheses of the statements.
-/

@[expose] public section

namespace SpinJordan

open Module

section JordanBlock

variable (K : Type*) [Field K]

/-- `J_d - 1 = N`. -/
theorem jordanBlock_sub_one (d : ℕ) : jordanBlock K d - 1 = shift K d := by
  simp [jordanBlock]

/-- Extension by zero, `K^(d - j) → K^d`, the range of `N^j`. -/
def extendByZero (d j : ℕ) : (Fin (d - j) → K) →ₗ[K] (Fin d → K) :=
  LinearMap.pi fun i ↦ if h : i.1 < d - j then LinearMap.proj ⟨i.1, h⟩ else 0

/-- `extendByZero` keeps the first `d - j` coordinates and pads with zeros. -/
theorem extendByZero_apply (d j : ℕ) (v : Fin (d - j) → K) (i : Fin d) :
    extendByZero K d j v i = if h : i.1 < d - j then v ⟨i.1, h⟩ else 0 := by
  by_cases h : i.1 < d - j <;> simp [extendByZero, h]

/-- `extendByZero` is injective. -/
theorem extendByZero_injective (d j : ℕ) : Function.Injective (extendByZero K d j) := by
  intro v w hvw
  funext i
  have := congr_fun hvw ⟨i.1, by omega⟩
  simpa [extendByZero_apply, i.2] using this

/-- The range of `N^j` is the span of the first `d - j` coordinate vectors. -/
theorem range_shift_pow (d j : ℕ) :
    LinearMap.range (shift K d ^ j) = LinearMap.range (extendByZero K d j) := by
  ext w
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun i ↦ v ⟨i.1 + j, by omega⟩, funext fun i ↦ ?_⟩
    rw [extendByZero_apply, shift_pow_apply]
    by_cases h : i.1 < d - j
    · have h' : i.1 + j < d := by omega
      simp only [h, h', ↓reduceDIte]
    · have h' : ¬ i.1 + j < d := by omega
      simp only [h, h', ↓reduceDIte]
  · rintro ⟨v, rfl⟩
    refine ⟨fun m ↦ if h : j ≤ m.1 then v ⟨m.1 - j, by omega⟩ else 0, funext fun i ↦ ?_⟩
    rw [extendByZero_apply, shift_pow_apply]
    by_cases h : i.1 < d - j
    · have h' : i.1 + j < d := by omega
      have h'' : j ≤ i.1 + j := by omega
      simp only [h, h', h'', ↓reduceDIte, Nat.add_sub_cancel]
    · have h' : ¬ i.1 + j < d := by omega
      simp only [h, h', ↓reduceDIte]

/-- `J_d` has rank sequence `j ↦ d - j`. -/
theorem rankSeq_jordanBlock (d j : ℕ) : rankSeq (jordanBlock K d) j = d - j := by
  rw [rankSeq, jordanBlock_sub_one, range_shift_pow,
    LinearMap.finrank_range_of_inj (extendByZero_injective K d j), finrank_fin_fun]

/-- `J_d` has exactly one Jordan block, of size `d`. -/
theorem blockCount_jordanBlock {d : ℕ} (hd : 0 < d) (e : ℕ) :
    blockCount (jordanBlock K d) e = if e = d then 1 else 0 := by
  simp only [blockCount, rankSeq_jordanBlock]
  split_ifs <;> omega

/-- `J_d` is unipotent. -/
theorem isUnipotent_jordanBlock (d : ℕ) : IsUnipotent (jordanBlock K d) := by
  rw [IsUnipotent, jordanBlock_sub_one]
  exact isNilpotent_shift K d

/-- `J_d` is regular unipotent. -/
theorem isRegularUnipotent_jordanBlock {d : ℕ} (hd : 0 < d) :
    IsRegularUnipotent (jordanBlock K d) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [finrank_fin_fun, jordanBlock_sub_one]
    exact LinearMap.ext fun v ↦ funext fun i ↦ by simp [shift_pow_apply]
  · rw [finrank_fin_fun] at h
    have := rankSeq_jordanBlock K d (d - 1)
    rw [rankSeq, h, LinearMap.range_zero, finrank_bot] at this
    omega

/-- `jordanEquiv K d` is `J_d`. -/
theorem coe_jordanEquiv (d : ℕ) : (jordanEquiv K d : Module.End K (Fin d → K)) = jordanBlock K d :=
  rfl

/-- `W(d)` preserves the quadratic form `(φ, x) ↦ φ x`, so it lies in `Sp`. -/
theorem dualProd_wPiece (d : ℕ) (x : Module.Dual K (Fin d → K) × (Fin d → K)) :
    QuadraticForm.dualProd K (Fin d → K) (wPiece K d x) = QuadraticForm.dualProd K (Fin d → K) x :=
  (QuadraticForm.dualProdIsometry (jordanEquiv K d)).map_app x

/-- `W(d)` acts on the Lagrangian `K^d` as `J_d`. -/
theorem wPiece_snd (d : ℕ) (x : Module.Dual K (Fin d → K) × (Fin d → K)) :
    (wPiece K d x).2 = jordanBlock K d x.2 :=
  rfl

/-- `W(d)` acts on the Lagrangian `K^d*` as `φ ↦ φ ∘ J_d⁻¹`. -/
theorem wPiece_fst_apply_jordanBlock (d : ℕ) (x : Module.Dual K (Fin d → K) × (Fin d → K))
    (y : Fin d → K) : (wPiece K d x).1 (jordanBlock K d y) = x.1 y := by
  rw [← coe_jordanEquiv]
  simp [wPiece, QuadraticForm.dualProdIsometry]

end JordanBlock

section Symplectic

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]

/-- The polar form of a Clifford map, `Γ(x)Γ(y) + Γ(y)Γ(x) = b(x, y)`. -/
theorem anticomm_of_sq {q : QuadraticForm K V} {A : V →ₗ[K] Module.End K S}
    (hA : ∀ x, A x * A x = algebraMap K (Module.End K S) (q x)) (x y : V) :
    A x * A y + A y * A x = algebraMap K (Module.End K S) (q.polarBilin x y) := by
  have h := hA (x + y)
  rw [map_add, add_mul, mul_add, mul_add, hA x, hA y] at h
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, map_sub, map_sub, ← h]
  abel

/-- A spin action of `g` forces `g ∈ Sp(V, b)`: `b(g x, g y) = b(x, y)`. So the statements need no
separate hypothesis that `g` is symplectic. -/
theorem IsSpinAction.polarBilin_map [CharP K 2] {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S}
    (hΓ : IsSpinModule q Γ) {g : V →ₗ[K] V} {T : Module.End K S} (hT : IsSpinAction Γ g T)
    (x y : V) : q.polarBilin (g x) (g y) = q.polarBilin x y := by
  obtain ⟨hu, μ, hμ⟩ := hT
  set A : V →ₗ[K] Module.End K S := Γ ∘ₗ g + (Algebra.linearMap K (Module.End K S)) ∘ₗ μ with hAdef
  have hAx : ∀ z, A z = Γ (g z) + algebraMap K _ (μ z) := fun z ↦ rfl
  have hconj : ∀ z, A z = T * Γ z * hu.unit⁻¹.val := fun z ↦ by
    rw [hμ z, ← hAx, mul_assoc, IsUnit.mul_val_inv, mul_one]
  have hsq : ∀ z, A z * A z = algebraMap K _ (q z) := fun z ↦ by
    rw [hconj]
    simp only [mul_assoc]
    rw [← mul_assoc (↑hu.unit⁻¹) T, IsUnit.val_inv_mul, one_mul, ← mul_assoc (Γ z) (Γ z),
      hΓ.sq_eq, ← mul_assoc, ← Algebra.commutes, mul_assoc, IsUnit.mul_val_inv, mul_one]
  have h1 := anticomm_of_sq hsq x y
  have h2 := anticomm_of_sq hΓ.sq_eq (g x) (g y)
  have hdbl : ∀ c : Module.End K S, (2 : ℤ) • c = 0 := fun c ↦ by
    rw [two_zsmul, ← two_smul K c, CharTwo.two_eq_zero, zero_smul]
  have h3 : A x * A y + A y * A x = Γ (g x) * Γ (g y) + Γ (g y) * Γ (g x) := by
    rw [hAx, hAx]
    simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_add, smul_smul, mul_comm (μ y) (μ x)]
    abel_nf
    simp only [hdbl, zero_add]
  rw [h3, h2] at h1
  have hS : Nontrivial S := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [hΓ.finrank_eq]
    positivity
  exact (algebraMap K (Module.End K S)).injective h1

end Symplectic

section RankOne

variable (K : Type*) [Field K]

/-- The hyperbolic form `q(x, y) = x y` on `K²`, with polar form
`b((x, y), (x', y')) = x y' + x' y`. -/
noncomputable def qTwo : QuadraticForm K (K × K) :=
  QuadraticMap.linMulLin (LinearMap.fst K K K) (LinearMap.snd K K K)

/-- `E₁₀ : (s₀, s₁) ↦ (0, s₀)`. -/
def eLow : Module.End K (K × K) :=
  LinearMap.inr K K K ∘ₗ LinearMap.fst K K K

/-- `E₀₁ : (s₀, s₁) ↦ (s₁, 0)`. -/
def eHigh : Module.End K (K × K) :=
  LinearMap.inl K K K ∘ₗ LinearMap.snd K K K

/-- The Clifford map `Γ(x, y) = x E₁₀ + y E₀₁` on `S = K² = Λ(K)`. -/
def gammaTwo : K × K →ₗ[K] Module.End K (K × K) :=
  (LinearMap.fst K K K).smulRight (eLow K) + (LinearMap.snd K K K).smulRight (eHigh K)

/-- The regular unipotent `(x, y) ↦ (x + y, y)` in `Sp_2(K)`, of type `V(2)`. -/
def uTwo : Module.End K (K × K) :=
  1 + eHigh K

/-- Its spin action `1 + Γ(1, 0)`. -/
def tTwo : Module.End K (K × K) :=
  1 + eLow K

/-- `Γ(x, y)(s₀, s₁) = (y s₁, x s₀)`. -/
theorem gammaTwo_apply (v s : K × K) : gammaTwo K v s = (v.2 * s.2, v.1 * s.1) := by
  simp [gammaTwo, eLow, eHigh]

/-- `E₁₀² = 0`. -/
theorem eLow_mul_eLow : eLow K * eLow K = 0 := by
  ext <;> simp [eLow]

/-- `E₀₁² = 0`. -/
theorem eHigh_mul_eHigh : eHigh K * eHigh K = 0 := by
  ext <;> simp [eHigh]

/-- `gammaTwo` is a spin module for `qTwo`. -/
theorem isSpinModule_two : IsSpinModule (qTwo K) (gammaTwo K) where
  nondegenerate := by
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · have h1 := hv (1, 0)
      have h2 := hv (0, 1)
      simp [qTwo, QuadraticMap.polar] at h1 h2
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero]
      · linear_combination h2
      · linear_combination h1
    · have h1 := hv (1, 0)
      have h2 := hv (0, 1)
      simp [qTwo, QuadraticMap.polar] at h1 h2
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero]
      · linear_combination h2
      · linear_combination h1
  sq_eq v := LinearMap.ext fun s ↦ Prod.ext (by simp [gammaTwo_apply, qTwo])
    (by simp [gammaTwo_apply, qTwo]; ring)
  finrank_eq := by
    simp [finrank_prod]
  adjoin_eq_top := by
    rw [eq_top_iff]
    intro f _
    have hL : eLow K ∈ Algebra.adjoin K (Set.range (gammaTwo K)) :=
      Algebra.subset_adjoin ⟨(1, 0), by ext <;> simp [gammaTwo_apply, eLow]⟩
    have hH : eHigh K ∈ Algebra.adjoin K (Set.range (gammaTwo K)) :=
      Algebra.subset_adjoin ⟨(0, 1), by ext <;> simp [gammaTwo_apply, eHigh]⟩
    have hf : f = (f (1, 0)).1 • (eHigh K * eLow K) + (f (0, 1)).1 • eHigh K +
        (f (1, 0)).2 • eLow K + (f (0, 1)).2 • (eLow K * eHigh K) := by
      refine LinearMap.ext fun s ↦ ?_
      have hs : s = s.1 • ((1 : K), (0 : K)) + s.2 • ((0 : K), (1 : K)) := by
        ext <;> simp
      have key : f s = s.1 • f (1, 0) + s.2 • f (0, 1) := by
        conv_lhs => rw [hs]
        rw [map_add, map_smul, map_smul]
      rw [key]
      ext <;> simp [eLow, eHigh] <;> ring
    rw [hf]
    exact add_mem (add_mem (add_mem (Subalgebra.smul_mem _ (mul_mem hH hL) _)
      (Subalgebra.smul_mem _ hH _)) (Subalgebra.smul_mem _ hL _))
      (Subalgebra.smul_mem _ (mul_mem hL hH) _)

/-- `uTwo` is regular unipotent. -/
theorem isRegularUnipotent_uTwo : IsRegularUnipotent (uTwo K) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · simp [uTwo, finrank_prod, pow_two, eHigh_mul_eHigh]
  · have := congr($h (0, 1))
    simp [uTwo, finrank_prod, eHigh] at this

/-- `tTwo` is unipotent. -/
theorem isUnipotent_tTwo : IsUnipotent (tTwo K) :=
  ⟨2, by simp [tTwo, pow_two, eLow_mul_eLow]⟩

variable [CharP K 2]

/-- `tTwo` is a spin action of `uTwo` on `gammaTwo`, with shift `μ(x, y) = y`. -/
theorem isSpinAction_two : IsSpinAction (gammaTwo K) (uTwo K) (tTwo K) := by
  refine ⟨?_, LinearMap.snd K K K, fun v ↦ ?_⟩
  · have h := (isUnipotent_tTwo K).isUnit_one_add
    simpa using h
  · refine LinearMap.ext fun s ↦ Prod.ext ?_ ?_
    · simp [gammaTwo_apply, tTwo, uTwo, eLow, eHigh]
      ring_nf
      rw [CharTwo.two_eq_zero]
      ring
    · simp [gammaTwo_apply, tTwo, uTwo, eLow, eHigh]
      ring_nf
      rw [CharTwo.two_eq_zero]
      ring

end RankOne

section RankOneJordan

variable (K : Type*) [Field K]

/-- The range of `E₁₀` is the second coordinate line. -/
theorem range_eLow : LinearMap.range (eLow K) = LinearMap.range (LinearMap.inr K K K) := by
  rw [eLow, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    LinearMap.fst_surjective)]

/-- `tTwo` is one Jordan block `J_2`, the case `a = 0` of `blockCount_isSpinAction_of_pow_two`:
`2^(2^0 - 0 - 1) = 1` block of size `2^(0+1) = 2`. -/
theorem blockCount_tTwo (d : ℕ) : blockCount (tTwo K) d = if d = 2 then 1 else 0 := by
  have hsub : tTwo K - 1 = eLow K := by simp [tTwo]
  have r : ∀ j, rankSeq (tTwo K) j = 2 - j := by
    intro j
    rw [rankSeq, hsub]
    rcases j with _ | _ | j
    · rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top, finrank_prod,
        finrank_self]
    · rw [pow_one, range_eLow, LinearMap.finrank_range_of_inj LinearMap.inr_injective]
      simp
    · rw [pow_succ, pow_succ, mul_assoc, eLow_mul_eLow, mul_zero, LinearMap.range_zero,
        finrank_bot]
      omega
  simp only [blockCount, r]
  split_ifs <;> omega

end RankOneJordan

/-- `AlgebraicClosure (ZMod 2)` is algebraically closed of characteristic 2, so it meets the field
hypotheses of every statement. -/
theorem algebraicClosure_zmod_two :
    IsAlgClosed (AlgebraicClosure (ZMod 2)) ∧ CharP (AlgebraicClosure (ZMod 2)) 2 :=
  ⟨inferInstance, inferInstance⟩

end SpinJordan
