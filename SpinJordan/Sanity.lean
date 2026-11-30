module

public import SpinJordan.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.ReduceModChar

set_option linter.style.header false

/-!
# Sanity checks on the definitions

Proved facts showing that the definitions of `SpinJordan/Defs.lean` mean what their docstrings
say, and that the hypotheses of some statements of `SpinJordan/Statements.lean` can be met in
small cases. At `ℓ = 1` the hypotheses of `isSpinAction_unique`,
`blockCount_isSpinAction_of_pow_two` and `dvd_of_blockCount_isSpinAction_ne_zero` are met, and at
`ℓ = 2` those of the last two with `a = 1` and `k′ = 1`. There is no witness for
`isSpinAction_prod` or `isSpinAction_hesselink`, nor for `dvd_of_blockCount_isSpinAction_ne_zero`
with `k′ > 1`. Its first such case, `dim V = 6`, has none.

* `rankSeq_jordanBlock` and `blockCount_jordanBlock` : `J_d` has rank sequence `j ↦ d - j` and
  exactly one Jordan block, of size `d`. This pins down `rankSeq` and `blockCount`.
* `rankSeq_prodMap`, `rankSeq_conj`, `blockCount_conj` and `blockCount_prodMap_jordanBlock` :
  `rankSeq` is additive over direct sums and invariant under conjugacy, so it is
  `j ↦ Σ_b max(b - j, 0)` over the blocks `b` of a sum of Jordan blocks, and `blockCount` counts
  blocks on `J_a ⊕ J_b`.
* `isRegularUnipotent_jordanBlock` : `J_d` is regular unipotent.
* `dualProd_wPiece`, `wPiece_snd`, `wPiece_fst_apply_jordanBlock` : `W(d)` preserves the quadratic
  form `(φ, x) ↦ φ x`, and acts as `J_d` on `K^d` and as `φ ↦ φ ∘ J_d⁻¹` on `K^d*`.
* `IsSpinAction.polarBilin_map` : a spin action of `g` forces `g ∈ Sp(V, b)`.
* The case `ℓ = 1`. For `q(x, y) = x y` on `K²`, `gammaTwo` is a spin module, the regular
  unipotent `uTwo : (x, y) ↦ (x + y, y)` has the unipotent spin action `tTwo`, with shift
  `μ(x, y) = y`, and `tTwo` is one block `J_2`. This is the case `a = 0` of
  `blockCount_isSpinAction_of_pow_two`.
* The case `ℓ = 2`. For `q(x) = x₀ x₂ + x₁ x₃` on `K⁴`, `gammaFour` is a spin module on
  `Λ(K²) = K⁴`, the regular unipotent `uFour` of `Sp_4(K)` has the unipotent spin action `tFour`,
  with shift `μ(x) = x₃`, and `tFour` is conjugate to `J_4`. This is the case `a = 1` of
  `blockCount_isSpinAction_of_pow_two` (`blockCount_isSpinAction_of_pow_two_one_witness`).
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

section JordanTypeSums

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- `(f × g) - 1 = (f - 1) × (g - 1)`. -/
theorem prodMap_sub_one (f : Module.End K M) (g : Module.End K N) :
    LinearMap.prodMap f g - 1 = LinearMap.prodMap (f - 1) (g - 1) := by
  ext <;> simp

/-- `(f × g)^j = f^j × g^j`. -/
theorem prodMap_pow (f : Module.End K M) (g : Module.End K N) (j : ℕ) :
    (LinearMap.prodMap f g) ^ j = LinearMap.prodMap (f ^ j) (g ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, LinearMap.prodMap_mul, ← pow_succ, ← pow_succ]

/-- `rankSeq` is additive over direct sums. With `rankSeq_jordanBlock` it gives
`rankSeq f j = Σ_b max(b - j, 0)` over the Jordan blocks `b` of any unipotent `f`, once `f` is
written as a sum of blocks. -/
theorem rankSeq_prodMap [FiniteDimensional K M] [FiniteDimensional K N] (f : Module.End K M)
    (g : Module.End K N) (j : ℕ) :
    rankSeq (LinearMap.prodMap f g) j = rankSeq f j + rankSeq g j := by
  rw [rankSeq, rankSeq, rankSeq, prodMap_sub_one, prodMap_pow, LinearMap.range_prodMap,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- `rankSeq` is invariant under conjugacy: if `g ∘ e = e ∘ f` for a linear isomorphism `e`, then
`f` and `g` have the same rank sequence. -/
theorem rankSeq_conj (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N)
    (h : g ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ f) (j : ℕ) : rankSeq g j = rankSeq f j := by
  have hg : g = e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap := by
    rw [← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc]
    simp
  have h1 : g - 1 = e.toLinearMap ∘ₗ (f - 1) ∘ₗ e.symm.toLinearMap := by
    rw [hg]
    ext
    simp
  have hpow : (g - 1) ^ j = e.toLinearMap ∘ₗ ((f - 1) ^ j) ∘ₗ e.symm.toLinearMap := by
    rw [h1]
    induction j with
    | zero => ext; simp
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      ext
      simp [Module.End.mul_apply]
  rw [rankSeq, rankSeq, hpow, LinearMap.range_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr e.symm.surjective, Submodule.map_top]
  exact LinearEquiv.finrank_map_eq e _

/-- `blockCount` is invariant under conjugacy. -/
theorem blockCount_conj (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N)
    (h : g ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ f) (d : ℕ) : blockCount g d = blockCount f d := by
  simp only [blockCount, rankSeq_conj f g e h]

variable (K)

/-- `J_a ⊕ J_b` has one block of size `a` and one of size `b`, so `blockCount` counts blocks on a
sum of two blocks. -/
theorem blockCount_prodMap_jordanBlock {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (e : ℕ) :
    blockCount (LinearMap.prodMap (jordanBlock K a) (jordanBlock K b)) e =
      (if e = a then 1 else 0) + (if e = b then 1 else 0) := by
  simp only [blockCount, rankSeq_prodMap, rankSeq_jordanBlock]
  split_ifs <;> omega

end JordanTypeSums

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

section RankTwo

variable (K : Type*) [Field K]

/-- `B(x, y) = x₀ y₂ + x₁ y₃` on `K⁴`, with basis `e₁, e₂, f₁, f₂` in coordinates `0` to `3`. -/
def bilFour : LinearMap.BilinForm K (Fin 4 → K) :=
  LinearMap.mk₂ K (fun x y ↦ x 0 * y 2 + x 1 * y 3)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- The hyperbolic form `q(x) = x₀ x₂ + x₁ x₃` on `K⁴`. -/
def qFour : QuadraticForm K (Fin 4 → K) :=
  (bilFour K).toQuadraticMap

/-- `q(x) = x₀ x₂ + x₁ x₃`. -/
theorem qFour_apply (x : Fin 4 → K) : qFour K x = x 0 * x 2 + x 1 * x 3 := by
  simp [qFour, bilFour]

/-- The Clifford map `Γ(x) = x₀ e₁∧ + x₁ e₂∧ + x₂ ι_{f₁} + x₃ ι_{f₂}` on `S = Λ⟨e₁, e₂⟩ = K⁴`,
with basis `1, e₁, e₂, e₁∧e₂`. -/
def gammaFour : (Fin 4 → K) →ₗ[K] Module.End K (Fin 4 → K) :=
  LinearMap.mk₂ K (fun x s ↦ ![x 2 * s 1 + x 3 * s 2, x 0 * s 0 + x 3 * s 3,
      x 1 * s 0 + x 2 * s 3, x 0 * s 2 + x 1 * s 1])
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

/-- `Γ(x)` in coordinates. -/
theorem gammaFour_apply (x s : Fin 4 → K) : gammaFour K x s = ![x 2 * s 1 + x 3 * s 2,
    x 0 * s 0 + x 3 * s 3, x 1 * s 0 + x 2 * s 3, x 0 * s 2 + x 1 * s 1] :=
  rfl

/-- The regular unipotent `u = A ∘ τ` of `Sp_4(K)`, of type `V(4)`. Here `A` fixes `e₁`, sends
`e₂ ↦ e₁ + e₂` and `f₁ ↦ f₁ + f₂` and fixes `f₂`, and `τ` is the transvection `f₂ ↦ f₂ + e₂`. So
`u` sends `e₁ ↦ e₁`, `e₂ ↦ e₁ + e₂`, `f₁ ↦ f₁ + f₂` and `f₂ ↦ f₂ + e₁ + e₂`. It does not preserve
`q`, since `q(u x) = q(x) + x₃²`. -/
def uFour : Module.End K (Fin 4 → K) where
  toFun x := ![x 0 + x 1 + x 3, x 1 + x 3, x 2, x 2 + x 3]
  map_add' _ _ := by funext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by funext i; fin_cases i <;> simp <;> ring

/-- The spin action `T = Λ(A|L) (1 + e₂∧)` of `uFour`, by extend Prop. 2.1 and Prop. 1.3(b)
(organize-archive c2ff495). -/
def tFour : Module.End K (Fin 4 → K) where
  toFun s := ![s 0, s 0 + s 1 + s 2, s 0 + s 2, s 1 + s 3]
  map_add' _ _ := by funext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by funext i; fin_cases i <;> simp <;> ring

/-- The change of basis carrying `J_4` to `tFour`. -/
def pFour : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) :=
  LinearEquiv.ofLinearMap
    { toFun := fun v ↦ ![v 3, v 1 + v 2, v 2, v 0 + v 1]
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring }
    { toFun := fun y ↦ ![y 3 - y 1 + y 2, y 1 - y 2, y 2, y 0]
      map_add' := fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring }
    (LinearMap.ext fun y ↦ funext fun i ↦ by fin_cases i <;> simp)
    (LinearMap.ext fun v ↦ funext fun i ↦ by fin_cases i <;> simp; ring)

/-- `tFour` is conjugate to `J_4`. -/
theorem tFour_conj :
    tFour K ∘ₗ (pFour K).toLinearMap = (pFour K).toLinearMap ∘ₗ jordanBlock K 4 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  fin_cases i <;> simp [tFour, pFour, jordanBlock, shift] <;> ring

/-- `tFour` is one Jordan block `J_4`, the case `a = 1` of `blockCount_isSpinAction_of_pow_two`:
`2^(2^1 - 1 - 1) = 1` block of size `2^(1+1) = 4`. -/
theorem blockCount_tFour (d : ℕ) : blockCount (tFour K) d = if d = 4 then 1 else 0 := by
  rw [blockCount_conj (jordanBlock K 4) (tFour K) (pFour K) (tFour_conj K)]
  exact blockCount_jordanBlock K (by norm_num) d

/-- `tFour` is unipotent. -/
theorem isUnipotent_tFour : IsUnipotent (tFour K) := by
  refine ⟨4, LinearMap.ext fun s ↦ funext fun i ↦ ?_⟩
  fin_cases i <;> simp [pow_succ, tFour, Matrix.vecHead, Matrix.vecTail]

/-- `uFour` is regular unipotent. -/
theorem isRegularUnipotent_uFour : IsRegularUnipotent (uFour K) := by
  rw [IsRegularUnipotent, finrank_fin_fun]
  refine ⟨LinearMap.ext fun s ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp [pow_succ, uFour, Matrix.vecHead, Matrix.vecTail]
  · have := congr_fun (LinearMap.congr_fun h (Pi.single 2 1)) 0
    simp [pow_succ, uFour, Matrix.vecHead, Matrix.vecTail] at this

variable [CharP K 2]

/-- `gammaFour` is a spin module for `qFour`. -/
theorem isSpinModule_four : IsSpinModule (qFour K) (gammaFour K) where
  nondegenerate := by
    have key : ∀ x y, (qFour K).polarBilin x y = x 0 * y 2 + y 0 * x 2 + x 1 * y 3 + y 1 * x 3 := by
      intro x y
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, qFour_apply,
        Pi.add_apply]
      ring
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    · have h0 : x 2 = 0 := by simpa [key] using hx (Pi.single 0 1)
      have h1 : x 3 = 0 := by simpa [key] using hx (Pi.single 1 1)
      have h2 : x 0 = 0 := by simpa [key] using hx (Pi.single 2 1)
      have h3 : x 1 = 0 := by simpa [key] using hx (Pi.single 3 1)
      funext i
      fin_cases i <;> simp [h0, h1, h2, h3]
  sq_eq x := by
    refine LinearMap.ext fun s ↦ funext fun i ↦ ?_
    fin_cases i <;> simp [gammaFour_apply, qFour_apply] <;> ring_nf <;> reduce_mod_char!
  finrank_eq := by simp
  adjoin_eq_top := by
    set A := Algebra.adjoin K (Set.range (gammaFour K))
    have hg : ∀ x, gammaFour K x ∈ A := fun x ↦ Algebra.subset_adjoin ⟨x, rfl⟩
    set a1 := gammaFour K (Pi.single 0 1)
    set a2 := gammaFour K (Pi.single 1 1)
    set b1 := gammaFour K (Pi.single 2 1)
    set b2 := gammaFour K (Pi.single 3 1)
    have c_mem : ∀ i : Fin 4,
        (![1, a1, a2, a1 * a2] : Fin 4 → Module.End K (Fin 4 → K)) i ∈ A := by
      intro i
      fin_cases i
      · exact one_mem A
      · exact hg _
      · exact hg _
      · exact mul_mem (hg _) (hg _)
    have d_mem : ∀ j : Fin 4,
        (![1, b1, b2, b2 * b1] : Fin 4 → Module.End K (Fin 4 → K)) j ∈ A := by
      intro j
      fin_cases j
      · exact one_mem A
      · exact hg _
      · exact hg _
      · exact mul_mem (hg _) (hg _)
    have p_mem : b1 * a1 * b2 * a2 ∈ A :=
      mul_mem (mul_mem (mul_mem (hg _) (hg _)) (hg _)) (hg _)
    have unit_eq : ∀ i j : Fin 4, Matrix.toLin' (Matrix.single i j (1 : K)) =
        (![1, a1, a2, a1 * a2] : Fin 4 → Module.End K (Fin 4 → K)) i * (b1 * a1 * b2 * a2) *
          (![1, b1, b2, b2 * b1] : Fin 4 → Module.End K (Fin 4 → K)) j := by
      intro i j
      refine LinearMap.ext fun s ↦ funext fun k ↦ ?_
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [a1, a2, b1, b2, gammaFour_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Matrix.single_apply]
    rw [eq_top_iff]
    intro f _
    rw [← Matrix.toLin'_toMatrix' f, Matrix.matrix_eq_sum_single (LinearMap.toMatrix' f), map_sum]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    rw [map_sum]
    refine Subalgebra.sum_mem _ fun j _ ↦ ?_
    have hs : Matrix.single i j (LinearMap.toMatrix' f i j) =
        LinearMap.toMatrix' f i j • Matrix.single i j (1 : K) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, unit_eq]
    exact Subalgebra.smul_mem _ (mul_mem (mul_mem (c_mem i) p_mem) (d_mem j)) _

/-- `tFour` is a spin action of `uFour` on `gammaFour`, with shift `μ(x) = x₃`. -/
theorem isSpinAction_four : IsSpinAction (gammaFour K) (uFour K) (tFour K) := by
  refine ⟨?_, LinearMap.proj 3, fun x ↦ LinearMap.ext fun s ↦ funext fun i ↦ ?_⟩
  · simpa using (isUnipotent_tFour K).isUnit_one_add
  · fin_cases i <;> simp [gammaFour_apply, uFour, tFour, Algebra.algebraMap_eq_smul_one] <;>
      ring_nf <;> reduce_mod_char!

/-- **Statement 6 at `a = 1` is not vacuous.** On `V = K⁴` with `q = qFour`, every hypothesis of
`blockCount_isSpinAction_of_pow_two` with `a = 1` holds for `gammaFour`, `uFour` and `tFour`, and
so does its conclusion, one block `J_4`. This is the witness of
`results/spin-jordan-statements-check.md` §4.2 (organize-archive 54a279c). -/
theorem blockCount_isSpinAction_of_pow_two_one_witness :
    finrank K (Fin 4 → K) = 2 ^ (1 + 1) ∧ IsSpinModule (qFour K) (gammaFour K) ∧
      IsRegularUnipotent (uFour K) ∧ IsSpinAction (gammaFour K) (uFour K) (tFour K) ∧
      IsUnipotent (tFour K) ∧
      ∀ d, blockCount (tFour K) d = if d = 2 ^ (1 + 1) then 2 ^ (2 ^ 1 - 1 - 1) else 0 := by
  refine ⟨by simp, isSpinModule_four K, isRegularUnipotent_uFour K, isSpinAction_four K,
    isUnipotent_tFour K, fun d ↦ ?_⟩
  rw [blockCount_tFour]
  norm_num

end RankTwo

/-- `AlgebraicClosure (ZMod 2)` is algebraically closed of characteristic 2, so it meets the field
hypotheses of every statement. -/
theorem algebraicClosure_zmod_two :
    IsAlgClosed (AlgebraicClosure (ZMod 2)) ∧ CharP (AlgebraicClosure (ZMod 2)) 2 :=
  ⟨inferInstance, inferInstance⟩

end SpinJordan
