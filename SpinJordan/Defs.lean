module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Dual
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

set_option linter.style.header false

/-!
# Definitions

Every definition that the main statements in `SpinJordan/Statements.lean` use, and nothing else.
The mathematics is `results/sp-spin-unipotent-extend.md` (organize-archive c2ff495). The design
choices are explained in `docs/statements-design.md`.

* Jordan type. `rankSeq f j = dim (f - 1)^j M`, and `blockCount f d`, the number of Jordan blocks
  of `f` of size `d` for the eigenvalue `1`, by the formula `r(d - 1) - 2 r(d) + r(d + 1)`.
* `jordanBlock K d`, the single Jordan block `J_d` on `K^d`.
* `IsSpinModule q Γ`, a Clifford map `Γ : V → End S` with `Γ(x)² = q(x)`, `dim S = 2^ℓ` where
  `dim V = 2ℓ`, and `Γ(V)` generating `End S` (extend §1).
* `IsSpinAction Γ g T`, an invertible `T` with `T Γ(x) T⁻¹ = Γ(g x) + μ(x)` for a linear form `μ`
  (extend Prop. 1.1). It defines the spin action of `g` up to a scalar. In the statements `T` is
  also required to be unipotent, which fixes the scalar.
* The Hesselink pieces. `IsRegularUnipotent u` (a single Jordan block, type `V(dim V)`), and
  `wPiece K d`, the element `J_d^{-*} × J_d` of type `W(d)` on `K^d* × K^d`.
-/

@[expose] public section

namespace SpinJordan

open Module

section JordanType

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The rank sequence of `f`, `j ↦ dim (f - 1)^j M`. For a unipotent `f` on a finite-dimensional
space it determines the Jordan type, since `rankSeq f (d - 1) - rankSeq f d` is the number of
Jordan blocks of size at least `d`. -/
noncomputable def rankSeq (f : Module.End K M) (j : ℕ) : ℕ :=
  finrank K (LinearMap.range ((f - 1) ^ j))

/-- The number of Jordan blocks of `f` of size exactly `d` for the eigenvalue `1`, given by
`r(d - 1) - 2 r(d) + r(d + 1)` with `r = rankSeq f`. On a finite-dimensional space and for
`d ≥ 1` every natural-number subtraction here is exact. The two inner ones are exact because `r`
is nonincreasing. The outer one is exact because `r` is convex, `r(d) - r(d + 1) ≤ r(d - 1) - r(d)`,
which is the Frobenius rank inequality `rank N^d + rank N^d ≤ rank N^(d - 1) + rank N^(d + 1)` for
`N = f - 1`. Nonnegativity of the two differences alone would not give it. At `d = 0` the outer
subtraction truncates, and `blockCount f 0 = 0`. -/
noncomputable def blockCount (f : Module.End K M) (d : ℕ) : ℕ :=
  (rankSeq f (d - 1) - rankSeq f d) - (rankSeq f d - rankSeq f (d + 1))

/-- `f` is unipotent, `f - 1` is nilpotent. -/
def IsUnipotent (f : Module.End K M) : Prop :=
  IsNilpotent (f - 1)

end JordanType

section JordanBlock

variable (K : Type*) [Field K]

/-- The nilpotent shift on `K^d`, `(N v)_i = v_{i+1}` and `(N v)_{d-1} = 0`. On the standard basis
it is the chain `e_{d-1} ↦ ⋯ ↦ e_0 ↦ 0`. -/
def shift (d : ℕ) : Module.End K (Fin d → K) :=
  LinearMap.pi fun i ↦ if h : i.1 + 1 < d then LinearMap.proj ⟨i.1 + 1, h⟩ else 0

/-- The Jordan block `J_d = 1 + N` on `K^d`, with `N = shift K d`. -/
def jordanBlock (d : ℕ) : Module.End K (Fin d → K) :=
  1 + shift K d

/-- `N^j` shifts by `j`, `(N^j v)_i = v_{i+j}`, and is `0` past the end. -/
theorem shift_pow_apply (d j : ℕ) (v : Fin d → K) (i : Fin d) :
    (shift K d ^ j) v i = if h : i.1 + j < d then v ⟨i.1 + j, h⟩ else 0 := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    by_cases h : i.1 + (j + 1) < d
    · have h1 : i.1 + j < d := by omega
      have h2 : i.1 + j + 1 < d := by omega
      simp only [shift, LinearMap.pi_apply, h, h1, h2, ↓reduceDIte, LinearMap.proj_apply]
      congr 2
    · by_cases h1 : i.1 + j < d
      · have h2 : ¬ i.1 + j + 1 < d := by omega
        simp [shift, h, h1, h2]
      · simp [h, h1]

/-- `N^d = 0`. -/
theorem isNilpotent_shift (d : ℕ) : IsNilpotent (shift K d) :=
  ⟨d, LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [shift_pow_apply]
    simp⟩

/-- `J_d` as a linear automorphism of `K^d`. -/
noncomputable def jordanEquiv (d : ℕ) : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv K _ (isNilpotent_shift K d).isUnit_one_add.unit

/-- The Hesselink piece `W(d)` on the hyperbolic space `K^d* × K^d`, with quadratic form
`QuadraticForm.dualProd K (Fin d → K)`, `(φ, x) ↦ φ x`. It acts as `J_d` on the Lagrangian
`K^d` and as `φ ↦ φ ∘ J_d⁻¹` on the Lagrangian `K^d*`, and it preserves the form (it is
Mathlib's `QuadraticForm.dualProdIsometry` of `J_d`). -/
noncomputable def wPiece (d : ℕ) :
    Module.End K (Module.Dual K (Fin d → K) × (Fin d → K)) :=
  (QuadraticForm.dualProdIsometry (jordanEquiv K d)).toLinearEquiv.toLinearMap

end JordanBlock

section Spin

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]

/-- `u` is a regular unipotent element of `GL(V)`, a single Jordan block of size `dim V`. On a
symplectic space this is Hesselink's type `V(dim V)`. -/
def IsRegularUnipotent (u : Module.End K V) : Prop :=
  (u - 1) ^ finrank K V = 0 ∧ (u - 1) ^ (finrank K V - 1) ≠ 0

/-- `(S, Γ)` is a spin module for the quadratic form `q`, whose polar form `b` is nondegenerate:
`Γ(x)² = q(x)`, `dim S = 2^ℓ` where `dim V = 2ℓ`, and `Γ(V)` generates `End S`. This is the
Clifford map of `results/sp-spin-unipotent-extend.md` §1 (organize-archive c2ff495). The last
condition follows from the others, since `Cl(V, q)` is central simple of dimension `2^(2ℓ)`, but it
is part of the source's definition and is kept. -/
structure IsSpinModule (q : QuadraticForm K V) (Γ : V →ₗ[K] Module.End K S) : Prop where
  /-- The polar form `b(x, y) = q(x + y) - q(x) - q(y)` is nondegenerate. -/
  nondegenerate : q.polarBilin.Nondegenerate
  /-- The Clifford relation `Γ(x)² = q(x)`. -/
  sq_eq : ∀ x, Γ x * Γ x = algebraMap K (Module.End K S) (q x)
  /-- `dim S = 2^ℓ`, where `dim V = 2ℓ`. -/
  finrank_eq : finrank K S = 2 ^ (finrank K V / 2)
  /-- `Γ(V)` generates `End S` as a `K`-algebra. -/
  adjoin_eq_top : Algebra.adjoin K (Set.range Γ) = ⊤

/-- `T` is a spin action of `g` on `(S, Γ)`: `T` is invertible and
`T Γ(x) = (Γ(g x) + μ(x)) T` for some linear form `μ`, the relation of
`results/sp-spin-unipotent-extend.md` Prop. 1.1 (organize-archive c2ff495). Such a `T` exists for
every `g ∈ Sp(V, b)` over a perfect field, and it is unique up to a scalar. -/
def IsSpinAction (Γ : V →ₗ[K] Module.End K S) (g : V →ₗ[K] V) (T : Module.End K S) : Prop :=
  IsUnit T ∧ ∃ μ : Module.Dual K V, ∀ x, T * Γ x = (Γ (g x) + algebraMap K _ (μ x)) * T

end Spin

end SpinJordan
