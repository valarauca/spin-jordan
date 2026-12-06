module

public import JordanCore.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Dual
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.RingTheory.Adjoin.Basic

set_option linter.style.header false

/-!
# SpinJordan.Defs

Characteristic-2 spin-module definitions used by `SpinJordan/Statements.lean`, built on
`JordanCore.Defs`:

* `rankSeq`, `blockCount`, `IsUnipotent`, `IsRegularUnipotent`, `shift`, `jordanBlock`,
  `jordanEquiv` — re-exported from `JordanCore`.
* `wPiece K d` — the Hesselink piece `W(d)` acting as `J_d^{-*} × J_d` on `K^d* × K^d`.
* `IsSpinModule q Γ` — a Clifford map `Γ : V → End S` with `Γ(x)² = q(x)`, `dim S = 2^ℓ` where
  `dim V = 2ℓ`, and `Γ(V)` generating `End S`.
* `IsSpinAction Γ g T` — an invertible `T` with `T Γ(x) = (Γ(g x) + μ(x)) T` for a linear form `μ`.
-/

public section

namespace SpinJordan

export JordanCore
  (rankSeq blockCount IsUnipotent IsRegularUnipotent shift jordanBlock jordanEquiv)

open Module

/-- The Hesselink piece `W(d)` on the hyperbolic space `K^d* × K^d`, with quadratic form
`QuadraticForm.dualProd K (Fin d → K)`, `(φ, x) ↦ φ x`. It acts as `J_d` on `K^d` and as
`φ ↦ φ ∘ J_d⁻¹` on `K^d*`, preserving the form (`QuadraticForm.dualProdIsometry` of `J_d`). -/
@[expose] noncomputable def wPiece (K : Type*) [Field K] (d : ℕ) :
    Module.End K (Module.Dual K (Fin d → K) × (Fin d → K)) :=
  (QuadraticForm.dualProdIsometry (jordanEquiv K d)).toLinearEquiv.toLinearMap

section Spin

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]

/-- `(S, Γ)` is a spin module for the quadratic form `q`, whose polar form `b` is nondegenerate:
`Γ(x)² = q(x)`, `dim S = 2^ℓ` where `dim V = 2ℓ`, and `Γ(V)` generates `End S`. -/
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
`T Γ(x) = (Γ(g x) + μ(x)) T` for some linear form `μ`. -/
@[expose] def IsSpinAction (Γ : V →ₗ[K] Module.End K S) (g : V →ₗ[K] V)
    (T : Module.End K S) : Prop :=
  IsUnit T ∧ ∃ μ : Module.Dual K V, ∀ x, T * Γ x = (Γ (g x) + algebraMap K _ (μ x)) * T

end Spin

end SpinJordan
