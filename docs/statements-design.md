# Design of the statements (COD-335)

The Lean files named here are `SpinJordan/Defs.lean`, `SpinJordan/Statements.lean` and `SpinJordan/Sanity.lean`, in the commit that adds this page. The mathematics is `results/sp-spin-unipotent-extend.md`, `results/sp-spin-unipotent-contra.md` and `results/sp-spin-unipotent-factcheck-extend.md` (organize-archive c2ff495).

## Field

`isSpinAction_prod` (extend Prop. 2.2) is stated over any field of characteristic 2. The source proves it over perfect fields, and uses perfectness only to build the shift `λ_g`, which the hypothesis `IsSpinAction` already supplies. `exists_quadraticForm_comp_eq` (extend Lemma 3.1) is stated over perfect fields, since its proof takes square roots of linear forms. Existence, uniqueness, Cor. 2.3, freeness and divisibility are stated over an algebraically closed field of characteristic 2. Prop. 1.1 needs square roots and Prop. 3.4 needs an infinite field. Fixing `AlgebraicClosure (ZMod 2)` was rejected because the proofs use nothing about F̄₂ beyond algebraic closure. `algebraicClosure_zmod_two` checks that it meets the hypotheses.

## Jordan type

`rankSeq f j` is `dim (f − 1)^j M`. `blockCount f d` is `(r(d−1) − r(d)) − (r(d) − r(d+1))`, the number of blocks of size `d` for the eigenvalue 1. Both differences are nonnegative for every endomorphism, so the natural-number subtraction is exact, and `blockCount f 0 = 0`. `rankSeq_jordanBlock` and `blockCount_jordanBlock` pin both down on `J_d`. A multiset of block sizes was rejected, because Mathlib has no Jordan normal form for endomorphisms over a field and Defs would need one. Prop. 2.2 and Cor. 2.3 are stated as conjugacy of operators, which is stronger than equal Jordan types and uses neither definition.

## Spin module and spin action

`IsSpinModule q Γ` is the Clifford map of extend §1: `Γ(x)² = q(x)`, `dim S = 2^ℓ`, `Γ(V)` generates `End S`, and the polar form `b` is nondegenerate. `IsSpinAction Γ g T` is the relation of extend Prop. 1.1, an invertible `T` with `T Γ(x) = (Γ(g x) + μ(x)) T` for some linear `μ`. A concrete model was rejected, either the exterior algebra of a chosen Lagrangian or a minimal left ideal of Mathlib's `CliffordAlgebra`. Each fixes a Lagrangian and a quadratic form, so every statement would carry those choices, and `CliffordAlgebra.equivExterior` needs 2 to be invertible. The ham-spin Clifford library (`clifford/Clifford/Action.lean`, `Frame.lean`, `MaasModel.lean`, `BaseChange.lean`, ham-spin c7b3809) is built for the module `W_n` over F₂ and is not imported. Its vacuum argument (`exists_vacuum`, `exists_intertwining_equiv` in `spin/Spin/Char2Modules.lean`, ham-spin c7b3809) is the template for proving `isSpinAction_unique`.

The spin action is unique only up to a scalar, and the model depends on `q`. Every statement quantifies over every `q` with the given polar form, every spin module for `q` and every admissible `T`, so it holds for any choice. For unipotent `g` the statements require `T` unipotent, which fixes the scalar and gives the same operator as the determinant-1 normalization of Prop. 1.1. `exists_isSpinAction` shows the hypotheses can be met and `isSpinAction_unique` shows all choices are conjugate. `isSpinAction_prod` is up to a scalar because `g` need not be unipotent. Requiring a `g`-invariant `q` (shift `μ = 0`) was rejected, since each statement would then be about `O(V, q)` and Lemma 3.1 would be a hidden step in reading it. `IsSpinAction.polarBilin_map` proves that a spin action of `g` forces `g ∈ Sp(V, b)`, so no statement needs that hypothesis.

## Hesselink pieces

`V(2k)` is any regular unipotent `u` on a space of dimension `2k` (`IsRegularUnipotent`, one Jordan block). Freeness and divisibility are stated for every such `u`, and their proofs (extend Thm 5.2 for `k′ = 1`, fce Prop. F1) do not use the uniqueness of the regular class. An explicit matrix such as Korhonen's Def. 6.2 was rejected, since it adds a matrix to trust and changes no statement. `W(d)` is `wPiece K d`, Mathlib's `QuadraticForm.dualProdIsometry` of `J_d` on `K^d* × K^d`. `wPiece_snd` and `wPiece_fst_apply_jordanBlock` show it acts as `J_d` on `K^d` and as `φ ↦ φ ∘ J_d⁻¹` on `K^d*`. Orthogonal sums are product types with `QuadraticMap.prod`, `QuadraticMap.pi`, `LinearMap.prodMap` and `LinearMap.piMap`. Tensor products are `TensorProduct.map` and `PiTensorProduct.map`. `isSpinAction_hesselink` allows arbitrary pieces `(U_j, u_j)` beside the `W(d_i)`. With every `u_j` of type `V(2k_j)` it is Cor. 2.3 as stated.

## Layout

Sanity lemmas are in `SpinJordan/Sanity.lean`, so Defs holds only definitions and the two lemmas `jordanEquiv` needs. The files use the Lean module system, which silences Lake's module-system warnings, and turn off Mathlib's header linter instead of adding a copyright line. The lakefile still requires ham-spin, though nothing imports it yet.
