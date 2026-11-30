# Design of the statements (COD-335)

The Lean files named here are `SpinJordan/Defs.lean`, `SpinJordan/Statements.lean`, `SpinJordan/Sanity.lean`, the proof files under `SpinJordan/Proof/` and the TauCeti bridges under `SpinJordan/Bridge/`, in the commit that last changed this page. The mathematics is `results/sp-spin-unipotent-extend.md`, `results/sp-spin-unipotent-contra.md` and `results/sp-spin-unipotent-factcheck-extend.md` (organize-archive c2ff495).

## Outside results and named hypotheses

This policy is the Decision of 2026-11-30 on COD-335 (Cody -). Every result that originates in this project is proved in Lean, with no `sorry` and no new axiom. An outside published result that would need a large amount of Lean may enter only as a named hypothesis. That is a `Prop` defined in `SpinJordan/Defs.lean`, whose docstring gives the full citation, and it is passed explicitly to every theorem that uses it. `sorry` is never a stand-in for a citation, so the axiom check of a finished statement shows only `propext`, `Classical.choice` and `Quot.sound`. Statements 3 to 5 (`isSpinAction_prod`, `isSpinAction_hesselink` and `exists_quadraticForm_comp_eq`) are standard or the project's own, so they get full proofs and no named hypotheses.

## Field

`isSpinAction_prod` (extend Prop. 2.2) is stated over any field of characteristic 2. The source proves it over perfect fields, and uses perfectness only to build the shift `λ_g`, which the hypothesis `IsSpinAction` already supplies. `exists_quadraticForm_comp_eq` (extend Lemma 3.1) is stated over perfect fields, since its proof takes square roots of Frobenius-semilinear forms. It also drops the nondegeneracy of `b` that extend Lemma 3.1 assumes. The statement still holds, since no step of the proof uses nondegeneracy (`results/spin-jordan-statements-check.md` §1.2, organize-archive 54a279c), and its docstring says so. Existence, uniqueness, Cor. 2.3, freeness and divisibility are stated over an algebraically closed field of characteristic 2. Prop. 1.1 needs square roots and Prop. 3.4 needs an infinite field. Fixing `AlgebraicClosure (ZMod 2)` was rejected because the proofs use nothing about F̄₂ beyond algebraic closure. `algebraicClosure_zmod_two` checks that it meets the hypotheses.

## Jordan type

`rankSeq f j` is `dim (f − 1)^j M`. `blockCount f d` is `(r(d−1) − r(d)) − (r(d) − r(d+1))`, the number of blocks of size `d` for the eigenvalue 1. On a finite-dimensional space and for `d ≥ 1` every natural-number subtraction in it is exact. The inner two are exact because `r` is nonincreasing. The outer one is exact because `r` is convex, `r(d) − r(d+1) ≤ r(d−1) − r(d)`, the Frobenius rank inequality `rank N^d + rank N^d ≤ rank N^(d−1) + rank N^(d+1)` for `N = f − 1`. Nonnegativity of the two differences alone would not give it. At `d = 0` the outer subtraction truncates and `blockCount f 0 = 0`. `rankSeq_jordanBlock` and `blockCount_jordanBlock` pin both down on `J_d`. `rankSeq_prodMap` and `rankSeq_conj` show that `rankSeq` is additive over direct sums and invariant under conjugacy, so with the Jordan normal form on paper they pin both down for every unipotent operator. A multiset of block sizes was rejected, because Mathlib has no Jordan normal form for endomorphisms over a field and Defs would need one. Prop. 2.2 and Cor. 2.3 are stated as conjugacy of operators, which is stronger than equal Jordan types and uses neither definition.

## Spin module and spin action

`IsSpinModule q Γ` is the Clifford map of extend §1: `Γ(x)² = q(x)`, `dim S = 2^ℓ`, `Γ(V)` generates `End S`, and the polar form `b` is nondegenerate. `IsSpinAction Γ g T` is the relation of extend Prop. 1.1, an invertible `T` with `T Γ(x) = (Γ(g x) + μ(x)) T` for some linear `μ`. A concrete model was rejected, either the exterior algebra of a chosen Lagrangian or a minimal left ideal of Mathlib's `CliffordAlgebra`. Each fixes a Lagrangian and a quadratic form, so every statement would carry those choices, and `CliffordAlgebra.equivExterior` needs 2 to be invertible. The ham-spin Clifford library (`clifford/Clifford/Action.lean`, `Frame.lean`, `MaasModel.lean`, `BaseChange.lean`, ham-spin c7b3809) is built for the module `W_n` over F₂ and is not imported. Its vacuum argument (`exists_vacuum`, `exists_intertwining_equiv` in `spin/Spin/Char2Modules.lean`, ham-spin c7b3809) was the planned template for `isSpinAction_unique`, but the proof below does not need it.

The spin action is unique only up to a scalar, and the model depends on `q`. Every statement quantifies over every `q` with the given polar form, every spin module for `q` and every admissible `T`, so it holds for any choice. For unipotent `g` the statements require `T` unipotent, which fixes the scalar and gives the same operator as the determinant-1 normalization of Prop. 1.1. `exists_isSpinAction` proves that the hypotheses can be met and `isSpinAction_unique` that all choices are conjugate. With `exists_isSpinAction` proved, the hypotheses of `isSpinAction_unique` are met for every nondegenerate `q` and unipotent `u ∈ Sp(V, b)`. Non-vacuity of the freeness and divisibility statements is machine-checked only in small cases, since they also need a regular unipotent element. Sanity meets the hypotheses of `isSpinAction_unique`, `blockCount_isSpinAction_of_pow_two` and `dvd_of_blockCount_isSpinAction_ne_zero` at `ℓ = 1`, and those of the last two with `a = 1`, `k′ = 1` at `ℓ = 2` (`blockCount_isSpinAction_of_pow_two_one_witness`, a regular unipotent of `Sp_4` whose spin action on `Λ(K²)` is conjugate to `J_4`). The first case of `dvd_of_blockCount_isSpinAction_ne_zero` with `k′ > 1`, `dim V = 6`, has no witness, and neither have `isSpinAction_prod` and `isSpinAction_hesselink`. `isSpinAction_prod` is up to a scalar because `g` need not be unipotent. Requiring a `g`-invariant `q` (shift `μ = 0`) was rejected, since each statement would then be about `O(V, q)` and Lemma 3.1 would be a hidden step in reading it. `IsSpinAction.polarBilin_map` proves that a spin action of `g` forces `g ∈ Sp(V, b)`, so no statement needs that hypothesis.

## Proofs of existence and uniqueness

`exists_isSpinAction` and `isSpinAction_unique` are proved in `SpinJordan/Proof/SpinAction.lean` from the general lemmas of `SpinJordan/Proof/Clifford.lean`. `Statements.lean` imports that file privately (`import`, not `public import`), so the statement text still depends only on Mathlib and Defs, and a reader does not need TauCeti's definitions to read it.

* `finrank_cliffordAlgebra` : `dim Cl(V, q) = 2^(dim V)` in every characteristic, by Mathlib's `CliffordAlgebra.changeFormEquiv` to `Λ(V)` and TauCeti's `ExteriorAlgebra.finrank_eq_two_pow`. With `IsSpinModule.even_finrank` (TauCeti's `IsAlt.even_finrank`) the lift `Cl(V, q) → End S` of a spin module is a bijection.
* `exists_linearEquiv_comp_eq` : two Clifford maps for one form that generate `End S` and `End S'` are conjugate, by Mathlib's Skolem-Noether theorem `AlgEquiv.eq_linearEquivConjAlgEquiv`. This replaces the vacuum argument.
* `exists_sq_eq_of_polar_eq_zero` : over a perfect field of characteristic 2 a quadratic form with zero polar form is `ν²` for a linear `ν`. So two forms with the same polar form differ by `ν²`, and `Γ + ν` moves a spin module from one to the other (`IsSpinModule.comp_add`).
* `IsSpinAction.exists_eq_smul` : two spin actions of the same `g` differ by a scalar. Two unipotent ones are equal (`eq_one_of_isUnipotent_smul`), which gives uniqueness.
* `IsSpinModule.exists_isSpinAction` and `IsSpinAction.exists_smul_isUnipotent` : a spin action of `u` exists (Skolem-Noether applied to `Γ` and `x ↦ Γ(u x) + μ(x)`), and some `T^(2^n)` is a scalar, so a scalar multiple of `T` is unipotent.
* Existence of a spin module for every nondegenerate `q`. TauCeti's symplectic basis theorem `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J` makes the polar form of `q` that of `QuadraticForm.dualProd K (K^m)` (`exists_linearEquiv_polarBilin_dualProd`), and TauCeti's Fock model is a spin module for `dualProd` (`isSpinModule_hyperbolic`). TauCeti's `cliffordEquivEnd` needs `Invertible 2` at patch1 and is not used.

## Proof of the invariant quadratic form

`exists_quadraticForm_comp_eq` (extend Lemma 3.1) is proved in `SpinJordan/Proof/InvariantForm.lean`. `q₀ ∘ g` and `q₀` have the same polar form, so `q₀ ∘ g = q₀ + μ²` (`exists_sq_eq_sub_of_polarBilin_eq`). The form `q₀ + ν²` is `g`-invariant when `μ = ν + ν ∘ g`, the transpose of `1 + g` applied to `ν`. Mathlib's `LinearMap.range_dualMap_eq_dualAnnihilator_ker` says that the image of the transpose is the annihilator of `ker (1 + g) = V^g`, and `μ` vanishes there since `μ(v)² = q₀(v) − q₀(g v) = 0`. The source uses `g⁻¹` in place of `g`, which changes nothing.

## Proof of the tensor lemma

`isSpinAction_prod` (extend Prop. 2.2) is proved in `SpinJordan/Proof/Tensor.lean`, over any field of characteristic 2.

* `tensorGamma Γ₁ Γ₂` is `(x₁, x₂) ↦ Γ₁(x₁) ⊗ 1 + 1 ⊗ Γ₂(x₂)` on `S₁ ⊗ S₂`. The two summands commute, so in characteristic 2 its square is `q₁(x₁) + q₂(x₂)` (`tensorGamma_mul_self`).
* `IsSpinModule.of_sq` : if `q` has a spin module `S`, then every Clifford map for `q` on a space of dimension `2^ℓ` is a spin module. `Cl(V, q) ≅ End S` is a simple ring (`isSimpleRing_end`, through Mathlib's matrix algebra), so the lift of the new map to `Cl(V, q)` is injective, and it is onto by dimensions. This replaces the source's dimension count and needs no spanning argument for `End(S₁ ⊗ S₂)`.
* `isSpinAction_tensorGamma` : `T₁ ⊗ T₂` is a spin action of `g₁ ⊕ g₂` with shift `μ₁ ⊕ μ₂`.
* Skolem-Noether (`exists_linearEquiv_comp_eq`) gives `e : S ≅ S₁ ⊗ S₂` carrying `Γ` to `tensorGamma Γ₁ Γ₂`, and `IsSpinAction.exists_eq_smul` gives the scalar.

## Proof of the Hesselink statement

`isSpinAction_hesselink` (extend Cor. 2.3) is proved in `SpinJordan/Proof/Hesselink.lean`. The tensor lemma is applied to the whole finite family at once, so no regrouping of `PiTensorProduct` and no induction on the index type is needed.

* `slot S j A` is `PiTensorProduct.map` of `A` in the slot `j` and `1` elsewhere. Operators in different slots commute (`slot_commute`).
* `piGamma Γ` is `x ↦ Σ_i Γ_i(x_i)`, each term in its slot. In characteristic 2 the square of a sum of pairwise commuting terms is the sum of their squares, so it is a Clifford map for `⊥_i q_i` (`piGamma_mul_self`). `⨂ T_i` is a spin action of `⊕_i g_i` for it (`isSpinAction_piGamma`).
* `exists_isSpinModule_wPiece` : for every `q_W` with the polar form of `dualProd`, the Fock model on `Λ(K^d)` shifted by the square root of `q_W − dualProd` is a spin module for `q_W`, and `Λ(J_d)` is still a spin action of `W(d)` for it (`IsSpinAction.add_shift`).
* `tensorGamma (piGamma Γ_W) (piGamma Γ_U)` is a Clifford map for `(⊥ q_W) ⊥ (⊥ q_U)` on `(⨂ Λ(K^(d_i))) ⊗ (⨂ S_j)`, of dimension `2^ℓ` by `finrank_piTensorProduct` (Mathlib's `Basis.piTensorProduct`). `IsSpinModule.of_sq` makes it a spin module, and `(⨂ Λ(J_(d_i))) ⊗ (⨂ T_j)` is a unipotent spin action of `u` for it (`IsUnipotent.piTensorMap`, `IsUnipotent.tensorMap`).
* `isSpinAction_unique` then gives the conjugacy with no scalar, since both operators are unipotent.

## TauCeti bridges

TauCeti `v4.35.0+patch1` (040e460) is a Lake dependency. It pins the same Mathlib 56a0058. Its definitions appear only in `SpinJordan/Bridge/` and `SpinJordan/Proof/`, never in Defs or Statements.

* `Bridge/SpinAction.lean`. `isSpinModule_hyperbolic` : TauCeti's `SpinPolarizationData.hyperbolic` and `cliffordOperator` give an `IsSpinModule` for `dualProd K M`. `isSpinAction_hyperbolic` : the spin action of `dualProdIsometry e` is `Λ(e)` with zero shift (extend Prop. 2.1). `isSpinModule_extGamma` and `isSpinAction_wPiece` move this to `Λ(K^d)`, where the spin action of `wPiece K d` is `ExteriorAlgebra.map (jordanBlock K d)`, the factor of `isSpinAction_hesselink`. `isUnipotent_exteriorMap_jordanBlock` : that factor is unipotent.
* `Bridge/KrullSchmidt.lean`. For `(T − 1)ⁿ = 0`, `M` is a right `K[X]/(Xⁿ)`-module with `x` acting as `T − 1`. `blockCount_eq_card_of_linearEquiv` : in any decomposition `M ≅ ⨁_j M_(e_j)` into TauCeti's cyclic modules `M_i = A ⧸ (x^i)`, `blockCount T d` is the number of `j` with `e_j = d`. `exists_blockCount_eq_card` : such a decomposition exists (TauCeti's `exists_linearEquiv_directSum_quotient_span_op_root_X_pow_pow`). `card_filter_eq_of_linearEquiv` : the multiplicities do not depend on the decomposition. `isIndecomposableModule_cyc` : the summands are TauCeti-indecomposable.
* `Bridge/GreenRing.lean`. `cyclicRep` : `T` with `Tⁿ = 1` is a representation of `C_n = Multiplicative (ZMod n)`, the generator acting by `T`. `jordanRep`, `jordanFDRep` and `jordanClass` : `J_d`, for `d ≤ 2^e`, as a representation of `C_(2^e)`, as an object of `FDRep`, and as a class in TauCeti's Green ring `repRing K C_(2^e)`. `IsUnipotent.exists_cyclicRep` : every unipotent operator in characteristic 2, a unipotent spin action in particular, is such a representation.

## What TauCeti covers in the freeness and divisibility proofs

The proofs are extend Cor. 3.5, Prop. 4.2, Thm 5.1, Thm 5.2, Cor. 5.3 and Cor. 5.4, and fce Prop. F1 (organize-archive c2ff495). Freeness (`blockCount_isSpinAction_of_pow_two`) is Thm 5.2 for `k′ = 1` with Cor. 5.4. Divisibility (`dvd_of_blockCount_isSpinAction_ne_zero`) is fce Prop. F1. Both are inductions through Thm 5.1 (k even).

| step | source | status |
|---|---|---|
| Jordan type of a unipotent operator as Krull-Schmidt multiplicities | Krull-Schmidt for `K[u]`-modules | covered. TauCeti's `K[X]/(Xⁿ)` classification and Krull-Schmidt, joined to `blockCount` by `exists_blockCount_eq_card` |
| cancellation `nM ≅ nM′ ⇒ M ≅ M′` | Thm 5.1 (both cases) | covered by TauCeti (`nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength`, `exists_equiv_linearEquiv_of_directSum`) for modules over a ring. The passage between `FDRep K C_(2^e)` and `K[X]/(X^(2^e))`-modules is not written |
| Green ring, induction, restriction | §5 group-ring facts | covered. `TauCeti.repRing`, `repRingInd`, `repRingRes`. `jordanClass` puts `J_d` in it |
| projection formula `Ind(Z ⊗ Res M) ≅ Ind Z ⊗ M` | §5, F1 | covered. `TauCeti.indProjection`, `repRingInd_mul_repRingRes` |
| Mackey, `Res Ind Z ≅ cZ` for cyclic `G` | §5, Thm 5.1 (k even) | partly. TauCeti has the general Mackey decomposition `Res_K Ind_H^G A ≅ ⨁ Ind(Res ^sA)` (`Induction/Mackey/Decomposition.lean`). Its specialization to abelian `G` and `K = H`, where each summand is `Z`, is missing |
| `Ind J_m = J_(cm)` for cyclic 2-groups | Thm 5.2, Cor. 5.3, Cor. 5.4 | missing |
| a module that is the sum of two `u`-swapped, `u²`-stable subspaces is induced from `⟨u²⟩` | Cor. 3.5 | missing |
| half-spin modules `S^± = Λ^ev, Λ^odd` and the swap by `ρ(u)` | Cor. 3.5, Lemma 3.2, Prop. 3.4 | partly. TauCeti has `spinPlus`, `spinMinus` and their dimensions without `Invertible 2`. The Dickson invariant `D` and Prop. 3.4 (`D(u) = 1` for type `V(2k)`) are missing |
| invariant quadratic form | Lemma 3.1, statement 5 | covered. `exists_quadraticForm_comp_eq` is proved |
| tensor lemma (R-Sp) | Prop. 2.2, statement 3 | covered. `isSpinAction_prod` is proved |
| split `u² \| V(2k) ≅ V(k) ⊥ V(k)` for `k` even | Prop. 4.2, Lemma 4.1 | missing. Mathlib has the orthogonal-complement tools, the Gram computation of Lemma 4.1 is not written |
| tensor induction | not used by the proofs above | available (`Subgroup.tensorInducedRepresentation`) |

## Hesselink pieces

`V(2k)` is any regular unipotent `u` on a space of dimension `2k` (`IsRegularUnipotent`, one Jordan block). Freeness and divisibility are stated for every such `u`, and their proofs (extend Thm 5.2 for `k′ = 1`, fce Prop. F1) do not use the uniqueness of the regular class. An explicit matrix such as Korhonen's Def. 6.2 was rejected, since it adds a matrix to trust and changes no statement. `W(d)` is `wPiece K d`, Mathlib's `QuadraticForm.dualProdIsometry` of `J_d` on `K^d* × K^d`. `wPiece_snd` and `wPiece_fst_apply_jordanBlock` show it acts as `J_d` on `K^d` and as `φ ↦ φ ∘ J_d⁻¹` on `K^d*`. Orthogonal sums are product types with `QuadraticMap.prod`, `QuadraticMap.pi`, `LinearMap.prodMap` and `LinearMap.piMap`. Tensor products are `TensorProduct.map` and `PiTensorProduct.map`. `isSpinAction_hesselink` allows arbitrary pieces `(U_j, u_j)` beside the `W(d_i)`. With every `u_j` of type `V(2k_j)` it is Cor. 2.3 as stated.

## Layout

Sanity lemmas are in `SpinJordan/Sanity.lean`, so Defs holds only definitions and the two lemmas `jordanEquiv` needs. Proofs of main statements are in `SpinJordan/Proof/` and TauCeti bridges in `SpinJordan/Bridge/`. The root `SpinJordan.lean` imports all of them, so `lake build` checks them. The files use the Lean module system, which silences Lake's module-system warnings, and turn off Mathlib's header linter instead of adding a copyright line. The lakefile still requires ham-spin, though nothing imports it yet.
