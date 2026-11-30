module

public import SpinJordan.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import SpinJordan.Proof.Hesselink
import SpinJordan.Proof.InvariantForm
import SpinJordan.Proof.SpinAction
import SpinJordan.Proof.Tensor

set_option linter.style.header false

/-!
# Main statements

The in-scope results of the spike sp-spin-unipotent, stated for the Clifford model of the spin
module. Sources, all at organize-archive c2ff495: `results/sp-spin-unipotent-extend.md` (extend),
`results/sp-spin-unipotent-contra.md` (contra) and `results/sp-spin-unipotent-factcheck-extend.md`
(fce).

**The model.** `K` is a field of characteristic 2, `V` a finite-dimensional space with a quadratic
form `q` whose polar form `b` is nondegenerate (so `b` is alternating and `dim V = 2ℓ`), and
`(S, Γ)` a spin module for `q` (`IsSpinModule`). The spin action of `g ∈ Sp(V, b)` is an invertible
`T` with `T Γ(x) T⁻¹ = Γ(g x) + μ(x)` (`IsSpinAction`, extend Prop. 1.1). It is defined only up to a
scalar. For unipotent `g` the statements require `T` to be unipotent, and that fixes the scalar.

**No dependence on choices.** Each statement quantifies over every `q` with the given polar form,
every spin module `(S, Γ)` for `q` and every admissible `T`. So it holds for whichever choice is
made. `exists_isSpinAction` proves that a choice exists, and `isSpinAction_unique` that all choices
give conjugate operators.

**Proofs.** `exists_isSpinAction` and `isSpinAction_unique` are proved in
`SpinJordan/Proof/SpinAction.lean`, `isSpinAction_prod` in `SpinJordan/Proof/Tensor.lean`,
`isSpinAction_hesselink` in `SpinJordan/Proof/Hesselink.lean`, and `exists_quadraticForm_comp_eq`
in `SpinJordan/Proof/InvariantForm.lean`. This file imports the proof files privately, so the
statements above depend only on Mathlib and `SpinJordan/Defs.lean`. The proofs use Mathlib's
Skolem-Noether theorem for `End`, its simple rings, its duality theory and its bases of
`PiTensorProduct` and, as proof tools, TauCeti's symplectic basis theorem, exterior-algebra
dimension count and Fock model. The other two statements are `sorry`.

**Non-vacuity.** It is proved only in small cases, in `SpinJordan/Sanity.lean`. At `ℓ = 1` the
hypotheses of `isSpinAction_unique`, `blockCount_isSpinAction_of_pow_two` (`a = 0`) and
`dvd_of_blockCount_isSpinAction_ne_zero` (`a = 0`, `k′ = 1`) are met. At `ℓ = 2` those of
`blockCount_isSpinAction_of_pow_two` with `a = 1` are met, and so are those of
`dvd_of_blockCount_isSpinAction_ne_zero` with `a = 1`, `k′ = 1`. The first case of
`dvd_of_blockCount_isSpinAction_ne_zero` not covered by `blockCount_isSpinAction_of_pow_two`,
`dim V = 6` (`a = 0`, `k′ = 3`), has no witness, and neither have `isSpinAction_prod` and
`isSpinAction_hesselink`. With `exists_isSpinAction` proved, the hypotheses of
`isSpinAction_unique` are met for every nondegenerate `q` and every unipotent `u ∈ Sp(V, b)`, by
taking both choices equal. The hypotheses of the freeness and divisibility statements in higher
dimension also need a regular unipotent element of `Sp(V, b)`, and none is built beyond `ℓ = 2`.

**What is not claimed.** extend Prop. 1.3 identifies this model with the rational module `L(ω_ℓ)`
up to a Frobenius twist. Its proof rests on the classification of simple rational modules by
highest weight, which is not formalized. So every statement here is about the Clifford model
itself, and says nothing about `L(ω_ℓ)`. Formula (F) for `k′ ≥ 3`, the "only if" half of the
freeness criterion, the classification of unipotent classes and the existence of Hesselink normal
forms are out of scope.

**Fields.** `isSpinAction_prod` holds for every field of characteristic 2. The invariant quadratic
form needs a perfect field. Everything about Jordan types is over an algebraically closed field of
characteristic 2, as in the source, where `K = F̄₂` (`AlgebraicClosure (ZMod 2)` is an instance).
-/

@[expose] public section

namespace SpinJordan

open Module TensorProduct

variable {K : Type*} [Field K] [CharP K 2]
variable {V V₁ V₂ S S' S₁ S₂ : Type*}
variable [AddCommGroup V] [Module K V] [AddCommGroup V₁] [Module K V₁]
variable [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup S] [Module K S] [AddCommGroup S'] [Module K S']
variable [AddCommGroup S₁] [Module K S₁] [AddCommGroup S₂] [Module K S₂]

/-- **The spin action exists** (extend Prop. 1.1, with the unipotent normalization). Every
unipotent `u ∈ Sp(V, b)` has a unipotent spin action on a spin module of `q`, carried here by
`K^(2^ℓ)`. -/
theorem exists_isSpinAction [IsAlgClosed K] [FiniteDimensional K V] (q : QuadraticForm K V)
    (hq : q.polarBilin.Nondegenerate) (u : V →ₗ[K] V) (hu : IsUnipotent u)
    (hsp : ∀ x y, q.polarBilin (u x) (u y) = q.polarBilin x y) :
    ∃ (Γ : V →ₗ[K] Module.End K (Fin (2 ^ (finrank K V / 2)) → K))
      (T : Module.End K (Fin (2 ^ (finrank K V / 2)) → K)),
      IsSpinModule q Γ ∧ IsSpinAction Γ u T ∧ IsUnipotent T :=
  exists_isSpinAction_proof q hq u hu hsp

/-- **The spin action is unique** (extend Prop. 1.1 and 1.2). Two unipotent spin actions of the
same `u`, for two quadratic forms with the same polar form, are conjugate. So the Jordan type
`S(V, u)` of extend §1 is well defined. -/
theorem isSpinAction_unique [IsAlgClosed K] [FiniteDimensional K V] {q q' : QuadraticForm K V}
    (hqq' : q.polarBilin = q'.polarBilin) {Γ : V →ₗ[K] Module.End K S}
    {Γ' : V →ₗ[K] Module.End K S'} (hΓ : IsSpinModule q Γ) (hΓ' : IsSpinModule q' Γ')
    {u : V →ₗ[K] V} {T : Module.End K S} {T' : Module.End K S'}
    (hT : IsSpinAction Γ u T) (hTu : IsUnipotent T)
    (hT' : IsSpinAction Γ' u T') (hT'u : IsUnipotent T') :
    ∃ e : S ≃ₗ[K] S', ∀ s, e (T s) = T' (e s) :=
  isSpinAction_unique_proof hqq' hΓ hΓ' hT hTu hT' hT'u

/-- **The tensor lemma (R-Sp)**, extend Prop. 2.2 and contra Prop. 5.1. For `g = g₁ ⊕ g₂` on the
orthogonal sum `V₁ ⊥ V₂`, unipotent or not, the spin action of `g` is, up to a scalar, the tensor
product of the spin actions of `g₁` and `g₂`. Every quadratic form with polar form `b₁ ⊥ b₂` is
`q₁ ⊥ q₂` for its restrictions, so taking `q = q₁ ⊥ q₂` loses nothing. Holds over every field of
characteristic 2. -/
theorem isSpinAction_prod [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {q₁ : QuadraticForm K V₁} {q₂ : QuadraticForm K V₂} {Γ₁ : V₁ →ₗ[K] Module.End K S₁}
    {Γ₂ : V₂ →ₗ[K] Module.End K S₂} {Γ : V₁ × V₂ →ₗ[K] Module.End K S}
    (hΓ₁ : IsSpinModule q₁ Γ₁) (hΓ₂ : IsSpinModule q₂ Γ₂)
    (hΓ : IsSpinModule (QuadraticMap.prod q₁ q₂) Γ)
    {g₁ : V₁ →ₗ[K] V₁} {g₂ : V₂ →ₗ[K] V₂} {T₁ : Module.End K S₁} {T₂ : Module.End K S₂}
    {T : Module.End K S} (hT₁ : IsSpinAction Γ₁ g₁ T₁) (hT₂ : IsSpinAction Γ₂ g₂ T₂)
    (hT : IsSpinAction Γ (LinearMap.prodMap g₁ g₂) T) :
    ∃ (c : K) (e : S ≃ₗ[K] S₁ ⊗[K] S₂), c ≠ 0 ∧ ∀ s, e (T s) = c • map T₁ T₂ (e s) :=
  isSpinAction_prod_proof hΓ₁ hΓ₂ hΓ hT₁ hT₂ hT

/-- **Hesselink normal forms**, extend Cor. 2.3. Let `u` be an orthogonal sum of pieces
`W(d_i) = wPiece K (d i)`, `i ∈ ιW`, and pieces `(U_j, u_j)`, `j ∈ ιV`. Then the unipotent spin
action of `u` is conjugate to `⨂_i Λ(J_(d_i)) ⊗ ⨂_j T_j`, where `T_j` is the unipotent spin action
of `u_j`. With every `u_j` of type `V(2k_j)` (`IsRegularUnipotent`) this is Cor. 2.3 as stated,
`S(u) ≅ ⊗_i Λ(J_(d_i)) ⊗ ⊗_j S(V(2k_j))`. The `u_j` may be arbitrary, which is (R-Sp) for the
whole family. The quadratic forms `qW i` and `qU j` are arbitrary with the stated polar forms. -/
theorem isSpinAction_hesselink [IsAlgClosed K] {ιW ιV : Type*} [Fintype ιW] [Fintype ιV]
    (d : ιW → ℕ) {U SU : ιV → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module K (U j)]
    [∀ j, FiniteDimensional K (U j)] [∀ j, AddCommGroup (SU j)] [∀ j, Module K (SU j)]
    (qW : ∀ i, QuadraticForm K (Module.Dual K (Fin (d i) → K) × (Fin (d i) → K)))
    (hqW : ∀ i, (qW i).polarBilin = (QuadraticForm.dualProd K (Fin (d i) → K)).polarBilin)
    (qU : ∀ j, QuadraticForm K (U j)) (ΓU : ∀ j, U j →ₗ[K] Module.End K (SU j))
    (hΓU : ∀ j, IsSpinModule (qU j) (ΓU j)) (u : ∀ j, U j →ₗ[K] U j)
    (TU : ∀ j, Module.End K (SU j)) (hTU : ∀ j, IsSpinAction (ΓU j) (u j) (TU j))
    (hTUu : ∀ j, IsUnipotent (TU j))
    {Γ : ((∀ i, Module.Dual K (Fin (d i) → K) × (Fin (d i) → K)) × ∀ j, U j) →ₗ[K]
      Module.End K S}
    (hΓ : IsSpinModule (QuadraticMap.prod (QuadraticMap.pi qW) (QuadraticMap.pi qU)) Γ)
    {T : Module.End K S}
    (hT : IsSpinAction Γ
      (LinearMap.prodMap (LinearMap.piMap fun i ↦ wPiece K (d i)) (LinearMap.piMap u)) T)
    (hTu : IsUnipotent T) :
    ∃ e : S ≃ₗ[K] (⨂[K] i, ExteriorAlgebra K (Fin (d i) → K)) ⊗[K] (⨂[K] j, SU j),
      ∀ s, e (T s) =
        map (PiTensorProduct.map fun i ↦ (ExteriorAlgebra.map (jordanBlock K (d i))).toLinearMap)
          (PiTensorProduct.map TU) (e s) :=
  isSpinAction_hesselink_proof d qW hqW qU ΓU hΓU u TU hTU hTUu hΓ hT hTu

/-- **Every element of `Sp(V)` fixes a quadratic form with the given polar form**, extend
Lemma 3.1, contra Prop. 2.1 (also Dye 1979, Thm 2). This is the input to the half-spin swap behind
the freeness and divisibility statements. extend Lemma 3.1 assumes that the polar form `b` is
nondegenerate. That hypothesis is dropped here, and the statement still holds, since no step of the
proof uses it (`results/spin-jordan-statements-check.md` §1.2, organize-archive 54a279c). The proof
takes square roots of Frobenius-semilinear forms, so `K` is perfect. -/
theorem exists_quadraticForm_comp_eq [PerfectField K] [FiniteDimensional K V]
    (q₀ : QuadraticForm K V) (g : V ≃ₗ[K] V)
    (hg : ∀ x y, q₀.polarBilin (g x) (g y) = q₀.polarBilin x y) :
    ∃ q : QuadraticForm K V, q.polarBilin = q₀.polarBilin ∧ ∀ x, q (g x) = q x :=
  exists_quadraticForm_comp_eq_proof q₀ g hg

/-- **Freeness for `k` a power of 2**, the "if" half of extend Cor. 5.4 and contra Cor. 6.3. Let
`dim V = 2k` with `k = 2^a` and `u` regular unipotent, of type `V(2k)`. Then the spin module is
`2^(2^a − a − 1)` copies of `J_(2k)`. The "only if" half is out of scope. -/
theorem blockCount_isSpinAction_of_pow_two [IsAlgClosed K] [FiniteDimensional K V] (a : ℕ)
    (hV : finrank K V = 2 ^ (a + 1)) {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S}
    (hΓ : IsSpinModule q Γ) {u : V →ₗ[K] V} (hu : IsRegularUnipotent u) {T : Module.End K S}
    (hT : IsSpinAction Γ u T) (hTu : IsUnipotent T) (d : ℕ) :
    blockCount T d = if d = 2 ^ (a + 1) then 2 ^ (2 ^ a - a - 1) else 0 :=
  sorry

/-- **Divisibility**, extend Cor. 5.3 and contra Cor. 6.2, by the proof of fce Prop. F1, which
needs no outside input. Let `dim V = 2k = 2^(a+1) k′` with `k′` odd and `u` regular unipotent, of
type `V(2k)`. Then every Jordan block of the spin action has size divisible by `2^(a+1)`, the
2-part of `2k`. -/
theorem dvd_of_blockCount_isSpinAction_ne_zero [IsAlgClosed K] [FiniteDimensional K V]
    {a k' : ℕ} (hk' : Odd k') (hV : finrank K V = 2 ^ (a + 1) * k') {q : QuadraticForm K V}
    {Γ : V →ₗ[K] Module.End K S} (hΓ : IsSpinModule q Γ) {u : V →ₗ[K] V}
    (hu : IsRegularUnipotent u) {T : Module.End K S} (hT : IsSpinAction Γ u T)
    (hTu : IsUnipotent T) {d : ℕ} (hd : blockCount T d ≠ 0) :
    2 ^ (a + 1) ∣ d :=
  sorry

end SpinJordan
