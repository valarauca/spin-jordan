module

public import OddPJordan.HellerShift
public import Mathlib.LinearAlgebra.Trace

set_option linter.style.header false

/-!
# `Ver_p` Monoidality, Unconditional `(A)`, `sdim` Multiplicativity, and Green's Recurrence

This module develops the self-contained, characteristic-`p` bottom-layer tensor engine that
unconditionally discharges Property `(A)` (`solve.md` Theorem 5.2, `f21407e`), `sdim`
multiplicativity (`papers/oddp-parity-note/oddp-parity-note.md` §7, `97b4143`), Green's recurrence
modulo `I_p` (and `n1-contra.md` Lemma 4.2, `632c10a`), and the `H^0` / chain-ambiguity lemmas of
`results/half-spin-oddp-quiet-check.md` (Lemmas 1–2, `cc97dc7`) — with zero external axioms and
zero citations of Renaud 1979, Green 1962, Coulembier–Etingof–Ostrik, or Benson.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section NegligibleIdeal

variable {K M N P Z : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]
variable [AddCommGroup P] [Module K P]
variable [AddCommGroup Z] [Module K Z]

/-- Powers of a tensor-product endomorphism distribute factorwise. -/
theorem tensorMap_pow (f : Module.End K M) (g : Module.End K N) (k : ℕ) :
    (TensorProduct.map f g) ^ k = TensorProduct.map (f ^ k) (g ^ k) := by
  induction k with
  | zero => simp [TensorProduct.map_one]
  | succ k ih =>
    ext m n
    simp [pow_succ, Module.End.mul_apply, ih]

private lemma shift_apply_val (a : ℕ) (v : Fin a → K) (i : Fin a) :
    shift K a v i = if h : i.1 + 1 < a then v ⟨i.1 + 1, h⟩ else 0 := by
  simpa only [pow_one] using shift_pow_apply K a 1 v i

private lemma one_add_pow_prime_eq_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {D : Module.End K M} (hD : D ^ p = 0) :
    (1 + D) ^ p = 1 := by
  have h := sub_one_pow_prime_pow p (1 + D) 1
  simp only [pow_one, add_sub_cancel_left] at h
  rw [hD] at h
  exact (sub_eq_zero.mp h.symm)

/-- The `P`-action nilpotent difference `((1 + DM) ⊗ (1 + DZ)) - 1` on `M ⊗[K] Z`. -/
def tensorDiff (DM : Module.End K M) (DZ : Module.End K Z) : Module.End K (M ⊗[K] Z) :=
  TensorProduct.map (1 + DM) (1 + DZ) - 1

theorem one_add_tensorDiff (DM : Module.End K M) (DZ : Module.End K Z) :
    1 + tensorDiff DM DZ = TensorProduct.map (1 + DM) (1 + DZ) := by
  simp [tensorDiff]

theorem tensorDiff_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {DM : Module.End K M} {DZ : Module.End K Z}
    (hDM : DM ^ p = 0) (hDZ : DZ ^ p = 0) :
    tensorDiff DM DZ ^ p = 0 := by
  have h1M := one_add_pow_prime_eq_one p hDM
  have h1Z := one_add_pow_prime_eq_one p hDZ
  have hpow : (TensorProduct.map (1 + DM) (1 + DZ)) ^ p = 1 := by
    rw [tensorMap_pow, h1M, h1Z, TensorProduct.map_one]
  have h := sub_one_pow_prime_pow p (TensorProduct.map (1 + DM) (1 + DZ)) 1
  simp only [pow_one] at h
  rw [tensorDiff, h, hpow, sub_self]

theorem commute_tensorDiff_tensorMap {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) :
    Commute (tensorDiff DM DN) (TensorProduct.map xM xN) := by
  apply TensorProduct.ext'; intro m n
  have hm := LinearMap.congr_fun hM.eq m
  have hn := LinearMap.congr_fun hN.eq n
  simp only [Module.End.mul_apply] at hm hn ⊢
  simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul,
    LinearMap.add_apply, map_sub, map_add, hm, hn]

/-- A `P`-equivariant linear map `f : M →ₗ[K] N` is trace-negligible (`f ∈ 𝒩(M, N)`) if
`tr(g ∘ f) = 0` for every `P`-equivariant map `g : N →ₗ[K] M`. -/
def IsNegligible (DM : Module.End K M) (DN : Module.End K N) (f : M →ₗ[K] N) : Prop :=
  (∀ x, f (DM x) = DN (f x)) ∧
    ∀ g : N →ₗ[K] M, (∀ y, g (DN y) = DM (g y)) → LinearMap.trace K M (g.comp f) = 0

theorem isNegligible_zero (DM : Module.End K M) (DN : Module.End K N) :
    IsNegligible DM DN (0 : M →ₗ[K] N) :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩

theorem isNegligible_add {DM : Module.End K M} {DN : Module.End K N} {f₁ f₂ : M →ₗ[K] N}
    (h₁ : IsNegligible DM DN f₁) (h₂ : IsNegligible DM DN f₂) :
    IsNegligible DM DN (f₁ + f₂) := by
  refine ⟨fun x ↦ by simp [h₁.1 x, h₂.1 x], fun g hg ↦ ?_⟩
  rw [LinearMap.comp_add, map_add, h₁.2 g hg, h₂.2 g hg, add_zero]

theorem isNegligible_neg {DM : Module.End K M} {DN : Module.End K N} {f : M →ₗ[K] N}
    (h : IsNegligible DM DN f) :
    IsNegligible DM DN (-f) := by
  refine ⟨fun x ↦ by simp [h.1 x], fun g hg ↦ ?_⟩
  rw [LinearMap.comp_neg, map_neg, h.2 g hg, neg_zero]

theorem isNegligible_sub {DM : Module.End K M} {DN : Module.End K N} {f₁ f₂ : M →ₗ[K] N}
    (h₁ : IsNegligible DM DN f₁) (h₂ : IsNegligible DM DN f₂) :
    IsNegligible DM DN (f₁ - f₂) := by
  rw [sub_eq_add_neg]
  exact isNegligible_add h₁ (isNegligible_neg h₂)

theorem isNegligible_smul {DM : Module.End K M} {DN : Module.End K N} {f : M →ₗ[K] N}
    (c : K) (h : IsNegligible DM DN f) :
    IsNegligible DM DN (c • f) := by
  refine ⟨fun x ↦ by simp [h.1 x], fun g hg ↦ ?_⟩
  rw [LinearMap.comp_smul, map_smul, h.2 g hg, smul_zero]

theorem isNegligible_comp_left {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    {f : M →ₗ[K] N} {h : N →ₗ[K] P}
    (hf : IsNegligible DM DN f) (hh : ∀ y, h (DN y) = DP (h y)) :
    IsNegligible DM DP (h.comp f) := by
  refine ⟨fun x ↦ by simp [hf.1 x, hh], fun g hg ↦ ?_⟩
  rw [← LinearMap.comp_assoc]
  exact hf.2 (g.comp h) (fun y ↦ by simp [hh y, hg])

theorem isNegligible_comp_right [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    {f : N →ₗ[K] P} {h : M →ₗ[K] N}
    (hf : IsNegligible DN DP f) (hh : ∀ x, h (DM x) = DN (h x)) :
    IsNegligible DM DP (f.comp h) := by
  refine ⟨fun x ↦ by simp [hh x, hf.1], fun g hg ↦ ?_⟩
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
  exact hf.2 (h.comp g) (fun y ↦ by simp [hg y, hh])

theorem isNegligible_conj [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (e : M ≃ₗ[K] N) (he : ∀ x, e (DM x) = DN (e x)) {f : Module.End K M}
    (hf : IsNegligible DM DM f) :
    IsNegligible DN DN (e.conj f) := by
  have he_symm : ∀ y, e.symm (DN y) = DM (e.symm y) := fun y ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  change IsNegligible DN DN ((e.toLinearMap.comp f).comp e.symm.toLinearMap)
  exact isNegligible_comp_right (isNegligible_comp_left hf he) he_symm

/-- Partial trace over `Z` with respect to a finite basis `b : Basis ι K Z`:
sends `g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)` to `n ↦ ∑ i, (id ⊗ b.coord i) (g (n ⊗ₜ b i))`. -/
noncomputable def partialTrace {ι : Type*} [Fintype ι] (b : Basis ι K Z)
    (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) : N →ₗ[K] M :=
  ∑ i : ι,
    ((TensorProduct.rid K M).toLinearMap.comp (LinearMap.lTensor M (b.coord i))).comp
      (g.comp ((TensorProduct.mk K N Z).flip (b i)))

private lemma partialTrace_apply {ι : Type*} [Fintype ι] (b : Basis ι K Z)
    (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) (n : N) :
    partialTrace b g n =
      ∑ i : ι, (TensorProduct.rid K M) ((LinearMap.lTensor M (b.coord i)) (g (n ⊗ₜ[K] b i))) := by
  simp [partialTrace]

private lemma rid_lTensor_coord_comp_lTensor {ι : Type*} [Fintype ι] (b : Basis ι K Z)
    (a : Module.End K Z) (i : ι) (x : M ⊗[K] Z) :
    (TensorProduct.rid K M) ((LinearMap.lTensor M (b.coord i)) ((LinearMap.lTensor M a) x)) =
      ∑ j : ι, (b.coord i (a (b j))) •
        (TensorProduct.rid K M) ((LinearMap.lTensor M (b.coord j)) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m z =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_smul, mul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm]
    rfl
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]

private lemma partialTrace_lTensor_comm {ι : Type*} [Fintype ι] (b : Basis ι K Z)
    (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) (a : Module.End K Z) :
    partialTrace b ((LinearMap.lTensor M a).comp g) =
      partialTrace b (g.comp (LinearMap.lTensor N a)) := by
  ext n
  simp only [partialTrace_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  calc ∑ i : ι, (TensorProduct.rid K M)
          ((LinearMap.lTensor M (b.coord i)) ((LinearMap.lTensor M a) (g (n ⊗ₜ[K] b i))))
      = ∑ i : ι, ∑ j : ι, (b.coord i (a (b j))) •
          (TensorProduct.rid K M) ((LinearMap.lTensor M (b.coord j)) (g (n ⊗ₜ[K] b i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ rid_lTensor_coord_comp_lTensor b a i _
    _ = ∑ j : ι, ∑ i : ι, (b.coord i (a (b j))) •
          (TensorProduct.rid K M) ((LinearMap.lTensor M (b.coord j)) (g (n ⊗ₜ[K] b i))) :=
        Finset.sum_comm
    _ = ∑ j : ι, (TensorProduct.rid K M)
          ((LinearMap.lTensor M (b.coord j)) (g (n ⊗ₜ[K] a (b j)))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_rhs => rw [← b.sum_repr (a (b j))]
        simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul]
        rfl

private lemma partialTrace_rTensor_left {ι : Type*} [Fintype ι] (b : Basis ι K Z)
    (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) (u : Module.End K M) :
    partialTrace b ((LinearMap.rTensor Z u).comp g) = u.comp (partialTrace b g) := by
  ext n
  simp only [partialTrace_apply, LinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hswap : ∀ x : M ⊗[K] Z,
      (TensorProduct.rid K M) ((LinearMap.lTensor M (b.coord i)) ((LinearMap.rTensor Z u) x)) =
        u ((TensorProduct.rid K M) ((LinearMap.lTensor M (b.coord i)) x)) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul m z => simp
    | add x y hx hy => simp [map_add, hx, hy]
  exact hswap (g (n ⊗ₜ[K] b i))

private lemma partialTrace_rTensor_right {ι : Type*} [Fintype ι] (b : Basis ι K Z)
    (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) (v : P →ₗ[K] N) :
    partialTrace b (g.comp (LinearMap.rTensor Z v)) = (partialTrace b g).comp v := by
  ext x
  simp [partialTrace_apply]

private lemma trace_eq_trace_partialTrace [FiniteDimensional K M] [FiniteDimensional K Z]
    {ι : Type*} [Fintype ι] (bZ : Basis ι K Z)
    (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) (f : M →ₗ[K] N) :
    LinearMap.trace K (M ⊗[K] Z) (g.comp (LinearMap.rTensor Z f)) =
      LinearMap.trace K M ((partialTrace bZ g).comp f) := by
  classical
  let bM := Module.finBasis K M
  let bMZ := bM.tensorProduct bZ
  rw [LinearMap.trace_eq_matrix_trace K bMZ, LinearMap.trace_eq_matrix_trace K bM]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, bMZ, LinearMap.comp_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialTrace_apply, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : ∀ x : M ⊗[K] Z,
      (bM.tensorProduct bZ).repr x (i, j) =
        bM.repr ((TensorProduct.rid K M) ((LinearMap.lTensor M (bZ.coord j)) x)) i := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul m z =>
      simp [Basis.tensorProduct_repr_tmul_apply]
    | add x y hx hy => simp [map_add, hx, hy]
  have harg : (LinearMap.rTensor Z f) ((bM.tensorProduct bZ) (i, j)) = f (bM i) ⊗ₜ[K] bZ j := by
    simp [Basis.tensorProduct_apply]
  rw [harg]
  exact hcoord (g (f (bM i) ⊗ₜ[K] bZ j))

/-- **Tensor-ideal property (right)** (`results/half-spin-oddp-n1-contra-r2.md` Prop. 2.1,
`632c10a`): if `f : M →ₗ[K] N` is negligible and `DZ ^ p = 0`, then `f ⊗ id_Z` is negligible. -/
theorem isNegligible_tensor_right (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K Z]
    {DM : Module.End K M} {DN : Module.End K N} {DZ : Module.End K Z}
    (hDZ : DZ ^ p = 0) {f : M →ₗ[K] N} (hf : IsNegligible DM DN f) :
    IsNegligible (tensorDiff DM DZ) (tensorDiff DN DZ) (LinearMap.rTensor Z f) := by
  have hp : p.Prime := Fact.out
  have h1Z := one_add_pow_prime_eq_one p hDZ
  have hinv_r : (1 + DZ) * (1 + DZ) ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, h1Z]
  have hinv_l : (1 + DZ) ^ (p - 1) * (1 + DZ) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le, h1Z]
  refine ⟨?_, ?_⟩
  · intro x
    induction x using TensorProduct.inductionOn with
    | tmul m z =>
      simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, LinearMap.rTensor_tmul,
        TensorProduct.map_tmul, LinearMap.add_apply, map_add, map_sub, hf.1 m]
    | add x y hx hy => simp [map_add, hx, hy]
  · intro g hg
    let bZ := Module.finBasis K Z
    rw [trace_eq_trace_partialTrace bZ g f]
    apply hf.2 (partialTrace bZ g)
    intro n
    have hg1 : g.comp (TensorProduct.map (1 + DN) (1 + DZ)) =
        (TensorProduct.map (1 + DM) (1 + DZ)).comp g := by
      ext y z
      have hx := hg (y ⊗ₜ[K] z)
      simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub] at hx
      exact sub_left_inj.mp hx
    have hsplitM : TensorProduct.map (1 + DM) (1 + DZ) =
        (LinearMap.rTensor Z (1 + DM)).comp (LinearMap.lTensor M (1 + DZ)) := by
      apply TensorProduct.ext'
      intro m z
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
        LinearMap.add_apply, Module.End.one_apply, TensorProduct.add_tmul, TensorProduct.tmul_add,
        map_add, LinearMap.rTensor_tmul]
    have hcomm_y : (partialTrace bZ g).comp (1 + DN) = (1 + DM).comp (partialTrace bZ g) := by
      have h1 : g.comp (LinearMap.rTensor Z (1 + DN)) =
          ((LinearMap.rTensor Z (1 + DM)).comp
            ((LinearMap.lTensor M (1 + DZ)).comp g)).comp
              (LinearMap.lTensor N ((1 + DZ) ^ (p - 1))) := by
        calc g.comp (LinearMap.rTensor Z (1 + DN))
            = (g.comp (TensorProduct.map (1 + DN) (1 + DZ))).comp
                (LinearMap.lTensor N ((1 + DZ) ^ (p - 1))) := by
              apply TensorProduct.ext'
              intro y z
              simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
                TensorProduct.map_tmul]
              have hz : (1 + DZ) (((1 + DZ) ^ (p - 1)) z) = z := by
                rw [← Module.End.mul_apply, hinv_r, Module.End.one_apply]
              rw [hz]
          _ = ((TensorProduct.map (1 + DM) (1 + DZ)).comp g).comp
                (LinearMap.lTensor N ((1 + DZ) ^ (p - 1))) := by rw [hg1]
          _ = ((LinearMap.rTensor Z (1 + DM)).comp
                ((LinearMap.lTensor M (1 + DZ)).comp g)).comp
                  (LinearMap.lTensor N ((1 + DZ) ^ (p - 1))) := by
              rw [hsplitM, ← LinearMap.comp_assoc]
      calc (partialTrace bZ g).comp (1 + DN)
          = partialTrace bZ (g.comp (LinearMap.rTensor Z (1 + DN))) :=
            (partialTrace_rTensor_right bZ g (1 + DN)).symm
        _ = partialTrace bZ (((LinearMap.rTensor Z (1 + DM)).comp
              ((LinearMap.lTensor M (1 + DZ)).comp g)).comp
                (LinearMap.lTensor N ((1 + DZ) ^ (p - 1)))) := by rw [h1]
        _ = partialTrace bZ ((LinearMap.rTensor Z (1 + DM)).comp
              (((LinearMap.lTensor M (1 + DZ)).comp g).comp
                (LinearMap.lTensor N ((1 + DZ) ^ (p - 1))))) := by
            rw [LinearMap.comp_assoc]
        _ = (1 + DM).comp (partialTrace bZ (((LinearMap.lTensor M (1 + DZ)).comp g).comp
              (LinearMap.lTensor N ((1 + DZ) ^ (p - 1))))) :=
            partialTrace_rTensor_left bZ _ (1 + DM)
        _ = (1 + DM).comp (partialTrace bZ ((LinearMap.lTensor M (1 + DZ)).comp
              (g.comp (LinearMap.lTensor N ((1 + DZ) ^ (p - 1)))))) := by
            rw [LinearMap.comp_assoc]
        _ = (1 + DM).comp (partialTrace bZ ((g.comp (LinearMap.lTensor N ((1 + DZ) ^ (p - 1)))).comp
              (LinearMap.lTensor N (1 + DZ)))) := by
            rw [partialTrace_lTensor_comm bZ _ (1 + DZ)]
        _ = (1 + DM).comp (partialTrace bZ g) := by
            congr 2
            apply TensorProduct.ext'
            intro y z
            simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul]
            have hz : ((1 + DZ) ^ (p - 1)) ((1 + DZ) z) = z := by
              rw [← Module.End.mul_apply, hinv_l, Module.End.one_apply]
            rw [hz]
    have hyn := LinearMap.congr_fun hcomm_y n
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.one_apply, map_add] at hyn
    exact add_left_cancel hyn

/-- **Tensor-ideal property (left)** (`f` negligible, `DZ ^ p = 0` ⇒ `id_Z ⊗ f` negligible). -/
theorem isNegligible_tensor_left (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K Z]
    {DM : Module.End K M} {DN : Module.End K N} {DZ : Module.End K Z}
    (hDZ : DZ ^ p = 0) {f : M →ₗ[K] N} (hf : IsNegligible DM DN f) :
    IsNegligible (tensorDiff DZ DM) (tensorDiff DZ DN) (LinearMap.lTensor Z f) := by
  have hcommM : ∀ x : Z ⊗[K] M,
      (TensorProduct.comm K Z M) (tensorDiff DZ DM x) =
        tensorDiff DM DZ ((TensorProduct.comm K Z M) x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul z m => simp [tensorDiff]
    | add x y hx hy => simp [map_add, hx, hy]
  have hcommN : ∀ x : N ⊗[K] Z,
      (TensorProduct.comm K Z N).symm (tensorDiff DN DZ x) =
        tensorDiff DZ DN ((TensorProduct.comm K Z N).symm x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul n z => simp [tensorDiff]
    | add x y hx hy => simp only [map_add]; rw [hx, hy]
  have heq : LinearMap.lTensor Z f =
      ((TensorProduct.comm K Z N).symm.toLinearMap.comp (LinearMap.rTensor Z f)).comp
        (TensorProduct.comm K Z M).toLinearMap := by
    apply TensorProduct.ext'; intro z m; simp
  rw [heq]
  exact isNegligible_comp_right
    (isNegligible_comp_left (isNegligible_tensor_right p hDZ hf) hcommN) hcommM

private lemma shift_equiv_eq_sum_pow {a : ℕ} (ha : 1 ≤ a)
    (u : Module.End K (Fin a → K)) (hu : ∀ x, u (shift K a x) = shift K a (u x)) :
    u = ∑ k : Fin a, (u (Pi.single ⟨a - 1, by omega⟩ 1) ⟨a - 1 - k.1, by omega⟩) •
      (shift K a ^ k.1) := by
  have hpow : ∀ k x, u ((shift K a ^ k) x) = (shift K a ^ k) (u x) := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, hu]
      rfl
  have hbasis_pow : ∀ j : Fin a,
      (shift K a ^ (a - 1 - j.1)) (Pi.single (⟨a - 1, by omega⟩ : Fin a) (1 : K)) =
        Pi.single j 1 := by
    intro j
    funext i
    rw [shift_pow_apply]
    by_cases hlt : i.1 + (a - 1 - j.1) < a
    · simp only [hlt, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij
        have heq : (⟨i.1 + (a - 1 - i.1), hlt⟩ : Fin a) = ⟨a - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, Pi.single_eq_same, Pi.single_eq_same]
      · have hne : (⟨i.1 + (a - 1 - j.1), hlt⟩ : Fin a) ≠ ⟨a - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; exact hij (Fin.ext (by omega))
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hij]
    · simp only [hlt, ↓reduceDIte]
      have hij : i ≠ j := fun h ↦ by subst h; omega
      rw [Pi.single_eq_of_ne hij]
  apply (Pi.basisFun K (Fin a)).ext
  intro j
  simp only [Pi.basisFun_apply]
  rw [← hbasis_pow j, hpow]
  funext i
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  rw [shift_pow_apply]
  by_cases hlt : i.1 + (a - 1 - j.1) < a
  · simp only [hlt, ↓reduceDIte]
    have htarget : ∀ k : Fin a,
        (shift K a ^ k.1) ((shift K a ^ (a - 1 - j.1))
          (Pi.single (⟨a - 1, by omega⟩ : Fin a) (1 : K))) i =
          if k.1 = j.1 - i.1 then 1 else 0 := by
      intro k
      rw [hbasis_pow j, shift_pow_apply]
      by_cases hk : i.1 + k.1 < a
      · simp only [hk, ↓reduceDIte]
        by_cases hkj : k.1 = j.1 - i.1
        · have heq : (⟨i.1 + k.1, hk⟩ : Fin a) = j := Fin.ext (by dsimp; omega)
          rw [heq, Pi.single_eq_same, ite_eq_left_iff.mpr fun h ↦ absurd hkj h]
        · have hne : (⟨i.1 + k.1, hk⟩ : Fin a) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; exact hkj (by omega)
          rw [Pi.single_eq_of_ne hne, ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
      · simp only [hk, ↓reduceDIte]
        have hkj : k.1 ≠ j.1 - i.1 := by omega
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hkj).symm
    simp_rw [htarget]
    rw [Finset.sum_eq_single (⟨j.1 - i.1, by omega⟩ : Fin a)]
    · simp only [↓reduceIte, mul_one]
      exact congrArg (u (Pi.single ⟨a - 1, by omega⟩ 1)) (Fin.ext (by dsimp; omega))
    · intro k _ hkne
      have : k.1 ≠ j.1 - i.1 := fun h ↦ hkne (Fin.ext h)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hlt, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hbasis_pow j, shift_pow_apply]
    by_cases hk : i.1 + k.1 < a
    · simp only [hk, ↓reduceDIte]
      have hne : (⟨i.1 + k.1, hk⟩ : Fin a) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · simp [hk]

private lemma trace_shift_pow (a k : ℕ) (hk : 1 ≤ k) :
    LinearMap.trace K (Fin a → K) (shift K a ^ k) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin a))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [shift_pow_apply]
  split_ifs with hlt
  · have hne : (⟨i.1 + k, hlt⟩ : Fin a) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    exact Pi.single_eq_of_ne (M := fun _ : Fin a ↦ K) hne 1
  · rfl

private lemma trace_shift_equiv {a : ℕ} (ha : 1 ≤ a)
    (u : Module.End K (Fin a → K)) (hu : ∀ x, u (shift K a x) = shift K a (u x)) :
    LinearMap.trace K (Fin a → K) u =
      (a : K) * u (Pi.single ⟨a - 1, by omega⟩ 1) ⟨a - 1, by omega⟩ := by
  conv_lhs => rw [shift_equiv_eq_sum_pow ha u hu]
  rw [map_sum]
  rw [Finset.sum_eq_single (⟨0, ha⟩ : Fin a)]
  · simp only [Nat.sub_zero, pow_zero, map_smul, smul_eq_mul, Module.End.one_eq_id,
      LinearMap.trace_id, finrank_fin_fun]
    ring
  · intro k _ hk0
    have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    rw [map_smul, trace_shift_pow a k.1 hk1, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma shift_equiv_top_coeff_zero_of_ne {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≠ b) (f : (Fin a → K) →ₗ[K] (Fin b → K))
    (hf : ∀ x, f (shift K a x) = shift K b (f x))
    (g : (Fin b → K) →ₗ[K] (Fin a → K))
    (hg : ∀ y, g (shift K b y) = shift K a (g y)) :
    (g.comp f) (Pi.single ⟨a - 1, by omega⟩ 1) ⟨a - 1, by omega⟩ = 0 := by
  classical
  have hfpow : ∀ k x, f ((shift K a ^ k) x) = (shift K b ^ k) (f x) := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, hf]
      rfl
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hv0 : (shift K b ^ a) (f (Pi.single ⟨a - 1, by omega⟩ 1)) = 0 := by
      rw [← hfpow, shift_pow_self, LinearMap.zero_apply, map_zero]
    have htop0 : f (Pi.single ⟨a - 1, by omega⟩ 1) ⟨b - 1, by omega⟩ = 0 := by
      have h0 := congrFun hv0 ⟨b - 1 - a, by omega⟩
      rw [shift_pow_apply] at h0
      have hidx : b - 1 - a + a < b := by omega
      simp only [hidx, ↓reduceDIte, Pi.zero_apply] at h0
      convert h0 using 2
      exact Fin.ext (by dsimp; omega)
    let w : Fin b → K := fun i ↦
      if h : 0 < i.1 then f (Pi.single ⟨a - 1, by omega⟩ 1) ⟨i.1 - 1, by omega⟩ else 0
    have hfw : f (Pi.single ⟨a - 1, by omega⟩ 1) = shift K b w := by
      funext i
      rw [shift_apply_val]
      by_cases hi : i.1 + 1 < b
      · simp only [hi, ↓reduceDIte, w, show 0 < i.1 + 1 by omega]
        congr 1
      · simp only [hi, ↓reduceDIte]
        have hi_eq : i = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, htop0]
    rw [LinearMap.comp_apply, hfw, hg, shift_apply_val]
    simp [not_lt.mpr (by omega : a ≤ a - 1 + 1)]
  · have hcomp_eq : ∀ x, (g.comp f) (shift K a x) = shift K a ((g.comp f) x) := fun x ↦ by
      simp [hf x, hg]
    by_contra hc
    have hker : LinearMap.ker (g.comp f) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      have hne : ∃ i : Fin a, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx0 (funext hall)
      let S : Finset (Fin a) := Finset.univ.filter fun i ↦ x i ≠ 0
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let m := S.max' hS
      have hm_ne : x m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hm_max : ∀ j : Fin a, m < j → x j = 0 := fun j hj ↦ by
        by_contra hj0
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
        exact absurd (Finset.le_max' S j hjS) (not_le.mpr hj)
      have hval := congrFun (LinearMap.mem_ker.mp hx) m
      conv_lhs at hval => rw [shift_equiv_eq_sum_pow ha (g.comp f) hcomp_eq]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply] at hval
      rw [Finset.sum_eq_single (⟨0, ha⟩ : Fin a)] at hval
      · simp only [Nat.sub_zero, pow_zero, Module.End.one_apply] at hval
        exact mul_ne_zero hc hm_ne hval
      · intro k _ hk0
        have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        rw [shift_pow_apply]
        split_ifs with hlt
        · rw [hm_max ⟨m.1 + k.1, hlt⟩ (show m.1 < m.1 + k.1 by omega), mul_zero]
        · rw [mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hinj : Function.Injective (g.comp f) := LinearMap.ker_eq_bot.mp hker
    have hle := LinearMap.finrank_le_finrank_of_injective (Function.Injective.of_comp hinj)
    simp only [finrank_fin_fun] at hle
    omega

/-- The standard basis vector `e_0` lies in `layerNum (shift K a) a` for `1 ≤ a`. -/
theorem single_zero_mem_layerNum_shift {a : ℕ} (ha : 1 ≤ a) :
    Pi.single (⟨0, ha⟩ : Fin a) (1 : K) ∈ layerNum (shift K a) a := by
  refine ⟨?_, ?_⟩
  · change shift K a (Pi.single ⟨0, ha⟩ 1) = 0
    funext i; rw [shift_apply_val]
    split_ifs with hlt
    · have hne : (⟨i.1 + 1, hlt⟩ : Fin a) ≠ ⟨0, ha⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      exact Pi.single_eq_of_ne (M := fun _ : Fin a ↦ K) hne 1
    · rfl
  · refine ⟨Pi.single ⟨a - 1, by omega⟩ 1, ?_⟩
    funext i; rw [shift_pow_apply]
    by_cases hi : i.1 + (a - 1) < a
    · simp only [hi, ↓reduceDIte]
      have hi0 : i = ⟨0, ha⟩ := Fin.ext (by dsimp; omega)
      have htop : (⟨i.1 + (a - 1), hi⟩ : Fin a) = ⟨a - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [htop, Pi.single_eq_same, hi0, Pi.single_eq_same]
    · simp only [hi, ↓reduceDIte]
      have hi0 : i ≠ ⟨0, ha⟩ := fun h ↦ by
        have h0 : i.1 = 0 := congrArg Fin.val h
        omega
      rw [Pi.single_eq_of_ne hi0]

private lemma shift_equiv_block_bottomLayerHom_zero_iff {a : ℕ} (ha : 1 ≤ a)
    (f : Module.End K (Fin a → K)) (hf : ∀ x, f (shift K a x) = shift K a (f x)) :
    bottomLayerHom (shift K a) (shift K a) f hf a = 0 ↔
      f (Pi.single ⟨a - 1, by omega⟩ 1) ⟨a - 1, by omega⟩ = 0 := by
  have he0_mem := single_zero_mem_layerNum_shift (K := K) ha
  have hden_bot : layerDen (shift K a) a = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hmem
    change v ∈ LinearMap.ker (shift K a) ⊓ LinearMap.range (shift K a ^ a) at hmem
    rw [shift_pow_self, LinearMap.range_zero, inf_bot_eq, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hfe0 : f (Pi.single ⟨0, ha⟩ 1) =
      (f (Pi.single ⟨a - 1, by omega⟩ 1) ⟨a - 1, by omega⟩) • Pi.single ⟨0, ha⟩ 1 := by
    conv_lhs => rw [shift_equiv_eq_sum_pow ha f hf]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single (⟨0, ha⟩ : Fin a)]
    · simp
    · intro k _ hk0
      have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      have h0 : (shift K a ^ k.1) (Pi.single (⟨0, ha⟩ : Fin a) (1 : K)) = 0 := by
        funext i; rw [shift_pow_apply]
        split_ifs with hlt
        · have hne : (⟨i.1 + k.1, hlt⟩ : Fin a) ≠ ⟨0, ha⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          exact Pi.single_eq_of_ne (M := fun _ : Fin a ↦ K) hne 1
        · rfl
      rw [h0, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  constructor
  · intro hzero
    have hv := LinearMap.congr_fun hzero (Submodule.Quotient.mk ⟨Pi.single ⟨0, ha⟩ 1, he0_mem⟩)
    rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero,
      hden_bot, Submodule.mem_bot] at hv
    have hval := congrFun (congrArg Subtype.val hv) ⟨0, ha⟩
    dsimp at hval
    rw [hfe0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hval
    exact hval
  · intro hc0
    apply LinearMap.ext
    intro q
    rcases Quotient.exists_rep q with ⟨⟨v, hv⟩, rfl⟩
    change bottomLayerHom (shift K a) (shift K a) f hf a (Submodule.Quotient.mk ⟨v, hv⟩) = 0
    rw [bottomLayerHom_mkQ, Submodule.Quotient.mk_eq_zero, hden_bot, Submodule.mem_bot]
    apply Subtype.ext
    dsimp
    have hv_ker : ∀ i : Fin a, i ≠ ⟨0, ha⟩ → v i = 0 := by
      intro i hi
      have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
      have h0 := congrFun (LinearMap.mem_ker.mp hv.1) ⟨i.1 - 1, by omega⟩
      rw [shift_apply_val] at h0
      have hlt : i.1 - 1 + 1 < a := by omega
      simp only [hlt, ↓reduceDIte, Pi.zero_apply] at h0
      convert h0 using 2
      exact Fin.ext (by dsimp; omega)
    have hv_eq : v = v ⟨0, ha⟩ • Pi.single ⟨0, ha⟩ 1 := by
      funext i
      by_cases hi : i = ⟨0, ha⟩
      · subst hi; simp
      · simp [hv_ker i hi, Pi.single_eq_of_ne hi]
    rw [hv_eq, map_smul, hfe0, hc0, zero_smul, smul_zero]

private lemma funCongrLeft_shift {a b : ℕ} (h : a = b) (x : Fin b → K) :
    LinearEquiv.funCongrLeft K K (finCongr h) (shift K b x) =
      shift K a (LinearEquiv.funCongrLeft K K (finCongr h) x) := by
  subst h; rfl

private lemma funCongrLeft_top {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a = b)
    (x : Fin b → K) :
    LinearEquiv.funCongrLeft K K (finCongr h) x ⟨a - 1, by omega⟩ = x ⟨b - 1, by omega⟩ := by
  subst h; rfl

private lemma bottomLayer_shift_subsingleton_of_ne {a c : ℕ} (ha : 1 ≤ a) (hca : c ≠ a) :
    Subsingleton (BottomLayer (shift K a) c) := by
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨fun x y ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ x with ⟨u, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨v, rfl⟩
    rw [Submodule.Quotient.eq]
    exact (u - v).2
  · have hfin : finrank K (BottomLayer (shift K a) c) = 0 := by
      have h1 := finrank_bottomLayer_eq_blockCount (jordanBlock K a) (Nat.pos_of_ne_zero hc0)
      have hsub : jordanBlock K a - 1 = shift K a := by simp [jordanBlock]
      rw [hsub] at h1
      rw [h1, blockCount_jordanBlock K ha c, ite_eq_right_iff.mpr fun h ↦ absurd h hca]
    exact Module.finrank_zero_iff.mp hfin

/-- **Characterization of Negligible `P`-Morphisms** (`results/half-spin-oddp-n1-contra-r2.md`
Prop. 2.1, `632c10a`): over any field `K` of prime characteristic `p`, for `DM^p = 0, DN^p = 0`,
a `P`-equivariant map `f : M →ₗ[K] N` is negligible iff `F_c(f) = 0` for all `1 ≤ c ≤ p - 1`. -/
theorem isNegligible_iff_bottomLayerHom_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    {f : M →ₗ[K] N} (hf : ∀ x, f (DM x) = DN (f x)) :
    IsNegligible DM DN f ↔
      ∀ c, 1 ≤ c → c ≤ p - 1 → bottomLayerHom DM DN f hf c = 0 := by
  have hp : p.Prime := Fact.out
  have hM_unip : IsUnipotent (1 + DM) := ⟨p, by simpa using hDM⟩
  have hN_unip : IsUnipotent (1 + DN) := ⟨p, by simpa using hDN⟩
  obtain ⟨kM, a, eM, ha_pos, heM, ha_card⟩ := exists_piMap_jordanBlock hM_unip
  obtain ⟨kN, b, eN, hb_pos, heN, hb_card⟩ := exists_piMap_jordanBlock hN_unip
  have hDM' : ((1 + DM) - 1) ^ p = 0 := by simpa using hDM
  have hDN' : ((1 + DN) - 1) ^ p = 0 := by simpa using hDN
  have ha_le : ∀ i, a i ≤ p := fun i ↦ by
    by_contra hgt
    have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hDM' (by omega : p < a i)
    rw [ha_card (a i) (ha_pos i)] at h0
    have hpos : 0 < (Finset.univ.filter fun j : Fin kM ↦ a j = a i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    omega
  have hb_le : ∀ j, b j ≤ p := fun j ↦ by
    by_contra hgt
    have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hDN' (by omega : p < b j)
    rw [hb_card (b j) (hb_pos j)] at h0
    have hpos : 0 < (Finset.univ.filter fun l : Fin kN ↦ b l = b j).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    omega
  let DM' : Module.End K (∀ i : Fin kM, Fin (a i) → K) :=
    LinearMap.piMap (fun i ↦ shift K (a i))
  let DN' : Module.End K (∀ j : Fin kN, Fin (b j) → K) :=
    LinearMap.piMap (fun j ↦ shift K (b j))
  have heM_D : ∀ x, eM (DM x) = DM' (eM x) := fun x ↦ by
    have h1 := heM x
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h1
    have hsub : ∀ v : ∀ i : Fin kM, Fin (a i) → K,
        LinearMap.piMap (fun i ↦ jordanBlock K (a i)) v = v + DM' v := fun v ↦ by
      funext i; simp [DM', jordanBlock]
    rw [hsub] at h1
    exact add_left_cancel h1
  have heN_D : ∀ y, eN (DN y) = DN' (eN y) := fun y ↦ by
    have h1 := heN y
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h1
    have hsub : ∀ v : ∀ j : Fin kN, Fin (b j) → K,
        LinearMap.piMap (fun j ↦ jordanBlock K (b j)) v = v + DN' v := fun v ↦ by
      funext j; simp [DN', jordanBlock]
    rw [hsub] at h1
    exact add_left_cancel h1
  have heM_symm : ∀ x, eM.symm (DM' x) = DM (eM.symm x) := fun x ↦
    eM.injective (by rw [eM.apply_symm_apply, heM_D, eM.apply_symm_apply])
  have heN_symm : ∀ y, eN.symm (DN' y) = DN (eN.symm y) := fun y ↦
    eN.injective (by rw [eN.apply_symm_apply, heN_D, eN.apply_symm_apply])
  let f' : (∀ i : Fin kM, Fin (a i) → K) →ₗ[K] (∀ j : Fin kN, Fin (b j) → K) :=
    (eN.toLinearMap.comp f).comp eM.symm.toLinearMap
  have hf' : ∀ x, f' (DM' x) = DN' (f' x) := fun x ↦ by
    simp [f', heM_symm, hf, heN_D]
  have hneg_iff : IsNegligible DM DN f ↔ IsNegligible DM' DN' f' := by
    constructor
    · intro hneg
      exact isNegligible_comp_right (isNegligible_comp_left hneg heN_D) heM_symm
    · intro hneg
      have hback : f = (eN.symm.toLinearMap.comp f').comp eM.toLinearMap := by
        ext x; simp [f']
      rw [hback]
      exact isNegligible_comp_right (isNegligible_comp_left hneg heN_symm) heM_D
  have hbl_iff : ∀ c, bottomLayerHom DM DN f hf c = 0 ↔ bottomLayerHom DM' DN' f' hf' c = 0 := by
    intro c
    have heq : bottomLayerHom DM' DN' f' hf' c =
        ((bottomLayerEquiv DN DN' eN heN_D c).toLinearMap.comp
          (bottomLayerHom DM DN f hf c)).comp
          (bottomLayerEquiv DM DM' eM heM_D c).symm.toLinearMap := by
      apply LinearMap.ext
      intro q
      rcases Quotient.exists_rep q with ⟨u, rfl⟩
      rfl
    rw [heq]
    constructor
    · intro h0; rw [h0]; simp
    · intro h0
      apply LinearMap.ext
      intro v
      have hv := LinearMap.congr_fun h0 ((bottomLayerEquiv DM DM' eM heM_D c) v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.zero_apply] at hv
      exact (bottomLayerEquiv DN DN' eN heN_D c).injective (by simpa using hv)
  rw [hneg_iff]
  simp_rw [hbl_iff]
  let fBlk : ∀ (j : Fin kN) (i : Fin kM), (Fin (a i) → K) →ₗ[K] (Fin (b j) → K) :=
    fun j i ↦ (LinearMap.proj j).comp (f'.comp (LinearMap.single K (fun i ↦ Fin (a i) → K) i))
  have hfBlk : ∀ j i x, fBlk j i (shift K (a i) x) = shift K (b j) (fBlk j i x) := fun j i x ↦ by
    have h1 := congrFun (hf' (Pi.single i x)) j
    have h2 : DM' (Pi.single i x) = Pi.single i (shift K (a i) x) := by
      funext l
      by_cases hl : l = i
      · subst hl; simp [DM']
      · simp [DM', Pi.single_eq_of_ne hl]
    rw [h2] at h1
    exact h1
  have hneg_blk : IsNegligible DM' DN' f' ↔
      ∀ (j : Fin kN) (i : Fin kM) (hab : a i = b j), a i ≤ p - 1 →
        fBlk j i (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1)
          ⟨b j - 1, by have := hb_pos j; omega⟩ = 0 := by
    constructor
    · intro hneg j i hab hale
      let g : (∀ l : Fin kN, Fin (b l) → K) →ₗ[K] (∀ l : Fin kM, Fin (a l) → K) :=
        (LinearMap.single K (fun l ↦ Fin (a l) → K) i).comp
          ((LinearEquiv.funCongrLeft K K (finCongr hab)).toLinearMap.comp (LinearMap.proj j))
      have hg : ∀ y, g (DN' y) = DM' (g y) := fun y ↦ by
        funext l
        by_cases hl : l = i
        · subst hl
          change Pi.single (M := fun r : Fin kM ↦ Fin (a r) → K) l
              (LinearEquiv.funCongrLeft K K (finCongr hab) (shift K (b j) (y j))) l =
            shift K (a l) (Pi.single (M := fun r : Fin kM ↦ Fin (a r) → K) l
              (LinearEquiv.funCongrLeft K K (finCongr hab) (y j)) l)
          simp only [Pi.single_eq_same]
          exact funCongrLeft_shift hab (y j)
        · simp [g, DM', Pi.single_eq_of_ne hl]
      have htr0 := hneg.2 g hg
      let u : Module.End K (Fin (a i) → K) :=
        (LinearEquiv.funCongrLeft K K (finCongr hab)).toLinearMap.comp (fBlk j i)
      have hu : ∀ x, u (shift K (a i) x) = shift K (a i) (u x) := fun x ↦ by
        change LinearEquiv.funCongrLeft K K (finCongr hab) (fBlk j i (shift K (a i) x)) =
          shift K (a i) (LinearEquiv.funCongrLeft K K (finCongr hab) (fBlk j i x))
        rw [hfBlk j i x, funCongrLeft_shift hab]
      have htr_eq : LinearMap.trace K _ (g.comp f') = LinearMap.trace K _ u := by
        let bAll : Basis (Σ l : Fin kM, Fin (a l)) K (∀ l : Fin kM, Fin (a l) → K) :=
          Pi.basis (fun l ↦ Pi.basisFun K (Fin (a l)))
        rw [LinearMap.trace_eq_matrix_trace K bAll,
          LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin (a i)))]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, bAll, Pi.basis_apply,
          Pi.basis_repr, Pi.basisFun_apply, Pi.basisFun_repr]
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [g, u, fBlk]
        · intro l _ hli
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [g, Pi.single_eq_of_ne hli]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [htr_eq, trace_shift_equiv (ha_pos i) u hu] at htr0
      have ha_ne0 : (a i : K) ≠ 0 := by
        intro h0
        have hdvd := (CharP.cast_eq_zero_iff K p (a i)).mp h0
        have := Nat.le_of_dvd (ha_pos i) hdvd
        have := hp.two_le
        omega
      have hu0 := (mul_eq_zero.mp htr0).resolve_left ha_ne0
      change LinearEquiv.funCongrLeft K K (finCongr hab)
        (fBlk j i (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1))
        ⟨a i - 1, by have := ha_pos i; omega⟩ = 0 at hu0
      rwa [funCongrLeft_top (ha_pos i) (hb_pos j) hab] at hu0
    · intro hblk
      refine ⟨hf', fun g hg ↦ ?_⟩
      let bAll : Basis (Σ l : Fin kM, Fin (a l)) K (∀ l : Fin kM, Fin (a l) → K) :=
        Pi.basis (fun l ↦ Pi.basisFun K (Fin (a l)))
      rw [LinearMap.trace_eq_matrix_trace K bAll]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, bAll, Pi.basis_apply,
        Pi.basis_repr]
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      let gBlk : ∀ (j : Fin kN), (Fin (b j) → K) →ₗ[K] (Fin (a i) → K) :=
        fun j ↦ (LinearMap.proj i).comp (g.comp (LinearMap.single K (fun l ↦ Fin (b l) → K) j))
      have hgBlk : ∀ j y, gBlk j (shift K (b j) y) = shift K (a i) (gBlk j y) := fun j y ↦ by
        have h1 := congrFun (hg (Pi.single j y)) i
        have h2 : DN' (Pi.single j y) = Pi.single j (shift K (b j) y) := by
          funext l
          by_cases hl : l = j
          · subst hl; simp [DN']
          · simp [DN', Pi.single_eq_of_ne hl]
        rw [h2] at h1
        exact h1
      have hdecomp : ∀ x : Fin (a i) → K,
          (g.comp f') (Pi.single i x) i = ∑ j : Fin kN, (gBlk j).comp (fBlk j i) x := by
        intro x
        have hsum : f' (Pi.single i x) = ∑ j : Fin kN, Pi.single j (fBlk j i x) := by
          funext l
          rw [Finset.sum_apply, Finset.sum_eq_single l]
          · simp [fBlk]
          · intro j _ hjl; simp [Pi.single_eq_of_ne (Ne.symm hjl)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [LinearMap.comp_apply, hsum, map_sum, Finset.sum_apply]
        rfl
      simp only [Pi.basisFun_apply, Pi.basisFun_repr]
      simp_rw [hdecomp, Finset.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have htr_j : ∑ r : Fin (a i), ((gBlk j).comp (fBlk j i)) (Pi.single r 1) r =
          LinearMap.trace K (Fin (a i) → K) ((gBlk j).comp (fBlk j i)) := by
        rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin (a i)))]
        simp [Matrix.trace, Matrix.diag]
      rw [htr_j, trace_shift_equiv (ha_pos i) _ (fun x ↦ by simp [hfBlk j i x, hgBlk j])]
      by_cases hab : a i = b j
      · by_cases hap : a i = p
        · have hzero : (a i : K) = 0 := by rw [hap]; exact CharP.cast_eq_zero K p
          rw [hzero, zero_mul]
        · have hale : a i ≤ p - 1 := by have := ha_le i; omega
          have htop0 := hblk j i hab hale
          let eab := LinearEquiv.funCongrLeft K K (finCongr hab)
          let u : Module.End K (Fin (a i) → K) := eab.toLinearMap.comp (fBlk j i)
          have hu0 : u (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1)
              ⟨a i - 1, by have := ha_pos i; omega⟩ = 0 := by
            change LinearEquiv.funCongrLeft K K (finCongr hab)
              (fBlk j i (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1))
              ⟨a i - 1, by have := ha_pos i; omega⟩ = 0
            rw [funCongrLeft_top (ha_pos i) (hb_pos j) hab]
            exact htop0
          let w : Fin (a i) → K := fun r ↦
            if h : 0 < r.1 then u (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1)
              ⟨r.1 - 1, by omega⟩ else 0
          have huw : u (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1) = shift K (a i) w := by
            funext r
            rw [shift_apply_val]
            by_cases hr : r.1 + 1 < a i
            · simp only [hr, ↓reduceDIte, w, show 0 < r.1 + 1 by omega]
              congr 1
            · simp only [hr, ↓reduceDIte]
              have hr_eq : r = ⟨a i - 1, by have := ha_pos i; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hr_eq, hu0]
          have hfw : fBlk j i (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1) =
              shift K (b j) (eab.symm w) := by
            apply eab.injective
            change u (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1) =
              LinearEquiv.funCongrLeft K K (finCongr hab) (shift K (b j) (eab.symm w))
            rw [funCongrLeft_shift hab, huw]
            change shift K (a i) w = shift K (a i) (eab (eab.symm w))
            rw [eab.apply_symm_apply]
          rw [LinearMap.comp_apply, hfw, hgBlk j, shift_apply_val]
          simp [not_lt.mpr (by have := ha_pos i; omega : a i ≤ a i - 1 + 1)]
      · rw [shift_equiv_top_coeff_zero_of_ne (ha_pos i) (hb_pos j) hab (fBlk j i) (hfBlk j i)
          (gBlk j) (hgBlk j), mul_zero]
  rw [hneg_blk]
  have hbl_blk : ∀ c, 1 ≤ c → c ≤ p - 1 →
      (bottomLayerHom DM' DN' f' hf' c = 0 ↔
        ∀ (j : Fin kN) (i : Fin kM) (hab : a i = b j), a i = c →
          fBlk j i (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1)
            ⟨b j - 1, by have := hb_pos j; omega⟩ = 0) := by
    intro c hc1 hcp
    let eMbl := bottomLayerPiEquiv (fun i : Fin kM ↦ shift K (a i)) c
    let eNbl := bottomLayerPiEquiv (fun j : Fin kN ↦ shift K (b j)) c
    have hcomp : ∀ (j : Fin kN) (i : Fin kM),
        (LinearMap.proj j).comp
          ((eNbl.toLinearMap.comp (bottomLayerHom DM' DN' f' hf' c)).comp
            (eMbl.symm.toLinearMap.comp
              (LinearMap.single K (fun l : Fin kM ↦ BottomLayer (shift K (a l)) c) i))) =
        bottomLayerHom (shift K (a i)) (shift K (b j)) (fBlk j i) (hfBlk j i) c := by
      intro j i
      apply LinearMap.ext
      intro q
      rcases Quotient.exists_rep q with ⟨⟨v, hv⟩, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.single_apply,
        LinearEquiv.coe_coe, LinearMap.proj_apply, eMbl, eNbl]
      have hsymm : (bottomLayerPiEquiv (fun l : Fin kM ↦ shift K (a l)) c).symm
          (Pi.single i (Submodule.Quotient.mk ⟨v, hv⟩)) =
          Submodule.Quotient.mk ⟨Pi.single i v, by
            refine ⟨?_, ?_⟩
            · change LinearMap.piMap (fun l ↦ shift K (a l)) (Pi.single i v) = 0
              funext l
              by_cases hl : l = i
              · subst hl; simpa using LinearMap.mem_ker.mp hv.1
              · simp [Pi.single_eq_of_ne hl]
            · obtain ⟨w, hw⟩ := hv.2
              refine ⟨Pi.single i w, ?_⟩
              have hpow_pi : ∀ n (z : ∀ l : Fin kM, Fin (a l) → K) l,
                  (LinearMap.piMap (fun l ↦ shift K (a l)) ^ n) z l =
                    (shift K (a l) ^ n) (z l) := fun n ↦ by
                induction n with
                | zero => intro z l; simp
                | succ n ih =>
                  intro z l
                  rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
                  rfl
              funext l
              rw [hpow_pi]
              by_cases hl : l = i
              · subst hl; simpa using hw
              · simp [Pi.single_eq_of_ne hl]⟩ := by
        apply (bottomLayerPiEquiv (fun l : Fin kM ↦ shift K (a l)) c).injective
        rw [LinearEquiv.apply_symm_apply]
        funext l
        by_cases hl : l = i
        · subst hl
          rw [Pi.single_eq_same]
          change Submodule.Quotient.mk ⟨v, hv⟩ =
            Submodule.Quotient.mk (⟨Pi.single (M := fun r : Fin kM ↦ Fin (a r) → K) l v l, _⟩ :
              layerNum (shift K (a l)) c)
          congr 1; apply Subtype.ext
          exact (Pi.single_eq_same (M := fun r : Fin kM ↦ Fin (a r) → K) l v).symm
        · rw [Pi.single_eq_of_ne hl]
          symm
          change Submodule.Quotient.mk
            (⟨Pi.single (M := fun r : Fin kM ↦ Fin (a r) → K) i v l, _⟩ :
              layerNum (shift K (a l)) c) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          convert Submodule.zero_mem _
          exact Subtype.ext (Pi.single_eq_of_ne (M := fun r : Fin kM ↦ Fin (a r) → K) hl v)
      change (bottomLayerPiEquiv (fun j : Fin kN ↦ shift K (b j)) c)
        (bottomLayerHom DM' DN' f' hf' c
          ((bottomLayerPiEquiv (fun l : Fin kM ↦ shift K (a l)) c).symm
            (Pi.single i (Submodule.Quotient.mk ⟨v, hv⟩)))) j = _
      rw [hsymm]
      rfl
    constructor
    · intro h0 j i hab hai
      have hbl_ji :
          bottomLayerHom (shift K (a i)) (shift K (b j)) (fBlk j i) (hfBlk j i) c = 0 := by
        rw [← hcomp j i, h0]; simp
      let eab := LinearEquiv.funCongrLeft K K (finCongr hab)
      let u : Module.End K (Fin (a i) → K) := eab.toLinearMap.comp (fBlk j i)
      have heab : ∀ y, eab (shift K (b j) y) = shift K (a i) (eab y) := fun y ↦
        funCongrLeft_shift hab y
      have hu : ∀ x, u (shift K (a i) x) = shift K (a i) (u x) := fun x ↦ by
        change eab (fBlk j i (shift K (a i) x)) = shift K (a i) (eab (fBlk j i x))
        rw [hfBlk j i x, heab]
      have hbl_ji' :
          bottomLayerHom (shift K (a i)) (shift K (b j)) (fBlk j i) (hfBlk j i) (a i) = 0 :=
        hai ▸ hbl_ji
      have hu_bl0 : bottomLayerHom (shift K (a i)) (shift K (a i)) u hu (a i) = 0 := by
        have h1 : bottomLayerHom (shift K (a i)) (shift K (a i)) u hu (a i) =
            (bottomLayerHom (shift K (b j)) (shift K (a i)) eab.toLinearMap heab (a i)).comp
              (bottomLayerHom (shift K (a i)) (shift K (b j)) (fBlk j i) (hfBlk j i) (a i)) :=
          (bottomLayerHom_comp eab.toLinearMap heab (fBlk j i) (hfBlk j i) (a i)).symm
        rw [h1, hbl_ji', LinearMap.comp_zero]
      have hu0 := (shift_equiv_block_bottomLayerHom_zero_iff (ha_pos i) u hu).mp hu_bl0
      change LinearEquiv.funCongrLeft K K (finCongr hab)
        (fBlk j i (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1))
        ⟨a i - 1, by have := ha_pos i; omega⟩ = 0 at hu0
      rwa [funCongrLeft_top (ha_pos i) (hb_pos j) hab] at hu0
    · intro hji
      apply LinearMap.ext
      intro v
      apply eNbl.injective
      simp only [LinearMap.zero_apply, map_zero]
      funext j
      have hv : v = eMbl.symm (∑ i : Fin kM, Pi.single i (eMbl v i)) := by
        rw [← EquivLike.apply_eq_iff_eq eMbl, LinearEquiv.apply_symm_apply]
        funext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Pi.single_eq_of_ne (Ne.symm hli)]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [hv]
      simp only [map_sum, Finset.sum_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change ((LinearMap.proj j).comp
        ((eNbl.toLinearMap.comp (bottomLayerHom DM' DN' f' hf' c)).comp
          (eMbl.symm.toLinearMap.comp
            (LinearMap.single K (fun l : Fin kM ↦ BottomLayer (shift K (a l)) c) i))))
        (eMbl v i) = 0
      rw [hcomp j i]
      by_cases hai : c = a i
      · by_cases hbj : c = b j
        · have hab : a i = b j := hai.symm.trans hbj
          let eab := LinearEquiv.funCongrLeft K K (finCongr hab)
          let u : Module.End K (Fin (a i) → K) := eab.toLinearMap.comp (fBlk j i)
          have heab : ∀ y, eab (shift K (b j) y) = shift K (a i) (eab y) := fun y ↦
            funCongrLeft_shift hab y
          have hu : ∀ x, u (shift K (a i) x) = shift K (a i) (u x) := fun x ↦ by
            change eab (fBlk j i (shift K (a i) x)) = shift K (a i) (eab (fBlk j i x))
            rw [hfBlk j i x, heab]
          have hu0 : u (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1)
              ⟨a i - 1, by have := ha_pos i; omega⟩ = 0 := by
            change LinearEquiv.funCongrLeft K K (finCongr hab)
              (fBlk j i (Pi.single ⟨a i - 1, by have := ha_pos i; omega⟩ 1))
              ⟨a i - 1, by have := ha_pos i; omega⟩ = 0
            rw [funCongrLeft_top (ha_pos i) (hb_pos j) hab]
            exact hji j i hab hai.symm
          have hu_bl0 := (shift_equiv_block_bottomLayerHom_zero_iff (ha_pos i) u hu).mpr hu0
          apply (bottomLayerEquiv (shift K (b j)) (shift K (a i)) eab heab c).injective
          rw [map_zero]
          change ((bottomLayerHom (shift K (b j)) (shift K (a i)) eab.toLinearMap heab c).comp
            (bottomLayerHom (shift K (a i)) (shift K (b j)) (fBlk j i) (hfBlk j i) c))
            (eMbl v i) = 0
          rw [bottomLayerHom_comp]
          have hu_bl0' : bottomLayerHom (shift K (a i)) (shift K (a i)) u hu c = 0 :=
            hai.symm ▸ hu_bl0
          exact LinearMap.congr_fun hu_bl0' _
        · have := bottomLayer_shift_subsingleton_of_ne (K := K) (hb_pos j) hbj
          exact Subsingleton.elim _ _
      · have := bottomLayer_shift_subsingleton_of_ne (K := K) (ha_pos i) hai
        have h0 : eMbl v i = 0 := Subsingleton.elim _ _
        rw [h0, map_zero]
  constructor
  · intro h c hc1 hcp
    exact (hbl_blk c hc1 hcp).mpr fun j i hab hai ↦ h j i hab (hai ▸ hcp)
  · intro h j i hab hale
    exact (hbl_blk (a i) (ha_pos i) hale).mp (h (a i) (ha_pos i) hale) j i hab rfl

end NegligibleIdeal

section PSplittingAndVerPMonoidality

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

omit [Field K] in
private lemma pi_subtype_finCongr_eq {p k : ℕ} {a : Fin k → ℕ}
    (w : ∀ c : Fin p, {i : Fin k // a i = c.1 + 1} → (Fin (c.1 + 1) → K))
    {c c' : Fin p} (hc : c' = c) {i : Fin k} (h1 : a i = c.1 + 1) (h2 : a i = c'.1 + 1)
    (r : Fin (c.1 + 1)) :
    w c' ⟨i, h2⟩ (finCongr h2 (finCongr h1.symm r)) = w c ⟨i, h1⟩ r := by
  subst hc
  congr 1

/-- Canonical identification `V ≃ₗ[K] BottomLayer (id_V ⊗ shift K m) m` for `1 ≤ m`. -/
noncomputable def bottomLayerTensorShiftEquiv (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m : ℕ} (hm : 1 ≤ m) :
    V ≃ₗ[K] BottomLayer (LinearMap.lTensor V (shift K m)) m := by
  let D : Module.End K (V ⊗[K] (Fin m → K)) := LinearMap.lTensor V (shift K m)
  have hDpow : ∀ k : ℕ, D ^ k = LinearMap.lTensor V (shift K m ^ k) := fun k ↦ by
    induction k with
    | zero => ext v w; simp [D]
    | succ k ih =>
      ext v w
      simp [pow_succ, Module.End.mul_apply, ih, D]
  have hmem : ∀ v : V, v ⊗ₜ[K] Pi.single (⟨0, hm⟩ : Fin m) (1 : K) ∈ layerNum D m := by
    intro v
    have h0m := single_zero_mem_layerNum_shift (K := K) hm
    refine ⟨?_, ?_⟩
    · change D (v ⊗ₜ[K] Pi.single ⟨0, hm⟩ 1) = 0
      simp only [D, LinearMap.lTensor_tmul, LinearMap.mem_ker.mp h0m.1, TensorProduct.tmul_zero]
    · obtain ⟨w, hw⟩ := h0m.2
      refine ⟨v ⊗ₜ[K] w, ?_⟩
      rw [hDpow, LinearMap.lTensor_tmul, hw]
  let toFun : V →ₗ[K] BottomLayer D m :=
    { toFun := fun v ↦ Submodule.Quotient.mk ⟨v ⊗ₜ[K] Pi.single ⟨0, hm⟩ 1, hmem v⟩
      map_add' := fun v₁ v₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; simp [TensorProduct.add_tmul]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (TensorProduct.smul_tmul' r v _)) }
  have hden_bot : layerDen D m = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ hmx
    change x ∈ LinearMap.ker D ⊓ LinearMap.range (D ^ m) at hmx
    rw [hDpow, shift_pow_self, LinearMap.lTensor_zero, LinearMap.range_zero, inf_bot_eq,
      Submodule.mem_bot] at hmx
    exact Subtype.ext hmx
  let coord0 : (Fin m → K) →ₗ[K] K := LinearMap.proj ⟨0, hm⟩
  let invMap : (V ⊗[K] (Fin m → K)) →ₗ[K] V :=
    (TensorProduct.rid K V).toLinearMap.comp (LinearMap.lTensor V coord0)
  have hleft : ∀ v : V, invMap (v ⊗ₜ[K] Pi.single ⟨0, hm⟩ 1) = v := fun v ↦ by
    simp [invMap, coord0]
  have hinj : Function.Injective toFun := by
    intro v₁ v₂ hv
    have h0 : toFun (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    change Submodule.Quotient.mk _ = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero, hden_bot, Submodule.mem_bot] at h0
    have hv0 : (v₁ - v₂) ⊗ₜ[K] (Pi.single (⟨0, hm⟩ : Fin m) (1 : K) : Fin m → K) = 0 := by
      simpa using congrArg Subtype.val h0
    have := congrArg invMap hv0
    rw [hleft, map_zero] at this
    exact sub_eq_zero.mp this
  have hfin : finrank K (BottomLayer D m) = finrank K V := by
    have h1 := finrank_bottomLayer_eq_blockCount (1 + D) hm
    have hsub : (1 + D) - 1 = D := by simp
    rw [hsub] at h1
    rw [h1]
    have hconj : 1 + D = TensorProduct.map (1 : Module.End K V) (jordanBlock K m) := by
      ext v w; simp [D, jordanBlock, TensorProduct.tmul_add]
    rw [hconj]
    let bV := Module.finBasis K V
    let eV : (V ⊗[K] (Fin m → K)) ≃ₗ[K] (Fin (finrank K V) → (Fin m → K)) :=
      ((TensorProduct.comm K V _).trans
        (TensorProduct.congr (LinearEquiv.refl K _) bV.equivFun)).trans
        (TensorProduct.piScalarRight K K (Fin m → K) (Fin (finrank K V)))
    have heV : ∀ x, eV (TensorProduct.map (1 : Module.End K V) (jordanBlock K m) x) =
        LinearMap.piMap (fun _ : Fin (finrank K V) ↦ jordanBlock K m) (eV x) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul v w =>
        funext i
        simp [eV, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_smul]
      | add x y hx hy => simp [map_add, hx, hy]
    rw [blockCount_conj' _ _ eV heV m, blockCount_piMap]
    simp [blockCount_jordanBlock K hm m]
  exact LinearEquiv.ofBijective toFun
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).mp hinj⟩

theorem bottomLayerTensorShiftEquiv_apply (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m : ℕ} (hm : 1 ≤ m) (v : V) :
    (bottomLayerTensorShiftEquiv (K := K) V hm v) =
      Submodule.Quotient.mk ⟨v ⊗ₜ[K] Pi.single ⟨0, hm⟩ 1, by
        have h0m := single_zero_mem_layerNum_shift (K := K) hm
        refine ⟨?_, ?_⟩
        · change LinearMap.lTensor V (shift K m) (v ⊗ₜ[K] Pi.single ⟨0, hm⟩ 1) = 0
          simp only [LinearMap.lTensor_tmul, LinearMap.mem_ker.mp h0m.1, TensorProduct.tmul_zero]
        · obtain ⟨w, hw⟩ := h0m.2
          refine ⟨v ⊗ₜ[K] w, ?_⟩
          have hDpow : ∀ k : ℕ, (LinearMap.lTensor V (shift K m)) ^ k =
              LinearMap.lTensor V (shift K m ^ k) := fun k ↦ by
            induction k with
            | zero => ext u z; simp
            | succ k ih => ext u z; simp [pow_succ, Module.End.mul_apply, ih]
          rw [hDpow, LinearMap.lTensor_tmul, hw]⟩ :=
  rfl

theorem bottomLayerTensorShiftEquiv_naturality (V W : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {m : ℕ} (hm : 1 ≤ m) (f : V →ₗ[K] W) :
    ∀ v : V,
      bottomLayerHom (LinearMap.lTensor V (shift K m)) (LinearMap.lTensor W (shift K m))
        (LinearMap.rTensor (Fin m → K) f)
        (fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul u y => simp
          | add x y hx hy => simp [map_add, hx, hy]) m
        (bottomLayerTensorShiftEquiv (K := K) V hm v) =
      bottomLayerTensorShiftEquiv (K := K) W hm (f v) := by
  intro v
  rw [bottomLayerTensorShiftEquiv_apply, bottomLayerTensorShiftEquiv_apply, bottomLayerHom_mkQ]
  rfl

theorem bottomLayerTensorShift_subsingleton_of_ne (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m c : ℕ} (hm : 1 ≤ m) (hcm : c ≠ m) :
    Subsingleton (BottomLayer (LinearMap.lTensor V (shift K m)) c) := by
  let D : Module.End K (V ⊗[K] (Fin m → K)) := LinearMap.lTensor V (shift K m)
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨fun x y ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ x with ⟨u, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨v, rfl⟩
    rw [Submodule.Quotient.eq]
    exact (u - v).2
  · have hfin : finrank K (BottomLayer D c) = 0 := by
      have h1 := finrank_bottomLayer_eq_blockCount (1 + D) (Nat.pos_of_ne_zero hc0)
      have hsub : (1 + D) - 1 = D := by simp
      rw [hsub] at h1
      rw [h1]
      have hconj : 1 + D = TensorProduct.map (1 : Module.End K V) (jordanBlock K m) := by
        ext v w; simp [D, jordanBlock, TensorProduct.tmul_add]
      rw [hconj]
      let bV := Module.finBasis K V
      let eV : (V ⊗[K] (Fin m → K)) ≃ₗ[K] (Fin (finrank K V) → (Fin m → K)) :=
        ((TensorProduct.comm K V _).trans
          (TensorProduct.congr (LinearEquiv.refl K _) bV.equivFun)).trans
          (TensorProduct.piScalarRight K K (Fin m → K) (Fin (finrank K V)))
      have heV : ∀ x, eV (TensorProduct.map (1 : Module.End K V) (jordanBlock K m) x) =
          LinearMap.piMap (fun _ : Fin (finrank K V) ↦ jordanBlock K m) (eV x) := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul v w =>
          funext i
          simp [eV, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
            map_smul]
        | add x y hx hy => simp [map_add, hx, hy]
      rw [blockCount_conj' _ _ eV heV c, blockCount_piMap]
      simp [blockCount_jordanBlock K hm c, hcm]
    exact Module.finrank_zero_iff.mp hfin

/-- The canonical split `P`-model `M^split = ⨁_{c=1}^p F_c(M) ⊗ J_c` for `D^p = 0`. -/
abbrev PSplitSpace (p : ℕ) {M : Type*} [AddCommGroup M] [Module K M]
    (D : Module.End K M) : Type _ :=
  ∀ c : Fin p, BottomLayer D (c.1 + 1) ⊗[K] (Fin (c.1 + 1) → K)

/-- The canonical `P`-nilpotent operator `D^split = ⨁_{c=1}^p (id ⊗ shift K c)` on `M^split`. -/
def pSplitDiff (p : ℕ) (D : Module.End K M) : Module.End K (PSplitSpace p D) :=
  LinearMap.piMap
    (fun c : Fin p ↦ LinearMap.lTensor (BottomLayer D (c.1 + 1)) (shift K (c.1 + 1)))

/-- The canonical split operator `x^split = ⨁_{c=1}^p (F_c(x) ⊗ id)` on `M^split`. -/
def pSplitOp (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) :
    Module.End K (PSplitSpace p D) :=
  LinearMap.piMap
    (fun c : Fin p ↦ LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1)))

theorem pSplitDiff_pow_prime (p : ℕ) (D : Module.End K M) :
    pSplitDiff p D ^ p = 0 := by
  have hpi : ∀ k (v : PSplitSpace p D) (c : Fin p),
      (pSplitDiff p D ^ k) v c =
        (LinearMap.lTensor (BottomLayer D (c.1 + 1)) (shift K (c.1 + 1)) ^ k) (v c) := fun k ↦ by
    induction k with
    | zero => intro v c; simp
    | succ k ih =>
      intro v c
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl
  apply LinearMap.ext; intro v; funext c
  rw [hpi]
  have hlt : ∀ k : ℕ, (LinearMap.lTensor (BottomLayer D (c.1 + 1)) (shift K (c.1 + 1))) ^ k =
      LinearMap.lTensor (BottomLayer D (c.1 + 1)) (shift K (c.1 + 1) ^ k) := fun k ↦ by
    induction k with
    | zero => ext u w; simp
    | succ k ih => ext u w; simp [pow_succ, Module.End.mul_apply, ih]
  rw [hlt]
  have h0 : shift K (c.1 + 1) ^ p = 0 := by
    have hle : c.1 + 1 ≤ p := c.2
    calc shift K (c.1 + 1) ^ p
        = shift K (c.1 + 1) ^ (c.1 + 1 + (p - (c.1 + 1))) := by congr 1; omega
      _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
  rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]
  rfl

theorem commute_pSplitDiff_pSplitOp (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) :
    Commute (pSplitDiff p D) (pSplitOp p D x hDx) := by
  apply LinearMap.ext; intro v; funext c
  change LinearMap.lTensor (BottomLayer D (c.1 + 1)) (shift K (c.1 + 1))
      (LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1)) (v c)) =
    LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1))
      (LinearMap.lTensor (BottomLayer D (c.1 + 1)) (shift K (c.1 + 1)) (v c))
  induction v c using TensorProduct.inductionOn with
  | tmul u w => simp
  | add a b ha hb => simp [map_add, ha, hb]

private noncomputable def pSplitLayerProj (p : ℕ) (V : Fin p → Type _)
    [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] [∀ c, FiniteDimensional K (V c)] (c : Fin p) :
    BottomLayer (LinearMap.piMap fun d : Fin p ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1)))
      (c.1 + 1) ≃ₗ[K] V c :=
  (bottomLayerPiEquiv
    (fun d : Fin p ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1))) (c.1 + 1)).trans
  { toFun := fun w ↦ (bottomLayerTensorShiftEquiv (K := K) (V c) (Nat.succ_pos c.1)).symm (w c)
    invFun := fun v d ↦
      if h : d = c then h ▸ bottomLayerTensorShiftEquiv (K := K) (V c) (Nat.succ_pos c.1) v else 0
    map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp
    left_inv := fun w ↦ by
      funext d
      by_cases h : d = c
      · subst h; simp
      · simp only [h, ↓reduceDIte]
        have hne : c.1 + 1 ≠ d.1 + 1 := fun heq ↦ h (Fin.ext (by omega))
        have := bottomLayerTensorShift_subsingleton_of_ne (K := K) (V d) (Nat.succ_pos d.1) hne
        exact Subsingleton.elim _ _
    right_inv := fun v ↦ by simp }

private lemma pSplitLayerProj_naturality (p : ℕ) (V W : Fin p → Type _)
    [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] [∀ c, FiniteDimensional K (V c)]
    [∀ c, AddCommGroup (W c)] [∀ c, Module K (W c)] [∀ c, FiniteDimensional K (W c)]
    (f : ∀ d : Fin p, V d →ₗ[K] W d) (c : Fin p)
    (hf : ∀ x,
      LinearMap.piMap (fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (f d))
        (LinearMap.piMap (fun d : Fin p ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1))) x) =
      LinearMap.piMap (fun d : Fin p ↦ LinearMap.lTensor (W d) (shift K (d.1 + 1)))
        (LinearMap.piMap (fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (f d)) x))
    (z : BottomLayer (LinearMap.piMap fun d : Fin p ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1)))
      (c.1 + 1)) :
    pSplitLayerProj (K := K) p W c
      (bottomLayerHom _ _
        (LinearMap.piMap fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (f d))
        hf (c.1 + 1) z) =
    f c (pSplitLayerProj (K := K) p V c z) := by
  let eW := bottomLayerTensorShiftEquiv (K := K) (W c) (Nat.succ_pos c.1)
  let eV := bottomLayerTensorShiftEquiv (K := K) (V c) (Nat.succ_pos c.1)
  apply eW.injective
  have hlhs : eW (pSplitLayerProj (K := K) p W c
      (bottomLayerHom _ _
        (LinearMap.piMap fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (f d))
        hf (c.1 + 1) z)) =
      bottomLayerHom (LinearMap.lTensor (V c) (shift K (c.1 + 1)))
        (LinearMap.lTensor (W c) (shift K (c.1 + 1)))
        (LinearMap.rTensor (Fin (c.1 + 1) → K) (f c))
        (fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul u y => simp
          | add x y hx hy => simp [map_add, hx, hy])
        (c.1 + 1)
        (bottomLayerPiEquiv
          (fun d : Fin p ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1))) (c.1 + 1) z c) := by
    have h1 : eW (pSplitLayerProj (K := K) p W c
        (bottomLayerHom _ _
          (LinearMap.piMap fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (f d))
          hf (c.1 + 1) z)) =
        bottomLayerPiEquiv
          (fun d : Fin p ↦ LinearMap.lTensor (W d) (shift K (d.1 + 1))) (c.1 + 1)
          (bottomLayerHom _ _
            (LinearMap.piMap fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (f d))
            hf (c.1 + 1) z) c := by
      simp [pSplitLayerProj, eW]
    rw [h1]
    rcases Quotient.exists_rep z with ⟨u, rfl⟩
    rfl
  have hrhs : bottomLayerPiEquiv
      (fun d : Fin p ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1))) (c.1 + 1) z c =
      eV (pSplitLayerProj (K := K) p V c z) := by
    simp [pSplitLayerProj, eV]
  rw [hlhs, hrhs]
  exact bottomLayerTensorShiftEquiv_naturality (K := K) (V c) (W c) (Nat.succ_pos c.1) (f c) _

/-- **Canonical `P`-splitting equivalence** (shared foundation for `Ver_p` monoidality and
`kgen-phi` Theorem A / Corollary B): for `D^p = 0`, there is a `P`-isomorphism
`φ : M ≃ₗ[K] PSplitSpace p D` whose induced map on EVERY layer `F_1, ..., F_p` intertwines
`φ x φ⁻¹` and `pSplitOp p D x hDx` identically — so `φ.conj x - pSplitOp p D x hDx` kills ALL
layers `F_1, ..., F_p` (in particular lies in `rad(M^split) ⊆ 𝒩(M^split)`). -/
theorem exists_pSplit_equiv (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {D : Module.End K M} (hD : D ^ p = 0) :
    ∃ (φ : M ≃ₗ[K] PSplitSpace p D) (hφ : ∀ v, φ (D v) = pSplitDiff p D (φ v)),
      ∀ (x : Module.End K M) (hDx : Commute D x) (c : ℕ), 1 ≤ c → c ≤ p →
        bottomLayerHom (pSplitDiff p D) (pSplitDiff p D)
          (φ.conj x - pSplitOp p D x hDx)
          (fun w ↦ by
            have hφ_symm : ∀ z, φ.symm (pSplitDiff p D z) = D (φ.symm z) := fun z ↦
              φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
            have hcomm : ∀ z, x (D z) = D (x z) := fun z ↦
              (LinearMap.congr_fun hDx.eq z).symm
            have h1 : (φ.conj x) (pSplitDiff p D w) = pSplitDiff p D ((φ.conj x) w) := by
              simp [LinearEquiv.conj_apply, hφ_symm, hcomm, hφ]
            have h2 : pSplitOp p D x hDx (pSplitDiff p D w) =
                pSplitDiff p D (pSplitOp p D x hDx w) :=
              (LinearMap.congr_fun (commute_pSplitDiff_pSplitOp p D x hDx).eq w).symm
            simp [h1, h2]) c = 0 := by
  have hM_unip : IsUnipotent (1 + D) := ⟨p, by simpa using hD⟩
  obtain ⟨k, a, eJ, ha_pos, heJ, ha_card⟩ := exists_piMap_jordanBlock hM_unip
  have hD' : ((1 + D) - 1) ^ p = 0 := by simpa using hD
  have ha_le : ∀ i, a i ≤ p := fun i ↦ by
    by_contra hgt
    have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hD' (by omega : p < a i)
    rw [ha_card (a i) (ha_pos i)] at h0
    have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦ a j = a i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    omega
  let I : Fin p → Type := fun c ↦ {i : Fin k // a i = c.1 + 1}
  let eRegroup : (∀ i : Fin k, Fin (a i) → K) ≃ₗ[K]
      (∀ c : Fin p, I c → (Fin (c.1 + 1) → K)) :=
    { toFun := fun v c j ↦ LinearEquiv.funCongrLeft K K (finCongr j.2.symm) (v j.1)
      invFun := fun w i ↦
        let c : Fin p := ⟨a i - 1, by have := ha_le i; have := ha_pos i; omega⟩
        let idx : I c := ⟨i, by dsimp [c]; have := ha_pos i; omega⟩
        LinearEquiv.funCongrLeft K K (finCongr idx.2) (w c idx)
      map_add' := fun _ _ ↦ by funext c j; simp [map_add]
      map_smul' := fun _ _ ↦ by funext c j; simp [map_smul]
      left_inv := fun v ↦ by
        funext i r
        simp [finCongr_apply]
      right_inv := fun w ↦ by
        funext c ⟨i, hi⟩ r
        have hc_eq : (⟨a i - 1, by have := ha_le i; have := ha_pos i; omega⟩ : Fin p) = c :=
          Fin.ext (by dsimp; omega)
        exact pi_subtype_finCongr_eq w hc_eq hi (by dsimp; have := ha_pos i; omega) r }
  let eTensor : (∀ c : Fin p, I c → (Fin (c.1 + 1) → K)) ≃ₗ[K]
      (∀ c : Fin p, (I c → K) ⊗[K] (Fin (c.1 + 1) → K)) :=
    LinearEquiv.piCongrRight fun c ↦
      (TensorProduct.piScalarRight K K (Fin (c.1 + 1) → K) (I c)).symm.trans
        (TensorProduct.comm K _ _)
  let e0 : M ≃ₗ[K] (∀ c : Fin p, (I c → K) ⊗[K] (Fin (c.1 + 1) → K)) :=
    eJ.trans (eRegroup.trans eTensor)
  let D0 : Module.End K (∀ c : Fin p, (I c → K) ⊗[K] (Fin (c.1 + 1) → K)) :=
    LinearMap.piMap (fun c : Fin p ↦ LinearMap.lTensor (I c → K) (shift K (c.1 + 1)))
  have heJ_D : ∀ v, eJ (D v) = LinearMap.piMap (fun i ↦ shift K (a i)) (eJ v) := fun v ↦ by
    have h1 := heJ v
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h1
    have hsub : ∀ w : ∀ i : Fin k, Fin (a i) → K,
        LinearMap.piMap (fun i ↦ jordanBlock K (a i)) w =
          w + LinearMap.piMap (fun i ↦ shift K (a i)) w := fun w ↦ by
      funext i; simp [jordanBlock]
    rw [hsub] at h1
    exact add_left_cancel h1
  have heRegroup_D : ∀ v, eRegroup (LinearMap.piMap (fun i ↦ shift K (a i)) v) =
      LinearMap.piMap (fun c : Fin p ↦ LinearMap.piMap (fun _ : I c ↦ shift K (c.1 + 1)))
        (eRegroup v) := fun v ↦ by
    funext c ⟨i, hi⟩
    change LinearEquiv.funCongrLeft K K (finCongr hi.symm) (shift K (a i) (v i)) =
      shift K (c.1 + 1) (LinearEquiv.funCongrLeft K K (finCongr hi.symm) (v i))
    exact funCongrLeft_shift hi.symm (v i)
  have heTensor_D : ∀ v,
      eTensor (LinearMap.piMap
        (fun c : Fin p ↦ LinearMap.piMap (fun _ : I c ↦ shift K (c.1 + 1))) v) =
        D0 (eTensor v) := fun v ↦ by
    funext c
    let eR := (TensorProduct.comm K (I c → K) (Fin (c.1 + 1) → K)).trans
      (TensorProduct.piScalarRight K K (Fin (c.1 + 1) → K) (I c))
    apply eR.injective
    have hcomm : ∀ x : (I c → K) ⊗[K] (Fin (c.1 + 1) → K),
        eR (LinearMap.lTensor (I c → K) (shift K (c.1 + 1)) x) =
          LinearMap.piMap (fun _ : I c ↦ shift K (c.1 + 1)) (eR x) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul f u =>
        funext j
        simp [eR, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_smul]
      | add x y hx hy => simp [map_add, hx, hy]
    change eR (eTensor _ c) = eR (LinearMap.lTensor (I c → K) (shift K (c.1 + 1)) (eTensor v c))
    rw [hcomm]
    have heR_eT : ∀ u : (∀ d : Fin p, I d → (Fin (d.1 + 1) → K)), eR (eTensor u c) = u c :=
      fun u ↦ by simp [eR, eTensor]
    rw [heR_eT, heR_eT]
    rfl
  have he0_D : ∀ v, e0 (D v) = D0 (e0 v) := fun v ↦ by
    simp only [e0, LinearEquiv.trans_apply, heJ_D, heRegroup_D, heTensor_D]
  let η : ∀ c : Fin p, (I c → K) ≃ₗ[K] BottomLayer D (c.1 + 1) :=
    fun c ↦ ((bottomLayerEquiv D D0 e0 he0_D (c.1 + 1)).trans
      (pSplitLayerProj (K := K) p (fun d ↦ I d → K) c)).symm
  let eAdj : (∀ c : Fin p, (I c → K) ⊗[K] (Fin (c.1 + 1) → K)) ≃ₗ[K] PSplitSpace p D :=
    LinearEquiv.piCongrRight fun c ↦
      TensorProduct.congr (η c) (LinearEquiv.refl K (Fin (c.1 + 1) → K))
  let φ : M ≃ₗ[K] PSplitSpace p D := e0.trans eAdj
  have heAdj_eq : eAdj.toLinearMap =
      LinearMap.piMap
        (fun c : Fin p ↦ LinearMap.rTensor (Fin (c.1 + 1) → K) (η c).toLinearMap) := by
    apply LinearMap.ext; intro w; funext c
    change (TensorProduct.congr (η c) (LinearEquiv.refl K (Fin (c.1 + 1) → K))) (w c) =
      LinearMap.rTensor (Fin (c.1 + 1) → K) (η c).toLinearMap (w c)
    induction w c using TensorProduct.inductionOn with
    | tmul u y => simp
    | add x y hx hy => simp [map_add, hx, hy]
  have heAdj_D : ∀ w, eAdj (D0 w) = pSplitDiff p D (eAdj w) := fun w ↦ by
    funext c
    change (TensorProduct.congr (η c) (LinearEquiv.refl K (Fin (c.1 + 1) → K)))
        (LinearMap.lTensor (I c → K) (shift K (c.1 + 1)) (w c)) =
      LinearMap.lTensor (BottomLayer D (c.1 + 1)) (shift K (c.1 + 1))
        ((TensorProduct.congr (η c) (LinearEquiv.refl K (Fin (c.1 + 1) → K))) (w c))
    induction w c using TensorProduct.inductionOn with
    | tmul u y => simp
    | add x y hx hy => simp [map_add, hx, hy]
  have hφ : ∀ v, φ (D v) = pSplitDiff p D (φ v) := fun v ↦ by
    simp only [φ, LinearEquiv.trans_apply, he0_D, heAdj_D]
  refine ⟨φ, hφ, ?_⟩
  intro x hDx c hc1 hcp
  let cf : Fin p := ⟨c - 1, by omega⟩
  have hcf : cf.1 + 1 = c := by dsimp [cf]; omega
  rw [← hcf]
  have hcomm_x : ∀ z, x (D z) = D (x z) := fun z ↦ (LinearMap.congr_fun hDx.eq z).symm
  have hφ_symm : ∀ z, φ.symm (pSplitDiff p D z) = D (φ.symm z) := fun z ↦
    φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  have hconj_D : ∀ w, (φ.conj x) (pSplitDiff p D w) = pSplitDiff p D ((φ.conj x) w) := fun w ↦ by
    simp [LinearEquiv.conj_apply, hφ_symm, hcomm_x, hφ]
  have hsplit_D : ∀ w, pSplitOp p D x hDx (pSplitDiff p D w) =
      pSplitDiff p D (pSplitOp p D x hDx w) := fun w ↦
    (LinearMap.congr_fun (commute_pSplitDiff_pSplitOp p D x hDx).eq w).symm
  have hsub_eq :
      bottomLayerHom (pSplitDiff p D) (pSplitDiff p D) (φ.conj x - pSplitOp p D x hDx)
        (fun w ↦ by simp [hconj_D w, hsplit_D w]) (cf.1 + 1) =
      bottomLayerHom (pSplitDiff p D) (pSplitDiff p D) (φ.conj x) hconj_D (cf.1 + 1) -
      bottomLayerHom (pSplitDiff p D) (pSplitDiff p D)
        (pSplitOp p D x hDx) hsplit_D (cf.1 + 1) := by
    have h1 := bottomLayerHom_add (DM := pSplitDiff p D) (DN := pSplitDiff p D)
      (φ.conj x - pSplitOp p D x hDx) (pSplitOp p D x hDx)
      (fun w ↦ by simp [hconj_D w, hsplit_D w]) hsplit_D (cf.1 + 1)
    have hadd : (φ.conj x - pSplitOp p D x hDx) + pSplitOp p D x hDx = φ.conj x :=
      sub_add_cancel _ _
    simp only [hadd] at h1
    exact eq_sub_of_add_eq h1.symm
  rw [hsub_eq, sub_eq_zero]
  let eCanon : BottomLayer (pSplitDiff p D) (cf.1 + 1) ≃ₗ[K] BottomLayer D (cf.1 + 1) :=
    pSplitLayerProj (K := K) p (fun d ↦ BottomLayer D (d.1 + 1)) cf
  have hcan_φ : ∀ v : BottomLayer D (cf.1 + 1),
      eCanon (bottomLayerEquiv D (pSplitDiff p D) φ hφ (cf.1 + 1) v) = v := by
    intro v
    have hfac : bottomLayerEquiv D (pSplitDiff p D) φ hφ (cf.1 + 1) v =
        bottomLayerHom D0 (pSplitDiff p D)
          (LinearMap.piMap fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (η d).toLinearMap)
          (fun w ↦ by rw [← heAdj_eq]; exact heAdj_D w) (cf.1 + 1)
          (bottomLayerEquiv D D0 e0 he0_D (cf.1 + 1) v) := by
      rcases Submodule.Quotient.mk_surjective _ v with ⟨u, rfl⟩
      rw [bottomLayerEquiv_mkQ, bottomLayerEquiv_mkQ, bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun heAdj_eq (e0 u.1)))
    rw [hfac]
    have hnat := pSplitLayerProj_naturality (K := K) p (fun d ↦ I d → K)
      (fun d ↦ BottomLayer D (d.1 + 1)) (fun d ↦ (η d).toLinearMap) cf
      (fun w ↦ by rw [← heAdj_eq]; exact heAdj_D w)
      (bottomLayerEquiv D D0 e0 he0_D (cf.1 + 1) v)
    exact hnat.trans (by simp [η])
  apply LinearMap.ext
  intro z
  apply eCanon.injective
  have hz_eq : z = bottomLayerEquiv D (pSplitDiff p D) φ hφ (cf.1 + 1) (eCanon z) := by
    set u := (bottomLayerEquiv D (pSplitDiff p D) φ hφ (cf.1 + 1)).symm z
    have h1 : z = bottomLayerEquiv D (pSplitDiff p D) φ hφ (cf.1 + 1) u := by simp [u]
    rw [h1, hcan_φ u]
  have hlhs : eCanon (bottomLayerHom (pSplitDiff p D) (pSplitDiff p D) (φ.conj x) hconj_D
      (cf.1 + 1) z) = bottomLayerMap D x hDx (cf.1 + 1) (eCanon z) := by
    conv_lhs => rw [hz_eq]
    have hnat : bottomLayerHom (pSplitDiff p D) (pSplitDiff p D) (φ.conj x) hconj_D (cf.1 + 1)
        (bottomLayerEquiv D (pSplitDiff p D) φ hφ (cf.1 + 1) (eCanon z)) =
        bottomLayerEquiv D (pSplitDiff p D) φ hφ (cf.1 + 1)
          (bottomLayerMap D x hDx (cf.1 + 1) (eCanon z)) := by
      rcases Submodule.Quotient.mk_surjective _ (eCanon z) with ⟨u, hu⟩
      rw [← hu, bottomLayerEquiv_mkQ, bottomLayerHom_mkQ, bottomLayerMap_mkQ, bottomLayerEquiv_mkQ]
      congr 1; apply Subtype.ext; simp [LinearEquiv.conj_apply]
    rw [hnat, hcan_φ]
  have hrhs : eCanon (bottomLayerHom (pSplitDiff p D) (pSplitDiff p D) (pSplitOp p D x hDx)
      hsplit_D (cf.1 + 1) z) = bottomLayerMap D x hDx (cf.1 + 1) (eCanon z) :=
    pSplitLayerProj_naturality (K := K) p (fun d ↦ BottomLayer D (d.1 + 1))
      (fun d ↦ BottomLayer D (d.1 + 1)) (fun d ↦ bottomLayerMap D x hDx (d.1 + 1)) cf hsplit_D z
  rw [hlhs, hrhs]

private noncomputable def tensorPiEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : ι → Type*) (B : κ → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module K (B j)] :
    (∀ i, A i) ⊗[K] (∀ j, B j) ≃ₗ[K] (∀ pq : ι × κ, A pq.1 ⊗[K] B pq.2) :=
  let toBil : (∀ i, A i) →ₗ[K] (∀ j, B j) →ₗ[K] (∀ pq : ι × κ, A pq.1 ⊗[K] B pq.2) :=
    { toFun := fun f ↦
        { toFun := fun g pq ↦ f pq.1 ⊗ₜ[K] g pq.2
          map_add' := fun _ _ ↦ funext fun _ ↦ TensorProduct.tmul_add _ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ TensorProduct.tmul_smul _ _ _ }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ TensorProduct.add_tmul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ TensorProduct.smul_tmul' _ _ _ }
  let toFun : (∀ i, A i) ⊗[K] (∀ j, B j) →ₗ[K] (∀ pq : ι × κ, A pq.1 ⊗[K] B pq.2) :=
    TensorProduct.lift toBil
  let invFun : (∀ pq : ι × κ, A pq.1 ⊗[K] B pq.2) →ₗ[K] (∀ i, A i) ⊗[K] (∀ j, B j) :=
    ∑ pq : ι × κ,
      (TensorProduct.map (LinearMap.single K A pq.1) (LinearMap.single K B pq.2)).comp
        (LinearMap.proj pq)
  LinearEquiv.ofLinearMap toFun invFun
    (by
      apply LinearMap.ext; intro w; funext pq
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, LinearMap.sum_apply,
        LinearMap.proj_apply, map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single pq]
      · induction w pq using TensorProduct.inductionOn with
        | tmul a b =>
          simp [toFun, toBil]
        | add x y hx hy => simp [map_add, hx, hy]
      · intro r _ hr
        induction w r using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [TensorProduct.map_tmul, LinearMap.single_apply, toFun,
            TensorProduct.lift.tmul, toBil, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases h1 : pq.1 = r.1
          · have h2 : pq.2 ≠ r.2 := fun h2 ↦ hr (Prod.ext h1.symm h2.symm)
            rw [Pi.single_eq_of_ne h2, TensorProduct.tmul_zero]
          · rw [Pi.single_eq_of_ne h1, TensorProduct.zero_tmul]
        | add x y hx hy => simp [map_add, hx, hy]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (by
      apply TensorProduct.ext'; intro f g
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, TensorProduct.lift.tmul, toBil,
        LinearMap.coe_mk, AddHom.coe_mk, invFun, LinearMap.sum_apply, LinearMap.proj_apply,
        TensorProduct.map_tmul, LinearMap.single_apply]
      have hf : f = ∑ i : ι, Pi.single i (f i) := by
        funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hg : g = ∑ j : κ, Pi.single j (g j) := by
        funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [Pi.single_eq_of_ne (Ne.symm hlj)]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_rhs => rw [hf, hg]
      rw [TensorProduct.sum_tmul]
      simp_rw [TensorProduct.tmul_sum]
      exact Fintype.sum_prod_type _)

private lemma blockCount_bottomLayerMap_lTensor_rTensor
    {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (xV : Module.End K V) {DW : Module.End K W} (hDW : IsUnipotent (1 + DW))
    {c : ℕ} (hc : 1 ≤ c) (d : ℕ) :
    blockCount (bottomLayerMap (LinearMap.lTensor V DW) (LinearMap.rTensor W xV)
      (by apply TensorProduct.ext'; intro v w; simp) c) d =
      blockCount (1 + DW) c * blockCount xV d := by
  classical
  obtain ⟨k, m, eW, hm_pos, heW, hm_card⟩ := exists_piMap_jordanBlock hDW
  have heW_D : ∀ w, eW (DW w) = LinearMap.piMap (fun i ↦ shift K (m i)) (eW w) := fun w ↦ by
    have h1 := heW w
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h1
    have hsub : ∀ z : ∀ i : Fin k, Fin (m i) → K,
        LinearMap.piMap (fun i ↦ jordanBlock K (m i)) z =
          z + LinearMap.piMap (fun i ↦ shift K (m i)) z := fun z ↦ by
      funext i; simp [jordanBlock]
    rw [hsub] at h1
    exact add_left_cancel h1
  let e1 : (V ⊗[K] W) ≃ₗ[K] (V ⊗[K] (∀ i : Fin k, Fin (m i) → K)) :=
    TensorProduct.congr (LinearEquiv.refl K V) eW
  let e2 : (V ⊗[K] (∀ i : Fin k, Fin (m i) → K)) ≃ₗ[K]
      (∀ i : Fin k, V ⊗[K] (Fin (m i) → K)) :=
    let eSingle := tensorPiEquiv (K := K) (fun _ : Unit ↦ V) (fun i : Fin k ↦ Fin (m i) → K)
    let eUnit : V ≃ₗ[K] (Unit → V) := (LinearEquiv.funUnique Unit K V).symm
    let eProd : (∀ pq : Unit × Fin k, V ⊗[K] (Fin (m pq.2) → K)) ≃ₗ[K]
        (∀ i : Fin k, V ⊗[K] (Fin (m i) → K)) :=
      LinearEquiv.piCongrLeft K (fun i : Fin k ↦ V ⊗[K] (Fin (m i) → K))
        (Equiv.punitProd (Fin k))
    (TensorProduct.congr eUnit (LinearEquiv.refl K _)).trans (eSingle.trans eProd)
  let e := e1.trans e2
  have he_tmul : ∀ (v : V) (w : W) (i : Fin k), e (v ⊗ₜ[K] w) i = v ⊗ₜ[K] eW w i := fun v w i ↦ by
    change ((tensorPiEquiv (K := K) (fun _ : Unit ↦ V) (fun j : Fin k ↦ Fin (m j) → K))
      ((LinearEquiv.funUnique Unit K V).symm v ⊗ₜ[K] eW w)) ((), i) = v ⊗ₜ[K] eW w i
    rfl
  have he_D : ∀ z, e (LinearMap.lTensor V DW z) =
      LinearMap.piMap (fun i : Fin k ↦ LinearMap.lTensor V (shift K (m i))) (e z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      funext i
      change e (v ⊗ₜ[K] DW w) i = LinearMap.lTensor V (shift K (m i)) (e (v ⊗ₜ[K] w) i)
      rw [he_tmul, he_tmul, heW_D]
      rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have he_x : ∀ z, e (LinearMap.rTensor W xV z) =
      LinearMap.piMap (fun i : Fin k ↦ LinearMap.rTensor (Fin (m i) → K) xV) (e z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      funext i
      change e (xV v ⊗ₜ[K] w) i = LinearMap.rTensor (Fin (m i) → K) xV (e (v ⊗ₜ[K] w) i)
      rw [he_tmul, he_tmul]
      rfl
    | add x y hx hy => simp [map_add, hx, hy]
  rw [blockCount_bottomLayerMap_conj
      (by apply TensorProduct.ext'; intro v w; simp)
      (commute_piMap (fun i ↦ by apply TensorProduct.ext'; intro v w; simp))
      e he_D he_x c d,
    blockCount_bottomLayerMap_piMap
      (fun i ↦ by apply TensorProduct.ext'; intro v w; simp) c d]
  have hterm : ∀ i : Fin k,
      blockCount (bottomLayerMap (LinearMap.lTensor V (shift K (m i)))
        (LinearMap.rTensor (Fin (m i) → K) xV)
        (by apply TensorProduct.ext'; intro v w; simp) c) d =
      if m i = c then blockCount xV d else 0 := by
    intro i
    by_cases hmc : m i = c
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmc h]
      let eB := bottomLayerTensorShiftEquiv (K := K) V (hm_pos i)
      have heB : ∀ v, bottomLayerMap (LinearMap.lTensor V (shift K (m i)))
          (LinearMap.rTensor (Fin (m i) → K) xV)
          (by apply TensorProduct.ext'; intro v w; simp) (m i) (eB v) = eB (xV v) :=
        bottomLayerTensorShiftEquiv_naturality (K := K) V V (hm_pos i) xV
      have hconj := blockCount_conj' xV
        (bottomLayerMap (LinearMap.lTensor V (shift K (m i)))
          (LinearMap.rTensor (Fin (m i) → K) xV)
          (by apply TensorProduct.ext'; intro v w; simp) (m i))
        eB (fun v ↦ (heB v).symm) d
      rw [← hmc, ← hconj]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmc]
      have := bottomLayerTensorShift_subsingleton_of_ne (K := K) V (hm_pos i) (Ne.symm hmc)
      exact blockCount_of_subsingleton _ d
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    hm_card c hc]

private lemma tensorTensorTensorComm_tensorDiff {A B C D : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (DB : Module.End K B) (DD : Module.End K D) (s₁ : A ⊗[K] B) (s₂ : C ⊗[K] D) :
    TensorProduct.tensorTensorTensorComm K A B C D
        ((1 + LinearMap.lTensor A DB) s₁ ⊗ₜ[K] (1 + LinearMap.lTensor C DD) s₂ - s₁ ⊗ₜ[K] s₂) =
      LinearMap.lTensor (A ⊗[K] C) (tensorDiff DB DD)
        (TensorProduct.tensorTensorTensorComm K A B C D (s₁ ⊗ₜ[K] s₂)) := by
  let eT := TensorProduct.tensorTensorTensorComm K A B C D
  let Da := LinearMap.lTensor A DB
  let Db := LinearMap.lTensor C DD
  have hpair : eT.toLinearMap.comp (TensorProduct.map (1 + Da) (1 + Db) - 1) =
      (LinearMap.lTensor (A ⊗[K] C) (tensorDiff DB DD)).comp eT.toLinearMap := by
    apply TensorProduct.ext'; intro x₁ x₂
    have hinner : ((eT.toLinearMap.comp (TensorProduct.map (1 + Da) (1 + Db) - 1)).comp
        (TensorProduct.mk K _ _ x₁)) =
        (((LinearMap.lTensor (A ⊗[K] C) (tensorDiff DB DD)).comp eT.toLinearMap).comp
          (TensorProduct.mk K _ _ x₁)) := by
      apply TensorProduct.ext'; intro u₂ v₂
      have houter : (((eT.toLinearMap.comp (TensorProduct.map (1 + Da) (1 + Db) - 1)).comp
          ((TensorProduct.mk K _ _).flip (u₂ ⊗ₜ[K] v₂))) : _ →ₗ[K] _) =
          (((LinearMap.lTensor (A ⊗[K] C) (tensorDiff DB DD)).comp eT.toLinearMap).comp
            ((TensorProduct.mk K _ _).flip (u₂ ⊗ₜ[K] v₂))) := by
        apply TensorProduct.ext'; intro u₁ v₁
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
          LinearEquiv.coe_coe, LinearMap.sub_apply, Module.End.one_apply,
          TensorProduct.map_tmul, LinearMap.add_apply, Da, Db, LinearMap.lTensor_tmul,
          TensorProduct.add_tmul, TensorProduct.tmul_add, map_sub, map_add, eT,
          TensorProduct.tensorTensorTensorComm_tmul, tensorDiff, TensorProduct.tmul_sub]
      exact LinearMap.congr_fun houter x₁
    exact LinearMap.congr_fun hinner x₂
  have hsub := LinearMap.congr_fun hpair (s₁ ⊗ₜ[K] s₂)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
    Module.End.one_apply, TensorProduct.map_tmul] using hsub

private lemma tensorTensorTensorComm_rTensor {A B C D : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (φ : Module.End K A) (ψ : Module.End K C) (x : A ⊗[K] B) (y : C ⊗[K] D) :
    TensorProduct.tensorTensorTensorComm K A B C D
        (LinearMap.rTensor B φ x ⊗ₜ[K] LinearMap.rTensor D ψ y) =
      LinearMap.rTensor (B ⊗[K] D) (TensorProduct.map φ ψ)
        (TensorProduct.tensorTensorTensorComm K A B C D (x ⊗ₜ[K] y)) := by
  induction x using TensorProduct.inductionOn with
  | tmul u₁ v₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, TensorProduct.tmul_add] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, TensorProduct.add_tmul] at hx₁ hx₂ ⊢
    rw [hx₁, hx₂]

private lemma blockCount_bottomLayerMap_pSplit_block (p : ℕ) [Fact p.Prime] [CharP K p]
    {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (xA : Module.End K A) (xB : Module.End K B) (a b : Fin p) {c : ℕ} (hc1 : 1 ≤ c) (d : ℕ) :
    blockCount (bottomLayerMap
      (tensorDiff (LinearMap.lTensor A (shift K (a.1 + 1)))
        (LinearMap.lTensor B (shift K (b.1 + 1))))
      (TensorProduct.map (LinearMap.rTensor (Fin (a.1 + 1) → K) xA)
        (LinearMap.rTensor (Fin (b.1 + 1) → K) xB))
      (commute_tensorDiff_tensorMap
        (by apply TensorProduct.ext'; intro u v; simp [Module.End.mul_apply])
        (by apply TensorProduct.ext'; intro u v; simp [Module.End.mul_apply])) c) d =
    blockCount (TensorProduct.map (jordanBlock K (a.1 + 1)) (jordanBlock K (b.1 + 1))) c *
      blockCount (TensorProduct.map xA xB) d := by
  let eComm := TensorProduct.tensorTensorTensorComm K A (Fin (a.1 + 1) → K) B (Fin (b.1 + 1) → K)
  let D2 := LinearMap.lTensor (A ⊗[K] B) (tensorDiff (shift K (a.1 + 1)) (shift K (b.1 + 1)))
  let x2 := LinearMap.rTensor ((Fin (a.1 + 1) → K) ⊗[K] (Fin (b.1 + 1) → K))
    (TensorProduct.map xA xB)
  have hcomm2 : Commute D2 x2 := by
    apply TensorProduct.ext'; intro u v
    simp only [Module.End.mul_apply, D2, x2, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  have heD : ∀ z, eComm (tensorDiff (LinearMap.lTensor A (shift K (a.1 + 1)))
      (LinearMap.lTensor B (shift K (b.1 + 1))) z) = D2 (eComm z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      change eComm (((1 + LinearMap.lTensor A (shift K (a.1 + 1))) u) ⊗ₜ[K]
        ((1 + LinearMap.lTensor B (shift K (b.1 + 1))) v) - u ⊗ₜ[K] v) = _
      exact tensorTensorTensorComm_tensorDiff (shift K (a.1 + 1)) (shift K (b.1 + 1)) u v
    | add x y hx hy => simp [map_add, hx, hy]
  have heX : ∀ z, eComm (TensorProduct.map (LinearMap.rTensor (Fin (a.1 + 1) → K) xA)
      (LinearMap.rTensor (Fin (b.1 + 1) → K) xB) z) = x2 (eComm z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      change eComm (LinearMap.rTensor (Fin (a.1 + 1) → K) xA u ⊗ₜ[K]
        LinearMap.rTensor (Fin (b.1 + 1) → K) xB v) = _
      exact tensorTensorTensorComm_rTensor xA xB u v
    | add x y hx hy => simp [map_add, hx, hy]
  rw [blockCount_bottomLayerMap_conj _ hcomm2 eComm heD heX c d]
  have hunip : IsUnipotent (1 + tensorDiff (shift K (a.1 + 1)) (shift K (b.1 + 1))) := by
    refine ⟨p, ?_⟩
    have hsub : (1 + tensorDiff (shift K (a.1 + 1)) (shift K (b.1 + 1))) - 1 =
        tensorDiff (shift K (a.1 + 1)) (shift K (b.1 + 1)) := by simp
    rw [hsub]
    have ha_pow : shift K (a.1 + 1) ^ p = 0 := by
      calc shift K (a.1 + 1) ^ p = shift K (a.1 + 1) ^ (a.1 + 1 + (p - (a.1 + 1))) := by
            congr 1; omega
        _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
    have hb_pow : shift K (b.1 + 1) ^ p = 0 := by
      calc shift K (b.1 + 1) ^ p = shift K (b.1 + 1) ^ (b.1 + 1 + (p - (b.1 + 1))) := by
            congr 1; omega
        _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
    exact tensorDiff_pow_prime p ha_pow hb_pow
  have h1 := blockCount_bottomLayerMap_lTensor_rTensor (TensorProduct.map xA xB) hunip hc1 d
  have hjb : 1 + tensorDiff (shift K (a.1 + 1)) (shift K (b.1 + 1)) =
      TensorProduct.map (jordanBlock K (a.1 + 1)) (jordanBlock K (b.1 + 1)) := by
    rw [one_add_tensorDiff]; simp only [jordanBlock]
  rw [hjb] at h1
  exact h1

private lemma blockCount_bottomLayerMap_pSplit_sum (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (c d : ℕ) :
    blockCount (bottomLayerMap
      (tensorDiff (pSplitDiff p DM) (pSplitDiff p DN))
      (TensorProduct.map (pSplitOp p DM xM hM) (pSplitOp p DN xN hN))
      (commute_tensorDiff_tensorMap (commute_pSplitDiff_pSplitOp p DM xM hM)
        (commute_pSplitDiff_pSplitOp p DN xN hN)) c) d =
    ∑ ab : Fin p × Fin p,
      blockCount (bottomLayerMap
        (tensorDiff (LinearMap.lTensor (BottomLayer DM (ab.1.1 + 1)) (shift K (ab.1.1 + 1)))
          (LinearMap.lTensor (BottomLayer DN (ab.2.1 + 1)) (shift K (ab.2.1 + 1))))
        (TensorProduct.map
          (LinearMap.rTensor (Fin (ab.1.1 + 1) → K) (bottomLayerMap DM xM hM (ab.1.1 + 1)))
          (LinearMap.rTensor (Fin (ab.2.1 + 1) → K) (bottomLayerMap DN xN hN (ab.2.1 + 1))))
        (commute_tensorDiff_tensorMap
          (by apply TensorProduct.ext'; intro u v; simp [Module.End.mul_apply])
          (by apply TensorProduct.ext'; intro u v; simp [Module.End.mul_apply])) c) d := by
  let DM0 := pSplitDiff p DM
  let DN0 := pSplitDiff p DN
  let xM0 := pSplitOp p DM xM hM
  let xN0 := pSplitOp p DN xN hN
  have hM0 : Commute DM0 xM0 := commute_pSplitDiff_pSplitOp p DM xM hM
  have hN0 : Commute DN0 xN0 := commute_pSplitDiff_pSplitOp p DN xN hN
  let ePi := tensorPiEquiv (K := K)
      (fun a : Fin p ↦ BottomLayer DM (a.1 + 1) ⊗[K] (Fin (a.1 + 1) → K))
      (fun b : Fin p ↦ BottomLayer DN (b.1 + 1) ⊗[K] (Fin (b.1 + 1) → K))
  let DBlock : ∀ ab : Fin p × Fin p,
      Module.End K ((BottomLayer DM (ab.1.1 + 1) ⊗[K] (Fin (ab.1.1 + 1) → K)) ⊗[K]
        (BottomLayer DN (ab.2.1 + 1) ⊗[K] (Fin (ab.2.1 + 1) → K))) :=
    fun ab ↦ tensorDiff (LinearMap.lTensor (BottomLayer DM (ab.1.1 + 1)) (shift K (ab.1.1 + 1)))
      (LinearMap.lTensor (BottomLayer DN (ab.2.1 + 1)) (shift K (ab.2.1 + 1)))
  let xBlock : ∀ ab : Fin p × Fin p,
      Module.End K ((BottomLayer DM (ab.1.1 + 1) ⊗[K] (Fin (ab.1.1 + 1) → K)) ⊗[K]
        (BottomLayer DN (ab.2.1 + 1) ⊗[K] (Fin (ab.2.1 + 1) → K))) :=
    fun ab ↦ TensorProduct.map
      (LinearMap.rTensor (Fin (ab.1.1 + 1) → K) (bottomLayerMap DM xM hM (ab.1.1 + 1)))
      (LinearMap.rTensor (Fin (ab.2.1 + 1) → K) (bottomLayerMap DN xN hN (ab.2.1 + 1)))
  have hePi_D : ∀ z, ePi (tensorDiff DM0 DN0 z) = LinearMap.piMap DBlock (ePi z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul f g => funext ⟨a, b⟩; rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have hePi_x : ∀ z, ePi (TensorProduct.map xM0 xN0 z) =
      LinearMap.piMap xBlock (ePi z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul f g => funext ⟨a, b⟩; rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have hcomm_blk : ∀ ab : Fin p × Fin p, Commute (DBlock ab) (xBlock ab) := fun ab ↦
    commute_tensorDiff_tensorMap
      (by apply TensorProduct.ext'; intro u v; simp [Module.End.mul_apply])
      (by apply TensorProduct.ext'; intro u v; simp [Module.End.mul_apply])
  rw [blockCount_bottomLayerMap_conj
      (commute_tensorDiff_tensorMap hM0 hN0) (commute_piMap hcomm_blk)
      ePi hePi_D hePi_x c d,
    blockCount_bottomLayerMap_piMap hcomm_blk c d]

private lemma blockCount_bottomLayerMap_pSplit_tensor (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap
      (tensorDiff (pSplitDiff p DM) (pSplitDiff p DN))
      (TensorProduct.map (pSplitOp p DM xM hM) (pSplitOp p DN xN hN))
      (commute_tensorDiff_tensorMap (commute_pSplitDiff_pSplitOp p DM xM hM)
        (commute_pSplitDiff_pSplitOp p DN xN hN)) c) d =
    ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1),
      blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c *
      blockCount (TensorProduct.map (bottomLayerMap DM xM hM a) (bottomLayerMap DN xN hN b)) d := by
  have hp : p.Prime := Fact.out
  rw [blockCount_bottomLayerMap_pSplit_sum p hM hN c d]
  have hblk_val : ∀ ab : Fin p × Fin p,
      blockCount (bottomLayerMap
        (tensorDiff (LinearMap.lTensor (BottomLayer DM (ab.1.1 + 1)) (shift K (ab.1.1 + 1)))
          (LinearMap.lTensor (BottomLayer DN (ab.2.1 + 1)) (shift K (ab.2.1 + 1))))
        (TensorProduct.map
          (LinearMap.rTensor (Fin (ab.1.1 + 1) → K) (bottomLayerMap DM xM hM (ab.1.1 + 1)))
          (LinearMap.rTensor (Fin (ab.2.1 + 1) → K) (bottomLayerMap DN xN hN (ab.2.1 + 1))))
        (commute_tensorDiff_tensorMap
          (by apply TensorProduct.ext'; intro u v; simp [Module.End.mul_apply])
          (by apply TensorProduct.ext'; intro u v; simp [Module.End.mul_apply])) c) d =
      blockCount (TensorProduct.map (jordanBlock K (ab.1.1 + 1)) (jordanBlock K (ab.2.1 + 1))) c *
      blockCount (TensorProduct.map (bottomLayerMap DM xM hM (ab.1.1 + 1))
        (bottomLayerMap DN xN hN (ab.2.1 + 1))) d := fun ⟨a, b⟩ ↦
    blockCount_bottomLayerMap_pSplit_block p
      (bottomLayerMap DM xM hM (a.1 + 1)) (bottomLayerMap DN xN hN (b.1 + 1)) a b hc1 d
  simp_rw [hblk_val]
  rw [Fintype.sum_prod_type]
  have hsum_fin : ∀ (g : ℕ → ℕ),
      (∑ a : Fin p, g (a.1 + 1)) = (∑ a ∈ Finset.Icc 1 (p - 1), g a) + g p := by
    intro g
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1)) p]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    conv_lhs => rw [hp1]
    rw [Finset.sum_range_succ, Nat.sub_add_cancel hp.one_le]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hzero_p_right : ∀ a, 1 ≤ a →
      blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K p)) c = 0 := by
    intro a ha
    have hc_ndvd : ¬ p ∣ c := fun h ↦ by
      have := Nat.le_of_dvd hc1 h; omega
    exact (blockCount_tensor_jordanBlock_prime p (isUnipotent_jordanBlock K a)).1 c hc_ndvd
  have hzero_p_left : ∀ b, 1 ≤ b →
      blockCount (TensorProduct.map (jordanBlock K p) (jordanBlock K b)) c = 0 := by
    intro b hb
    rw [blockCount_tensor_comm]
    exact hzero_p_right b hb
  rw [hsum_fin (fun a ↦ ∑ b : Fin p,
      blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K (b.1 + 1))) c *
      blockCount (TensorProduct.map (bottomLayerMap DM xM hM a)
        (bottomLayerMap DN xN hN (b.1 + 1))) d)]
  have hlast_a : ∑ b : Fin p,
      blockCount (TensorProduct.map (jordanBlock K p) (jordanBlock K (b.1 + 1))) c *
      blockCount (TensorProduct.map (bottomLayerMap DM xM hM p)
        (bottomLayerMap DN xN hN (b.1 + 1))) d = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [hzero_p_left (b.1 + 1) (Nat.succ_pos b.1), zero_mul]
  rw [hlast_a, add_zero]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Icc] at ha
  rw [hsum_fin (fun b ↦
      blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c *
      blockCount (TensorProduct.map (bottomLayerMap DM xM hM a) (bottomLayerMap DN xN hN b)) d),
    hzero_p_right a ha.1, zero_mul, add_zero]

/-- **Monoidality of Bottom-Layer Functors (`Ver_p` Tensor Law)**
(`results/half-spin-oddp-n1-contra-r2.md` Prop. 2.1, `632c10a`;
`results/half-spin-oddp-kgen-phi-extend.md` Lemma 4.1, `25a6757`):
over ANY field `K` of prime characteristic `p`, for commuting pairs `(DM, xM)` and `(DN, xN)` with
`DM ^ p = 0` and `DN ^ p = 0`, the non-free bottom layers `F_c(M ⊗ N)` (`1 ≤ c ≤ p - 1`) satisfy
`blockCount (F_c(xM ⊗ xN)) d = ∑_{a,b=1}^{p-1} blockCount (J_a ⊗ J_b) c *
blockCount (F_a(xM) ⊗ F_b(xN)) d`. -/
theorem blockCount_bottomLayerMap_tensor (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap (tensorDiff DM DN) (TensorProduct.map xM xN)
      (commute_tensorDiff_tensorMap hM hN) c) d =
    ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1),
      blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c *
      blockCount (TensorProduct.map (bottomLayerMap DM xM hM a) (bottomLayerMap DN xN hN b)) d := by
  obtain ⟨φM, hφM, hMsplit⟩ := exists_pSplit_equiv p hDM
  obtain ⟨φN, hφN, hNsplit⟩ := exists_pSplit_equiv p hDN
  let DM0 := pSplitDiff p DM
  let DN0 := pSplitDiff p DN
  let xM' := φM.conj xM
  let xN' := φN.conj xN
  let xM0 := pSplitOp p DM xM hM
  let xN0 := pSplitOp p DN xN hN
  have hDM0 : DM0 ^ p = 0 := pSplitDiff_pow_prime p DM
  have hDN0 : DN0 ^ p = 0 := pSplitDiff_pow_prime p DN
  have hφM_symm : ∀ z, φM.symm (DM0 z) = DM (φM.symm z) := fun z ↦
    φM.injective (by rw [φM.apply_symm_apply, hφM, φM.apply_symm_apply])
  have hφN_symm : ∀ z, φN.symm (DN0 z) = DN (φN.symm z) := fun z ↦
    φN.injective (by rw [φN.apply_symm_apply, hφN, φN.apply_symm_apply])
  have hM' : Commute DM0 xM' := by
    apply LinearMap.ext; intro z
    have hcM := LinearMap.congr_fun hM.eq (φM.symm z)
    simp only [Module.End.mul_apply, xM', LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at hcM ⊢
    rw [hφM_symm, ← hcM, hφM]
  have hN' : Commute DN0 xN' := by
    apply LinearMap.ext; intro z
    have hcN := LinearMap.congr_fun hN.eq (φN.symm z)
    simp only [Module.End.mul_apply, xN', LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at hcN ⊢
    rw [hφN_symm, ← hcN, hφN]
  have hM0 : Commute DM0 xM0 := commute_pSplitDiff_pSplitOp p DM xM hM
  have hN0 : Commute DN0 xN0 := commute_pSplitDiff_pSplitOp p DN xN hN
  let φMN := TensorProduct.congr φM φN
  have hφMN_D : ∀ z, φMN (tensorDiff DM DN z) = tensorDiff DM0 DN0 (φMN z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [φMN, tensorDiff, LinearMap.sub_apply, Module.End.one_apply,
        TensorProduct.map_tmul, LinearMap.add_apply, map_sub, TensorProduct.congr_tmul,
        map_add, hφM, hφN]
      rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have hφMN_x : ∀ z, φMN (TensorProduct.map xM xN z) =
      TensorProduct.map xM' xN' (φMN z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n => simp [φMN, xM', xN', LinearEquiv.conj_apply]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [blockCount_bottomLayerMap_conj
    (commute_tensorDiff_tensorMap hM hN) (commute_tensorDiff_tensorMap hM' hN')
    φMN hφMN_D hφMN_x c d]
  have hdiff_neg : IsNegligible (tensorDiff DM0 DN0) (tensorDiff DM0 DN0)
      (TensorProduct.map xM' xN' - TensorProduct.map xM0 xN0) := by
    have hMneg : IsNegligible DM0 DM0 (xM' - xM0) :=
      (isNegligible_iff_bottomLayerHom_zero p hDM0 hDM0 (fun w ↦ by
        have h1 : xM' (DM0 w) = DM0 (xM' w) := (LinearMap.congr_fun hM'.eq w).symm
        have h2 : xM0 (DM0 w) = DM0 (xM0 w) := (LinearMap.congr_fun hM0.eq w).symm
        simp only [LinearMap.sub_apply, map_sub, h1, h2])).mpr fun r hr1 hrp ↦
          hMsplit xM hM r hr1 (by omega)
    have hNneg : IsNegligible DN0 DN0 (xN' - xN0) :=
      (isNegligible_iff_bottomLayerHom_zero p hDN0 hDN0 (fun w ↦ by
        have h1 : xN' (DN0 w) = DN0 (xN' w) := (LinearMap.congr_fun hN'.eq w).symm
        have h2 : xN0 (DN0 w) = DN0 (xN0 w) := (LinearMap.congr_fun hN0.eq w).symm
        simp only [LinearMap.sub_apply, map_sub, h1, h2])).mpr fun r hr1 hrp ↦
          hNsplit xN hN r hr1 (by omega)
    have hdecomp : TensorProduct.map xM' xN' - TensorProduct.map xM0 xN0 =
        (LinearMap.rTensor (PSplitSpace p DN) (xM' - xM0)).comp
          (LinearMap.lTensor (PSplitSpace p DM) xN') +
        (LinearMap.rTensor (PSplitSpace p DN) xM0).comp
          (LinearMap.lTensor (PSplitSpace p DM) (xN' - xN0)) := by
      apply TensorProduct.ext'; intro u v
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub]
      abel
    rw [hdecomp]
    refine isNegligible_add ?_ ?_
    · exact isNegligible_comp_right (isNegligible_tensor_right p hDN0 hMneg) (fun z ↦ by
        have h2 := LinearMap.congr_fun
          (commute_tensorDiff_tensorMap (Commute.one_right DM0) hN').eq z
        have hl : LinearMap.lTensor (PSplitSpace p DM) xN' = TensorProduct.map 1 xN' := by
          apply TensorProduct.ext'; intro u v; simp
        rw [hl]; exact h2.symm)
    · exact isNegligible_comp_left (isNegligible_tensor_left p hDM0 hNneg) (fun z ↦ by
        have h2 := LinearMap.congr_fun
          (commute_tensorDiff_tensorMap hM0 (Commute.one_right DN0)).eq z
        have hr : LinearMap.rTensor (PSplitSpace p DN) xM0 = TensorProduct.map xM0 1 := by
          apply TensorProduct.ext'; intro u v; simp
        rw [hr]; exact h2.symm)
  have hbl_eq : bottomLayerMap (tensorDiff DM0 DN0) (TensorProduct.map xM' xN')
      (commute_tensorDiff_tensorMap hM' hN') c =
      bottomLayerMap (tensorDiff DM0 DN0) (TensorProduct.map xM0 xN0)
        (commute_tensorDiff_tensorMap hM0 hN0) c := by
    have hDpow : tensorDiff DM0 DN0 ^ p = 0 := tensorDiff_pow_prime p hDM0 hDN0
    have h0 := (isNegligible_iff_bottomLayerHom_zero p hDpow hDpow hdiff_neg.1).mp
      hdiff_neg c hc1 hcp
    have hadd := bottomLayerHom_add (DM := tensorDiff DM0 DN0) (DN := tensorDiff DM0 DN0)
      (TensorProduct.map xM' xN' - TensorProduct.map xM0 xN0) (TensorProduct.map xM0 xN0)
      hdiff_neg.1 (fun w ↦ (LinearMap.congr_fun (commute_tensorDiff_tensorMap hM0 hN0).eq w).symm) c
    rw [h0, zero_add] at hadd
    have hsum : (TensorProduct.map xM' xN' - TensorProduct.map xM0 xN0) +
        TensorProduct.map xM0 xN0 = TensorProduct.map xM' xN' :=
      LinearMap.ext fun z ↦ sub_add_cancel _ _
    simp only [hsum] at hadd
    rw [← bottomLayerHom_eq_bottomLayerMap, ← bottomLayerHom_eq_bottomLayerMap]
    exact hadd
  rw [hbl_eq]
  exact blockCount_bottomLayerMap_pSplit_tensor p hM hN hc1 hcp d

end PSplittingAndVerPMonoidality

section UnconditionalPropertyAAndSdim

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

private lemma isUnipotent_prodMap_aux {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g) : IsUnipotent (LinearMap.prodMap f g) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨max m n, ?_⟩
  have hpow : ∀ (k : ℕ) (q : M × N), ((LinearMap.prodMap f g - 1) ^ k) q =
      (((f - 1) ^ k) q.1, ((g - 1) ^ k) q.2) := fun k ↦ by
    induction k with
    | zero => intro q; rfl
    | succ k ih =>
      intro q
      change ((LinearMap.prodMap f g - 1) ^ k) ((LinearMap.prodMap f g - 1) q) = _
      rw [ih]
      rfl
  apply LinearMap.ext; intro q
  rw [hpow]
  have hm' : (f - 1) ^ max m n = 0 := by
    calc (f - 1) ^ max m n = (f - 1) ^ (m + (max m n - m)) := by congr 1; omega
      _ = 0 := by rw [pow_add, hm, zero_mul]
  have hn' : (g - 1) ^ max m n = 0 := by
    calc (g - 1) ^ max m n = (g - 1) ^ (n + (max m n - n)) := by congr 1; omega
      _ = 0 := by rw [pow_add, hn, zero_mul]
  simp [hm', hn']

private lemma isUnipotent_piMap_aux {ι : Type*} [Finite ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (f : ∀ i, Module.End K (Q i)) (hf : ∀ i, IsUnipotent (f i)) :
    IsUnipotent (LinearMap.piMap f) := by
  have : Fintype ι := Fintype.ofFinite ι
  choose n hn using hf
  refine ⟨Finset.univ.sup n, ?_⟩
  have hpow : ∀ (k : ℕ) (v : ∀ i, Q i) i, ((LinearMap.piMap f - 1) ^ k) v i =
      ((f i - 1) ^ k) (v i) := fun k ↦ by
    induction k with
    | zero => intro v i; rfl
    | succ k ih =>
      intro v i
      change ((LinearMap.piMap f - 1) ^ k) ((LinearMap.piMap f - 1) v) i = _
      rw [ih]
      rfl
  apply LinearMap.ext; intro v; funext i
  rw [hpow]
  have hle : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  have h0 : (f i - 1) ^ Finset.univ.sup n = 0 := by
    calc (f i - 1) ^ Finset.univ.sup n = (f i - 1) ^ (n i + (Finset.univ.sup n - n i)) := by
          congr 1; omega
      _ = 0 := by rw [pow_add, hn i, zero_mul]
  simp [h0]

private lemma bottomLayerMap_congr_diff [FiniteDimensional K M]
    {D₁ D₂ x : Module.End K M} (h : D₁ = D₂)
    (h₁ : Commute D₁ x) (h₂ : Commute D₂ x) (c d : ℕ) :
    blockCount (bottomLayerMap D₁ x h₁ c) d = blockCount (bottomLayerMap D₂ x h₂ c) d := by
  subst h; rfl

private lemma blockCount_tensor_jordanBlock_one_right [FiniteDimensional K M]
    (f : Module.End K M) (d : ℕ) :
    blockCount (TensorProduct.map f (jordanBlock K 1)) d = blockCount f d := by
  let e : (M ⊗[K] (Fin 1 → K)) ≃ₗ[K] M :=
    (TensorProduct.congr (LinearEquiv.refl K M) (LinearEquiv.funUnique (Fin 1) K K)).trans
      (TensorProduct.rid K M)
  exact blockCount_conj' _ _ e (fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m v =>
      have hv : jordanBlock K 1 v = v := by funext i; fin_cases i; simp [jordanBlock, shift]
      simp [e, hv]
    | add x y hx hy => simp [map_add, hx, hy]) d

private lemma blockCount_tensor_jordanBlock_one_left [FiniteDimensional K N]
    (g : Module.End K N) (d : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K 1) g) d = blockCount g d := by
  rw [blockCount_tensor_comm, blockCount_tensor_jordanBlock_one_right]

private lemma pow_sub_one_eq_zero_of_le (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : Type*} [AddCommGroup A] [Module K A] (f : Module.End K A) {a b : ℕ}
    (hab : a ≤ b) (hfa : f ^ (p ^ a) = 1) : (f - 1) ^ (p ^ b) = 0 := by
  rw [sub_one_pow_prime_pow p f b]
  obtain ⟨m, hm⟩ := pow_dvd_pow p hab
  rw [hm, pow_mul, hfa, one_pow, sub_self]

/-- Each bottom layer `F_c(u)` relative to `u^{p^i} - 1` is killed by `(F_c(u) - 1)^{p^i}`. -/
theorem bottomLayerMap_sub_one_pow_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] (i c : ℕ) (u : Module.End K M) :
    (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c - 1) ^ (p ^ i) = 0 := by
  let s := p ^ i
  have hpow : ∀ k (x : layerNum (u ^ s - 1) c),
      (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) c ^ k)
        (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(u ^ k) x.1,
        mapsTo_ker_inf_range_pow_hom (u ^ k)
          (fun y ↦ (LinearMap.congr_fun ((commute_pow_sub_one u s).pow_right k).eq y).symm)
          (c - 1) (Submodule.mem_map_of_mem x.2)⟩ := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ih, bottomLayerMap_mkQ]
      congr 1; apply Subtype.ext
      change u ((u ^ k) x.1) = (u ^ (k + 1)) x.1
      rw [pow_succ', Module.End.mul_apply]
  have h1 : bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) c ^ s = 1 := by
    apply LinearMap.ext; intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    rw [hpow s x, Module.End.one_apply]
    have hx : (u ^ s) x.1 = x.1 := by
      have hker := LinearMap.mem_ker.mp x.2.1
      change (u ^ s) x.1 - x.1 = 0 at hker
      exact sub_eq_zero.mp hker
    exact congrArg Submodule.Quotient.mk (Subtype.ext hx)
  rw [sub_one_pow_prime_pow p _ i, h1, sub_self]

/-- For `1 ≤ m ≤ p`, `blockCount (J_2 ⊗ J_m) c` in characteristic `p`: `J_2` at `m = 1`,
`J_{m+1} ⊕ J_{m-1}` for `2 ≤ m ≤ p - 1`, and `2 · J_p` at `m = p`. -/
theorem blockCount_tensor_jordanBlock_two_le_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p) (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K m)) c =
      if m = p then (if c = p then 2 else 0)
      else (if c = m + 1 then 1 else 0) + (if m ≥ 2 ∧ c = m - 1 then 1 else 0) := by
  have hp : p.Prime := Fact.out
  by_cases hmp_eq : m = p
  · subst m
    simp only [↓reduceIte]
    have h2 : jordanBlock K 2 ^ p = 1 := by
      simpa only [pow_one] using
        jordanBlock_pow_prime_pow (K := K) p (show 2 ≤ p ^ 1 by rw [pow_one]; exact hp.two_le)
    rw [blockCount_tensor_comm]
    have h1 := blockCount_conj'
      (TensorProduct.map (jordanBlock K (p ^ 1)) (jordanBlock K 2))
      (TensorProduct.map (cycOp K (p ^ 1)) (jordanBlock K 2))
      (TensorProduct.congr (cycOpEquiv K p 1) (LinearEquiv.refl K (Fin 2 → K)))
      (fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul u v =>
          simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
            cycOpEquiv_map]
        | add x y hx hy => simp [map_add, hx, hy]) c
    have hpow1 : p ^ 1 = p := pow_one p
    have h1' : blockCount (TensorProduct.map (jordanBlock K p) (jordanBlock K 2)) c =
        blockCount (TensorProduct.map (cycOp K (p ^ 1)) (jordanBlock K 2)) c := by
      conv_lhs => rw [← hpow1]
      exact h1
    rw [h1', blockCount_tensor_cycOp_free p 1 (jordanBlock K 2) (by simpa using h2) c]
    simp
  · simp only [hmp_eq, ↓reduceIte]
    by_cases hm2 : 2 ≤ m
    · have hndvd : ¬ p ∣ m := fun h ↦ by have := Nat.le_of_dvd hm1 h; omega
      rw [blockCount_tensor_jordanBlock_two p hm2 hndvd c]
      simp [hm2]
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      rw [blockCount_tensor_jordanBlock_one_right, blockCount_jordanBlock K (by decide : 0 < 2) c]
      simp

private lemma tensor_assoc_blockCount {A B C : Type*}
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (f : Module.End K A) (g : Module.End K B) (h : Module.End K C) (c : ℕ) :
    blockCount (TensorProduct.map f (TensorProduct.map g h)) c =
      blockCount (TensorProduct.map (TensorProduct.map f g) h) c := by
  exact blockCount_conj' _ _ (TensorProduct.assoc K A B C).symm (fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a bc =>
      induction bc using TensorProduct.inductionOn with
      | tmul b c => simp
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
        rw [hx, hy]
    | add x y hx hy => simp [map_add, hx, hy]) c

private lemma jordanBlock_tensor_pow_prime_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    {a b : ℕ} (ha : a ≤ p) (hb : b ≤ p) :
    (TensorProduct.map (jordanBlock K a) (jordanBlock K b) - 1) ^ p = 0 := by
  have h1 : jordanBlock K a ^ p = 1 := by
    simpa only [pow_one] using
      jordanBlock_pow_prime_pow (K := K) p (show a ≤ p ^ 1 by rwa [pow_one])
  have h2 : jordanBlock K b ^ p = 1 := by
    simpa only [pow_one] using
      jordanBlock_pow_prime_pow (K := K) p (show b ≤ p ^ 1 by rwa [pow_one])
  have hpow : TensorProduct.map (jordanBlock K a) (jordanBlock K b) ^ p = 1 := by
    rw [tensorMap_pow, h1, h2]
    apply TensorProduct.ext'; intro x y; simp
  have hsub := sub_one_pow_prime_pow p (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) 1
  simp only [pow_one] at hsub
  rw [hsub, hpow, sub_self]

/-- Base case (`C_p`) of Property `(A)`: for prime `p` and `1 ≤ a, b ≤ p`,
`HasParity p (J_a ⊗ J_b) (a + b - 1)`. -/
theorem hasParity_tensor_jordanBlock_cp (p : ℕ) [Fact p.Prime] [CharP K p]
    {a b : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p) (hb1 : 1 ≤ b) (hbp : b ≤ p) :
    HasParity p (TensorProduct.map (jordanBlock K a) (jordanBlock K b))
      ((a + b - 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha0 : a = 0
    · subst ha0
      intro c _ hne
      rw [blockCount_tensor_jordanBlock_one_left, blockCount_jordanBlock K hb1 c] at hne
      have hcb : c = b := by by_contra h; exact hne (by simp [h])
      subst hcb; simp
    · by_cases ha1' : a = 1
      · subst ha1'
        intro c hc_ndvd hne
        rw [blockCount_tensor_jordanBlock_two_le_prime p hb1 hbp c] at hne
        by_cases hbp_eq : b = p
        · subst b
          simp only [↓reduceIte] at hne
          have hcp : c = p := by by_contra h; exact hne (by simp [h])
          exact absurd (hcp ▸ dvd_refl p) hc_ndvd
        · simp only [hbp_eq, ↓reduceIte] at hne
          by_cases h1 : c = b + 1
          · rw [h1]; congr 1; omega
          · simp only [h1, ↓reduceIte, zero_add] at hne
            have h2 : b ≥ 2 ∧ c = b - 1 := by by_contra h; exact hne (by simp [h])
            rw [h2.2, show 2 + b - 1 = (b - 1) + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
            have h2z : (2 : ZMod 2) = 0 := by decide
            rw [h2z, add_zero]
      · by_cases hap_eq : a + 1 = p
        · intro c hc_ndvd hne
          rw [hap_eq, blockCount_tensor_comm] at hne
          exact absurd ((blockCount_tensor_jordanBlock_prime p
            (isUnipotent_jordanBlock K b)).1 c hc_ndvd) hne
        · have ha_ge2 : 2 ≤ a := by omega
          have ha_lt_p : a < p := by omega
          have ha_ndvd : ¬ p ∣ a := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
          intro c hc_ndvd hne
          have hcongr_2a : ∀ d,
              blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K a)) d =
              blockCount (LinearMap.prodMap (jordanBlock K (a + 1)) (jordanBlock K (a - 1))) d := by
            intro d
            rw [blockCount_tensor_jordanBlock_two p ha_ge2 ha_ndvd d, blockCount_prodMap,
              blockCount_jordanBlock K (by omega : 0 < a + 1) d,
              blockCount_jordanBlock K (by omega : 0 < a - 1) d]
          have hunip_2a : IsUnipotent (TensorProduct.map (jordanBlock K 2) (jordanBlock K a)) :=
            ⟨p, jordanBlock_tensor_pow_prime_eq_zero p hp.two_le (by omega)⟩
          have hunip_prod : IsUnipotent
              (LinearMap.prodMap (jordanBlock K (a + 1)) (jordanBlock K (a - 1))) :=
            isUnipotent_prodMap_aux (isUnipotent_jordanBlock K (a + 1))
              (isUnipotent_jordanBlock K (a - 1))
          have hpos_big : 0 < blockCount (TensorProduct.map (jordanBlock K 2)
              (TensorProduct.map (jordanBlock K a) (jordanBlock K b))) c := by
            rw [tensor_assoc_blockCount,
              blockCount_tensor_congr hunip_2a hunip_prod (isUnipotent_jordanBlock K b)
                (isUnipotent_jordanBlock K b) hcongr_2a (fun _ ↦ rfl) c,
              blockCount_tensor_prodMap_left]
            omega
          have hunip_ab : IsUnipotent (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) :=
            ⟨p, jordanBlock_tensor_pow_prime_eq_zero p (by omega) hbp⟩
          obtain ⟨k, m, e, hm_pos, he, hm_card⟩ := exists_piMap_jordanBlock hunip_ab
          have hm_le : ∀ j, m j ≤ p := fun j ↦ by
            by_contra hgt
            have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero
              (jordanBlock_tensor_pow_prime_eq_zero (K := K) p (a := a) (b := b) (by omega) hbp)
              (by omega : p < m j)
            rw [hm_card (m j) (hm_pos j)] at h0
            have hpos : 0 < (Finset.univ.filter fun l : Fin k ↦ m l = m j).card :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
            omega
          rw [blockCount_tensor_conj (f := jordanBlock K 2) (f' := jordanBlock K 2)
              (LinearEquiv.refl K _) e (fun _ ↦ rfl) he c,
            blockCount_tensor_piMap_right] at hpos_big
          obtain ⟨j, _, hj_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_big.ne'
          rw [blockCount_tensor_jordanBlock_two_le_prime p (hm_pos j) (hm_le j) c] at hj_pos
          have hmj_ne_p : m j ≠ p := by
            intro heq
            simp only [heq, ↓reduceIte] at hj_pos
            have hcp : c = p := by by_contra h; exact hj_pos (by simp [h])
            exact hc_ndvd (hcp ▸ dvd_refl p)
          simp only [hmj_ne_p, ↓reduceIte] at hj_pos
          have hmj_ndvd : ¬ p ∣ m j := fun h ↦ by
            have := Nat.le_of_dvd (hm_pos j) h; have := hm_le j; omega
          have hmj_in :
              blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) (m j) ≠ 0 := by
            rw [hm_card (m j) (hm_pos j)]
            have hpos : 0 < (Finset.univ.filter fun l : Fin k ↦ m l = m j).card :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
            exact hpos.ne'
          have hmj_par := ih (by omega) (by omega) (m j) hmj_ndvd hmj_in
          by_cases h1 : c = m j + 1
          · rw [h1, Nat.cast_add, Nat.cast_one, hmj_par,
              show a + 1 + b - 1 = (a + b - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
          · simp only [h1, ↓reduceIte, zero_add] at hj_pos
            have h2 : m j ≥ 2 ∧ c = m j - 1 := by by_contra h; exact hj_pos (by simp [h])
            have hrel : (m j : ZMod 2) = (c : ZMod 2) + 1 := by
              rw [show m j = c + 1 by omega, Nat.cast_add, Nat.cast_one]
            rw [hrel] at hmj_par
            have hc_eq : (c : ZMod 2) = ((a + b - 1 : ℕ) : ZMod 2) + 1 := by
              calc (c : ZMod 2) = ((c : ZMod 2) + 1) + 1 := by
                    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
                _ = ((a + b - 1 : ℕ) : ZMod 2) + 1 := by rw [hmj_par]
            rw [hc_eq, show a + 1 + b - 1 = (a + b - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]

/-- Base case (`C_p`) of `sdim` multiplicativity: for any prime `p` and `1 ≤ a, b ≤ p`,
`sdim p (J_a ⊗ J_b) = sdim p J_a * sdim p J_b`. -/
theorem sdim_tensor_jordanBlock_cp (p : ℕ) [Fact p.Prime] [CharP K p]
    {a b : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p) (hb1 : 1 ≤ b) (hbp : b ≤ p) :
    sdim p (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) =
      sdim p (jordanBlock K a) * sdim p (jordanBlock K b) := by
  have hp : p.Prime := Fact.out
  have hsdim_two : ∀ m, 1 ≤ m → m ≤ p →
      sdim p (TensorProduct.map (jordanBlock K 2) (jordanBlock K m)) =
        sdim p (jordanBlock K 2) * sdim p (jordanBlock K m) := by
    intro m hm1 hmp
    by_cases hmp_eq : m = p
    · subst m
      rw [sdim_jordanBlock_of_dvd p hp.one_le (dvd_refl p), mul_zero]
      exact sdim_eq_zero_of_inIp p (fun c hc ↦
        (blockCount_tensor_jordanBlock_prime p (isUnipotent_jordanBlock K 2)).1 c hc)
    · by_cases hm2 : 2 ≤ m
      · have hndvd : ¬ p ∣ m := fun h ↦ by have := Nat.le_of_dvd hm1 h; omega
        have hcongr : ∀ d,
            blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K m)) d =
            blockCount (LinearMap.prodMap (jordanBlock K (m + 1)) (jordanBlock K (m - 1))) d := by
          intro d
          rw [blockCount_tensor_jordanBlock_two p hm2 hndvd d, blockCount_prodMap,
            blockCount_jordanBlock K (by omega : 0 < m + 1) d,
            blockCount_jordanBlock K (by omega : 0 < m - 1) d]
        have hsm : SameModIp p (TensorProduct.map (jordanBlock K 2) (jordanBlock K m))
            (LinearMap.prodMap (jordanBlock K (m + 1)) (jordanBlock K (m - 1))) :=
          fun d _ ↦ hcongr d
        rw [sdim_eq_of_sameModIp p
            ⟨p, jordanBlock_tensor_pow_prime_eq_zero p hp.two_le hmp⟩
            (isUnipotent_prodMap_aux (isUnipotent_jordanBlock K (m + 1))
              (isUnipotent_jordanBlock K (m - 1)))
            hsm,
          sdim_prodMap p (isUnipotent_jordanBlock K (m + 1)) (isUnipotent_jordanBlock K (m - 1)),
          sdim_jordanBlock p (by omega : 1 ≤ m + 1),
          sdim_jordanBlock p (by omega : 1 ≤ m - 1),
          sdim_jordanBlock p (by decide : 1 ≤ 2),
          sdim_jordanBlock p hm1]
        have hpow1 : (-1 : ZMod p) ^ (m + 1 + 1) = (-1 : ZMod p) ^ m := by
          rw [show m + 1 + 1 = m + 2 by omega, pow_add]; ring
        have hpow2 : (-1 : ZMod p) ^ (m - 1 + 1) = (-1 : ZMod p) ^ m := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        have hpow3 : (-1 : ZMod p) ^ (2 + 1) * (-1 : ZMod p) ^ (m + 1) = (-1 : ZMod p) ^ m := by
          rw [← pow_add, show 2 + 1 + (m + 1) = m + 4 by omega, pow_add]; ring
        rw [hpow1, hpow2]
        have hcast : ((m - 1 : ℕ) : ZMod p) = (m : ZMod p) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hcast, Nat.cast_add, Nat.cast_one]
        calc (-1 : ZMod p) ^ m * ((m : ZMod p) + 1) + (-1 : ZMod p) ^ m * ((m : ZMod p) - 1)
            = (-1 : ZMod p) ^ m * (2 * (m : ZMod p)) := by ring
          _ = ((-1 : ZMod p) ^ (2 + 1) * (-1 : ZMod p) ^ (m + 1)) * (2 * (m : ZMod p)) := by
                rw [hpow3]
          _ = (-1 : ZMod p) ^ (2 + 1) * (2 : ZMod p) *
                ((-1 : ZMod p) ^ (m + 1) * (m : ZMod p)) := by ring
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        have hsm : SameModIp p (TensorProduct.map (jordanBlock K 2) (jordanBlock K 1))
            (jordanBlock K 2) := fun d _ ↦ blockCount_tensor_jordanBlock_one_right _ d
        rw [sdim_eq_of_sameModIp p
            ⟨p, jordanBlock_tensor_pow_prime_eq_zero p hp.two_le hp.one_le⟩
            (isUnipotent_jordanBlock K 2) hsm,
          sdim_jordanBlock p (le_refl 1)]
        simp
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha1_eq : a = 1
    · subst a
      have hsm : SameModIp p (TensorProduct.map (jordanBlock K 1) (jordanBlock K b))
          (jordanBlock K b) := fun d _ ↦ blockCount_tensor_jordanBlock_one_left _ d
      rw [sdim_eq_of_sameModIp p
          ⟨p, jordanBlock_tensor_pow_prime_eq_zero p hp.one_le hbp⟩
          (isUnipotent_jordanBlock K b) hsm,
        sdim_jordanBlock p (le_refl 1)]
      simp
    · by_cases ha2_eq : a = 2
      · subst a; exact hsdim_two b hb1 hbp
      · by_cases hap_eq : a = p
        · subst a
          rw [sdim_jordanBlock_of_dvd p hp.one_le (dvd_refl p), zero_mul]
          exact sdim_eq_zero_of_inIp p (fun c hc ↦ by
            rw [blockCount_tensor_comm]
            exact (blockCount_tensor_jordanBlock_prime p (isUnipotent_jordanBlock K b)).1 c hc)
        · have ha_ge3 : 3 ≤ a := by omega
          set r := a - 1
          have hr_ge2 : 2 ≤ r := by omega
          have hr_lt_p : r < p := by omega
          have hr_ndvd : ¬ p ∣ r := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
          have hr1_eq : r + 1 = a := by omega
          have hunip_2r : IsUnipotent (TensorProduct.map (jordanBlock K 2) (jordanBlock K r)) :=
            ⟨p, jordanBlock_tensor_pow_prime_eq_zero p hp.two_le (by omega)⟩
          have hunip_rb : IsUnipotent (TensorProduct.map (jordanBlock K r) (jordanBlock K b)) :=
            ⟨p, jordanBlock_tensor_pow_prime_eq_zero p (by omega) hbp⟩
          have hunip_ab : IsUnipotent (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) :=
            ⟨p, jordanBlock_tensor_pow_prime_eq_zero p hap hbp⟩
          have hunip_rm1b : IsUnipotent
              (TensorProduct.map (jordanBlock K (r - 1)) (jordanBlock K b)) :=
            ⟨p, jordanBlock_tensor_pow_prime_eq_zero p (by omega) hbp⟩
          have hunip_prod : IsUnipotent
              (LinearMap.prodMap (jordanBlock K a) (jordanBlock K (r - 1))) :=
            isUnipotent_prodMap_aux (isUnipotent_jordanBlock K a)
              (isUnipotent_jordanBlock K (r - 1))
          have hcongr_2r : ∀ d,
              blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K r)) d =
              blockCount (LinearMap.prodMap (jordanBlock K a) (jordanBlock K (r - 1))) d := by
            intro d
            rw [blockCount_tensor_jordanBlock_two p hr_ge2 hr_ndvd d, hr1_eq, blockCount_prodMap,
              blockCount_jordanBlock K ha1 d, blockCount_jordanBlock K (by omega : 0 < r - 1) d]
          have hunip_big : IsUnipotent (TensorProduct.map (jordanBlock K 2)
              (TensorProduct.map (jordanBlock K r) (jordanBlock K b))) := by
            refine ⟨p, ?_⟩
            have hpow : TensorProduct.map (jordanBlock K 2)
                (TensorProduct.map (jordanBlock K r) (jordanBlock K b)) ^ p = 1 := by
              have h2p : jordanBlock K 2 ^ p = 1 := by
                simpa only [pow_one] using jordanBlock_pow_prime_pow (K := K) p
                  (show 2 ≤ p ^ 1 by rw [pow_one]; exact hp.two_le)
              have hrp : jordanBlock K r ^ p = 1 := by
                simpa only [pow_one] using jordanBlock_pow_prime_pow (K := K) p
                  (show r ≤ p ^ 1 by rw [pow_one]; exact hr_lt_p.le)
              have hbp' : jordanBlock K b ^ p = 1 := by
                simpa only [pow_one] using jordanBlock_pow_prime_pow (K := K) p
                  (show b ≤ p ^ 1 by rw [pow_one]; exact hbp)
              rw [tensorMap_pow, tensorMap_pow, h2p, hrp, hbp']
              apply TensorProduct.ext'; intro x y
              induction y using TensorProduct.inductionOn with
              | tmul u v => simp
              | add u v _ _ => simp [TensorProduct.tmul_add]
            have hsub := sub_one_pow_prime_pow p (TensorProduct.map (jordanBlock K 2)
              (TensorProduct.map (jordanBlock K r) (jordanBlock K b))) 1
            simp only [pow_one] at hsub
            rw [hsub, hpow, sub_self]
          have hleft_eq : sdim p (TensorProduct.map (jordanBlock K 2)
              (TensorProduct.map (jordanBlock K r) (jordanBlock K b))) =
              sdim p (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) +
              sdim p (TensorProduct.map (jordanBlock K (r - 1)) (jordanBlock K b)) := by
            have hsm : SameModIp p
                (TensorProduct.map (jordanBlock K 2)
                  (TensorProduct.map (jordanBlock K r) (jordanBlock K b)))
                (LinearMap.prodMap (TensorProduct.map (jordanBlock K a) (jordanBlock K b))
                  (TensorProduct.map (jordanBlock K (r - 1)) (jordanBlock K b))) := fun d _ ↦ by
              rw [tensor_assoc_blockCount,
                blockCount_tensor_congr hunip_2r hunip_prod (isUnipotent_jordanBlock K b)
                  (isUnipotent_jordanBlock K b) hcongr_2r (fun _ ↦ rfl) d,
                blockCount_tensor_prodMap_left, blockCount_prodMap]
            rw [sdim_eq_of_sameModIp p hunip_big (isUnipotent_prodMap_aux hunip_ab hunip_rm1b) hsm,
              sdim_prodMap p hunip_ab hunip_rm1b]
          have hright_eq : sdim p (TensorProduct.map (jordanBlock K 2)
              (TensorProduct.map (jordanBlock K r) (jordanBlock K b))) =
              sdim p (jordanBlock K 2) *
                sdim p (TensorProduct.map (jordanBlock K r) (jordanBlock K b)) := by
            obtain ⟨k, m, e, hm_pos, he, hm_card⟩ := exists_piMap_jordanBlock hunip_rb
            have hm_le : ∀ j, m j ≤ p := fun j ↦ by
              by_contra hgt
              have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero
                (jordanBlock_tensor_pow_prime_eq_zero (K := K) p (a := r) (b := b) hr_lt_p.le hbp)
                (by omega : p < m j)
              rw [hm_card (m j) (hm_pos j)] at h0
              have hpos : 0 < (Finset.univ.filter fun l : Fin k ↦ m l = m j).card :=
                Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
              omega
            have hsm1 : SameModIp p
                (TensorProduct.map (jordanBlock K 2)
                  (TensorProduct.map (jordanBlock K r) (jordanBlock K b)))
                (LinearMap.piMap fun j : Fin k ↦
                  TensorProduct.map (jordanBlock K 2) (jordanBlock K (m j))) := fun d _ ↦ by
              rw [blockCount_tensor_conj (f := jordanBlock K 2) (f' := jordanBlock K 2)
                  (LinearEquiv.refl K _) e (fun _ ↦ rfl) he d,
                blockCount_tensor_piMap_right, blockCount_piMap]
            have hunip_pi : IsUnipotent (LinearMap.piMap fun j : Fin k ↦
                TensorProduct.map (jordanBlock K 2) (jordanBlock K (m j))) :=
              isUnipotent_piMap_aux _ fun j ↦
                ⟨p, jordanBlock_tensor_pow_prime_eq_zero p hp.two_le (hm_le j)⟩
            have hpi_two := sdim_piMap (K := K) p
              (fun j : Fin k ↦ TensorProduct.map (jordanBlock K 2) (jordanBlock K (m j)))
              (fun j ↦ ⟨p, jordanBlock_tensor_pow_prime_eq_zero p hp.two_le (hm_le j)⟩)
            rw [sdim_eq_of_sameModIp p hunip_big hunip_pi hsm1, hpi_two]
            have hsum : (∑ j : Fin k,
                sdim p (TensorProduct.map (jordanBlock K 2) (jordanBlock K (m j)))) =
                sdim p (jordanBlock K 2) * ∑ j : Fin k, sdim p (jordanBlock K (m j)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ hsdim_two (m j) (hm_pos j) (hm_le j)
            have hpi_sdim := sdim_piMap (K := K) p (fun j : Fin k ↦ jordanBlock K (m j))
              (fun j ↦ isUnipotent_jordanBlock K (m j))
            rw [hsum, ← hpi_sdim, ← sdim_conj p _ _ e he]
          have h2r_sdim : sdim p (jordanBlock K 2) * sdim p (jordanBlock K r) =
              sdim p (jordanBlock K a) + sdim p (jordanBlock K (r - 1)) := by
            rw [← hsdim_two r (by omega) hr_lt_p.le,
              sdim_eq_of_sameModIp p hunip_2r hunip_prod (fun d _ ↦ hcongr_2r d),
              sdim_prodMap p (isUnipotent_jordanBlock K a) (isUnipotent_jordanBlock K (r - 1))]
          have hih_r := ih r (by omega) (by omega) hr_lt_p.le
          have hih_rm1 := ih (r - 1) (by omega) (by omega) (by omega)
          have heq := hleft_eq.symm.trans hright_eq
          rw [hih_r, hih_rm1, ← mul_assoc, h2r_sdim, add_mul] at heq
          exact add_right_cancel heq

private lemma tensorMap_sub_one_pow_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    {u : Module.End K M} {v : Module.End K N}
    (hu : (u - 1) ^ (p ^ k) = 0) (hv : (v - 1) ^ (p ^ k) = 0) :
    (TensorProduct.map u v - 1) ^ (p ^ k) = 0 := by
  have hu1 : u ^ (p ^ k) = 1 := sub_eq_zero.mp (by rw [← sub_one_pow_prime_pow p u k]; exact hu)
  have hv1 : v ^ (p ^ k) = 1 := sub_eq_zero.mp (by rw [← sub_one_pow_prime_pow p v k]; exact hv)
  rw [sub_one_pow_prime_pow p _ k, tensorMap_pow, hu1, hv1]
  have h1 : TensorProduct.map (1 : Module.End K M) (1 : Module.End K N) = 1 := by
    apply TensorProduct.ext'; intro x y; simp
  rw [h1, sub_self]

private lemma tensorMap_pow_sub_one_eq_tensorDiff (s : ℕ)
    (u : Module.End K M) (v : Module.End K N) :
    TensorProduct.map u v ^ s - 1 = tensorDiff (u ^ s - 1) (v ^ s - 1) := by
  simp only [tensorDiff, tensorMap_pow, add_sub_cancel]

/-- **Unconditional Property `(A)` (`solve.md` Theorem 5.2, `f21407e`)**:
over ANY field `K` of odd prime characteristic `p`, for ALL finite-dimensional unipotent operators
`u, v`, if `HasParity p u ε₁` and `HasParity p v ε₂`, then
`HasParity p (u ⊗ v) (ε₁ + ε₂ + 1)`. Proved unconditionally from `Ver_p` bottom-layer monoidality
without external Green-ring or Renaud-formula axioms. -/
theorem hasParity_tensor_unconditional (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2)
    [FiniteDimensional K M] [FiniteDimensional K N]
    {u : Module.End K M} {v : Module.End K N} (hu : IsUnipotent u) (hv : IsUnipotent v)
    {ε₁ ε₂ : ZMod 2} (hpu : HasParity p u ε₁) (hpv : HasParity p v ε₂) :
    HasParity p (TensorProduct.map u v) (ε₁ + ε₂ + 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k₁, hk₁⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p u).mp hu
  obtain ⟨k₂, hk₂⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p v).mp hv
  let k := max k₁ k₂
  have hu_k : (u - 1) ^ (p ^ k) = 0 := pow_sub_one_eq_zero_of_le p u (le_max_left k₁ k₂) hk₁
  have hv_k : (v - 1) ^ (p ^ k) = 0 := pow_sub_one_eq_zero_of_le p v (le_max_right k₁ k₂) hk₂
  have hmain : ∀ (n : ℕ) {A : Type _} {B : Type _}
      [AddCommGroup A] [Module K A] [FiniteDimensional K A]
      [AddCommGroup B] [Module K B] [FiniteDimensional K B]
      {f : Module.End K A} {g : Module.End K B},
      (f - 1) ^ (p ^ n) = 0 → (g - 1) ^ (p ^ n) = 0 →
      ∀ {δ₁ δ₂ : ZMod 2}, HasParity p f δ₁ → HasParity p g δ₂ →
        HasParity p (TensorProduct.map f g) (δ₁ + δ₂ + 1) := by
    intro n
    induction n with
    | zero =>
      intro A B _ _ _ _ _ _ f g hf hg δ₁ δ₂ hpf hpg c hc_ndvd hne
      rw [pow_zero, pow_one] at hf hg
      have hf1 : f = 1 := sub_eq_zero.mp hf
      have hg1 : g = 1 := sub_eq_zero.mp hg
      subst hf1; subst hg1
      have h1 : TensorProduct.map (1 : Module.End K A) (1 : Module.End K B) = 1 := by
        apply TensorProduct.ext'; intro x y; simp
      rw [h1, blockCount_one] at hne
      have hc1 : c = 1 := by by_contra h; exact hne (by simp [h])
      have hfin_pos : 0 < finrank K (A ⊗[K] B) := by
        simp only [hc1, ↓reduceIte] at hne; omega
      rw [Module.finrank_tensorProduct] at hfin_pos
      have hA_pos : 0 < finrank K A := by nlinarith
      have hB_pos : 0 < finrank K B := by nlinarith
      have h1_ndvd : ¬ p ∣ 1 := fun h ↦ by
        have := Nat.le_of_dvd Nat.one_pos h; have := hp.two_le; omega
      have hd1 := hpf 1 h1_ndvd (by rw [blockCount_one]; simp; omega)
      have hd2 := hpg 1 h1_ndvd (by rw [blockCount_one]; simp; omega)
      rw [hc1, ← hd1, ← hd2, Nat.cast_one]
      decide
    | succ n ih =>
      intro A B _ _ _ _ _ _ f g hf hg δ₁ δ₂ hpf hpg
      by_cases hn0 : n = 0
      · subst hn0
        rw [pow_one] at hf hg
        obtain ⟨kA, a, eA, ha_pos, heA, ha_card⟩ := exists_piMap_jordanBlock ⟨p, hf⟩
        obtain ⟨kB, b, eB, hb_pos, heB, hb_card⟩ := exists_piMap_jordanBlock ⟨p, hg⟩
        have ha_le : ∀ i, a i ≤ p := fun i ↦ by
          by_contra hgt
          have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hf (by omega : p < a i)
          rw [ha_card (a i) (ha_pos i)] at h0
          have hpos : 0 < (Finset.univ.filter fun l : Fin kA ↦ a l = a i).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
          omega
        have hb_le : ∀ j, b j ≤ p := fun j ↦ by
          by_contra hgt
          have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hg (by omega : p < b j)
          rw [hb_card (b j) (hb_pos j)] at h0
          have hpos : 0 < (Finset.univ.filter fun l : Fin kB ↦ b l = b j).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
          omega
        intro c hc_ndvd hne
        rw [blockCount_tensor_conj eA eB heA heB c, blockCount_tensor_piMap_left] at hne
        simp_rw [blockCount_tensor_piMap_right] at hne
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        have hai_ne_p : a i ≠ p := by
          intro heq
          rw [heq, blockCount_tensor_comm] at hj
          exact hj ((blockCount_tensor_jordanBlock_prime p
            (isUnipotent_jordanBlock K (b j))).1 c hc_ndvd)
        have hbj_ne_p : b j ≠ p := by
          intro heq
          rw [heq] at hj
          exact hj ((blockCount_tensor_jordanBlock_prime p
            (isUnipotent_jordanBlock K (a i))).1 c hc_ndvd)
        have hai_ndvd : ¬ p ∣ a i := fun h ↦ by
          have := Nat.le_of_dvd (ha_pos i) h; have := ha_le i; omega
        have hbj_ndvd : ¬ p ∣ b j := fun h ↦ by
          have := Nat.le_of_dvd (hb_pos j) h; have := hb_le j; omega
        have hai_par : (a i : ZMod 2) = δ₁ := hpf (a i) hai_ndvd (by
          rw [ha_card (a i) (ha_pos i)]
          have hpos : 0 < (Finset.univ.filter fun l : Fin kA ↦ a l = a i).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
          exact hpos.ne')
        have hbj_par : (b j : ZMod 2) = δ₂ := hpg (b j) hbj_ndvd (by
          rw [hb_card (b j) (hb_pos j)]
          have hpos : 0 < (Finset.univ.filter fun l : Fin kB ↦ b l = b j).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
          exact hpos.ne')
        have hc_par := hasParity_tensor_jordanBlock_cp (K := K) p (ha_pos i) (ha_le i)
          (hb_pos j) (hb_le j) c hc_ndvd hj
        rw [hc_par, Nat.cast_sub (by have := ha_pos i; have := hb_pos j; omega),
          Nat.cast_add, Nat.cast_one, hai_par, hbj_par]
        have hneg : ∀ x : ZMod 2, -x = x := by decide
        rw [sub_eq_add_neg, hneg]
      · have hn1 : 1 ≤ n := by omega
        have hf' : (f - 1) ^ (p * p ^ n) = 0 := by rwa [← pow_succ']
        have hg' : (g - 1) ^ (p * p ^ n) = 0 := by rwa [← pow_succ']
        have hfg' : (TensorProduct.map f g - 1) ^ (p * p ^ n) = 0 := by
          rw [← pow_succ']; exact tensorMap_sub_one_pow_prime_pow p (n + 1) hf hg
        rw [layer_parity_criterion p hp_odd hn1 hfg' (δ₁ + δ₂ + 1)]
        have hpf_layers := (layer_parity_criterion p hp_odd hn1 hf' δ₁).mp hpf
        have hpg_layers := (layer_parity_criterion p hp_odd hn1 hg' δ₂).mp hpg
        have hDf : (f ^ (p ^ n) - 1) ^ p = 0 := by
          rw [← sub_one_pow_prime_pow p f n, ← pow_mul, mul_comm]; exact hf'
        have hDg : (g ^ (p ^ n) - 1) ^ p = 0 := by
          rw [← sub_one_pow_prime_pow p g n, ← pow_mul, mul_comm]; exact hg'
        intro c hc1 hcp d hd_ndvd hd_ne
        have hbl := blockCount_bottomLayerMap_tensor p hDf hDg
          (commute_pow_sub_one f (p ^ n)) (commute_pow_sub_one g (p ^ n)) hc1 hcp d
        have htd : TensorProduct.map f g ^ (p ^ n) - 1 =
            tensorDiff (f ^ (p ^ n) - 1) (g ^ (p ^ n) - 1) :=
          tensorMap_pow_sub_one_eq_tensorDiff (p ^ n) f g
        have hd_ne' : blockCount (bottomLayerMap (tensorDiff (f ^ (p ^ n) - 1) (g ^ (p ^ n) - 1))
            (TensorProduct.map f g)
            (commute_tensorDiff_tensorMap (commute_pow_sub_one f (p ^ n))
              (commute_pow_sub_one g (p ^ n))) c) d ≠ 0 := by
          rw [← bottomLayerMap_congr_diff htd (commute_pow_sub_one (TensorProduct.map f g) (p ^ n))
            (commute_tensorDiff_tensorMap (commute_pow_sub_one f (p ^ n))
              (commute_pow_sub_one g (p ^ n))) c d]
          exact hd_ne
        rw [hbl] at hd_ne'
        obtain ⟨a, ha_mem, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_ne'
        obtain ⟨b, hb_mem, hb_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_ne
        rw [Finset.mem_Icc] at ha_mem hb_mem
        have hmul_ne := mul_ne_zero_iff.mp hb_ne
        have hc_ndvd : ¬ p ∣ c := fun h ↦ by have := Nat.le_of_dvd hc1 h; omega
        have hc_par := hasParity_tensor_jordanBlock_cp (K := K) p ha_mem.1 (by omega)
          hb_mem.1 (by omega) c hc_ndvd hmul_ne.1
        have hfa_par := hpf_layers a ha_mem.1 ha_mem.2
        have hgb_par := hpg_layers b hb_mem.1 hb_mem.2
        have hd_par := ih (bottomLayerMap_sub_one_pow_prime_pow p n a f)
          (bottomLayerMap_sub_one_pow_prime_pow p n b g) hfa_par hgb_par d hd_ndvd hmul_ne.2
        rw [hd_par]
        have hc_eq : (c : ZMod 2) = (a : ZMod 2) + (b : ZMod 2) + 1 := by
          rw [hc_par, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          have hneg : ∀ x : ZMod 2, -x = x := by decide
          rw [sub_eq_add_neg, hneg]
        rw [hc_eq]
        ring_nf
  exact hmain k hu_k hv_k hpu hpv

/-- **Unconditional `sdim` Multiplicativity** (`papers/oddp-parity-note/oddp-parity-note.md` §7,
`97b4143`): over ANY field `K` of odd prime characteristic `p`, for ALL finite-dimensional
unipotent operators `u, v`, `sdim p (u ⊗ v) = sdim p u * sdim p v`. -/
theorem sdim_tensorMap (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2)
    [FiniteDimensional K M] [FiniteDimensional K N]
    {u : Module.End K M} {v : Module.End K N} (hu : IsUnipotent u) (hv : IsUnipotent v) :
    sdim p (TensorProduct.map u v) = sdim p u * sdim p v := by
  have hp : p.Prime := Fact.out
  obtain ⟨k₁, hk₁⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p u).mp hu
  obtain ⟨k₂, hk₂⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p v).mp hv
  let k := max k₁ k₂
  have hu_k : (u - 1) ^ (p ^ k) = 0 := pow_sub_one_eq_zero_of_le p u (le_max_left k₁ k₂) hk₁
  have hv_k : (v - 1) ^ (p ^ k) = 0 := pow_sub_one_eq_zero_of_le p v (le_max_right k₁ k₂) hk₂
  have hmain : ∀ (n : ℕ) {A : Type _} {B : Type _}
      [AddCommGroup A] [Module K A] [FiniteDimensional K A]
      [AddCommGroup B] [Module K B] [FiniteDimensional K B]
      {f : Module.End K A} {g : Module.End K B},
      (f - 1) ^ (p ^ n) = 0 → (g - 1) ^ (p ^ n) = 0 →
      sdim p (TensorProduct.map f g) = sdim p f * sdim p g := by
    intro n
    induction n with
    | zero =>
      intro A B _ _ _ _ _ _ f g hf hg
      rw [pow_zero, pow_one] at hf hg
      have hf1 : f = 1 := sub_eq_zero.mp hf
      have hg1 : g = 1 := sub_eq_zero.mp hg
      subst hf1; subst hg1
      have h1 : TensorProduct.map (1 : Module.End K A) (1 : Module.End K B) = 1 := by
        apply TensorProduct.ext'; intro x y; simp
      rw [h1, sdim_one, sdim_one, sdim_one, Module.finrank_tensorProduct, Nat.cast_mul]
    | succ n ih =>
      intro A B _ _ _ _ _ _ f g hf hg
      by_cases hn0 : n = 0
      · subst hn0
        rw [pow_one] at hf hg
        obtain ⟨kA, a, eA, ha_pos, heA, ha_card⟩ := exists_piMap_jordanBlock ⟨p, hf⟩
        obtain ⟨kB, b, eB, hb_pos, heB, hb_card⟩ := exists_piMap_jordanBlock ⟨p, hg⟩
        have ha_le : ∀ i, a i ≤ p := fun i ↦ by
          by_contra hgt
          have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hf (by omega : p < a i)
          rw [ha_card (a i) (ha_pos i)] at h0
          have hpos : 0 < (Finset.univ.filter fun l : Fin kA ↦ a l = a i).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
          omega
        have hb_le : ∀ j, b j ≤ p := fun j ↦ by
          by_contra hgt
          have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hg (by omega : p < b j)
          rw [hb_card (b j) (hb_pos j)] at h0
          have hpos : 0 < (Finset.univ.filter fun l : Fin kB ↦ b l = b j).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
          omega
        have hsm : SameModIp p (TensorProduct.map f g)
            (LinearMap.piMap fun ij : Fin kA × Fin kB ↦
              TensorProduct.map (jordanBlock K (a ij.1)) (jordanBlock K (b ij.2))) := by
          intro c _
          rw [blockCount_tensor_conj eA eB heA heB c, blockCount_tensor_piMap_left,
            blockCount_piMap, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun i _ ↦ blockCount_tensor_piMap_right _ _ c
        have hfg_p : (TensorProduct.map f g - 1) ^ p = 0 := by
          simpa only [pow_one] using tensorMap_sub_one_pow_prime_pow p 1
            (by simpa only [pow_one] using hf) (by simpa only [pow_one] using hg)
        have hunip_fg : IsUnipotent (TensorProduct.map f g) := ⟨p, hfg_p⟩
        have hunip_pi : IsUnipotent (LinearMap.piMap fun ij : Fin kA × Fin kB ↦
            TensorProduct.map (jordanBlock K (a ij.1)) (jordanBlock K (b ij.2))) :=
          isUnipotent_piMap_aux _ fun ij ↦
            ⟨p, jordanBlock_tensor_pow_prime_eq_zero p (ha_le ij.1) (hb_le ij.2)⟩
        have hpiAB := sdim_piMap (K := K) p
          (fun ij : Fin kA × Fin kB ↦
            TensorProduct.map (jordanBlock K (a ij.1)) (jordanBlock K (b ij.2)))
          (fun ij ↦ ⟨p, jordanBlock_tensor_pow_prime_eq_zero p (ha_le ij.1) (hb_le ij.2)⟩)
        rw [sdim_eq_of_sameModIp p hunip_fg hunip_pi hsm, hpiAB, Fintype.sum_prod_type]
        simp_rw [fun i j ↦ sdim_tensor_jordanBlock_cp (K := K) p (ha_pos i) (ha_le i)
          (hb_pos j) (hb_le j)]
        have hpiA := sdim_piMap (K := K) p (fun i : Fin kA ↦ jordanBlock K (a i))
          (fun i ↦ isUnipotent_jordanBlock K (a i))
        have hpiB := sdim_piMap (K := K) p (fun j : Fin kB ↦ jordanBlock K (b j))
          (fun j ↦ isUnipotent_jordanBlock K (b j))
        rw [← Finset.sum_mul_sum, ← hpiA, ← hpiB, ← sdim_conj p f _ eA heA,
          ← sdim_conj p g _ eB heB]
      · have hn1 : 1 ≤ n := by omega
        have hf' : (f - 1) ^ (p * p ^ n) = 0 := by rwa [← pow_succ']
        have hg' : (g - 1) ^ (p * p ^ n) = 0 := by rwa [← pow_succ']
        have hfg' : (TensorProduct.map f g - 1) ^ (p * p ^ n) = 0 := by
          rw [← pow_succ']; exact tensorMap_sub_one_pow_prime_pow p (n + 1) hf hg
        have hDf : (f ^ (p ^ n) - 1) ^ p = 0 := by
          rw [← sub_one_pow_prime_pow p f n, ← pow_mul, mul_comm]; exact hf'
        have hDg : (g ^ (p ^ n) - 1) ^ p = 0 := by
          rw [← sub_one_pow_prime_pow p g n, ← pow_mul, mul_comm]; exact hg'
        rw [sdim_eq_sum_bottomLayer p hp_odd hn1 hfg',
          sdim_eq_sum_bottomLayer p hp_odd hn1 hf',
          sdim_eq_sum_bottomLayer p hp_odd hn1 hg']
        have htd : TensorProduct.map f g ^ (p ^ n) - 1 =
            tensorDiff (f ^ (p ^ n) - 1) (g ^ (p ^ n) - 1) :=
          tensorMap_pow_sub_one_eq_tensorDiff (p ^ n) f g
        have hlayer_sdim : ∀ c ∈ Finset.Icc 1 (p - 1),
            sdim p (bottomLayerMap (TensorProduct.map f g ^ (p ^ n) - 1) (TensorProduct.map f g)
              (commute_pow_sub_one (TensorProduct.map f g) (p ^ n)) c) =
            ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1),
              (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) *
              (sdim p (bottomLayerMap (f ^ (p ^ n) - 1) f (commute_pow_sub_one f (p ^ n)) a) *
               sdim p (bottomLayerMap (g ^ (p ^ n) - 1) g (commute_pow_sub_one g (p ^ n)) b)) := by
          intro c hc
          rw [Finset.mem_Icc] at hc
          let Bnd := finrank K (A ⊗[K] B) + 1
          have hfin_le :
              finrank K (BottomLayer (TensorProduct.map f g ^ (p ^ n) - 1) c) ≤ Bnd := by
            dsimp only [BottomLayer]
            have h1 := Submodule.finrank_quotient_le
              (layerDen (TensorProduct.map f g ^ (p ^ n) - 1) c)
            have h2 := Submodule.finrank_le (layerNum (TensorProduct.map f g ^ (p ^ n) - 1) c)
            omega
          have hfin_ab_le : ∀ a b,
              finrank K (BottomLayer (f ^ (p ^ n) - 1) a ⊗[K]
                BottomLayer (g ^ (p ^ n) - 1) b) ≤ Bnd := by
            intro a b
            have hA1 : finrank K (BottomLayer (f ^ (p ^ n) - 1) a) ≤ finrank K A :=
              le_trans (Submodule.finrank_quotient_le (layerDen (f ^ (p ^ n) - 1) a))
                (Submodule.finrank_le (layerNum (f ^ (p ^ n) - 1) a))
            have hB1 : finrank K (BottomLayer (g ^ (p ^ n) - 1) b) ≤ finrank K B :=
              le_trans (Submodule.finrank_quotient_le (layerDen (g ^ (p ^ n) - 1) b))
                (Submodule.finrank_le (layerNum (g ^ (p ^ n) - 1) b))
            calc finrank K (BottomLayer (f ^ (p ^ n) - 1) a ⊗[K]
                    BottomLayer (g ^ (p ^ n) - 1) b)
                = finrank K (BottomLayer (f ^ (p ^ n) - 1) a) *
                    finrank K (BottomLayer (g ^ (p ^ n) - 1) b) :=
                  Module.finrank_tensorProduct
              _ ≤ finrank K A * finrank K B := Nat.mul_le_mul hA1 hB1
              _ = finrank K (A ⊗[K] B) := Module.finrank_tensorProduct.symm
              _ ≤ Bnd := Nat.le_succ _
          rw [sdim_eq_sum_of_le p ⟨p ^ n, bottomLayerMap_sub_one_pow_prime_pow p n c _⟩ hfin_le]
          have hrew : ∀ d ∈ Finset.Icc 1 Bnd,
              (blockCount (bottomLayerMap (TensorProduct.map f g ^ (p ^ n) - 1)
                (TensorProduct.map f g) (commute_pow_sub_one _ (p ^ n)) c) d : ZMod p) *
                ((-1 : ZMod p) ^ (d + 1) * (d : ZMod p)) =
              ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1),
                (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) *
                ((blockCount (TensorProduct.map
                  (bottomLayerMap (f ^ (p ^ n) - 1) f (commute_pow_sub_one f (p ^ n)) a)
                  (bottomLayerMap (g ^ (p ^ n) - 1) g (commute_pow_sub_one g (p ^ n)) b)) d :
                    ZMod p) * ((-1 : ZMod p) ^ (d + 1) * (d : ZMod p))) := by
            intro d _
            have hbl := blockCount_bottomLayerMap_tensor p hDf hDg
              (commute_pow_sub_one f (p ^ n)) (commute_pow_sub_one g (p ^ n)) hc.1 hc.2 d
            have hbl' : blockCount (bottomLayerMap (TensorProduct.map f g ^ (p ^ n) - 1)
                (TensorProduct.map f g) (commute_pow_sub_one _ (p ^ n)) c) d =
                ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1),
                  blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c *
                  blockCount (TensorProduct.map
                    (bottomLayerMap (f ^ (p ^ n) - 1) f (commute_pow_sub_one f (p ^ n)) a)
                    (bottomLayerMap (g ^ (p ^ n) - 1) g (commute_pow_sub_one g (p ^ n)) b)) d := by
              rw [bottomLayerMap_congr_diff htd (commute_pow_sub_one _ (p ^ n))
                (commute_tensorDiff_tensorMap (commute_pow_sub_one f (p ^ n))
                  (commute_pow_sub_one g (p ^ n))) c d]
              exact hbl
            rw [hbl']
            push_cast
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.mul_sum,
            ← sdim_eq_sum_of_le p
              ⟨p ^ n, tensorMap_sub_one_pow_prime_pow p n
                (bottomLayerMap_sub_one_pow_prime_pow p n a f)
                (bottomLayerMap_sub_one_pow_prime_pow p n b g)⟩ (hfin_ab_le a b),
            ih (bottomLayerMap_sub_one_pow_prime_pow p n a f)
              (bottomLayerMap_sub_one_pow_prime_pow p n b g)]
        rw [Finset.sum_congr rfl fun c hc ↦ by rw [hlayer_sdim c hc, Finset.mul_sum]]
        rw [Finset.sum_comm]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_Icc] at ha
        rw [Finset.sum_congr rfl fun c _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.mem_Icc] at hb
        have hsdim_ab : ∑ c ∈ Finset.Icc 1 (p - 1),
            (-1 : ZMod p) ^ (c + 1) * (c : ZMod p) *
              (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) =
            ((-1 : ZMod p) ^ (a + 1) * (a : ZMod p)) *
              ((-1 : ZMod p) ^ (b + 1) * (b : ZMod p)) := by
          have h1 := sdim_tensor_jordanBlock_cp (K := K) p ha.1 (by omega) hb.1 (by omega)
          rw [sdim_jordanBlock p ha.1, sdim_jordanBlock p hb.1] at h1
          rw [← h1]
          have hle_p : finrank K ((Fin a → K) ⊗[K] (Fin b → K)) ≤ max p (a * b) := by
            rw [Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun]
            exact le_max_right p (a * b)
          rw [sdim_eq_sum_of_le p ⟨p, jordanBlock_tensor_pow_prime_eq_zero p (by omega) (by omega)⟩
            hle_p]
          have hsub : Finset.Icc 1 (p - 1) ⊆ Finset.Icc 1 (max p (a * b)) := by
            intro c hc; rw [Finset.mem_Icc] at hc ⊢
            exact ⟨hc.1, le_trans (by omega : c ≤ p) (le_max_left p (a * b))⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun c _ ↦ by ring
          · intro c hc hnot
            rw [Finset.mem_Icc] at hc hnot
            by_cases hcp : c = p
            · subst c; simp
            · have hgt : p < c := by omega
              rw [blockCount_eq_zero_of_sub_one_pow_eq_zero
                (jordanBlock_tensor_pow_prime_eq_zero (K := K) p (a := a) (b := b)
                  (by omega) (by omega)) hgt]
              simp
        calc ∑ c ∈ Finset.Icc 1 (p - 1),
              (-1 : ZMod p) ^ (c + 1) * (c : ZMod p) *
                ((blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) *
                  (sdim p (bottomLayerMap (f ^ (p ^ n) - 1) f (commute_pow_sub_one f (p ^ n)) a) *
                   sdim p (bottomLayerMap (g ^ (p ^ n) - 1) g (commute_pow_sub_one g (p ^ n)) b)))
            = (∑ c ∈ Finset.Icc 1 (p - 1),
                (-1 : ZMod p) ^ (c + 1) * (c : ZMod p) *
                  (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p)) *
                (sdim p (bottomLayerMap (f ^ (p ^ n) - 1) f (commute_pow_sub_one f (p ^ n)) a) *
                 sdim p (bottomLayerMap (g ^ (p ^ n) - 1) g
                   (commute_pow_sub_one g (p ^ n)) b)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun c _ ↦ by ring
          _ = ((-1 : ZMod p) ^ (a + 1) * (a : ZMod p) *
                sdim p (bottomLayerMap (f ^ (p ^ n) - 1) f (commute_pow_sub_one f (p ^ n)) a)) *
              ((-1 : ZMod p) ^ (b + 1) * (b : ZMod p) *
                sdim p (bottomLayerMap (g ^ (p ^ n) - 1) g (commute_pow_sub_one g (p ^ n)) b)) := by
              rw [hsdim_ab]; ring
  exact hmain k hu_k hv_k

end UnconditionalPropertyAAndSdim

section GreenRecurrence

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

/-- For any `DM, xM` commuting on `M` and `xN` on `N`, the bottom layer of `(DM ⊗ id_N, xM ⊗ xN)`
splits canonically as `BottomLayer DM c ⊗ N` intertwining `xM ⊗ xN` with `F_c(xM) ⊗ xN`. -/
theorem blockCount_bottomLayerMap_rTensor [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} (hM : Commute DM xM) (xN : Module.End K N) (c d : ℕ) :
    blockCount (bottomLayerMap (LinearMap.rTensor N DM) (TensorProduct.map xM xN)
      (by
        apply TensorProduct.ext'; intro m n
        have hm := LinearMap.congr_fun hM.eq m
        simp only [Module.End.mul_apply] at hm ⊢
        simp [hm]) c) d =
      blockCount (TensorProduct.map (bottomLayerMap DM xM hM c) xN) d := by
  let bN := Module.finBasis K N
  let n := finrank K N
  let eMN : (M ⊗[K] N) ≃ₗ[K] (Fin n → M) :=
    (TensorProduct.congr (LinearEquiv.refl K M) bN.equivFun).trans
      (TensorProduct.piScalarRight K K M (Fin n))
  have heMN_tmul : ∀ (m : M) (y : N) (j : Fin n), eMN (m ⊗ₜ[K] y) j = bN.repr y j • m := by
    intro m y j
    simp [eMN, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  have heMN_D : ∀ z, eMN (LinearMap.rTensor N DM z) =
      LinearMap.piMap (fun _ : Fin n ↦ DM) (eMN z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m y =>
      funext j
      rw [LinearMap.rTensor_tmul, heMN_tmul]
      change bN.repr y j • DM m = DM (eMN (m ⊗ₜ[K] y) j)
      rw [heMN_tmul, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  let eT : (BottomLayer DM c ⊗[K] N) ≃ₗ[K] (Fin n → BottomLayer DM c) :=
    (TensorProduct.congr (LinearEquiv.refl K (BottomLayer DM c)) bN.equivFun).trans
      (TensorProduct.piScalarRight K K (BottomLayer DM c) (Fin n))
  let eOut : BottomLayer (LinearMap.rTensor N DM) c ≃ₗ[K] (BottomLayer DM c ⊗[K] N) :=
    ((bottomLayerEquiv (LinearMap.rTensor N DM)
        (LinearMap.piMap fun _ : Fin n ↦ DM) eMN heMN_D c).trans
      (bottomLayerPiEquiv (fun _ : Fin n ↦ DM) c)).trans eT.symm
  have hrpow : ∀ (k : ℕ), LinearMap.rTensor N DM ^ k = LinearMap.rTensor N (DM ^ k) := fun k ↦ by
    induction k with
    | zero => apply TensorProduct.ext'; intro m y; simp
    | succ k ih =>
      apply TensorProduct.ext'; intro m y
      simp [pow_succ, Module.End.mul_apply, ih]
  have hmem_tmul : ∀ (u : layerNum DM c) (y : N),
      u.1 ⊗ₜ[K] y ∈ layerNum (LinearMap.rTensor N DM) c := by
    intro u y
    refine ⟨?_, ?_⟩
    · change LinearMap.rTensor N DM (u.1 ⊗ₜ[K] y) = 0
      rw [LinearMap.rTensor_tmul, LinearMap.mem_ker.mp u.2.1, TensorProduct.zero_tmul]
    · obtain ⟨w, hw⟩ := u.2.2
      exact ⟨w ⊗ₜ[K] y, by rw [hrpow, LinearMap.rTensor_tmul, hw]⟩
  have heOut_mk : ∀ (u : layerNum DM c) (y : N),
      eOut (Submodule.Quotient.mk ⟨u.1 ⊗ₜ[K] y, hmem_tmul u y⟩) =
        Submodule.Quotient.mk u ⊗ₜ[K] y := by
    intro u y
    apply eT.injective
    funext j
    have h1 : eT (eOut (Submodule.Quotient.mk ⟨u.1 ⊗ₜ[K] y, hmem_tmul u y⟩)) j =
        (bottomLayerPiEquiv (fun _ : Fin n ↦ DM) c)
          ((bottomLayerEquiv (LinearMap.rTensor N DM) (LinearMap.piMap fun _ : Fin n ↦ DM)
            eMN heMN_D c) (Submodule.Quotient.mk ⟨u.1 ⊗ₜ[K] y, hmem_tmul u y⟩)) j := by
      simp [eOut]
    rw [h1]
    have h2 : eT (Submodule.Quotient.mk u ⊗ₜ[K] y) j = bN.repr y j • Submodule.Quotient.mk u := by
      simp [eT, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    rw [h2, ← Submodule.Quotient.mk_smul]
    change Submodule.Quotient.mk ⟨eMN (u.1 ⊗ₜ[K] y) j, _⟩ =
      Submodule.Quotient.mk (bN.repr y j • u)
    exact congrArg Submodule.Quotient.mk (Subtype.ext (heMN_tmul u.1 y j))
  have hcomm_rT : Commute (LinearMap.rTensor N DM) (TensorProduct.map xM xN) := by
    apply TensorProduct.ext'; intro m y
    have hm := LinearMap.congr_fun hM.eq m
    simp only [Module.End.mul_apply] at hm ⊢
    simp [hm]
  have heOut_symm_map : ∀ z : BottomLayer DM c ⊗[K] N,
      eOut.symm (TensorProduct.map (bottomLayerMap DM xM hM c) xN z) =
        bottomLayerMap (LinearMap.rTensor N DM) (TensorProduct.map xM xN) hcomm_rT c
          (eOut.symm z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q y =>
      rcases Submodule.Quotient.mk_surjective _ q with ⟨u, rfl⟩
      have hsymm_u : eOut.symm (Submodule.Quotient.mk u ⊗ₜ[K] y) =
          Submodule.Quotient.mk ⟨u.1 ⊗ₜ[K] y, hmem_tmul u y⟩ := by
        apply eOut.injective; rw [eOut.apply_symm_apply, heOut_mk]
      let u' : layerNum DM c := ⟨xM u.1,
        mapsTo_ker_inf_range_pow_hom xM (fun t ↦ (LinearMap.congr_fun hM.eq t).symm)
          (c - 1) (Submodule.mem_map_of_mem u.2)⟩
      have hsymm_x : eOut.symm (bottomLayerMap DM xM hM c (Submodule.Quotient.mk u) ⊗ₜ[K] xN y) =
          Submodule.Quotient.mk ⟨u'.1 ⊗ₜ[K] xN y, hmem_tmul u' (xN y)⟩ := by
        rw [bottomLayerMap_mkQ]
        apply eOut.injective
        rw [eOut.apply_symm_apply]
        exact (heOut_mk u' (xN y)).symm
      rw [TensorProduct.map_tmul, hsymm_u, hsymm_x, bottomLayerMap_mkQ]
      rfl
    | add x y hx hy => simp [map_add, hx, hy]
  exact (blockCount_conj' _ _ eOut.symm heOut_symm_map d).symm

/-- For `q = p^i` and any `g` with `g ^ q = 1`, `J_q ⊗ g ≅ (finrank M) · J_q`. -/
theorem blockCount_tensor_jordanBlock_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] (i : ℕ) {g : Module.End K M} (hg : g ^ (p ^ i) = 1) (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K (p ^ i)) g) c =
      if c = p ^ i then finrank K M else 0 := by
  have h1 := blockCount_conj'
    (TensorProduct.map (jordanBlock K (p ^ i)) g)
    (TensorProduct.map (cycOp K (p ^ i)) g)
    (TensorProduct.congr (cycOpEquiv K p i) (LinearEquiv.refl K M))
    (fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          cycOpEquiv_map]
      | add x y hx hy => simp [map_add, hx, hy]) c
  rw [h1, blockCount_tensor_cycOp_free p i g hg c]

/-- For `q = p^i` (`i ≥ 1`) and `1 ≤ b ≤ q`, `J_{q-1} ⊗ J_b ≅ J_{q-b} ⊕ (b - 1) · J_q`
(with `J_0 = 0` at `b = q`). -/
theorem blockCount_tensor_jordanBlock_sub_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {i b : ℕ} (hi : 1 ≤ i) (hb1 : 1 ≤ b) (hbq : b ≤ p ^ i) (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K (p ^ i - 1)) (jordanBlock K b)) c =
      (if b < p ^ i ∧ c = p ^ i - b then 1 else 0) + (if c = p ^ i then b - 1 else 0) := by
  have hp : p.Prime := Fact.out
  set q := p ^ i with hq_def
  have hq2 : 2 ≤ q := by
    have : p ^ 1 ≤ q := Nat.pow_le_pow_right hp.pos hi
    rw [pow_one] at this; have := hp.two_le; omega
  have : NeZero q := ⟨by omega⟩
  by_cases hbq_eq : b = q
  · subst hbq_eq
    have hpow : jordanBlock K (q - 1) ^ q = 1 := jordanBlock_pow_prime_pow p (by omega)
    rw [blockCount_tensor_comm, blockCount_tensor_jordanBlock_prime_pow p i hpow c,
      finrank_fin_fun, ← hq_def]
    simp
  · have hlt : b < q := by omega
    have hbq_pow : jordanBlock K b ^ q = 1 := jordanBlock_pow_prime_pow p hbq
    have hqm1_pow : jordanBlock K (q - 1) ^ q = 1 := jordanBlock_pow_prime_pow p (by omega)
    have hconj_aug : ∀ d,
        blockCount (TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K b)) d =
        blockCount (TensorProduct.map (augIdealOp K q) (jordanBlock K b)) d := fun d ↦
      blockCount_conj' _ _
        (TensorProduct.congr (augIdealEquiv K p i) (LinearEquiv.refl K (Fin b → K)))
        (fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul u v =>
            simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
            rw [augIdealEquiv_map p i]
          | add x y hx hy => simp [map_add, hx, hy]) d
    let ι : (augIdeal K q ⊗[K] (Fin b → K)) →ₗ[K] ((ZMod q → K) ⊗[K] (Fin b → K)) :=
      LinearMap.rTensor (Fin b → K) (augIdeal K q).subtype
    let π : ((ZMod q → K) ⊗[K] (Fin b → K)) →ₗ[K] (K ⊗[K] (Fin b → K)) :=
      LinearMap.rTensor (Fin b → K) (augForm K q)
    have hι_inj : Function.Injective ι := by
      let eB := TensorProduct.piScalarRight K K (augIdeal K q) (Fin b)
      let eF := TensorProduct.piScalarRight K K (ZMod q → K) (Fin b)
      intro x y hxy
      apply eB.injective
      funext j
      apply Subtype.ext
      have h1 : ∀ z : augIdeal K q ⊗[K] (Fin b → K), (eB z j).1 = eF (ι z) j := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a v =>
          simp [eB, eF, ι, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
        | add u v hu hv => simp [map_add, hu, hv]
      rw [h1 x, h1 y, hxy]
    have hπ_surj : Function.Surjective π := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r v =>
        refine ⟨Pi.single 0 r ⊗ₜ[K] v, ?_⟩
        simp [π, augForm]
      | add x y hx hy =>
        obtain ⟨x', rfl⟩ := hx
        obtain ⟨y', rfl⟩ := hy
        exact ⟨x' + y', map_add _ _ _⟩
    have hrange_le : LinearMap.range ι ≤ LinearMap.ker π := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        simp only [ι, π, LinearMap.rTensor_tmul, Submodule.coe_subtype]
        have ha0 : augForm K q a.1 = 0 := a.2
        rw [ha0, TensorProduct.zero_tmul]
      | add u v hu hv => simp [map_add, hu, hv]
    have hexact : LinearMap.range ι = LinearMap.ker π := by
      apply Submodule.eq_of_le_of_finrank_eq hrange_le
      have hrn := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top,
        Module.finrank_tensorProduct, Module.finrank_tensorProduct,
        Module.finrank_self, one_mul, finrank_fin_fun] at hrn
      rw [Module.finrank_fintype_fun_eq_card, ZMod.card q] at hrn
      rw [LinearMap.finrank_range_of_inj hι_inj, Module.finrank_tensorProduct, finrank_fin_fun]
      have hfin_aug : finrank K (augIdeal K q) = q - 1 := by
        rw [← (augIdealEquiv K p i).finrank_eq, finrank_fin_fun]
      rw [hfin_aug]
      have hmul : (q - 1) * b + b = q * b := by
        have : (q - 1 + 1) * b = q * b := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
        linarith
      omega
    have hι_map : ∀ a, ι (TensorProduct.map (augIdealOp K q) (jordanBlock K b) a) =
        TensorProduct.map (cycOp K q) (jordanBlock K b) (ι a) := fun a ↦ by
      induction a using TensorProduct.inductionOn with
      | tmul u v => rfl
      | add x y hx hy => simp [map_add, hx, hy]
    have hπ_map : ∀ x, π (TensorProduct.map (cycOp K q) (jordanBlock K b) x) =
        TensorProduct.map (1 : Module.End K K) (jordanBlock K b) (π x) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [π, TensorProduct.map_tmul, LinearMap.rTensor_tmul, Module.End.one_apply]
        congr 1
        simp only [augForm, LinearMap.coe_mk, AddHom.coe_mk, cycOp_apply]
        exact Equiv.sum_comp (Equiv.subRight (1 : ZMod q)) u
      | add x y hx hy => simp [map_add, hx, hy]
    have hF_pow : (TensorProduct.map (cycOp K q) (jordanBlock K b) - 1) ^ q = 0 := by
      have hpow : TensorProduct.map (cycOp K q) (jordanBlock K b) ^ q = 1 := by
        rw [tensorMap_pow, cycOp_pow_eq_one q, hbq_pow]
        apply TensorProduct.ext'; intro x y; simp
      rw [sub_one_pow_prime_pow p _ i, hpow, sub_self]
    have hF_free : ∀ d, d ≠ q →
        blockCount (TensorProduct.map (cycOp K q) (jordanBlock K b)) d = 0 := fun d hd ↦ by
      rw [blockCount_tensor_cycOp_free p i (jordanBlock K b) hbq_pow d, ← hq_def]
      simp [hd]
    have hheller :=
      (heller_shift_blockCount ι π hι_inj hπ_surj hexact hι_map hπ_map hF_pow hF_free).1
    have hlt_val : ∀ j, 1 ≤ j → j < q →
        blockCount (TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K b)) j =
          if j = q - b then 1 else 0 := by
      intro j hj1 hjq
      rw [hconj_aug j, hheller j hj1 hjq, blockCount_tensor_one_left,
        blockCount_jordanBlock K hb1 (q - j)]
      by_cases hj : j = q - b
      · have h1 : q - j = b := by omega
        rw [h1]; simp [hj]
      · have h1 : q - j ≠ b := by omega
        simp [hj, h1]
    have hpow_qm1 : (TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K b) - 1) ^ q = 0 := by
      have hpow : TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K b) ^ q = 1 := by
        rw [tensorMap_pow, hqm1_pow, hbq_pow]
        apply TensorProduct.ext'; intro x y; simp
      rw [sub_one_pow_prime_pow p _ i, hpow, sub_self]
    by_cases hc0 : c = 0
    · subst hc0
      have hbc0 :
          blockCount (TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K b)) 0 = 0 := by
        simp [blockCount]
      rw [hbc0]
      have h1 : ¬ (0 = q - b) := by omega
      have h2 : ¬ (0 = q) := by omega
      simp [h1, h2]
    · by_cases hcq : c < q
      · rw [hlt_val c (by omega) hcq]
        have hne : c ≠ q := by omega
        simp [hlt, hne]
      · by_cases hce : c = q
        · subst hce
          have hne_sub : q ≠ q - b := by omega
          simp only [hlt, hne_sub, and_false, ↓reduceIte, zero_add]
          have hdim := finrank_eq_sum_blockCount_of_pow_eq_zero hpow_qm1
          rw [Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun] at hdim
          have hIcc : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp; omega)] at hdim
          have hsum_lt : (∑ d ∈ Finset.Icc 1 (q - 1),
              d * blockCount (TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K b)) d) =
              q - b := by
            rw [Finset.sum_eq_single (q - b)]
            · rw [hlt_val (q - b) (by omega) (by omega)]; simp
            · intro d hd hne
              rw [Finset.mem_Icc] at hd
              rw [hlt_val d hd.1 (by omega)]; simp [hne]
            · intro hnot
              exfalso; apply hnot; rw [Finset.mem_Icc]; omega
          rw [hsum_lt] at hdim
          have hmul_eq : q * blockCount (TensorProduct.map (jordanBlock K (q - 1))
              (jordanBlock K b)) q = q * (b - 1) := by
            have h1 : (q - 1) * b + b = q * b := by
              have : (q - 1 + 1) * b = q * b := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
              linarith
            have h2 : q * (b - 1) + q = q * b := by
              have : q * (b - 1 + 1) = q * b := by rw [Nat.sub_add_cancel hb1]
              linarith
            omega
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul_eq
        · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hpow_qm1 (by omega : q < c)]
          have h1 : c ≠ q - b := by omega
          simp [h1, hce]

/-- **Lemma 4.2 (`n1-contra.md`, `632c10a`)**: for ANY prime `p`, `i ≥ 0`, `q = p^i`, and
`1 ≤ b ≤ q`, `J_{q+1} ⊗ J_b ≅ J_{q+b} ⊕ (b - 1) · J_q`. -/
theorem blockCount_tensor_jordanBlock_add_one_le (p : ℕ) [Fact p.Prime] [CharP K p]
    {i b : ℕ} (hb1 : 1 ≤ b) (hbq : b ≤ p ^ i) (m : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K (p ^ i + 1)) (jordanBlock K b)) m =
      (if m = p ^ i + b then 1 else 0) + (if m = p ^ i then b - 1 else 0) := by
  have hp : p.Prime := Fact.out
  by_cases hi0 : i = 0
  · subst hi0
    rw [pow_zero] at hbq ⊢
    have hb_eq : b = 1 := by omega
    subst hb_eq
    rw [blockCount_tensor_jordanBlock_one_right, blockCount_jordanBlock K (by decide : 0 < 2) m]
    simp
  · have hi : 1 ≤ i := by omega
    set q := p ^ i with hq_def
    have hq2 : 2 ≤ q := by
      have : p ^ 1 ≤ q := Nat.pow_le_pow_right hp.pos hi
      rw [pow_one] at this; have := hp.two_le; omega
    let u := TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K b)
    have hbq_pow : jordanBlock K b ^ q = 1 := jordanBlock_pow_prime_pow p hbq
    have huq : u ^ q - 1 = LinearMap.rTensor (Fin b → K) (jordanBlock K (q + 1) ^ q - 1) := by
      apply TensorProduct.ext'; intro x y
      simp only [u, tensorMap_pow, hbq_pow, LinearMap.sub_apply, TensorProduct.map_tmul,
        Module.End.one_apply, LinearMap.rTensor_tmul, TensorProduct.sub_tmul]
    have hsq : (jordanBlock K (q + 1) ^ q - 1) ^ 2 = 0 := by
      have h1 : jordanBlock K (q + 1) ^ q - 1 = shift K (q + 1) ^ q := by
        have h0 := sub_one_pow_prime_pow p (jordanBlock K (q + 1)) i
        rw [← hq_def] at h0
        rw [← h0]; simp [jordanBlock]
      rw [h1, ← pow_mul]
      calc shift K (q + 1) ^ (q * 2) = shift K (q + 1) ^ ((q + 1) + (q * 2 - (q + 1))) := by
            congr 1; omega
        _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
    have hu2 : (u ^ q - 1) ^ 2 = 0 := by
      rw [huq]
      apply TensorProduct.ext'; intro x y
      simp only [pow_two, Module.End.mul_apply, LinearMap.rTensor_tmul, LinearMap.zero_apply]
      have hx := LinearMap.congr_fun hsq x
      rw [pow_two, Module.End.mul_apply, LinearMap.zero_apply] at hx
      rw [hx, TensorProduct.zero_tmul]
    have hro := square_zero_layer_readoff p i hu2
    have hF_layer : ∀ c d,
        blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) c) d =
        blockCount (TensorProduct.map
          (bottomLayerMap (jordanBlock K (q + 1) ^ q - 1) (jordanBlock K (q + 1))
            (commute_pow_sub_one _ q) c) (jordanBlock K b)) d := by
      intro c d
      have hcomm_r : Commute (LinearMap.rTensor (Fin b → K) (jordanBlock K (q + 1) ^ q - 1)) u := by
        rw [← huq]; exact commute_pow_sub_one u q
      rw [bottomLayerMap_congr_diff huq (commute_pow_sub_one u q) hcomm_r c d,
        blockCount_bottomLayerMap_rTensor (commute_pow_sub_one _ q) (jordanBlock K b) c d]
    have hF2_bc : ∀ k, blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) 2) k =
        blockCount (jordanBlock K b) k := by
      intro k
      rw [hF_layer 2 k]
      have hcongr : ∀ d,
          blockCount (bottomLayerMap (jordanBlock K (q + 1) ^ q - 1) (jordanBlock K (q + 1))
            (commute_pow_sub_one _ q) 2) d = blockCount (jordanBlock K 1) d := by
        intro d
        rw [blockCount_bottomLayerMap_jordanBlock p i (q + 1) 2 d]
        have h1 : min q (q + 1 - (2 - 1) * q) - min q (q + 1 - 2 * q) = 1 := by omega
        rw [h1]
      rw [blockCount_tensor_congr
          ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i 2 _⟩ (isUnipotent_jordanBlock K 1)
          (isUnipotent_jordanBlock K b) (isUnipotent_jordanBlock K b) hcongr (fun _ ↦ rfl) k,
        blockCount_tensor_jordanBlock_one_left]
    have hF1_bc : ∀ k, blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) 1) k =
        blockCount (TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K b)) k := by
      intro k
      rw [hF_layer 1 k]
      have hcongr : ∀ d,
          blockCount (bottomLayerMap (jordanBlock K (q + 1) ^ q - 1) (jordanBlock K (q + 1))
            (commute_pow_sub_one _ q) 1) d = blockCount (jordanBlock K (q - 1)) d := by
        intro d
        rw [blockCount_bottomLayerMap_jordanBlock p i (q + 1) 1 d]
        have h1 : min q (q + 1 - (1 - 1) * q) - min q (q + 1 - 1 * q) = q - 1 := by omega
        rw [h1]
      exact blockCount_tensor_congr
        ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i 1 _⟩ (isUnipotent_jordanBlock K (q - 1))
        (isUnipotent_jordanBlock K b) (isUnipotent_jordanBlock K b) hcongr (fun _ ↦ rfl) k
    by_cases hm0 : m = 0
    · subst hm0
      have hbc0 : blockCount u 0 = 0 := by simp [blockCount]
      change blockCount u 0 = _
      rw [hbc0]
      have h1 : ¬ (0 = q + b) := by omega
      have h2 : ¬ (0 = q) := by omega
      simp [h1, h2]
    · by_cases hmlt : m < q
      · have h3 := hro.2.2.1 m (by omega) hmlt
        rw [← hq_def, hF2_bc (q - m), hF1_bc m, blockCount_jordanBlock K hb1 (q - m),
          blockCount_tensor_jordanBlock_sub_one p hi hb1 hbq m, ← hq_def] at h3
        have hne1 : m ≠ q := by omega
        have hne2 : m ≠ q + b := by omega
        have hiff : q - m = b ↔ b < q ∧ m = q - b := by omega
        simp only [hne1, hne2, ↓reduceIte, add_zero] at h3 ⊢
        dsimp only [u] at h3
        by_cases hcond : q - m = b
        · have hcond' := hiff.mp hcond
          simp only [eq_true hcond, eq_true hcond', ↓reduceIte] at h3
          omega
        · have hcond' : ¬ (b < q ∧ m = q - b) := mt hiff.mpr hcond
          simp only [eq_false hcond, eq_false hcond', ↓reduceIte] at h3
          omega
      · by_cases hmeq : m = q
        · subst hmeq
          have h4 := hro.2.2.2
          rw [← hq_def, hF1_bc q, blockCount_tensor_jordanBlock_sub_one p hi hb1 hbq q,
            ← hq_def] at h4
          have h1 : ¬ (q = q + b) := by omega
          have h2 : ¬ (b < q ∧ q = q - b) := by omega
          simp only [h1, h2, ↓reduceIte, zero_add] at h4 ⊢
          exact h4
        · by_cases hmle2q : m ≤ 2 * q
          · have h2 := hro.2.1 (m - q) (by omega) (by omega)
            rw [← hq_def, show q + (m - q) = m by omega, hF2_bc (m - q),
              blockCount_jordanBlock K hb1 (m - q)] at h2
            rw [h2]
            have hne : m ≠ q := hmeq
            have hiff : m - q = b ↔ m = q + b := by omega
            simp only [hne, ↓reduceIte, add_zero]
            by_cases hc : m = q + b
            · simp [hc]
            · simp [hc, mt hiff.mp hc]
          · rw [hro.1 m (by omega)]
            have h1 : m ≠ q + b := by omega
            have h2 : m ≠ q := by omega
            simp [h1, h2]

private lemma green_recurrence_top_layer (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a b : ℕ} (hi : 1 ≤ i) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 2)
    (hb1 : 1 ≤ b) (hb2 : b < p ^ i) (d : ℕ) :
    let q := p ^ i
    let u := TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K (a * q + b))
    blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) p) d =
      if a = p - 2 then blockCount (jordanBlock K b) d else 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  dsimp only
  set q := p ^ i with hq_def
  have hq2 : 2 ≤ q := by
    have : p ^ 1 ≤ q := Nat.pow_le_pow_right hp.pos hi
    rw [pow_one] at this; omega
  set m := a * q + b
  have hm1 : 1 ≤ m := by omega
  let u := TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K m)
  let E : Module.End K (Fin (q + 1) → K) := shift K (q + 1) ^ q
  let D : Module.End K (Fin m → K) := shift K m ^ q
  have hE_eq : jordanBlock K (q + 1) ^ q - 1 = E := by
    have h0 := sub_one_pow_prime_pow p (jordanBlock K (q + 1)) i
    rw [← hq_def] at h0
    rw [← h0]; simp [jordanBlock, E]
  have hD_eq : jordanBlock K m ^ q - 1 = D := by
    have h0 := sub_one_pow_prime_pow p (jordanBlock K m) i
    rw [← hq_def] at h0
    rw [← h0]; simp [jordanBlock, D]
  have hE2 : E ^ 2 = 0 := by
    dsimp [E]; rw [← pow_mul]
    calc shift K (q + 1) ^ (q * 2) = shift K (q + 1) ^ ((q + 1) + (q * 2 - (q + 1))) := by
          congr 1; omega
      _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
  have hDpm1 : D ^ (p - 1) = 0 := by
    dsimp [D]; rw [← pow_mul]
    have hle : m ≤ q * (p - 1) := by
      have : a + 1 ≤ p - 1 := by omega
      have hmul : (a + 1) * q ≤ (p - 1) * q := Nat.mul_le_mul_right q this
      have hcomm : (p - 1) * q = q * (p - 1) := mul_comm _ _
      have hexp : (a + 1) * q = a * q + q := by ring
      omega
    calc shift K m ^ (q * (p - 1)) = shift K m ^ (m + (q * (p - 1) - m)) := by congr 1; omega
      _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
  let A : Module.End K ((Fin (q + 1) → K) ⊗[K] (Fin m → K)) :=
    TensorProduct.map E (jordanBlock K m ^ q)
  let B : Module.End K ((Fin (q + 1) → K) ⊗[K] (Fin m → K)) :=
    LinearMap.lTensor (Fin (q + 1) → K) D
  have huq_eq : u ^ q - 1 = A + B := by
    apply TensorProduct.ext'; intro x y
    have h1 : jordanBlock K (q + 1) ^ q = 1 + E := eq_add_of_sub_eq' hE_eq
    have h2 : jordanBlock K m ^ q = 1 + D := eq_add_of_sub_eq' hD_eq
    simp only [u, tensorMap_pow, LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply,
      TensorProduct.map_tmul, A, B, LinearMap.lTensor_tmul, h1, h2, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  have hAB_comm : Commute A B := by
    apply TensorProduct.ext'; intro x y
    have h2 : jordanBlock K m ^ q = 1 + D := eq_add_of_sub_eq' hD_eq
    have hcommD : Commute (1 + D) D := (Commute.one_left D).add_left (Commute.refl D)
    have hdy := LinearMap.congr_fun hcommD.eq y
    simp only [Module.End.mul_apply] at hdy ⊢
    simp only [A, B, TensorProduct.map_tmul, LinearMap.lTensor_tmul, h2, hdy]
  have hA2 : A ^ 2 = 0 := by
    apply TensorProduct.ext'; intro x y
    simp only [A, tensorMap_pow, hE2, TensorProduct.map_tmul, LinearMap.zero_apply,
      TensorProduct.zero_tmul]
  have hBpm1 : B ^ (p - 1) = 0 := by
    have hBpow : ∀ k : ℕ, B ^ k = LinearMap.lTensor (Fin (q + 1) → K) (D ^ k) := fun k ↦ by
      induction k with
      | zero => apply TensorProduct.ext'; intro x y; simp [B]
      | succ k ih =>
        apply TensorProduct.ext'; intro x y
        simp [pow_succ, Module.End.mul_apply, ih, B]
    rw [hBpow, hDpm1, LinearMap.lTensor_zero]
  have hup : (u ^ q - 1) ^ p = 0 := by
    rw [huq_eq, hAB_comm.add_pow]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    by_cases hk2 : 2 ≤ k
    · have hAk : A ^ k = 0 := by
        calc A ^ k = A ^ 2 * A ^ (k - 2) := by rw [← pow_add]; congr 1; omega
          _ = 0 := by rw [hA2, zero_mul]
      rw [hAk, zero_mul, zero_mul]
    · have hBk : B ^ (p - k) = 0 := by
        calc B ^ (p - k) = B ^ (p - 1) * B ^ (p - k - (p - 1)) := by
              rw [← pow_add]; congr 1; omega
          _ = 0 := by rw [hBpm1, zero_mul]
      rw [hBk, mul_zero, zero_mul]
  have hupm1 : (u ^ q - 1) ^ (p - 1) =
      (-1 : K) • TensorProduct.map E (D ^ (p - 2)) := by
    have hBpow : ∀ k : ℕ, B ^ k = LinearMap.lTensor (Fin (q + 1) → K) (D ^ k) := fun k ↦ by
      induction k with
      | zero => apply TensorProduct.ext'; intro x y; simp [B]
      | succ k ih =>
        apply TensorProduct.ext'; intro x y
        simp [pow_succ, Module.End.mul_apply, ih, B]
    rw [huq_eq, hAB_comm.add_pow, Finset.sum_eq_single 1]
    · rw [pow_one, Nat.choose_one_right, show p - 1 - 1 = p - 2 by omega, hBpow]
      have hcast : ((p - 1 : ℕ) : Module.End K ((Fin (q + 1) → K) ⊗[K] (Fin m → K))) =
          (-1 : K) • (1 : Module.End K ((Fin (q + 1) → K) ⊗[K] (Fin m → K))) := by
        rw [← Algebra.algebraMap_eq_smul_one,
          ← map_natCast (algebraMap K (Module.End K ((Fin (q + 1) → K) ⊗[K] (Fin m → K)))),
          Nat.cast_sub hp.one_le, CharP.cast_eq_zero K p, Nat.cast_one, zero_sub]
      have hAB1 : A * LinearMap.lTensor (Fin (q + 1) → K) (D ^ (p - 2)) =
          TensorProduct.map E (D ^ (p - 2)) := by
        apply TensorProduct.ext'; intro x y
        have h2 : jordanBlock K m ^ q = 1 + D := eq_add_of_sub_eq' hD_eq
        simp only [Module.End.mul_apply, LinearMap.lTensor_tmul, A, TensorProduct.map_tmul, h2,
          LinearMap.add_apply, Module.End.one_apply]
        have hD0 : D ((D ^ (p - 2)) y) = 0 := by
          rw [← Module.End.mul_apply, ← pow_succ', show p - 2 + 1 = p - 1 by omega, hDpm1]; rfl
        rw [hD0, add_zero]
      rw [hAB1, hcast, mul_smul_comm, mul_one]
    · intro k hk hkne
      rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0; simp [hBpm1]
      · have hk2 : 2 ≤ k := by omega
        have hAk : A ^ k = 0 := by
          calc A ^ k = A ^ 2 * A ^ (k - 2) := by rw [← pow_add]; congr 1; omega
            _ = 0 := by rw [hA2, zero_mul]
        rw [hAk, zero_mul, zero_mul]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  by_cases ha_top : a = p - 2
  · simp only [ha_top, ↓reduceIte]
    have hden_bot : layerDen (u ^ q - 1) p = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨x, hx⟩ hmem
      change x ∈ LinearMap.ker (u ^ q - 1) ⊓ LinearMap.range ((u ^ q - 1) ^ p) at hmem
      rw [hup, LinearMap.range_zero, inf_bot_eq, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hm_eq : m = (p - 2) * q + b := by dsimp [m]; rw [ha_top]
    let pad : (Fin b → K) →ₗ[K] (Fin m → K) :=
      { toFun := fun v j ↦ if h : j.1 < b then v ⟨j.1, h⟩ else 0
        map_add' := fun v₁ v₂ ↦ funext fun j ↦ by by_cases h : j.1 < b <;> simp [h]
        map_smul' := fun r v ↦ funext fun j ↦ by by_cases h : j.1 < b <;> simp [h] }
    have hDpm2_eq : D ^ (p - 2) = shift K m ^ ((p - 2) * q) := by
      dsimp [D]; rw [← pow_mul, mul_comm]
    have hpad_mem : ∀ v : Fin b → K,
        (Pi.single (⟨0, by omega⟩ : Fin (q + 1)) (1 : K) : Fin (q + 1) → K) ⊗ₜ[K] pad v ∈
          layerNum (u ^ q - 1) p := by
      intro v
      let vShift : Fin m → K := fun j ↦
        if h : (p - 2) * q ≤ j.1 then v ⟨j.1 - (p - 2) * q, by omega⟩ else 0
      have hDv : (D ^ (p - 2)) vShift = pad v := by
        rw [hDpm2_eq]
        funext j
        rw [shift_pow_apply]
        dsimp only [pad, LinearMap.coe_mk, AddHom.coe_mk, vShift]
        by_cases hj : j.1 < b
        · have h1 : j.1 + (p - 2) * q < m := by omega
          have h2 : (p - 2) * q ≤ j.1 + (p - 2) * q := by omega
          simp only [hj, h1, h2, ↓reduceDIte]
          exact congrArg v (Fin.ext (by dsimp; omega))
        · have h1 : ¬ j.1 + (p - 2) * q < m := by omega
          simp only [hj, h1, ↓reduceDIte]
      have hEq : E (Pi.single ⟨q, by omega⟩ 1) =
          (Pi.single (⟨0, by omega⟩ : Fin (q + 1)) (1 : K) : Fin (q + 1) → K) := by
        funext j; dsimp [E]; rw [shift_pow_apply]
        by_cases hj : j.1 + q < q + 1
        · have hj0 : j = 0 := Fin.ext (by dsimp; omega)
          have hq1 : (⟨j.1 + q, hj⟩ : Fin (q + 1)) = ⟨q, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hj, ↓reduceDIte]
          rw [hq1, hj0, Pi.single_eq_same (M := fun _ : Fin (q + 1) ↦ K),
            Pi.single_eq_same (M := fun _ : Fin (q + 1) ↦ K)]
        · have hj0 : j ≠ 0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hj, ↓reduceDIte]
          rw [Pi.single_eq_of_ne (M := fun _ : Fin (q + 1) ↦ K) hj0 1]
      have hrange :
          (Pi.single (⟨0, by omega⟩ : Fin (q + 1)) (1 : K) : Fin (q + 1) → K) ⊗ₜ[K] pad v ∈
            LinearMap.range ((u ^ q - 1) ^ (p - 1)) := by
        refine ⟨(-1 : K) • ((Pi.single ⟨q, by omega⟩ 1 : Fin (q + 1) → K) ⊗ₜ[K] vShift), ?_⟩
        rw [hupm1, map_smul, LinearMap.smul_apply, smul_smul, neg_mul_neg, one_mul, one_smul,
          TensorProduct.map_tmul, hEq, hDv]
      refine ⟨?_, hrange⟩
      obtain ⟨w, hw⟩ := hrange
      change (u ^ q - 1) _ = 0
      rw [← hw, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hp.one_le, hup]
      rfl
    let ψ : (Fin b → K) →ₗ[K] BottomLayer (u ^ q - 1) p :=
      { toFun := fun v ↦ Submodule.Quotient.mk ⟨Pi.single ⟨0, by omega⟩ 1 ⊗ₜ[K] pad v, hpad_mem v⟩
        map_add' := fun v₁ v₂ ↦ by
          rw [← Submodule.Quotient.mk_add]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp [TensorProduct.tmul_add]))
        map_smul' := fun r v ↦ by
          simp only [RingHom.id_apply]
          rw [← Submodule.Quotient.mk_smul]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp [TensorProduct.tmul_smul])) }
    let invBil : (Fin (q + 1) → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin b → K) :=
      { toFun := fun x ↦
          { toFun := fun y j ↦ x ⟨0, by omega⟩ * y ⟨j.1, by omega⟩
            map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
            map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [mul_assoc] }
    let invMap : ((Fin (q + 1) → K) ⊗[K] (Fin m → K)) →ₗ[K] (Fin b → K) := TensorProduct.lift invBil
    have hinv_left : ∀ v : Fin b → K,
        invMap ((Pi.single (⟨0, by omega⟩ : Fin (q + 1)) (1 : K) : Fin (q + 1) → K) ⊗ₜ[K] pad v) =
          v := fun v ↦ by
      funext j
      simp [invMap, invBil, pad, j.2]
    have hψ_inj : Function.Injective ψ := by
      intro v₁ v₂ h
      have h0 : ψ (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
      change Submodule.Quotient.mk _ = 0 at h0
      rw [Submodule.Quotient.mk_eq_zero, hden_bot, Submodule.mem_bot] at h0
      have hv0 : (Pi.single (⟨0, by omega⟩ : Fin (q + 1)) (1 : K) : Fin (q + 1) → K) ⊗ₜ[K]
          pad (v₁ - v₂) = 0 := by simpa using congrArg Subtype.val h0
      have := congrArg invMap hv0
      rw [hinv_left, map_zero] at this
      exact sub_eq_zero.mp this
    have hψ_surj : Function.Surjective ψ := by
      have hz' : ∀ z, ∃ v : Fin b → K, ((u ^ q - 1) ^ (p - 1)) z =
          (Pi.single (⟨0, by omega⟩ : Fin (q + 1)) (1 : K) : Fin (q + 1) → K) ⊗ₜ[K] pad v := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul x₁ y₁ =>
          rw [hupm1, LinearMap.smul_apply, TensorProduct.map_tmul]
          have hEx : E x₁ = x₁ ⟨q, by omega⟩ •
              (Pi.single (⟨0, by omega⟩ : Fin (q + 1)) (1 : K) : Fin (q + 1) → K) := by
            funext j; dsimp [E]; rw [shift_pow_apply]
            by_cases hj : j.1 + q < q + 1
            · have hj0 : j = 0 := Fin.ext (by dsimp; omega)
              have hq1 : (⟨j.1 + q, hj⟩ : Fin (q + 1)) = ⟨q, by omega⟩ := Fin.ext (by dsimp; omega)
              simp only [hj, ↓reduceDIte]
              rw [hq1, hj0, Pi.single_eq_same (M := fun _ : Fin (q + 1) ↦ K), mul_one]
            · have hj0 : j ≠ 0 := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              simp only [hj, ↓reduceDIte]
              rw [Pi.single_eq_of_ne (M := fun _ : Fin (q + 1) ↦ K) hj0 1, mul_zero]
          let v0 : Fin b → K := fun j ↦
            (-x₁ ⟨q, by omega⟩) * y₁ ⟨j.1 + (p - 2) * q, by omega⟩
          refine ⟨v0, ?_⟩
          rw [hEx, TensorProduct.smul_tmul, ← TensorProduct.tmul_smul]
          congr 1
          rw [hDpm2_eq]
          funext j
          simp only [Pi.smul_apply, smul_eq_mul, shift_pow_apply, pad, LinearMap.coe_mk,
            AddHom.coe_mk, v0]
          by_cases hj : j.1 < b
          · have h1 : j.1 + (p - 2) * q < m := by omega
            simp only [hj, h1, ↓reduceDIte]; ring
          · have h1 : ¬ j.1 + (p - 2) * q < m := by omega
            simp only [hj, h1, ↓reduceDIte, mul_zero]
        | add z₁ z₂ h₁ h₂ =>
          obtain ⟨v₁, hv₁⟩ := h₁
          obtain ⟨v₂, hv₂⟩ := h₂
          refine ⟨v₁ + v₂, ?_⟩
          rw [map_add, hv₁, hv₂, map_add, TensorProduct.tmul_add]
      intro w
      rcases Submodule.Quotient.mk_surjective _ w with ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨z, hz⟩ := hx.2
      obtain ⟨v, hv⟩ := hz' z
      refine ⟨v, ?_⟩
      change Submodule.Quotient.mk (⟨_, hpad_mem v⟩ : layerNum (u ^ q - 1) p) =
        Submodule.Quotient.mk ⟨x, hx⟩
      congr 1; apply Subtype.ext; exact hv.symm.trans hz
    let eψ : (Fin b → K) ≃ₗ[K] BottomLayer (u ^ q - 1) p :=
      LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
    have heψ : ∀ v, eψ (jordanBlock K b v) =
        bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) p (eψ v) := fun v ↦ by
      change Submodule.Quotient.mk ⟨_, _⟩ =
        bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) p
          (Submodule.Quotient.mk ⟨_, _⟩)
      rw [bottomLayerMap_mkQ]
      congr 1; apply Subtype.ext
      change Pi.single ⟨0, by omega⟩ 1 ⊗ₜ[K] pad (jordanBlock K b v) =
        jordanBlock K (q + 1) (Pi.single ⟨0, by omega⟩ 1) ⊗ₜ[K] jordanBlock K m (pad v)
      have hj0 : jordanBlock K (q + 1)
          (Pi.single (⟨0, by omega⟩ : Fin (q + 1)) (1 : K) : Fin (q + 1) → K) =
          Pi.single ⟨0, by omega⟩ 1 := by
        funext j; simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply]
        rw [shift_apply_val]
        split_ifs with hj
        · have hne : (⟨j.1 + 1, hj⟩ : Fin (q + 1)) ≠ ⟨0, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Pi.single_eq_of_ne (M := fun _ : Fin (q + 1) ↦ K) hne 1, add_zero]
        · rw [add_zero]
      have hpad_jb : jordanBlock K m (pad v) = pad (jordanBlock K b v) := by
        funext j
        simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
          shift_apply_val, pad, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hj : j.1 < b
        · by_cases hj1 : j.1 + 1 < b
          · have hjm : j.1 + 1 < m := by omega
            simp only [hj, hj1, hjm, ↓reduceDIte]
          · by_cases hjm : j.1 + 1 < m
            · simp only [hj, hj1, hjm, ↓reduceDIte, add_zero]
            · simp only [hj, hj1, hjm, ↓reduceDIte, add_zero]
        · by_cases hjm : j.1 + 1 < m
          · have hj1 : ¬ j.1 + 1 < b := by omega
            simp only [hj, hj1, hjm, ↓reduceDIte, add_zero]
          · simp only [hj, hjm, ↓reduceDIte, add_zero]
      rw [hj0, hpad_jb]
    exact (blockCount_conj' _ _ eψ heψ d).symm
  · simp only [ha_top, ↓reduceIte]
    have hDpm2_zero : D ^ (p - 2) = 0 := by
      dsimp [D]; rw [← pow_mul]
      have hle : m ≤ q * (p - 2) := by
        have : a + 1 ≤ p - 2 := by omega
        have hmul : (a + 1) * q ≤ (p - 2) * q := Nat.mul_le_mul_right q this
        have hcomm : (p - 2) * q = q * (p - 2) := mul_comm _ _
        have hexp : (a + 1) * q = a * q + q := by ring
        omega
      calc shift K m ^ (q * (p - 2)) = shift K m ^ (m + (q * (p - 2) - m)) := by congr 1; omega
        _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
    have hpow_zero : (u ^ q - 1) ^ (p - 1) = 0 := by
      rw [hupm1, hDpm2_zero]
      apply TensorProduct.ext'; intro x y; simp
    have hsub : Subsingleton (BottomLayer (u ^ q - 1) p) := by
      refine ⟨fun x y ↦ ?_⟩
      rcases Submodule.Quotient.mk_surjective _ x with ⟨u₁, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ y with ⟨u₂, rfl⟩
      have h0 : ∀ w : layerNum (u ^ q - 1) p, w = 0 := fun w ↦ by
        obtain ⟨z, hz⟩ := w.2.2
        rw [hpow_zero, LinearMap.zero_apply] at hz
        exact Subtype.ext hz.symm
      rw [h0 u₁, h0 u₂]
    exact blockCount_of_subsingleton _ d

private lemma prodMap_sub_one_pow_eq_zero {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {f : Module.End K A} {g : Module.End K B} (k : ℕ)
    (hf : (f - 1) ^ k = 0) (hg : (g - 1) ^ k = 0) :
    (LinearMap.prodMap f g - 1) ^ k = 0 := by
  have hp_act : ∀ (n : ℕ) (x : A × B),
      ((LinearMap.prodMap f g - 1) ^ n) x = (((f - 1) ^ n) x.1, ((g - 1) ^ n) x.2) := fun n ↦ by
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      change ((LinearMap.prodMap f g - 1) ^ n) ((LinearMap.prodMap f g - 1) x) = _
      rw [ih]; rfl
  apply LinearMap.ext; intro x; rw [hp_act, hf, hg]; rfl

private lemma prodMap_pow_eq {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (f : Module.End K A) (g : Module.End K B) (k : ℕ) :
    LinearMap.prodMap f g ^ k = LinearMap.prodMap (f ^ k) (g ^ k) := by
  induction k with
  | zero => apply LinearMap.ext; rintro ⟨x, y⟩; rfl
  | succ k ih =>
    apply LinearMap.ext; rintro ⟨x, y⟩
    change (LinearMap.prodMap f g ^ k) (f x, g y) = _
    rw [ih]; rfl

private lemma blockCount_jordanBlock_ite {P : Prop} [Decidable P] (m n d : ℕ) :
    blockCount (jordanBlock K (if P then m else n)) d =
      if P then blockCount (jordanBlock K m) d else blockCount (jordanBlock K n) d := by
  by_cases h : P
  · rw [show (if P then m else n) = m by simp [h]]; simp [h]
  · rw [show (if P then m else n) = n by simp [h]]; simp [h]

private lemma green_layer_v2_len {q a b c : ℕ} (hb2 : b < q) (hc1 : 1 ≤ c) :
    min q ((a + 1) * q + b - (c - 1) * q) - min q ((a + 1) * q + b - c * q) =
      if c = a + 1 then q - b else if c = a + 2 then b else 0 := by
  by_cases h1 : c = a + 1
  · subst c
    have hexp : (a + 1) * q = a * q + q := by ring
    simp only [↓reduceIte, Nat.add_sub_cancel]; omega
  · by_cases h2 : c = a + 2
    · subst c
      have hexp1 : (a + 2 - 1) * q = (a + 1) * q := by congr 1
      have hexp2 : (a + 2) * q = (a + 1) * q + q := by ring
      simp only [h1, ↓reduceIte, hexp1, hexp2]; omega
    · simp only [h1, h2, ↓reduceIte]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hle : c ≤ a := by omega
        have hm1 : c * q ≤ a * q := Nat.mul_le_mul_right q hle
        have hm2 : (c - 1) * q ≤ c * q := Nat.mul_le_mul_right q (Nat.sub_le c 1)
        have hexp : (a + 1) * q = a * q + q := by ring
        omega
      · have hge : a + 3 ≤ c := by omega
        have hm1 : (a + 2) * q ≤ (c - 1) * q := Nat.mul_le_mul_right q (by omega)
        have hm2 : (c - 1) * q ≤ c * q := Nat.mul_le_mul_right q (Nat.sub_le c 1)
        have hexp : (a + 2) * q = (a + 1) * q + q := by ring
        omega

private lemma green_layer_v3_len {q a b c : ℕ} (ha1 : 1 ≤ a) (hb2 : b < q) (hc1 : 1 ≤ c) :
    min q ((a - 1) * q + b - (c - 1) * q) - min q ((a - 1) * q + b - c * q) =
      if a ≥ 2 ∧ c = a - 1 then q - b else if c = a then b else 0 := by
  by_cases h1 : a ≥ 2 ∧ c = a - 1
  · simp only [eq_true h1, ↓reduceIte]
    rw [h1.2]
    have hexp : (a - 1 - 1) * q + q = (a - 1) * q := by
      have : (a - 1 - 1 + 1) * q = (a - 1) * q := by rw [Nat.sub_add_cancel (by omega)]
      linarith
    omega
  · by_cases h2 : c = a
    · subst c
      simp only [eq_false h1, ↓reduceIte]
      have hexp : (a - 1) * q + q = a * q := by
        have : (a - 1 + 1) * q = a * q := by rw [Nat.sub_add_cancel ha1]
        linarith
      omega
    · simp only [eq_false h1, eq_false h2, ↓reduceIte]
      by_cases hlt : c < a
      · have hle : c ≤ a - 2 := by omega
        have hm1 : c * q ≤ (a - 2) * q := Nat.mul_le_mul_right q hle
        have hm2 : (c - 1) * q ≤ c * q := Nat.mul_le_mul_right q (Nat.sub_le c 1)
        have hexp : (a - 2) * q + q = (a - 1) * q := by
          have : (a - 2 + 1) * q = (a - 1) * q := by congr 1; omega
          linarith
        omega
      · have hge : a + 1 ≤ c := by omega
        have hm1 : a * q ≤ (c - 1) * q := Nat.mul_le_mul_right q (by omega)
        have hm2 : (c - 1) * q ≤ c * q := Nat.mul_le_mul_right q (Nat.sub_le c 1)
        have hexp : (a - 1) * q + q = a * q := by
          have : (a - 1 + 1) * q = a * q := by rw [Nat.sub_add_cancel ha1]
          linarith
        omega

private lemma green_recurrence_lower_layer (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a b c : ℕ} (hi : 1 ≤ i) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 2)
    (hb1 : 1 ≤ b) (hb2 : b < p ^ i) (hc1 : 1 ≤ c) (hcp1 : c ≤ p - 1) (d : ℕ) :
    let q := p ^ i
    let m := a * q + b
    let u := TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K m)
    let v₁ := TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K m)
    let v₂ := jordanBlock K ((a + 1) * q + b)
    let v₃ := jordanBlock K ((a - 1) * q + b)
    blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) c) d =
      blockCount (bottomLayerMap (v₁ ^ q - 1) v₁ (commute_pow_sub_one v₁ q) c) d +
      blockCount (bottomLayerMap (v₂ ^ q - 1) v₂ (commute_pow_sub_one v₂ q) c) d +
      blockCount (bottomLayerMap (v₃ ^ q - 1) v₃ (commute_pow_sub_one v₃ q) c) d := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  dsimp only
  set q := p ^ i with hq_def
  have hq2 : 2 ≤ q := by
    have : p ^ 1 ≤ q := Nat.pow_le_pow_right hp.pos hi
    rw [pow_one] at this; omega
  set m := a * q + b
  let u := TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K m)
  let v₁ := TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K m)
  let v₂ := jordanBlock K ((a + 1) * q + b)
  let v₃ := jordanBlock K ((a - 1) * q + b)
  have hq1_p : (jordanBlock K (q + 1) ^ q - 1) ^ p = 0 := by
    have h1 : jordanBlock K (q + 1) ^ q - 1 = shift K (q + 1) ^ q := by
      have h0 := sub_one_pow_prime_pow p (jordanBlock K (q + 1)) i
      rw [← hq_def] at h0
      rw [← h0]; simp [jordanBlock]
    rw [h1, ← pow_mul]
    have hle : q + 1 ≤ q * p := by
      have : q * 2 ≤ q * p := Nat.mul_le_mul_left q (by omega)
      omega
    calc shift K (q + 1) ^ (q * p) = shift K (q + 1) ^ ((q + 1) + (q * p - (q + 1))) := by
          congr 1; omega
      _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
  have hqm1_0 : jordanBlock K (q - 1) ^ q - 1 = 0 := by
    rw [jordanBlock_pow_prime_pow p (by omega : q - 1 ≤ q), sub_self]
  have hm_p : (jordanBlock K m ^ q - 1) ^ p = 0 := by
    have h1 : jordanBlock K m ^ q - 1 = shift K m ^ q := by
      have h0 := sub_one_pow_prime_pow p (jordanBlock K m) i
      rw [← hq_def] at h0
      rw [← h0]; simp [jordanBlock]
    rw [h1, ← pow_mul]
    have hle : m ≤ q * p := by
      have : a + 1 ≤ p := by omega
      have hmul : (a + 1) * q ≤ p * q := Nat.mul_le_mul_right q this
      have hcomm : p * q = q * p := mul_comm _ _
      have hexp : (a + 1) * q = a * q + q := by ring
      omega
    calc shift K m ^ (q * p) = shift K m ^ (m + (q * p - m)) := by congr 1; omega
      _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
  have hu_td :
      u ^ q - 1 = tensorDiff (jordanBlock K (q + 1) ^ q - 1) (jordanBlock K m ^ q - 1) :=
    tensorMap_pow_sub_one_eq_tensorDiff q _ _
  have hv₁_td :
      v₁ ^ q - 1 = tensorDiff (jordanBlock K (q - 1) ^ q - 1) (jordanBlock K m ^ q - 1) :=
    tensorMap_pow_sub_one_eq_tensorDiff q _ _
  have hu_bl := blockCount_bottomLayerMap_tensor p hq1_p hm_p
    (commute_pow_sub_one (jordanBlock K (q + 1)) q)
    (commute_pow_sub_one (jordanBlock K m) q) hc1 hcp1 d
  have hv₁_bl := blockCount_bottomLayerMap_tensor p (by rw [hqm1_0, zero_pow hp.ne_zero]) hm_p
    (commute_pow_sub_one (jordanBlock K (q - 1)) q)
    (commute_pow_sub_one (jordanBlock K m) q) hc1 hcp1 d
  rw [bottomLayerMap_congr_diff hu_td (commute_pow_sub_one u q)
        (commute_tensorDiff_tensorMap (commute_pow_sub_one _ q) (commute_pow_sub_one _ q)) c d,
    hu_bl,
    bottomLayerMap_congr_diff hv₁_td (commute_pow_sub_one v₁ q)
        (commute_tensorDiff_tensorMap (commute_pow_sub_one _ q) (commute_pow_sub_one _ q)) c d,
    hv₁_bl]
  have hFq1_zero : ∀ r, 3 ≤ r →
      Subsingleton (BottomLayer (jordanBlock K (q + 1) ^ q - 1) r) := by
    intro r hr
    have hsq : (jordanBlock K (q + 1) ^ q - 1) ^ 2 = 0 := by
      have h0 : jordanBlock K (q + 1) ^ q - 1 = shift K (q + 1) ^ q := by
        have h0' := sub_one_pow_prime_pow p (jordanBlock K (q + 1)) i
        rw [← hq_def] at h0'
        rw [← h0']; simp [jordanBlock]
      rw [h0, ← pow_mul]
      calc shift K (q + 1) ^ (q * 2) = shift K (q + 1) ^ ((q + 1) + (q * 2 - (q + 1))) := by
            congr 1; omega
        _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
    have hr0 : (jordanBlock K (q + 1) ^ q - 1) ^ (r - 1) = 0 := by
      calc (jordanBlock K (q + 1) ^ q - 1) ^ (r - 1)
          = (jordanBlock K (q + 1) ^ q - 1) ^ 2 *
            (jordanBlock K (q + 1) ^ q - 1) ^ (r - 1 - 2) := by rw [← pow_add]; congr 1; omega
        _ = 0 := by rw [hsq, zero_mul]
    refine ⟨fun x y ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ x with ⟨u₁, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨u₂, rfl⟩
    have h0 : ∀ w : layerNum (jordanBlock K (q + 1) ^ q - 1) r, w = 0 := fun w ↦ by
      obtain ⟨z, hz⟩ := w.2.2; rw [hr0, LinearMap.zero_apply] at hz; exact Subtype.ext hz.symm
    rw [h0 u₁, h0 u₂]
  have hFqm1_zero : ∀ r, 2 ≤ r →
      Subsingleton (BottomLayer (jordanBlock K (q - 1) ^ q - 1) r) := by
    intro r hr
    refine ⟨fun x y ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ x with ⟨u₁, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨u₂, rfl⟩
    have hr0 : (jordanBlock K (q - 1) ^ q - 1) ^ (r - 1) = 0 := by
      rw [hqm1_0, zero_pow (by omega)]
    have h0 : ∀ w : layerNum (jordanBlock K (q - 1) ^ q - 1) r, w = 0 := fun w ↦ by
      obtain ⟨z, hz⟩ := w.2.2; rw [hr0, LinearMap.zero_apply] at hz; exact Subtype.ext hz.symm
    rw [h0 u₁, h0 u₂]
  have hsub12 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (p - 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
  have hsub1 : ({1} : Finset ℕ) ⊆ Finset.Icc 1 (p - 1) := by
    intro x hx; simp only [Finset.mem_singleton] at hx; rw [Finset.mem_Icc]; omega
  conv_lhs =>
    rw [← Finset.sum_subset hsub12 (fun r hr hnot ↦ by
      rw [Finset.mem_Icc] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have := hFq1_zero r (by omega)
      have : Subsingleton (BottomLayer (jordanBlock K (q + 1) ^ q - 1) r ⊗[K]
          BottomLayer (jordanBlock K m ^ q - 1) s) :=
        ⟨fun x y ↦ by
          have hz : ∀ t : BottomLayer (jordanBlock K (q + 1) ^ q - 1) r ⊗[K]
              BottomLayer (jordanBlock K m ^ q - 1) s, t = 0 := fun t ↦ by
            induction t using TensorProduct.inductionOn with
            | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
            | add u v hu hv => rw [hu, hv, add_zero]
          rw [hz x, hz y]⟩
      rw [blockCount_of_subsingleton _ d, mul_zero]),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  conv_rhs =>
    rw [← Finset.sum_subset hsub1 (fun r hr hnot ↦ by
      rw [Finset.mem_Icc] at hr; simp only [Finset.mem_singleton] at hnot
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have := hFqm1_zero r (by omega)
      have : Subsingleton (BottomLayer (jordanBlock K (q - 1) ^ q - 1) r ⊗[K]
          BottomLayer (jordanBlock K m ^ q - 1) s) :=
        ⟨fun x y ↦ by
          have hz : ∀ t : BottomLayer (jordanBlock K (q - 1) ^ q - 1) r ⊗[K]
              BottomLayer (jordanBlock K m ^ q - 1) s, t = 0 := fun t ↦ by
            induction t using TensorProduct.inductionOn with
            | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
            | add u v hu hv => rw [hu, hv, add_zero]
          rw [hz x, hz y]⟩
      rw [blockCount_of_subsingleton _ d, mul_zero]),
    Finset.sum_singleton]
  have hF1_eq : (∑ s ∈ Finset.Icc 1 (p - 1),
      blockCount (TensorProduct.map (jordanBlock K 1) (jordanBlock K s)) c *
      blockCount (TensorProduct.map
        (bottomLayerMap (jordanBlock K (q + 1) ^ q - 1) (jordanBlock K (q + 1))
          (commute_pow_sub_one _ q) 1)
        (bottomLayerMap (jordanBlock K m ^ q - 1) (jordanBlock K m)
          (commute_pow_sub_one _ q) s)) d) =
    (∑ s ∈ Finset.Icc 1 (p - 1),
      blockCount (TensorProduct.map (jordanBlock K 1) (jordanBlock K s)) c *
      blockCount (TensorProduct.map
        (bottomLayerMap (jordanBlock K (q - 1) ^ q - 1) (jordanBlock K (q - 1))
          (commute_pow_sub_one _ q) 1)
        (bottomLayerMap (jordanBlock K m ^ q - 1) (jordanBlock K m)
          (commute_pow_sub_one _ q) s)) d) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine blockCount_tensor_congr
      ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i 1 _⟩
      ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i 1 _⟩
      ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i s _⟩
      ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i s _⟩
      (fun t ↦ by
        rw [blockCount_bottomLayerMap_jordanBlock p i (q + 1) 1 t,
          blockCount_bottomLayerMap_jordanBlock p i (q - 1) 1 t, ← hq_def]
        have h1 : min q (q + 1 - (1 - 1) * q) - min q (q + 1 - 1 * q) = q - 1 := by omega
        have h2 : min q (q - 1 - (1 - 1) * q) - min q (q - 1 - 1 * q) = q - 1 := by omega
        rw [h1, h2])
      (fun _ ↦ rfl) d
  rw [hF1_eq, add_assoc]
  congr 1
  have hF2_sum : (∑ s ∈ Finset.Icc 1 (p - 1),
      blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K s)) c *
      blockCount (TensorProduct.map
        (bottomLayerMap (jordanBlock K (q + 1) ^ q - 1) (jordanBlock K (q + 1))
          (commute_pow_sub_one _ q) 2)
        (bottomLayerMap (jordanBlock K m ^ q - 1) (jordanBlock K m)
          (commute_pow_sub_one _ q) s)) d) =
      blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K a)) c *
        blockCount (jordanBlock K (q - b)) d +
      blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K (a + 1))) c *
        blockCount (jordanBlock K b) d := by
    have hsub_aa1 : ({a, a + 1} : Finset ℕ) ⊆ Finset.Icc 1 (p - 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
    have hFm : ∀ s, 1 ≤ s → s ≤ p - 1 →
        blockCount (TensorProduct.map
          (bottomLayerMap (jordanBlock K (q + 1) ^ q - 1) (jordanBlock K (q + 1))
            (commute_pow_sub_one _ q) 2)
          (bottomLayerMap (jordanBlock K m ^ q - 1) (jordanBlock K m)
            (commute_pow_sub_one _ q) s)) d =
        blockCount (jordanBlock K (min q (m - (s - 1) * q) - min q (m - s * q))) d := by
      intro s _ _
      rw [blockCount_tensor_congr
          ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i 2 _⟩ (isUnipotent_jordanBlock K 1)
          ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i s _⟩
          ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i s _⟩
          (fun t ↦ by
            rw [blockCount_bottomLayerMap_jordanBlock p i (q + 1) 2 t, ← hq_def]
            have h1 : min q (q + 1 - (2 - 1) * q) - min q (q + 1 - 2 * q) = 1 := by omega
            rw [h1])
          (fun _ ↦ rfl) d,
        blockCount_tensor_jordanBlock_one_left,
        blockCount_bottomLayerMap_jordanBlock p i m s d, ← hq_def]
    rw [← Finset.sum_subset hsub_aa1 (fun s hs hnot ↦ by
        rw [Finset.mem_Icc] at hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hFm s hs.1 hs.2]
        have h0 : min q (m - (s - 1) * q) - min q (m - s * q) = 0 := by
          rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
          · have hsle : s ≤ a - 1 := by omega
            have h1 : s * q ≤ (a - 1) * q := Nat.mul_le_mul_right q hsle
            have h2 : (a - 1) * q + q = a * q := by
              have : (a - 1 + 1) * q = a * q := by rw [Nat.sub_add_cancel ha1]
              linarith
            have h3 : (s - 1) * q ≤ s * q := Nat.mul_le_mul_right q (Nat.sub_le s 1)
            dsimp [m]; omega
          · have hsge : a + 2 ≤ s := by omega
            have h1 : (a + 1) * q ≤ (s - 1) * q := Nat.mul_le_mul_right q (by omega)
            have h2 : (a + 1) * q = a * q + q := by ring
            have h3 : (s - 1) * q ≤ s * q := Nat.mul_le_mul_right q (Nat.sub_le s 1)
            dsimp [m]; omega
        rw [h0, blockCount_of_subsingleton (jordanBlock K 0) d, mul_zero]),
      Finset.sum_pair (by omega : a ≠ a + 1),
      hFm a ha1 (by omega), hFm (a + 1) (by omega) (by omega)]
    have h1 : min q (m - (a - 1) * q) - min q (m - a * q) = q - b := by
      have hsub : (a - 1) * q + q = a * q := by
        have : (a - 1 + 1) * q = a * q := by rw [Nat.sub_add_cancel ha1]
        linarith
      dsimp [m]; omega
    have h2 : min q (m - (a + 1 - 1) * q) - min q (m - (a + 1) * q) = b := by
      have hmul : (a + 1) * q = a * q + q := by ring
      dsimp [m]; omega
    rw [h1, h2]
  rw [hF2_sum,
    blockCount_bottomLayerMap_jordanBlock p i ((a + 1) * q + b) c d,
    blockCount_bottomLayerMap_jordanBlock p i ((a - 1) * q + b) c d,
    ← hq_def,
    blockCount_tensor_jordanBlock_two_le_prime p ha1 (by omega) c,
    blockCount_tensor_jordanBlock_two_le_prime p (by omega : 1 ≤ a + 1) (by omega) c]
  have hane : a ≠ p := by omega
  have ha1ne : a + 1 ≠ p := by omega
  simp only [hane, ha1ne, ↓reduceIte]
  rw [green_layer_v2_len hb2 hc1, green_layer_v3_len ha1 hb2 hc1]
  simp only [blockCount_jordanBlock_ite, blockCount_of_subsingleton (jordanBlock K 0) d]
  have ha1_ge2 : a + 1 ≥ 2 := by omega
  have ha1_sub : a + 1 - 1 = a := Nat.add_sub_cancel a 1
  have ha1_add : a + 1 + 1 = a + 2 := rfl
  simp only [ha1_ge2, true_and, ha1_sub, ha1_add]
  split_ifs <;> omega

/-- **Unconditional Green's Recurrence Modulo `I_p`** (`papers/oddp-parity-note/oddp-parity-note.md`
§3, `a392de0`): for any prime `p`, `i ≥ 1`, `q = p^i`, `1 ≤ a ≤ p - 2`, and `1 ≤ b < q`:
`J_{q+1} ⊗ J_{aq+b} ≡ (J_{q-1} ⊗ J_{aq+b}) ⊕ J_{(a+1)q+b} ⊕ J_{(a-1)q+b} (mod I_p)`. -/
theorem green_recurrence_mod_Ip (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a b : ℕ} (hi : 1 ≤ i) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 2)
    (hb1 : 1 ≤ b) (hb2 : b < p ^ i) :
    SameModIp p
      (TensorProduct.map (jordanBlock K (p ^ i + 1)) (jordanBlock K (a * p ^ i + b)))
      (LinearMap.prodMap
        (TensorProduct.map (jordanBlock K (p ^ i - 1)) (jordanBlock K (a * p ^ i + b)))
        (LinearMap.prodMap
          (jordanBlock K ((a + 1) * p ^ i + b))
          (jordanBlock K ((a - 1) * p ^ i + b)))) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  set q := p ^ i with hq_def
  have hq2 : 2 ≤ q := by
    have : p ^ 1 ≤ q := Nat.pow_le_pow_right hp.pos hi
    rw [pow_one] at this; omega
  set m := a * q + b
  let u := TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K m)
  let v₁ := TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K m)
  let v₂ := jordanBlock K ((a + 1) * q + b)
  let v₃ := jordanBlock K ((a - 1) * q + b)
  let v := LinearMap.prodMap v₁ (LinearMap.prodMap v₂ v₃)
  have hq1_p : (jordanBlock K (q + 1) ^ q - 1) ^ p = 0 := by
    have h1 : jordanBlock K (q + 1) ^ q - 1 = shift K (q + 1) ^ q := by
      have h0 := sub_one_pow_prime_pow p (jordanBlock K (q + 1)) i
      rw [← hq_def] at h0
      rw [← h0]; simp [jordanBlock]
    rw [h1, ← pow_mul]
    have hle : q + 1 ≤ q * p := by
      have : q * 2 ≤ q * p := Nat.mul_le_mul_left q (by omega)
      omega
    calc shift K (q + 1) ^ (q * p) = shift K (q + 1) ^ ((q + 1) + (q * p - (q + 1))) := by
          congr 1; omega
      _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
  have hqm1_0 : jordanBlock K (q - 1) ^ q - 1 = 0 := by
    rw [jordanBlock_pow_prime_pow p (by omega : q - 1 ≤ q), sub_self]
  have hm_p : (jordanBlock K m ^ q - 1) ^ p = 0 := by
    have h1 : jordanBlock K m ^ q - 1 = shift K m ^ q := by
      have h0 := sub_one_pow_prime_pow p (jordanBlock K m) i
      rw [← hq_def] at h0
      rw [← h0]; simp [jordanBlock]
    rw [h1, ← pow_mul]
    have hle : m ≤ q * p := by
      have : a + 1 ≤ p := by omega
      have hmul : (a + 1) * q ≤ p * q := Nat.mul_le_mul_right q this
      have hcomm : p * q = q * p := mul_comm _ _
      have hexp : (a + 1) * q = a * q + q := by ring
      omega
    calc shift K m ^ (q * p) = shift K m ^ (m + (q * p - m)) := by congr 1; omega
      _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
  have hu_pow : (u - 1) ^ (p * q) = 0 := by
    rw [mul_comm, pow_mul, sub_one_pow_prime_pow p u i,
      tensorMap_pow_sub_one_eq_tensorDiff q (jordanBlock K (q + 1)) (jordanBlock K m)]
    exact tensorDiff_pow_prime p hq1_p hm_p
  have hv₁_pow : (v₁ - 1) ^ (p * q) = 0 := by
    rw [mul_comm, pow_mul, sub_one_pow_prime_pow p v₁ i,
      tensorMap_pow_sub_one_eq_tensorDiff q (jordanBlock K (q - 1)) (jordanBlock K m)]
    exact tensorDiff_pow_prime p (by rw [hqm1_0, zero_pow hp.ne_zero]) hm_p
  have hv₂_pow : (v₂ - 1) ^ (p * q) = 0 := by
    have hle : (a + 1) * q + b ≤ p * q := by
      have : a + 2 ≤ p := by omega
      have hmul : (a + 2) * q ≤ p * q := Nat.mul_le_mul_right q this
      have hexp : (a + 2) * q = (a + 1) * q + q := by ring
      omega
    have hsub : v₂ - 1 = shift K ((a + 1) * q + b) := by simp [v₂, jordanBlock]
    rw [hsub]
    calc shift K ((a + 1) * q + b) ^ (p * q)
        = shift K ((a + 1) * q + b) ^ (((a + 1) * q + b) + (p * q - ((a + 1) * q + b))) := by
          congr 1; omega
      _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
  have hv₃_pow : (v₃ - 1) ^ (p * q) = 0 := by
    have hle : (a - 1) * q + b ≤ p * q := by
      have : a ≤ p := by omega
      have hmul : a * q ≤ p * q := Nat.mul_le_mul_right q this
      have hexp : (a - 1) * q + q = a * q := by
        have : (a - 1 + 1) * q = a * q := by rw [Nat.sub_add_cancel ha1]
        linarith
      omega
    have hsub : v₃ - 1 = shift K ((a - 1) * q + b) := by simp [v₃, jordanBlock]
    rw [hsub]
    calc shift K ((a - 1) * q + b) ^ (p * q)
        = shift K ((a - 1) * q + b) ^ (((a - 1) * q + b) + (p * q - ((a - 1) * q + b))) := by
          congr 1; omega
      _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
  have hv_pow : (v - 1) ^ (p * q) = 0 :=
    prodMap_sub_one_pow_eq_zero (p * q) hv₁_pow
      (prodMap_sub_one_pow_eq_zero (p * q) hv₂_pow hv₃_pow)
  apply sameModIp_of_bottomLayer_sameModIp p hi hu_pow hv_pow
  intro c hc1 hcp d _
  have hv_pow_q : v ^ q - 1 = LinearMap.prodMap (v₁ ^ q - 1)
      (LinearMap.prodMap (v₂ ^ q - 1) (v₃ ^ q - 1)) := by
    apply LinearMap.ext; rintro ⟨x, y, z⟩
    change (v ^ q) (x, y, z) - (x, y, z) = _
    dsimp only [v]
    rw [prodMap_pow_eq, prodMap_pow_eq]
    rfl
  have hv_layer : blockCount (bottomLayerMap (v ^ q - 1) v (commute_pow_sub_one v q) c) d =
      blockCount (bottomLayerMap (v₁ ^ q - 1) v₁ (commute_pow_sub_one v₁ q) c) d +
      blockCount (bottomLayerMap (v₂ ^ q - 1) v₂ (commute_pow_sub_one v₂ q) c) d +
      blockCount (bottomLayerMap (v₃ ^ q - 1) v₃ (commute_pow_sub_one v₃ q) c) d := by
    have hc_prod : Commute (LinearMap.prodMap (v₁ ^ q - 1)
        (LinearMap.prodMap (v₂ ^ q - 1) (v₃ ^ q - 1))) v := by
      rw [← hv_pow_q]; exact commute_pow_sub_one v q
    rw [bottomLayerMap_congr_diff hv_pow_q (commute_pow_sub_one v q) hc_prod c d,
      blockCount_bottomLayerMap_prodMap (commute_pow_sub_one v₁ q)
        (commute_prodMap (commute_pow_sub_one v₂ q) (commute_pow_sub_one v₃ q)) c d,
      blockCount_bottomLayerMap_prodMap (commute_pow_sub_one v₂ q) (commute_pow_sub_one v₃ q) c d,
      add_assoc]
  rw [hv_layer]
  by_cases hcp_eq : c = p
  · subst c
    rw [green_recurrence_top_layer p hi ha1 ha2 hb1 hb2 d]
    have hv₁_top :
        blockCount (bottomLayerMap (v₁ ^ q - 1) v₁ (commute_pow_sub_one v₁ q) p) d = 0 := by
      have hDpm1 : (jordanBlock K m ^ q - 1) ^ (p - 1) = 0 := by
        have h1 : jordanBlock K m ^ q - 1 = shift K m ^ q := by
          have h0 := sub_one_pow_prime_pow p (jordanBlock K m) i
          rw [← hq_def] at h0
          rw [← h0]; simp [jordanBlock]
        rw [h1, ← pow_mul]
        have hle : m ≤ q * (p - 1) := by
          have : a + 1 ≤ p - 1 := by omega
          have hmul : (a + 1) * q ≤ (p - 1) * q := Nat.mul_le_mul_right q this
          have hcomm : (p - 1) * q = q * (p - 1) := mul_comm _ _
          have hexp : (a + 1) * q = a * q + q := by ring
          omega
        calc shift K m ^ (q * (p - 1)) = shift K m ^ (m + (q * (p - 1) - m)) := by congr 1; omega
          _ = 0 := by rw [pow_add, shift_pow_self, zero_mul]
      have hv1q : v₁ ^ q - 1 = LinearMap.lTensor (Fin (q - 1) → K) (jordanBlock K m ^ q - 1) := by
        apply TensorProduct.ext'; intro x y
        have h1 : jordanBlock K (q - 1) ^ q = 1 := jordanBlock_pow_prime_pow p (by omega)
        simp only [v₁, tensorMap_pow, h1, LinearMap.sub_apply, TensorProduct.map_tmul,
          Module.End.one_apply, LinearMap.lTensor_tmul, TensorProduct.tmul_sub]
      have hv1_pm1 : (v₁ ^ q - 1) ^ (p - 1) = 0 := by
        rw [hv1q]
        have hlpow : ∀ k : ℕ,
            LinearMap.lTensor (Fin (q - 1) → K) (jordanBlock K m ^ q - 1) ^ k =
              LinearMap.lTensor (Fin (q - 1) → K) ((jordanBlock K m ^ q - 1) ^ k) := fun k ↦ by
          induction k with
          | zero => apply TensorProduct.ext'; intro x y; simp
          | succ k ih =>
            rw [pow_succ', ih, pow_succ']
            change (LinearMap.lTensor (Fin (q - 1) → K) (jordanBlock K m ^ q - 1)).comp
                (LinearMap.lTensor (Fin (q - 1) → K) ((jordanBlock K m ^ q - 1) ^ k)) = _
            rw [← LinearMap.lTensor_comp]; rfl
        rw [hlpow, hDpm1, LinearMap.lTensor_zero]
      have hsub : Subsingleton (BottomLayer (v₁ ^ q - 1) p) := by
        refine ⟨fun x y ↦ ?_⟩
        rcases Submodule.Quotient.mk_surjective _ x with ⟨u₁, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ y with ⟨u₂, rfl⟩
        have h0 : ∀ w : layerNum (v₁ ^ q - 1) p, w = 0 := fun w ↦ by
          obtain ⟨z, hz⟩ := w.2.2
          rw [hv1_pm1, LinearMap.zero_apply] at hz
          exact Subtype.ext hz.symm
        rw [h0 u₁, h0 u₂]
      exact blockCount_of_subsingleton _ d
    have hv₃_top :
        blockCount (bottomLayerMap (v₃ ^ q - 1) v₃ (commute_pow_sub_one v₃ q) p) d = 0 := by
      rw [blockCount_bottomLayerMap_jordanBlock p i ((a - 1) * q + b) p d, ← hq_def]
      have h0 : min q ((a - 1) * q + b - (p - 1) * q) - min q ((a - 1) * q + b - p * q) = 0 := by
        have hlt : (a - 1) * q + b ≤ (p - 1) * q := by
          have : a ≤ p - 1 := by omega
          have hmul : a * q ≤ (p - 1) * q := Nat.mul_le_mul_right q this
          have hsub : (a - 1) * q + q = a * q := by
            have : (a - 1 + 1) * q = a * q := by rw [Nat.sub_add_cancel ha1]
            linarith
          omega
        omega
      rw [h0, blockCount_of_subsingleton (jordanBlock K 0) d]
    have hv₂_top : blockCount (bottomLayerMap (v₂ ^ q - 1) v₂ (commute_pow_sub_one v₂ q) p) d =
        if a = p - 2 then blockCount (jordanBlock K b) d else 0 := by
      rw [blockCount_bottomLayerMap_jordanBlock p i ((a + 1) * q + b) p d, ← hq_def]
      by_cases hat : a = p - 2
      · simp only [hat, ↓reduceIte]
        have h1 : min q ((p - 2 + 1) * q + b - (p - 1) * q) -
            min q ((p - 2 + 1) * q + b - p * q) = b := by
          have hsub1 : p - 2 + 1 = p - 1 := by omega
          have hmul : (p - 1) * q + q = p * q := by
            have : (p - 1 + 1) * q = p * q := by rw [Nat.sub_add_cancel hp.one_le]
            linarith
          rw [hsub1]; omega
        rw [hat, h1]
      · simp only [hat, ↓reduceIte]
        have h0 : min q ((a + 1) * q + b - (p - 1) * q) -
            min q ((a + 1) * q + b - p * q) = 0 := by
          have hle : a + 2 ≤ p - 1 := by omega
          have hmul : (a + 2) * q ≤ (p - 1) * q := Nat.mul_le_mul_right q hle
          have hexp : (a + 1) * q + q = (a + 2) * q := by ring
          omega
        rw [h0, blockCount_of_subsingleton (jordanBlock K 0) d]
    rw [hv₁_top, hv₂_top, hv₃_top, zero_add, add_zero]
  · exact green_recurrence_lower_layer p hi ha1 ha2 hb1 hb2 hc1 (by omega) d

end GreenRecurrence

section QuietCheckLemmas

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

/-- The `k`-th block size in the `b`-chain of `results/half-spin-oddp-quiet-check.md` Lemma 1
(`cc97dc7`): `m_0 = b`, `m_1 = 2s - b`, `m_2 = 2s + b`, `m_3 = 4s - b`, ...,
`m_k = k * s + (if Even k then b else s - b)`. -/
def chainSize (s b k : ℕ) : ℕ :=
  k * s + if Even k then b else s - b

/-- **`quiet-check.md` Lemma 1 (Chain Ambiguity of `F_1, ..., F_{p-1}`, `cc97dc7`)**:
for any prime `p`, `i ≥ 1`, `s = p^i`, and `1 ≤ b < s` with `¬ p ∣ b`, the alternating
`b`-chain `δ_b = ∑_{k=0}^{p-1} (-1)^k J_{m_k}` splits into `uEven = ⨁_{k even} J_{m_k}` and
`uOdd = ⨁_{k odd} J_{m_k}` that have IDENTICAL bottom layers `F_1, ..., F_{p-1}` (on every
block size `d`), yet are NOT equivalent modulo `I_p`. -/
theorem bottomLayer_chain_ambiguity (p : ℕ) [Fact p.Prime] [CharP K p]
    {i b : ℕ} (hi : 1 ≤ i) (hb1 : 1 ≤ b) (hbs : b < p ^ i) (hb_ndvd : ¬ p ∣ b) :
    let s := p ^ i
    let uEven : Module.End K (∀ k : {k : Fin p // Even k.1}, Fin (chainSize s b k.1.1) → K) :=
      LinearMap.piMap fun k ↦ jordanBlock K (chainSize s b k.1.1)
    let uOdd : Module.End K (∀ k : {k : Fin p // ¬ Even k.1}, Fin (chainSize s b k.1.1) → K) :=
      LinearMap.piMap fun k ↦ jordanBlock K (chainSize s b k.1.1)
    (∀ c, 1 ≤ c → c ≤ p - 1 → ∀ d,
      blockCount (bottomLayerMap (uEven ^ s - 1) uEven (commute_pow_sub_one uEven s) c) d =
      blockCount (bottomLayerMap (uOdd ^ s - 1) uOdd (commute_pow_sub_one uOdd s) c) d) ∧
    ¬ SameModIp p uEven uOdd := by
  have hp : p.Prime := Fact.out
  dsimp only
  set s := p ^ i with hs_def
  have hs_pos : 1 ≤ s := pow_pos hp.pos i
  have hs_dvd : p ∣ s := dvd_pow_self p (by omega)
  let uEven : Module.End K (∀ k : {k : Fin p // Even k.1}, Fin (chainSize s b k.1.1) → K) :=
    LinearMap.piMap fun k ↦ jordanBlock K (chainSize s b k.1.1)
  let uOdd : Module.End K (∀ k : {k : Fin p // ¬ Even k.1}, Fin (chainSize s b k.1.1) → K) :=
    LinearMap.piMap fun k ↦ jordanBlock K (chainSize s b k.1.1)
  have hpi_pow : ∀ {α : Type} [Fintype α] (sz : α → ℕ),
      (LinearMap.piMap fun k : α ↦ jordanBlock K (sz k)) ^ s - 1 =
        LinearMap.piMap fun k : α ↦ jordanBlock K (sz k) ^ s - 1 := by
    intro α _ sz
    have hp_act : ∀ (n : ℕ) (v : ∀ k : α, Fin (sz k) → K) k,
        ((LinearMap.piMap fun k : α ↦ jordanBlock K (sz k)) ^ n) v k =
          (jordanBlock K (sz k) ^ n) (v k) := fun n ↦ by
      induction n with
      | zero => intro v k; rfl
      | succ n ih =>
        intro v k
        change ((LinearMap.piMap fun k : α ↦ jordanBlock K (sz k)) ^ n) _ k = _
        rw [ih]; rfl
    apply LinearMap.ext; intro v; funext k
    simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, hp_act]
    rfl
  have hlayer_k : ∀ (k : Fin p) (c : ℕ), 1 ≤ c → c ≤ p - 1 →
      min s (chainSize s b k.1 - (c - 1) * s) - min s (chainSize s b k.1 - c * s) =
        if c = k.1 + 1 then (if Even k.1 then b else s - b)
        else if c = k.1 then (if Even k.1 then s - b else b)
        else 0 := by
    intro k c hc1 hcp
    dsimp only [chainSize]
    by_cases he : Even k.1
    · simp only [he, ↓reduceIte]
      by_cases h1 : c = k.1 + 1
      · subst h1
        have hexp : (k.1 + 1) * s = k.1 * s + s := by ring
        simp only [↓reduceIte, Nat.add_sub_cancel, hexp]; omega
      · by_cases h2 : c = k.1
        · subst h2
          have hk1 : 1 ≤ k.1 := hc1
          have hexp : (k.1 - 1) * s + s = k.1 * s := by
            have : (k.1 - 1 + 1) * s = k.1 * s := by rw [Nat.sub_add_cancel hk1]
            linarith
          simp only [h1, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte]
          rcases lt_or_gt_of_ne h2 with hlt | hgt
          · have hle : c ≤ k.1 - 1 := by omega
            have hm1 : c * s ≤ (k.1 - 1) * s := Nat.mul_le_mul_right s hle
            have hm2 : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1)
            have hexp : (k.1 - 1) * s + s = k.1 * s := by
              have : (k.1 - 1 + 1) * s = k.1 * s := by rw [Nat.sub_add_cancel (by omega)]
              linarith
            omega
          · have hge : k.1 + 2 ≤ c := by omega
            have hm1 : (k.1 + 1) * s ≤ (c - 1) * s := Nat.mul_le_mul_right s (by omega)
            have hm2 : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1)
            have hexp : (k.1 + 1) * s = k.1 * s + s := by ring
            omega
    · simp only [he, ↓reduceIte]
      by_cases h1 : c = k.1 + 1
      · subst h1
        have hexp : (k.1 + 1) * s = k.1 * s + s := by ring
        simp only [↓reduceIte, Nat.add_sub_cancel, hexp]; omega
      · by_cases h2 : c = k.1
        · subst h2
          have hexp : (k.1 - 1) * s + s = k.1 * s := by
            have : (k.1 - 1 + 1) * s = k.1 * s := by rw [Nat.sub_add_cancel hc1]
            linarith
          simp only [h1, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte]
          rcases lt_or_gt_of_ne h2 with hlt | hgt
          · have hle : c ≤ k.1 - 1 := by omega
            have hm1 : c * s ≤ (k.1 - 1) * s := Nat.mul_le_mul_right s hle
            have hm2 : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1)
            have hexp : (k.1 - 1) * s + s = k.1 * s := by
              have : (k.1 - 1 + 1) * s = k.1 * s := by rw [Nat.sub_add_cancel (by omega)]
              linarith
            omega
          · have hge : k.1 + 2 ≤ c := by omega
            have hm1 : (k.1 + 1) * s ≤ (c - 1) * s := Nat.mul_le_mul_right s (by omega)
            have hm2 : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1)
            have hexp : (k.1 + 1) * s = k.1 * s + s := by ring
            omega
  refine ⟨?_, ?_⟩
  · intro c hc1 hcp d
    have hE_eq : uEven ^ s - 1 = LinearMap.piMap fun k : {k : Fin p // Even k.1} ↦
        jordanBlock K (chainSize s b k.1.1) ^ s - 1 := hpi_pow _
    have hO_eq : uOdd ^ s - 1 = LinearMap.piMap fun k : {k : Fin p // ¬ Even k.1} ↦
        jordanBlock K (chainSize s b k.1.1) ^ s - 1 := hpi_pow _
    rw [bottomLayerMap_congr_diff hE_eq (commute_pow_sub_one uEven s)
          (commute_piMap fun k ↦ commute_pow_sub_one _ s) c d,
      bottomLayerMap_congr_diff hO_eq (commute_pow_sub_one uOdd s)
          (commute_piMap fun k ↦ commute_pow_sub_one _ s) c d,
      blockCount_bottomLayerMap_piMap (fun k ↦ commute_pow_sub_one _ s) c d,
      blockCount_bottomLayerMap_piMap (fun k ↦ commute_pow_sub_one _ s) c d]
    have hbl_s : ∀ m hcomm, blockCount (bottomLayerMap (jordanBlock K m ^ s - 1) (jordanBlock K m)
        hcomm c) d =
        blockCount (jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s))) d :=
      fun m hcomm ↦ by
        have h := blockCount_bottomLayerMap_jordanBlock (K := K) p i m c d (by rwa [← hs_def])
        simpa only [← hs_def] using h
    have hE_sum : (∑ x : {k : Fin p // Even k.1},
        blockCount (bottomLayerMap (jordanBlock K (chainSize s b x.1.1) ^ s - 1)
          (jordanBlock K (chainSize s b x.1.1)) (commute_pow_sub_one _ s) c) d) =
        ∑ x : {k : Fin p // Even k.1},
          blockCount (jordanBlock K (if c = x.1.1 + 1 then (if Even x.1.1 then b else s - b)
            else if c = x.1.1 then (if Even x.1.1 then s - b else b) else 0)) d :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [hbl_s (chainSize s b x.1.1) _, hlayer_k x.1 c hc1 hcp]
    have hO_sum : (∑ x : {k : Fin p // ¬ Even k.1},
        blockCount (bottomLayerMap (jordanBlock K (chainSize s b x.1.1) ^ s - 1)
          (jordanBlock K (chainSize s b x.1.1)) (commute_pow_sub_one _ s) c) d) =
        ∑ x : {k : Fin p // ¬ Even k.1},
          blockCount (jordanBlock K (if c = x.1.1 + 1 then (if Even x.1.1 then b else s - b)
            else if c = x.1.1 then (if Even x.1.1 then s - b else b) else 0)) d :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [hbl_s (chainSize s b x.1.1) _, hlayer_k x.1 c hc1 hcp]
    rw [hE_sum, hO_sum]
    simp only [blockCount_jordanBlock_ite]
    by_cases hce : Even c
    · have hc_lt : c < p := by omega
      have hcm1_odd : ¬ Even (c - 1) := by
        rw [Nat.even_iff] at hce ⊢; omega
      have hLHS : (∑ x : {k : Fin p // Even k.1},
          if c = x.1.1 + 1 then (if Even x.1.1 then blockCount (jordanBlock K b) d
            else blockCount (jordanBlock K (s - b)) d)
          else if c = x.1.1 then (if Even x.1.1 then blockCount (jordanBlock K (s - b)) d
            else blockCount (jordanBlock K b) d)
          else blockCount (jordanBlock K 0) d) =
          blockCount (jordanBlock K (s - b)) d := by
        rw [Finset.sum_eq_single (⟨⟨c, hc_lt⟩, hce⟩ : {k : Fin p // Even k.1})]
        · simp [hce]
        · intro x _ hne
          have hx_ne : c ≠ x.1.1 := fun h ↦ hne (Subtype.ext (Fin.ext h.symm))
          have hx_ne1 : c ≠ x.1.1 + 1 := fun h ↦ by
            have he2 := x.2
            rw [Nat.even_iff] at hce he2; omega
          simp [hx_ne, hx_ne1, blockCount_of_subsingleton (jordanBlock K 0) d]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hRHS : (∑ x : {k : Fin p // ¬ Even k.1},
          if c = x.1.1 + 1 then (if Even x.1.1 then blockCount (jordanBlock K b) d
            else blockCount (jordanBlock K (s - b)) d)
          else if c = x.1.1 then (if Even x.1.1 then blockCount (jordanBlock K (s - b)) d
            else blockCount (jordanBlock K b) d)
          else blockCount (jordanBlock K 0) d) =
          blockCount (jordanBlock K (s - b)) d := by
        rw [Finset.sum_eq_single (⟨⟨c - 1, by omega⟩, hcm1_odd⟩ : {k : Fin p // ¬ Even k.1})]
        · have h1 : (c = c - 1 + 1) = True := eq_true (by omega)
          simp [h1, hcm1_odd]
        · intro x _ hne
          have hx_ne : c ≠ x.1.1 := fun h ↦ x.2 (h ▸ hce)
          have hx_ne1 : c ≠ x.1.1 + 1 := fun h ↦ hne (Subtype.ext (Fin.ext (by dsimp; omega)))
          simp [hx_ne, hx_ne1, blockCount_of_subsingleton (jordanBlock K 0) d]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, hRHS]
    · have hc_lt : c < p := by omega
      have hcm1_even : Even (c - 1) := by
        rw [Nat.even_iff] at hce ⊢; omega
      have hLHS : (∑ x : {k : Fin p // Even k.1},
          if c = x.1.1 + 1 then (if Even x.1.1 then blockCount (jordanBlock K b) d
            else blockCount (jordanBlock K (s - b)) d)
          else if c = x.1.1 then (if Even x.1.1 then blockCount (jordanBlock K (s - b)) d
            else blockCount (jordanBlock K b) d)
          else blockCount (jordanBlock K 0) d) =
          blockCount (jordanBlock K b) d := by
        rw [Finset.sum_eq_single (⟨⟨c - 1, by omega⟩, hcm1_even⟩ : {k : Fin p // Even k.1})]
        · have h1 : (c = c - 1 + 1) = True := eq_true (by omega)
          simp [h1, hcm1_even]
        · intro x _ hne
          have hx_ne : c ≠ x.1.1 := fun h ↦ hce (h ▸ x.2)
          have hx_ne1 : c ≠ x.1.1 + 1 := fun h ↦ hne (Subtype.ext (Fin.ext (by dsimp; omega)))
          simp [hx_ne, hx_ne1, blockCount_of_subsingleton (jordanBlock K 0) d]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hRHS : (∑ x : {k : Fin p // ¬ Even k.1},
          if c = x.1.1 + 1 then (if Even x.1.1 then blockCount (jordanBlock K b) d
            else blockCount (jordanBlock K (s - b)) d)
          else if c = x.1.1 then (if Even x.1.1 then blockCount (jordanBlock K (s - b)) d
            else blockCount (jordanBlock K b) d)
          else blockCount (jordanBlock K 0) d) =
          blockCount (jordanBlock K b) d := by
        rw [Finset.sum_eq_single (⟨⟨c, hc_lt⟩, hce⟩ : {k : Fin p // ¬ Even k.1})]
        · simp [hce]
        · intro x _ hne
          have hx_ne : c ≠ x.1.1 := fun h ↦ hne (Subtype.ext (Fin.ext h.symm))
          have hx_ne1 : c ≠ x.1.1 + 1 := fun h ↦ by
            have ho := x.2; rw [Nat.even_iff] at hce ho; omega
          simp [hx_ne, hx_ne1, blockCount_of_subsingleton (jordanBlock K 0) d]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, hRHS]
  · intro hsame
    have hEq := hsame b hb_ndvd
    rw [blockCount_piMap, blockCount_piMap] at hEq
    have hLHS : (∑ k : {k : Fin p // Even k.1},
        blockCount (jordanBlock K (chainSize s b k.1.1)) b) ≥ 1 := by
      let k0 : {k : Fin p // Even k.1} := ⟨⟨0, hp.pos⟩, Even.zero⟩
      have hle := Finset.single_le_sum
        (f := fun k : {k : Fin p // Even k.1} ↦ blockCount (jordanBlock K (chainSize s b k.1.1)) b)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k0)
      have h0 : chainSize s b 0 = b := by simp [chainSize]
      change blockCount (jordanBlock K (chainSize s b 0)) b ≤ _ at hle
      rw [h0, blockCount_jordanBlock K hb1 b] at hle
      simpa using hle
    have hRHS : (∑ k : {k : Fin p // ¬ Even k.1},
        blockCount (jordanBlock K (chainSize s b k.1.1)) b) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk1 : 1 ≤ k.1.1 := by
        by_contra h0
        apply k.2
        have hzero : k.1.1 = 0 := by omega
        rw [hzero]
        exact Even.zero
      have hgt : b < chainSize s b k.1.1 := by
        dsimp [chainSize]
        have : s ≤ k.1.1 * s := Nat.le_mul_of_pos_left s hk1
        split_ifs <;> omega
      rw [blockCount_jordanBlock K (by omega : 0 < chainSize s b k.1.1) b]
      simp [show b ≠ chainSize s b k.1.1 by omega]
    omega

/-- The `P`-invariants modulo free socle `H^0(P, M) = ker D / (ker D ∩ im D^{p-1})`
(`results/half-spin-oddp-quiet-check.md` Lemma 2, `cc97dc7`). -/
abbrev H0Layer (p : ℕ) (D : Module.End K M) : Type _ :=
  ↥(LinearMap.ker D) ⧸ ((LinearMap.range (D ^ (p - 1))).comap (LinearMap.ker D).subtype)

/-- The induced operator on `H^0(P, M) = ker D / (ker D ∩ im D^{p-1})`. -/
def h0LayerMap (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) :
    Module.End K (H0Layer p D) :=
  Submodule.mapQ
    ((LinearMap.range (D ^ (p - 1))).comap (LinearMap.ker D).subtype)
    ((LinearMap.range (D ^ (p - 1))).comap (LinearMap.ker D).subtype)
    (LinearMap.restrict x (fun v hv ↦ by
      rw [LinearMap.mem_ker] at hv ⊢
      have hc := LinearMap.congr_fun hDx.eq v
      simp only [Module.End.mul_apply] at hc
      rw [hc, hv, map_zero]))
    (by
      rintro ⟨v, hv⟩ hmem
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hmem ⊢
      obtain ⟨w, hw⟩ := hmem
      refine ⟨x w, ?_⟩
      have hcomm := LinearMap.congr_fun (hDx.pow_left (p - 1)).eq w
      simp only [Module.End.mul_apply] at hcomm
      change (D ^ (p - 1)) (x w) = x v
      rw [hcomm, hw])

/-- **`quiet-check.md` Lemma 2 (`H^0(P, J_m)` Dictionary, `cc97dc7`)**:
for any prime `p`, `s = p^i`, and `m = a * s + b` with `0 ≤ b < s` and `m ≤ p * s`,
`H^0(P, J_m)` (as a `C_s`-module) is isomorphic to `J_b` if `a = 0`, `J_s` if `1 ≤ a ≤ p - 2`,
`J_{s - b}` if `a = p - 1`, and `0` if `m = p * s` (`a = p`). -/
theorem blockCount_h0LayerMap_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a b : ℕ} (hb : b < p ^ i) (hm_le : a * p ^ i + b ≤ p * p ^ i) (d : ℕ) :
    let s := p ^ i
    let m := a * s + b
    blockCount (h0LayerMap p (jordanBlock K m ^ s - 1) (jordanBlock K m)
      (commute_pow_sub_one _ s)) d =
      if a = 0 then blockCount (jordanBlock K b) d
      else if a ≤ p - 2 then blockCount (jordanBlock K s) d
      else if a = p - 1 then blockCount (jordanBlock K (s - b)) d
      else 0 := by
  have hp : p.Prime := Fact.out
  dsimp only
  set s := p ^ i with hs_def
  have hs_pos : 1 ≤ s := pow_pos hp.pos i
  set m := a * s + b with hm_def
  let D := jordanBlock K m ^ s - 1
  have hD_eq : D = shift K m ^ s := by
    dsimp [D]; rw [hs_def, ← sub_one_pow_prime_pow p (jordanBlock K m) i]; simp [jordanBlock]
  have hDpm1 : D ^ (p - 1) = shift K m ^ ((p - 1) * s) := by
    rw [hD_eq, ← pow_mul, mul_comm]
  let r0 : ℕ := m - (p - 1) * s
  let r1 : ℕ := min s m
  let L : ℕ := r1 - r0
  have hr0_le_r1 : r0 ≤ r1 := by
    have hps : (p - 1) * s + s = p * s := by
      have : (p - 1 + 1) * s = p * s := by rw [Nat.sub_add_cancel hp.one_le]
      linarith
    dsimp [r0, r1]; omega
  have hr1_le_m : r1 ≤ m := min_le_right s m
  let proj : ↥(LinearMap.ker D) →ₗ[K] (Fin L → K) :=
    { toFun := fun v j ↦ v.1 ⟨r0 + j.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_proj : LinearMap.ker proj =
      (LinearMap.range (D ^ (p - 1))).comap (LinearMap.ker D).subtype := by
    ext ⟨v, hv⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype] at hv ⊢
    have hv_ker : ∀ j : Fin m, s ≤ j.1 → v j = 0 :=
      (mem_ker_shift_pow_iff m s v).mp (by simpa [hD_eq] using hv)
    rw [hDpm1, mem_range_shift_pow_iff]
    constructor
    · intro h0 j hj
      by_cases hjs : s ≤ j.1
      · exact hv_ker j hjs
      · have hj_lt : j.1 < r1 := by dsimp [r1]; omega
        have hj_ge : r0 ≤ j.1 := by dsimp [r0]; omega
        have := congrFun h0 ⟨j.1 - r0, by omega⟩
        dsimp [proj] at this
        convert this using 2
        exact Fin.ext (by dsimp; omega)
    · intro hr
      funext j
      dsimp [proj]
      exact hr ⟨r0 + j.1, by omega⟩ (by dsimp [r0]; omega)
  have hproj_surj : Function.Surjective proj := by
    intro w
    let v : Fin m → K := fun j ↦
      if h : r0 ≤ j.1 ∧ j.1 < r1 then w ⟨j.1 - r0, by omega⟩ else 0
    have hv_ker : v ∈ LinearMap.ker D := by
      rw [hD_eq, mem_ker_shift_pow_iff]
      intro j hj
      have hnot : ¬ (r0 ≤ j.1 ∧ j.1 < r1) := by dsimp [r1]; omega
      simp [v, hnot]
    refine ⟨⟨v, hv_ker⟩, ?_⟩
    funext j
    have hcond : r0 ≤ r0 + j.1 ∧ r0 + j.1 < r1 := by omega
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, v, hcond, and_self, ↓reduceDIte]
    exact congrArg w (Fin.ext (by dsimp; omega))
  let e : H0Layer p D ≃ₗ[K] (Fin L → K) :=
    (Submodule.quotEquivOfEq _ _ hker_proj.symm).trans (proj.quotKerEquivOfSurjective hproj_surj)
  have he_map : ∀ q, e (h0LayerMap p D (jordanBlock K m) (commute_pow_sub_one _ s) q) =
      jordanBlock K L (e q) := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨v, hv⟩, rfl⟩
    funext j
    have hv_ker := (mem_ker_shift_pow_iff m s v).mp (by simpa [hD_eq] using hv)
    change (jordanBlock K m v) ⟨r0 + j.1, by omega⟩ =
      jordanBlock K L (fun t : Fin L ↦ v ⟨r0 + t.1, by omega⟩) j
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
      shift_apply_val]
    congr 1
    by_cases hjL : j.1 + 1 < L
    · have hjm : r0 + j.1 + 1 < m := by omega
      simp only [hjL, hjm, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp; omega))
    · simp only [hjL, ↓reduceDIte]
      by_cases hjm : r0 + j.1 + 1 < m
      · simp only [hjm, ↓reduceDIte]
        have hs_le : s ≤ r0 + j.1 + 1 := by dsimp [r1, L] at hjL ⊢; omega
        exact hv_ker ⟨r0 + j.1 + 1, hjm⟩ hs_le
      · simp only [hjm, ↓reduceDIte]
  rw [blockCount_conj' _ _ e he_map d]
  by_cases ha0 : a = 0
  · simp only [ha0, ↓reduceIte]
    have hL : L = b := by
      dsimp [L, r1, r0, m]; rw [ha0, zero_mul, zero_add]
      have : (p - 1) * s ≥ s := Nat.le_mul_of_pos_left s (by have := hp.two_le; omega)
      omega
    rw [hL]
  · simp only [ha0, ↓reduceIte]
    by_cases hap2 : a ≤ p - 2
    · simp only [hap2, ↓reduceIte]
      have hL : L = s := by
        dsimp [L, r1, r0, m]
        have h1 : s ≤ a * s := Nat.le_mul_of_pos_left s (by omega)
        have h2 : a + 1 ≤ p - 1 := by omega
        have h3 : (a + 1) * s ≤ (p - 1) * s := Nat.mul_le_mul_right s h2
        have h4 : (a + 1) * s = a * s + s := by ring
        omega
      rw [hL]
    · simp only [hap2, ↓reduceIte]
      by_cases hap1 : a = p - 1
      · simp only [hap1, ↓reduceIte]
        have hL : L = s - b := by
          dsimp [L, r1, r0, m]; rw [hap1]
          have h1 : s ≤ (p - 1) * s := Nat.le_mul_of_pos_left s (by have := hp.two_le; omega)
          omega
        rw [hL]
      · simp only [hap1, ↓reduceIte]
        have ha_eq : a = p := by
          have : a * s ≤ p * s := by omega
          have hle : a ≤ p := Nat.le_of_mul_le_mul_right this hs_pos
          omega
        have hb0 : b = 0 := by
          rw [hm_def, ha_eq] at hm_le; omega
        have hL : L = 0 := by
          dsimp [L, r1, r0, m]; rw [ha_eq, hb0, add_zero]
          have h1 : (p - 1) * s + s = p * s := by
            have : (p - 1 + 1) * s = p * s := by rw [Nat.sub_add_cancel hp.one_le]
            linarith
          have h2 : s ≤ p * s := Nat.le_mul_of_pos_left s hp.pos
          omega
        rw [hL, blockCount_of_subsingleton (jordanBlock K 0) d]

end QuietCheckLemmas

end OddPJordan
