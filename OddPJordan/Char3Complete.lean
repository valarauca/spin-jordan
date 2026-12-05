module

public import OddPJordan.VerPMonoidal
public import OddPJordan.TruncSymSplitting
public import OddPJordan.BCoreFamilies
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

set_option linter.style.header false

/-!
# Complete Characteristic-`3` Proof of Ammon's Conjecture (`(TS)`, `(TT)`, and Level Induction)

This file completes the unconditional proof of Ammon's conjecture in characteristic `3` over any
field `K` with `[CharP K 3]`, building directly on the general-`p` `Ver_p` monoidal and `TruncSym`
infrastructure in `VerPMonoidal.lean`, `TruncSym.lean`, and `TruncSymSplitting.lean`:

1. **Graded `Ver3Alg` Machinery** (`GradedVer3Alg`): degree projections, homogeneous elements in
   `Ver3Alg K P` for any `ℕ`-graded `K`-algebra `R` with grading-preserving `P : R →ₐ[K] R`, and
   exact compatibility of `Ver3Alg` multiplication with `ver3TensorMap₁` / `ver3TensorMap₂`.
2. **Core Formula `(TS)` at `p = 3`**: for any finite-dimensional `A` and `a : ℕ`,
   `F_1(⋀^a(A ⊠ J_2^P)) ≅ T^a(A)` (`F_2 = 0`) for even `a`, and
   `F_2(⋀^a(A ⊠ J_2^P)) ≅ T^a(A)` (`F_1 = 0`) for odd `a`, equivariantly for every
   `f : Module.End K A`, yielding `hasLayerParity_extMap_tensor_J2_char3`.
3. **Core Formula `(TT)` at `p = 3`**: for all `w, b : ℕ`, `J_w`-equivariant isomorphisms
   `F_1(T^b(J_w ⊠ J_2^P)) ≅ ⨁_{b₁+3b₂=b, Even(b₁+b₂)} ⋀^{b₁}(J_w) ⊗ ⋀^{b₂}(J_w)` and
   `F_2(T^b(J_w ⊠ J_2^P)) ≅ ⨁_{b₁+3b₂=b, Odd(b₁+b₂)} ⋀^{b₁}(J_w) ⊗ ⋀^{b₂}(J_w)`,
   yielding `hasLayerParity_truncSym_tensor_J2_char3`.
4. **Simultaneous Level Induction & Unconditional Char-3 Headlines**:
   `hasParity_extMap_jordanBlock_char3_all`, `hasParity_truncSym_jordanBlock_char3_all`,
   `bCore_char3_all`, `solve_thm69_char3_unconditional`, and `lambda_sdim_char3_all`.
-/

@[expose] public section

open Module SpinJordan OddPBarrier
open scoped TensorProduct

namespace OddPJordan

/-! ### 1. Graded `Ver3Alg` and Exterior-Algebra Projection Helpers -/

section GradedVer3Alg

variable {K : Type*} [Field K]

/-- For an `ℕ`-graded `K`-algebra `R` (`[GradedAlgebra 𝒜]`), the canonical degree-`n` linear
projection `R →ₗ[K] 𝒜 n`. -/
noncomputable def gradedDegProj {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜] (n : ℕ) : R →ₗ[K] 𝒜 n :=
  (DirectSum.component K ℕ (fun i ↦ 𝒜 i) n).comp
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

@[simp]
lemma gradedDegProj_subtype {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜] (n : ℕ) (x : 𝒜 n) :
    gradedDegProj 𝒜 n x.1 = x := by
  change (DirectSum.decompose 𝒜 x.1) n = x
  rw [DirectSum.decompose_coe, DirectSum.of_eq_same]

lemma gradedDegProj_of_ne {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜] {m n : ℕ} (hmn : m ≠ n) (x : 𝒜 m) :
    gradedDegProj 𝒜 n x.1 = 0 := by
  change (DirectSum.decompose 𝒜 x.1) n = 0
  rw [DirectSum.decompose_coe]
  exact DirectSum.of_eq_of_ne _ _ _ hmn.symm

/-- If a `K`-algebra endomorphism `P : R →ₐ[K] R` preserves each graded piece `𝒜 n`, its
restriction `gradedEnd 𝒜 P hP n : Module.End K (𝒜 n)`. -/
noncomputable def gradedEnd {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n : ℕ) :
    Module.End K (𝒜 n) where
  toFun x := ⟨P x.1, hP n x⟩
  map_add' _ _ := Subtype.ext (map_add P _ _)
  map_smul' _ _ := Subtype.ext (map_smul P _ _)

lemma gradedDegProj_comm_algHom {R S : Type*} [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (ℬ : ℕ → Submodule K S) [GradedAlgebra ℬ]
    (φ : R →ₐ[K] S) (hφ : ∀ n (x : 𝒜 n), φ x.1 ∈ ℬ n) (n : ℕ) (z : R) :
    (gradedDegProj ℬ n (φ z) : S) = φ (gradedDegProj 𝒜 n z).1 := by
  induction z using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous j xj =>
    by_cases hj : j = n
    · subst hj
      rw [gradedDegProj_subtype]
      have hmem : φ xj.1 ∈ ℬ j := hφ j xj
      have := gradedDegProj_subtype ℬ j ⟨φ xj.1, hmem⟩
      exact congrArg Subtype.val this
    · rw [gradedDegProj_of_ne 𝒜 hj, ZeroMemClass.coe_zero, map_zero]
      have hmem : φ xj.1 ∈ ℬ j := hφ j xj
      have := gradedDegProj_of_ne ℬ hj ⟨φ xj.1, hmem⟩
      exact congrArg Subtype.val this

lemma gradedDegProj_comm_sub_one {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n : ℕ) (z : R) :
    gradedDegProj 𝒜 n ((P.toLinearMap - 1) z) =
      (gradedEnd 𝒜 P hP n - 1) (gradedDegProj 𝒜 n z) := by
  apply Subtype.ext
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub]
  congr 1
  exact gradedDegProj_comm_algHom 𝒜 𝒜 P hP n z

lemma gradedSubtype_comm_sub_one {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n : ℕ)
    (x : 𝒜 n) :
    (𝒜 n).subtype ((gradedEnd 𝒜 P hP n - 1) x) = (P.toLinearMap - 1) ((𝒜 n).subtype x) :=
  rfl

/-- Inclusion of `F_c(P|_{𝒜 n} - 1)` into `F_c(P - 1)` on the ambient graded algebra `R`. -/
noncomputable def gradedSubBL {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n c : ℕ) :
    BottomLayer (gradedEnd 𝒜 P hP n - 1) c →ₗ[K] BottomLayer (P.toLinearMap - 1) c :=
  bottomLayerHom (gradedEnd 𝒜 P hP n - 1) (P.toLinearMap - 1) (𝒜 n).subtype
    (gradedSubtype_comm_sub_one 𝒜 P hP n) c

/-- Projection from `F_c(P - 1)` on the ambient graded algebra `R` onto `F_c(P|_{𝒜 n} - 1)`. -/
noncomputable def gradedProjBL {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n c : ℕ) :
    BottomLayer (P.toLinearMap - 1) c →ₗ[K] BottomLayer (gradedEnd 𝒜 P hP n - 1) c :=
  bottomLayerHom (P.toLinearMap - 1) (gradedEnd 𝒜 P hP n - 1) (gradedDegProj 𝒜 n)
    (gradedDegProj_comm_sub_one 𝒜 P hP n) c

@[simp]
lemma gradedProjBL_subBL {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n c : ℕ)
    (u : BottomLayer (gradedEnd 𝒜 P hP n - 1) c) :
    gradedProjBL 𝒜 P hP n c (gradedSubBL 𝒜 P hP n c u) = u := by
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    dsimp only [gradedProjBL, gradedSubBL]
    rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (gradedDegProj_subtype 𝒜 n x.1))

lemma gradedProjBL_subBL_of_ne {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) {m n : ℕ} (hmn : m ≠ n) (c : ℕ)
    (u : BottomLayer (gradedEnd 𝒜 P hP m - 1) c) :
    gradedProjBL 𝒜 P hP n c (gradedSubBL 𝒜 P hP m c u) = 0 := by
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    dsimp only [gradedProjBL, gradedSubBL]
    rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ, Submodule.Quotient.mk_eq_zero]
    have h0 : gradedDegProj 𝒜 n ((𝒜 m).subtype x.1) = 0 := gradedDegProj_of_ne 𝒜 hmn x.1
    refine ⟨LinearMap.mem_ker.mpr (by
        change (gradedEnd 𝒜 P hP n - 1) (gradedDegProj 𝒜 n ((𝒜 m).subtype x.1)) = 0
        rw [h0, map_zero]),
      ⟨0, by
        change ((gradedEnd 𝒜 P hP n - 1) ^ c) 0 = gradedDegProj 𝒜 n ((𝒜 m).subtype x.1)
        rw [map_zero, h0]⟩⟩

lemma gradedSubBL_injective {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n c : ℕ) :
    Function.Injective (gradedSubBL 𝒜 P hP n c) :=
  Function.LeftInverse.injective (gradedProjBL_subBL 𝒜 P hP n c)

section Char3GradedVer3

variable [CharP K 3]

/-- Homogeneity predicate in `Ver3Alg K P`: an element `z` has `𝒜`-degree `d` and parity `par`
(`par = true` means even / `F_1`, `par = false` means odd / `F_2`). -/
def IsHomogVer3 {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (d : ℕ) (par : Bool) (z : Ver3Alg K P) : Prop :=
  match par with
  | true => ∃ u : BottomLayer (gradedEnd 𝒜 P hP d - 1) 1,
      z = ⟨gradedSubBL 𝒜 P hP d 1 u, 0⟩
  | false => ∃ u : BottomLayer (gradedEnd 𝒜 P hP d - 1) 2,
      z = ⟨0, gradedSubBL 𝒜 P hP d 2 u⟩

lemma isHomogVer3_zero {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (d : ℕ) (par : Bool) : IsHomogVer3 𝒜 P hP d par 0 := by
  cases par
  · exact ⟨0, Ver3Alg.ext (by simp) (by simp)⟩
  · exact ⟨0, Ver3Alg.ext (by simp) (by simp)⟩

lemma isHomogVer3_add {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (d : ℕ) (par : Bool) {x y : Ver3Alg K P}
    (hx : IsHomogVer3 𝒜 P hP d par x) (hy : IsHomogVer3 𝒜 P hP d par y) :
    IsHomogVer3 𝒜 P hP d par (x + y) := by
  cases par
  · rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
    exact ⟨u + v, Ver3Alg.ext (by simp) (by simp [map_add])⟩
  · rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
    exact ⟨u + v, Ver3Alg.ext (by simp [map_add]) (by simp)⟩

lemma isHomogVer3_smul {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (d : ℕ) (par : Bool) (c : K) {x : Ver3Alg K P}
    (hx : IsHomogVer3 𝒜 P hP d par x) :
    IsHomogVer3 𝒜 P hP d par (c • x) := by
  cases par
  · rcases hx with ⟨u, rfl⟩
    exact ⟨c • u, Ver3Alg.ext (by simp) (by simp [map_smul])⟩
  · rcases hx with ⟨u, rfl⟩
    exact ⟨c • u, Ver3Alg.ext (by simp [map_smul]) (by simp)⟩

lemma isHomogVer3_one {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) :
    IsHomogVer3 𝒜 P hP 0 true 1 := by
  have h1mem : (1 : R) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  have hker : (gradedEnd 𝒜 P hP 0 - 1) ⟨1, h1mem⟩ = 0 :=
    Subtype.ext (by change P 1 - 1 = 0; rw [map_one, sub_self])
  refine ⟨Submodule.Quotient.mk ⟨⟨1, h1mem⟩, mem_layerNum_one hker⟩, Ver3Alg.ext ?_ rfl⟩
  change (1 : Ver3Alg K P).even = gradedSubBL 𝒜 P hP 0 1 _
  rw [Ver3Alg.one_even]
  dsimp only [gradedSubBL]
  rw [bottomLayerHom_mkQ]
  rfl

/-- Graded multiplication bilinear map `𝒜 a →ₗ[K] 𝒜 b →ₗ[K] 𝒜 (a + b)`. -/
noncomputable def gradedMulBilin {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜] (a b : ℕ) :
    𝒜 a →ₗ[K] 𝒜 b →ₗ[K] 𝒜 (a + b) :=
  LinearMap.mk₂ K (fun x y ↦ ⟨x.1 * y.1, SetLike.GradedMul.mul_mem x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

omit [CharP K 3] in
lemma isUnipBilin_gradedMul {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (a b : ℕ) :
    IsUnipBilin (gradedEnd 𝒜 P hP a - 1) (gradedEnd 𝒜 P hP b - 1)
      (gradedEnd 𝒜 P hP (a + b) - 1) (gradedMulBilin 𝒜 a b) := by
  intro x y
  apply Subtype.ext
  change P (x.1 * y.1) - x.1 * y.1 =
    (P x.1 - x.1) * y.1 + x.1 * (P y.1 - y.1) + (P x.1 - x.1) * (P y.1 - y.1)
  rw [map_mul, sub_mul, mul_sub, sub_mul, mul_sub, mul_sub]
  abel

lemma isHomogVer3_mul {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    {d₁ d₂ : ℕ} {p₁ p₂ : Bool} {x y : Ver3Alg K P}
    (hx : IsHomogVer3 𝒜 P hP d₁ p₁ x) (hy : IsHomogVer3 𝒜 P hP d₂ p₂ y) :
    IsHomogVer3 𝒜 P hP (d₁ + d₂) (p₁ == p₂) (x * y) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hB := isUnipBilin_gradedMul 𝒜 P hP d₁ d₂
  have hR := isUnipBilin_algMul P
  have hcomp : ∀ (u : 𝒜 d₁) (v : 𝒜 d₂),
      (𝒜 (d₁ + d₂)).subtype (gradedMulBilin 𝒜 d₁ d₂ u v) =
        LinearMap.mul K R ((𝒜 d₁).subtype u) ((𝒜 d₂).subtype v) := fun _ _ ↦ rfl
  cases p₁ <;> cases p₂
  · rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
    refine ⟨ver3Bilin22 (gradedMulBilin 𝒜 d₁ d₂) hB u v, Ver3Alg.ext ?_ (by simp)⟩
    simp only [Ver3Alg.mul_even, map_zero, zero_add]
    exact (ver3Bilin22_comp hB hR _ (gradedSubtype_comm_sub_one 𝒜 P hP d₁)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP d₂)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP (d₁ + d₂)) hcomp u v).symm
  · rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
    refine ⟨verPBilinc1 3 (gradedMulBilin 𝒜 d₁ d₂) hB (by decide) (by decide) u v,
      Ver3Alg.ext (by simp) ?_⟩
    simp only [Ver3Alg.mul_odd, map_zero, zero_add]
    exact (verPBilinc1_comp 3 hB hR (by decide) (by decide)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP d₁)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP d₂)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP (d₁ + d₂)) hcomp u v).symm
  · rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
    refine ⟨verPBilin1c 3 (gradedMulBilin 𝒜 d₁ d₂) hB (by decide) (by decide) u v,
      Ver3Alg.ext (by simp) ?_⟩
    simp only [Ver3Alg.mul_odd, map_zero, add_zero]
    exact (verPBilin1c_comp 3 hB hR (by decide) (by decide)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP d₁)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP d₂)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP (d₁ + d₂)) hcomp u v).symm
  · rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
    refine ⟨verPBilin11 (gradedMulBilin 𝒜 d₁ d₂) hB u v, Ver3Alg.ext ?_ (by simp)⟩
    simp only [Ver3Alg.mul_even, map_zero, add_zero]
    exact (verPBilin11_comp hB hR _ (gradedSubtype_comm_sub_one 𝒜 P hP d₁)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP d₂)
      _ (gradedSubtype_comm_sub_one 𝒜 P hP (d₁ + d₂)) hcomp u v).symm

/-- Key compatibility linking multiplication of homogeneous elements in `Ver3Alg K P` (pushed
forward along graded algebra maps `φ₁ : R₁ →ₐ R`, `φ₂ : R₂ →ₐ R`) directly to `ver3TensorMap₁` /
`ver3TensorMap₂` followed by the graded tensor multiplication map
`m : 𝒜₁ d₁ ⊗ 𝒜₂ d₂ →ₗ 𝒜 d`! -/
lemma gradedProjBL_mul_even_even {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    {d₁ d₂ d : ℕ} (m : 𝒜₁ d₁ ⊗[K] 𝒜₂ d₂ →ₗ[K] 𝒜 d)
    (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : R) = φ₁ x.1 * φ₂ y.1)
    (hm_D : ∀ z, m (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (gradedEnd 𝒜 P hP d - 1) (m z))
    (u : BottomLayer (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) 1)
    (v : BottomLayer (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) 1) :
    gradedProjBL 𝒜 P hP d 1
      ((Ver3Alg.map φ₁ hφ₁P ⟨gradedSubBL 𝒜₁ P₁ hP₁ d₁ 1 u, 0⟩ *
        Ver3Alg.map φ₂ hφ₂P ⟨gradedSubBL 𝒜₂ P₂ hP₂ d₂ 1 v, 0⟩).even) =
      bottomLayerHom _ _ m hm_D 1 (ver3TensorMap₁ _ _ (u ⊗ₜ[K] v, 0)) := by
  have h1 : ∀ z, ((𝒜 d).subtype.comp m)
      (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (P.toLinearMap - 1) (((𝒜 d).subtype.comp m) z) := fun z ↦ by
    rw [LinearMap.comp_apply, hm_D]; rfl
  have hcomp_R : gradedProjBL 𝒜 P hP d 1
      (bottomLayerHom _ _ ((𝒜 d).subtype.comp m) h1 1 (ver3TensorMap₁ _ _ (u ⊗ₜ[K] v, 0))) =
      bottomLayerHom _ _ m hm_D 1 (ver3TensorMap₁ _ _ (u ⊗ₜ[K] v, 0)) := by
    induction ver3TensorMap₁ _ _ (u ⊗ₜ[K] v, 0) using Submodule.Quotient.induction_on with
    | H x =>
      dsimp only [gradedProjBL]
      rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ, bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (gradedDegProj_subtype 𝒜 d (m x.1)))
  rw [← hcomp_R]
  congr 1
  simp only [Ver3Alg.map, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Ver3Alg.mul_even, map_zero, add_zero, ver3TensorMap₁, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.lift.tmul]
  have hφ₁D : ∀ x, φ₁.toLinearMap ((P₁.toLinearMap - 1) x) =
      (P.toLinearMap - 1) (φ₁.toLinearMap x) := fun x ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_sub, hφ₁P]
  have hφ₂D : ∀ y, φ₂.toLinearMap ((P₂.toLinearMap - 1) y) =
      (P.toLinearMap - 1) (φ₂.toLinearMap y) := fun y ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_sub, hφ₂P]
  have h1_c : bottomLayerHom _ _ φ₁.toLinearMap hφ₁D 1 (gradedSubBL 𝒜₁ P₁ hP₁ d₁ 1 u) =
      bottomLayerHom _ _ (φ₁.toLinearMap.comp (𝒜₁ d₁).subtype)
        (fun x ↦ by rw [LinearMap.comp_apply, gradedSubtype_comm_sub_one, hφ₁D]; rfl) 1 u := by
    dsimp only [gradedSubBL]
    rw [← LinearMap.comp_apply, ← bottomLayerHom_comp]
  have h2_c : bottomLayerHom _ _ φ₂.toLinearMap hφ₂D 1 (gradedSubBL 𝒜₂ P₂ hP₂ d₂ 1 v) =
      bottomLayerHom _ _ (φ₂.toLinearMap.comp (𝒜₂ d₂).subtype)
        (fun y ↦ by rw [LinearMap.comp_apply, gradedSubtype_comm_sub_one, hφ₂D]; rfl) 1 v := by
    dsimp only [gradedSubBL]
    rw [← LinearMap.comp_apply, ← bottomLayerHom_comp]
  rw [h1_c, h2_c]
  exact (verPBilin11_comp (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul P)
    (φ₁.toLinearMap.comp (𝒜₁ d₁).subtype) _
    (φ₂.toLinearMap.comp (𝒜₂ d₂).subtype) _
    ((𝒜 d).subtype.comp m) h1 (fun x y ↦ hm_val x y) u v).symm

lemma gradedProjBL_mul_odd_odd {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    {d₁ d₂ d : ℕ} (m : 𝒜₁ d₁ ⊗[K] 𝒜₂ d₂ →ₗ[K] 𝒜 d)
    (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : R) = φ₁ x.1 * φ₂ y.1)
    (hm_D : ∀ z, m (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (gradedEnd 𝒜 P hP d - 1) (m z))
    (u : BottomLayer (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) 2)
    (v : BottomLayer (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) 2) :
    gradedProjBL 𝒜 P hP d 1
      ((Ver3Alg.map φ₁ hφ₁P ⟨0, gradedSubBL 𝒜₁ P₁ hP₁ d₁ 2 u⟩ *
        Ver3Alg.map φ₂ hφ₂P ⟨0, gradedSubBL 𝒜₂ P₂ hP₂ d₂ 2 v⟩).even) =
      bottomLayerHom _ _ m hm_D 1 (ver3TensorMap₁ _ _ (0, u ⊗ₜ[K] v)) := by
  have h1 : ∀ z, ((𝒜 d).subtype.comp m)
      (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (P.toLinearMap - 1) (((𝒜 d).subtype.comp m) z) := fun z ↦ by
    rw [LinearMap.comp_apply, hm_D]; rfl
  have hcomp_R : gradedProjBL 𝒜 P hP d 1
      (bottomLayerHom _ _ ((𝒜 d).subtype.comp m) h1 1 (ver3TensorMap₁ _ _ (0, u ⊗ₜ[K] v))) =
      bottomLayerHom _ _ m hm_D 1 (ver3TensorMap₁ _ _ (0, u ⊗ₜ[K] v)) := by
    induction ver3TensorMap₁ _ _ (0, u ⊗ₜ[K] v) using Submodule.Quotient.induction_on with
    | H x =>
      dsimp only [gradedProjBL]
      rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ, bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (gradedDegProj_subtype 𝒜 d (m x.1)))
  rw [← hcomp_R]
  congr 1
  simp only [Ver3Alg.map, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Ver3Alg.mul_even, map_zero, zero_add, ver3TensorMap₁, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.lift.tmul]
  have hφ₁D : ∀ x, φ₁.toLinearMap ((P₁.toLinearMap - 1) x) =
      (P.toLinearMap - 1) (φ₁.toLinearMap x) := fun x ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_sub, hφ₁P]
  have hφ₂D : ∀ y, φ₂.toLinearMap ((P₂.toLinearMap - 1) y) =
      (P.toLinearMap - 1) (φ₂.toLinearMap y) := fun y ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_sub, hφ₂P]
  have h1_c : bottomLayerHom _ _ φ₁.toLinearMap hφ₁D 2 (gradedSubBL 𝒜₁ P₁ hP₁ d₁ 2 u) =
      bottomLayerHom _ _ (φ₁.toLinearMap.comp (𝒜₁ d₁).subtype)
        (fun x ↦ by rw [LinearMap.comp_apply, gradedSubtype_comm_sub_one, hφ₁D]; rfl) 2 u := by
    dsimp only [gradedSubBL]
    rw [← LinearMap.comp_apply, ← bottomLayerHom_comp]
  have h2_c : bottomLayerHom _ _ φ₂.toLinearMap hφ₂D 2 (gradedSubBL 𝒜₂ P₂ hP₂ d₂ 2 v) =
      bottomLayerHom _ _ (φ₂.toLinearMap.comp (𝒜₂ d₂).subtype)
        (fun y ↦ by rw [LinearMap.comp_apply, gradedSubtype_comm_sub_one, hφ₂D]; rfl) 2 v := by
    dsimp only [gradedSubBL]
    rw [← LinearMap.comp_apply, ← bottomLayerHom_comp]
  rw [h1_c, h2_c]
  exact (ver3Bilin22_comp (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul P)
    (φ₁.toLinearMap.comp (𝒜₁ d₁).subtype) _
    (φ₂.toLinearMap.comp (𝒜₂ d₂).subtype) _
    ((𝒜 d).subtype.comp m) h1 (fun x y ↦ hm_val x y) u v).symm

lemma gradedProjBL_mul_even_odd {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    {d₁ d₂ d : ℕ} (m : 𝒜₁ d₁ ⊗[K] 𝒜₂ d₂ →ₗ[K] 𝒜 d)
    (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : R) = φ₁ x.1 * φ₂ y.1)
    (hm_D : ∀ z, m (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (gradedEnd 𝒜 P hP d - 1) (m z))
    (u : BottomLayer (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) 1)
    (v : BottomLayer (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) 2) :
    gradedProjBL 𝒜 P hP d 2
      ((Ver3Alg.map φ₁ hφ₁P ⟨gradedSubBL 𝒜₁ P₁ hP₁ d₁ 1 u, 0⟩ *
        Ver3Alg.map φ₂ hφ₂P ⟨0, gradedSubBL 𝒜₂ P₂ hP₂ d₂ 2 v⟩).odd) =
      bottomLayerHom _ _ m hm_D 2 (ver3TensorMap₂ _ _ (u ⊗ₜ[K] v, 0)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : ∀ z, ((𝒜 d).subtype.comp m)
      (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (P.toLinearMap - 1) (((𝒜 d).subtype.comp m) z) := fun z ↦ by
    rw [LinearMap.comp_apply, hm_D]; rfl
  have hcomp_R : gradedProjBL 𝒜 P hP d 2
      (bottomLayerHom _ _ ((𝒜 d).subtype.comp m) h1 2 (ver3TensorMap₂ _ _ (u ⊗ₜ[K] v, 0))) =
      bottomLayerHom _ _ m hm_D 2 (ver3TensorMap₂ _ _ (u ⊗ₜ[K] v, 0)) := by
    induction ver3TensorMap₂ _ _ (u ⊗ₜ[K] v, 0) using Submodule.Quotient.induction_on with
    | H x =>
      dsimp only [gradedProjBL]
      rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ, bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (gradedDegProj_subtype 𝒜 d (m x.1)))
  rw [← hcomp_R]
  congr 1
  simp only [Ver3Alg.map, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Ver3Alg.mul_odd, map_zero, add_zero, ver3TensorMap₂, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.lift.tmul]
  have hφ₁D : ∀ x, φ₁.toLinearMap ((P₁.toLinearMap - 1) x) =
      (P.toLinearMap - 1) (φ₁.toLinearMap x) := fun x ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_sub, hφ₁P]
  have hφ₂D : ∀ y, φ₂.toLinearMap ((P₂.toLinearMap - 1) y) =
      (P.toLinearMap - 1) (φ₂.toLinearMap y) := fun y ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_sub, hφ₂P]
  have h1_c : bottomLayerHom _ _ φ₁.toLinearMap hφ₁D 1 (gradedSubBL 𝒜₁ P₁ hP₁ d₁ 1 u) =
      bottomLayerHom _ _ (φ₁.toLinearMap.comp (𝒜₁ d₁).subtype)
        (fun x ↦ by rw [LinearMap.comp_apply, gradedSubtype_comm_sub_one, hφ₁D]; rfl) 1 u := by
    dsimp only [gradedSubBL]
    rw [← LinearMap.comp_apply, ← bottomLayerHom_comp]
  have h2_c : bottomLayerHom _ _ φ₂.toLinearMap hφ₂D 2 (gradedSubBL 𝒜₂ P₂ hP₂ d₂ 2 v) =
      bottomLayerHom _ _ (φ₂.toLinearMap.comp (𝒜₂ d₂).subtype)
        (fun y ↦ by rw [LinearMap.comp_apply, gradedSubtype_comm_sub_one, hφ₂D]; rfl) 2 v := by
    dsimp only [gradedSubBL]
    rw [← LinearMap.comp_apply, ← bottomLayerHom_comp]
  rw [h1_c, h2_c]
  exact (verPBilin1c_comp 3 (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul P)
    (by decide) (by decide)
    (φ₁.toLinearMap.comp (𝒜₁ d₁).subtype) _
    (φ₂.toLinearMap.comp (𝒜₂ d₂).subtype) _
    ((𝒜 d).subtype.comp m) h1 (fun x y ↦ hm_val x y) u v).symm

lemma gradedProjBL_mul_odd_even {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    {d₁ d₂ d : ℕ} (m : 𝒜₁ d₁ ⊗[K] 𝒜₂ d₂ →ₗ[K] 𝒜 d)
    (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : R) = φ₁ x.1 * φ₂ y.1)
    (hm_D : ∀ z, m (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (gradedEnd 𝒜 P hP d - 1) (m z))
    (u : BottomLayer (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) 2)
    (v : BottomLayer (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) 1) :
    gradedProjBL 𝒜 P hP d 2
      ((Ver3Alg.map φ₁ hφ₁P ⟨0, gradedSubBL 𝒜₁ P₁ hP₁ d₁ 2 u⟩ *
        Ver3Alg.map φ₂ hφ₂P ⟨gradedSubBL 𝒜₂ P₂ hP₂ d₂ 1 v, 0⟩).odd) =
      bottomLayerHom _ _ m hm_D 2 (ver3TensorMap₂ _ _ (0, u ⊗ₜ[K] v)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : ∀ z, ((𝒜 d).subtype.comp m)
      (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (P.toLinearMap - 1) (((𝒜 d).subtype.comp m) z) := fun z ↦ by
    rw [LinearMap.comp_apply, hm_D]; rfl
  have hcomp_R : gradedProjBL 𝒜 P hP d 2
      (bottomLayerHom _ _ ((𝒜 d).subtype.comp m) h1 2 (ver3TensorMap₂ _ _ (0, u ⊗ₜ[K] v))) =
      bottomLayerHom _ _ m hm_D 2 (ver3TensorMap₂ _ _ (0, u ⊗ₜ[K] v)) := by
    induction ver3TensorMap₂ _ _ (0, u ⊗ₜ[K] v) using Submodule.Quotient.induction_on with
    | H x =>
      dsimp only [gradedProjBL]
      rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ, bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (gradedDegProj_subtype 𝒜 d (m x.1)))
  rw [← hcomp_R]
  congr 1
  simp only [Ver3Alg.map, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Ver3Alg.mul_odd, map_zero, zero_add, ver3TensorMap₂, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.lift.tmul]
  have hφ₁D : ∀ x, φ₁.toLinearMap ((P₁.toLinearMap - 1) x) =
      (P.toLinearMap - 1) (φ₁.toLinearMap x) := fun x ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_sub, hφ₁P]
  have hφ₂D : ∀ y, φ₂.toLinearMap ((P₂.toLinearMap - 1) y) =
      (P.toLinearMap - 1) (φ₂.toLinearMap y) := fun y ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_sub, hφ₂P]
  have h1_c : bottomLayerHom _ _ φ₁.toLinearMap hφ₁D 2 (gradedSubBL 𝒜₁ P₁ hP₁ d₁ 2 u) =
      bottomLayerHom _ _ (φ₁.toLinearMap.comp (𝒜₁ d₁).subtype)
        (fun x ↦ by rw [LinearMap.comp_apply, gradedSubtype_comm_sub_one, hφ₁D]; rfl) 2 u := by
    dsimp only [gradedSubBL]
    rw [← LinearMap.comp_apply, ← bottomLayerHom_comp]
  have h2_c : bottomLayerHom _ _ φ₂.toLinearMap hφ₂D 1 (gradedSubBL 𝒜₂ P₂ hP₂ d₂ 1 v) =
      bottomLayerHom _ _ (φ₂.toLinearMap.comp (𝒜₂ d₂).subtype)
        (fun y ↦ by rw [LinearMap.comp_apply, gradedSubtype_comm_sub_one, hφ₂D]; rfl) 1 v := by
    dsimp only [gradedSubBL]
    rw [← LinearMap.comp_apply, ← bottomLayerHom_comp]
  rw [h1_c, h2_c]
  exact (verPBilinc1_comp 3 (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul P)
    (by decide) (by decide)
    (φ₁.toLinearMap.comp (𝒜₁ d₁).subtype) _
    (φ₂.toLinearMap.comp (𝒜₂ d₂).subtype) _
    ((𝒜 d).subtype.comp m) h1 (fun x y ↦ hm_val x y) u v).symm

omit [CharP K 3] in
/-- Membership of `x * y' - x' * y` in `layerNum (P - 1) 1` over an abstract ring `R`. -/
lemma ver3Alg_odd_mul_odd_mem {R : Type*} [Ring R] [Algebra K R] {P : R →ₐ[K] R}
    {x y x' y' : R} (hx0 : (P.toLinearMap - 1) x = 0) (hx' : (P.toLinearMap - 1) x' = x)
    (hy0 : (P.toLinearMap - 1) y = 0) (hy' : (P.toLinearMap - 1) y' = y) :
    x * y' - x' * y ∈ layerNum (P.toLinearMap - 1) 1 :=
  mem_layerNum_one (ver3Bilin22_elem_ker (isUnipBilin_algMul P) hx0 hx' hy0 hy')

/-- Product of two odd elements in `Ver3Alg K P` over an abstract ring `R` (avoids unfolding
concrete ring instances during `isDefEq`). -/
lemma ver3Alg_odd_mul_odd {R : Type*} [Ring R] [Algebra K R] {P : R →ₐ[K] R}
    (x y : layerNum (P.toLinearMap - 1) 2) {x' y' : R}
    (hx' : (P.toLinearMap - 1) x' = x.1) (hy' : (P.toLinearMap - 1) y' = y.1) :
    ((⟨0, Submodule.Quotient.mk x⟩ : Ver3Alg K P) * ⟨0, Submodule.Quotient.mk y⟩) =
      ⟨Submodule.Quotient.mk ⟨x.1 * y' - x' * y.1,
        ver3Alg_odd_mul_odd_mem (LinearMap.mem_ker.mp x.2.1) hx'
          (LinearMap.mem_ker.mp y.2.1) hy'⟩, 0⟩ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine Ver3Alg.ext ?_ (by simp)
  simp only [Ver3Alg.mul_even, map_zero, zero_add]
  exact ver3Bilin22_mk (LinearMap.mul K R) (isUnipBilin_algMul P) x y hx' hy'

/-- Product of an even and an odd element in `Ver3Alg K P` vanishes if their representatives
multiply to `0` in `R`. -/
lemma ver3Alg_even_mul_odd_eq_zero {R : Type*} [Ring R] [Algebra K R] {P : R →ₐ[K] R}
    (x : layerNum (P.toLinearMap - 1) 1) (y : layerNum (P.toLinearMap - 1) 2)
    (h0 : x.1 * y.1 = 0) :
    ((⟨Submodule.Quotient.mk x, 0⟩ : Ver3Alg K P) * ⟨0, Submodule.Quotient.mk y⟩) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let DP : Module.End K R := P.toLinearMap - 1
  refine Ver3Alg.ext (by simp) ?_
  simp only [Ver3Alg.mul_odd, map_zero, add_zero, Ver3Alg.zero_odd]
  rw [verPBilin1c_mk 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide),
    Submodule.Quotient.mk_eq_zero]
  refine ⟨LinearMap.mem_ker.mpr (by change DP (x.1 * y.1) = 0; rw [h0, map_zero]),
    ⟨0, by change (DP ^ 2) 0 = x.1 * y.1; rw [map_zero, h0]⟩⟩

/-- Canonical degree-`n` even projection `Ver3Alg K P →ₗ[K] BottomLayer D 1`, for any operator
`D : Module.End K (𝒜 n)` equal pointwise to `gradedEnd 𝒜 P hP n - 1`. -/
noncomputable def gradedVer3Proj₁ {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n : ℕ)
    {D : Module.End K (𝒜 n)} (hD : ∀ x, (gradedEnd 𝒜 P hP n - 1) x = D x) :
    Ver3Alg K P →ₗ[K] BottomLayer D 1 :=
  let projEven : Ver3Alg K P →ₗ[K] BottomLayer (P.toLinearMap - 1) 1 :=
    { toFun := Ver3Alg.even
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (bottomLayerHom (gradedEnd 𝒜 P hP n - 1) D LinearMap.id hD 1).comp
    ((gradedProjBL 𝒜 P hP n 1).comp projEven)

/-- Canonical degree-`n` odd projection `Ver3Alg K P →ₗ[K] BottomLayer D 2`, for any operator
`D : Module.End K (𝒜 n)` equal pointwise to `gradedEnd 𝒜 P hP n - 1`. -/
noncomputable def gradedVer3Proj₂ {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n : ℕ)
    {D : Module.End K (𝒜 n)} (hD : ∀ x, (gradedEnd 𝒜 P hP n - 1) x = D x) :
    Ver3Alg K P →ₗ[K] BottomLayer D 2 :=
  let projOdd : Ver3Alg K P →ₗ[K] BottomLayer (P.toLinearMap - 1) 2 :=
    { toFun := Ver3Alg.odd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (bottomLayerHom (gradedEnd 𝒜 P hP n - 1) D LinearMap.id hD 2).comp
    ((gradedProjBL 𝒜 P hP n 2).comp projOdd)

lemma gradedVer3Proj₁_mk_homog {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n : ℕ)
    {D : Module.End K (𝒜 n)} (hD : ∀ x, (gradedEnd 𝒜 P hP n - 1) x = D x)
    (u : 𝒜 n) (hu : u.1 ∈ layerNum (P.toLinearMap - 1) 1) (hu' : u ∈ layerNum D 1)
    (w : BottomLayer (P.toLinearMap - 1) 2) :
    gradedVer3Proj₁ 𝒜 P hP n hD ⟨Submodule.Quotient.mk ⟨u.1, hu⟩, w⟩ =
      Submodule.Quotient.mk ⟨u, hu'⟩ := by
  dsimp only [gradedVer3Proj₁, gradedProjBL, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (gradedDegProj_subtype 𝒜 n u))

lemma gradedVer3Proj₂_mk_homog {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n) (n : ℕ)
    {D : Module.End K (𝒜 n)} (hD : ∀ x, (gradedEnd 𝒜 P hP n - 1) x = D x)
    (w : BottomLayer (P.toLinearMap - 1) 1)
    (u : 𝒜 n) (hu : u.1 ∈ layerNum (P.toLinearMap - 1) 2) (hu' : u ∈ layerNum D 2) :
    gradedVer3Proj₂ 𝒜 P hP n hD ⟨w, Submodule.Quotient.mk ⟨u.1, hu⟩⟩ =
      Submodule.Quotient.mk ⟨u, hu'⟩ := by
  dsimp only [gradedVer3Proj₂, gradedProjBL, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (gradedDegProj_subtype 𝒜 n u))

lemma gradedVer3Proj₁_one {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    {D : Module.End K (𝒜 0)} (hD : ∀ x, (gradedEnd 𝒜 P hP 0 - 1) x = D x)
    (h1 : (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0) ∈ layerNum D 1) :
    gradedVer3Proj₁ 𝒜 P hP 0 hD 1 =
      Submodule.Quotient.mk ⟨⟨1, SetLike.GradedOne.one_mem⟩, h1⟩ :=
  gradedVer3Proj₁_mk_homog 𝒜 P hP 0 hD ⟨1, SetLike.GradedOne.one_mem⟩
    (Ver3Alg.oneLayer P).2 h1 0

lemma gradedVer3Proj₁_natural {R₁ R₂ : Type*} [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (φ : R₁ →ₐ[K] R₂) (hφP : ∀ x, φ (P₁ x) = P₂ (φ x))
    (hφ : ∀ n (x : 𝒜₁ n), φ x.1 ∈ 𝒜₂ n) (n : ℕ)
    {D₁ : Module.End K (𝒜₁ n)} (hD₁ : ∀ x, (gradedEnd 𝒜₁ P₁ hP₁ n - 1) x = D₁ x)
    {D₂ : Module.End K (𝒜₂ n)} (hD₂ : ∀ y, (gradedEnd 𝒜₂ P₂ hP₂ n - 1) y = D₂ y)
    (f : 𝒜₁ n →ₗ[K] 𝒜₂ n) (hf : ∀ x, (f x : R₂) = φ x.1) (hfD : ∀ x, f (D₁ x) = D₂ (f x))
    (z : Ver3Alg K P₁) :
    bottomLayerHom D₁ D₂ f hfD 1 (gradedVer3Proj₁ 𝒜₁ P₁ hP₁ n hD₁ z) =
      gradedVer3Proj₁ 𝒜₂ P₂ hP₂ n hD₂ (Ver3Alg.map φ hφP z) := by
  dsimp only [gradedVer3Proj₁, gradedProjBL, Ver3Alg.map, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  induction z.even using Submodule.Quotient.induction_on with
  | H u =>
    simp only [bottomLayerHom_mkQ]
    refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext ?_))
    change (f (gradedDegProj 𝒜₁ n u.1) : R₂) = (gradedDegProj 𝒜₂ n (φ u.1) : R₂)
    rw [hf]
    exact (gradedDegProj_comm_algHom 𝒜₁ 𝒜₂ φ hφ n u.1).symm

lemma gradedVer3Proj₂_natural {R₁ R₂ : Type*} [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (φ : R₁ →ₐ[K] R₂) (hφP : ∀ x, φ (P₁ x) = P₂ (φ x))
    (hφ : ∀ n (x : 𝒜₁ n), φ x.1 ∈ 𝒜₂ n) (n : ℕ)
    {D₁ : Module.End K (𝒜₁ n)} (hD₁ : ∀ x, (gradedEnd 𝒜₁ P₁ hP₁ n - 1) x = D₁ x)
    {D₂ : Module.End K (𝒜₂ n)} (hD₂ : ∀ y, (gradedEnd 𝒜₂ P₂ hP₂ n - 1) y = D₂ y)
    (f : 𝒜₁ n →ₗ[K] 𝒜₂ n) (hf : ∀ x, (f x : R₂) = φ x.1) (hfD : ∀ x, f (D₁ x) = D₂ (f x))
    (z : Ver3Alg K P₁) :
    bottomLayerHom D₁ D₂ f hfD 2 (gradedVer3Proj₂ 𝒜₁ P₁ hP₁ n hD₁ z) =
      gradedVer3Proj₂ 𝒜₂ P₂ hP₂ n hD₂ (Ver3Alg.map φ hφP z) := by
  dsimp only [gradedVer3Proj₂, gradedProjBL, Ver3Alg.map, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  induction z.odd using Submodule.Quotient.induction_on with
  | H u =>
    simp only [bottomLayerHom_mkQ]
    refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext ?_))
    change (f (gradedDegProj 𝒜₁ n u.1) : R₂) = (gradedDegProj 𝒜₂ n (φ u.1) : R₂)
    rw [hf]
    exact (gradedDegProj_comm_algHom 𝒜₁ 𝒜₂ φ hφ n u.1).symm

lemma gradedVer3Proj₁_mul_even_even {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    {d₁ d₂ d : ℕ}
    {D₁ : Module.End K (𝒜₁ d₁)} (hD₁ : ∀ x, (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) x = D₁ x)
    {D₂ : Module.End K (𝒜₂ d₂)} (hD₂ : ∀ y, (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) y = D₂ y)
    {D : Module.End K (𝒜 d)} (hD : ∀ z, (gradedEnd 𝒜 P hP d - 1) z = D z)
    (m : 𝒜₁ d₁ ⊗[K] 𝒜₂ d₂ →ₗ[K] 𝒜 d)
    (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : R) = φ₁ x.1 * φ₂ y.1)
    (hm_D : ∀ z, m (tensorDiff D₁ D₂ z) = D (m z))
    {z₁ : Ver3Alg K P₁} {z₂ : Ver3Alg K P₂}
    (hz₁ : IsHomogVer3 𝒜₁ P₁ hP₁ d₁ true z₁) (hz₂ : IsHomogVer3 𝒜₂ P₂ hP₂ d₂ true z₂) :
    gradedVer3Proj₁ 𝒜 P hP d hD (Ver3Alg.map φ₁ hφ₁P z₁ * Ver3Alg.map φ₂ hφ₂P z₂) =
      bottomLayerHom (tensorDiff D₁ D₂) D m hm_D 1
        (ver3TensorMap₁ D₁ D₂
          (gradedVer3Proj₁ 𝒜₁ P₁ hP₁ d₁ hD₁ z₁ ⊗ₜ[K] gradedVer3Proj₁ 𝒜₂ P₂ hP₂ d₂ hD₂ z₂, 0)) := by
  rcases hz₁ with ⟨u, rfl⟩
  rcases hz₂ with ⟨v, rfl⟩
  have hm_Dg : ∀ z, m (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (gradedEnd 𝒜 P hP d - 1) (m z) := fun z ↦ by
    have htd : tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z =
        tensorDiff D₁ D₂ z := by
      congr 2 <;> (apply LinearMap.ext; assumption)
    rw [htd, hm_D, hD]
  have hproj := gradedProjBL_mul_even_even 𝒜₁ 𝒜₂ 𝒜 P₁ hP₁ P₂ hP₂ P hP φ₁ hφ₁P φ₂ hφ₂P
    m hm_val hm_Dg u v
  have hL : gradedVer3Proj₁ 𝒜 P hP d hD
        (Ver3Alg.map φ₁ hφ₁P ⟨gradedSubBL 𝒜₁ P₁ hP₁ d₁ 1 u, 0⟩ *
          Ver3Alg.map φ₂ hφ₂P ⟨gradedSubBL 𝒜₂ P₂ hP₂ d₂ 1 v, 0⟩) =
      bottomLayerHom (gradedEnd 𝒜 P hP d - 1) D LinearMap.id hD 1
        (bottomLayerHom _ _ m hm_Dg 1 (ver3TensorMap₁ _ _ (u ⊗ₜ[K] v, 0))) := by
    dsimp only [gradedVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hproj]
  have hu : gradedVer3Proj₁ 𝒜₁ P₁ hP₁ d₁ hD₁ ⟨gradedSubBL 𝒜₁ P₁ hP₁ d₁ 1 u, 0⟩ =
      bottomLayerHom (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) D₁ LinearMap.id hD₁ 1 u := by
    dsimp only [gradedVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [gradedProjBL_subBL]
  have hv : gradedVer3Proj₁ 𝒜₂ P₂ hP₂ d₂ hD₂ ⟨gradedSubBL 𝒜₂ P₂ hP₂ d₂ 1 v, 0⟩ =
      bottomLayerHom (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) D₂ LinearMap.id hD₂ 1 v := by
    dsimp only [gradedVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [gradedProjBL_subBL]
  rw [hL, hu, hv]
  have hnat := ver3TensorMap₁_comp LinearMap.id hD₁ LinearMap.id hD₂ (u ⊗ₜ[K] v, 0)
  simp only [TensorProduct.map_tmul, map_zero] at hnat
  rw [← hnat]
  induction ver3TensorMap₁ _ _ (u ⊗ₜ[K] v, 0) using Submodule.Quotient.induction_on with
  | H w =>
    simp only [bottomLayerHom_mkQ]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change m w.1 = m (TensorProduct.map LinearMap.id LinearMap.id w.1)
    rw [TensorProduct.map_id, LinearMap.id_apply]

lemma gradedVer3Proj₁_mul_odd_odd {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    {d₁ d₂ d : ℕ}
    {D₁ : Module.End K (𝒜₁ d₁)} (hD₁ : ∀ x, (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) x = D₁ x)
    {D₂ : Module.End K (𝒜₂ d₂)} (hD₂ : ∀ y, (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) y = D₂ y)
    {D : Module.End K (𝒜 d)} (hD : ∀ z, (gradedEnd 𝒜 P hP d - 1) z = D z)
    (m : 𝒜₁ d₁ ⊗[K] 𝒜₂ d₂ →ₗ[K] 𝒜 d)
    (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : R) = φ₁ x.1 * φ₂ y.1)
    (hm_D : ∀ z, m (tensorDiff D₁ D₂ z) = D (m z))
    {z₁ : Ver3Alg K P₁} {z₂ : Ver3Alg K P₂}
    (hz₁ : IsHomogVer3 𝒜₁ P₁ hP₁ d₁ false z₁) (hz₂ : IsHomogVer3 𝒜₂ P₂ hP₂ d₂ false z₂) :
    gradedVer3Proj₁ 𝒜 P hP d hD (Ver3Alg.map φ₁ hφ₁P z₁ * Ver3Alg.map φ₂ hφ₂P z₂) =
      bottomLayerHom (tensorDiff D₁ D₂) D m hm_D 1
        (ver3TensorMap₁ D₁ D₂
          (0, gradedVer3Proj₂ 𝒜₁ P₁ hP₁ d₁ hD₁ z₁ ⊗ₜ[K] gradedVer3Proj₂ 𝒜₂ P₂ hP₂ d₂ hD₂ z₂)) := by
  rcases hz₁ with ⟨u, rfl⟩
  rcases hz₂ with ⟨v, rfl⟩
  have hm_Dg : ∀ z, m (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (gradedEnd 𝒜 P hP d - 1) (m z) := fun z ↦ by
    have htd : tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z =
        tensorDiff D₁ D₂ z := by
      congr 2 <;> (apply LinearMap.ext; assumption)
    rw [htd, hm_D, hD]
  have hproj := gradedProjBL_mul_odd_odd 𝒜₁ 𝒜₂ 𝒜 P₁ hP₁ P₂ hP₂ P hP φ₁ hφ₁P φ₂ hφ₂P
    m hm_val hm_Dg u v
  have hL : gradedVer3Proj₁ 𝒜 P hP d hD
        (Ver3Alg.map φ₁ hφ₁P ⟨0, gradedSubBL 𝒜₁ P₁ hP₁ d₁ 2 u⟩ *
          Ver3Alg.map φ₂ hφ₂P ⟨0, gradedSubBL 𝒜₂ P₂ hP₂ d₂ 2 v⟩) =
      bottomLayerHom (gradedEnd 𝒜 P hP d - 1) D LinearMap.id hD 1
        (bottomLayerHom _ _ m hm_Dg 1 (ver3TensorMap₁ _ _ (0, u ⊗ₜ[K] v))) := by
    dsimp only [gradedVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hproj]
  have hu : gradedVer3Proj₂ 𝒜₁ P₁ hP₁ d₁ hD₁ ⟨0, gradedSubBL 𝒜₁ P₁ hP₁ d₁ 2 u⟩ =
      bottomLayerHom (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) D₁ LinearMap.id hD₁ 2 u := by
    dsimp only [gradedVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [gradedProjBL_subBL]
  have hv : gradedVer3Proj₂ 𝒜₂ P₂ hP₂ d₂ hD₂ ⟨0, gradedSubBL 𝒜₂ P₂ hP₂ d₂ 2 v⟩ =
      bottomLayerHom (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) D₂ LinearMap.id hD₂ 2 v := by
    dsimp only [gradedVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [gradedProjBL_subBL]
  rw [hL, hu, hv]
  have hnat := ver3TensorMap₁_comp LinearMap.id hD₁ LinearMap.id hD₂ (0, u ⊗ₜ[K] v)
  simp only [TensorProduct.map_tmul, map_zero] at hnat
  rw [← hnat]
  induction ver3TensorMap₁ _ _ (0, u ⊗ₜ[K] v) using Submodule.Quotient.induction_on with
  | H w =>
    simp only [bottomLayerHom_mkQ]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change m w.1 = m (TensorProduct.map LinearMap.id LinearMap.id w.1)
    rw [TensorProduct.map_id, LinearMap.id_apply]

lemma gradedVer3Proj₂_mul_even_odd {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    {d₁ d₂ d : ℕ}
    {D₁ : Module.End K (𝒜₁ d₁)} (hD₁ : ∀ x, (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) x = D₁ x)
    {D₂ : Module.End K (𝒜₂ d₂)} (hD₂ : ∀ y, (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) y = D₂ y)
    {D : Module.End K (𝒜 d)} (hD : ∀ z, (gradedEnd 𝒜 P hP d - 1) z = D z)
    (m : 𝒜₁ d₁ ⊗[K] 𝒜₂ d₂ →ₗ[K] 𝒜 d)
    (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : R) = φ₁ x.1 * φ₂ y.1)
    (hm_D : ∀ z, m (tensorDiff D₁ D₂ z) = D (m z))
    {z₁ : Ver3Alg K P₁} {z₂ : Ver3Alg K P₂}
    (hz₁ : IsHomogVer3 𝒜₁ P₁ hP₁ d₁ true z₁) (hz₂ : IsHomogVer3 𝒜₂ P₂ hP₂ d₂ false z₂) :
    gradedVer3Proj₂ 𝒜 P hP d hD (Ver3Alg.map φ₁ hφ₁P z₁ * Ver3Alg.map φ₂ hφ₂P z₂) =
      bottomLayerHom (tensorDiff D₁ D₂) D m hm_D 2
        (ver3TensorMap₂ D₁ D₂
          (gradedVer3Proj₁ 𝒜₁ P₁ hP₁ d₁ hD₁ z₁ ⊗ₜ[K] gradedVer3Proj₂ 𝒜₂ P₂ hP₂ d₂ hD₂ z₂, 0)) := by
  rcases hz₁ with ⟨u, rfl⟩
  rcases hz₂ with ⟨v, rfl⟩
  have hm_Dg : ∀ z, m (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (gradedEnd 𝒜 P hP d - 1) (m z) := fun z ↦ by
    have htd : tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z =
        tensorDiff D₁ D₂ z := by
      congr 2 <;> (apply LinearMap.ext; assumption)
    rw [htd, hm_D, hD]
  have hproj := gradedProjBL_mul_even_odd 𝒜₁ 𝒜₂ 𝒜 P₁ hP₁ P₂ hP₂ P hP φ₁ hφ₁P φ₂ hφ₂P
    m hm_val hm_Dg u v
  have hL : gradedVer3Proj₂ 𝒜 P hP d hD
        (Ver3Alg.map φ₁ hφ₁P ⟨gradedSubBL 𝒜₁ P₁ hP₁ d₁ 1 u, 0⟩ *
          Ver3Alg.map φ₂ hφ₂P ⟨0, gradedSubBL 𝒜₂ P₂ hP₂ d₂ 2 v⟩) =
      bottomLayerHom (gradedEnd 𝒜 P hP d - 1) D LinearMap.id hD 2
        (bottomLayerHom _ _ m hm_Dg 2 (ver3TensorMap₂ _ _ (u ⊗ₜ[K] v, 0))) := by
    dsimp only [gradedVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hproj]
  have hu : gradedVer3Proj₁ 𝒜₁ P₁ hP₁ d₁ hD₁ ⟨gradedSubBL 𝒜₁ P₁ hP₁ d₁ 1 u, 0⟩ =
      bottomLayerHom (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) D₁ LinearMap.id hD₁ 1 u := by
    dsimp only [gradedVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [gradedProjBL_subBL]
  have hv : gradedVer3Proj₂ 𝒜₂ P₂ hP₂ d₂ hD₂ ⟨0, gradedSubBL 𝒜₂ P₂ hP₂ d₂ 2 v⟩ =
      bottomLayerHom (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) D₂ LinearMap.id hD₂ 2 v := by
    dsimp only [gradedVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [gradedProjBL_subBL]
  rw [hL, hu, hv]
  have hnat := ver3TensorMap₂_comp LinearMap.id hD₁ LinearMap.id hD₂ (u ⊗ₜ[K] v, 0)
  simp only [TensorProduct.map_tmul, map_zero] at hnat
  rw [← hnat]
  induction ver3TensorMap₂ _ _ (u ⊗ₜ[K] v, 0) using Submodule.Quotient.induction_on with
  | H w =>
    simp only [bottomLayerHom_mkQ]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change m w.1 = m (TensorProduct.map LinearMap.id LinearMap.id w.1)
    rw [TensorProduct.map_id, LinearMap.id_apply]

lemma gradedVer3Proj₂_mul_odd_even {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    {d₁ d₂ d : ℕ}
    {D₁ : Module.End K (𝒜₁ d₁)} (hD₁ : ∀ x, (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) x = D₁ x)
    {D₂ : Module.End K (𝒜₂ d₂)} (hD₂ : ∀ y, (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) y = D₂ y)
    {D : Module.End K (𝒜 d)} (hD : ∀ z, (gradedEnd 𝒜 P hP d - 1) z = D z)
    (m : 𝒜₁ d₁ ⊗[K] 𝒜₂ d₂ →ₗ[K] 𝒜 d)
    (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : R) = φ₁ x.1 * φ₂ y.1)
    (hm_D : ∀ z, m (tensorDiff D₁ D₂ z) = D (m z))
    {z₁ : Ver3Alg K P₁} {z₂ : Ver3Alg K P₂}
    (hz₁ : IsHomogVer3 𝒜₁ P₁ hP₁ d₁ false z₁) (hz₂ : IsHomogVer3 𝒜₂ P₂ hP₂ d₂ true z₂) :
    gradedVer3Proj₂ 𝒜 P hP d hD (Ver3Alg.map φ₁ hφ₁P z₁ * Ver3Alg.map φ₂ hφ₂P z₂) =
      bottomLayerHom (tensorDiff D₁ D₂) D m hm_D 2
        (ver3TensorMap₂ D₁ D₂
          (0, gradedVer3Proj₂ 𝒜₁ P₁ hP₁ d₁ hD₁ z₁ ⊗ₜ[K] gradedVer3Proj₁ 𝒜₂ P₂ hP₂ d₂ hD₂ z₂)) := by
  rcases hz₁ with ⟨u, rfl⟩
  rcases hz₂ with ⟨v, rfl⟩
  have hm_Dg : ∀ z, m (tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z) =
      (gradedEnd 𝒜 P hP d - 1) (m z) := fun z ↦ by
    have htd : tensorDiff (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) z =
        tensorDiff D₁ D₂ z := by
      congr 2 <;> (apply LinearMap.ext; assumption)
    rw [htd, hm_D, hD]
  have hproj := gradedProjBL_mul_odd_even 𝒜₁ 𝒜₂ 𝒜 P₁ hP₁ P₂ hP₂ P hP φ₁ hφ₁P φ₂ hφ₂P
    m hm_val hm_Dg u v
  have hL : gradedVer3Proj₂ 𝒜 P hP d hD
        (Ver3Alg.map φ₁ hφ₁P ⟨0, gradedSubBL 𝒜₁ P₁ hP₁ d₁ 2 u⟩ *
          Ver3Alg.map φ₂ hφ₂P ⟨gradedSubBL 𝒜₂ P₂ hP₂ d₂ 1 v, 0⟩) =
      bottomLayerHom (gradedEnd 𝒜 P hP d - 1) D LinearMap.id hD 2
        (bottomLayerHom _ _ m hm_Dg 2 (ver3TensorMap₂ _ _ (0, u ⊗ₜ[K] v))) := by
    dsimp only [gradedVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hproj]
  have hu : gradedVer3Proj₂ 𝒜₁ P₁ hP₁ d₁ hD₁ ⟨0, gradedSubBL 𝒜₁ P₁ hP₁ d₁ 2 u⟩ =
      bottomLayerHom (gradedEnd 𝒜₁ P₁ hP₁ d₁ - 1) D₁ LinearMap.id hD₁ 2 u := by
    dsimp only [gradedVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [gradedProjBL_subBL]
  have hv : gradedVer3Proj₁ 𝒜₂ P₂ hP₂ d₂ hD₂ ⟨gradedSubBL 𝒜₂ P₂ hP₂ d₂ 1 v, 0⟩ =
      bottomLayerHom (gradedEnd 𝒜₂ P₂ hP₂ d₂ - 1) D₂ LinearMap.id hD₂ 1 v := by
    dsimp only [gradedVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [gradedProjBL_subBL]
  rw [hL, hu, hv]
  have hnat := ver3TensorMap₂_comp LinearMap.id hD₁ LinearMap.id hD₂ (0, u ⊗ₜ[K] v)
  simp only [TensorProduct.map_tmul, map_zero] at hnat
  rw [← hnat]
  induction ver3TensorMap₂ _ _ (0, u ⊗ₜ[K] v) using Submodule.Quotient.induction_on with
  | H w =>
    simp only [bottomLayerHom_mkQ]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change m w.1 = m (TensorProduct.map LinearMap.id LinearMap.id w.1)
    rw [TensorProduct.map_id, LinearMap.id_apply]

end Char3GradedVer3

/-- Coercion of `exteriorPower.map n f` to `ExteriorAlgebra K N` equals `ExteriorAlgebra.map f`. -/
lemma exteriorPower_map_coe {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (n : ℕ) (x : ⋀[K]^n M) :
    (exteriorPower.map n f x : ExteriorAlgebra K N) = ExteriorAlgebra.map f x.1 := by
  let L₁ : (⋀[K]^n M) →ₗ[K] ExteriorAlgebra K N :=
    (⋀[K]^n N).subtype.comp (exteriorPower.map n f)
  let L₂ : (⋀[K]^n M) →ₗ[K] ExteriorAlgebra K N :=
    (ExteriorAlgebra.map f).toLinearMap.comp (⋀[K]^n M).subtype
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext; intro u
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun heq x

/-- `ExteriorAlgebra.map f` preserves every exterior power `⋀[K]^n`. -/
lemma exteriorAlgebra_map_mem {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (n : ℕ) (x : ⋀[K]^n M) :
    ExteriorAlgebra.map f x.1 ∈ ⋀[K]^n N := by
  rw [← exteriorPower_map_coe]
  exact (exteriorPower.map n f x).2

lemma gradedEnd_exteriorAlgebra_eq_extMap {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (n : ℕ) :
    gradedEnd (fun i ↦ ⋀[K]^i M) (ExteriorAlgebra.map f) (exteriorAlgebra_map_mem f) n =
      extMap n f := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  exact (exteriorPower_map_coe f n x).symm

/-- Coercion of `extProdSummand` to `ExteriorAlgebra K (M × N)` is the product of `inl` and `inr`
images. -/
lemma extProdSummand_coe {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (r : ℕ) (i : Fin (r + 1))
    (x : ⋀[K]^i.1 M) (y : ⋀[K]^(r - i.1) N) :
    (extProdSummand K M N r i (x ⊗ₜ[K] y) : ExteriorAlgebra K (M × N)) =
      ExteriorAlgebra.map (LinearMap.inl K M N) x.1 *
        ExteriorAlgebra.map (LinearMap.inr K M N) y.1 := by
  let L₁ : (⋀[K]^i.1 M) →ₗ[K] (⋀[K]^(r - i.1) N) →ₗ[K] ExteriorAlgebra K (M × N) :=
    LinearMap.mk₂ K (fun a b ↦ (extProdSummand K M N r i (a ⊗ₜ[K] b) : ExteriorAlgebra K (M × N)))
      (fun _ _ _ ↦ by rw [TensorProduct.add_tmul, map_add, Submodule.coe_add])
      (fun _ _ _ ↦ by rw [← TensorProduct.smul_tmul', map_smul, SetLike.val_smul])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, map_add, Submodule.coe_add])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, map_smul, SetLike.val_smul])
  let L₂ : (⋀[K]^i.1 M) →ₗ[K] (⋀[K]^(r - i.1) N) →ₗ[K] ExteriorAlgebra K (M × N) :=
    LinearMap.mk₂ K
      (fun a b ↦ ExteriorAlgebra.map (LinearMap.inl K M N) a.1 *
        ExteriorAlgebra.map (LinearMap.inr K M N) b.1)
      (fun _ _ _ ↦ by rw [Submodule.coe_add, map_add, add_mul])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [Submodule.coe_add, map_add, mul_add])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, map_smul, mul_smul_comm])
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    change (extProdSummand K M N r i
      (exteriorPower.ιMulti K i.1 u ⊗ₜ[K] exteriorPower.ιMulti K (r - i.1) v) :
        ExteriorAlgebra K (M × N)) =
      ExteriorAlgebra.map (LinearMap.inl K M N) (exteriorPower.ιMulti K i.1 u).1 *
        ExteriorAlgebra.map (LinearMap.inr K M N) (exteriorPower.ιMulti K (r - i.1) v).1
    rw [extProdSummand_tmul_ιMulti]
    have hofEq : ∀ {a b : ℕ} (h : a = b) (z : ⋀[K]^a (M × N)),
        (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M × N)) h) z :
          ExteriorAlgebra K (M × N)) = z.1 := by
      rintro a _ rfl z; rfl
    rw [hofEq (by have := i.2; omega), exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

/-- Graded anti-commutativity of homogeneous elements in `ExteriorAlgebra K M`. -/
lemma exteriorAlgebra_mul_anticomm {M : Type*} [AddCommGroup M] [Module K M]
    {a b : ℕ} (x : ⋀[K]^a M) (y : ⋀[K]^b M) :
    x.1 * y.1 = ((-1 : ℤˣ) ^ (b * a)) • (y.1 * x.1) := by
  let L₁ : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) →ₗ[K] ExteriorAlgebra K M :=
    LinearMap.mk₂ K (fun u v ↦ u.1 * v.1)
      (fun _ _ _ ↦ by rw [Submodule.coe_add, add_mul])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [Submodule.coe_add, mul_add])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, mul_smul_comm])
  let L₂ : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) →ₗ[K] ExteriorAlgebra K M :=
    LinearMap.mk₂ K (fun u v ↦ ((-1 : ℤˣ) ^ (b * a)) • (v.1 * u.1))
      (fun _ _ _ ↦ by rw [Submodule.coe_add, mul_add, smul_add])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, mul_smul_comm, smul_comm])
      (fun _ _ _ ↦ by rw [Submodule.coe_add, add_mul, smul_add])
      (fun _ _ _ ↦ by rw [SetLike.val_smul, smul_mul_assoc, smul_comm])
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm K u v
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

lemma extMapLinearEquiv_coe {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (a : ℕ) (e : M ≃ₗ[K] N) (z : ⋀[K]^a M) :
    (extMapLinearEquiv a e z : ExteriorAlgebra K N) = ExteriorAlgebra.map e.toLinearMap z.1 :=
  exteriorPower_map_coe e.toLinearMap a z

lemma bottomLayerPiEquiv_symm_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (DQ : ∀ i, Module.End K (Q i)) (c : ℕ) (i : ι) (w : BottomLayer (DQ i) c) :
    (bottomLayerPiEquiv DQ c).symm (LinearMap.single K (fun k ↦ BottomLayer (DQ k) c) i w) =
      bottomLayerHom (DQ i) (LinearMap.piMap DQ) (LinearMap.single K Q i)
        (fun x ↦ by
          funext j; by_cases hj : j = i
          · subst hj; simp [LinearMap.piMap]
          · simp [LinearMap.piMap, Pi.single_eq_of_ne hj]) c w := by
  apply (bottomLayerPiEquiv DQ c).injective
  rw [LinearEquiv.apply_symm_apply]
  induction w using Submodule.Quotient.induction_on with
  | H u =>
    funext j
    rw [bottomLayerHom_mkQ]
    have hproj_comm : ∀ x, LinearMap.proj (R := K) (φ := Q) j (LinearMap.piMap DQ x) =
        DQ j (LinearMap.proj (R := K) (φ := Q) j x) := fun _ ↦ rfl
    change LinearMap.single K (fun k ↦ BottomLayer (DQ k) c) i (Submodule.Quotient.mk u) j =
      bottomLayerHom (LinearMap.piMap DQ) (DQ j) (LinearMap.proj (R := K) (φ := Q) j)
        hproj_comm c (Submodule.Quotient.mk ⟨LinearMap.single K Q i u.1,
          ⟨LinearMap.mem_ker.mpr (by
              funext k; by_cases hk : k = i
              · subst hk; simp [LinearMap.piMap, LinearMap.mem_ker.mp u.2.1]
              · simp [LinearMap.piMap, Pi.single_eq_of_ne hk]),
            by
              rcases u.2.2 with ⟨w, hw⟩
              refine ⟨LinearMap.single K Q i w, ?_⟩
              have hpow : ∀ t (v : Q i),
                  ((LinearMap.piMap DQ) ^ t) (LinearMap.single K Q i v) =
                    LinearMap.single K Q i ((DQ i ^ t) v) := fun t ↦ by
                induction t with
                | zero => intro _; rfl
                | succ t iht =>
                  intro v
                  rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, iht]
                  funext k; by_cases hk : k = i
                  · subst hk; simp [LinearMap.piMap]
                  · simp [LinearMap.piMap, Pi.single_eq_of_ne hk]
              rw [hpow, hw]⟩⟩)
    rw [bottomLayerHom_mkQ]
    by_cases hj : j = i
    · subst hj
      simp only [LinearMap.single_apply, Pi.single_eq_same]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      simp
    · simp only [LinearMap.single_apply, Pi.single_eq_of_ne hj]
      symm
      rw [Submodule.Quotient.mk_eq_zero]
      have h0 : LinearMap.proj (R := K) (φ := Q) j (LinearMap.single K Q i u.1) = 0 := by
        simp [Pi.single_eq_of_ne hj]
      refine ⟨LinearMap.mem_ker.mpr (by
          change DQ j (LinearMap.proj (R := K) (φ := Q) j (LinearMap.single K Q i u.1)) = 0
          rw [h0, map_zero]),
        ⟨0, by
          change (DQ j ^ c) 0 = LinearMap.proj (R := K) (φ := Q) j (LinearMap.single K Q i u.1)
          rw [map_zero, h0]⟩⟩

lemma bottomLayerEquiv_trans_piSymm_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    {W : Type*} [AddCommGroup W] [Module K W]
    (DQ : ∀ i, Module.End K (Q i)) (DW : Module.End K W)
    (e : (∀ i, Q i) ≃ₗ[K] W) (he : ∀ w, e (LinearMap.piMap DQ w) = DW (e w))
    (c : ℕ) (i : ι) (m : Q i →ₗ[K] W) (hm : ∀ x, m x = e (LinearMap.single K Q i x))
    (hsingle : ∀ x, m (DQ i x) = DW (m x)) (w : BottomLayer (DQ i) c) :
    ((bottomLayerPiEquiv DQ c).symm.trans (bottomLayerEquiv (LinearMap.piMap DQ) DW e he c))
        (LinearMap.single K (fun k ↦ BottomLayer (DQ k) c) i w) =
      bottomLayerHom (DQ i) DW m hsingle c w := by
  dsimp only [LinearEquiv.trans_apply]
  rw [bottomLayerPiEquiv_symm_single]
  induction w using Submodule.Quotient.induction_on with
  | H u =>
    rw [bottomLayerHom_mkQ, bottomLayerEquiv_mkQ, bottomLayerHom_mkQ]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hm u.1).symm)

/-- Canonical distributivity equivalence `(A ⊗ R) × (B ⊗ R) ≃ₗ[K] (A × B) ⊗ R`. -/
noncomputable def prodTensorRightEquiv (A B R : Type*) [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup R] [Module K R] :
    ((A ⊗[K] R) × (B ⊗[K] R)) ≃ₗ[K] ((A × B) ⊗[K] R) :=
  LinearEquiv.ofLinearMap
    ((LinearMap.rTensor R (LinearMap.inl K A B)).comp (LinearMap.fst K _ _) +
      (LinearMap.rTensor R (LinearMap.inr K A B)).comp (LinearMap.snd K _ _))
    (LinearMap.prod (LinearMap.rTensor R (LinearMap.fst K A B))
      (LinearMap.rTensor R (LinearMap.snd K A B)))
    (by
      apply TensorProduct.ext'; rintro ⟨a, b⟩ r
      change LinearMap.rTensor R (LinearMap.inl K A B)
          (LinearMap.rTensor R (LinearMap.fst K A B) ((a, b) ⊗ₜ[K] r)) +
        LinearMap.rTensor R (LinearMap.inr K A B)
          (LinearMap.rTensor R (LinearMap.snd K A B) ((a, b) ⊗ₜ[K] r)) = (a, b) ⊗ₜ[K] r
      simp only [LinearMap.rTensor_tmul, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.inl_apply, LinearMap.inr_apply]
      rw [← TensorProduct.add_tmul, Prod.mk_add_mk, add_zero, zero_add])
    (by
      have hfi : (LinearMap.rTensor R (LinearMap.fst K A B)).comp
          (LinearMap.rTensor R (LinearMap.inl K A B)) = LinearMap.id := by
        rw [← LinearMap.rTensor_comp]; exact LinearMap.rTensor_id R A
      have hfr : (LinearMap.rTensor R (LinearMap.fst K A B)).comp
          (LinearMap.rTensor R (LinearMap.inr K A B)) = 0 := by
        rw [← LinearMap.rTensor_comp]; exact LinearMap.rTensor_zero R
      have hsi : (LinearMap.rTensor R (LinearMap.snd K A B)).comp
          (LinearMap.rTensor R (LinearMap.inl K A B)) = 0 := by
        rw [← LinearMap.rTensor_comp]; exact LinearMap.rTensor_zero R
      have hsr : (LinearMap.rTensor R (LinearMap.snd K A B)).comp
          (LinearMap.rTensor R (LinearMap.inr K A B)) = LinearMap.id := by
        rw [← LinearMap.rTensor_comp]; exact LinearMap.rTensor_id R B
      apply LinearMap.ext; rintro ⟨x, y⟩
      refine Prod.ext ?_ ?_
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.prod_apply,
          LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_add]
        change ((LinearMap.rTensor R (LinearMap.fst K A B)).comp
            (LinearMap.rTensor R (LinearMap.inl K A B))) x +
          ((LinearMap.rTensor R (LinearMap.fst K A B)).comp
            (LinearMap.rTensor R (LinearMap.inr K A B))) y = x
        rw [hfi, hfr, LinearMap.id_apply, LinearMap.zero_apply, add_zero]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.prod_apply,
          LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_add]
        change ((LinearMap.rTensor R (LinearMap.snd K A B)).comp
            (LinearMap.rTensor R (LinearMap.inl K A B))) x +
          ((LinearMap.rTensor R (LinearMap.snd K A B)).comp
            (LinearMap.rTensor R (LinearMap.inr K A B))) y = y
        rw [hsi, hsr, LinearMap.id_apply, LinearMap.zero_apply, zero_add])

lemma prodTensorRightEquiv_inl {A B R : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup R] [Module K R] (z : A ⊗[K] R) :
    prodTensorRightEquiv A B R (z, 0) = LinearMap.rTensor R (LinearMap.inl K A B) z := by
  simp [prodTensorRightEquiv]

lemma prodTensorRightEquiv_inr {A B R : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup R] [Module K R] (z : B ⊗[K] R) :
    prodTensorRightEquiv A B R (0, z) = LinearMap.rTensor R (LinearMap.inr K A B) z := by
  simp [prodTensorRightEquiv]

private lemma blHom_eq_blMap {V : Type*} [AddCommGroup V] [Module K V]
    {D f : Module.End K V} (hcomm : Commute D f) (hcomm' : ∀ x, f (D x) = D (f x)) (c : ℕ)
    (z : BottomLayer D c) :
    bottomLayerHom D D f hcomm' c z = bottomLayerMap D f hcomm c z := rfl

lemma bijective_prod_left_zero {U X₁ X₂ Y : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup X₁] [Module K X₁] [AddCommGroup X₂] [Module K X₂] [Subsingleton X₂]
    [AddCommGroup Y] [Module K Y] (e : (X₁ × X₂) ≃ₗ[K] Y)
    (f₁ : U →ₗ[K] X₁) (hf₁ : Function.Bijective f₁) (f₂ : U →ₗ[K] X₂) :
    Function.Bijective (e.toLinearMap.comp (LinearMap.prod f₁ f₂)) := by
  let eFst : X₁ ≃ₗ[K] (X₁ × X₂) :=
    { toFun := fun x ↦ (x, 0)
      invFun := Prod.fst
      map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
      map_smul' := fun _ _ ↦ Prod.ext rfl (smul_zero _).symm
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y) }
  let e1 : U ≃ₗ[K] (X₁ × X₂) := (LinearEquiv.ofBijective f₁ hf₁).trans eFst
  have hEq : (e.toLinearMap.comp (LinearMap.prod f₁ f₂) : U → Y) = e.toEquiv ∘ e1.toEquiv := by
    funext z; dsimp [e1, eFst]; congr 1; exact Prod.ext rfl (Subsingleton.elim _ _)
  rw [hEq]; exact e.bijective.comp e1.bijective

lemma bijective_prod_right_zero {U X₁ X₂ Y : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup X₁] [Module K X₁] [Subsingleton X₁] [AddCommGroup X₂] [Module K X₂]
    [AddCommGroup Y] [Module K Y] (e : (X₁ × X₂) ≃ₗ[K] Y)
    (f₁ : U →ₗ[K] X₁) (f₂ : U →ₗ[K] X₂) (hf₂ : Function.Bijective f₂) :
    Function.Bijective (e.toLinearMap.comp (LinearMap.prod f₁ f₂)) := by
  let eSnd : X₂ ≃ₗ[K] (X₁ × X₂) :=
    { toFun := fun y ↦ (0, y)
      invFun := Prod.snd
      map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
      map_smul' := fun _ _ ↦ Prod.ext (smul_zero _).symm rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, _⟩ ↦ Prod.ext (Subsingleton.elim 0 x) rfl }
  let e2 : U ≃ₗ[K] (X₁ × X₂) := (LinearEquiv.ofBijective f₂ hf₂).trans eSnd
  have hEq : (e.toLinearMap.comp (LinearMap.prod f₁ f₂) : U → Y) = e.toEquiv ∘ e2.toEquiv := by
    funext z; dsimp [e2, eSnd]; congr 1; exact Prod.ext (Subsingleton.elim _ _) rfl
  rw [hEq]; exact e.bijective.comp e2.bijective

lemma bijective_ver3TensorMap₁_left_zero [CharP K 3] {U M N : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ 3 = 0) (hDN : DN ^ 3 = 0)
    [Subsingleton (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)]
    (f₁ : U →ₗ[K] (BottomLayer DM 1 ⊗[K] BottomLayer DN 1)) (hf₁ : Function.Bijective f₁)
    (f₂ : U →ₗ[K] (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) :
    Function.Bijective ((ver3TensorMap₁ DM DN).comp (LinearMap.prod f₁ f₂)) :=
  bijective_prod_left_zero (ver3TensorEquiv₁ hDM hDN) f₁ hf₁ f₂

lemma bijective_ver3TensorMap₁_right_zero [CharP K 3] {U M N : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ 3 = 0) (hDN : DN ^ 3 = 0)
    [Subsingleton (BottomLayer DM 1 ⊗[K] BottomLayer DN 1)]
    (f₁ : U →ₗ[K] (BottomLayer DM 1 ⊗[K] BottomLayer DN 1))
    (f₂ : U →ₗ[K] (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) (hf₂ : Function.Bijective f₂) :
    Function.Bijective ((ver3TensorMap₁ DM DN).comp (LinearMap.prod f₁ f₂)) :=
  bijective_prod_right_zero (ver3TensorEquiv₁ hDM hDN) f₁ f₂ hf₂

lemma bijective_ver3TensorMap₂_left_zero [CharP K 3] {U M N : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ 3 = 0) (hDN : DN ^ 3 = 0)
    [Subsingleton (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)]
    (f₁ : U →ₗ[K] (BottomLayer DM 1 ⊗[K] BottomLayer DN 2)) (hf₁ : Function.Bijective f₁)
    (f₂ : U →ₗ[K] (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) :
    Function.Bijective ((ver3TensorMap₂ DM DN).comp (LinearMap.prod f₁ f₂)) :=
  bijective_prod_left_zero (ver3TensorEquiv₂ hDM hDN) f₁ hf₁ f₂

lemma bijective_ver3TensorMap₂_right_zero [CharP K 3] {U M N : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ 3 = 0) (hDN : DN ^ 3 = 0)
    [Subsingleton (BottomLayer DM 1 ⊗[K] BottomLayer DN 2)]
    (f₁ : U →ₗ[K] (BottomLayer DM 1 ⊗[K] BottomLayer DN 2))
    (f₂ : U →ₗ[K] (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) (hf₂ : Function.Bijective f₂) :
    Function.Bijective ((ver3TensorMap₂ DM DN).comp (LinearMap.prod f₁ f₂)) :=
  bijective_prod_right_zero (ver3TensorEquiv₂ hDM hDN) f₁ f₂ hf₂

lemma finrank_ver3Tensor₁_eq_zero [CharP K 3] {M N : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ 3 = 0) (hDN : DN ^ 3 = 0)
    (h1 : finrank K (BottomLayer DM 1) = 0 ∨ finrank K (BottomLayer DN 1) = 0)
    (h2 : finrank K (BottomLayer DM 2) = 0 ∨ finrank K (BottomLayer DN 2) = 0) :
    finrank K (BottomLayer (tensorDiff DM DN) 1) = 0 := by
  rw [← (ver3TensorEquiv₁ hDM hDN).finrank_eq, Module.finrank_prod,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

lemma finrank_ver3Tensor₂_eq_zero [CharP K 3] {M N : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ 3 = 0) (hDN : DN ^ 3 = 0)
    (h1 : finrank K (BottomLayer DM 1) = 0 ∨ finrank K (BottomLayer DN 2) = 0)
    (h2 : finrank K (BottomLayer DM 2) = 0 ∨ finrank K (BottomLayer DN 1) = 0) :
    finrank K (BottomLayer (tensorDiff DM DN) 2) = 0 := by
  rw [← (ver3TensorEquiv₂ hDM hDN).finrank_eq, Module.finrank_prod,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

lemma bijective_of_piMap_diag {ι : Type*} [Finite ι] [DecidableEq ι]
    {U V : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (eDom : (∀ i, U i) ≃ₗ[K] A) (eCod : (∀ i, V i) ≃ₗ[K] B)
    (F : A →ₗ[K] B) (blk : ∀ i, U i →ₗ[K] V i) (hbij : ∀ i, Function.Bijective (blk i))
    (hsingle : ∀ i x, F (eDom (LinearMap.single K U i x)) =
      eCod (LinearMap.single K V i (blk i x))) :
    Function.Bijective F := by
  have : Fintype ι := Fintype.ofFinite ι
  have hdiag : ∀ w, F (eDom w) = eCod (LinearMap.piMap blk w) := fun w ↦ by
    have hw : w = ∑ i : ι, LinearMap.single K U i (w i) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [hw, map_sum, map_sum]
    conv_rhs => rw [hw, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : LinearMap.piMap blk (LinearMap.single K U i (w i)) =
        LinearMap.single K V i (blk i (w i)) := by
      funext j; by_cases hj : j = i
      · subst hj; simp [LinearMap.piMap]
      · simp [LinearMap.piMap, Pi.single_eq_of_ne hj]
    rw [hpi]; exact hsingle i (w i)
  have hpi_bij : Function.Bijective (LinearMap.piMap blk) :=
    ⟨fun x y hxy ↦ funext fun i ↦ (hbij i).1 (congrFun hxy i),
      fun y ↦ ⟨fun i ↦ Classical.choose ((hbij i).2 (y i)),
        funext fun i ↦ Classical.choose_spec ((hbij i).2 (y i))⟩⟩
  have hcomp : F ∘ eDom.toEquiv = eCod.toEquiv ∘ LinearMap.piMap blk := funext hdiag
  have hcb : Function.Bijective (F ∘ eDom.toEquiv) := by
    rw [hcomp]; exact eCod.bijective.comp hpi_bij
  exact (Function.Bijective.of_comp_iff _ eDom.bijective).mp hcb

lemma bijective_of_piMap_diag_tmul {ι : Type*} [Finite ι] [DecidableEq ι]
    {U₁ U₂ V : ι → Type*}
    [∀ i, AddCommGroup (U₁ i)] [∀ i, Module K (U₁ i)]
    [∀ i, AddCommGroup (U₂ i)] [∀ i, Module K (U₂ i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (eDom : (∀ i, U₁ i ⊗[K] U₂ i) ≃ₗ[K] A) (eCod : (∀ i, V i) ≃ₗ[K] B)
    (F : A →ₗ[K] B) (blk : ∀ i, (U₁ i ⊗[K] U₂ i) →ₗ[K] V i)
    (hbij : ∀ i, Function.Bijective (blk i))
    (hsingle : ∀ i u v, F (eDom (LinearMap.single K (fun k ↦ U₁ k ⊗[K] U₂ k) i (u ⊗ₜ[K] v))) =
      eCod (LinearMap.single K V i (blk i (u ⊗ₜ[K] v)))) :
    Function.Bijective F := by
  refine bijective_of_piMap_diag eDom eCod F blk hbij fun i x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul u v => exact hsingle i u v
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]

lemma gradedTS_prod_even [CharP K 3] {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁] [∀ i, FiniteDimensional K (𝒜₁ i)]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂] [∀ j, FiniteDimensional K (𝒜₂ j)]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    (a : ℕ) [FiniteDimensional K (𝒜 a)]
    (D₁ : ∀ i, Module.End K (𝒜₁ i)) (hD₁ : ∀ i x, (gradedEnd 𝒜₁ P₁ hP₁ i - 1) x = D₁ i x)
    (hD₁_cube : ∀ i, D₁ i ^ 3 = 0)
    (D₂ : ∀ j, Module.End K (𝒜₂ j)) (hD₂ : ∀ j y, (gradedEnd 𝒜₂ P₂ hP₂ j - 1) y = D₂ j y)
    (hD₂_cube : ∀ j, D₂ j ^ 3 = 0)
    (D : Module.End K (𝒜 a)) (hD : ∀ z, (gradedEnd 𝒜 P hP a - 1) z = D z)
    (eExt : (∀ i : Fin (a + 1), 𝒜₁ i.1 ⊗[K] 𝒜₂ (a - i.1)) ≃ₗ[K] 𝒜 a)
    (heExt_D : ∀ z, eExt (LinearMap.piMap
      (fun i : Fin (a + 1) ↦ tensorDiff (D₁ i.1) (D₂ (a - i.1))) z) = D (eExt z))
    (heExt_coe : ∀ (i : Fin (a + 1)) (x : 𝒜₁ i.1) (y : 𝒜₂ (a - i.1)),
      (eExt (LinearMap.single K (fun k : Fin (a + 1) ↦ 𝒜₁ k.1 ⊗[K] 𝒜₂ (a - k.1)) i
        (x ⊗ₜ[K] y)) : R) = φ₁ x.1 * φ₂ y.1)
    {T₁ T₂ : ℕ → Type*} [∀ i, AddCommGroup (T₁ i)] [∀ i, Module K (T₁ i)]
    [∀ j, AddCommGroup (T₂ j)] [∀ j, Module K (T₂ j)]
    {T : Type*} [AddCommGroup T] [Module K T]
    (eT : (∀ i : Fin (a + 1), T₁ i.1 ⊗[K] T₂ (a - i.1)) ≃ₗ[K] T)
    (ψ₁ : ∀ i, T₁ i →ₗ[K] Ver3Alg K P₁) (ψ₂ : ∀ j, T₂ j →ₗ[K] Ver3Alg K P₂)
    (ψ : T →ₗ[K] Ver3Alg K P)
    (hψ₁_hom : ∀ i u, IsHomogVer3 𝒜₁ P₁ hP₁ i (decide (Even i)) (ψ₁ i u))
    (hψ₂_hom : ∀ j v, IsHomogVer3 𝒜₂ P₂ hP₂ j (decide (Even j)) (ψ₂ j v))
    (hψ_mul : ∀ (i : Fin (a + 1)) u v,
      ψ (eT (LinearMap.single K (fun k : Fin (a + 1) ↦ T₁ k.1 ⊗[K] T₂ (a - k.1)) i (u ⊗ₜ[K] v))) =
        Ver3Alg.map φ₁ hφ₁P (ψ₁ i.1 u) * Ver3Alg.map φ₂ hφ₂P (ψ₂ (a - i.1) v))
    (hA : ∀ i,
      (Even i → Function.Bijective ((gradedVer3Proj₁ 𝒜₁ P₁ hP₁ i (hD₁ i)).comp (ψ₁ i)) ∧
        finrank K (BottomLayer (D₁ i) 2) = 0) ∧
      (Odd i → Function.Bijective ((gradedVer3Proj₂ 𝒜₁ P₁ hP₁ i (hD₁ i)).comp (ψ₁ i)) ∧
        finrank K (BottomLayer (D₁ i) 1) = 0))
    (hB : ∀ j,
      (Even j → Function.Bijective ((gradedVer3Proj₁ 𝒜₂ P₂ hP₂ j (hD₂ j)).comp (ψ₂ j)) ∧
        finrank K (BottomLayer (D₂ j) 2) = 0) ∧
      (Odd j → Function.Bijective ((gradedVer3Proj₂ 𝒜₂ P₂ hP₂ j (hD₂ j)).comp (ψ₂ j)) ∧
        finrank K (BottomLayer (D₂ j) 1) = 0))
    (ha_even : Even a) :
    Function.Bijective ((gradedVer3Proj₁ 𝒜 P hP a hD).comp ψ) ∧
      finrank K (BottomLayer D 2) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eBL (c : ℕ) :
      (∀ i : Fin (a + 1), BottomLayer (tensorDiff (D₁ i.1) (D₂ (a - i.1))) c) ≃ₗ[K]
        BottomLayer D c :=
    (bottomLayerPiEquiv (fun i : Fin (a + 1) ↦ tensorDiff (D₁ i.1) (D₂ (a - i.1))) c).symm.trans
      (bottomLayerEquiv _ _ eExt heExt_D c)
  have hF2_zero : finrank K (BottomLayer D 2) = 0 := by
    rw [← (eBL 2).finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases Nat.even_or_odd i.1 with hi | hi
    · have hbi : Even (a - i.1) := by
        obtain ⟨t, ht⟩ := ha_even; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
      exact finrank_ver3Tensor₂_eq_zero (hD₁_cube i.1) (hD₂_cube (a - i.1))
        (Or.inr ((hB (a - i.1)).1 hbi).2) (Or.inl ((hA i.1).1 hi).2)
    · have hbi : Odd (a - i.1) := by
        obtain ⟨t, ht⟩ := ha_even; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s - 1, by omega⟩
      exact finrank_ver3Tensor₂_eq_zero (hD₁_cube i.1) (hD₂_cube (a - i.1))
        (Or.inl ((hA i.1).2 hi).2) (Or.inr ((hB (a - i.1)).2 hbi).2)
  refine ⟨?_, hF2_zero⟩
  let f₁ (i : ℕ) := (gradedVer3Proj₁ 𝒜₁ P₁ hP₁ i (hD₁ i)).comp (ψ₁ i)
  let f₂ (i : ℕ) := (gradedVer3Proj₂ 𝒜₁ P₁ hP₁ i (hD₁ i)).comp (ψ₁ i)
  let g₁ (j : ℕ) := (gradedVer3Proj₁ 𝒜₂ P₂ hP₂ j (hD₂ j)).comp (ψ₂ j)
  let g₂ (j : ℕ) := (gradedVer3Proj₂ 𝒜₂ P₂ hP₂ j (hD₂ j)).comp (ψ₂ j)
  let blk (i : Fin (a + 1)) :
      (T₁ i.1 ⊗[K] T₂ (a - i.1)) →ₗ[K] BottomLayer (tensorDiff (D₁ i.1) (D₂ (a - i.1))) 1 :=
    (ver3TensorMap₁ (D₁ i.1) (D₂ (a - i.1))).comp
      (LinearMap.prod (TensorProduct.map (f₁ i.1) (g₁ (a - i.1)))
        (TensorProduct.map (f₂ i.1) (g₂ (a - i.1))))
  have hblk_bij : ∀ i : Fin (a + 1), Function.Bijective (blk i) := fun i ↦ by
    rcases Nat.even_or_odd i.1 with hi | hi
    · have hbi : Even (a - i.1) := by
        obtain ⟨t, ht⟩ := ha_even; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
      have _ : Subsingleton (BottomLayer (D₁ i.1) 2) :=
        Module.finrank_zero_iff.mp ((hA i.1).1 hi).2
      have h1bij : Function.Bijective (TensorProduct.map (f₁ i.1) (g₁ (a - i.1))) :=
        (TensorProduct.congr (LinearEquiv.ofBijective _ ((hA i.1).1 hi).1)
          (LinearEquiv.ofBijective _ ((hB (a - i.1)).1 hbi).1)).bijective
      exact bijective_ver3TensorMap₁_left_zero (hD₁_cube i.1) (hD₂_cube (a - i.1)) _ h1bij _
    · have hbi : Odd (a - i.1) := by
        obtain ⟨t, ht⟩ := ha_even; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s - 1, by omega⟩
      have _ : Subsingleton (BottomLayer (D₁ i.1) 1) :=
        Module.finrank_zero_iff.mp ((hA i.1).2 hi).2
      have h2bij : Function.Bijective (TensorProduct.map (f₂ i.1) (g₂ (a - i.1))) :=
        (TensorProduct.congr (LinearEquiv.ofBijective _ ((hA i.1).2 hi).1)
          (LinearEquiv.ofBijective _ ((hB (a - i.1)).2 hbi).1)).bijective
      exact bijective_ver3TensorMap₁_right_zero (hD₁_cube i.1) (hD₂_cube (a - i.1)) _ _ h2bij
  refine bijective_of_piMap_diag_tmul eT (eBL 1) ((gradedVer3Proj₁ 𝒜 P hP a hD).comp ψ) blk
    hblk_bij fun i u v ↦ ?_
  let m : 𝒜₁ i.1 ⊗[K] 𝒜₂ (a - i.1) →ₗ[K] 𝒜 a :=
    eExt.toLinearMap.comp
      (LinearMap.single K (fun k : Fin (a + 1) ↦ 𝒜₁ k.1 ⊗[K] 𝒜₂ (a - k.1)) i)
  have hm_D : ∀ z, m (tensorDiff (D₁ i.1) (D₂ (a - i.1)) z) = D (m z) := fun z ↦ by
    change eExt (LinearMap.single K _ i _) = D (eExt (LinearMap.single K _ i z))
    rw [← heExt_D]; congr 1; funext j; by_cases hj : j = i
    · subst hj
      simp only [LinearMap.piMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.single_apply, Pi.single_eq_same]
    · simp [LinearMap.piMap, Pi.single_eq_of_ne hj]
  have hL : ((gradedVer3Proj₁ 𝒜 P hP a hD).comp ψ)
        (eT (LinearMap.single K (fun k : Fin (a + 1) ↦ T₁ k.1 ⊗[K] T₂ (a - k.1)) i (u ⊗ₜ[K] v))) =
      gradedVer3Proj₁ 𝒜 P hP a hD
        (Ver3Alg.map φ₁ hφ₁P (ψ₁ i.1 u) * Ver3Alg.map φ₂ hφ₂P (ψ₂ (a - i.1) v)) :=
    congrArg (gradedVer3Proj₁ 𝒜 P hP a hD) (hψ_mul i u v)
  have hR := bottomLayerEquiv_trans_piSymm_single
    (fun k : Fin (a + 1) ↦ tensorDiff (D₁ k.1) (D₂ (a - k.1))) D eExt heExt_D 1 i
    m (fun _ ↦ rfl) hm_D (blk i (u ⊗ₜ[K] v))
  rcases Nat.even_or_odd i.1 with hi | hi
  · have hbi : Even (a - i.1) := by
      obtain ⟨t, ht⟩ := ha_even; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
    have hu_hom := hψ₁_hom i.1 u
    have hv_hom := hψ₂_hom (a - i.1) v
    simp only [hi, hbi, decide_true] at hu_hom hv_hom
    have _ : Subsingleton (BottomLayer (D₁ i.1) 2) :=
      Module.finrank_zero_iff.mp ((hA i.1).1 hi).2
    have hproj := gradedVer3Proj₁_mul_even_even 𝒜₁ 𝒜₂ 𝒜 P₁ hP₁ P₂ hP₂ P hP φ₁ hφ₁P φ₂ hφ₂P
      (hD₁ i.1) (hD₂ (a - i.1)) hD m (heExt_coe i) hm_D hu_hom hv_hom
    have h0 : (0 : BottomLayer (D₁ i.1) 2 ⊗[K] BottomLayer (D₂ (a - i.1)) 2) =
        f₂ i.1 u ⊗ₜ[K] g₂ (a - i.1) v := Subsingleton.elim _ _
    exact hL.trans (hproj.trans ((congrArg
      (fun y ↦ bottomLayerHom _ _ m hm_D 1
        (ver3TensorMap₁ (D₁ i.1) (D₂ (a - i.1)) (f₁ i.1 u ⊗ₜ[K] g₁ (a - i.1) v, y)))
      h0).trans hR.symm))
  · have hbi : Odd (a - i.1) := by
      obtain ⟨t, ht⟩ := ha_even; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s - 1, by omega⟩
    have hni : ¬ Even i.1 := by obtain ⟨s, h⟩ := hi; intro ⟨r, hr⟩; omega
    have hnbi : ¬ Even (a - i.1) := by obtain ⟨s, h⟩ := hbi; intro ⟨r, hr⟩; omega
    have hu_hom := hψ₁_hom i.1 u
    have hv_hom := hψ₂_hom (a - i.1) v
    simp only [hni, hnbi, decide_false] at hu_hom hv_hom
    have _ : Subsingleton (BottomLayer (D₁ i.1) 1) :=
      Module.finrank_zero_iff.mp ((hA i.1).2 hi).2
    have hproj := gradedVer3Proj₁_mul_odd_odd 𝒜₁ 𝒜₂ 𝒜 P₁ hP₁ P₂ hP₂ P hP φ₁ hφ₁P φ₂ hφ₂P
      (hD₁ i.1) (hD₂ (a - i.1)) hD m (heExt_coe i) hm_D hu_hom hv_hom
    have h0 : (0 : BottomLayer (D₁ i.1) 1 ⊗[K] BottomLayer (D₂ (a - i.1)) 1) =
        f₁ i.1 u ⊗ₜ[K] g₁ (a - i.1) v := Subsingleton.elim _ _
    exact hL.trans (hproj.trans ((congrArg
      (fun x ↦ bottomLayerHom _ _ m hm_D 1
        (ver3TensorMap₁ (D₁ i.1) (D₂ (a - i.1)) (x, f₂ i.1 u ⊗ₜ[K] g₂ (a - i.1) v)))
      h0).trans hR.symm))

lemma gradedTS_prod_odd [CharP K 3] {R₁ R₂ R : Type*}
    [Ring R₁] [Algebra K R₁] [Ring R₂] [Algebra K R₂] [Ring R] [Algebra K R]
    (𝒜₁ : ℕ → Submodule K R₁) [GradedAlgebra 𝒜₁] [∀ i, FiniteDimensional K (𝒜₁ i)]
    (𝒜₂ : ℕ → Submodule K R₂) [GradedAlgebra 𝒜₂] [∀ j, FiniteDimensional K (𝒜₂ j)]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    (P₁ : R₁ →ₐ[K] R₁) (hP₁ : ∀ n (x : 𝒜₁ n), P₁ x.1 ∈ 𝒜₁ n)
    (P₂ : R₂ →ₐ[K] R₂) (hP₂ : ∀ n (x : 𝒜₂ n), P₂ x.1 ∈ 𝒜₂ n)
    (P : R →ₐ[K] R) (hP : ∀ n (x : 𝒜 n), P x.1 ∈ 𝒜 n)
    (φ₁ : R₁ →ₐ[K] R) (hφ₁P : ∀ x, φ₁ (P₁ x) = P (φ₁ x))
    (φ₂ : R₂ →ₐ[K] R) (hφ₂P : ∀ y, φ₂ (P₂ y) = P (φ₂ y))
    (a : ℕ) [FiniteDimensional K (𝒜 a)]
    (D₁ : ∀ i, Module.End K (𝒜₁ i)) (hD₁ : ∀ i x, (gradedEnd 𝒜₁ P₁ hP₁ i - 1) x = D₁ i x)
    (hD₁_cube : ∀ i, D₁ i ^ 3 = 0)
    (D₂ : ∀ j, Module.End K (𝒜₂ j)) (hD₂ : ∀ j y, (gradedEnd 𝒜₂ P₂ hP₂ j - 1) y = D₂ j y)
    (hD₂_cube : ∀ j, D₂ j ^ 3 = 0)
    (D : Module.End K (𝒜 a)) (hD : ∀ z, (gradedEnd 𝒜 P hP a - 1) z = D z)
    (eExt : (∀ i : Fin (a + 1), 𝒜₁ i.1 ⊗[K] 𝒜₂ (a - i.1)) ≃ₗ[K] 𝒜 a)
    (heExt_D : ∀ z, eExt (LinearMap.piMap
      (fun i : Fin (a + 1) ↦ tensorDiff (D₁ i.1) (D₂ (a - i.1))) z) = D (eExt z))
    (heExt_coe : ∀ (i : Fin (a + 1)) (x : 𝒜₁ i.1) (y : 𝒜₂ (a - i.1)),
      (eExt (LinearMap.single K (fun k : Fin (a + 1) ↦ 𝒜₁ k.1 ⊗[K] 𝒜₂ (a - k.1)) i
        (x ⊗ₜ[K] y)) : R) = φ₁ x.1 * φ₂ y.1)
    {T₁ T₂ : ℕ → Type*} [∀ i, AddCommGroup (T₁ i)] [∀ i, Module K (T₁ i)]
    [∀ j, AddCommGroup (T₂ j)] [∀ j, Module K (T₂ j)]
    {T : Type*} [AddCommGroup T] [Module K T]
    (eT : (∀ i : Fin (a + 1), T₁ i.1 ⊗[K] T₂ (a - i.1)) ≃ₗ[K] T)
    (ψ₁ : ∀ i, T₁ i →ₗ[K] Ver3Alg K P₁) (ψ₂ : ∀ j, T₂ j →ₗ[K] Ver3Alg K P₂)
    (ψ : T →ₗ[K] Ver3Alg K P)
    (hψ₁_hom : ∀ i u, IsHomogVer3 𝒜₁ P₁ hP₁ i (decide (Even i)) (ψ₁ i u))
    (hψ₂_hom : ∀ j v, IsHomogVer3 𝒜₂ P₂ hP₂ j (decide (Even j)) (ψ₂ j v))
    (hψ_mul : ∀ (i : Fin (a + 1)) u v,
      ψ (eT (LinearMap.single K (fun k : Fin (a + 1) ↦ T₁ k.1 ⊗[K] T₂ (a - k.1)) i (u ⊗ₜ[K] v))) =
        Ver3Alg.map φ₁ hφ₁P (ψ₁ i.1 u) * Ver3Alg.map φ₂ hφ₂P (ψ₂ (a - i.1) v))
    (hA : ∀ i,
      (Even i → Function.Bijective ((gradedVer3Proj₁ 𝒜₁ P₁ hP₁ i (hD₁ i)).comp (ψ₁ i)) ∧
        finrank K (BottomLayer (D₁ i) 2) = 0) ∧
      (Odd i → Function.Bijective ((gradedVer3Proj₂ 𝒜₁ P₁ hP₁ i (hD₁ i)).comp (ψ₁ i)) ∧
        finrank K (BottomLayer (D₁ i) 1) = 0))
    (hB : ∀ j,
      (Even j → Function.Bijective ((gradedVer3Proj₁ 𝒜₂ P₂ hP₂ j (hD₂ j)).comp (ψ₂ j)) ∧
        finrank K (BottomLayer (D₂ j) 2) = 0) ∧
      (Odd j → Function.Bijective ((gradedVer3Proj₂ 𝒜₂ P₂ hP₂ j (hD₂ j)).comp (ψ₂ j)) ∧
        finrank K (BottomLayer (D₂ j) 1) = 0))
    (ha_odd : Odd a) :
    Function.Bijective ((gradedVer3Proj₂ 𝒜 P hP a hD).comp ψ) ∧
      finrank K (BottomLayer D 1) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eBL (c : ℕ) :
      (∀ i : Fin (a + 1), BottomLayer (tensorDiff (D₁ i.1) (D₂ (a - i.1))) c) ≃ₗ[K]
        BottomLayer D c :=
    (bottomLayerPiEquiv (fun i : Fin (a + 1) ↦ tensorDiff (D₁ i.1) (D₂ (a - i.1))) c).symm.trans
      (bottomLayerEquiv _ _ eExt heExt_D c)
  have hF1_zero : finrank K (BottomLayer D 1) = 0 := by
    rw [← (eBL 1).finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases Nat.even_or_odd i.1 with hi | hi
    · have hbi : Odd (a - i.1) := by
        obtain ⟨t, ht⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
      exact finrank_ver3Tensor₁_eq_zero (hD₁_cube i.1) (hD₂_cube (a - i.1))
        (Or.inr ((hB (a - i.1)).2 hbi).2) (Or.inl ((hA i.1).1 hi).2)
    · have hbi : Even (a - i.1) := by
        obtain ⟨t, ht⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
      exact finrank_ver3Tensor₁_eq_zero (hD₁_cube i.1) (hD₂_cube (a - i.1))
        (Or.inl ((hA i.1).2 hi).2) (Or.inr ((hB (a - i.1)).1 hbi).2)
  refine ⟨?_, hF1_zero⟩
  let f₁ (i : ℕ) := (gradedVer3Proj₁ 𝒜₁ P₁ hP₁ i (hD₁ i)).comp (ψ₁ i)
  let f₂ (i : ℕ) := (gradedVer3Proj₂ 𝒜₁ P₁ hP₁ i (hD₁ i)).comp (ψ₁ i)
  let g₁ (j : ℕ) := (gradedVer3Proj₁ 𝒜₂ P₂ hP₂ j (hD₂ j)).comp (ψ₂ j)
  let g₂ (j : ℕ) := (gradedVer3Proj₂ 𝒜₂ P₂ hP₂ j (hD₂ j)).comp (ψ₂ j)
  let blk (i : Fin (a + 1)) :
      (T₁ i.1 ⊗[K] T₂ (a - i.1)) →ₗ[K] BottomLayer (tensorDiff (D₁ i.1) (D₂ (a - i.1))) 2 :=
    (ver3TensorMap₂ (D₁ i.1) (D₂ (a - i.1))).comp
      (LinearMap.prod (TensorProduct.map (f₁ i.1) (g₂ (a - i.1)))
        (TensorProduct.map (f₂ i.1) (g₁ (a - i.1))))
  have hblk_bij : ∀ i : Fin (a + 1), Function.Bijective (blk i) := fun i ↦ by
    rcases Nat.even_or_odd i.1 with hi | hi
    · have hbi : Odd (a - i.1) := by
        obtain ⟨t, ht⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
      have _ : Subsingleton (BottomLayer (D₁ i.1) 2) :=
        Module.finrank_zero_iff.mp ((hA i.1).1 hi).2
      have h1bij : Function.Bijective (TensorProduct.map (f₁ i.1) (g₂ (a - i.1))) :=
        (TensorProduct.congr (LinearEquiv.ofBijective _ ((hA i.1).1 hi).1)
          (LinearEquiv.ofBijective _ ((hB (a - i.1)).2 hbi).1)).bijective
      exact bijective_ver3TensorMap₂_left_zero (hD₁_cube i.1) (hD₂_cube (a - i.1)) _ h1bij _
    · have hbi : Even (a - i.1) := by
        obtain ⟨t, ht⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
      have _ : Subsingleton (BottomLayer (D₁ i.1) 1) :=
        Module.finrank_zero_iff.mp ((hA i.1).2 hi).2
      have h2bij : Function.Bijective (TensorProduct.map (f₂ i.1) (g₁ (a - i.1))) :=
        (TensorProduct.congr (LinearEquiv.ofBijective _ ((hA i.1).2 hi).1)
          (LinearEquiv.ofBijective _ ((hB (a - i.1)).1 hbi).1)).bijective
      exact bijective_ver3TensorMap₂_right_zero (hD₁_cube i.1) (hD₂_cube (a - i.1)) _ _ h2bij
  refine bijective_of_piMap_diag_tmul eT (eBL 2) ((gradedVer3Proj₂ 𝒜 P hP a hD).comp ψ) blk
    hblk_bij fun i u v ↦ ?_
  let m : 𝒜₁ i.1 ⊗[K] 𝒜₂ (a - i.1) →ₗ[K] 𝒜 a :=
    eExt.toLinearMap.comp
      (LinearMap.single K (fun k : Fin (a + 1) ↦ 𝒜₁ k.1 ⊗[K] 𝒜₂ (a - k.1)) i)
  have hm_D : ∀ z, m (tensorDiff (D₁ i.1) (D₂ (a - i.1)) z) = D (m z) := fun z ↦ by
    change eExt (LinearMap.single K _ i _) = D (eExt (LinearMap.single K _ i z))
    rw [← heExt_D]; congr 1; funext j; by_cases hj : j = i
    · subst hj
      simp only [LinearMap.piMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.single_apply, Pi.single_eq_same]
    · simp [LinearMap.piMap, Pi.single_eq_of_ne hj]
  have hL : ((gradedVer3Proj₂ 𝒜 P hP a hD).comp ψ)
        (eT (LinearMap.single K (fun k : Fin (a + 1) ↦ T₁ k.1 ⊗[K] T₂ (a - k.1)) i (u ⊗ₜ[K] v))) =
      gradedVer3Proj₂ 𝒜 P hP a hD
        (Ver3Alg.map φ₁ hφ₁P (ψ₁ i.1 u) * Ver3Alg.map φ₂ hφ₂P (ψ₂ (a - i.1) v)) :=
    congrArg (gradedVer3Proj₂ 𝒜 P hP a hD) (hψ_mul i u v)
  have hR := bottomLayerEquiv_trans_piSymm_single
    (fun k : Fin (a + 1) ↦ tensorDiff (D₁ k.1) (D₂ (a - k.1))) D eExt heExt_D 2 i
    m (fun _ ↦ rfl) hm_D (blk i (u ⊗ₜ[K] v))
  rcases Nat.even_or_odd i.1 with hi | hi
  · have hbi : Odd (a - i.1) := by
      obtain ⟨t, ht⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
    have hnbi : ¬ Even (a - i.1) := by obtain ⟨s, h⟩ := hbi; intro ⟨r, hr⟩; omega
    have hu_hom := hψ₁_hom i.1 u
    have hv_hom := hψ₂_hom (a - i.1) v
    simp only [hi, hnbi, decide_true, decide_false] at hu_hom hv_hom
    have _ : Subsingleton (BottomLayer (D₁ i.1) 2) :=
      Module.finrank_zero_iff.mp ((hA i.1).1 hi).2
    have hproj := gradedVer3Proj₂_mul_even_odd 𝒜₁ 𝒜₂ 𝒜 P₁ hP₁ P₂ hP₂ P hP φ₁ hφ₁P φ₂ hφ₂P
      (hD₁ i.1) (hD₂ (a - i.1)) hD m (heExt_coe i) hm_D hu_hom hv_hom
    have h0 : (0 : BottomLayer (D₁ i.1) 2 ⊗[K] BottomLayer (D₂ (a - i.1)) 1) =
        f₂ i.1 u ⊗ₜ[K] g₁ (a - i.1) v := Subsingleton.elim _ _
    exact hL.trans (hproj.trans ((congrArg
      (fun y ↦ bottomLayerHom _ _ m hm_D 2
        (ver3TensorMap₂ (D₁ i.1) (D₂ (a - i.1)) (f₁ i.1 u ⊗ₜ[K] g₂ (a - i.1) v, y)))
      h0).trans hR.symm))
  · have hbi : Even (a - i.1) := by
      obtain ⟨t, ht⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
    have hni : ¬ Even i.1 := by obtain ⟨s, h⟩ := hi; intro ⟨r, hr⟩; omega
    have hu_hom := hψ₁_hom i.1 u
    have hv_hom := hψ₂_hom (a - i.1) v
    simp only [hni, hbi, decide_true, decide_false] at hu_hom hv_hom
    have _ : Subsingleton (BottomLayer (D₁ i.1) 1) :=
      Module.finrank_zero_iff.mp ((hA i.1).2 hi).2
    have hproj := gradedVer3Proj₂_mul_odd_even 𝒜₁ 𝒜₂ 𝒜 P₁ hP₁ P₂ hP₂ P hP φ₁ hφ₁P φ₂ hφ₂P
      (hD₁ i.1) (hD₂ (a - i.1)) hD m (heExt_coe i) hm_D hu_hom hv_hom
    have h0 : (0 : BottomLayer (D₁ i.1) 1 ⊗[K] BottomLayer (D₂ (a - i.1)) 2) =
        f₁ i.1 u ⊗ₜ[K] g₂ (a - i.1) v := Subsingleton.elim _ _
    exact hL.trans (hproj.trans ((congrArg
      (fun x ↦ bottomLayerHom _ _ m hm_D 2
        (ver3TensorMap₂ (D₁ i.1) (D₂ (a - i.1)) (x, f₂ i.1 u ⊗ₜ[K] g₁ (a - i.1) v)))
      h0).trans hR.symm))

lemma bijective_of_finrank_one {U V : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : U →ₗ[K] V) (hU : finrank K U = 1) (hV : finrank K V = 1)
    {u : U} (hfu : f u ≠ 0) : Function.Bijective f := by
  have hsurj : Function.Surjective f := by
    have hpos : 0 < finrank K (LinearMap.range f) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨f u, ⟨u, rfl⟩⟩, fun h ↦ hfu (congrArg Subtype.val h)⟩
    have hle : finrank K (LinearMap.range f) ≤ 1 := by
      rw [← hV]; exact Submodule.finrank_le _
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hU.trans hV.symm)).mpr hsurj,
    hsurj⟩

lemma surjective_of_pi_equiv_tmul {ι : Type*} [Finite ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ q, Finite (α q)] [∀ q, DecidableEq (α q)]
    [∀ q, Finite (β q)] [∀ q, DecidableEq (β q)]
    {A₁ A₂ : ∀ q, α q → Type*} {B₁ B₂ : ∀ q, β q → Type*}
    {X Y : ι → Type*}
    [∀ q i, AddCommGroup (A₁ q i)] [∀ q i, Module K (A₁ q i)]
    [∀ q i, AddCommGroup (A₂ q i)] [∀ q i, Module K (A₂ q i)]
    [∀ q j, AddCommGroup (B₁ q j)] [∀ q j, Module K (B₁ q j)]
    [∀ q j, AddCommGroup (B₂ q j)] [∀ q j, Module K (B₂ q j)]
    [∀ q, AddCommGroup (X q)] [∀ q, Module K (X q)]
    [∀ q, AddCommGroup (Y q)] [∀ q, Module K (Y q)]
    {W : Type*} [AddCommGroup W] [Module K W]
    (eX : ∀ q, (∀ i : α q, A₁ q i ⊗[K] A₂ q i) ≃ₗ[K] X q)
    (eY : ∀ q, (∀ j : β q, B₁ q j ⊗[K] B₂ q j) ≃ₗ[K] Y q)
    (F : W →ₗ[K] (∀ q : ι, X q ⊗[K] Y q))
    (hgen : ∀ q (i : α q) (j : β q) (x₁ : A₁ q i) (y₁ : A₂ q i) (x₂ : B₁ q j) (y₂ : B₂ q j),
      LinearMap.single K (fun r : ι ↦ X r ⊗[K] Y r) q
        (eX q (LinearMap.single K (fun k ↦ A₁ q k ⊗[K] A₂ q k) i (x₁ ⊗ₜ[K] y₁)) ⊗ₜ[K]
         eY q (LinearMap.single K (fun k ↦ B₁ q k ⊗[K] B₂ q k) j (x₂ ⊗ₜ[K] y₂))) ∈
        LinearMap.range F) :
    Function.Surjective F := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z _
  have hz : z = ∑ q : ι, LinearMap.single K (fun r : ι ↦ X r ⊗[K] Y r) q (z q) := by
    funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
    · simp
    · intro q _ hqr; simp [Pi.single_eq_of_ne hqr.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hz]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  have : Fintype (α q) := Fintype.ofFinite (α q)
  have : Fintype (β q) := Fintype.ofFinite (β q)
  induction z q using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | tmul z₁ z₂ =>
    obtain ⟨f₁, rfl⟩ := (eX q).surjective z₁
    obtain ⟨f₂, rfl⟩ := (eY q).surjective z₂
    have hf1 : f₁ = ∑ i : α q, LinearMap.single K (fun k ↦ A₁ q k ⊗[K] A₂ q k) i (f₁ i) := by
      funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hf2 : f₂ = ∑ j : β q, LinearMap.single K (fun k ↦ B₁ q k ⊗[K] B₂ q k) j (f₂ j) := by
      funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hf1, hf2, map_sum, map_sum, TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    induction f₁ i using TensorProduct.inductionOn with
    | add u₁ v₁ hu₁ hv₁ =>
      rw [map_add, map_add, TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hu₁ hv₁
    | tmul x₁ y₁ =>
      induction f₂ j using TensorProduct.inductionOn with
      | add u₂ v₂ hu₂ hv₂ =>
        rw [map_add, map_add, TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ hu₂ hv₂
      | tmul x₂ y₂ => exact hgen q i j x₁ y₁ x₂ y₂

lemma eq_on_pi_tmul_of_single {ι κ : Type*} [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    {A₁ A₂ : ι → Type*} {B₁ B₂ : κ → Type*}
    [∀ i, AddCommGroup (A₁ i)] [∀ i, Module K (A₁ i)]
    [∀ i, AddCommGroup (A₂ i)] [∀ i, Module K (A₂ i)]
    [∀ j, AddCommGroup (B₁ j)] [∀ j, Module K (B₁ j)]
    [∀ j, AddCommGroup (B₂ j)] [∀ j, Module K (B₂ j)]
    {W : Type*} [AddCommGroup W] [Module K W]
    (L R : (∀ i, A₁ i ⊗[K] A₂ i) →ₗ[K] (∀ j, B₁ j ⊗[K] B₂ j) →ₗ[K] W)
    (h : ∀ i j (x₁ : A₁ i) (x₂ : A₂ i) (y₁ : B₁ j) (y₂ : B₂ j),
      L (LinearMap.single K (fun k ↦ A₁ k ⊗[K] A₂ k) i (x₁ ⊗ₜ[K] x₂))
        (LinearMap.single K (fun k ↦ B₁ k ⊗[K] B₂ k) j (y₁ ⊗ₜ[K] y₂)) =
      R (LinearMap.single K (fun k ↦ A₁ k ⊗[K] A₂ k) i (x₁ ⊗ₜ[K] x₂))
        (LinearMap.single K (fun k ↦ B₁ k ⊗[K] B₂ k) j (y₁ ⊗ₜ[K] y₂)))
    (u : ∀ i, A₁ i ⊗[K] A₂ i) (v : ∀ j, B₁ j ⊗[K] B₂ j) :
    L u v = R u v := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  have hu : u = ∑ i : ι, LinearMap.single K (fun k ↦ A₁ k ⊗[K] A₂ k) i (u i) := by
    funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hv : v = ∑ j : κ, LinearMap.single K (fun k ↦ B₁ k ⊗[K] B₂ k) j (v j) := by
    funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  conv_lhs => rw [hu, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [hu, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  induction u i using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hx, hy]
  | tmul x₁ x₂ =>
    induction v j using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul y₁ y₂ => exact h i j x₁ x₂ y₁ y₂

end GradedVer3Alg

/-! ### 2. Core Formula `(TS)` at `p = 3` via `Ver3Alg` -/

section TSChar3

variable {K : Type*} [Field K] [CharP K 3]

private noncomputable def tsPAlg (A : Type*) [AddCommGroup A] [Module K A] :
    ExteriorAlgebra K (A ⊗[K] (Fin 2 → K)) →ₐ[K] ExteriorAlgebra K (A ⊗[K] (Fin 2 → K)) :=
  ExteriorAlgebra.map (1 + LinearMap.lTensor A (shift K 2))

omit [CharP K 3] in
private lemma tsPAlg_mem (A : Type*) [AddCommGroup A] [Module K A] (n : ℕ)
    (x : ⋀[K]^n (A ⊗[K] (Fin 2 → K))) :
    tsPAlg (K := K) A x.1 ∈ ⋀[K]^n (A ⊗[K] (Fin 2 → K)) :=
  exteriorAlgebra_map_mem _ n x

omit [CharP K 3] in
private lemma tsPAlg_gradedEnd (A : Type*) [AddCommGroup A] [Module K A] (n : ℕ) :
    gradedEnd (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (tsPAlg (K := K) A) (tsPAlg_mem A) n =
      extMap n (1 + LinearMap.lTensor A (shift K 2)) :=
  gradedEnd_exteriorAlgebra_eq_extMap _ n

private noncomputable def tsE0 (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    ExteriorAlgebra K (A ⊗[K] (Fin 2 → K)) :=
  ExteriorAlgebra.ι K (v ⊗ₜ[K] (Pi.single 0 1 : Fin 2 → K))

private noncomputable def tsE1 (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    ExteriorAlgebra K (A ⊗[K] (Fin 2 → K)) :=
  ExteriorAlgebra.ι K (v ⊗ₜ[K] (Pi.single 1 1 : Fin 2 → K))

omit [CharP K 3] in
private lemma tsP_sub_one_e0 (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    ((tsPAlg (K := K) A).toLinearMap - 1) (tsE0 A v) = 0 := by
  have hs0 : shift K 2 (Pi.single 0 (1 : K)) = 0 := by
    funext i; fin_cases i <;> simp [shift]
  change ExteriorAlgebra.map (1 + LinearMap.lTensor A (shift K 2)) (tsE0 A v) - tsE0 A v = 0
  simp [tsE0, hs0]

omit [CharP K 3] in
private lemma tsP_sub_one_e1 (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    ((tsPAlg (K := K) A).toLinearMap - 1) (tsE1 A v) = tsE0 A v := by
  have hs1 : shift K 2 (Pi.single 1 (1 : K)) = Pi.single 0 (1 : K) := by
    funext i; fin_cases i <;> simp [shift]
  change ExteriorAlgebra.map (1 + LinearMap.lTensor A (shift K 2)) (tsE1 A v) - tsE1 A v = tsE0 A v
  simp [tsE0, tsE1, hs1]

omit [CharP K 3] in
private lemma tsE0_mem_layerNum2 (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    tsE0 A v ∈ layerNum ((tsPAlg (K := K) A).toLinearMap - 1) 2 :=
  mem_layerNum_of_pow (c := 2) (tsP_sub_one_e0 A v) (by simpa [pow_one] using tsP_sub_one_e1 A v)

private noncomputable def tsGen (A : Type*) [AddCommGroup A] [Module K A] :
    A →ₗ[K] Ver3Alg K (tsPAlg (K := K) A) where
  toFun v := ⟨0, Submodule.Quotient.mk ⟨tsE0 A v, tsE0_mem_layerNum2 A v⟩⟩
  map_add' u v := Ver3Alg.ext (by simp) (by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change tsE0 A (u + v) = tsE0 A u + tsE0 A v
    simp [tsE0, TensorProduct.add_tmul])
  map_smul' c v := Ver3Alg.ext (by simp) (by
    change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change tsE0 A (c • v) = c • tsE0 A v
    dsimp only [tsE0]
    rw [← TensorProduct.smul_tmul', map_smul])

private lemma tsGen_comm (A : Type*) [AddCommGroup A] [Module K A] (u v : A) :
    tsGen (K := K) A u * tsGen (K := K) A v = tsGen (K := K) A v * tsGen (K := K) A u := by
  have h1 : tsE0 (K := K) A u * tsE1 (K := K) A v = -(tsE1 (K := K) A v * tsE0 (K := K) A u) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have h2 : tsE1 (K := K) A u * tsE0 (K := K) A v = -(tsE0 (K := K) A v * tsE1 (K := K) A u) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  exact Ver3Alg.odd_comm ⟨tsE0 A u, tsE0_mem_layerNum2 A u⟩ ⟨tsE0 A v, tsE0_mem_layerNum2 A v⟩
    (tsP_sub_one_e1 A u) (tsP_sub_one_e1 A v) h1 h2

private lemma tsGen_cube_zero (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    tsGen (K := K) A v ^ 3 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
  let m : layerNum ((tsPAlg (K := K) A).toLinearMap - 1) 2 :=
    ⟨tsE0 (K := K) A v, tsE0_mem_layerNum2 A v⟩
  let m2 : layerNum ((tsPAlg (K := K) A).toLinearMap - 1) 1 :=
    ⟨tsE0 (K := K) A v * tsE1 (K := K) A v - tsE1 (K := K) A v * tsE0 (K := K) A v,
      ver3Alg_odd_mul_odd_mem (LinearMap.mem_ker.mp m.2.1) (tsP_sub_one_e1 A v)
        (LinearMap.mem_ker.mp m.2.1) (tsP_sub_one_e1 A v)⟩
  have hsq : tsGen (K := K) A v * tsGen (K := K) A v = ⟨Submodule.Quotient.mk m2, 0⟩ :=
    ver3Alg_odd_mul_odd m m (tsP_sub_one_e1 A v) (tsP_sub_one_e1 A v)
  rw [hsq]
  refine ver3Alg_even_mul_odd_eq_zero m2 m ?_
  change (tsE0 (K := K) A v * tsE1 (K := K) A v -
    tsE1 (K := K) A v * tsE0 (K := K) A v) * tsE0 (K := K) A v = 0
  have hswap : tsE0 (K := K) A v * tsE1 (K := K) A v =
      -(tsE1 (K := K) A v * tsE0 (K := K) A v) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hsq0 : tsE0 (K := K) A v * tsE0 (K := K) A v = 0 := ExteriorAlgebra.ι_sq_zero _
  rw [sub_mul, hswap, neg_mul, mul_assoc, hsq0, mul_zero, neg_zero, sub_self]

/-- Commutative subalgebra of `Ver3Alg K (tsPAlg A)` generated by `Set.range (tsGen A)`. -/
private noncomputable def tsCommSubalg (A : Type*) [AddCommGroup A] [Module K A] :
    Subalgebra K (Ver3Alg K (tsPAlg (K := K) A)) :=
  Algebra.adjoin K (Set.range (tsGen (K := K) A))

private noncomputable instance tsCommRing (A : Type*) [AddCommGroup A] [Module K A] :
    CommRing (tsCommSubalg (K := K) A) :=
  { (inferInstance : Ring (tsCommSubalg (K := K) A)) with
    mul_comm := fun a b ↦ Subtype.ext <| by
      have hcomm_set : ∀ x ∈ tsCommSubalg (K := K) A, ∀ y ∈ tsCommSubalg (K := K) A,
          x * y = y * x := by
        intro x hx
        refine Algebra.adjoin_induction (hx := hx) ?_ ?_ ?_ ?_
        · rintro _ ⟨u, rfl⟩ y hy
          refine Algebra.adjoin_induction (hx := hy) ?_ ?_ ?_ ?_
          · rintro _ ⟨v, rfl⟩; exact tsGen_comm A u v
          · intro r; exact (Algebra.commutes r _).symm
          · intro y₁ y₂ _ _ h₁ h₂; rw [mul_add, add_mul, h₁, h₂]
          · intro y₁ y₂ _ _ h₁ h₂; rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
        · intro r y _; exact Algebra.commutes r y
        · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [add_mul, mul_add, h₁ y hy, h₂ y hy]
        · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [mul_assoc, h₂ y hy, ← mul_assoc, h₁ y hy, mul_assoc]
      exact hcomm_set a.1 a.2 b.1 b.2 }

/-- The `(TS)` algebra homomorphism `TruncAlg K 3 A →ₐ[K] Ver3Alg K (tsPAlg A)`. -/
private noncomputable def tsAlgHom (A : Type*) [AddCommGroup A] [Module K A] :
    TruncAlg K 3 A →ₐ[K] Ver3Alg K (tsPAlg (K := K) A) :=
  let ιSub : A →ₗ[K] tsCommSubalg (K := K) A :=
    (tsGen (K := K) A).codRestrict (tsCommSubalg (K := K) A).toSubmodule fun v ↦
      Algebra.subset_adjoin ⟨v, rfl⟩
  have hpow : ∀ v : A, ιSub v ^ 3 = 0 := fun v ↦ Subtype.ext (by
    change tsGen (K := K) A v ^ 3 = 0; exact tsGen_cube_zero A v)
  (tsCommSubalg (K := K) A).val.comp (TruncAlg.lift ιSub hpow)

private lemma tsAlgHom_ι (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    tsAlgHom (K := K) A (TruncAlg.ι K 3 A v) = tsGen (K := K) A v := by
  dsimp only [tsAlgHom]
  rw [AlgHom.comp_apply, TruncAlg.lift_ι]
  rfl

private lemma tsAlgHom_natural {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (g : A →ₗ[K] B) (z : TruncAlg K 3 A) :
    Ver3Alg.map (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g))
      (fun x ↦ by
        simp only [tsPAlg, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
        congr 2; apply TensorProduct.ext'; intro a u
        simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul])
      (tsAlgHom (K := K) A z) = tsAlgHom (K := K) B (TruncAlg.map (p := 3) g z) := by
  have hcomp : ∀ x, ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g) (tsPAlg (K := K) A x) =
      tsPAlg (K := K) B (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g) x) := fun x ↦ by
    simp only [tsPAlg, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 2; apply TensorProduct.ext'; intro a u
    simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  let F : TruncAlg K 3 A →ₐ[K] Ver3Alg K (tsPAlg (K := K) B) :=
    (Ver3Alg.map (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g)) hcomp).comp
      (tsAlgHom (K := K) A)
  let G : TruncAlg K 3 A →ₐ[K] Ver3Alg K (tsPAlg (K := K) B) :=
    (tsAlgHom (K := K) B).comp (TruncAlg.map (p := 3) g)
  have hgen : ∀ v : A, F (TruncAlg.ι K 3 A v) = G (TruncAlg.ι K 3 A v) := fun v ↦ by
    simp only [F, G, AlgHom.comp_apply, TruncAlg.map_ι, tsAlgHom_ι]
    refine Ver3Alg.ext (by simp [tsGen, Ver3Alg.map]) ?_
    change bottomLayerHom _ _ _ _ 2 (Submodule.Quotient.mk ⟨tsE0 A v, _⟩) =
      Submodule.Quotient.mk ⟨tsE0 B (g v), _⟩
    rw [bottomLayerHom_mkQ]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp [tsE0]
  change F z = G z
  induction z using DirectSum.Decomposition.inductionOn (TruncSym K 3 A) with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous d x =>
    obtain ⟨x, hx⟩ := x
    dsimp only
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
    | add _ _ _ _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
    | mem_mul u hu _ _ _ ih =>
      obtain ⟨v, rfl⟩ := hu
      rw [map_mul, map_mul, hgen v, ih]

private lemma tsGen_isHomog (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    IsHomogVer3 (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (tsPAlg (K := K) A) (tsPAlg_mem A)
      1 false (tsGen (K := K) A v) := by
  have he0_mem : tsE0 A v ∈ ⋀[K]^1 (A ⊗[K] (Fin 2 → K)) := by
    dsimp only [tsE0]
    simpa only [pow_one] using LinearMap.mem_range_self _ (v ⊗ₜ[K] (Pi.single 0 1 : Fin 2 → K))
  have he1_mem : tsE1 A v ∈ ⋀[K]^1 (A ⊗[K] (Fin 2 → K)) := by
    dsimp only [tsE1]
    simpa only [pow_one] using LinearMap.mem_range_self _ (v ⊗ₜ[K] (Pi.single 1 1 : Fin 2 → K))
  let x0 : ⋀[K]^1 (A ⊗[K] (Fin 2 → K)) := ⟨tsE0 A v, he0_mem⟩
  let x1 : ⋀[K]^1 (A ⊗[K] (Fin 2 → K)) := ⟨tsE1 A v, he1_mem⟩
  have hx0_ker : (gradedEnd (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (tsPAlg A) (tsPAlg_mem A) 1 - 1)
      x0 = 0 := Subtype.ext (tsP_sub_one_e0 A v)
  have hx1_map : (gradedEnd (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (tsPAlg A) (tsPAlg_mem A) 1 - 1)
      x1 = x0 := Subtype.ext (tsP_sub_one_e1 A v)
  refine ⟨Submodule.Quotient.mk ⟨x0, mem_layerNum_of_pow (c := 2) hx0_ker
    (by simpa [pow_one] using hx1_map)⟩, Ver3Alg.ext rfl ?_⟩
  dsimp only [tsGen, LinearMap.coe_mk, AddHom.coe_mk, gradedSubBL]
  rw [bottomLayerHom_mkQ]
  rfl

private lemma tsAlgHom_isHomog (A : Type*) [AddCommGroup A] [Module K A] {a : ℕ}
    (x : TruncSym K 3 A a) :
    IsHomogVer3 (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (tsPAlg (K := K) A) (tsPAlg_mem A)
      a (decide (Even a)) (tsAlgHom (K := K) A x.1) := by
  obtain ⟨x, hx⟩ := x
  dsimp only
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact isHomogVer3_smul _ _ _ 0 true r (isHomogVer3_one _ _ _)
  | add _ _ _ _ _ ih1 ih2 =>
    rw [map_add]
    exact isHomogVer3_add _ _ _ _ _ ih1 ih2
  | mem_mul u hu d v hv ih =>
    obtain ⟨w, rfl⟩ := hu
    rw [map_mul, tsAlgHom_ι]
    have hmul := isHomogVer3_mul (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (tsPAlg A) (tsPAlg_mem A)
      (tsGen_isHomog A w) ih
    have hpar : (false == decide (Even d)) = decide (Even (d + 1)) := by
      rcases Nat.even_or_odd d with hd | hd
      · have hne : ¬ Even (d + 1) := by obtain ⟨t, rfl⟩ := hd; intro ⟨s, hs⟩; omega
        simp [hd, hne]
      · have hev : Even (d + 1) := by obtain ⟨t, rfl⟩ := hd; exact ⟨t + 1, by omega⟩
        have hne : ¬ Even d := by obtain ⟨t, rfl⟩ := hd; intro ⟨s, hs⟩; omega
        simp [hne, hev]
    have hdeg : 1 + d = d + 1 := add_comm 1 d
    rw [hpar, hdeg] at hmul
    exact hmul

omit [CharP K 3] in
private lemma tsPAlg_gradedEnd_sub (A : Type*) [AddCommGroup A] [Module K A] (n : ℕ)
    (x : ⋀[K]^n (A ⊗[K] (Fin 2 → K))) :
    (gradedEnd (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (tsPAlg (K := K) A) (tsPAlg_mem A) n - 1) x =
      (extMap n (1 + LinearMap.lTensor A (shift K 2)) - 1) x := by
  simp [tsPAlg_gradedEnd]

/-- The `(TS)` degree-`a` equivariant map into `F_1(⋀^a(A ⊠ J_2^P))` (for even `a`). -/
private noncomputable def tsLayerMap₁ (A : Type*) [AddCommGroup A] [Module K A] (a : ℕ) :
    TruncSym K 3 A a →ₗ[K]
      BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 1 :=
  (gradedVer3Proj₁ (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (tsPAlg (K := K) A) (tsPAlg_mem A) a
      (tsPAlg_gradedEnd_sub A a)).comp
    ((tsAlgHom (K := K) A).toLinearMap.comp (TruncSym K 3 A a).subtype)

/-- The `(TS)` degree-`a` equivariant map into `F_2(⋀^a(A ⊠ J_2^P))` (for odd `a`). -/
private noncomputable def tsLayerMap₂ (A : Type*) [AddCommGroup A] [Module K A] (a : ℕ) :
    TruncSym K 3 A a →ₗ[K]
      BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 2 :=
  (gradedVer3Proj₂ (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (tsPAlg (K := K) A) (tsPAlg_mem A) a
      (tsPAlg_gradedEnd_sub A a)).comp
    ((tsAlgHom (K := K) A).toLinearMap.comp (TruncSym K 3 A a).subtype)

private lemma tsLayerMap₁_natural {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (g : A →ₗ[K] B) (a : ℕ) (x : TruncSym K 3 A a) :
    bottomLayerHom _ _ (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g))
        (fun z ↦ by
          apply Subtype.ext
          simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
            exteriorPower_map_coe, extMap, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
          congr 3; apply TensorProduct.ext'; intro v u
          simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul])
        1 (tsLayerMap₁ (K := K) A a x) =
      tsLayerMap₁ (K := K) B a (truncSymHom 3 a g x) := by
  have h1 := gradedVer3Proj₁_natural
    (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (fun i ↦ ⋀[K]^i (B ⊗[K] (Fin 2 → K)))
    (tsPAlg (K := K) A) (tsPAlg_mem A) (tsPAlg (K := K) B) (tsPAlg_mem B)
    (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g))
    (fun y ↦ by
      simp only [tsPAlg, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      congr 2; apply TensorProduct.ext'; intro v u
      simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul])
    (exteriorAlgebra_map_mem _) a (tsPAlg_gradedEnd_sub A a) (tsPAlg_gradedEnd_sub B a)
    (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g))
    (exteriorPower_map_coe _ a)
    (fun z ↦ by
      apply Subtype.ext
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
        exteriorPower_map_coe, extMap, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      congr 3; apply TensorProduct.ext'; intro v u
      simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul])
    (tsAlgHom (K := K) A x.1)
  have h2 := congrArg (gradedVer3Proj₁ (fun i ↦ ⋀[K]^i (B ⊗[K] (Fin 2 → K)))
      (tsPAlg (K := K) B) (tsPAlg_mem B) a (tsPAlg_gradedEnd_sub B a))
    (tsAlgHom_natural (K := K) g x.1)
  exact h1.trans h2

private lemma tsLayerMap₂_natural {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (g : A →ₗ[K] B) (a : ℕ) (x : TruncSym K 3 A a) :
    bottomLayerHom _ _ (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g))
        (fun z ↦ by
          apply Subtype.ext
          simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
            exteriorPower_map_coe, extMap, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
          congr 3; apply TensorProduct.ext'; intro v u
          simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul])
        2 (tsLayerMap₂ (K := K) A a x) =
      tsLayerMap₂ (K := K) B a (truncSymHom 3 a g x) := by
  have h1 := gradedVer3Proj₂_natural
    (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (fun i ↦ ⋀[K]^i (B ⊗[K] (Fin 2 → K)))
    (tsPAlg (K := K) A) (tsPAlg_mem A) (tsPAlg (K := K) B) (tsPAlg_mem B)
    (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g))
    (fun y ↦ by
      simp only [tsPAlg, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      congr 2; apply TensorProduct.ext'; intro v u
      simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul])
    (exteriorAlgebra_map_mem _) a (tsPAlg_gradedEnd_sub A a) (tsPAlg_gradedEnd_sub B a)
    (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g))
    (exteriorPower_map_coe _ a)
    (fun z ↦ by
      apply Subtype.ext
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
        exteriorPower_map_coe, extMap, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      congr 3; apply TensorProduct.ext'; intro v u
      simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul])
    (tsAlgHom (K := K) A x.1)
  have h2 := congrArg (gradedVer3Proj₂ (fun i ↦ ⋀[K]^i (B ⊗[K] (Fin 2 → K)))
      (tsPAlg (K := K) B) (tsPAlg_mem B) a (tsPAlg_gradedEnd_sub B a))
    (tsAlgHom_natural (K := K) g x.1)
  exact h1.trans h2

/-- Predicate stating that `(TS)` holds in degree `a` on space `A`:
for `Even a`, `tsLayerMap₁ A a` is bijective and `F_2 = 0`;
for `Odd a`, `tsLayerMap₂ A a` is bijective and `F_1 = 0`. -/
private def TSHolds (A : Type*) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (a : ℕ) : Prop :=
  (Even a → Function.Bijective (tsLayerMap₁ (K := K) A a) ∧
    finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 2) = 0) ∧
  (Odd a → Function.Bijective (tsLayerMap₂ (K := K) A a) ∧
    finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 1) = 0)

private lemma tsHolds_equiv {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B] (e : A ≃ₗ[K] B) (a : ℕ)
    (hB : TSHolds (K := K) B a) : TSHolds (K := K) A a := by
  let eV : (A ⊗[K] (Fin 2 → K)) ≃ₗ[K] (B ⊗[K] (Fin 2 → K)) :=
    TensorProduct.congr e (LinearEquiv.refl K _)
  have heV_D : ∀ z, eV ((1 + LinearMap.lTensor A (shift K 2)) z) =
      (1 + LinearMap.lTensor B (shift K 2)) (eV z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v u => simp [eV, LinearMap.lTensor_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  let eExt := extMapLinearEquiv a eV
  have heExt_D : ∀ z, eExt ((extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) z) =
      (extMap a (1 + LinearMap.lTensor B (shift K 2)) - 1) (eExt z) := fun z ↦ by
    apply Subtype.ext
    simp only [eExt, LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
      extMapLinearEquiv_coe, extMap, exteriorPower_map_coe, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map]
    congr 3; apply LinearMap.ext; exact heV_D
  constructor
  · intro hev
    obtain ⟨hbij, hfin⟩ := hB.1 hev
    refine ⟨?_, ?_⟩
    · have hcomm : (bottomLayerEquiv _ _ eExt heExt_D 1).toEquiv ∘ tsLayerMap₁ (K := K) A a =
          tsLayerMap₁ (K := K) B a ∘ (truncSymMapLinearEquiv 3 a e).toEquiv := by
        funext x
        exact tsLayerMap₁_natural e.toLinearMap a x
      have hcb : Function.Bijective ((bottomLayerEquiv _ _ eExt heExt_D 1).toEquiv ∘
          tsLayerMap₁ (K := K) A a) := by
        rw [hcomm]; exact hbij.comp (truncSymMapLinearEquiv 3 a e).bijective
      exact (Function.Bijective.of_comp_iff' (bottomLayerEquiv _ _ eExt heExt_D 1).bijective _).mp
        hcb
    · rw [(bottomLayerEquiv _ _ eExt heExt_D 2).finrank_eq]; exact hfin
  · intro hodd
    obtain ⟨hbij, hfin⟩ := hB.2 hodd
    refine ⟨?_, ?_⟩
    · have hcomm : (bottomLayerEquiv _ _ eExt heExt_D 2).toEquiv ∘ tsLayerMap₂ (K := K) A a =
          tsLayerMap₂ (K := K) B a ∘ (truncSymMapLinearEquiv 3 a e).toEquiv := by
        funext x
        exact tsLayerMap₂_natural e.toLinearMap a x
      have hcb : Function.Bijective ((bottomLayerEquiv _ _ eExt heExt_D 2).toEquiv ∘
          tsLayerMap₂ (K := K) A a) := by
        rw [hcomm]; exact hbij.comp (truncSymMapLinearEquiv 3 a e).bijective
      exact (Function.Bijective.of_comp_iff' (bottomLayerEquiv _ _ eExt heExt_D 2).bijective _).mp
        hcb
    · rw [(bottomLayerEquiv _ _ eExt heExt_D 1).finrank_eq]; exact hfin

omit [CharP K 3] in
private lemma bijective_of_finrank_eq_one_exists_ne_zero {U V : Type*}
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : U →ₗ[K] V) (hU : finrank K U = 1) (hV : finrank K V = 1)
    (u : U) (hfu : f u ≠ 0) : Function.Bijective f := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hpos : 0 < finrank K (LinearMap.ker f) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨v, hv_mem⟩, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
    have hle : finrank K (LinearMap.ker f) ≤ 1 := hU ▸ Submodule.finrank_le _
    have htop : LinearMap.ker f = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    exact hfu (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hinj⟩

private lemma tsHolds_fin0 (a : ℕ) : TSHolds (K := K) (Fin 0 → K) a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  cases a with
  | zero =>
    constructor
    · intro _
      have hdimT : finrank K (TruncSym K 3 (Fin 0 → K) 0) = 1 := by
        rw [(truncSymZeroEquiv 3 (Fin 0 → K)).finrank_eq, Module.finrank_self]
      have hD0 : extMap 0 (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) - 1 = 0 := by
        have h1 : extMap 0 (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) = 1 := by
          apply LinearMap.ext; intro x
          obtain ⟨c, rfl⟩ : ∃ c : K, x = c • ⟨1, SetLike.GradedOne.one_mem⟩ := by
            have hfin : finrank K (⋀[K]^0 ((Fin 0 → K) ⊗[K] (Fin 2 → K))) = 1 := by
              rw [exteriorPower.finrank_eq, Nat.choose_zero_right]
            have h1ne : (⟨1, SetLike.GradedOne.one_mem⟩ :
                ⋀[K]^0 ((Fin 0 → K) ⊗[K] (Fin 2 → K))) ≠ 0 := fun h ↦
              one_ne_zero (congrArg Subtype.val h)
            have hspan : Submodule.span K {(⟨1, SetLike.GradedOne.one_mem⟩ :
                ⋀[K]^0 ((Fin 0 → K) ⊗[K] (Fin 2 → K)))} = ⊤ :=
              Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton h1ne, hfin])
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := x))
            exact ⟨c, hc.symm⟩
          apply Subtype.ext
          rw [map_smul, SetLike.val_smul, extMap, exteriorPower_map_coe, map_one]; rfl
        rw [h1, sub_self]
      have hdimE : finrank K (⋀[K]^0 ((Fin 0 → K) ⊗[K] (Fin 2 → K))) = 1 := by
        rw [exteriorPower.finrank_eq, Nat.choose_zero_right]
      have hdimF1 : finrank K (BottomLayer (extMap 0
          (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) - 1) 1) = 1 := by
        have h1 : extMap 0 (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) = 1 := sub_eq_zero.mp hD0
        rw [finrank_bottomLayer_eq_blockCount _ le_rfl, h1, blockCount_one]; simp [hdimE]
      have hdimF2 : finrank K (BottomLayer (extMap 0
          (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) - 1) 2) = 0 := by
        have h1 : extMap 0 (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) = 1 := sub_eq_zero.mp hD0
        rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2), h1, blockCount_one]; simp
      refine ⟨bijective_of_finrank_eq_one_exists_ne_zero _ hdimT hdimF1 ⟨1, TruncSym.one_mem⟩ ?_,
        hdimF2⟩
      intro h0
      have hval : tsLayerMap₁ (Fin 0 → K) 0 ⟨1, TruncSym.one_mem⟩ =
          Submodule.Quotient.mk ⟨⟨1, SetLike.GradedOne.one_mem⟩,
            mem_layerNum_one (by rw [hD0]; rfl)⟩ := by
        have hmap1 : tsAlgHom (K := K) (Fin 0 → K) 1 = 1 := map_one _
        exact (congrArg (gradedVer3Proj₁ (fun i ↦ ⋀[K]^i ((Fin 0 → K) ⊗[K] (Fin 2 → K)))
            (tsPAlg (K := K) (Fin 0 → K)) (tsPAlg_mem (Fin 0 → K)) 0
            (tsPAlg_gradedEnd_sub (Fin 0 → K) 0)) hmap1).trans
          (gradedVer3Proj₁_one (fun i ↦ ⋀[K]^i ((Fin 0 → K) ⊗[K] (Fin 2 → K)))
            (tsPAlg (K := K) (Fin 0 → K)) (tsPAlg_mem (Fin 0 → K))
            (tsPAlg_gradedEnd_sub (Fin 0 → K) 0) (mem_layerNum_one (by rw [hD0]; rfl)))
      rw [hval, Submodule.Quotient.mk_eq_zero] at h0
      rcases h0.2 with ⟨w, hw⟩
      have hw' : (extMap 0 (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) - 1) w =
          ⟨1, SetLike.GradedOne.one_mem⟩ := by simpa [pow_one] using hw
      rw [hD0, LinearMap.zero_apply] at hw'
      exact one_ne_zero (congrArg Subtype.val hw'.symm)
    · intro hodd; exact absurd hodd (by decide)
  | succ a =>
    have hsubT : Subsingleton (TruncSym K 3 (Fin 0 → K) (a + 1)) :=
      subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
    have hfinE : finrank K (⋀[K]^(a + 1) ((Fin 0 → K) ⊗[K] (Fin 2 → K))) = 0 := by
      rw [exteriorPower.finrank_eq, Module.finrank_tensorProduct, finrank_fin_fun, zero_mul,
        Nat.choose_zero_succ]
    have hsubE : Subsingleton (⋀[K]^(a + 1) ((Fin 0 → K) ⊗[K] (Fin 2 → K))) :=
      Module.finrank_zero_iff.mp hfinE
    have hsub1 : Subsingleton (BottomLayer
        (extMap (a + 1) (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) - 1) 1) := inferInstance
    have hsub2 : Subsingleton (BottomLayer
        (extMap (a + 1) (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) - 1) 2) := inferInstance
    exact ⟨fun _ ↦ ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
        Module.finrank_zero_of_subsingleton⟩,
      fun _ ↦ ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
        Module.finrank_zero_of_subsingleton⟩⟩

private noncomputable def tsFin1Equiv :
    ((Fin 1 → K) ⊗[K] (Fin 2 → K)) ≃ₗ[K] (Fin 2 → K) :=
  (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K) (LinearEquiv.refl K _)).trans
    (TensorProduct.lid K (Fin 2 → K))

omit [CharP K 3] in
private lemma tsFin1Equiv_D (z : (Fin 1 → K) ⊗[K] (Fin 2 → K)) :
    tsFin1Equiv (K := K) ((1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) z) =
      (1 + shift K 2) (tsFin1Equiv (K := K) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul v u =>
    simp [tsFin1Equiv, LinearMap.lTensor_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private lemma tsHolds_fin1_zero : TSHolds (K := K) (Fin 1 → K) 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let V := (Fin 1 → K) ⊗[K] (Fin 2 → K)
  constructor
  · intro _
    have hdimT : finrank K (TruncSym K 3 (Fin 1 → K) 0) = 1 := by
      rw [(truncSymZeroEquiv 3 (Fin 1 → K)).finrank_eq, Module.finrank_self]
    have hdimE : finrank K (⋀[K]^0 V) = 1 := by
      rw [exteriorPower.finrank_eq, Nat.choose_zero_right]
    have hD0 : extMap 0 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1 = 0 := by
      have h1 : extMap 0 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) = 1 := by
        apply LinearMap.ext; intro x
        have h1ne : (⟨1, SetLike.GradedOne.one_mem⟩ : ⋀[K]^0 V) ≠ 0 := fun h ↦
          one_ne_zero (congrArg Subtype.val h)
        have hspan : Submodule.span K {(⟨1, SetLike.GradedOne.one_mem⟩ : ⋀[K]^0 V)} = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton h1ne, hdimE])
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := x))
        rw [← hc]
        apply Subtype.ext
        rw [map_smul, SetLike.val_smul, extMap, exteriorPower_map_coe, map_one]; rfl
      rw [h1, sub_self]
    have hdimF1 : finrank K (BottomLayer (extMap 0
        (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 1) = 1 := by
      have h1 : extMap 0 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) = 1 := sub_eq_zero.mp hD0
      rw [finrank_bottomLayer_eq_blockCount _ le_rfl, h1, blockCount_one]; simp [hdimE]
    have hdimF2 : finrank K (BottomLayer (extMap 0
        (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 2) = 0 := by
      have h1 : extMap 0 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) = 1 := sub_eq_zero.mp hD0
      rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2), h1, blockCount_one]; simp
    refine ⟨bijective_of_finrank_eq_one_exists_ne_zero _ hdimT hdimF1 ⟨1, TruncSym.one_mem⟩ ?_,
      hdimF2⟩
    intro h0
    have hval : tsLayerMap₁ (Fin 1 → K) 0 ⟨1, TruncSym.one_mem⟩ =
        Submodule.Quotient.mk ⟨⟨1, SetLike.GradedOne.one_mem⟩,
          mem_layerNum_one (by rw [hD0]; rfl)⟩ := by
      have hmap1 : tsAlgHom (K := K) (Fin 1 → K) 1 = 1 := map_one _
      exact (congrArg (gradedVer3Proj₁ (fun i ↦ ⋀[K]^i V) (tsPAlg (K := K) (Fin 1 → K))
          (tsPAlg_mem (Fin 1 → K)) 0 (tsPAlg_gradedEnd_sub (Fin 1 → K) 0)) hmap1).trans
        (gradedVer3Proj₁_one (fun i ↦ ⋀[K]^i V) (tsPAlg (K := K) (Fin 1 → K))
          (tsPAlg_mem (Fin 1 → K)) (tsPAlg_gradedEnd_sub (Fin 1 → K) 0)
          (mem_layerNum_one (by rw [hD0]; rfl)))
    rw [hval, Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨w, hw⟩
    have hw' : (extMap 0 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) w =
        ⟨1, SetLike.GradedOne.one_mem⟩ := by simpa [pow_one] using hw
    rw [hD0, LinearMap.zero_apply] at hw'
    exact one_ne_zero (congrArg Subtype.val hw'.symm)
  · intro hodd; exact absurd hodd (by decide)

private lemma tsHolds_fin1_one : TSHolds (K := K) (Fin 1 → K) 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e0 : Fin 1 → K := Pi.single 0 1
  let u0 : Fin 2 → K := Pi.single 0 1
  let u1 : Fin 2 → K := Pi.single 1 1
  let V := (Fin 1 → K) ⊗[K] (Fin 2 → K)
  let eV := tsFin1Equiv (K := K)
  let D1V : Module.End K (⋀[K]^1 V) := extMap 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1
  let D12 : Module.End K (⋀[K]^1 (Fin 2 → K)) := extMap 1 (1 + shift K 2) - 1
  have hcomp_lin : eV.toLinearMap.comp (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) =
      (1 + shift K 2).comp eV.toLinearMap := LinearMap.ext tsFin1Equiv_D
  constructor
  · intro hev; exact absurd hev (by decide)
  · intro _
    have hdimT : finrank K (TruncSym K 3 (Fin 1 → K) 1) = 1 := by
      rw [(truncSymOneEquiv (K := K) 3 (Fin 1 → K)).symm.finrank_eq, finrank_fin_fun]
    have hbc : ∀ c, blockCount (extMap 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2))) c =
        if c = 2 then 1 else 0 := fun c ↦ by
      have h1 := blockCount_conj'
        (extMap 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)))
        (extMap 1 (1 + shift K 2)) (extMapLinearEquiv 1 eV)
        (fun z ↦ by
          apply Subtype.ext
          simp only [extMapLinearEquiv_coe, extMap, exteriorPower_map_coe]
          rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp_lin,
            ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]) c
      rw [h1, blockCount_extMap_one, show (1 + shift K 2 : Module.End K (Fin 2 → K)) =
        jordanBlock K 2 from rfl, blockCount_jordanBlock K (by omega : 0 < 2) c]
    have hdimF1 : finrank K (BottomLayer D1V 1) = 0 := by
      rw [finrank_bottomLayer_eq_blockCount _ le_rfl, hbc 1]; simp
    have hdimF2 : finrank K (BottomLayer D1V 2) = 1 := by
      rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2), hbc 2]; simp
    have hD1_sq : D1V ^ 2 = 0 := by
      apply LinearMap.ext; intro z
      apply (extMapLinearEquiv 1 eV).injective
      have hconj : ∀ t (w : ⋀[K]^1 V),
          extMapLinearEquiv 1 eV ((D1V ^ t) w) = (D12 ^ t) (extMapLinearEquiv 1 eV w) := fun t ↦ by
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro w
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← iht]
          apply Subtype.ext
          simp only [D1V, D12, LinearMap.sub_apply, Module.End.one_apply, map_sub,
            Submodule.coe_sub, extMapLinearEquiv_coe, extMap, exteriorPower_map_coe]
          congr 1
          rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp_lin,
            ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
      rw [hconj, LinearMap.zero_apply, map_zero]
      have hsq2 : D12 ^ 2 = 0 := by
        apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
        have hstep : ∀ g : Fin 1 → (Fin 2 → K),
            D12 (exteriorPower.ιMulti K 1 g) =
              exteriorPower.ιMulti K 1 (fun i ↦ shift K 2 (g i)) := fun g ↦ by
          apply Subtype.ext
          simp only [D12, LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub,
            exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe, extMap,
            ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
            List.prod_nil, mul_one, Function.comp_apply, LinearMap.add_apply, map_add,
            add_sub_cancel_left]
        simp only [LinearMap.compAlternatingMap_apply, pow_two, Module.End.mul_apply, hstep]
        apply Subtype.ext
        simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
          List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        have hs2 : shift K 2 (shift K 2 (f 0)) = 0 := by
          change (shift K 2 ^ 2) (f 0) = 0; rw [shift_pow_self]; rfl
        rw [hs2, map_zero]; rfl
      rw [hsq2, LinearMap.zero_apply]
    refine ⟨bijective_of_finrank_eq_one_exists_ne_zero _ hdimT hdimF2
      ⟨TruncAlg.ι K 3 (Fin 1 → K) e0, TruncSym.ι_mem e0⟩ ?_, hdimF1⟩
    intro h0
    have he0_mem : tsE0 (K := K) (Fin 1 → K) e0 ∈ ⋀[K]^1 V := by
      dsimp only [tsE0]; simpa only [pow_one] using LinearMap.mem_range_self _ (e0 ⊗ₜ[K] u0)
    have he1_mem : tsE1 (K := K) (Fin 1 → K) e0 ∈ ⋀[K]^1 V := by
      dsimp only [tsE1]; simpa only [pow_one] using LinearMap.mem_range_self _ (e0 ⊗ₜ[K] u1)
    have hD1_e0 : D1V ⟨tsE0 (Fin 1 → K) e0, he0_mem⟩ = 0 := by
      apply Subtype.ext
      have h := tsP_sub_one_e0 (K := K) (Fin 1 → K) e0
      simpa only [D1V, LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub, extMap,
        exteriorPower_map_coe, ZeroMemClass.coe_zero, tsPAlg, AlgHom.toLinearMap_apply] using h
    have hD1_e1 : (D1V ^ 1) ⟨tsE1 (Fin 1 → K) e0, he1_mem⟩ = ⟨tsE0 (Fin 1 → K) e0, he0_mem⟩ := by
      rw [pow_one]; apply Subtype.ext
      have h := tsP_sub_one_e1 (K := K) (Fin 1 → K) e0
      simpa only [D1V, LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub, extMap,
        exteriorPower_map_coe, tsPAlg, AlgHom.toLinearMap_apply] using h
    have hval : tsLayerMap₂ (Fin 1 → K) 1 ⟨TruncAlg.ι K 3 (Fin 1 → K) e0, TruncSym.ι_mem e0⟩ =
        Submodule.Quotient.mk ⟨⟨tsE0 (Fin 1 → K) e0, he0_mem⟩,
          mem_layerNum_of_pow (c := 2) hD1_e0 hD1_e1⟩ := by
      have hι : tsAlgHom (K := K) (Fin 1 → K) (TruncAlg.ι K 3 (Fin 1 → K) e0) =
          ⟨0, Submodule.Quotient.mk ⟨tsE0 (Fin 1 → K) e0, tsE0_mem_layerNum2 _ e0⟩⟩ :=
        tsAlgHom_ι (Fin 1 → K) e0
      exact (congrArg (gradedVer3Proj₂ (fun i ↦ ⋀[K]^i V) (tsPAlg (K := K) (Fin 1 → K))
          (tsPAlg_mem (Fin 1 → K)) 1 (tsPAlg_gradedEnd_sub (Fin 1 → K) 1)) hι).trans
        (gradedVer3Proj₂_mk_homog (fun i ↦ ⋀[K]^i V) (tsPAlg (K := K) (Fin 1 → K))
          (tsPAlg_mem (Fin 1 → K)) 1 (tsPAlg_gradedEnd_sub (Fin 1 → K) 1) 0
          ⟨tsE0 (Fin 1 → K) e0, he0_mem⟩ (tsE0_mem_layerNum2 _ e0)
          (mem_layerNum_of_pow (c := 2) hD1_e0 hD1_e1))
    rw [hval, Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨w, hw⟩
    have hw' : (D1V ^ 2) w = ⟨tsE0 (Fin 1 → K) e0, he0_mem⟩ := hw
    rw [hD1_sq, LinearMap.zero_apply] at hw'
    have he0_zero : tsE0 (Fin 1 → K) e0 = 0 := (congrArg Subtype.val hw').symm
    let φ : V →ₗ[K] Module.End K (Fin 2 → K) :=
      (LinearMap.toSpanSingleton K _ (shift K 2)).comp ((LinearMap.proj 0).comp eV.toLinearMap)
    have hφ_sq : ∀ z : V, φ z * φ z = 0 := fun z ↦ by
      change (eV z 0 • shift K 2) * (eV z 0 • shift K 2) = 0
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← pow_two, shift_pow_self, smul_zero,
        smul_zero]
    have hl0 := congrArg (ExteriorAlgebra.lift K ⟨φ, hφ_sq⟩) he0_zero
    rw [map_zero] at hl0
    have hl1 : ExteriorAlgebra.lift K ⟨φ, hφ_sq⟩ (tsE0 (Fin 1 → K) e0) = shift K 2 := by
      dsimp only [tsE0]
      rw [ExteriorAlgebra.lift_ι_apply]
      change (eV (e0 ⊗ₜ[K] u0) 0) • shift K 2 = shift K 2
      have h00 : eV (e0 ⊗ₜ[K] u0) 0 = 1 := by
        simp [eV, tsFin1Equiv, e0, u0]
      rw [h00, one_smul]
    rw [hl1] at hl0
    have hne : shift K 2 u1 0 ≠ 0 := by simp [shift, u1]
    exact hne (congrFun (congrArg (fun T : Module.End K (Fin 2 → K) ↦ T u1) hl0) 0)

private lemma tsHolds_fin1_two : TSHolds (K := K) (Fin 1 → K) 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e0 : Fin 1 → K := Pi.single 0 1
  let u0 : Fin 2 → K := Pi.single 0 1
  let u1 : Fin 2 → K := Pi.single 1 1
  let V := (Fin 1 → K) ⊗[K] (Fin 2 → K)
  let eV := tsFin1Equiv (K := K)
  have hcomp_lin : eV.toLinearMap.comp (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) =
      (1 + shift K 2).comp eV.toLinearMap := LinearMap.ext tsFin1Equiv_D
  have hfinV : finrank K V = 2 := by rw [eV.finrank_eq, finrank_fin_fun]
  constructor
  · intro _
    have hdimT : finrank K (TruncSym K 3 (Fin 1 → K) 2) = 1 := by
      rw [finrank_truncSym_eq 3 2 (Pi.basisFun K (Fin 1))]
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ ⟨2, by omega⟩, by simp⟩, fun α ↦ ?_⟩
      apply Subtype.ext; funext i; fin_cases i; apply Fin.ext; simpa using α.2
    have hdimE : finrank K (⋀[K]^2 V) = 1 := by
      rw [exteriorPower.finrank_eq, hfinV, Nat.choose_self]
    have hD2_zero : extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1 = 0 := by
      have h1 : extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) = 1 := by
        apply LinearMap.ext; intro x
        apply (extMapLinearEquiv 2 eV).injective
        have hconj : extMapLinearEquiv 2 eV
            (extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) x) =
            extMap 2 (1 + shift K 2) (extMapLinearEquiv 2 eV x) := by
          apply Subtype.ext
          simp only [extMapLinearEquiv_coe, extMap, exteriorPower_map_coe]
          rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp_lin,
            ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
        rw [hconj, Module.End.one_apply]
        have htop : extMap 2 (1 + shift K 2) = 1 := by
          apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
          have hf0 : f 0 = (f 0 0) • u0 + (f 0 1) • u1 := by
            funext i; fin_cases i <;> simp [u0, u1]
          have hf1 : f (Fin.succ 0) = (f (Fin.succ 0) 0) • u0 + (f (Fin.succ 0) 1) • u1 := by
            funext i; fin_cases i <;> simp [u0, u1]
          apply Subtype.ext
          simp only [LinearMap.compAlternatingMap_apply, Module.End.one_apply,
            exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe, extMap,
            ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
            List.prod_nil, mul_one, Function.comp_apply]
          have hP0 : (1 + shift K 2) u0 = u0 := by funext i; fin_cases i <;> simp [u0, shift]
          have hP1 : (1 + shift K 2) u1 = u1 + u0 := by
            funext i; fin_cases i <;> simp [u0, u1, shift]
          rw [hf0, hf1]
          simp only [map_add, map_smul, hP0, hP1]
          have h00 : ExteriorAlgebra.ι K u0 * ExteriorAlgebra.ι K u0 = 0 :=
            ExteriorAlgebra.ι_sq_zero _
          have h11 : ExteriorAlgebra.ι K u1 * ExteriorAlgebra.ι K u1 = 0 :=
            ExteriorAlgebra.ι_sq_zero _
          have h10 : ExteriorAlgebra.ι K u1 * ExteriorAlgebra.ι K u0 =
              -(ExteriorAlgebra.ι K u0 * ExteriorAlgebra.ι K u1) :=
            eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h00, h11, h10,
            smul_zero, add_zero, zero_add, smul_neg]
          abel_nf
        rw [htop, Module.End.one_apply]
      rw [h1, sub_self]
    have hdimF1 : finrank K (BottomLayer (extMap 2
        (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 1) = 1 := by
      have h1 : extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) = 1 :=
        sub_eq_zero.mp hD2_zero
      rw [finrank_bottomLayer_eq_blockCount _ le_rfl, h1, blockCount_one]; simp [hdimE]
    have hdimF2 : finrank K (BottomLayer (extMap 2
        (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 2) = 0 := by
      have h1 : extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) = 1 :=
        sub_eq_zero.mp hD2_zero
      rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2), h1, blockCount_one]; simp
    have hmem2 : TruncAlg.ι K 3 (Fin 1 → K) e0 ^ 2 ∈ TruncSym K 3 (Fin 1 → K) 2 := by
      simpa only [mul_one] using TruncSym.pow_mem (TruncSym.ι_mem (K := K) (p := 3) e0) 2
    refine ⟨bijective_of_finrank_eq_one_exists_ne_zero _ hdimT hdimF1 ⟨_, hmem2⟩ ?_, hdimF2⟩
    intro h0
    let m0 : layerNum ((tsPAlg (K := K) (Fin 1 → K)).toLinearMap - 1) 2 :=
      ⟨tsE0 (K := K) (Fin 1 → K) e0, tsE0_mem_layerNum2 _ e0⟩
    have hm2_mem : tsE0 (K := K) (Fin 1 → K) e0 * tsE1 (K := K) (Fin 1 → K) e0 -
        tsE1 (K := K) (Fin 1 → K) e0 * tsE0 (K := K) (Fin 1 → K) e0 ∈
        layerNum ((tsPAlg (K := K) (Fin 1 → K)).toLinearMap - 1) 1 :=
      ver3Alg_odd_mul_odd_mem (LinearMap.mem_ker.mp m0.2.1) (tsP_sub_one_e1 _ e0)
        (LinearMap.mem_ker.mp m0.2.1) (tsP_sub_one_e1 _ e0)
    have hsq : tsAlgHom (K := K) (Fin 1 → K) (TruncAlg.ι K 3 (Fin 1 → K) e0 ^ 2) =
        ⟨Submodule.Quotient.mk ⟨tsE0 (K := K) (Fin 1 → K) e0 * tsE1 (K := K) (Fin 1 → K) e0 -
          tsE1 (K := K) (Fin 1 → K) e0 * tsE0 (K := K) (Fin 1 → K) e0, hm2_mem⟩, 0⟩ := by
      rw [map_pow, pow_two, tsAlgHom_ι]
      exact ver3Alg_odd_mul_odd m0 m0 (tsP_sub_one_e1 _ e0) (tsP_sub_one_e1 _ e0)
    have hprod_mem : tsE0 (K := K) (Fin 1 → K) e0 * tsE1 (K := K) (Fin 1 → K) e0 -
        tsE1 (K := K) (Fin 1 → K) e0 * tsE0 (K := K) (Fin 1 → K) e0 ∈ ⋀[K]^2 V := by
      have h1 : tsE0 (K := K) (Fin 1 → K) e0 ∈ ⋀[K]^1 V := by
        dsimp only [tsE0]; simpa only [pow_one] using LinearMap.mem_range_self _ (e0 ⊗ₜ[K] u0)
      have h2 : tsE1 (K := K) (Fin 1 → K) e0 ∈ ⋀[K]^1 V := by
        dsimp only [tsE1]; simpa only [pow_one] using LinearMap.mem_range_self _ (e0 ⊗ₜ[K] u1)
      exact Submodule.sub_mem _ (SetLike.GradedMul.mul_mem h1 h2)
        (SetLike.GradedMul.mul_mem h2 h1)
    have hval : tsLayerMap₁ (Fin 1 → K) 2 ⟨_, hmem2⟩ =
        Submodule.Quotient.mk ⟨⟨tsE0 (K := K) (Fin 1 → K) e0 * tsE1 (K := K) (Fin 1 → K) e0 -
            tsE1 (K := K) (Fin 1 → K) e0 * tsE0 (K := K) (Fin 1 → K) e0, hprod_mem⟩,
          mem_layerNum_one (by rw [hD2_zero]; rfl)⟩ :=
      (congrArg (gradedVer3Proj₁ (fun i ↦ ⋀[K]^i V) (tsPAlg (K := K) (Fin 1 → K))
          (tsPAlg_mem (Fin 1 → K)) 2 (tsPAlg_gradedEnd_sub (Fin 1 → K) 2)) hsq).trans
        (gradedVer3Proj₁_mk_homog (fun i ↦ ⋀[K]^i V) (tsPAlg (K := K) (Fin 1 → K))
          (tsPAlg_mem (Fin 1 → K)) 2 (tsPAlg_gradedEnd_sub (Fin 1 → K) 2) ⟨_, hprod_mem⟩
          hm2_mem (mem_layerNum_one (by rw [hD2_zero]; rfl)) 0)
    rw [hval, Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨w, hw⟩
    have hw' : (extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) w =
        ⟨_, hprod_mem⟩ := by simpa [pow_one] using hw
    rw [hD2_zero, LinearMap.zero_apply] at hw'
    have hdiff0 : tsE0 (K := K) (Fin 1 → K) e0 * tsE1 (K := K) (Fin 1 → K) e0 -
        tsE1 (K := K) (Fin 1 → K) e0 * tsE0 (K := K) (Fin 1 → K) e0 = 0 :=
      (congrArg Subtype.val hw').symm
    have hswap : tsE1 (K := K) (Fin 1 → K) e0 * tsE0 (K := K) (Fin 1 → K) e0 =
        -(tsE0 (K := K) (Fin 1 → K) e0 * tsE1 (K := K) (Fin 1 → K) e0) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [hswap, sub_neg_eq_add, ← two_smul K] at hdiff0
    have h2ne : (2 : K) ≠ 0 := by
      intro h2
      have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
      exact one_ne_zero (calc (1 : K) = 3 - 2 := by norm_num
        _ = 0 := by rw [h3, h2, sub_self])
    have hprod0 : tsE0 (Fin 1 → K) e0 * tsE1 (Fin 1 → K) e0 = 0 :=
      (smul_eq_zero.mp hdiff0).resolve_left h2ne
    have hmap0 := congrArg (ExteriorAlgebra.map eV.toLinearMap) hprod0
    rw [map_mul, map_zero] at hmap0
    have hι01 : ExteriorAlgebra.map eV.toLinearMap (tsE0 (Fin 1 → K) e0) *
        ExteriorAlgebra.map eV.toLinearMap (tsE1 (Fin 1 → K) e0) =
        ExteriorAlgebra.ιMulti K 2 ![u0, u1] := by
      simp only [tsE0, tsE1, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.ιMulti_apply,
        List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      congr 2 <;> simp [eV, tsFin1Equiv, e0, u0, u1]
    rw [hι01] at hmap0
    have hne_top : (exteriorPower.ιMulti K 2 ![u0, u1] : ⋀[K]^2 (Fin 2 → K)) ≠ 0 := by
      intro hz
      have hspan : Submodule.span K (Set.range (exteriorPower.ιMulti K 2 (M := Fin 2 → K))) =
          ⊤ := exteriorPower.ιMulti_span K 2 (Fin 2 → K)
      have hfin2 : finrank K (⋀[K]^2 (Fin 2 → K)) = 1 := by
        rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_self]
      have hbot : Submodule.span K (Set.range (exteriorPower.ιMulti K 2 (M := Fin 2 → K))) =
          ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨f, rfl⟩
        have hf0 : f 0 = (f 0 0) • u0 + (f 0 1) • u1 := by
          funext i; fin_cases i <;> simp [u0, u1]
        have hf1 : f (Fin.succ 0) = (f (Fin.succ 0) 0) • u0 + (f (Fin.succ 0) 1) • u1 := by
          funext i; fin_cases i <;> simp [u0, u1]
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        rw [hf0, hf1]
        simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
        have h00 : ExteriorAlgebra.ι K u0 * ExteriorAlgebra.ι K u0 = 0 :=
          ExteriorAlgebra.ι_sq_zero _
        have h11 : ExteriorAlgebra.ι K u1 * ExteriorAlgebra.ι K u1 = 0 :=
          ExteriorAlgebra.ι_sq_zero _
        have h10 : ExteriorAlgebra.ι K u1 * ExteriorAlgebra.ι K u0 =
            -(ExteriorAlgebra.ι K u0 * ExteriorAlgebra.ι K u1) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
        have h01 : ExteriorAlgebra.ι K u0 * ExteriorAlgebra.ι K u1 = 0 := by
          simpa [ExteriorAlgebra.ιMulti_apply] using congrArg Subtype.val hz
        simp [h00, h11, h10, h01]
      rw [hbot] at hspan
      have h0' : finrank K (⋀[K]^2 (Fin 2 → K)) = 0 := by
        rw [← finrank_top (R := K), ← hspan, finrank_bot]
      omega
    exact hne_top (Subtype.ext (by simpa [exteriorPower.ιMulti_apply_coe] using hmap0))
  · intro hodd; exact absurd hodd (by decide)

private lemma tsHolds_fin1 (a : ℕ) : TSHolds (K := K) (Fin 1 → K) a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  match a with
  | 0 => exact tsHolds_fin1_zero
  | 1 => exact tsHolds_fin1_one
  | 2 => exact tsHolds_fin1_two
  | m + 3 =>
    have hfinV : finrank K ((Fin 1 → K) ⊗[K] (Fin 2 → K)) = 2 := by
      rw [(tsFin1Equiv (K := K)).finrank_eq, finrank_fin_fun]
    have hsubT : Subsingleton (TruncSym K 3 (Fin 1 → K) (m + 3)) :=
      subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
    have hfinE : finrank K (⋀[K]^(m + 3) ((Fin 1 → K) ⊗[K] (Fin 2 → K))) = 0 := by
      rw [exteriorPower.finrank_eq, hfinV, Nat.choose_eq_zero_of_lt (by omega)]
    have hsubE : Subsingleton (⋀[K]^(m + 3) ((Fin 1 → K) ⊗[K] (Fin 2 → K))) :=
      Module.finrank_zero_iff.mp hfinE
    have hsub1 : Subsingleton (BottomLayer
        (extMap (m + 3) (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 1) := inferInstance
    have hsub2 : Subsingleton (BottomLayer
        (extMap (m + 3) (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 2) := inferInstance
    exact ⟨fun _ ↦ ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
        Module.finrank_zero_of_subsingleton⟩,
      fun _ ↦ ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
        Module.finrank_zero_of_subsingleton⟩⟩

omit [CharP K 3] in
private lemma tsPAlg_comm_rTensor {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (g : A →ₗ[K] B)
    (x : ExteriorAlgebra K (A ⊗[K] (Fin 2 → K))) :
    ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g) (tsPAlg (K := K) A x) =
      tsPAlg (K := K) B (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g) x) := by
  simp only [tsPAlg, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 2; apply TensorProduct.ext'; intro v u
  simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

private lemma extMap_lTensor_shift2_cube {A : Type*} [AddCommGroup A] [Module K A] (i : ℕ) :
    (extMap i (1 + LinearMap.lTensor A (shift K 2)) - 1) ^ 3 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hS : (LinearMap.lTensor A (shift K 2)) ^ 3 = 0 := by
    have hp : ∀ t, (LinearMap.lTensor A (shift K 2)) ^ t =
        LinearMap.lTensor A (shift K 2 ^ t) := fun t ↦ by
      induction t with
      | zero => simp [Module.End.one_eq_id]
      | succ t iht => rw [pow_succ', pow_succ', iht]; apply TensorProduct.ext'; intro _ _; rfl
    rw [hp, show (3 : ℕ) = 2 + 1 by rfl, pow_add, shift_pow_self, zero_mul,
      LinearMap.lTensor_zero]
  exact extMap_one_add_sub_one_pow_prime 3 hS i

private noncomputable def tsProdExtEquiv (A B : Type*) [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B] (a : ℕ) :
    (∀ i : Fin (a + 1),
        (⋀[K]^i.1 (A ⊗[K] (Fin 2 → K))) ⊗[K] (⋀[K]^(a - i.1) (B ⊗[K] (Fin 2 → K)))) ≃ₗ[K]
      (⋀[K]^a ((A × B) ⊗[K] (Fin 2 → K))) :=
  (extProdEquiv K (A ⊗[K] (Fin 2 → K)) (B ⊗[K] (Fin 2 → K)) a).trans
    (extMapLinearEquiv a (prodTensorRightEquiv A B (Fin 2 → K)))

omit [CharP K 3] in
private lemma tsProdExtEquiv_D {A B : Type*} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B] (a : ℕ)
    (w : ∀ i : Fin (a + 1),
      (⋀[K]^i.1 (A ⊗[K] (Fin 2 → K))) ⊗[K] (⋀[K]^(a - i.1) (B ⊗[K] (Fin 2 → K)))) :
    tsProdExtEquiv (K := K) A B a
      (LinearMap.piMap (fun i : Fin (a + 1) ↦
        tensorDiff (extMap i.1 (1 + LinearMap.lTensor A (shift K 2)) - 1)
          (extMap (a - i.1) (1 + LinearMap.lTensor B (shift K 2)) - 1)) w) =
      (extMap a (1 + LinearMap.lTensor (A × B) (shift K 2)) - 1)
        (tsProdExtEquiv (K := K) A B a w) := by
  have heProdV_D : ∀ z, prodTensorRightEquiv A B (Fin 2 → K)
      ((1 + LinearMap.prodMap (LinearMap.lTensor A (shift K 2))
        (LinearMap.lTensor B (shift K 2))) z) =
      (1 + LinearMap.lTensor (A × B) (shift K 2)) (prodTensorRightEquiv A B (Fin 2 → K) z) := by
    have hinl : ∀ z : A ⊗[K] (Fin 2 → K),
        LinearMap.rTensor (Fin 2 → K) (LinearMap.inl K A B)
          ((1 + LinearMap.lTensor A (shift K 2)) z) =
        (1 + LinearMap.lTensor (A × B) (shift K 2))
          (LinearMap.rTensor (Fin 2 → K) (LinearMap.inl K A B) z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x u => simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    have hinr : ∀ z : B ⊗[K] (Fin 2 → K),
        LinearMap.rTensor (Fin 2 → K) (LinearMap.inr K A B)
          ((1 + LinearMap.lTensor B (shift K 2)) z) =
        (1 + LinearMap.lTensor (A × B) (shift K 2))
          (LinearMap.rTensor (Fin 2 → K) (LinearMap.inr K A B) z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul y u => simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    rintro ⟨z₁, z₂⟩
    have hsplit : (z₁, z₂) = (z₁, 0) + (0, z₂) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add, map_add]
    conv_rhs => rw [hsplit, map_add, map_add]
    congr 1
    · have h1 : (1 + LinearMap.prodMap (LinearMap.lTensor A (shift K 2))
          (LinearMap.lTensor B (shift K 2))) (z₁, (0 : B ⊗[K] (Fin 2 → K))) =
          ((1 + LinearMap.lTensor A (shift K 2)) z₁, 0) := by ext <;> simp
      rw [h1, prodTensorRightEquiv_inl, prodTensorRightEquiv_inl, hinl]
    · have h2 : (1 + LinearMap.prodMap (LinearMap.lTensor A (shift K 2))
          (LinearMap.lTensor B (shift K 2))) ((0 : A ⊗[K] (Fin 2 → K)), z₂) =
          (0, (1 + LinearMap.lTensor B (shift K 2)) z₂) := by ext <;> simp
      rw [h2, prodTensorRightEquiv_inr, prodTensorRightEquiv_inr, hinr]
  dsimp only [tsProdExtEquiv, LinearEquiv.trans_apply]
  rw [← extProdEquiv_diff (LinearMap.lTensor A (shift K 2)) (LinearMap.lTensor B (shift K 2)) a w]
  apply Subtype.ext
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
    extMapLinearEquiv_coe, extMap, exteriorPower_map_coe, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map]
  congr 3; apply LinearMap.ext; exact heProdV_D

omit [CharP K 3] in
private lemma tsProdExtEquiv_single_coe {A B : Type*} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B] (a : ℕ)
    (i : Fin (a + 1)) (x : ⋀[K]^i.1 (A ⊗[K] (Fin 2 → K)))
    (y : ⋀[K]^(a - i.1) (B ⊗[K] (Fin 2 → K))) :
    (tsProdExtEquiv (K := K) A B a (LinearMap.single K _ i (x ⊗ₜ[K] y)) :
        ExteriorAlgebra K ((A × B) ⊗[K] (Fin 2 → K))) =
      ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inl K A B)) x.1 *
        ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inr K A B)) y.1 := by
  have hext_single : extProdEquiv K (A ⊗[K] (Fin 2 → K)) (B ⊗[K] (Fin 2 → K)) a
      (LinearMap.single K _ i (x ⊗ₜ[K] y)) =
      extProdSummand K (A ⊗[K] (Fin 2 → K)) (B ⊗[K] (Fin 2 → K)) a i (x ⊗ₜ[K] y) := by
    change extProdTo K _ _ a _ = _
    simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  dsimp only [tsProdExtEquiv, LinearEquiv.trans_apply]
  rw [hext_single, extMapLinearEquiv_coe, extProdSummand_coe, map_mul, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 2
  · congr 1; apply LinearMap.ext; intro z; exact prodTensorRightEquiv_inl z
  · congr 1; apply LinearMap.ext; intro z; exact prodTensorRightEquiv_inr z

private lemma tsHolds_prod_even {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (hA : ∀ i, TSHolds (K := K) A i) (hB : ∀ j, TSHolds (K := K) B j) (a : ℕ) (ha_even : Even a) :
    Function.Bijective (tsLayerMap₁ (K := K) (A × B) a) ∧
    finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor (A × B) (shift K 2)) - 1) 2) = 0 :=
  gradedTS_prod_even
    (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (fun j ↦ ⋀[K]^j (B ⊗[K] (Fin 2 → K)))
    (fun n ↦ ⋀[K]^n ((A × B) ⊗[K] (Fin 2 → K)))
    (tsPAlg A) (tsPAlg_mem A) (tsPAlg B) (tsPAlg_mem B) (tsPAlg (A × B)) (tsPAlg_mem (A × B))
    (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inl K A B)))
    (tsPAlg_comm_rTensor (LinearMap.inl K A B))
    (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inr K A B)))
    (tsPAlg_comm_rTensor (LinearMap.inr K A B))
    a
    (fun i ↦ extMap i (1 + LinearMap.lTensor A (shift K 2)) - 1) (tsPAlg_gradedEnd_sub A)
    (extMap_lTensor_shift2_cube (K := K) (A := A))
    (fun j ↦ extMap j (1 + LinearMap.lTensor B (shift K 2)) - 1) (tsPAlg_gradedEnd_sub B)
    (extMap_lTensor_shift2_cube (K := K) (A := B))
    (extMap a (1 + LinearMap.lTensor (A × B) (shift K 2)) - 1) (tsPAlg_gradedEnd_sub (A × B) a)
    (tsProdExtEquiv (K := K) A B a) (tsProdExtEquiv_D (K := K) (A := A) (B := B) a)
    (tsProdExtEquiv_single_coe a)
    (truncSymProdEquiv (K := K) 3 A B a)
    (fun i ↦ (tsAlgHom A).toLinearMap.comp (TruncSym K 3 A i).subtype)
    (fun j ↦ (tsAlgHom B).toLinearMap.comp (TruncSym K 3 B j).subtype)
    ((tsAlgHom (A × B)).toLinearMap.comp (TruncSym K 3 (A × B) a).subtype)
    (fun _ u ↦ tsAlgHom_isHomog A u) (fun _ v ↦ tsAlgHom_isHomog B v)
    (fun i u v ↦ by
      change tsAlgHom (A × B) (truncSymProdEquiv (K := K) 3 A B a
        (LinearMap.single K _ i (u ⊗ₜ[K] v))).1 = _
      rw [truncSymProdEquiv_single, map_mul]
      exact congrArg₂ (· * ·) (tsAlgHom_natural (LinearMap.inl K A B) u.1).symm
        (tsAlgHom_natural (LinearMap.inr K A B) v.1).symm)
    hA hB ha_even

private lemma tsHolds_prod_odd {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (hA : ∀ i, TSHolds (K := K) A i) (hB : ∀ j, TSHolds (K := K) B j) (a : ℕ) (ha_odd : Odd a) :
    Function.Bijective (tsLayerMap₂ (K := K) (A × B) a) ∧
    finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor (A × B) (shift K 2)) - 1) 1) = 0 :=
  gradedTS_prod_odd
    (fun i ↦ ⋀[K]^i (A ⊗[K] (Fin 2 → K))) (fun j ↦ ⋀[K]^j (B ⊗[K] (Fin 2 → K)))
    (fun n ↦ ⋀[K]^n ((A × B) ⊗[K] (Fin 2 → K)))
    (tsPAlg A) (tsPAlg_mem A) (tsPAlg B) (tsPAlg_mem B) (tsPAlg (A × B)) (tsPAlg_mem (A × B))
    (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inl K A B)))
    (tsPAlg_comm_rTensor (LinearMap.inl K A B))
    (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inr K A B)))
    (tsPAlg_comm_rTensor (LinearMap.inr K A B))
    a
    (fun i ↦ extMap i (1 + LinearMap.lTensor A (shift K 2)) - 1) (tsPAlg_gradedEnd_sub A)
    (extMap_lTensor_shift2_cube (K := K) (A := A))
    (fun j ↦ extMap j (1 + LinearMap.lTensor B (shift K 2)) - 1) (tsPAlg_gradedEnd_sub B)
    (extMap_lTensor_shift2_cube (K := K) (A := B))
    (extMap a (1 + LinearMap.lTensor (A × B) (shift K 2)) - 1) (tsPAlg_gradedEnd_sub (A × B) a)
    (tsProdExtEquiv (K := K) A B a) (tsProdExtEquiv_D (K := K) (A := A) (B := B) a)
    (tsProdExtEquiv_single_coe a)
    (truncSymProdEquiv (K := K) 3 A B a)
    (fun i ↦ (tsAlgHom A).toLinearMap.comp (TruncSym K 3 A i).subtype)
    (fun j ↦ (tsAlgHom B).toLinearMap.comp (TruncSym K 3 B j).subtype)
    ((tsAlgHom (A × B)).toLinearMap.comp (TruncSym K 3 (A × B) a).subtype)
    (fun _ u ↦ tsAlgHom_isHomog A u) (fun _ v ↦ tsAlgHom_isHomog B v)
    (fun i u v ↦ by
      change tsAlgHom (A × B) (truncSymProdEquiv (K := K) 3 A B a
        (LinearMap.single K _ i (u ⊗ₜ[K] v))).1 = _
      rw [truncSymProdEquiv_single, map_mul]
      exact congrArg₂ (· * ·) (tsAlgHom_natural (LinearMap.inl K A B) u.1).symm
        (tsAlgHom_natural (LinearMap.inr K A B) v.1).symm)
    hA hB ha_odd

private lemma tsHolds_prod {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (hA : ∀ i, TSHolds (K := K) A i) (hB : ∀ j, TSHolds (K := K) B j) (a : ℕ) :
    TSHolds (K := K) (A × B) a :=
  ⟨tsHolds_prod_even hA hB a, tsHolds_prod_odd hA hB a⟩

private lemma tsHolds_fin (w : ℕ) : ∀ a, TSHolds (K := K) (Fin w → K) a := by
  induction w with
  | zero => exact tsHolds_fin0
  | succ w ih =>
    intro a
    let eSucc : (Fin (w + 1) → K) ≃ₗ[K] ((Fin w → K) × (Fin 1 → K)) :=
      { toFun := fun v ↦ (fun i ↦ v i.castSucc, fun _ ↦ v (Fin.last w))
        invFun := fun ⟨u, t⟩ ↦ Fin.snoc u (t 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ by
          funext i; refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun ⟨u, t⟩ ↦ Prod.ext (funext fun j ↦ by simp)
          (funext fun j ↦ by fin_cases j; simp) }
    exact tsHolds_equiv eSucc a (tsHolds_prod ih tsHolds_fin1 a)

omit [CharP K 3] in
private lemma linearEquiv_ofBijective_natural {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] {f : U →ₗ[K] V} (hf : Function.Bijective f)
    {gU : Module.End K U} {gV : Module.End K V} (h : ∀ x, gV (f x) = f (gU x)) (x : U) :
    LinearEquiv.ofBijective f hf (gU x) = gV (LinearEquiv.ofBijective f hf x) :=
  (h x).symm

/-- **Core Formula `(TS)` at `p = 3` (General `A`, Equivariant)**:
for every finite-dimensional `K`-vector space `A`, every endomorphism `f : Module.End K A`, and
every degree `a : ℕ`:
- if `Even a`, `F_1(⋀^a(A ⊠ J_2^P)) ≃ₗ[K] T^a(A)` (`f`-equivariantly) and `F_2 = 0`;
- if `Odd a`, `F_2(⋀^a(A ⊠ J_2^P)) ≃ₗ[K] T^a(A)` (`f`-equivariantly) and `F_1 = 0`. -/
theorem bottomLayer_extMap_tensor_J2_char3 {A : Type*} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (f : Module.End K A) (a : ℕ)
    (hcomm : Commute (LinearMap.lTensor A (shift K 2)) (LinearMap.rTensor (Fin 2 → K) f)) :
    (Even a →
      (∃ e : TruncSym K 3 A a ≃ₗ[K]
          BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 1,
        ∀ x, e (truncSymMap 3 a f x) =
          bottomLayerMap (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1)
            (extMap a (LinearMap.rTensor (Fin 2 → K) f)) (commute_extMap_diff hcomm a) 1 (e x)) ∧
      finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 2) = 0) ∧
    (Odd a →
      (∃ e : TruncSym K 3 A a ≃ₗ[K]
          BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 2,
        ∀ x, e (truncSymMap 3 a f x) =
          bottomLayerMap (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1)
            (extMap a (LinearMap.rTensor (Fin 2 → K) f)) (commute_extMap_diff hcomm a) 2 (e x)) ∧
      finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 1) = 0) := by
  have hA : TSHolds (K := K) A a :=
    tsHolds_equiv (Module.finBasis K A).equivFun a (tsHolds_fin (finrank K A) a)
  constructor
  · intro hev
    exact ⟨⟨LinearEquiv.ofBijective (tsLayerMap₁ (K := K) A a) (hA.1 hev).1,
      linearEquiv_ofBijective_natural (hA.1 hev).1 (fun x ↦
        (blHom_eq_blMap (commute_extMap_diff hcomm a) _ 1 _).symm.trans
          (tsLayerMap₁_natural f a x))⟩, (hA.1 hev).2⟩
  · intro hodd
    exact ⟨⟨LinearEquiv.ofBijective (tsLayerMap₂ (K := K) A a) (hA.2 hodd).1,
      linearEquiv_ofBijective_natural (hA.2 hodd).1 (fun x ↦
        (blHom_eq_blMap (commute_extMap_diff hcomm a) _ 2 _).symm.trans
          (tsLayerMap₂_natural f a x))⟩, (hA.2 hodd).2⟩

/-- **`(TS)` Layer-Parity Transfer at `p = 3`**:
`P_T(w)` in degree `a` implies `HasLayerParity 3` on `⋀^a(J_w ⊠ J_2^P)`. -/
theorem hasLayerParity_extMap_tensor_J2_char3 (w a : ℕ)
    (hPT : HasParity 3 (truncSymMap 3 a (jordanBlock K w))
      ((a * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity 3
      (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
      (extMap a (LinearMap.rTensor (Fin 2 → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w 2) a)
      ((a : ZMod 2) * ((w + 2 : ℕ) : ZMod 2) + 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hTS := bottomLayer_extMap_tensor_J2_char3 (K := K) (jordanBlock K w) a
    (commute_tensor_jordanBlock w 2)
  intro c' hc1 hcp d hd hne
  have hc2 : c' = 1 ∨ c' = 2 := by omega
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
  rcases Nat.even_or_odd a with ha_ev | ha_odd
  · obtain ⟨⟨e, he⟩, hF2⟩ := hTS.1 ha_ev
    rcases hc2 with rfl | rfl
    · rw [← blockCount_conj' _ _ e he d] at hne
      have hpar := hPT d hd hne
      rw [hpar]
      have ha_z : (a : ZMod 2) = 0 := by
        obtain ⟨t, rfl⟩ := ha_ev
        rw [Nat.cast_add]; generalize (t : ZMod 2) = z; fin_cases z <;> rfl
      rw [Nat.cast_add, Nat.cast_mul, ha_z, zero_mul, zero_add, Nat.cast_one]
      rw [zero_mul, zero_add, add_assoc, h11, add_zero]
    · have _ : Subsingleton (BottomLayer
          (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 2) :=
        Module.finrank_zero_iff.mp hF2
      exact absurd (blockCount_of_subsingleton _ d) hne
  · obtain ⟨⟨e, he⟩, hF1⟩ := hTS.2 ha_odd
    rcases hc2 with rfl | rfl
    · have _ : Subsingleton (BottomLayer
          (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 1) :=
        Module.finrank_zero_iff.mp hF1
      exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [← blockCount_conj' _ _ e he d] at hne
      have hpar := hPT d hd hne
      rw [hpar]
      by_cases hw0 : w = 0
      · subst hw0
        have ha1 : 1 ≤ a := by obtain ⟨t, rfl⟩ := ha_odd; omega
        have _ : Subsingleton (TruncSym K 3 (Fin 0 → K) a) :=
          subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
        exact absurd (blockCount_of_subsingleton _ d) hne
      · have ha_z : (a : ZMod 2) = 1 := by
          obtain ⟨t, rfl⟩ := ha_odd
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2z, zero_mul, zero_add, Nat.cast_one]
        rw [Nat.cast_add, Nat.cast_mul, ha_z, one_mul, Nat.cast_sub (by omega : 1 ≤ w),
          Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, h2z, add_zero, sub_eq_add_neg, hneg]
        generalize (w : ZMod 2) = z; fin_cases z <;> rfl

end TSChar3

/-! ### 3. Core Formula `(TT)` at `p = 3` via `Ver3Alg` -/

section TTChar3

variable {K : Type*} [Field K] [CharP K 3]

/-- Pair-degree index `(b₁, b₂)` with `b₁ + 3 * b₂ = b` for the char-3 `(TT)` decomposition
`T^b(J_w ⊠ J_2^P) ↦ ⨁_{b₁ + 3b₂ = b} Λ^{b₁}(J_w) ⊗ Λ^{b₂}(J_w)`.
Notice `b₁ + b₂ ≡ b (mod 2)` automatically, so even `b` lies purely in `F_1` and odd `b` lies
purely in `F_2`. -/
abbrev TTIdx (b : ℕ) : Type :=
  { q : Fin (b + 1) × Fin (b + 1) // q.1.1 + 3 * q.2.1 = b }

/-- Direct-sum model `⨁_{b₁ + 3b₂ = b} Λ^{b₁}(K^w) ⊗ Λ^{b₂}(K^w)` for the active `Ver_3` layer
of `T^b(J_w ⊠ J_2^P)`. -/
abbrev TTSpace (K : Type*) [Field K] (w b : ℕ) : Type _ :=
  ∀ q : TTIdx b, (⋀[K]^q.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^q.1.2.1 (Fin w → K))

private noncomputable def ttPAlg (w : ℕ) :
    TruncAlg K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) →ₐ[K]
      TruncAlg K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) :=
  TruncAlg.map (p := 3) (1 + LinearMap.lTensor (Fin w → K) (shift K 2))

omit [CharP K 3] in
private lemma ttPAlg_mem (w n : ℕ)
    (x : TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) n) :
    ttPAlg (K := K) w x.1 ∈ TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) n :=
  TruncSym.map_mem _ x.2

omit [CharP K 3] in
private lemma ttPAlg_gradedEnd_sub (w n : ℕ)
    (x : TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) n) :
    (gradedEnd (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w) (ttPAlg_mem w) n - 1) x =
      (truncSymMap 3 n (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) x := by
  apply Subtype.ext; rfl

omit [CharP K 3] in
private lemma ttPAlg_comm_rTensor {w₁ w₂ : ℕ} (g : (Fin w₁ → K) →ₗ[K] (Fin w₂ → K))
    (x : TruncAlg K 3 ((Fin w₁ → K) ⊗[K] (Fin 2 → K))) :
    TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) (ttPAlg w₁ x) =
      ttPAlg w₂ (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) x) := by
  simp only [ttPAlg, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
  congr 2
  apply TensorProduct.ext'; intro v u
  simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

private lemma truncSymMap_lTensor_shift2_cube (w n : ℕ) :
    (truncSymMap (K := K) 3 n (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) ^ 3 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine truncSymMap_one_add_sub_one_pow_prime 3 ?_ n
  have hsh3 : (shift K 2) ^ 3 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, shift_pow_self, zero_mul]
  apply TensorProduct.ext'; intro v u
  have hpow : ∀ k (z : (Fin w → K) ⊗[K] (Fin 2 → K)),
      ((LinearMap.lTensor (Fin w → K) (shift K 2)) ^ k) z =
        LinearMap.lTensor (Fin w → K) ((shift K 2) ^ k) z := fun k ↦ by
    induction k with
    | zero => intro z; simp [Module.End.one_eq_id]
    | succ k ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_eq_comp,
        LinearMap.lTensor_comp, LinearMap.comp_apply]
  change ((LinearMap.lTensor (Fin w → K) (shift K 2)) ^ 3) (v ⊗ₜ[K] u) = 0
  rw [hpow, hsh3, LinearMap.lTensor_zero, LinearMap.zero_apply]

private noncomputable def ttT0 (w : ℕ) (v : Fin w → K) :
    TruncAlg K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) :=
  TruncAlg.ι K 3 _ (v ⊗ₜ[K] Pi.single 0 1)

private noncomputable def ttT1 (w : ℕ) (v : Fin w → K) :
    TruncAlg K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) :=
  TruncAlg.ι K 3 _ (v ⊗ₜ[K] Pi.single 1 1)

omit [CharP K 3] in
private lemma ttT0_zero (w : ℕ) : ttT0 (K := K) w 0 = 0 := by
  simp [ttT0]

omit [CharP K 3] in
private lemma ttT1_zero (w : ℕ) : ttT1 (K := K) w 0 = 0 := by
  simp [ttT1]

omit [CharP K 3] in
private lemma ttT0_add (w : ℕ) (u v : Fin w → K) :
    ttT0 (K := K) w (u + v) = ttT0 w u + ttT0 w v := by
  simp [ttT0, TensorProduct.add_tmul]

omit [CharP K 3] in
private lemma ttT1_add (w : ℕ) (u v : Fin w → K) :
    ttT1 (K := K) w (u + v) = ttT1 w u + ttT1 w v := by
  simp [ttT1, TensorProduct.add_tmul]

omit [CharP K 3] in
private lemma ttT0_smul (w : ℕ) (r : K) (v : Fin w → K) :
    ttT0 (K := K) w (r • v) = r • ttT0 w v := by
  rw [ttT0, ttT0, ← TensorProduct.smul_tmul', map_smul]

omit [CharP K 3] in
private lemma ttT1_smul (w : ℕ) (r : K) (v : Fin w → K) :
    ttT1 (K := K) w (r • v) = r • ttT1 w v := by
  rw [ttT1, ttT1, ← TensorProduct.smul_tmul', map_smul]

omit [CharP K 3] in
private lemma ttT0_cube (w : ℕ) (v : Fin w → K) : ttT0 (K := K) w v ^ 3 = 0 :=
  TruncAlg.ι_pow_p K 3 _ _

omit [CharP K 3] in
private lemma ttPAlg_ttT0 (w : ℕ) (v : Fin w → K) : ttPAlg (K := K) w (ttT0 w v) = ttT0 w v := by
  have hsh0 : shift K 2 (Pi.single 0 (1 : K)) = 0 := by
    funext i; fin_cases i <;> simp [shift]
  simp [ttPAlg, ttT0, TruncAlg.map_ι, LinearMap.lTensor_tmul, hsh0]

omit [CharP K 3] in
private lemma ttPAlg_ttT1 (w : ℕ) (v : Fin w → K) :
    ttPAlg (K := K) w (ttT1 w v) = ttT1 w v + ttT0 w v := by
  have hsh1 : shift K 2 (Pi.single 1 (1 : K)) = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [shift]
  simp [ttPAlg, ttT0, ttT1, TruncAlg.map_ι, LinearMap.lTensor_tmul, hsh1]

omit [CharP K 3] in
private lemma ttPAlg_sub_one_ttT0 (w : ℕ) (v : Fin w → K) :
    ((ttPAlg (K := K) w).toLinearMap - 1) (ttT0 w v) = 0 := by
  simp [ttPAlg_ttT0]

omit [CharP K 3] in
private lemma ttPAlg_sub_one_ttT1 (w : ℕ) (v : Fin w → K) :
    ((ttPAlg (K := K) w).toLinearMap - 1) (ttT1 w v) = ttT0 w v := by
  simp [ttPAlg_ttT1]

omit [CharP K 3] in
private lemma ttPAlg_sub_one_cubeElem (w : ℕ) (v : Fin w → K) :
    ((ttPAlg (K := K) w).toLinearMap - 1) (ttT0 w v ^ 2 * ttT1 w v) = 0 := by
  change ttPAlg w (ttT0 w v ^ 2 * ttT1 w v) - ttT0 w v ^ 2 * ttT1 w v = 0
  rw [map_mul, map_pow, ttPAlg_ttT0, ttPAlg_ttT1]
  have h3 : ttT0 w v ^ 3 = 0 := ttT0_cube w v
  calc ttT0 w v ^ 2 * (ttT1 w v + ttT0 w v) - ttT0 w v ^ 2 * ttT1 w v = ttT0 w v ^ 3 := by ring
    _ = 0 := h3

private lemma three_eq_zero_truncAlg (w : ℕ) :
    (3 : TruncAlg K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) = 0 := by
  have h0 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  rw [← map_ofNat (algebraMap K (TruncAlg K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)))) 3, h0, map_zero]

private lemma ttPAlg_sub_one_cubeLift (w : ℕ) (v : Fin w → K) :
    ((ttPAlg (K := K) w).toLinearMap - 1) ((2 : K) • (ttT0 w v * ttT1 w v ^ 2)) =
      ttT0 w v ^ 2 * ttT1 w v := by
  change ttPAlg w ((2 : K) • (ttT0 w v * ttT1 w v ^ 2)) -
      (2 : K) • (ttT0 w v * ttT1 w v ^ 2) = ttT0 w v ^ 2 * ttT1 w v
  rw [map_smul, map_mul, map_pow, ttPAlg_ttT0, ttPAlg_ttT1, Algebra.smul_def, map_ofNat]
  have h3t : ttT0 w v ^ 3 = 0 := ttT0_cube w v
  have h3k := three_eq_zero_truncAlg (K := K) w
  calc (2 : TruncAlg K 3 _) * (ttT0 w v * (ttT1 w v + ttT0 w v) ^ 2) -
        (2 : TruncAlg K 3 _) * (ttT0 w v * ttT1 w v ^ 2)
      = ttT0 w v ^ 2 * ttT1 w v + 3 * (ttT0 w v ^ 2 * ttT1 w v) + 2 * ttT0 w v ^ 3 := by ring
    _ = ttT0 w v ^ 2 * ttT1 w v := by rw [h3k, h3t]; ring

private lemma ttCube_add_mem_range_sq (w : ℕ) (u v : Fin w → K) :
    ttT0 (K := K) w (u + v) ^ 2 * ttT1 w (u + v) -
      (ttT0 w u ^ 2 * ttT1 w u + ttT0 w v ^ 2 * ttT1 w v) ∈
      LinearMap.range (((ttPAlg (K := K) w).toLinearMap - 1) ^ 2) := by
  let a := ttT0 (K := K) w u
  let b := ttT1 (K := K) w u
  let c := ttT0 (K := K) w v
  let d := ttT1 (K := K) w v
  let P := ttPAlg (K := K) w
  let D : Module.End K (TruncAlg K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) := P.toLinearMap - 1
  have hPa : P a = a := ttPAlg_ttT0 w u
  have hPb : P b = b + a := ttPAlg_ttT1 w u
  have hPc : P c = c := ttPAlg_ttT0 w v
  have hPd : P d = d + c := ttPAlg_ttT1 w v
  have h3 := three_eq_zero_truncAlg (K := K) w
  have hstep : ∀ (x y z t : TruncAlg K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))),
      P x = x → P y = y + x → P z = z → P t = t + z →
      (D ^ 2) (y ^ 2 * t) = x * y * z + 2 * x ^ 2 * t := by
    intro x y z t hPx hPy hPz hPt
    have hD1 : D (y ^ 2 * t) = (y + x) ^ 2 * (t + z) - y ^ 2 * t := by
      change P (y ^ 2 * t) - y ^ 2 * t = _
      rw [map_mul, map_pow, hPy, hPt]
    have hD2 : (D ^ 2) (y ^ 2 * t) =
        P ((y + x) ^ 2 * (t + z) - y ^ 2 * t) - ((y + x) ^ 2 * (t + z) - y ^ 2 * t) := by
      rw [pow_two, Module.End.mul_apply, hD1]; rfl
    rw [hD2, map_sub, map_mul, map_pow, map_add, map_add, map_mul, map_pow, hPx, hPy, hPz, hPt]
    calc (y + x + x) ^ 2 * (t + z + z) - (y + x) ^ 2 * (t + z) -
          ((y + x) ^ 2 * (t + z) - y ^ 2 * t)
        = x * y * z + 2 * x ^ 2 * t + 3 * (x * y * z + 2 * x ^ 2 * z) := by ring
      _ = x * y * z + 2 * x ^ 2 * t := by rw [h3]; ring
  refine ⟨(2 : K) • (b ^ 2 * d + d ^ 2 * b), ?_⟩
  change (D ^ 2) ((2 : K) • (b ^ 2 * d + d ^ 2 * b)) = _
  rw [map_smul, map_add, hstep a b c d hPa hPb hPc hPd, hstep c d a b hPc hPd hPa hPb,
    Algebra.smul_def, map_ofNat, ttT0_add, ttT1_add]
  change (2 : TruncAlg K 3 _) * (a * b * c + 2 * a ^ 2 * d + (c * d * a + 2 * c ^ 2 * b)) =
    (a + c) ^ 2 * (b + d) - (a ^ 2 * b + c ^ 2 * d)
  calc (2 : TruncAlg K 3 _) * (a * b * c + 2 * a ^ 2 * d + (c * d * a + 2 * c ^ 2 * b))
      = (a + c) ^ 2 * (b + d) - (a ^ 2 * b + c ^ 2 * d) +
        3 * (a ^ 2 * d + c ^ 2 * b) := by ring
    _ = (a + c) ^ 2 * (b + d) - (a ^ 2 * b + c ^ 2 * d) := by rw [h3]; ring

private noncomputable def ttGen1Elem (w : ℕ) (v : Fin w → K) : Ver3Alg K (ttPAlg (K := K) w) :=
  ⟨0, Submodule.Quotient.mk ⟨ttT0 w v,
    mem_layerNum_of_pow (ttPAlg_sub_one_ttT0 w v)
      (by rw [pow_one]; exact ttPAlg_sub_one_ttT1 w v)⟩⟩

private noncomputable def ttGen3Elem (w : ℕ) (v : Fin w → K) : Ver3Alg K (ttPAlg (K := K) w) :=
  ⟨0, Submodule.Quotient.mk ⟨ttT0 w v ^ 2 * ttT1 w v,
    mem_layerNum_of_pow (ttPAlg_sub_one_cubeElem w v)
      (by rw [pow_one]; exact ttPAlg_sub_one_cubeLift w v)⟩⟩

private lemma ttGen1Elem_add (w : ℕ) (u v : Fin w → K) :
    ttGen1Elem (K := K) w (u + v) = ttGen1Elem w u + ttGen1Elem w v := by
  refine Ver3Alg.ext (by simp [ttGen1Elem]) ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_add]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (ttT0_add w u v))

private lemma ttGen1Elem_smul (w : ℕ) (r : K) (v : Fin w → K) :
    ttGen1Elem (K := K) w (r • v) = r • ttGen1Elem w v := by
  refine Ver3Alg.ext (by simp [ttGen1Elem]) ?_
  change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (ttT0_smul w r v))

private lemma ttGen1Elem_zero (w : ℕ) : ttGen1Elem (K := K) w 0 = 0 := by
  refine Ver3Alg.ext rfl ?_
  change Submodule.Quotient.mk _ = 0
  rw [show (⟨ttT0 w 0, _⟩ : layerNum ((ttPAlg (K := K) w).toLinearMap - 1) 2) = 0 from
    Subtype.ext (ttT0_zero w), Submodule.Quotient.mk_zero]

private lemma ttGen3Elem_zero (w : ℕ) : ttGen3Elem (K := K) w 0 = 0 := by
  refine Ver3Alg.ext rfl ?_
  change Submodule.Quotient.mk _ = 0
  have h0 : ttT0 (K := K) w 0 ^ 2 * ttT1 w 0 = 0 := by rw [ttT0_zero]; ring
  rw [show (⟨ttT0 w 0 ^ 2 * ttT1 w 0, _⟩ : layerNum ((ttPAlg (K := K) w).toLinearMap - 1) 2) = 0
    from Subtype.ext h0, Submodule.Quotient.mk_zero]

private lemma ttGen3Elem_add (w : ℕ) (u v : Fin w → K) :
    ttGen3Elem (K := K) w (u + v) = ttGen3Elem w u + ttGen3Elem w v := by
  refine Ver3Alg.ext (by simp [ttGen3Elem]) ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_add]
  apply sub_eq_zero.mp
  rw [← Submodule.Quotient.mk_sub]
  exact mkQ_eq_zero_of_mem_range_pow (ttCube_add_mem_range_sq w u v)

private lemma ttGen3Elem_smul (w : ℕ) (r : K) (v : Fin w → K) :
    ttGen3Elem (K := K) w (r • v) = (r ^ 3) • ttGen3Elem w v := by
  refine Ver3Alg.ext (by simp [ttGen3Elem]) ?_
  change Submodule.Quotient.mk _ = (r ^ 3) • Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change ttT0 w (r • v) ^ 2 * ttT1 w (r • v) = (r ^ 3) • (ttT0 w v ^ 2 * ttT1 w v)
  rw [ttT0_smul, ttT1_smul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_pow]
  ring

private lemma ttGen3Elem_sum {ι : Type*} (w : ℕ) (s : Finset ι) (f : ι → (Fin w → K)) :
    ttGen3Elem (K := K) w (∑ i ∈ s, f i) = ∑ i ∈ s, ttGen3Elem w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ttGen3Elem_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ttGen3Elem_add, ih]

private noncomputable def ttGenMap (w : ℕ) :
    ((Fin w → K) × (Fin w → K)) →ₗ[K] Ver3Alg K (ttPAlg (K := K) w) where
  toFun p := ttGen1Elem w p.1 + ∑ i : Fin w, p.2 i • ttGen3Elem w (Pi.single i 1)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      ttGen1Elem_add]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_add, Finset.smul_sum, smul_smul, ttGen1Elem_smul]

private noncomputable def ttAlgHom (w : ℕ) :
    ExteriorAlgebra K ((Fin w → K) × (Fin w → K)) →ₐ[K] Ver3Alg K (ttPAlg (K := K) w) :=
  ExteriorAlgebra.lift K ⟨ttGenMap w, fun p ↦ by
    have heven : (ttGenMap (K := K) w p).even = 0 := by
      change (ttGen1Elem w p.1 + ∑ i : Fin w, p.2 i • ttGen3Elem w (Pi.single i 1)).even = 0
      simp only [Ver3Alg.add_even, ttGen1Elem, zero_add]
      have hsum : ∀ (s : Finset (Fin w)),
          (∑ i ∈ s, p.2 i • ttGen3Elem (K := K) w (Pi.single i 1)).even = 0 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Ver3Alg.add_even, Ver3Alg.smul_even, ih, add_zero]
          simp [ttGen3Elem]
      exact hsum Finset.univ
    have heq : ttGenMap (K := K) w p = ⟨0, (ttGenMap (K := K) w p).odd⟩ :=
      Ver3Alg.ext heven rfl
    rw [heq]
    exact Ver3Alg.odd_sq_zero (ttPAlg w) _⟩

private lemma ttAlgHom_ι (w : ℕ) (p : (Fin w → K) × (Fin w → K)) :
    ttAlgHom (K := K) w (ExteriorAlgebra.ι K p) = ttGenMap w p := by
  dsimp only [ttAlgHom]; rw [ExteriorAlgebra.lift_ι_apply]

private lemma ttAlgHom_natural {w₁ w₂ : ℕ} (g : (Fin w₁ → K) →ₗ[K] (Fin w₂ → K))
    (hg : ∀ i j, (g (Pi.single i 1) j) ^ 3 = g (Pi.single i 1) j)
    (z : ExteriorAlgebra K ((Fin w₁ → K) × (Fin w₁ → K))) :
    Ver3Alg.map (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g)) (ttPAlg_comm_rTensor g)
        (ttAlgHom w₁ z) =
      ttAlgHom w₂ (ExteriorAlgebra.map (LinearMap.prodMap g g) z) := by
  let φ := TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g)
  have h1 : ∀ u : Fin w₁ → K,
      Ver3Alg.map φ (ttPAlg_comm_rTensor g) (ttGen1Elem w₁ u) = ttGen1Elem w₂ (g u) := fun u ↦ by
    refine Ver3Alg.ext (by change bottomLayerHom _ _ _ _ 1 0 = 0; exact map_zero _) ?_
    change bottomLayerHom _ _ φ.toLinearMap _ 2 (Submodule.Quotient.mk _) =
      Submodule.Quotient.mk _
    rw [bottomLayerHom_mkQ]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) (ttT0 w₁ u) = ttT0 w₂ (g u)
    simp [ttT0, TruncAlg.map_ι, LinearMap.rTensor_tmul]
  have h3 : ∀ u : Fin w₁ → K,
      Ver3Alg.map φ (ttPAlg_comm_rTensor g) (ttGen3Elem w₁ u) = ttGen3Elem w₂ (g u) := fun u ↦ by
    refine Ver3Alg.ext (by change bottomLayerHom _ _ _ _ 1 0 = 0; exact map_zero _) ?_
    change bottomLayerHom _ _ φ.toLinearMap _ 2 (Submodule.Quotient.mk _) =
      Submodule.Quotient.mk _
    rw [bottomLayerHom_mkQ]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g)
        (ttT0 w₁ u ^ 2 * ttT1 w₁ u) = ttT0 w₂ (g u) ^ 2 * ttT1 w₂ (g u)
    simp [ttT0, ttT1, map_mul, map_pow, TruncAlg.map_ι, LinearMap.rTensor_tmul]
  change ((Ver3Alg.map φ (ttPAlg_comm_rTensor g)).comp (ttAlgHom w₁)) z =
    ((ttAlgHom w₂).comp (ExteriorAlgebra.map (LinearMap.prodMap g g))) z
  congr 1
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext; rintro ⟨u, v⟩
  simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    ExteriorAlgebra.map_apply_ι, ttAlgHom_ι, LinearMap.prodMap_apply]
  change Ver3Alg.map φ (ttPAlg_comm_rTensor g)
      (ttGen1Elem w₁ u + ∑ i : Fin w₁, v i • ttGen3Elem w₁ (Pi.single i 1)) =
    ttGen1Elem w₂ (g u) + ∑ j : Fin w₂, g v j • ttGen3Elem w₂ (Pi.single j 1)
  rw [map_add, h1 u, map_sum]
  congr 1
  have hv : v = ∑ i : Fin w₁, v i • Pi.single i (1 : K) := by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne (Ne.symm hki)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hgv : ∀ j : Fin w₂, g v j = ∑ i : Fin w₁, v i * g (Pi.single i 1) j := fun j ↦ by
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hstep : ∀ i : Fin w₁,
      Ver3Alg.map φ (ttPAlg_comm_rTensor g) (v i • ttGen3Elem w₁ (Pi.single i 1)) =
        ∑ j : Fin w₂, (v i * g (Pi.single i 1) j) • ttGen3Elem w₂ (Pi.single j 1) := fun i ↦ by
    rw [map_smul, h3]
    have hge : g (Pi.single i 1) = ∑ j : Fin w₂, g (Pi.single i 1) j • Pi.single j (1 : K) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [hge]
    rw [ttGen3Elem_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ttGen3Elem_smul, hg i j, smul_smul]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hgv j, Finset.sum_smul]

omit [CharP K 3] in
private lemma ttT0_sq_mul_ttT1_mem (w : ℕ) (v : Fin w → K) :
    ttT0 (K := K) w v ^ 2 * ttT1 w v ∈ TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 3 := by
  rw [pow_two]
  have h0 : ttT0 (K := K) w v ∈ TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 1 :=
    TruncSym.ι_mem (p := 3) _
  have h1 : ttT1 (K := K) w v ∈ TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 1 :=
    TruncSym.ι_mem (p := 3) _
  exact TruncSym.mul_mem (TruncSym.mul_mem h0 h0) h1

omit [CharP K 3] in
private lemma ttT0_mul_ttT1_sq_mem (w : ℕ) (v : Fin w → K) :
    (2 : K) • (ttT0 (K := K) w v * ttT1 w v ^ 2) ∈
      TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 3 := by
  rw [pow_two]
  have h0 : ttT0 (K := K) w v ∈ TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 1 :=
    TruncSym.ι_mem (p := 3) _
  have h1 : ttT1 (K := K) w v ∈ TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 1 :=
    TruncSym.ι_mem (p := 3) _
  exact Submodule.smul_mem _ _ (TruncSym.mul_mem h0 (TruncSym.mul_mem h1 h1))

private lemma ttGen1Elem_isHomog (w : ℕ) (u : Fin w → K) :
    IsHomogVer3 (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w) (ttPAlg_mem w) 1 false
      (ttGen1Elem w u) := by
  let x : TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 1 :=
    ⟨ttT0 w u, TruncSym.ι_mem (p := 3) _⟩
  let x' : TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 1 :=
    ⟨ttT1 w u, TruncSym.ι_mem (p := 3) _⟩
  have hx : (gradedEnd (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) 1 - 1) x = 0 :=
    Subtype.ext (ttPAlg_sub_one_ttT0 w u)
  have hx' : (gradedEnd (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) 1 - 1) x' = x :=
    Subtype.ext (ttPAlg_sub_one_ttT1 w u)
  refine ⟨Submodule.Quotient.mk ⟨x, mem_layerNum_of_pow hx (by rw [pow_one]; exact hx')⟩, ?_⟩
  refine Ver3Alg.ext rfl ?_
  dsimp only [ttGen1Elem, gradedSubBL]
  rw [bottomLayerHom_mkQ]; rfl

private lemma ttGen3Elem_isHomog (w : ℕ) (v : Fin w → K) :
    IsHomogVer3 (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w) (ttPAlg_mem w) 3 false
      (ttGen3Elem w v) := by
  let x : TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 3 :=
    ⟨ttT0 w v ^ 2 * ttT1 w v, ttT0_sq_mul_ttT1_mem w v⟩
  let x' : TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 3 :=
    ⟨(2 : K) • (ttT0 w v * ttT1 w v ^ 2), ttT0_mul_ttT1_sq_mem w v⟩
  have hx : (gradedEnd (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) 3 - 1) x = 0 :=
    Subtype.ext (ttPAlg_sub_one_cubeElem w v)
  have hx' : (gradedEnd (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) 3 - 1) x' = x :=
    Subtype.ext (ttPAlg_sub_one_cubeLift w v)
  refine ⟨Submodule.Quotient.mk ⟨x, mem_layerNum_of_pow hx (by rw [pow_one]; exact hx')⟩, ?_⟩
  refine Ver3Alg.ext rfl ?_
  dsimp only [ttGen3Elem, gradedSubBL]
  rw [bottomLayerHom_mkQ]; rfl

private lemma ttAlgHom_inl_isHomog_aux (w : ℕ) :
    ∀ (b₁ : ℕ) (z : ExteriorAlgebra K (Fin w → K)), z ∈ ⋀[K]^b₁ (Fin w → K) →
      IsHomogVer3 (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w) (ttPAlg_mem w) b₁
        (decide (Even b₁))
        (ttAlgHom w (ExteriorAlgebra.map (LinearMap.inl K (Fin w → K) (Fin w → K)) z)) := by
  intro b₁
  induction b₁ with
  | zero =>
    intro z hz
    rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.one_eq_span,
      Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    simp only [decide_true, map_smul, map_one, Even.zero]
    exact isHomogVer3_smul _ _ _ _ _ c (isHomogVer3_one _ _ _)
  | succ n ih =>
    intro z hz
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rcases ha with ⟨u, rfl⟩
      have h1 : IsHomogVer3 (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) 1 false
          (ttAlgHom w (ExteriorAlgebra.map (LinearMap.inl K _ _) (ExteriorAlgebra.ι K u))) := by
        rw [ExteriorAlgebra.map_apply_ι, ttAlgHom_ι]
        change IsHomogVer3 (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w)
          (ttPAlg_mem w) 1 false
          (ttGen1Elem w u + ∑ i : Fin w, (0 : K) • ttGen3Elem w (Pi.single i 1))
        simp only [zero_smul, Finset.sum_const_zero, add_zero]
        exact ttGen1Elem_isHomog w u
      have h2 := ih b hb
      have hmul := isHomogVer3_mul _ _ _ h1 h2
      rw [map_mul, map_mul]
      have hdeg : 1 + n = n + 1 := by omega
      have hpar : (false == decide (Even n)) = decide (Even (n + 1)) := by
        rcases Nat.even_or_odd n with hn | hn
        · have hno : ¬ Even (n + 1) := by obtain ⟨k, rfl⟩ := hn; intro ⟨r, hr⟩; omega
          simp [hn, hno]
        · have hne : ¬ Even n := by obtain ⟨k, rfl⟩ := hn; intro ⟨r, hr⟩; omega
          have he : Even (n + 1) := by obtain ⟨k, rfl⟩ := hn; exact ⟨k + 1, by omega⟩
          simp [hne, he]
      rw [← hpar, ← hdeg]
      exact hmul
    · intro a b ha hb
      rw [map_add, map_add]
      exact isHomogVer3_add _ _ _ _ _ ha hb

private lemma ttAlgHom_inr_isHomog_aux (w : ℕ) :
    ∀ (b₂ : ℕ) (z : ExteriorAlgebra K (Fin w → K)), z ∈ ⋀[K]^b₂ (Fin w → K) →
      IsHomogVer3 (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w) (ttPAlg_mem w) (3 * b₂)
        (decide (Even b₂))
        (ttAlgHom w (ExteriorAlgebra.map (LinearMap.inr K (Fin w → K) (Fin w → K)) z)) := by
  intro b₂
  induction b₂ with
  | zero =>
    intro z hz
    rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.one_eq_span,
      Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    simp only [mul_zero, decide_true, map_smul, map_one, Even.zero]
    exact isHomogVer3_smul _ _ _ _ _ c (isHomogVer3_one _ _ _)
  | succ n ih =>
    intro z hz
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rcases ha with ⟨v, rfl⟩
      have h1 : IsHomogVer3 (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) 3 false
          (ttAlgHom w (ExteriorAlgebra.map (LinearMap.inr K _ _) (ExteriorAlgebra.ι K v))) := by
        rw [ExteriorAlgebra.map_apply_ι, ttAlgHom_ι]
        change IsHomogVer3 (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w)
          (ttPAlg_mem w) 3 false
          (ttGen1Elem w 0 + ∑ i : Fin w, v i • ttGen3Elem w (Pi.single i 1))
        rw [ttGen1Elem_zero w, zero_add]
        have hsum : ∀ s : Finset (Fin w), IsHomogVer3 (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) 3
            false (∑ i ∈ s, v i • ttGen3Elem w (Pi.single i 1)) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => exact isHomogVer3_zero _ _ _ _ _
          | insert i s hi ihs =>
            rw [Finset.sum_insert hi]
            exact isHomogVer3_add _ _ _ _ _
              (isHomogVer3_smul _ _ _ _ _ _ (ttGen3Elem_isHomog w _)) ihs
        exact hsum Finset.univ
      have h2 := ih b hb
      have hmul := isHomogVer3_mul _ _ _ h1 h2
      rw [map_mul, map_mul]
      have hdeg : 3 + 3 * n = 3 * (n + 1) := by omega
      have hpar : (false == decide (Even n)) = decide (Even (n + 1)) := by
        rcases Nat.even_or_odd n with hn | hn
        · have hno : ¬ Even (n + 1) := by obtain ⟨k, rfl⟩ := hn; intro ⟨r, hr⟩; omega
          simp [hn, hno]
        · have hne : ¬ Even n := by obtain ⟨k, rfl⟩ := hn; intro ⟨r, hr⟩; omega
          have he : Even (n + 1) := by obtain ⟨k, rfl⟩ := hn; exact ⟨k + 1, by omega⟩
          simp [hne, he]
      rw [← hpar, ← hdeg]
      exact hmul
    · intro a b ha hb
      rw [map_add, map_add]
      exact isHomogVer3_add _ _ _ _ _ ha hb

private noncomputable def ttPairMap (w b₁ b₂ : ℕ) :
    ((⋀[K]^b₁ (Fin w → K)) ⊗[K] (⋀[K]^b₂ (Fin w → K))) →ₗ[K] Ver3Alg K (ttPAlg (K := K) w) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun x y ↦ ttAlgHom w
      (ExteriorAlgebra.map (LinearMap.inl K (Fin w → K) (Fin w → K)) x.1 *
        ExteriorAlgebra.map (LinearMap.inr K (Fin w → K) (Fin w → K)) y.1))
    (fun x₁ x₂ y ↦ by simp [map_add, add_mul])
    (fun r x y ↦ by simp [map_smul])
    (fun x y₁ y₂ ↦ by simp [map_add, mul_add])
    (fun r x y ↦ by simp [map_smul]))

private lemma ttPairMap_tmul (w b₁ b₂ : ℕ)
    (x : ⋀[K]^b₁ (Fin w → K)) (y : ⋀[K]^b₂ (Fin w → K)) :
    ttPairMap (K := K) w b₁ b₂ (x ⊗ₜ[K] y) =
      ttAlgHom w (ExteriorAlgebra.map (LinearMap.inl K (Fin w → K) (Fin w → K)) x.1 *
        ExteriorAlgebra.map (LinearMap.inr K (Fin w → K) (Fin w → K)) y.1) := rfl

private lemma ttPairMap_isHomog (w b₁ b₂ b : ℕ) (hsum : b₁ + 3 * b₂ = b)
    (z : (⋀[K]^b₁ (Fin w → K)) ⊗[K] (⋀[K]^b₂ (Fin w → K))) :
    IsHomogVer3 (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w) (ttPAlg_mem w) b
      (decide (Even b)) (ttPairMap w b₁ b₂ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [ttPairMap_tmul, map_mul]
    have hmul := isHomogVer3_mul _ _ _
      (ttAlgHom_inl_isHomog_aux w b₁ x.1 x.2) (ttAlgHom_inr_isHomog_aux w b₂ y.1 y.2)
    have hpar : (decide (Even b₁) == decide (Even b₂)) = decide (Even b) := by
      rcases Nat.even_or_odd b₁ with h1 | h1 <;> rcases Nat.even_or_odd b₂ with h2 | h2
      · have hb : Even b := by
          obtain ⟨k, rfl⟩ := h1; obtain ⟨m, rfl⟩ := h2; exact ⟨k + 3 * m, by omega⟩
        simp [h1, h2, hb]
      · have h2n : ¬ Even b₂ := by obtain ⟨m, rfl⟩ := h2; intro ⟨r, hr⟩; omega
        have hbn : ¬ Even b := by
          obtain ⟨k, rfl⟩ := h1; obtain ⟨m, rfl⟩ := h2; intro ⟨r, hr⟩; omega
        simp [h1, h2n, hbn]
      · have h1n : ¬ Even b₁ := by obtain ⟨k, rfl⟩ := h1; intro ⟨r, hr⟩; omega
        have hbn : ¬ Even b := by
          obtain ⟨k, rfl⟩ := h1; obtain ⟨m, rfl⟩ := h2; intro ⟨r, hr⟩; omega
        simp [h1n, h2, hbn]
      · have h1n : ¬ Even b₁ := by obtain ⟨k, rfl⟩ := h1; intro ⟨r, hr⟩; omega
        have h2n : ¬ Even b₂ := by obtain ⟨m, rfl⟩ := h2; intro ⟨r, hr⟩; omega
        have hb : Even b := by
          obtain ⟨k, rfl⟩ := h1; obtain ⟨m, rfl⟩ := h2; exact ⟨k + 3 * m + 2, by omega⟩
        simp [h1n, h2n, hb]
    rw [← hpar, ← hsum]
    exact hmul
  | add z₁ z₂ h₁ h₂ => rw [map_add]; exact isHomogVer3_add _ _ _ _ _ h₁ h₂

private lemma ttPairMap_natural {w₁ w₂ : ℕ} (g : (Fin w₁ → K) →ₗ[K] (Fin w₂ → K))
    (hg : ∀ i j, (g (Pi.single i 1) j) ^ 3 = g (Pi.single i 1) j) (b₁ b₂ : ℕ)
    (z : (⋀[K]^b₁ (Fin w₁ → K)) ⊗[K] (⋀[K]^b₂ (Fin w₁ → K))) :
    Ver3Alg.map (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g)) (ttPAlg_comm_rTensor g)
        (ttPairMap w₁ b₁ b₂ z) =
      ttPairMap w₂ b₁ b₂
        (TensorProduct.map (exteriorPower.map b₁ g) (exteriorPower.map b₂ g) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.map_tmul, ttPairMap_tmul, ttPairMap_tmul, ttAlgHom_natural g hg, map_mul,
      exteriorPower_map_coe, exteriorPower_map_coe]
    congr 1; congr 1
    · rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
        ExteriorAlgebra.map_comp_map]
      congr 2; apply LinearMap.ext; intro _; ext <;> simp
    · rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
        ExteriorAlgebra.map_comp_map]
      congr 2; apply LinearMap.ext; intro _; ext <;> simp
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private noncomputable def ttPsi (w b : ℕ) :
    TTSpace K w b →ₗ[K] Ver3Alg K (ttPAlg (K := K) w) :=
  ∑ q : TTIdx b, (ttPairMap w q.1.1.1 q.1.2.1).comp (LinearMap.proj q)

private lemma ttPsi_single (w b : ℕ) (q : TTIdx b)
    (z : (⋀[K]^q.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^q.1.2.1 (Fin w → K))) :
    ttPsi (K := K) w b
        (LinearMap.single K
          (fun r : TTIdx b ↦ (⋀[K]^r.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin w → K))) q z) =
      ttPairMap w q.1.1.1 q.1.2.1 z := by
  dsimp only [ttPsi]
  rw [LinearMap.sum_apply, Finset.sum_eq_single q]
  · simp
  · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
  · intro h; exact absurd (Finset.mem_univ q) h

private lemma ttPsi_isHomog (w b : ℕ) (u : TTSpace K w b) :
    IsHomogVer3 (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w) (ttPAlg_mem w) b
      (decide (Even b)) (ttPsi w b u) := by
  dsimp only [ttPsi]
  rw [LinearMap.sum_apply]
  have hsum : ∀ s : Finset (TTIdx b), IsHomogVer3 (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) b
      (decide (Even b)) (∑ q ∈ s, ttPairMap w q.1.1.1 q.1.2.1 (u q)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact isHomogVer3_zero _ _ _ _ _
    | insert q s hq ih =>
      rw [Finset.sum_insert hq]
      exact isHomogVer3_add _ _ _ _ _ (ttPairMap_isHomog w q.1.1.1 q.1.2.1 b q.2 (u q)) ih
  exact hsum Finset.univ

private lemma ttPsi_natural {w₁ w₂ : ℕ} (g : (Fin w₁ → K) →ₗ[K] (Fin w₂ → K))
    (hg : ∀ i j, (g (Pi.single i 1) j) ^ 3 = g (Pi.single i 1) j) (b : ℕ) (u : TTSpace K w₁ b) :
    Ver3Alg.map (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g)) (ttPAlg_comm_rTensor g)
        (ttPsi w₁ b u) =
      ttPsi w₂ b (LinearMap.piMap
        (fun q : TTIdx b ↦ TensorProduct.map (exteriorPower.map q.1.1.1 g)
          (exteriorPower.map q.1.2.1 g)) u) := by
  dsimp only [ttPsi]
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simpa [LinearMap.piMap] using ttPairMap_natural g hg q.1.1.1 q.1.2.1 (u q)

private noncomputable def ttLayerMap₁ (w b : ℕ) :
    TTSpace K w b →ₗ[K]
      BottomLayer
        (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 1 :=
  (gradedVer3Proj₁ (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w) (ttPAlg_mem w) b
      (ttPAlg_gradedEnd_sub w b)).comp (ttPsi w b)

private noncomputable def ttLayerMap₂ (w b : ℕ) :
    TTSpace K w b →ₗ[K]
      BottomLayer
        (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 2 :=
  (gradedVer3Proj₂ (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) (ttPAlg w) (ttPAlg_mem w) b
      (ttPAlg_gradedEnd_sub w b)).comp (ttPsi w b)

private lemma ttLayerMap₁_natural {w₁ w₂ : ℕ} (g : (Fin w₁ → K) →ₗ[K] (Fin w₂ → K))
    (hg : ∀ i j, (g (Pi.single i 1) j) ^ 3 = g (Pi.single i 1) j) (b : ℕ) (u : TTSpace K w₁ b) :
    bottomLayerHom _ _ (truncSymHom 3 b (LinearMap.rTensor (Fin 2 → K) g))
        (fun z ↦ by
          apply Subtype.ext
          change TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g)
              (ttPAlg w₁ z.1 - z.1) =
            ttPAlg w₂ (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) z.1) -
              TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) z.1
          rw [map_sub, ttPAlg_comm_rTensor])
        1 (ttLayerMap₁ w₁ b u) =
      ttLayerMap₁ w₂ b (LinearMap.piMap
        (fun q : TTIdx b ↦ TensorProduct.map (exteriorPower.map q.1.1.1 g)
          (exteriorPower.map q.1.2.1 g)) u) := by
  have h1 := gradedVer3Proj₁_natural
    (TruncSym K 3 ((Fin w₁ → K) ⊗[K] (Fin 2 → K)))
    (TruncSym K 3 ((Fin w₂ → K) ⊗[K] (Fin 2 → K)))
    (ttPAlg w₁) (ttPAlg_mem w₁) (ttPAlg w₂) (ttPAlg_mem w₂)
    (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g))
    (ttPAlg_comm_rTensor g)
    (fun _ x ↦ TruncSym.map_mem _ x.2) b
    (ttPAlg_gradedEnd_sub w₁ b) (ttPAlg_gradedEnd_sub w₂ b)
    (truncSymHom 3 b (LinearMap.rTensor (Fin 2 → K) g))
    (fun _ ↦ rfl)
    (fun z ↦ by
      apply Subtype.ext
      change TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) (ttPAlg w₁ z.1 - z.1) =
        ttPAlg w₂ (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) z.1) -
          TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) z.1
      rw [map_sub, ttPAlg_comm_rTensor])
    (ttPsi w₁ b u)
  have h2 := congrArg (gradedVer3Proj₁ (TruncSym K 3 ((Fin w₂ → K) ⊗[K] (Fin 2 → K)))
      (ttPAlg w₂) (ttPAlg_mem w₂) b (ttPAlg_gradedEnd_sub w₂ b))
    (ttPsi_natural g hg b u)
  exact h1.trans h2

private lemma ttLayerMap₂_natural {w₁ w₂ : ℕ} (g : (Fin w₁ → K) →ₗ[K] (Fin w₂ → K))
    (hg : ∀ i j, (g (Pi.single i 1) j) ^ 3 = g (Pi.single i 1) j) (b : ℕ) (u : TTSpace K w₁ b) :
    bottomLayerHom _ _ (truncSymHom 3 b (LinearMap.rTensor (Fin 2 → K) g))
        (fun z ↦ by
          apply Subtype.ext
          change TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g)
              (ttPAlg w₁ z.1 - z.1) =
            ttPAlg w₂ (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) z.1) -
              TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) z.1
          rw [map_sub, ttPAlg_comm_rTensor])
        2 (ttLayerMap₂ w₁ b u) =
      ttLayerMap₂ w₂ b (LinearMap.piMap
        (fun q : TTIdx b ↦ TensorProduct.map (exteriorPower.map q.1.1.1 g)
          (exteriorPower.map q.1.2.1 g)) u) := by
  have h1 := gradedVer3Proj₂_natural
    (TruncSym K 3 ((Fin w₁ → K) ⊗[K] (Fin 2 → K)))
    (TruncSym K 3 ((Fin w₂ → K) ⊗[K] (Fin 2 → K)))
    (ttPAlg w₁) (ttPAlg_mem w₁) (ttPAlg w₂) (ttPAlg_mem w₂)
    (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g))
    (ttPAlg_comm_rTensor g)
    (fun _ x ↦ TruncSym.map_mem _ x.2) b
    (ttPAlg_gradedEnd_sub w₁ b) (ttPAlg_gradedEnd_sub w₂ b)
    (truncSymHom 3 b (LinearMap.rTensor (Fin 2 → K) g))
    (fun _ ↦ rfl)
    (fun z ↦ by
      apply Subtype.ext
      change TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) (ttPAlg w₁ z.1 - z.1) =
        ttPAlg w₂ (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) z.1) -
          TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) g) z.1
      rw [map_sub, ttPAlg_comm_rTensor])
    (ttPsi w₁ b u)
  have h2 := congrArg (gradedVer3Proj₂ (TruncSym K 3 ((Fin w₂ → K) ⊗[K] (Fin 2 → K)))
      (ttPAlg w₂) (ttPAlg_mem w₂) b (ttPAlg_gradedEnd_sub w₂ b))
    (ttPsi_natural g hg b u)
  exact h1.trans h2

private def TTHolds (w b : ℕ) : Prop :=
  (Even b → Function.Bijective (ttLayerMap₁ (K := K) w b) ∧
    finrank K (BottomLayer
      (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 2) = 0) ∧
  (Odd b → Function.Bijective (ttLayerMap₂ (K := K) w b) ∧
    finrank K (BottomLayer
      (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 1) = 0)

private lemma ttHolds_deg_zero (w : ℕ) : TTHolds (K := K) w 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun _ ↦ ?_, fun h ↦ by rcases h with ⟨k, hk⟩; omega⟩
  have h1op : truncSymMap (K := K) 3 0 (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) = 1 := by
    apply LinearMap.ext; intro x
    apply (truncSymZeroEquiv (K := K) 3 ((Fin w → K) ⊗[K] (Fin 2 → K))).injective
    exact truncSymZeroEquiv_map 3 _ x
  have hD0 : truncSymMap (K := K) 3 0 (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1 = 0 :=
    sub_eq_zero.mpr h1op
  have hdimT : finrank K (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 0) = 1 := by
    rw [(truncSymZeroEquiv (K := K) 3 ((Fin w → K) ⊗[K] (Fin 2 → K))).finrank_eq,
      Module.finrank_self]
  have hF2 : finrank K (BottomLayer
      (truncSymMap (K := K) 3 0 (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 2) = 0 := by
    rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2), h1op, blockCount_one]; simp
  have hF1 : finrank K (BottomLayer
      (truncSymMap (K := K) 3 0 (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 1) = 1 := by
    rw [finrank_bottomLayer_eq_blockCount _ le_rfl, h1op, blockCount_one]; simp [hdimT]
  let q0 : TTIdx 0 := ⟨(0, 0), rfl⟩
  have hq_uniq : ∀ q : TTIdx 0, q = q0 := fun q ↦ by
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> have := q.2 <;> omega
  have hdimDom : finrank K (TTSpace K w 0) = 1 := by
    rw [Module.finrank_pi_fintype,
      show (Finset.univ : Finset (TTIdx 0)) = {q0} from by ext q; simp [hq_uniq q],
      Finset.sum_singleton, Module.finrank_tensorProduct,
      exteriorPower.finrank_eq]
    dsimp only [q0]; simp
  refine ⟨?_, hF2⟩
  have h1mem : (1 : ExteriorAlgebra K (Fin w → K)) ∈ ⋀[K]^0 (Fin w → K) := by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]; exact Submodule.one_le.mp le_rfl
  let u0 : TTSpace K w 0 :=
    LinearMap.single K
      (fun r : TTIdx 0 ↦ (⋀[K]^r.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin w → K))) q0
      (⟨1, h1mem⟩ ⊗ₜ[K] ⟨1, h1mem⟩)
  have hne : ttLayerMap₁ (K := K) w 0 u0 ≠ 0 := by
    have hpsi : ttPsi (K := K) w 0 u0 = 1 := by
      dsimp only [u0]; rw [ttPsi_single, ttPairMap_tmul, map_one, map_one, one_mul, map_one]
    have hev : ttLayerMap₁ (K := K) w 0 u0 =
        gradedVer3Proj₁ (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) 0 (ttPAlg_gradedEnd_sub w 0) 1 :=
      congrArg (gradedVer3Proj₁ (TruncSym K 3 _) (ttPAlg w) (ttPAlg_mem w) 0
        (ttPAlg_gradedEnd_sub w 0)) hpsi
    rw [hev, gradedVer3Proj₁_one (h1 := mem_layerNum_one (by rw [hD0]; rfl))]
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨z, hz⟩
    have hz' : (truncSymMap (K := K) 3 0 (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) z =
        ⟨1, TruncSym.one_mem (p := 3)⟩ := by simpa [pow_one] using hz
    rw [hD0, LinearMap.zero_apply] at hz'
    have h1eq : (⟨1, TruncSym.one_mem (p := 3)⟩ :
        TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) 0) = 0 := hz'.symm
    have h1' : (truncSymZeroEquiv (K := K) 3 ((Fin w → K) ⊗[K] (Fin 2 → K))).symm 1 =
        ⟨1, TruncSym.one_mem (p := 3)⟩ := by
      apply Subtype.ext; change ((1 : K) • (1 : TruncAlg K 3 _)) = 1; exact one_smul K _
    have := congrArg (truncSymZeroEquiv (K := K) 3 ((Fin w → K) ⊗[K] (Fin 2 → K))) h1eq
    rw [← h1', LinearEquiv.apply_symm_apply, map_zero] at this
    exact one_ne_zero this
  exact bijective_of_finrank_one (ttLayerMap₁ (K := K) w 0) hdimDom hF1 hne

private lemma ttHolds_zero (b : ℕ) : TTHolds (K := K) 0 b := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  cases b with
  | zero => exact ttHolds_deg_zero 0
  | succ b =>
    have hdimDom : finrank K (TTSpace K 0 (b + 1)) = 0 := by
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq,
        finrank_fin_fun]
      have hq := q.2
      by_cases h1 : q.1.1.1 = 0
      · have h2 : 0 < q.1.2.1 := by omega
        rw [Nat.choose_eq_zero_of_lt h2, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < q.1.1.1), zero_mul]
    have hdimCod : finrank K (TruncSym K 3 ((Fin 0 → K) ⊗[K] (Fin 2 → K)) (b + 1)) = 0 := by
      have _ : Subsingleton (TruncSym K 3 ((Fin 0 → K) ⊗[K] (Fin 2 → K)) (b + 1)) :=
        subsingleton_truncSym_of_gt 3 (by
          rw [Module.finrank_tensorProduct, finrank_fin_fun]; omega)
      exact Module.finrank_zero_of_subsingleton
    have hBL : ∀ c, 1 ≤ c → finrank K (BottomLayer
        (truncSymMap (K := K) 3 (b + 1)
          (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) - 1) c) = 0 := by
      intro c hc
      have _ : Subsingleton (TruncSym K 3 ((Fin 0 → K) ⊗[K] (Fin 2 → K)) (b + 1)) :=
        Module.finrank_zero_iff.mp hdimCod
      rw [finrank_bottomLayer_eq_blockCount _ hc, blockCount_of_subsingleton]
    have _ : Subsingleton (TTSpace K 0 (b + 1)) := Module.finrank_zero_iff.mp hdimDom
    refine ⟨fun _ ↦ ⟨?_, hBL 2 (by omega)⟩, fun _ ↦ ⟨?_, hBL 1 le_rfl⟩⟩
    · have _ : Subsingleton (BottomLayer
          (truncSymMap (K := K) 3 (b + 1)
            (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) - 1) 1) :=
        Module.finrank_zero_iff.mp (hBL 1 le_rfl)
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
    · have _ : Subsingleton (BottomLayer
          (truncSymMap (K := K) 3 (b + 1)
            (1 + LinearMap.lTensor (Fin 0 → K) (shift K 2)) - 1) 2) :=
        Module.finrank_zero_iff.mp (hBL 2 (by omega))
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

omit [CharP K 3] in
private lemma tsFin1Equiv_conj_truncSym (b : ℕ) :
    ∀ x : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) b,
      truncSymMapLinearEquiv (K := K) 3 b tsFin1Equiv
          ((truncSymMap 3 b (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) x) =
        (truncSymMap 3 b (1 + shift K 2) - 1) (truncSymMapLinearEquiv 3 b tsFin1Equiv x) := by
  have hlin : (tsFin1Equiv (K := K)).toLinearMap.comp
      (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) =
      (1 + shift K 2).comp (tsFin1Equiv (K := K)).toLinearMap := by
    apply TensorProduct.ext'; intro a v
    funext i; fin_cases i <;> simp [tsFin1Equiv, shift, LinearMap.lTensor_tmul]
  intro x; apply Subtype.ext
  change TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap
      (TruncAlg.map (p := 3) (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) x.1 - x.1) =
    TruncAlg.map (p := 3) (1 + shift K 2)
      (TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap x.1) -
    TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap x.1
  rw [map_sub, ← AlgHom.comp_apply, ← TruncAlg.map_comp, hlin, TruncAlg.map_comp,
    AlgHom.comp_apply]

private lemma ttHolds_one_1 : TTHolds (K := K) 1 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun h ↦ by rcases h with ⟨k, hk⟩; omega, fun _ ↦ ?_⟩
  let e1 : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 1 ≃ₗ[K] (Fin 2 → K) :=
    (truncSymMapLinearEquiv 3 1 tsFin1Equiv).trans (truncSymOneEquiv (K := K) 3 (Fin 2 → K)).symm
  have he1_D : ∀ x, e1
      ((truncSymMap (K := K) 3 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) x) =
      shift K 2 (e1 x) := fun x ↦ by
    apply (truncSymOneEquiv (K := K) 3 (Fin 2 → K)).injective
    dsimp only [e1, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply, tsFin1Equiv_conj_truncSym 1 x]
    apply Subtype.ext
    have hmap := truncSymOneEquiv_map (K := K) 3 (1 + shift K 2)
      ((truncSymOneEquiv (K := K) 3 (Fin 2 → K)).symm (truncSymMapLinearEquiv 3 1 tsFin1Equiv x))
    rw [LinearEquiv.apply_symm_apply] at hmap
    change (truncSymMap 3 1 (1 + shift K 2) (truncSymMapLinearEquiv 3 1 tsFin1Equiv x) -
        truncSymMapLinearEquiv 3 1 tsFin1Equiv x).1 = _
    rw [Submodule.coe_sub, show truncSymMap 3 1 (1 + shift K 2) = truncSymHom 3 1 (1 + shift K 2)
      from rfl, hmap]
    conv_lhs =>
      rw [show truncSymMapLinearEquiv 3 1 tsFin1Equiv x = truncSymOneEquiv (K := K) 3 (Fin 2 → K)
        ((truncSymOneEquiv (K := K) 3 (Fin 2 → K)).symm (truncSymMapLinearEquiv 3 1 tsFin1Equiv x))
        from ((truncSymOneEquiv (K := K) 3 (Fin 2 → K)).apply_symm_apply _).symm]
    simp [truncSymOneEquiv_coe]
  have hF1 : finrank K (BottomLayer
      (truncSymMap (K := K) 3 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 1) = 0 := by
    rw [(bottomLayerEquiv _ (shift K 2) e1 he1_D 1).finrank_eq, ← jordanBlock_sub_one K 2,
      finrank_bottomLayer_eq_blockCount _ le_rfl,
      blockCount_jordanBlock K (by omega : 1 ≤ 2) 1]
    simp
  have hF2 : finrank K (BottomLayer
      (truncSymMap (K := K) 3 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 2) = 1 := by
    rw [(bottomLayerEquiv _ (shift K 2) e1 he1_D 2).finrank_eq, ← jordanBlock_sub_one K 2,
      finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2),
      blockCount_jordanBlock K (by omega : 1 ≤ 2) 2]
    simp
  have hD1_sq : (truncSymMap (K := K) 3 1
      (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) ^ 2 = 0 := by
    apply LinearMap.ext; intro x; apply e1.injective
    rw [pow_two, Module.End.mul_apply, he1_D, he1_D, LinearMap.zero_apply, map_zero]
    change ((shift K 2) ^ 2) (e1 x) = 0
    rw [shift_pow_self, LinearMap.zero_apply]
  let q1 : TTIdx 1 := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), rfl⟩
  have hq_uniq : ∀ q : TTIdx 1, q = q1 := fun q ↦ by
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> have := q.2 <;> omega
  have hdimDom : finrank K (TTSpace K 1 1) = 1 := by
    rw [Module.finrank_pi_fintype,
      show (Finset.univ : Finset (TTIdx 1)) = {q1} from by ext q; simp [hq_uniq q],
      Finset.sum_singleton, Module.finrank_tensorProduct,
      exteriorPower.finrank_eq, exteriorPower.finrank_eq, finrank_fin_fun]
    dsimp only [q1]; simp
  refine ⟨?_, hF1⟩
  let e0 : Fin 1 → K := Pi.single 0 1
  have h1mem : (1 : ExteriorAlgebra K (Fin 1 → K)) ∈ ⋀[K]^0 (Fin 1 → K) := by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]; exact Submodule.one_le.mp le_rfl
  let u1 : TTSpace K 1 1 :=
    LinearMap.single K
      (fun r : TTIdx 1 ↦ (⋀[K]^r.1.1.1 (Fin 1 → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin 1 → K))) q1
      (⟨ExteriorAlgebra.ι K e0, by
          rw [ExteriorAlgebra.exteriorPower, pow_one]; exact ⟨e0, rfl⟩⟩ ⊗ₜ[K]
       ⟨1, h1mem⟩)
  have hne : ttLayerMap₂ (K := K) 1 1 u1 ≠ 0 := by
    have hpsi : ttPsi (K := K) 1 1 u1 = ttGen1Elem 1 e0 := by
      dsimp only [u1]
      rw [ttPsi_single, ttPairMap_tmul, map_one, mul_one, ExteriorAlgebra.map_apply_ι, ttAlgHom_ι]
      change ttGen1Elem 1 e0 + ∑ i : Fin 1, (0 : K) • _ = ttGen1Elem 1 e0
      simp
    let v0 : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 1 := ⟨ttT0 1 e0, TruncSym.ι_mem (p := 3) _⟩
    let v1 : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 1 := ⟨ttT1 1 e0, TruncSym.ι_mem (p := 3) _⟩
    have hv0_mem : v0 ∈ layerNum
        (truncSymMap (K := K) 3 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 2 := by
      let D1 : Module.End K (TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 1) :=
        truncSymMap (K := K) 3 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1
      exact mem_layerNum_of_pow (Subtype.ext (ttPAlg_sub_one_ttT0 1 e0))
        (by rw [pow_one]; exact Subtype.ext (ttPAlg_sub_one_ttT1 1 e0) : (D1 ^ (2 - 1)) v1 = v0)
    have hval : ttLayerMap₂ (K := K) 1 1 u1 = Submodule.Quotient.mk ⟨v0, hv0_mem⟩ := by
      have h1 : ttLayerMap₂ (K := K) 1 1 u1 =
          gradedVer3Proj₂ (TruncSym K 3 _) (ttPAlg 1) (ttPAlg_mem 1) 1 (ttPAlg_gradedEnd_sub 1 1)
            (ttGen1Elem 1 e0) :=
        congrArg (gradedVer3Proj₂ (TruncSym K 3 _) (ttPAlg 1) (ttPAlg_mem 1) 1
          (ttPAlg_gradedEnd_sub 1 1)) hpsi
      rw [h1]
      exact gradedVer3Proj₂_mk_homog (TruncSym K 3 _) (ttPAlg 1) (ttPAlg_mem 1) 1
        (ttPAlg_gradedEnd_sub 1 1) 0 v0
        (mem_layerNum_of_pow (ttPAlg_sub_one_ttT0 1 e0)
          (by rw [pow_one]; exact ttPAlg_sub_one_ttT1 1 e0)) hv0_mem
    rw [hval]
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨z, hz⟩
    rw [hD1_sq, LinearMap.zero_apply] at hz
    have hz' : (0 : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 1) = v0 := hz
    have hcoord := congrArg (fun t : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 1 ↦ e1 t 0) hz'
    simp only [map_zero, Pi.zero_apply] at hcoord
    have hval1 : e1 v0 = Pi.single 0 1 := by
      apply (truncSymOneEquiv (K := K) 3 (Fin 2 → K)).injective
      dsimp only [e1, LinearEquiv.trans_apply]
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      change TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap (ttT0 1 e0) =
        TruncAlg.ι K 3 (Fin 2 → K) (Pi.single 0 1)
      rw [ttT0, TruncAlg.map_ι]
      congr 1; funext i; fin_cases i <;> simp [tsFin1Equiv, e0]
    rw [hval1, Pi.single_eq_same] at hcoord
    exact zero_ne_one hcoord
  exact bijective_of_finrank_one (ttLayerMap₂ (K := K) 1 1) hdimDom hF2 hne

private lemma ttHolds_one_2 : TTHolds (K := K) 1 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun _ ↦ ?_, fun h ↦ by rcases h with ⟨k, hk⟩; omega⟩
  let D2 := truncSymMap (K := K) 3 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1
  have hF1 : finrank K (BottomLayer D2 1) = 0 := by
    rw [(bottomLayerEquiv D2 _ (truncSymMapLinearEquiv 3 2 tsFin1Equiv)
      (tsFin1Equiv_conj_truncSym 2) 1).finrank_eq]
    exact finrank_bottomLayer_truncSym_J2_two_char3 le_rfl (by omega)
  have hF2 : finrank K (BottomLayer D2 2) = 0 := by
    rw [(bottomLayerEquiv D2 _ (truncSymMapLinearEquiv 3 2 tsFin1Equiv)
      (tsFin1Equiv_conj_truncSym 2) 2).finrank_eq]
    exact finrank_bottomLayer_truncSym_J2_two_char3 (by omega) le_rfl
  have hdimDom : finrank K (TTSpace K 1 2) = 0 := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq,
      finrank_fin_fun]
    have hq := q.2
    have h1 : 1 < q.1.1.1 := by omega
    rw [Nat.choose_eq_zero_of_lt h1, zero_mul]
  have _ : Subsingleton (TTSpace K 1 2) := Module.finrank_zero_iff.mp hdimDom
  have _ : Subsingleton (BottomLayer D2 1) := Module.finrank_zero_iff.mp hF1
  exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩, hF2⟩

private lemma ttHolds_one_3 : TTHolds (K := K) 1 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun h ↦ by rcases h with ⟨k, hk⟩; omega, fun _ ↦ ?_⟩
  let D3 := truncSymMap (K := K) 3 3 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1
  have hstruct := truncSym_J2_three_struct_char3 (K := K)
  have hF1 : finrank K (BottomLayer D3 1) = 0 := by
    rw [(bottomLayerEquiv D3 _ (truncSymMapLinearEquiv 3 3 tsFin1Equiv)
      (tsFin1Equiv_conj_truncSym 3) 1).finrank_eq]
    exact hstruct.2.1
  have hF2 : finrank K (BottomLayer D3 2) = 1 := by
    rw [(bottomLayerEquiv D3 _ (truncSymMapLinearEquiv 3 3 tsFin1Equiv)
      (tsFin1Equiv_conj_truncSym 3) 2).finrank_eq]
    exact hstruct.2.2
  have hD3_cube : D3 ^ 3 = 0 := truncSymMap_lTensor_shift2_cube 1 3
  have hdimT : finrank K (TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 3) = 2 := by
    rw [(truncSymMapLinearEquiv 3 3 tsFin1Equiv).finrank_eq,
      finrank_truncSym_eq 3 3 (Pi.basisFun K (Fin 2))]
    let α21 : MonIdxTrunc (Fin 2) 3 3 :=
      ⟨fun i ↦ if i = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩, by rw [Fin.sum_univ_two]; simp⟩
    let α12 : MonIdxTrunc (Fin 2) 3 3 :=
      ⟨fun i ↦ if i = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩, by rw [Fin.sum_univ_two]; simp⟩
    have hne : α21 ≠ α12 := fun h ↦ by
      have := congrArg (fun β : MonIdxTrunc (Fin 2) 3 3 ↦ (β.1 0).1) h
      simp [α21, α12] at this
    have hall : (Finset.univ : Finset (MonIdxTrunc (Fin 2) 3 3)) = {α21, α12} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hsum : (α.1 0).1 + (α.1 1).1 = 3 := by simpa [Fin.sum_univ_two] using α.2
      have h0 := (α.1 0).2; have h1 := (α.1 1).2
      have hc : (α.1 0).1 = 2 ∧ (α.1 1).1 = 1 ∨ (α.1 0).1 = 1 ∧ (α.1 1).1 = 2 := by omega
      rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; apply Subtype.ext; funext i; apply Fin.ext; fin_cases i <;> simp [α21, ha, hb]
      · right; apply Subtype.ext; funext i; apply Fin.ext; fin_cases i <;> simp [α12, ha, hb]
    rw [show Fintype.card (MonIdxTrunc (Fin 2) 3 3) = Finset.univ.card from rfl, hall,
      Finset.card_pair hne]
  have hF3 : finrank K (BottomLayer D3 3) = 0 := by
    have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hD3_cube
    rw [hdimT] at hsum
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hsum
    rw [finrank_bottomLayer_eq_blockCount _ le_rfl] at hF1
    rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2)] at hF2
    rw [finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 3)]
    omega
  have hD3_sq : D3 ^ 2 = 0 := by
    apply LinearMap.ext; intro u
    have hmem : (D3 ^ 2) u ∈ layerNum D3 3 :=
      ⟨LinearMap.mem_ker.mpr (by rw [← Module.End.mul_apply, ← pow_succ', hD3_cube]; rfl),
        ⟨u, rfl⟩⟩
    have _ : Subsingleton (BottomLayer D3 3) := Module.finrank_zero_iff.mp hF3
    have h0 : (Submodule.Quotient.mk ⟨(D3 ^ 2) u, hmem⟩ : BottomLayer D3 3) = 0 :=
      Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨w, hw⟩
    rw [hD3_cube, LinearMap.zero_apply] at hw
    exact hw.symm
  let q30 : TTIdx 3 := ⟨(⟨3, by omega⟩, ⟨0, by omega⟩), rfl⟩
  let q01 : TTIdx 3 := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), rfl⟩
  have hq_all : ∀ q : TTIdx 3, q = q30 ∨ q = q01 := fun q ↦ by
    have hq := q.2
    have hc : q.1.1.1 = 3 ∧ q.1.2.1 = 0 ∨ q.1.1.1 = 0 ∧ q.1.2.1 = 1 := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [q30, h1, h2]
    · right; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [q01, h1, h2]
  have hq_ne : q30 ≠ q01 := fun h ↦ by
    have := congrArg (fun r : TTIdx 3 ↦ r.1.2.1) h; simp [q30, q01] at this
  have hdimDom : finrank K (TTSpace K 1 3) = 1 := by
    rw [Module.finrank_pi_fintype,
      show (Finset.univ : Finset (TTIdx 3)) = {q30, q01} from by ext q; simp [hq_all q],
      Finset.sum_pair hq_ne, Module.finrank_tensorProduct, Module.finrank_tensorProduct]
    simp only [exteriorPower.finrank_eq, finrank_fin_fun, q30, q01]; decide
  refine ⟨?_, hF1⟩
  let e0 : Fin 1 → K := Pi.single 0 1
  have h1mem : (1 : ExteriorAlgebra K (Fin 1 → K)) ∈ ⋀[K]^0 (Fin 1 → K) := by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]; exact Submodule.one_le.mp le_rfl
  let u3 : TTSpace K 1 3 :=
    LinearMap.single K
      (fun r : TTIdx 3 ↦ (⋀[K]^r.1.1.1 (Fin 1 → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin 1 → K))) q01
      (⟨1, h1mem⟩ ⊗ₜ[K]
       ⟨ExteriorAlgebra.ι K e0, by
          rw [ExteriorAlgebra.exteriorPower, pow_one]; exact ⟨e0, rfl⟩⟩)
  have hne : ttLayerMap₂ (K := K) 1 3 u3 ≠ 0 := by
    have hpsi : ttPsi (K := K) 1 3 u3 = ttGen3Elem 1 e0 := by
      dsimp only [u3]
      rw [ttPsi_single, ttPairMap_tmul, map_one, one_mul, ExteriorAlgebra.map_apply_ι, ttAlgHom_ι]
      change ttGen1Elem 1 0 + ∑ i : Fin 1, e0 i • ttGen3Elem 1 (Pi.single i 1) = ttGen3Elem 1 e0
      rw [ttGen1Elem_zero 1, zero_add, Fin.sum_univ_one]
      simp [e0]
    have hxmem := ttT0_sq_mul_ttT1_mem (K := K) 1 e0
    have hx'mem := ttT0_mul_ttT1_sq_mem (K := K) 1 e0
    let v3 : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 3 :=
      ⟨ttT0 1 e0 ^ 2 * ttT1 1 e0, hxmem⟩
    let v3' : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 3 :=
      ⟨(2 : K) • (ttT0 1 e0 * ttT1 1 e0 ^ 2), hx'mem⟩
    have hv3_mem : v3 ∈ layerNum D3 2 :=
      mem_layerNum_of_pow (Subtype.ext (ttPAlg_sub_one_cubeElem 1 e0))
        (by
          rw [pow_one]; exact Subtype.ext (ttPAlg_sub_one_cubeLift 1 e0) :
          (D3 ^ (2 - 1)) v3' = v3)
    have hval : ttLayerMap₂ (K := K) 1 3 u3 = Submodule.Quotient.mk ⟨v3, hv3_mem⟩ := by
      have h1 : ttLayerMap₂ (K := K) 1 3 u3 =
          gradedVer3Proj₂ (TruncSym K 3 _) (ttPAlg 1) (ttPAlg_mem 1) 3 (ttPAlg_gradedEnd_sub 1 3)
            (ttGen3Elem 1 e0) :=
        congrArg (gradedVer3Proj₂ (TruncSym K 3 _) (ttPAlg 1) (ttPAlg_mem 1) 3
          (ttPAlg_gradedEnd_sub 1 3)) hpsi
      rw [h1]
      exact gradedVer3Proj₂_mk_homog (TruncSym K 3 _) (ttPAlg 1) (ttPAlg_mem 1) 3
        (ttPAlg_gradedEnd_sub 1 3) 0 v3
        (mem_layerNum_of_pow (ttPAlg_sub_one_cubeElem 1 e0)
          (by rw [pow_one]; exact ttPAlg_sub_one_cubeLift 1 e0)) hv3_mem
    rw [hval]
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨z, hz⟩
    rw [hD3_sq, LinearMap.zero_apply] at hz
    have hval0 : ttT0 (K := K) 1 e0 ^ 2 * ttT1 1 e0 = 0 := (congrArg Subtype.val hz).symm
    let b2 := Pi.basisFun K (Fin 2)
    let β : Fin 2 → Fin 3 := fun i ↦ if i = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hm := congrArg (fun z ↦ truncAlgCoordEquiv 3 b2
      (TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap z) β) hval0
    rw [map_zero, map_zero, Pi.zero_apply] at hm
    have hmap0 : TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap (ttT0 1 e0) =
        TruncAlg.ι K 3 (Fin 2 → K) (b2 0) := by
      rw [ttT0, TruncAlg.map_ι]; congr 1; funext i; fin_cases i <;> simp [tsFin1Equiv, e0, b2]
    have hmap1 : TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap (ttT1 1 e0) =
        TruncAlg.ι K 3 (Fin 2 → K) (b2 1) := by
      rw [ttT1, TruncAlg.map_ι]; congr 1; funext i; fin_cases i <;> simp [tsFin1Equiv, e0, b2]
    rw [map_mul, map_pow, hmap0, hmap1] at hm
    have hprod : TruncAlg.ι K 3 (Fin 2 → K) (b2 0) ^ 2 * TruncAlg.ι K 3 (Fin 2 → K) (b2 1) =
        ∏ i : Fin 2, TruncAlg.ι K 3 (Fin 2 → K) (b2 i) ^ (β i).1 := by
      rw [Fin.prod_univ_two]; simp [β]
    rw [hprod, truncAlgCoordEquiv_prod_ι, Pi.single_eq_same] at hm
    exact one_ne_zero hm
  exact bijective_of_finrank_one (ttLayerMap₂ (K := K) 1 3) hdimDom
    (show finrank K (BottomLayer
      (truncSymMap (K := K) 3 3 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 2) = 1
      from hF2) hne

private lemma ttHolds_one_4 : TTHolds (K := K) 1 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun _ ↦ ?_, fun h ↦ by rcases h with ⟨k, hk⟩; omega⟩
  let D4 := truncSymMap (K := K) 3 4 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1
  have hstruct := truncSym_J2_four_struct_char3 (K := K)
  have hF1 : finrank K (BottomLayer D4 1) = 1 := by
    rw [(bottomLayerEquiv D4 _ (truncSymMapLinearEquiv 3 4 tsFin1Equiv)
      (tsFin1Equiv_conj_truncSym 4) 1).finrank_eq]
    exact hstruct.2.2.1
  have hF2 : finrank K (BottomLayer D4 2) = 0 := by
    rw [(bottomLayerEquiv D4 _ (truncSymMapLinearEquiv 3 4 tsFin1Equiv)
      (tsFin1Equiv_conj_truncSym 4) 2).finrank_eq]
    exact hstruct.2.2.2
  have hD4_zero : D4 = 0 := by
    apply LinearMap.ext; intro x
    apply (truncSymMapLinearEquiv 3 4 tsFin1Equiv).injective
    rw [tsFin1Equiv_conj_truncSym 4 x, hstruct.2.1, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero]
  let q40 : TTIdx 4 := ⟨(⟨4, by omega⟩, ⟨0, by omega⟩), rfl⟩
  let q11 : TTIdx 4 := ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), rfl⟩
  have hq_all : ∀ q : TTIdx 4, q = q40 ∨ q = q11 := fun q ↦ by
    have hq := q.2
    have hc : q.1.1.1 = 4 ∧ q.1.2.1 = 0 ∨ q.1.1.1 = 1 ∧ q.1.2.1 = 1 := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [q40, h1, h2]
    · right; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [q11, h1, h2]
  have hq_ne : q40 ≠ q11 := fun h ↦ by
    have := congrArg (fun r : TTIdx 4 ↦ r.1.2.1) h; simp [q40, q11] at this
  have hdimDom : finrank K (TTSpace K 1 4) = 1 := by
    rw [Module.finrank_pi_fintype,
      show (Finset.univ : Finset (TTIdx 4)) = {q40, q11} from by ext q; simp [hq_all q],
      Finset.sum_pair hq_ne, Module.finrank_tensorProduct, Module.finrank_tensorProduct]
    simp only [exteriorPower.finrank_eq, finrank_fin_fun, q40, q11]; decide
  refine ⟨?_, hF2⟩
  let e0 : Fin 1 → K := Pi.single 0 1
  let u4 : TTSpace K 1 4 :=
    LinearMap.single K
      (fun r : TTIdx 4 ↦ (⋀[K]^r.1.1.1 (Fin 1 → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin 1 → K))) q11
      (⟨ExteriorAlgebra.ι K e0, by
          rw [ExteriorAlgebra.exteriorPower, pow_one]; exact ⟨e0, rfl⟩⟩ ⊗ₜ[K]
       ⟨ExteriorAlgebra.ι K e0, by
          rw [ExteriorAlgebra.exteriorPower, pow_one]; exact ⟨e0, rfl⟩⟩)
  have hne : ttLayerMap₁ (K := K) 1 4 u4 ≠ 0 := by
    have hpsi : ttPsi (K := K) 1 4 u4 = ttGen1Elem 1 e0 * ttGen3Elem 1 e0 := by
      dsimp only [u4]
      rw [ttPsi_single, ttPairMap_tmul, map_mul, ExteriorAlgebra.map_apply_ι,
        ExteriorAlgebra.map_apply_ι, ttAlgHom_ι, ttAlgHom_ι]
      congr 1
      · change ttGen1Elem 1 e0 + ∑ i : Fin 1, (0 : K) • _ = ttGen1Elem 1 e0; simp
      · change ttGen1Elem 1 0 + ∑ i : Fin 1, e0 i • ttGen3Elem 1 (Pi.single i 1) = ttGen3Elem 1 e0
        rw [ttGen1Elem_zero 1, zero_add, Fin.sum_univ_one]; simp [e0]
    have hmul := ver3Alg_odd_mul_odd (P := ttPAlg (K := K) 1)
      ⟨ttT0 1 e0, mem_layerNum_of_pow (ttPAlg_sub_one_ttT0 1 e0)
        (by rw [pow_one]; exact ttPAlg_sub_one_ttT1 1 e0)⟩
      ⟨ttT0 1 e0 ^ 2 * ttT1 1 e0, mem_layerNum_of_pow (ttPAlg_sub_one_cubeElem 1 e0)
        (by rw [pow_one]; exact ttPAlg_sub_one_cubeLift 1 e0)⟩
      (ttPAlg_sub_one_ttT1 1 e0) (ttPAlg_sub_one_cubeLift 1 e0)
    have halg_eq : ttT0 (K := K) 1 e0 * ((2 : K) • (ttT0 1 e0 * ttT1 1 e0 ^ 2)) -
        ttT1 1 e0 * (ttT0 1 e0 ^ 2 * ttT1 1 e0) = ttT0 1 e0 ^ 2 * ttT1 1 e0 ^ 2 := by
      rw [Algebra.smul_def, map_ofNat]; ring
    have hx4mem : ttT0 (K := K) 1 e0 ^ 2 * ttT1 1 e0 ^ 2 ∈
        TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 4 := by
      rw [pow_two, pow_two]
      have h0 : ttT0 (K := K) 1 e0 ∈ TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 1 :=
        TruncSym.ι_mem (p := 3) _
      have h1 : ttT1 (K := K) 1 e0 ∈ TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 1 :=
        TruncSym.ι_mem (p := 3) _
      exact TruncSym.mul_mem (TruncSym.mul_mem h0 h0) (TruncSym.mul_mem h1 h1)
    let v4 : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 4 :=
      ⟨ttT0 1 e0 ^ 2 * ttT1 1 e0 ^ 2, hx4mem⟩
    have hD4_x4 : D4 v4 = 0 := by rw [hD4_zero]; rfl
    have hD4_alg : ((ttPAlg (K := K) 1).toLinearMap - 1) v4.1 = 0 := congrArg Subtype.val hD4_x4
    have hprod_eq : ttGen1Elem (K := K) 1 e0 * ttGen3Elem 1 e0 =
        ⟨Submodule.Quotient.mk ⟨v4.1, mem_layerNum_one hD4_alg⟩, 0⟩ := by
      refine hmul.trans (Ver3Alg.ext ?_ rfl)
      exact congrArg Submodule.Quotient.mk (Subtype.ext halg_eq)
    have hval : ttLayerMap₁ (K := K) 1 4 u4 =
        Submodule.Quotient.mk ⟨v4, mem_layerNum_one hD4_x4⟩ := by
      have h1 : ttLayerMap₁ (K := K) 1 4 u4 =
          gradedVer3Proj₁ (TruncSym K 3 _) (ttPAlg 1) (ttPAlg_mem 1) 4 (ttPAlg_gradedEnd_sub 1 4)
            (ttGen1Elem 1 e0 * ttGen3Elem 1 e0) :=
        congrArg (gradedVer3Proj₁ (TruncSym K 3 _) (ttPAlg 1) (ttPAlg_mem 1) 4
          (ttPAlg_gradedEnd_sub 1 4)) hpsi
      rw [h1, hprod_eq]
      exact gradedVer3Proj₁_mk_homog (TruncSym K 3 _) (ttPAlg 1) (ttPAlg_mem 1) 4
        (ttPAlg_gradedEnd_sub 1 4) v4 (mem_layerNum_one hD4_alg) (mem_layerNum_one hD4_x4) 0
    rw [hval]
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0.2 with ⟨z, hz⟩
    have hz' : D4 z = v4 := by rw [← pow_one D4]; exact hz
    rw [hD4_zero, LinearMap.zero_apply] at hz'
    have hval0 : ttT0 (K := K) 1 e0 ^ 2 * ttT1 1 e0 ^ 2 = 0 := (congrArg Subtype.val hz').symm
    let b2 := Pi.basisFun K (Fin 2)
    let β : Fin 2 → Fin 3 := fun _ ↦ ⟨2, by omega⟩
    have hm := congrArg (fun z ↦ truncAlgCoordEquiv 3 b2
      (TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap z) β) hval0
    rw [map_zero, map_zero, Pi.zero_apply] at hm
    have hmap0 : TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap (ttT0 1 e0) =
        TruncAlg.ι K 3 (Fin 2 → K) (b2 0) := by
      rw [ttT0, TruncAlg.map_ι]; congr 1; funext i; fin_cases i <;> simp [tsFin1Equiv, e0, b2]
    have hmap1 : TruncAlg.map (p := 3) (tsFin1Equiv (K := K)).toLinearMap (ttT1 1 e0) =
        TruncAlg.ι K 3 (Fin 2 → K) (b2 1) := by
      rw [ttT1, TruncAlg.map_ι]; congr 1; funext i; fin_cases i <;> simp [tsFin1Equiv, e0, b2]
    rw [map_mul, map_pow, map_pow, hmap0, hmap1] at hm
    have hprod : TruncAlg.ι K 3 (Fin 2 → K) (b2 0) ^ 2 * TruncAlg.ι K 3 (Fin 2 → K) (b2 1) ^ 2 =
        ∏ i : Fin 2, TruncAlg.ι K 3 (Fin 2 → K) (b2 i) ^ (β i).1 := by
      rw [Fin.prod_univ_two]
    rw [hprod, truncAlgCoordEquiv_prod_ι, Pi.single_eq_same] at hm
    exact one_ne_zero hm
  exact bijective_of_finrank_one (ttLayerMap₁ (K := K) 1 4) hdimDom
    (show finrank K (BottomLayer
      (truncSymMap (K := K) 3 4 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 1) = 1
      from hF1) hne

private lemma ttHolds_one_ge5 {b : ℕ} (hb : 5 ≤ b) : TTHolds (K := K) 1 b := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdimDom : finrank K (TTSpace K 1 b) = 0 := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq,
      finrank_fin_fun]
    have hq := q.2
    have hlt : 1 < q.1.1.1 ∨ 1 < q.1.2.1 := by omega
    rcases hlt with h1 | h2
    · rw [Nat.choose_eq_zero_of_lt h1, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt h2, mul_zero]
  have hsubT : Subsingleton (TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) b) :=
    subsingleton_truncSym_of_gt 3 (by
      rw [Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun]; omega)
  have hBL : ∀ c, 1 ≤ c → finrank K (BottomLayer
      (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) c) = 0 := by
    intro c hc
    rw [finrank_bottomLayer_eq_blockCount _ hc, blockCount_of_subsingleton]
  have _ : Subsingleton (TTSpace K 1 b) := Module.finrank_zero_iff.mp hdimDom
  refine ⟨fun _ ↦ ⟨?_, hBL 2 (by omega)⟩, fun _ ↦ ⟨?_, hBL 1 le_rfl⟩⟩
  · have _ : Subsingleton (BottomLayer
        (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 1) :=
      Module.finrank_zero_iff.mp (hBL 1 le_rfl)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  · have _ : Subsingleton (BottomLayer
        (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 2) :=
      Module.finrank_zero_iff.mp (hBL 2 (by omega))
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

private lemma ttHolds_one (b : ℕ) : TTHolds (K := K) 1 b := by
  by_cases h5 : 5 ≤ b
  · exact ttHolds_one_ge5 h5
  · interval_cases b
    · exact ttHolds_deg_zero 1
    · exact ttHolds_one_1
    · exact ttHolds_one_2
    · exact ttHolds_one_3
    · exact ttHolds_one_4

private noncomputable def finSuccEquiv (w : ℕ) :
    (Fin (w + 1) → K) ≃ₗ[K] ((Fin w → K) × (Fin 1 → K)) where
  toFun v := (fun i ↦ v i.castSucc, fun _ ↦ v (Fin.last w))
  invFun p := Fin.snoc p.1 (p.2 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    funext i; refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := Prod.ext (funext fun j ↦ by simp) (funext fun j ↦ by fin_cases j; simp)

private noncomputable def finSuccInl (w : ℕ) : (Fin w → K) →ₗ[K] (Fin (w + 1) → K) :=
  (finSuccEquiv w).symm.toLinearMap.comp (LinearMap.inl K (Fin w → K) (Fin 1 → K))

private noncomputable def finSuccInr (w : ℕ) : (Fin 1 → K) →ₗ[K] (Fin (w + 1) → K) :=
  (finSuccEquiv w).symm.toLinearMap.comp (LinearMap.inr K (Fin w → K) (Fin 1 → K))

omit [CharP K 3] in
private lemma finSuccInl_entry_cube (w : ℕ) (i : Fin w) (j : Fin (w + 1)) :
    (finSuccInl (K := K) w (Pi.single i 1) j) ^ 3 = finSuccInl w (Pi.single i 1) j := by
  refine Fin.lastCases ?_ ?_ j
  · simp [finSuccInl, finSuccEquiv]
  · intro k
    change (Fin.snoc (α := fun _ ↦ K) (Pi.single i (1 : K)) (0 : K) k.castSucc) ^ 3 =
      Fin.snoc (α := fun _ ↦ K) (Pi.single i (1 : K)) (0 : K) k.castSucc
    rw [Fin.snoc_castSucc]
    by_cases hki : k = i
    · subst hki; simp
    · simp [Pi.single_eq_of_ne hki]

omit [CharP K 3] in
private lemma finSuccInr_entry_cube (w : ℕ) (i : Fin 1) (j : Fin (w + 1)) :
    (finSuccInr (K := K) w (Pi.single i 1) j) ^ 3 = finSuccInr w (Pi.single i 1) j := by
  refine Fin.lastCases ?_ ?_ j
  · fin_cases i; simp [finSuccInr, finSuccEquiv]
  · intro k; simp [finSuccInr, finSuccEquiv]

omit [CharP K 3] in
private lemma jordanBlock_entry_cube (w : ℕ) (i j : Fin w) :
    (jordanBlock K w (Pi.single i 1) j) ^ 3 = jordanBlock K w (Pi.single i 1) j := by
  have hval : jordanBlock K w (Pi.single i 1) j = 0 ∨ jordanBlock K w (Pi.single i 1) j = 1 := by
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
      LinearMap.pi_apply]
    by_cases hji : j = i
    · subst hji; right
      rw [Pi.single_eq_same]
      split_ifs with hlt
      · have hne : (⟨j.1 + 1, hlt⟩ : Fin w) ≠ j := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp [Pi.single_eq_of_ne hne]
      · simp
    · rw [Pi.single_eq_of_ne hji, zero_add]
      split_ifs with hlt
      · by_cases h1 : (⟨j.1 + 1, hlt⟩ : Fin w) = i
        · subst h1; right; simp
        · left; simp [Pi.single_eq_of_ne h1]
      · left; rfl
  rcases hval with h | h <;> simp [h]

private noncomputable def ttExtProdEquiv (w k : ℕ) :
    (∀ i : Fin (k + 1), (⋀[K]^i.1 (Fin w → K)) ⊗[K] (⋀[K]^(k - i.1) (Fin 1 → K))) ≃ₗ[K]
      ⋀[K]^k (Fin (w + 1) → K) :=
  (extProdEquiv (K := K) (Fin w → K) (Fin 1 → K) k).trans
    (extMapLinearEquiv k (finSuccEquiv w).symm)

omit [CharP K 3] in
private lemma ttExtProdEquiv_single_coe (w k : ℕ) (i : Fin (k + 1))
    (x : ⋀[K]^i.1 (Fin w → K)) (y : ⋀[K]^(k - i.1) (Fin 1 → K)) :
    (ttExtProdEquiv (K := K) w k (LinearMap.single K _ i (x ⊗ₜ[K] y)) :
        ExteriorAlgebra K (Fin (w + 1) → K)) =
      ExteriorAlgebra.map (finSuccInl w) x.1 * ExteriorAlgebra.map (finSuccInr w) y.1 := by
  dsimp only [ttExtProdEquiv, LinearEquiv.trans_apply]
  have hsingle : extProdEquiv K (Fin w → K) (Fin 1 → K) k
      (LinearMap.single K _ i (x ⊗ₜ[K] y)) =
      extProdSummand K (Fin w → K) (Fin 1 → K) k i (x ⊗ₜ[K] y) := by
    change extProdTo K _ _ k _ = _
    simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsingle, extMapLinearEquiv_coe, extProdSummand_coe, map_mul, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rfl

private def ttIdxEquiv (b : ℕ) :
    (Σ a : Fin (b + 1), TTIdx a.1 × TTIdx (b - a.1)) ≃
      (Σ q : TTIdx b, Fin (q.1.1.1 + 1) × Fin (q.1.2.1 + 1)) where
  toFun s :=
    ⟨⟨(⟨s.2.1.1.1.1 + s.2.2.1.1.1, by
          have ha := s.1.2; have h1 := s.2.1.2; have h2 := s.2.2.2; omega⟩,
       ⟨s.2.1.1.2.1 + s.2.2.1.2.1, by
          have ha := s.1.2; have h1 := s.2.1.2; have h2 := s.2.2.2; omega⟩),
      by dsimp only; have ha := s.1.2; have h1 := s.2.1.2; have h2 := s.2.2.2; omega⟩,
     (⟨s.2.1.1.1.1, by dsimp only; omega⟩, ⟨s.2.1.1.2.1, by dsimp only; omega⟩)⟩
  invFun t :=
    ⟨⟨t.2.1.1 + 3 * t.2.2.1, by
        have hq := t.1.2; have h1 := t.2.1.2; have h2 := t.2.2.2; omega⟩,
     (⟨(⟨t.2.1.1, by dsimp only; omega⟩, ⟨t.2.2.1, by dsimp only; omega⟩), rfl⟩,
      ⟨(⟨t.1.1.1.1 - t.2.1.1, by
          dsimp only; have hq := t.1.2; have h1 := t.2.1.2; have h2 := t.2.2.2; omega⟩,
        ⟨t.1.1.2.1 - t.2.2.1, by
          dsimp only; have hq := t.1.2; have h1 := t.2.1.2; have h2 := t.2.2.2; omega⟩),
       by dsimp only; have hq := t.1.2; have h1 := t.2.1.2; have h2 := t.2.2.2; omega⟩)⟩
  left_inv s := by
    rcases s with ⟨⟨a, ha⟩, ⟨⟨⟨⟨i1, hi1⟩, ⟨i2, hi2⟩⟩, hq1⟩, ⟨⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩, hq2⟩⟩⟩
    dsimp only at hq1 hq2 ⊢
    have ha_eq : i1 + 3 * i2 = a := hq1
    subst ha_eq
    congr 1
    apply Prod.ext
    · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp
    · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp
  right_inv t := by
    have hsig : ∀ {q₁ q₂ : TTIdx b} (hq : q₁ = q₂)
        {p₁ : Fin (q₁.1.1.1 + 1) × Fin (q₁.1.2.1 + 1)}
        {p₂ : Fin (q₂.1.1.1 + 1) × Fin (q₂.1.2.1 + 1)}
        (h1 : p₁.1.1 = p₂.1.1) (h2 : p₁.2.1 = p₂.2.1),
        (⟨q₁, p₁⟩ : Σ q : TTIdx b, Fin (q.1.1.1 + 1) × Fin (q.1.2.1 + 1)) = ⟨q₂, p₂⟩ := by
      rintro q₁ _ rfl p₁ p₂ h1 h2; congr 1; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    rcases t with ⟨⟨⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩, hq⟩, ⟨⟨i1, hi1⟩, ⟨i2, hi2⟩⟩⟩
    dsimp only at hq hi1 hi2 ⊢
    refine hsig ?_ rfl rfl
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
    · change i1 + (b1 - i1) = b1; omega
    · change i2 + (b2 - i2) = b2; omega

omit [CharP K 3] in
private lemma ttSpace_single_eq {w b : ℕ} {q q' : TTIdx b} (hq : q = q')
    (x₁ : ⋀[K]^q.1.1.1 (Fin w → K)) (x₂ : ⋀[K]^q.1.2.1 (Fin w → K))
    (y₁ : ⋀[K]^q'.1.1.1 (Fin w → K)) (y₂ : ⋀[K]^q'.1.2.1 (Fin w → K))
    (h1 : (x₁ : ExteriorAlgebra K (Fin w → K)) = y₁)
    (h2 : (x₂ : ExteriorAlgebra K (Fin w → K)) = y₂) :
    LinearMap.single K (fun r : TTIdx b ↦
        (⋀[K]^r.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin w → K))) q (x₁ ⊗ₜ[K] x₂) =
      LinearMap.single K (fun r : TTIdx b ↦
        (⋀[K]^r.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin w → K))) q' (y₁ ⊗ₜ[K] y₂) := by
  subst hq; rw [Subtype.ext h1, Subtype.ext h2]

private noncomputable def ttExtMul (w i j : ℕ) :
    (⋀[K]^i (Fin w → K)) →ₗ[K] (⋀[K]^j (Fin 1 → K)) →ₗ[K] ⋀[K]^(i + j) (Fin (w + 1) → K) :=
  LinearMap.mk₂ K
    (fun x y ↦ ⟨ExteriorAlgebra.map (finSuccInl w) x.1 * ExteriorAlgebra.map (finSuccInr w) y.1,
      by
        rw [ExteriorAlgebra.exteriorPower, pow_add]
        exact Submodule.mul_mem_mul (exteriorAlgebra_map_mem _ i x)
          (exteriorAlgebra_map_mem _ j y)⟩)
    (fun x₁ x₂ y ↦ Subtype.ext (by simp [map_add, add_mul]))
    (fun r x y ↦ Subtype.ext (by simp [map_smul]))
    (fun x y₁ y₂ ↦ Subtype.ext (by simp [map_add, mul_add]))
    (fun r x y ↦ Subtype.ext (by simp [map_smul]))

private noncomputable def ttSpaceProdPiece (w b : ℕ) (a : Fin (b + 1))
    (q₁ : TTIdx a.1) (q₂ : TTIdx (b - a.1)) :
    (((⋀[K]^q₁.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^q₁.1.2.1 (Fin w → K))) ⊗[K]
      ((⋀[K]^q₂.1.1.1 (Fin 1 → K)) ⊗[K] (⋀[K]^q₂.1.2.1 (Fin 1 → K)))) →ₗ[K]
      TTSpace K (w + 1) b :=
  let qSum : TTIdx b :=
    ⟨(⟨q₁.1.1.1 + q₂.1.1.1, by
          have ha := a.2; have h1 := q₁.2; have h2 := q₂.2; omega⟩,
      ⟨q₁.1.2.1 + q₂.1.2.1, by
          have ha := a.2; have h1 := q₁.2; have h2 := q₂.2; omega⟩),
     by dsimp only; have ha := a.2; have h1 := q₁.2; have h2 := q₂.2; omega⟩
  ((-1 : K) ^ (q₁.1.2.1 * q₂.1.1.1)) •
    ((LinearMap.single K
      (fun r : TTIdx b ↦
        (⋀[K]^r.1.1.1 (Fin (w + 1) → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin (w + 1) → K))) qSum).comp
      ((TensorProduct.map (TensorProduct.lift (ttExtMul w q₁.1.1.1 q₂.1.1.1))
        (TensorProduct.lift (ttExtMul w q₁.1.2.1 q₂.1.2.1))).comp
        (TensorProduct.tensorTensorTensorComm K _ _ _ _).toLinearMap))

private noncomputable def ttSpaceProdMap (w b : ℕ) :
    (∀ a : Fin (b + 1), TTSpace K w a.1 ⊗[K] TTSpace K 1 (b - a.1)) →ₗ[K] TTSpace K (w + 1) b :=
  ∑ a : Fin (b + 1),
    (∑ q₁ : TTIdx a.1, ∑ q₂ : TTIdx (b - a.1),
      (ttSpaceProdPiece w b a q₁ q₂).comp
        (TensorProduct.map (LinearMap.proj q₁) (LinearMap.proj q₂))).comp (LinearMap.proj a)

omit [CharP K 3] in
private lemma ttSpaceProdMap_single_tmul (w b : ℕ) (a : Fin (b + 1))
    (q₁ : TTIdx a.1) (q₂ : TTIdx (b - a.1))
    (x₁ : ⋀[K]^q₁.1.1.1 (Fin w → K)) (x₂ : ⋀[K]^q₁.1.2.1 (Fin w → K))
    (y₁ : ⋀[K]^q₂.1.1.1 (Fin 1 → K)) (y₂ : ⋀[K]^q₂.1.2.1 (Fin 1 → K)) :
    ttSpaceProdMap (K := K) w b
        (LinearMap.single K (fun k : Fin (b + 1) ↦ TTSpace K w k.1 ⊗[K] TTSpace K 1 (b - k.1)) a
          (LinearMap.single K
            (fun r : TTIdx a.1 ↦ (⋀[K]^r.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin w → K)))
            q₁ (x₁ ⊗ₜ[K] x₂) ⊗ₜ[K]
           LinearMap.single K
            (fun r : TTIdx (b - a.1) ↦
              (⋀[K]^r.1.1.1 (Fin 1 → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin 1 → K)))
            q₂ (y₁ ⊗ₜ[K] y₂))) =
      ((-1 : K) ^ (q₁.1.2.1 * q₂.1.1.1)) •
        LinearMap.single K
          (fun r : TTIdx b ↦
            (⋀[K]^r.1.1.1 (Fin (w + 1) → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin (w + 1) → K)))
          ⟨(⟨q₁.1.1.1 + q₂.1.1.1, by
                have _ha := a.2; have _h1 := q₁.2; have _h2 := q₂.2; omega⟩,
            ⟨q₁.1.2.1 + q₂.1.2.1, by
                have _ha := a.2; have _h1 := q₁.2; have _h2 := q₂.2; omega⟩),
           by dsimp only; have _ha := a.2; have _h1 := q₁.2; have _h2 := q₂.2; omega⟩
          (ttExtMul w q₁.1.1.1 q₂.1.1.1 x₁ y₁ ⊗ₜ[K] ttExtMul w q₁.1.2.1 q₂.1.2.1 x₂ y₂) := by
  dsimp only [ttSpaceProdMap]
  rw [LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
      Pi.single_eq_same, LinearMap.sum_apply]
    rw [Finset.sum_eq_single q₁]
    · rw [Finset.sum_eq_single q₂]
      · simp [ttSpaceProdPiece]
      · intro r₂ _ hr₂
        simp [TensorProduct.map_tmul, Pi.single_eq_of_ne hr₂]
      · intro h; exact absurd (Finset.mem_univ q₂) h
    · intro r₁ _ hr₁
      refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
      simp [TensorProduct.map_tmul, Pi.single_eq_of_ne hr₁]
    · intro h; exact absurd (Finset.mem_univ q₁) h
  · intro k _ hka; simp [Pi.single_eq_of_ne hka]
  · intro h; exact absurd (Finset.mem_univ a) h

omit [CharP K 3] in
private lemma ttSpaceProdMap_bijective (w b : ℕ) :
    Function.Bijective (ttSpaceProdMap (K := K) w b) := by
  have hsurj : Function.Surjective (ttSpaceProdMap (K := K) w b) := by
    refine surjective_of_pi_equiv_tmul
      (fun q : TTIdx b ↦ ttExtProdEquiv (K := K) w q.1.1.1)
      (fun q : TTIdx b ↦ ttExtProdEquiv (K := K) w q.1.2.1)
      (ttSpaceProdMap (K := K) w b) ?_
    intro q i₁ i₂ x₁ y₁ x₂ y₂
    let a : Fin (b + 1) :=
      ⟨i₁.1 + 3 * i₂.1, by have hq := q.2; have h1 := i₁.2; have h2 := i₂.2; omega⟩
    let q₁ : TTIdx a.1 :=
      ⟨(⟨i₁.1, by dsimp only [a]; omega⟩, ⟨i₂.1, by dsimp only [a]; omega⟩), rfl⟩
    let q₂ : TTIdx (b - a.1) :=
      ⟨(⟨q.1.1.1 - i₁.1, by
            dsimp only [a]; have hq := q.2; have h1 := i₁.2; have h2 := i₂.2; omega⟩,
        ⟨q.1.2.1 - i₂.1, by
            dsimp only [a]; have hq := q.2; have h1 := i₁.2; have h2 := i₂.2; omega⟩),
       by dsimp only [a]; have hq := q.2; have h1 := i₁.2; have h2 := i₂.2; omega⟩
    let sgn : K := (-1 : K) ^ (i₂.1 * (q.1.1.1 - i₁.1))
    refine ⟨sgn • LinearMap.single K
        (fun k : Fin (b + 1) ↦ TTSpace K w k.1 ⊗[K] TTSpace K 1 (b - k.1)) a
        (LinearMap.single K
          (fun r : TTIdx a.1 ↦ (⋀[K]^r.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin w → K)))
          q₁ (x₁ ⊗ₜ[K] x₂) ⊗ₜ[K]
         LinearMap.single K
          (fun r : TTIdx (b - a.1) ↦
            (⋀[K]^r.1.1.1 (Fin 1 → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin 1 → K)))
          q₂ (y₁ ⊗ₜ[K] y₂)), ?_⟩
    rw [map_smul, ttSpaceProdMap_single_tmul, smul_smul]
    have hsgn : sgn * (-1 : K) ^ (q₁.1.2.1 * q₂.1.1.1) = 1 := by
      dsimp only [sgn, q₁, q₂]
      rw [← mul_pow]; norm_num
    rw [hsgn, one_smul]
    refine ttSpace_single_eq ?_ _ _ _ _ ?_ ?_
    · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · change i₁.1 + (q.1.1.1 - i₁.1) = q.1.1.1; have := i₁.2; omega
      · change i₂.1 + (q.1.2.1 - i₂.1) = q.1.2.1; have := i₂.2; omega
    · exact (ttExtProdEquiv_single_coe w q.1.1.1 i₁ x₁ y₁).symm
    · exact (ttExtProdEquiv_single_coe w q.1.2.1 i₂ x₂ y₂).symm
  have hfin : finrank K (∀ a : Fin (b + 1), TTSpace K w a.1 ⊗[K] TTSpace K 1 (b - a.1)) =
      finrank K (TTSpace K (w + 1) b) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    have hL : (∑ a : Fin (b + 1), finrank K (TTSpace K w a.1 ⊗[K] TTSpace K 1 (b - a.1))) =
        ∑ s : (Σ a : Fin (b + 1), TTIdx a.1 × TTIdx (b - a.1)),
          finrank K (⋀[K]^s.2.1.1.1.1 (Fin w → K)) * finrank K (⋀[K]^s.2.1.1.2.1 (Fin w → K)) *
          (finrank K (⋀[K]^s.2.2.1.1.1 (Fin 1 → K)) *
            finrank K (⋀[K]^s.2.2.1.2.1 (Fin 1 → K))) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct]
    have hR : (∑ q : TTIdx b,
          finrank K ((⋀[K]^q.1.1.1 (Fin (w + 1) → K)) ⊗[K] (⋀[K]^q.1.2.1 (Fin (w + 1) → K)))) =
        ∑ t : (Σ q : TTIdx b, Fin (q.1.1.1 + 1) × Fin (q.1.2.1 + 1)),
          finrank K (⋀[K]^t.2.1.1 (Fin w → K)) *
            finrank K (⋀[K]^(t.1.1.1.1 - t.2.1.1) (Fin 1 → K)) *
          (finrank K (⋀[K]^t.2.2.1 (Fin w → K)) *
            finrank K (⋀[K]^(t.1.1.2.1 - t.2.2.1) (Fin 1 → K))) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Module.finrank_tensorProduct, ← (ttExtProdEquiv (K := K) w q.1.1.1).finrank_eq,
        ← (ttExtProdEquiv (K := K) w q.1.2.1).finrank_eq, Module.finrank_pi_fintype,
        Module.finrank_pi_fintype, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct]
    rw [hL, hR]
    refine Fintype.sum_equiv (ttIdxEquiv b) _ _ fun s ↦ ?_
    rcases s with ⟨a, q₁, q₂⟩
    simp only [exteriorPower.finrank_eq, finrank_fin_fun]
    change w.choose q₁.1.1.1 * w.choose q₁.1.2.1 * (Nat.choose 1 q₂.1.1.1 * Nat.choose 1 q₂.1.2.1) =
      w.choose q₁.1.1.1 * Nat.choose 1 (q₁.1.1.1 + q₂.1.1.1 - q₁.1.1.1) *
        (w.choose q₁.1.2.1 * Nat.choose 1 (q₁.1.2.1 + q₂.1.2.1 - q₁.1.2.1))
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

private noncomputable def ttSpaceProdEquiv (w b : ℕ) :
    (∀ a : Fin (b + 1), TTSpace K w a.1 ⊗[K] TTSpace K 1 (b - a.1)) ≃ₗ[K] TTSpace K (w + 1) b :=
  LinearEquiv.ofBijective (ttSpaceProdMap w b) (ttSpaceProdMap_bijective w b)

omit [CharP K 3] in
private lemma ttExtMul_coe (w i j : ℕ) (x : ⋀[K]^i (Fin w → K)) (y : ⋀[K]^j (Fin 1 → K)) :
    (ttExtMul (K := K) w i j x y : ExteriorAlgebra K (Fin (w + 1) → K)) =
      ExteriorAlgebra.map (finSuccInl w) x.1 * ExteriorAlgebra.map (finSuccInr w) y.1 := rfl

omit [CharP K 3] in
private lemma ttExtMul_map_inl (w i j : ℕ) (x : ⋀[K]^i (Fin w → K)) (y : ⋀[K]^j (Fin 1 → K)) :
    ExteriorAlgebra.map (LinearMap.inl K (Fin (w + 1) → K) (Fin (w + 1) → K))
        (ttExtMul w i j x y).1 =
      ExteriorAlgebra.map (LinearMap.prodMap (finSuccInl w) (finSuccInl w))
        (ExteriorAlgebra.map (LinearMap.inl K (Fin w → K) (Fin w → K)) x.1) *
      ExteriorAlgebra.map (LinearMap.prodMap (finSuccInr w) (finSuccInr w))
        (ExteriorAlgebra.map (LinearMap.inl K (Fin 1 → K) (Fin 1 → K)) y.1) := by
  rw [ttExtMul_coe, map_mul]
  congr 1
  · rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map]
    congr 2; apply LinearMap.ext; intro _; ext <;> simp
  · rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map]
    congr 2; apply LinearMap.ext; intro _; ext <;> simp

omit [CharP K 3] in
private lemma ttExtMul_map_inr (w i j : ℕ) (x : ⋀[K]^i (Fin w → K)) (y : ⋀[K]^j (Fin 1 → K)) :
    ExteriorAlgebra.map (LinearMap.inr K (Fin (w + 1) → K) (Fin (w + 1) → K))
        (ttExtMul w i j x y).1 =
      ExteriorAlgebra.map (LinearMap.prodMap (finSuccInl w) (finSuccInl w))
        (ExteriorAlgebra.map (LinearMap.inr K (Fin w → K) (Fin w → K)) x.1) *
      ExteriorAlgebra.map (LinearMap.prodMap (finSuccInr w) (finSuccInr w))
        (ExteriorAlgebra.map (LinearMap.inr K (Fin 1 → K) (Fin 1 → K)) y.1) := by
  rw [ttExtMul_coe, map_mul]
  congr 1
  · rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map]
    congr 2; apply LinearMap.ext; intro _; ext <;> simp
  · rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map]
    congr 2; apply LinearMap.ext; intro _; ext <;> simp

private lemma ttPsi_prod_mul_single (w b : ℕ) (a : Fin (b + 1))
    (q₁ : TTIdx a.1) (q₂ : TTIdx (b - a.1))
    (x₁ : ⋀[K]^q₁.1.1.1 (Fin w → K)) (x₂ : ⋀[K]^q₁.1.2.1 (Fin w → K))
    (y₁ : ⋀[K]^q₂.1.1.1 (Fin 1 → K)) (y₂ : ⋀[K]^q₂.1.2.1 (Fin 1 → K)) :
    ttPsi (K := K) (w + 1) b (ttSpaceProdMap w b
        (LinearMap.single K (fun k : Fin (b + 1) ↦ TTSpace K w k.1 ⊗[K] TTSpace K 1 (b - k.1)) a
          (LinearMap.single K
            (fun r : TTIdx a.1 ↦ (⋀[K]^r.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin w → K)))
            q₁ (x₁ ⊗ₜ[K] x₂) ⊗ₜ[K]
           LinearMap.single K
            (fun r : TTIdx (b - a.1) ↦
              (⋀[K]^r.1.1.1 (Fin 1 → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin 1 → K)))
            q₂ (y₁ ⊗ₜ[K] y₂)))) =
      Ver3Alg.map (PR := ttPAlg w) (PS := ttPAlg (w + 1))
        (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInl w)))
        (ttPAlg_comm_rTensor (finSuccInl w))
        (ttPsi w a.1 (LinearMap.single K
          (fun r : TTIdx a.1 ↦ (⋀[K]^r.1.1.1 (Fin w → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin w → K)))
          q₁ (x₁ ⊗ₜ[K] x₂))) *
      Ver3Alg.map (PR := ttPAlg 1) (PS := ttPAlg (w + 1))
        (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInr w)))
        (ttPAlg_comm_rTensor (finSuccInr w))
        (ttPsi 1 (b - a.1) (LinearMap.single K
          (fun r : TTIdx (b - a.1) ↦
            (⋀[K]^r.1.1.1 (Fin 1 → K)) ⊗[K] (⋀[K]^r.1.2.1 (Fin 1 → K)))
          q₂ (y₁ ⊗ₜ[K] y₂))) := by
  rw [ttSpaceProdMap_single_tmul, map_smul, ttPsi_single, ttPsi_single, ttPsi_single,
    ttPairMap_tmul, ttPairMap_tmul, ttPairMap_tmul,
    ttAlgHom_natural (finSuccInl w) (finSuccInl_entry_cube w),
    ttAlgHom_natural (finSuccInr w) (finSuccInr_entry_cube w),
    ← map_mul, ← map_smul]
  congr 1
  have hcomm := exteriorAlgebra_mul_anticomm
    (K := K) (M := (Fin (w + 1) → K) × (Fin (w + 1) → K))
    (a := q₁.1.2.1) (b := q₂.1.1.1)
    ⟨ExteriorAlgebra.map (LinearMap.prodMap (finSuccInl w) (finSuccInl w))
      (ExteriorAlgebra.map (LinearMap.inr K (Fin w → K) (Fin w → K)) x₂.1),
      exteriorAlgebra_map_mem _ _ ⟨_, exteriorAlgebra_map_mem _ _ x₂⟩⟩
    ⟨ExteriorAlgebra.map (LinearMap.prodMap (finSuccInr w) (finSuccInr w))
      (ExteriorAlgebra.map (LinearMap.inl K (Fin 1 → K) (Fin 1 → K)) y₁.1),
      exteriorAlgebra_map_mem _ _ ⟨_, exteriorAlgebra_map_mem _ _ y₁⟩⟩
  rw [ttExtMul_map_inl, ttExtMul_map_inr, map_mul, map_mul]
  set A1 := ExteriorAlgebra.map (LinearMap.prodMap (finSuccInl w) (finSuccInl w))
      (ExteriorAlgebra.map (LinearMap.inl K (Fin w → K) (Fin w → K)) x₁.1)
  set B1 := ExteriorAlgebra.map (LinearMap.prodMap (finSuccInr w) (finSuccInr w))
      (ExteriorAlgebra.map (LinearMap.inl K (Fin 1 → K) (Fin 1 → K)) y₁.1)
  set A2 := ExteriorAlgebra.map (LinearMap.prodMap (finSuccInl w) (finSuccInl w))
      (ExteriorAlgebra.map (LinearMap.inr K (Fin w → K) (Fin w → K)) x₂.1)
  set B2 := ExteriorAlgebra.map (LinearMap.prodMap (finSuccInr w) (finSuccInr w))
      (ExteriorAlgebra.map (LinearMap.inr K (Fin 1 → K) (Fin 1 → K)) y₂.1)
  have hswap : A2 * B1 = ((-1 : K) ^ (q₁.1.2.1 * q₂.1.1.1)) • (B1 * A2) := by
    rw [hcomm, mul_comm q₂.1.1.1 q₁.1.2.1]
    rcases Nat.even_or_odd (q₁.1.2.1 * q₂.1.1.1) with he | ho
    · simp [he.neg_one_pow]; rfl
    · simp [ho.neg_one_pow, Units.smul_def]; rfl
  calc ((-1 : K) ^ (q₁.1.2.1 * q₂.1.1.1)) • (A1 * B1 * (A2 * B2))
      = A1 * (((-1 : K) ^ (q₁.1.2.1 * q₂.1.1.1)) • (B1 * A2)) * B2 := by
        simp only [mul_assoc, mul_smul_comm, smul_mul_assoc]
    _ = A1 * (A2 * B1) * B2 := by rw [← hswap]
    _ = A1 * A2 * (B1 * B2) := by simp only [mul_assoc]

private lemma ttPsi_prod_mul (w b : ℕ) (a : Fin (b + 1))
    (u : TTSpace K w a.1) (v : TTSpace K 1 (b - a.1)) :
    ttPsi (K := K) (w + 1) b
        (ttSpaceProdEquiv w b (LinearMap.single K
          (fun k : Fin (b + 1) ↦ TTSpace K w k.1 ⊗[K] TTSpace K 1 (b - k.1)) a (u ⊗ₜ[K] v))) =
      Ver3Alg.map (PR := ttPAlg w) (PS := ttPAlg (w + 1))
        (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInl w)))
        (ttPAlg_comm_rTensor (finSuccInl w)) (ttPsi w a.1 u) *
      Ver3Alg.map (PR := ttPAlg 1) (PS := ttPAlg (w + 1))
        (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInr w)))
        (ttPAlg_comm_rTensor (finSuccInr w)) (ttPsi 1 (b - a.1) v) := by
  let L : TTSpace K w a.1 →ₗ[K] TTSpace K 1 (b - a.1) →ₗ[K] Ver3Alg K (ttPAlg (w + 1)) :=
    (TensorProduct.mk K (TTSpace K w a.1) (TTSpace K 1 (b - a.1))).compr₂
      ((ttPsi (w + 1) b).comp ((ttSpaceProdMap w b).comp
        (LinearMap.single K
          (fun k : Fin (b + 1) ↦ TTSpace K w k.1 ⊗[K] TTSpace K 1 (b - k.1)) a)))
  let R : TTSpace K w a.1 →ₗ[K] TTSpace K 1 (b - a.1) →ₗ[K] Ver3Alg K (ttPAlg (w + 1)) :=
    ((LinearMap.mul K (Ver3Alg K (ttPAlg (w + 1)))).comp
      ((Ver3Alg.map (PR := ttPAlg w) (PS := ttPAlg (w + 1))
          (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInl w)))
          (ttPAlg_comm_rTensor (finSuccInl w))).toLinearMap.comp (ttPsi w a.1))).compl₂
      ((Ver3Alg.map (PR := ttPAlg 1) (PS := ttPAlg (w + 1))
          (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInr w)))
          (ttPAlg_comm_rTensor (finSuccInr w))).toLinearMap.comp (ttPsi 1 (b - a.1)))
  change L u v = R u v
  refine eq_on_pi_tmul_of_single L R (fun q₁ q₂ x₁ x₂ y₁ y₂ ↦ ?_) u v
  exact ttPsi_prod_mul_single w b a q₁ q₂ x₁ x₂ y₁ y₂

private noncomputable def ttTruncProdEquiv (w b : ℕ) :
    (∀ i : Fin (b + 1),
      TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) i.1 ⊗[K]
        TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) (b - i.1)) ≃ₗ[K]
      TruncSym K 3 ((Fin (w + 1) → K) ⊗[K] (Fin 2 → K)) b :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eV : (((Fin w → K) ⊗[K] (Fin 2 → K)) × ((Fin 1 → K) ⊗[K] (Fin 2 → K))) ≃ₗ[K]
      ((Fin (w + 1) → K) ⊗[K] (Fin 2 → K)) :=
    (prodTensorRightEquiv (Fin w → K) (Fin 1 → K) (Fin 2 → K)).trans
      (TensorProduct.congr (finSuccEquiv w).symm (LinearEquiv.refl K _))
  (truncSymProdEquiv 3 _ _ b).trans (truncSymMapLinearEquiv 3 b eV)

private lemma ttTruncProdEquiv_D (w b : ℕ)
    (z : ∀ i : Fin (b + 1),
      TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) i.1 ⊗[K]
        TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) (b - i.1)) :
    ttTruncProdEquiv (K := K) w b
        (LinearMap.piMap (fun i : Fin (b + 1) ↦
          tensorDiff (truncSymMap 3 i.1 (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
            (truncSymMap 3 (b - i.1) (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1)) z) =
      (truncSymMap 3 b (1 + LinearMap.lTensor (Fin (w + 1) → K) (shift K 2)) - 1)
        (ttTruncProdEquiv w b z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eV : (((Fin w → K) ⊗[K] (Fin 2 → K)) × ((Fin 1 → K) ⊗[K] (Fin 2 → K))) ≃ₗ[K]
      ((Fin (w + 1) → K) ⊗[K] (Fin 2 → K)) :=
    (prodTensorRightEquiv (Fin w → K) (Fin 1 → K) (Fin 2 → K)).trans
      (TensorProduct.congr (finSuccEquiv w).symm (LinearEquiv.refl K _))
  have heV : ∀ p, eV ((1 + LinearMap.prodMap (LinearMap.lTensor (Fin w → K) (shift K 2))
      (LinearMap.lTensor (Fin 1 → K) (shift K 2))) p) =
      (1 + LinearMap.lTensor (Fin (w + 1) → K) (shift K 2)) (eV p) := by
    rintro ⟨x, y⟩
    have hx : ∀ t : (Fin w → K) ⊗[K] (Fin 2 → K),
        eV ((1 + LinearMap.lTensor (Fin w → K) (shift K 2)) t, 0) =
          (1 + LinearMap.lTensor (Fin (w + 1) → K) (shift K 2)) (eV (t, 0)) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        simp [eV, prodTensorRightEquiv, LinearMap.lTensor_tmul]
      | add t₁ t₂ h₁ h₂ =>
        have hadd : ((1 + LinearMap.lTensor (Fin w → K) (shift K 2)) (t₁ + t₂),
            (0 : (Fin 1 → K) ⊗[K] (Fin 2 → K))) =
            ((1 + LinearMap.lTensor (Fin w → K) (shift K 2)) t₁, 0) +
            ((1 + LinearMap.lTensor (Fin w → K) (shift K 2)) t₂, 0) := by
          ext <;> simp [map_add]
        have hadd0 : (t₁ + t₂, (0 : (Fin 1 → K) ⊗[K] (Fin 2 → K))) = (t₁, 0) + (t₂, 0) := by
          ext <;> simp
        rw [hadd, map_add, h₁, h₂, ← map_add, ← map_add, ← hadd0]
    have hy : ∀ t : (Fin 1 → K) ⊗[K] (Fin 2 → K),
        eV (0, (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) t) =
          (1 + LinearMap.lTensor (Fin (w + 1) → K) (shift K 2)) (eV (0, t)) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        simp [eV, prodTensorRightEquiv, LinearMap.lTensor_tmul]
      | add t₁ t₂ h₁ h₂ =>
        have hadd : ((0 : (Fin w → K) ⊗[K] (Fin 2 → K)),
            (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) (t₁ + t₂)) =
            (0, (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) t₁) +
            (0, (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) t₂) := by
          ext <;> simp [map_add]
        have hadd0 : ((0 : (Fin w → K) ⊗[K] (Fin 2 → K)), t₁ + t₂) = (0, t₁) + (0, t₂) := by
          ext <;> simp
        rw [hadd, map_add, h₁, h₂, ← map_add, ← map_add, ← hadd0]
    have hsplit : (1 + LinearMap.prodMap (LinearMap.lTensor (Fin w → K) (shift K 2))
        (LinearMap.lTensor (Fin 1 → K) (shift K 2))) (x, y) =
        ((1 + LinearMap.lTensor (Fin w → K) (shift K 2)) x, 0) +
        (0, (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) y) := by
      ext <;> simp
    have hxy : (x, y) = (x, 0) + (0, y) := by ext <;> simp
    rw [hsplit, map_add, hx, hy, ← map_add, ← map_add, ← hxy]
  dsimp only [ttTruncProdEquiv, LinearEquiv.trans_apply]
  rw [← truncSymProdEquiv_diff 3 (LinearMap.lTensor (Fin w → K) (shift K 2))
    (LinearMap.lTensor (Fin 1 → K) (shift K 2)) b z]
  apply Subtype.ext
  let w0 := (truncSymProdEquiv 3 ((Fin w → K) ⊗[K] (Fin 2 → K))
    ((Fin 1 → K) ⊗[K] (Fin 2 → K)) b z).1
  change TruncAlg.map (p := 3) eV.toLinearMap
      (TruncAlg.map (p := 3) (1 + LinearMap.prodMap (LinearMap.lTensor (Fin w → K) (shift K 2))
        (LinearMap.lTensor (Fin 1 → K) (shift K 2))) w0 - w0) =
    TruncAlg.map (p := 3) (1 + LinearMap.lTensor (Fin (w + 1) → K) (shift K 2))
      (TruncAlg.map (p := 3) eV.toLinearMap w0) - TruncAlg.map (p := 3) eV.toLinearMap w0
  rw [map_sub]
  congr 1
  calc TruncAlg.map (p := 3) eV.toLinearMap
        (TruncAlg.map (p := 3) (1 + LinearMap.prodMap (LinearMap.lTensor (Fin w → K) (shift K 2))
          (LinearMap.lTensor (Fin 1 → K) (shift K 2))) w0)
      = TruncAlg.map (p := 3) (eV.toLinearMap.comp
          (1 + LinearMap.prodMap (LinearMap.lTensor (Fin w → K) (shift K 2))
            (LinearMap.lTensor (Fin 1 → K) (shift K 2)))) w0 := by
        rw [← AlgHom.comp_apply, ← TruncAlg.map_comp]
    _ = TruncAlg.map (p := 3)
          ((1 + LinearMap.lTensor (Fin (w + 1) → K) (shift K 2)).comp eV.toLinearMap) w0 := by
        congr 2; apply LinearMap.ext; exact heV
    _ = TruncAlg.map (p := 3) (1 + LinearMap.lTensor (Fin (w + 1) → K) (shift K 2))
          (TruncAlg.map (p := 3) eV.toLinearMap w0) := by
        rw [TruncAlg.map_comp, AlgHom.comp_apply]

private lemma ttTruncProdEquiv_single_coe (w b : ℕ) (i : Fin (b + 1))
    (x : TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) i.1)
    (y : TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) (b - i.1)) :
    (ttTruncProdEquiv (K := K) w b
        (LinearMap.single K
          (fun k : Fin (b + 1) ↦
            TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) k.1 ⊗[K]
              TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) (b - k.1)) i (x ⊗ₜ[K] y)) :
        TruncAlg K 3 ((Fin (w + 1) → K) ⊗[K] (Fin 2 → K))) =
      TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInl w)) x.1 *
        TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInr w)) y.1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only [ttTruncProdEquiv, LinearEquiv.trans_apply]
  change TruncAlg.map (p := 3) _
    (truncSymProdEquiv 3 _ _ b
      (LinearMap.single K
        (fun k : Fin (b + 1) ↦
          TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)) k.1 ⊗[K]
            TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) (b - k.1)) i (x ⊗ₜ[K] y))).1 = _
  rw [truncSymProdEquiv_single, map_mul, ← AlgHom.comp_apply, ← TruncAlg.map_comp,
    ← AlgHom.comp_apply, ← TruncAlg.map_comp]
  congr 1
  · congr 2; apply TensorProduct.ext'; intro u v
    simp [prodTensorRightEquiv, finSuccInl, LinearMap.rTensor_tmul]
  · congr 2; apply TensorProduct.ext'; intro u v
    simp [prodTensorRightEquiv, finSuccInr, LinearMap.rTensor_tmul]

private lemma ttHolds_succ (w : ℕ) (ih : ∀ i, TTHolds (K := K) w i) (b : ℕ) :
    TTHolds (K := K) (w + 1) b := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun hb_even ↦ ?_, fun hb_odd ↦ ?_⟩
  · exact gradedTS_prod_even
      (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)))
      (TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)))
      (TruncSym K 3 ((Fin (w + 1) → K) ⊗[K] (Fin 2 → K)))
      (ttPAlg w) (ttPAlg_mem w) (ttPAlg 1) (ttPAlg_mem 1)
      (ttPAlg (w + 1)) (ttPAlg_mem (w + 1))
      (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInl w)))
      (ttPAlg_comm_rTensor (finSuccInl w))
      (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInr w)))
      (ttPAlg_comm_rTensor (finSuccInr w))
      b
      (fun i ↦ truncSymMap 3 i (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
      (ttPAlg_gradedEnd_sub w) (truncSymMap_lTensor_shift2_cube w)
      (fun j ↦ truncSymMap 3 j (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1)
      (ttPAlg_gradedEnd_sub 1) (truncSymMap_lTensor_shift2_cube 1)
      (truncSymMap 3 b (1 + LinearMap.lTensor (Fin (w + 1) → K) (shift K 2)) - 1)
      (ttPAlg_gradedEnd_sub (w + 1) b)
      (ttTruncProdEquiv w b) (ttTruncProdEquiv_D w b) (ttTruncProdEquiv_single_coe w b)
      (ttSpaceProdEquiv w b)
      (ttPsi w) (ttPsi 1) (ttPsi (w + 1) b)
      (ttPsi_isHomog w) (ttPsi_isHomog 1) (ttPsi_prod_mul w b)
      ih ttHolds_one hb_even
  · exact gradedTS_prod_odd
      (TruncSym K 3 ((Fin w → K) ⊗[K] (Fin 2 → K)))
      (TruncSym K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)))
      (TruncSym K 3 ((Fin (w + 1) → K) ⊗[K] (Fin 2 → K)))
      (ttPAlg w) (ttPAlg_mem w) (ttPAlg 1) (ttPAlg_mem 1)
      (ttPAlg (w + 1)) (ttPAlg_mem (w + 1))
      (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInl w)))
      (ttPAlg_comm_rTensor (finSuccInl w))
      (TruncAlg.map (p := 3) (LinearMap.rTensor (Fin 2 → K) (finSuccInr w)))
      (ttPAlg_comm_rTensor (finSuccInr w))
      b
      (fun i ↦ truncSymMap 3 i (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
      (ttPAlg_gradedEnd_sub w) (truncSymMap_lTensor_shift2_cube w)
      (fun j ↦ truncSymMap 3 j (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1)
      (ttPAlg_gradedEnd_sub 1) (truncSymMap_lTensor_shift2_cube 1)
      (truncSymMap 3 b (1 + LinearMap.lTensor (Fin (w + 1) → K) (shift K 2)) - 1)
      (ttPAlg_gradedEnd_sub (w + 1) b)
      (ttTruncProdEquiv w b) (ttTruncProdEquiv_D w b) (ttTruncProdEquiv_single_coe w b)
      (ttSpaceProdEquiv w b)
      (ttPsi w) (ttPsi 1) (ttPsi (w + 1) b)
      (ttPsi_isHomog w) (ttPsi_isHomog 1) (ttPsi_prod_mul w b)
      ih ttHolds_one hb_odd

private lemma ttHolds_all (w : ℕ) : ∀ b, TTHolds (K := K) w b := by
  induction w with
  | zero => exact ttHolds_zero
  | succ w ih => exact ttHolds_succ w ih

/-- **Core Formula `(TT)` at `p = 3` (`J_w`-Equivariant)**:
for every `w, b : ℕ` over any field `K` of characteristic `3`:
- if `Even b`, `F_1(T^b(J_w ⊠ J_2^P)) ≃ₗ[K] ⨁_{b₁ + 3b₂ = b} Λ^{b₁}(J_w) ⊗ Λ^{b₂}(J_w)`
  (`J_w`-equivariantly) and `F_2 = 0`;
- if `Odd b`, `F_2(T^b(J_w ⊠ J_2^P)) ≃ₗ[K] ⨁_{b₁ + 3b₂ = b} Λ^{b₁}(J_w) ⊗ Λ^{b₂}(J_w)`
  (`J_w`-equivariantly) and `F_1 = 0`. -/
theorem bottomLayer_truncSym_tensor_J2_char3 (w b : ℕ) :
    let op : Module.End K (TTSpace K w b) :=
      LinearMap.piMap fun q : TTIdx b ↦
        TensorProduct.map (extMap q.1.1.1 (jordanBlock K w)) (extMap q.1.2.1 (jordanBlock K w))
    (Even b →
      (∃ e : TTSpace K w b ≃ₗ[K]
          BottomLayer
            (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 1,
        ∀ x, e (op x) =
          bottomLayerMap
            (truncSymMap 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
            (truncSymMap 3 b (LinearMap.rTensor (Fin 2 → K) (jordanBlock K w)))
            (commute_truncSymMap_diff (commute_tensor_jordanBlock w 2) b) 1 (e x)) ∧
      finrank K (BottomLayer
        (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 2) = 0) ∧
    (Odd b →
      (∃ e : TTSpace K w b ≃ₗ[K]
          BottomLayer
            (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 2,
        ∀ x, e (op x) =
          bottomLayerMap
            (truncSymMap 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
            (truncSymMap 3 b (LinearMap.rTensor (Fin 2 → K) (jordanBlock K w)))
            (commute_truncSymMap_diff (commute_tensor_jordanBlock w 2) b) 2 (e x)) ∧
      finrank K (BottomLayer
        (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 1) = 0) := by
  intro op
  have hTT := ttHolds_all (K := K) w b
  constructor
  · intro hev
    exact ⟨⟨LinearEquiv.ofBijective (ttLayerMap₁ (K := K) w b) (hTT.1 hev).1,
      linearEquiv_ofBijective_natural (hTT.1 hev).1 (fun x ↦
        (blHom_eq_blMap
            (commute_truncSymMap_diff (commute_tensor_jordanBlock w 2) b) _ 1 _).symm.trans
          (ttLayerMap₁_natural (jordanBlock K w) (jordanBlock_entry_cube w) b x))⟩, (hTT.1 hev).2⟩
  · intro hodd
    exact ⟨⟨LinearEquiv.ofBijective (ttLayerMap₂ (K := K) w b) (hTT.2 hodd).1,
      linearEquiv_ofBijective_natural (hTT.2 hodd).1 (fun x ↦
        (blHom_eq_blMap
            (commute_truncSymMap_diff (commute_tensor_jordanBlock w 2) b) _ 2 _).symm.trans
          (ttLayerMap₂_natural (jordanBlock K w) (jordanBlock_entry_cube w) b x))⟩, (hTT.2 hodd).2⟩

/-- **`(TT)` Layer-Parity Transfer at `p = 3`**:
`P(w)` in all degrees `≤ b` implies `HasLayerParity 3` on `T^b(J_w ⊠ J_2^P)`. -/
theorem hasLayerParity_truncSym_tensor_J2_char3 (w b : ℕ)
    (hP : ∀ k ≤ b, HasParity 3 (extMap k (jordanBlock K w))
      ((k * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity 3
      (truncSymMap 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
      (truncSymMap 3 b (LinearMap.rTensor (Fin 2 → K) (jordanBlock K w)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock w 2) b)
      ((b : ZMod 2) * ((w + 2 : ℕ) : ZMod 2) + 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hTT := bottomLayer_truncSym_tensor_J2_char3 (K := K) w b
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
  have hP_shift : ∀ k ≤ b, HasParity 3 (extMap k (jordanBlock K w))
      ((k : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
    intro k hk
    by_cases hw0 : w = 0
    · subst hw0
      cases k with
      | zero =>
        simpa using hP 0 (Nat.zero_le b)
      | succ k =>
        exact hasParity_of_inIp
          (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by simp) c) _
    · have hpar : ((k * (w - 1) + 1 : ℕ) : ZMod 2) =
          (k : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one,
          Nat.cast_add, Nat.cast_one, sub_eq_add_neg, hneg]
      rw [← hpar]
      exact hP k hk
  have hOpPar : ∀ (ε : ZMod 2),
      (∀ q : TTIdx b, ((q.1.1.1 + q.1.2.1 : ℕ) : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1 = ε) →
      HasParity 3 (LinearMap.piMap fun q : TTIdx b ↦
        TensorProduct.map (extMap q.1.1.1 (jordanBlock K w))
          (extMap q.1.2.1 (jordanBlock K w))) ε := by
    intro ε hε
    refine hasParity_piMap _ fun q ↦ ?_
    have hq1 : q.1.1.1 ≤ b := by have := q.2; omega
    have hq2 : q.1.2.1 ≤ b := by have := q.2; omega
    have hten := hasParity_tensor_unconditional 3 (by decide)
      (isUnipotent_extMap 3 (isUnipotent_jordanBlock K w) q.1.1.1)
      (isUnipotent_extMap 3 (isUnipotent_jordanBlock K w) q.1.2.1)
      (hP_shift q.1.1.1 hq1) (hP_shift q.1.2.1 hq2)
    have hsum : ((q.1.1.1 : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) +
        ((q.1.2.1 : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) + 1 = ε := by
      rw [← hε q, Nat.cast_add q.1.1.1 q.1.2.1]
      generalize (q.1.1.1 : ZMod 2) = a; generalize (q.1.2.1 : ZMod 2) = c
      generalize ((w + 1 : ℕ) : ZMod 2) = u
      fin_cases a <;> fin_cases c <;> fin_cases u <;> rfl
    rwa [hsum] at hten
  intro c' hc1 hcp d hd hne
  have hc2 : c' = 1 ∨ c' = 2 := by omega
  rcases Nat.even_or_odd b with hb_ev | hb_odd
  · obtain ⟨⟨e, he⟩, hF2⟩ := hTT.1 hb_ev
    rcases hc2 with rfl | rfl
    · rw [← blockCount_conj' _ _ e he d] at hne
      have hb_z : (b : ZMod 2) = 0 := by
        obtain ⟨t, rfl⟩ := hb_ev
        rw [Nat.cast_add]; generalize (t : ZMod 2) = z; fin_cases z <;> rfl
      have hpar := hOpPar 1 (fun q ↦ by
        have hevq : Even (q.1.1.1 + q.1.2.1) := by
          obtain ⟨t, ht⟩ := hb_ev; have := q.2; exact ⟨t - q.1.2.1, by omega⟩
        have hqz : ((q.1.1.1 + q.1.2.1 : ℕ) : ZMod 2) = 0 := by
          obtain ⟨s, hs⟩ := hevq; rw [hs, Nat.cast_add]
          generalize (s : ZMod 2) = z; fin_cases z <;> rfl
        rw [hqz, zero_mul, zero_add]) d hd hne
      rw [hpar, hb_z, zero_mul, zero_add, Nat.cast_one, add_assoc, h11, add_zero]
    · have _ : Subsingleton (BottomLayer
          (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 2) :=
        Module.finrank_zero_iff.mp hF2
      exact absurd (blockCount_of_subsingleton _ d) hne
  · obtain ⟨⟨e, he⟩, hF1⟩ := hTT.2 hb_odd
    rcases hc2 with rfl | rfl
    · have _ : Subsingleton (BottomLayer
          (truncSymMap (K := K) 3 b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 1) :=
        Module.finrank_zero_iff.mp hF1
      exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [← blockCount_conj' _ _ e he d] at hne
      have hb_z : (b : ZMod 2) = 1 := by
        obtain ⟨t, rfl⟩ := hb_odd
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2z, zero_mul, zero_add, Nat.cast_one]
      have hpar := hOpPar (w : ZMod 2) (fun q ↦ by
        have hoddq : Odd (q.1.1.1 + q.1.2.1) := by
          obtain ⟨t, ht⟩ := hb_odd; have := q.2; exact ⟨t - q.1.2.1, by omega⟩
        have hqz : ((q.1.1.1 + q.1.2.1 : ℕ) : ZMod 2) = 1 := by
          obtain ⟨s, hs⟩ := hoddq; rw [hs, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2z,
            zero_mul, zero_add, Nat.cast_one]
        rw [hqz, one_mul, Nat.cast_add, Nat.cast_one, add_assoc, h11, add_zero]) d hd hne
      rw [hpar, hb_z, one_mul, Nat.cast_add, Nat.cast_ofNat, h2z, add_zero, add_assoc, h11,
        add_zero, add_zero]

end TTChar3

/-! ### 4. General-`p` Layer Transfers, Simultaneous Char-`3` Level Induction, and Headlines -/

section GeneralPLayerTransfers

variable {K : Type*} [Field K]

private lemma hasParity_one_of_finrank_le_one (p : ℕ) {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {u : Module.End K V} (hu : IsUnipotent u) (hdim : finrank K V ≤ 1) :
    HasParity p u 1 := by
  intro c hc hne
  obtain ⟨m, hm⟩ := hu
  have hc0 : c ≠ 0 := fun h ↦ by subst h; exact hc (dvd_zero p)
  have hcm : c ≤ m := by
    by_contra hgt
    exact hne (blockCount_eq_zero_of_sub_one_pow_eq_zero hm (by omega))
  have hsum := finrank_eq_sum_blockCount_of_pow_eq_zero hm
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero hc0
  have hle : c * blockCount u c ≤ ∑ j ∈ Finset.Icc 1 m, j * blockCount u j :=
    Finset.single_le_sum (f := fun j ↦ j * blockCount u j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨hc_pos, hcm⟩)
  have hbc1 : 1 ≤ blockCount u c := Nat.pos_of_ne_zero hne
  have hc1 : c = 1 := by nlinarith
  rw [hc1, Nat.cast_one]

/-- `c = p`: `HasLayerParity` on `⋀^a(J_w ⊠ J_p^P)` from `HasParity` on `⋀^{a / p}(J_w)`
(for ALL odd primes `p`, ALL `w`, ALL degrees `a`). -/
theorem hasLayerParity_extMap_tensor_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (w a : ℕ)
    (hP : p ∣ a → HasParity p (extMap (a / p) (jordanBlock K w))
      (((a / p) * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity p
      (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
      (extMap a (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w p) a)
      ((a : ZMod 2) * ((w + p : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  have hp_zmod : (p : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hp_odd; rw [ht]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  intro c' hc1 hcp d hd hne
  rw [blockCount_bottomLayer_extMap_jordanBlock_prime p hp_odd w a
    (commute_tensor_jordanBlock w p) hc1 hcp d] at hne
  by_cases hcond : c' = 1 ∧ p ∣ a
  · rcases hcond with ⟨rfl, hpa⟩
    simp only [true_and, hpa, ↓reduceIte] at hne
    have hres := hP hpa d hd hne
    rw [hres]
    rcases hpa with ⟨b, rfl⟩
    rw [Nat.mul_div_cancel_left b hp.pos] at hne ⊢
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    by_cases hw0 : w = 0
    · subst hw0
      by_cases hb0 : b = 0
      · subst hb0; simp [h2]
      · exact absurd (blockCount_extMap_of_finrank_lt (jordanBlock K 0)
          (by rw [finrank_fin_fun]; omega) d) hne
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one,
        Nat.cast_mul, hp_zmod, one_mul, Nat.cast_add, hp_zmod]
      have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
      simp only [sub_eq_add_neg, hneg]
      calc (b : ZMod 2) * ((w : ZMod 2) + 1) + 1
          = (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 + (1 + 1) := by rw [h2, add_zero]
        _ = (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 + 1 + 1 := by ring
  · simp only [hcond, ↓reduceIte] at hne; exact absurd rfl hne

private lemma hasLayerParity_extMap_tensor_c_one_of_sub (p : ℕ) [Fact p.Prime] [CharP K p]
    (w a : ℕ)
    (hP : HasParity p (extMap a (jordanBlock K w)) ((a * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity p
      (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1)
      (extMap a (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w 1) a)
      ((a : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  refine hasLayerParity_extMap_tensor_c_one p w a ?_
  by_cases hw0 : w = 0
  · subst hw0
    cases a with
    | zero => simpa using hP
    | succ a =>
      exact hasParity_of_inIp
        (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by rw [finrank_fin_fun]; omega) c) _
  · have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
    have hpar : ((a * (w - 1) + 1 : ℕ) : ZMod 2) =
        (a : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one,
        Nat.cast_add, Nat.cast_one, sub_eq_add_neg, hneg]
    rwa [← hpar]

end GeneralPLayerTransfers

section Char3CompleteInduction

variable {K : Type*} [Field K] [CharP K 3]

private lemma hasParity_extMap_jordanBlock_le_three_char3 (d a : ℕ) (hd : d ≤ 3) :
    HasParity 3 (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases hd0 : d = 0
  · subst hd0
    cases a with
    | zero =>
      have hdim : finrank K (⋀[K]^0 (Fin 0 → K)) ≤ 1 := by
        rw [exteriorPower.finrank_eq, finrank_fin_fun]; decide
      simpa using hasParity_one_of_finrank_le_one (K := K) 3
        (isUnipotent_extMap 3 (isUnipotent_jordanBlock K 0) 0) hdim
    | succ a =>
      exact hasParity_of_inIp
        (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by rw [finrank_fin_fun]; omega) c) _
  · by_cases ha3 : a < 3
    · exact solve_prop64 3 (by decide) (by omega : 1 ≤ d) ha3
    · by_cases hgt : d < a
      · exact hasParity_of_inIp
          (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by rw [finrank_fin_fun]; omega) c) _
      · have hd3 : d = 3 := by omega
        have ha3' : a = 3 := by omega
        subst hd3; subst ha3'
        have hdim : finrank K (⋀[K]^3 (Fin 3 → K)) ≤ 1 := by
          rw [exteriorPower.finrank_eq, finrank_fin_fun]; decide
        have h1 := hasParity_one_of_finrank_le_one (K := K) 3
          (isUnipotent_extMap 3 (isUnipotent_jordanBlock K 3) 3) hdim
        rw [show ((3 * (3 - 1) + 1 : ℕ) : ZMod 2) = 1 from by decide]
        exact h1

private lemma hasParity_truncSym_jordanBlock_le_three_char3 (d a : ℕ) (hd : d ≤ 3) :
    HasParity 3 (truncSymMap 3 a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hjb : ∀ m, jordanBlock K m = 1 + shift K m := fun m ↦ by
    rw [← jordanBlock_sub_one, add_sub_cancel]
  interval_cases d
  · cases a with
    | zero =>
      have hdim : finrank K (TruncSym K 3 (Fin 0 → K) 0) ≤ 1 := by
        rw [(truncSymZeroEquiv 3 (Fin 0 → K)).finrank_eq, Module.finrank_self]
      simpa using hasParity_one_of_finrank_le_one (K := K) 3
        (isUnipotent_truncSymMap 3 (isUnipotent_jordanBlock K 0) 0) hdim
    | succ a =>
      have _ : Subsingleton (TruncSym K 3 (Fin 0 → K) (a + 1)) :=
        subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
      exact hasParity_of_inIp (fun c _ ↦ blockCount_of_subsingleton _ c) _
  · by_cases ha3 : a < 3
    · have hdim : finrank K (TruncSym K 3 (Fin 1 → K) a) ≤ 1 := by
        rw [finrank_truncSym_eq 3 a (Pi.basisFun K (Fin 1))]
        have hcard : Fintype.card (MonIdxTrunc (Fin 1) 3 a) = 1 := by
          refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ ⟨a, ha3⟩, by simp⟩, fun α ↦ ?_⟩
          apply Subtype.ext; funext i; fin_cases i; apply Fin.ext; simpa using α.2
        omega
      simpa using hasParity_one_of_finrank_le_one (K := K) 3
        (isUnipotent_truncSymMap 3 (isUnipotent_jordanBlock K 1) a) hdim
    · have _ : Subsingleton (TruncSym K 3 (Fin 1 → K) a) :=
        subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
      exact hasParity_of_inIp (fun c _ ↦ blockCount_of_subsingleton _ c) _
  · by_cases ha5 : a < 5
    · interval_cases a
      · have hdim : finrank K (TruncSym K 3 (Fin 2 → K) 0) ≤ 1 := by
          rw [(truncSymZeroEquiv 3 (Fin 2 → K)).finrank_eq, Module.finrank_self]
        simpa using hasParity_one_of_finrank_le_one (K := K) 3
          (isUnipotent_truncSymMap 3 (isUnipotent_jordanBlock K 2) 0) hdim
      · intro c _ hne
        rw [← blockCount_conj' (jordanBlock K 2) (truncSymMap 3 1 (jordanBlock K 2))
          (truncSymOneEquiv 3 (Fin 2 → K))
          (fun v ↦ (truncSymOneEquiv_map 3 (jordanBlock K 2) v).symm) c] at hne
        rw [blockCount_jordanBlock K (by decide : 0 < 2) c] at hne
        have hc2 : c = 2 := by by_contra h; simp [h] at hne
        subst hc2; decide
      · rw [hjb 2]
        have hpow3 : (truncSymMap (K := K) 3 2 (1 + shift K 2) - 1) ^ 3 = 0 :=
          truncSymMap_one_add_sub_one_pow_prime 3 (shift_pow_eq_zero_of_le K (by decide)) 2
        refine hasParity_of_inIp (fun c hc ↦ ?_) _
        have hc0 : c ≠ 0 := fun h ↦ by subst h; exact hc (dvd_zero 3)
        by_cases hgt : 3 < c
        · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hpow3 hgt
        · have hc12 : 1 ≤ c ∧ c ≤ 2 := by
            have hc3 : c ≠ 3 := fun h ↦ by subst h; exact hc (dvd_refl 3)
            omega
          rw [← finrank_bottomLayer_eq_blockCount _ hc12.1]
          exact finrank_bottomLayer_truncSym_J2_two_char3 hc12.1 hc12.2
      · rw [hjb 2]
        have hpow3 : (truncSymMap (K := K) 3 3 (1 + shift K 2) - 1) ^ 3 = 0 :=
          truncSymMap_one_add_sub_one_pow_prime 3 (shift_pow_eq_zero_of_le K (by decide)) 3
        have hF1 : finrank K (BottomLayer (truncSymMap (K := K) 3 3 (1 + shift K 2) - 1) 1) = 0 :=
          truncSym_J2_three_struct_char3.2.1
        intro c hc hne
        have hc0 : c ≠ 0 := fun h ↦ by subst h; exact hc (dvd_zero 3)
        have hcle3 : c ≤ 3 := by
          by_contra hgt
          exact hne (blockCount_eq_zero_of_sub_one_pow_eq_zero hpow3 (by omega))
        have hc3 : c ≠ 3 := fun h ↦ by subst h; exact hc (dvd_refl 3)
        have hc1 : c ≠ 1 := by
          rintro rfl
          rw [← finrank_bottomLayer_eq_blockCount _ le_rfl] at hne
          exact hne hF1
        have hc2 : c = 2 := by omega
        subst hc2; decide
      · rw [hjb 2]
        have hpow3 : (truncSymMap (K := K) 3 4 (1 + shift K 2) - 1) ^ 3 = 0 :=
          truncSymMap_one_add_sub_one_pow_prime 3 (shift_pow_eq_zero_of_le K (by decide)) 4
        have hF2 : finrank K (BottomLayer (truncSymMap (K := K) 3 4 (1 + shift K 2) - 1) 2) = 0 :=
          truncSym_J2_four_struct_char3.2.2.2
        intro c hc hne
        have hc0 : c ≠ 0 := fun h ↦ by subst h; exact hc (dvd_zero 3)
        have hcle3 : c ≤ 3 := by
          by_contra hgt
          exact hne (blockCount_eq_zero_of_sub_one_pow_eq_zero hpow3 (by omega))
        have hc3 : c ≠ 3 := fun h ↦ by subst h; exact hc (dvd_refl 3)
        have hc2 : c ≠ 2 := by
          rintro rfl
          rw [← finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2)] at hne
          exact hne hF2
        have hc1 : c = 1 := by omega
        subst hc1; decide
    · have _ : Subsingleton (TruncSym K 3 (Fin 2 → K) a) :=
        subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
      exact hasParity_of_inIp (fun c _ ↦ blockCount_of_subsingleton _ c) _
  · rw [hjb 3]
    have hpow3 : (truncSymMap (K := K) 3 a (1 + shift K 3) - 1) ^ 3 = 0 :=
      truncSymMap_one_add_sub_one_pow_prime 3 (shift_pow_self K 3) a
    have hF2 : finrank K (BottomLayer (truncSymMap (K := K) 3 a (1 + shift K 3) - 1) 2) = 0 := by
      simpa using finrank_bottomLayer_truncSym_shift_prime (K := K) 3 a (by omega : 1 ≤ 2) le_rfl
    intro c hc hne
    have hc0 : c ≠ 0 := fun h ↦ by subst h; exact hc (dvd_zero 3)
    have hcle3 : c ≤ 3 := by
      by_contra hgt
      exact hne (blockCount_eq_zero_of_sub_one_pow_eq_zero hpow3 (by omega))
    have hc3 : c ≠ 3 := fun h ↦ by subst h; exact hc (dvd_refl 3)
    have hc2 : c ≠ 2 := by
      rintro rfl
      rw [← finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ 2)] at hne
      exact hne hF2
    have hc1 : c = 1 := by omega
    subst hc1
    rw [Nat.cast_add, Nat.cast_mul, show ((3 - 1 : ℕ) : ZMod 2) = 0 from by decide,
      mul_zero, zero_add]

/-- **Simultaneous Level Induction in Characteristic `3`**:
for every level `i : ℕ`, every Jordan block size `d ≤ 3^i` (both even and odd), and every degree
`a : ℕ`, both `⋀^a(J_d)` and `T^a(J_d)` satisfy the full parity law with target
`(a * (d - 1) + 1 : ZMod 2)`. -/
theorem hasParity_extMap_and_truncSym_level_char3 (i : ℕ) :
    ∀ d ≤ 3 ^ i, ∀ a : ℕ,
      HasParity 3 (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) ∧
      HasParity 3 (truncSymMap 3 a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction i with
  | zero =>
    intro d hd a
    exact ⟨hasParity_extMap_jordanBlock_le_three_char3 d a (by omega),
      hasParity_truncSym_jordanBlock_le_three_char3 d a (by omega)⟩
  | succ i ih =>
    intro d hd a
    by_cases hi0 : i = 0
    · subst hi0
      exact ⟨hasParity_extMap_jordanBlock_le_three_char3 d a (by simpa using hd),
        hasParity_truncSym_jordanBlock_le_three_char3 d a (by simpa using hd)⟩
    · by_cases hle : d ≤ 3 ^ i
      · exact ih d hle a
      · have hs_pos : 0 < 3 ^ i := pow_pos (by decide : 0 < 3) i
        have hpow_succ : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ']
        set s := 3 ^ i
        set k := (d - 1) / s
        set r := d - k * s
        have hdm : s * k + (d - 1) % s = d - 1 := Nat.div_add_mod (d - 1) s
        have hmod : (d - 1) % s < s := Nat.mod_lt (d - 1) hs_pos
        have hk1 : 1 ≤ k := Nat.div_pos (by omega) hs_pos
        have hk2 : k ≤ 2 := by
          have hk3 : k < 3 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have hks_le : k * s ≤ d - 1 := by rw [mul_comm]; omega
        have hdkr : k * s + r = d := by omega
        have hrs : r ≤ s := by have : s * k = k * s := mul_comm s k; omega
        have hsr : s - r ≤ s := Nat.sub_le s r
        have hLeftExt : ∀ b ≤ a, HasLayerParity 3
            (extMap b (1 + LinearMap.lTensor (Fin (s - r) → K) (shift K k)) - 1)
            (extMap b (LinearMap.rTensor (Fin k → K) (jordanBlock K (s - r))))
            (commute_extMap_diff (commute_tensor_jordanBlock (s - r) k) b)
            ((b : ZMod 2) * (((s - r) + k : ℕ) : ZMod 2) + 1) := by
          intro b _
          have hk12 : k = 1 ∨ k = 2 := by omega
          rcases hk12 with hk_eq | hk_eq
          · rw [hk_eq]
            exact hasLayerParity_extMap_tensor_c_one_of_sub 3 (s - r) b (ih (s - r) hsr b).1
          · rw [hk_eq]
            exact hasLayerParity_extMap_tensor_J2_char3 (s - r) b (ih (s - r) hsr b).2
        have hRightExt : ∀ b ≤ a, HasLayerParity 3
            (extMap b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
            (extMap b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)))
            (commute_extMap_diff (commute_tensor_jordanBlock r (k + 1)) b)
            ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1) := by
          intro b _
          have hk12 : k = 1 ∨ k = 2 := by omega
          rcases hk12 with hk_eq | hk_eq
          · rw [hk_eq]
            exact hasLayerParity_extMap_tensor_J2_char3 r b (ih r hrs b).2
          · rw [hk_eq]
            exact hasLayerParity_extMap_tensor_prime 3 (by decide) r b fun _ ↦
              (ih r hrs (b / 3)).1
        have hLeftTrunc : ∀ b ≤ a, HasLayerParity 3
            (truncSymMap 3 b (1 + LinearMap.lTensor (Fin (s - r) → K) (shift K k)) - 1)
            (truncSymMap 3 b (LinearMap.rTensor (Fin k → K) (jordanBlock K (s - r))))
            (commute_truncSymMap_diff (commute_tensor_jordanBlock (s - r) k) b)
            ((b : ZMod 2) * (((s - r) + k : ℕ) : ZMod 2) + 1) := by
          intro b _
          have hk12 : k = 1 ∨ k = 2 := by omega
          rcases hk12 with hk_eq | hk_eq
          · rw [hk_eq]
            exact hasLayerParity_truncSym_tensor_one 3 (s - r) b (ih (s - r) hsr b).2
          · rw [hk_eq]
            exact hasLayerParity_truncSym_tensor_J2_char3 (s - r) b fun m _ ↦
              (ih (s - r) hsr m).1
        have hRightTrunc : ∀ b ≤ a, HasLayerParity 3
            (truncSymMap 3 b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
            (truncSymMap 3 b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)))
            (commute_truncSymMap_diff (commute_tensor_jordanBlock r (k + 1)) b)
            ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1) := by
          intro b _
          have hk12 : k = 1 ∨ k = 2 := by omega
          rcases hk12 with hk_eq | hk_eq
          · rw [hk_eq]
            exact hasLayerParity_truncSym_tensor_J2_char3 r b fun m _ ↦ (ih r hrs m).1
          · rw [hk_eq]
            exact hasLayerParity_truncSym_tensor_prime 3 (by decide) r b fun _ ↦
              (ih r hrs (b / 3)).2
        rw [← hdkr]
        exact ⟨hasParity_extMap_jordanBlock_of_layerSplit 3 (by decide) (by omega : 1 ≤ i)
            hk1 (by omega : k ≤ 3 - 1) hrs hLeftExt hRightExt,
          hasParity_truncSym_jordanBlock_of_layerSplit_char3 (by omega : 1 ≤ i)
            hk1 hk2 hrs hLeftTrunc hRightTrunc⟩

/-- **Unconditional Full Parity Law `P(d)` in Characteristic `3`**:
over any field `K` of characteristic `3`, for EVERY Jordan block size `d : ℕ` (both even and odd)
and EVERY exterior degree `a : ℕ`, `⋀^a(J_d)` satisfies `HasParity 3` with parity
`((a * (d - 1) + 1 : ℕ) : ZMod 2)`. -/
theorem hasParity_extMap_jordanBlock_char3_all (d a : ℕ) :
    HasParity 3 (extMap a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) :=
  (hasParity_extMap_and_truncSym_level_char3 d d
    (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))) a).1

/-- **Unconditional Full Parity Law `P_T(d)` for `TruncSym` in Characteristic `3`**:
over any field `K` of characteristic `3`, for EVERY Jordan block size `d : ℕ` (both even and odd)
and EVERY degree `a : ℕ`, `T^a(J_d)` satisfies `HasParity 3` with parity
`((a * (d - 1) + 1 : ℕ) : ZMod 2)`. -/
theorem hasParity_truncSym_jordanBlock_char3_all (d a : ℕ) :
    HasParity 3 (truncSymMap 3 a (jordanBlock K d)) ((a * (d - 1) + 1 : ℕ) : ZMod 2) :=
  (hasParity_extMap_and_truncSym_level_char3 d d
    (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))) a).2

/-- **Unconditional `(B_core)` in Characteristic `3`**:
for every even `d : ℕ` and every `j : ℕ`, `⋀^{3^j}(J_d)` has parity `0` mod `I_3`. -/
theorem bCore_char3_all (d j : ℕ) (hd_even : Even d) :
    HasParity 3 (extMap (3 ^ j) (jordanBlock K d)) 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    have hpos : 0 < 3 ^ j := pow_pos (by decide : 0 < 3) j
    exact hasParity_of_inIp
      (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by rw [finrank_fin_fun]; omega) c) _
  · have hP := hasParity_extMap_jordanBlock_char3_all (K := K) d (3 ^ j)
    have hpar : ((3 ^ j * (d - 1) + 1 : ℕ) : ZMod 2) = 0 := by
      obtain ⟨t, ht⟩ := hd_even
      have h3j : ((3 ^ j : ℕ) : ZMod 2) = 1 := by
        rw [Nat.cast_pow, show ((3 : ℕ) : ZMod 2) = 1 from by decide, one_pow]
      have hd1 : ((d - 1 : ℕ) : ZMod 2) = 1 := by
        rw [show d - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
          show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_mul, zero_add, Nat.cast_one]
      rw [Nat.cast_add, Nat.cast_mul, h3j, hd1, one_mul, Nat.cast_one]
      decide
    rwa [hpar] at hP

/-- **Unconditional Ammon's Conjecture / Multi-Block `solve_thm69` in Characteristic `3`**:
over ANY field `K` of characteristic `3`, for EVERY very even partition `d : Fin k → ℕ`
(`∀ i, Even (d i)`, `2 ≤ ∑ i, d i`), the unipotent operator `u = ⨁ J_{d_i}` satisfies full
exterior parity `(B)`, `n_1(⋀^odd u) = 0`, `2 ≤ n_1(⋀^ev u)`, and `S⁺ ≇ S⁻`. -/
theorem solve_thm69_char3_unconditional {k : ℕ} (d : Fin k → ℕ)
    (hd_even : ∀ i, Even (d i)) (hdim2 : 2 ≤ ∑ i : Fin k, d i) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i ↦ jordanBlock K (d i)
    (∀ r, HasParity 3 (extMap r u) ((r + 1 : ℕ) : ZMod 2)) ∧
    n1 (extOdd u) = 0 ∧
    2 ≤ n1 (extEven u) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K]
        ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  solve_thm69 3 (by decide) d hd_even hdim2 fun i j _ _ ↦
    bCore_char3_all (d i) j (hd_even i)

/-- **Unconditional `(Λ-sdim)` in Characteristic `3`**:
over ANY field `K` of characteristic `3`, every Jordan block `J_d` (even or odd `d : ℕ`) satisfies
`HasLambdaSdim 3 (jordanBlock K d)`. -/
theorem lambda_sdim_char3_all (d : ℕ) : HasLambdaSdim 3 (jordanBlock K d) :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  hasLambdaSdim_of_hasParity 3 (hasParity_extMap_jordanBlock_char3_all d)

end Char3CompleteInduction

end OddPJordan
