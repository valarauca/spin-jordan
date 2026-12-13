/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanNormalForm
import ForMathlib.LinearAlgebra.ExteriorAlgebra.DerivPower
import ForMathlib.LinearAlgebra.ExteriorAlgebra.ShearLayer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# Graded `BottomLayer` Chain Witnesses and Canonical Exterior-Power Bilinear Pairings

1. **Graded `BottomLayer` functoriality and all-`k` adjoint chain witness:**
   `Module.End.map_bottomLayerGrade_le`, `Module.End.pow_bottomLayerMap_mk_mem_grade`,
   `Module.End.linearIndependent_pow_bottomLayerMap_of_ne_zero`,
   `LinearMap.linearIndependent_pow_bottomLayerMap_of_adjoint`, and the commutative algebra
   Frobenius specialization `LinearMap.linearIndependent_pow_bottomLayerMap_mulLeft`.
2. **Canonical Gram-determinant pairing `exteriorPower.bilinForm`:** functoriality under
   `exteriorPower.map` and `exteriorPower.deriv`, symmetry, bijectivity, minimal-hypothesis
   nondegeneracy (`[Module.Free R N] [Module.Finite R N]` + `Function.Bijective B`), and
   grade-orthogonality at center `a • c`.
3. **Order-reversing basis evaluation and `exteriorPower.reversalBilinForm`:**
   `exteriorPower.bilinForm_basis_apply_of_strictAnti` for arbitrary `[LinearOrder I]`, basis `b`,
   and `StrictAnti` equivalence `τ`, specializing to `exteriorPower.reversalBilinForm R a d`.
-/

open scoped DirectSum TensorProduct

/-! ### Section 1: Graded `BottomLayer` Functoriality and Adjoint Chain Witness -/

/-- Identification `R ≃ₗ[R] span R {q}` whenever `c • q = 0 → c = 0`. -/
noncomputable def Submodule.equivRingOfSpanSingleton {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {q : M} (hq : ∀ c : R, c • q = 0 → c = 0) :
    R ≃ₗ[R] ↥(Submodule.span R ({q} : Set M)) :=
  LinearEquiv.ofBijective
    ({ toFun := fun c => ⟨c • q, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
       map_add' := fun _ _ => Subtype.ext (add_smul _ _ _)
       map_smul' := fun _ _ => Subtype.ext (mul_smul _ _ _) } :
      R →ₗ[R] ↥(Submodule.span R ({q} : Set M)))
    ⟨fun a b hab => sub_eq_zero.mp (hq _ (by
      rw [sub_smul]
      exact sub_eq_zero.mpr (congrArg Subtype.val hab))),
      fun ⟨_, hy⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨c, rfl⟩⟩

theorem Submodule.finrank_span_singleton_of_injective_smul {R M : Type*} [Ring R]
    [StrongRankCondition R] [AddCommGroup M] [Module R M] {q : M}
    (hq : ∀ c : R, c • q = 0 → c = 0) :
    Module.finrank R ↥(Submodule.span R ({q} : Set M)) = 1 := by
  rw [← (Submodule.equivRingOfSpanSingleton hq).finrank_eq, Module.finrank_self]

/-- A linear map `f : M →ₗ[R] N` mapping a generator `q₁` of `S₁ = R ∙ q₁` to a unit multiple
`u • q₂` of a torsion-free generator `q₂` of `S₂ = R ∙ q₂` restricts to `S₁ ≃ₗ[R] S₂`. -/
noncomputable def Submodule.linearEquivOfSpanSingleton {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {S₁ : Submodule R M} {S₂ : Submodule R N} {q₁ : M} {q₂ : N} {f : M →ₗ[R] N} {u : Rˣ}
    (hS₁ : S₁ = Submodule.span R {q₁}) (hS₂ : S₂ = Submodule.span R {q₂})
    (hmaps : ∀ x ∈ S₁, f x ∈ S₂) (hfq : f q₁ = (u : R) • q₂)
    (hq₂ : ∀ c : R, c • q₂ = 0 → c = 0) : ↥S₁ ≃ₗ[R] ↥S₂ :=
  LinearEquiv.ofBijective (f.restrict hmaps)
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ hxy => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hS₁ ▸ hx)
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hS₁ ▸ hy)
      have hval : ((a - b) * (u : R)) • q₂ = 0 := by
        rw [sub_mul, sub_smul, mul_smul, mul_smul, ← hfq, ← map_smul, ← map_smul]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have hab : a = b := sub_eq_zero.mp (u.mul_left_eq_zero.mp (hq₂ _ hval))
      exact Subtype.ext (congrArg (· • q₁) hab),
      fun ⟨_, hy⟩ => by
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hS₂ ▸ hy)
        refine ⟨⟨(b * (↑u⁻¹ : R)) • q₁, hS₁.symm ▸ Submodule.smul_mem _ _
          (Submodule.subset_span rfl)⟩, Subtype.ext ?_⟩
        simp [map_smul, hfq, smul_smul, mul_assoc]⟩

/-- An internal grading on a module spanned by homogeneous elements `q : κ → M` in pairwise
distinct grades `d : κ → ι` has `G (d i) = R ∙ q i` and vanishes outside `Set.range d`. -/
theorem DirectSum.IsInternal.grade_of_span_range {R M ι κ : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [DecidableEq ι] {G : ι → Submodule R M}
    (hG : DirectSum.IsInternal G) {q : κ → M} {d : κ → ι} (hd : Function.Injective d)
    (hq : ∀ i, q i ∈ G (d i)) (hspan : Submodule.span R (Set.range q) = ⊤) :
    (∀ i, G (d i) = Submodule.span R {q i}) ∧ (∀ μ, (∀ i, μ ≠ d i) → G μ = ⊥) := by
  classical
  have hdecomp : ∀ (μ : ι) (z : M) (hz : z ∈ G μ),
      ∃ c : κ →₀ R, DirectSum.of (fun j => ↥(G j)) μ ⟨z, hz⟩ =
        ∑ j ∈ c.support, DirectSum.of (fun k => ↥(G k)) (d j)
          ⟨c j • q j, Submodule.smul_mem _ (c j) (hq j)⟩ := fun μ z hz => by
    have hz' : z ∈ Submodule.span R (Set.range q) := hspan.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := R)).mp hz'
    exact ⟨c, hG.1 (by simp [← hc, Finsupp.sum])⟩
  have hsum_val : ∀ (μ : ι) (s : Finset κ) (f : κ → ⨁ k : ι, ↥(G k)),
      ((∑ j ∈ s, f j) μ : M) = ∑ j ∈ s, ((f j) μ : M) := fun μ s f =>
    Finset.induction_on s (by simp) fun _ _ ha _ => by simp [Finset.sum_insert ha]
  refine ⟨fun i => le_antisymm (fun z hz => ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hq i))),
    fun μ hμ => eq_bot_iff.mpr fun z hz => ?_⟩
  · obtain ⟨c, hc⟩ := hdecomp (d i) z hz
    have hval := congrArg (fun u => (u (d i) : M)) hc
    rw [DirectSum.of_eq_same, hsum_val] at hval
    dsimp only at hval
    by_cases hi : i ∈ c.support
    · rw [Finset.sum_eq_single i (fun j _ hji => by
          rw [DirectSum.of_eq_of_ne _ _ _ (hd.ne hji.symm), ZeroMemClass.coe_zero])
        (fun h => absurd hi h), DirectSum.of_eq_same] at hval
      rw [hval]
      exact Submodule.smul_mem _ (c i) (Submodule.subset_span rfl)
    · rw [Finset.sum_eq_zero fun j hj => by
        rw [DirectSum.of_eq_of_ne _ _ _ (hd.ne fun heq : i = j => hi (heq ▸ hj)),
          ZeroMemClass.coe_zero]] at hval
      rw [hval]
      exact Submodule.zero_mem _
  · obtain ⟨c, hc⟩ := hdecomp μ z hz
    have hval := congrArg (fun u => (u μ : M)) hc
    rw [DirectSum.of_eq_same, hsum_val, Finset.sum_eq_zero fun j _ => by
      rw [DirectSum.of_eq_of_ne _ _ _ (hμ j), ZeroMemClass.coe_zero]] at hval
    exact hval

section GradedBottomLayerRing

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {G : ι → Submodule R M} {e f : Module.End R M}

theorem Module.End.map_bottomLayerGrade_le {σ : ι → ι}
    (hfG : ∀ d, (G d).map f ≤ G (σ d)) (hf : f ∘ₗ e = e ∘ₗ f) (k : ℕ) (d : ι) :
    (Module.End.bottomLayerGrade G e k d).map (Module.End.BottomLayer.map hf k) ≤
      Module.End.bottomLayerGrade G e k (σ d) := by
  rintro _ ⟨_, ⟨⟨u, hu⟩, huG, rfl⟩, rfl⟩
  exact ⟨⟨f u, ⟨mapsTo_ker_pow hf 1 (by simpa using hu.1), mapsTo_range_pow hf k hu.2⟩⟩,
    hfG d ⟨u, huG, rfl⟩, rfl⟩

/-- If `e ^ (k + 1) = 0` and `range (e ^ k)` is spanned by homogeneous elements `v : κ → M` in
pairwise distinct grades `d : κ → ι`, then `bottomLayerGrade G e k (d i) = R ∙ [v i]` and all
other grades vanish. -/
theorem Module.End.bottomLayerGrade_of_range_pow_eq_span {κ : Type*} [AddCommMonoid ι]
    [IsCancelAdd ι] [DecidableEq ι] {δ : ι} {k : ℕ}
    (heG : Module.End.IsGradedShift G e δ) (he0 : e ^ (k + 1) = 0)
    {v : κ → M} {d : κ → ι} (hd : Function.Injective d)
    (hvG : ∀ i, v i ∈ G (d i)) (hrng : LinearMap.range (e ^ k) = Submodule.span R (Set.range v)) :
    let q : κ → Module.End.BottomLayer e k := fun i =>
      Submodule.Quotient.mk ⟨v i,
        ⟨by
          rcases (hrng ▸ Submodule.subset_span ⟨i, rfl⟩ : v i ∈ LinearMap.range (e ^ k)) with
            ⟨w, hw⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, ← hw, ← Module.End.mul_apply, ← pow_succ', he0,
            LinearMap.zero_apply],
        hrng ▸ Submodule.subset_span ⟨i, rfl⟩⟩⟩
    (∀ i, Module.End.bottomLayerGrade G e k (d i) = Submodule.span R {q i}) ∧
      (∀ μ, (∀ i, μ ≠ d i) → Module.End.bottomLayerGrade G e k μ = ⊥) := by
  intro q
  let equivR := Module.End.BottomLayer.equivRangeOfPowEqZero e he0
  have hspan : Submodule.span R (Set.range q) = ⊤ := eq_top_iff.mpr fun z _ => by
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := R)).mp
      (hrng ▸ (equivR z).2 : (equivR z).1 ∈ Submodule.span R (Set.range v))
    rw [show z = c.sum fun i a => a • q i from equivR.injective (Subtype.ext (by
      rw [Finsupp.sum, map_sum, AddSubmonoidClass.coe_finsetSum]
      simp only [LinearEquiv.map_smul, Submodule.coe_smul]
      exact hc.symm)), Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  exact (Module.End.isInternal_bottomLayerGrade heG.isInternal (add_left_injective δ)
    heG.map_le k).grade_of_span_range hd (fun i => ⟨_, hvG i, rfl⟩) hspan

variable [AddCommMonoid ι] {δf μ : ι} {k : ℕ}
  (hfG : ∀ d, (G d).map f ≤ G (d + δf)) (hf : f ∘ₗ e = e ∘ₗ f)
  {u : M} (hu : u ∈ LinearMap.ker e ⊓ LinearMap.range (e ^ k)) (huG : u ∈ G μ)
include hfG huG

theorem Module.End.pow_bottomLayerMap_mk_mem_grade (j : ℕ) :
    (Module.End.BottomLayer.map hf k ^ j) (Submodule.Quotient.mk ⟨u, hu⟩) ∈
      Module.End.bottomLayerGrade G e k (μ + j • δf) := by
  have hiter : (· + δf)^[j] μ = μ + j • δf :=
    Nat.rec (by simp)
      (fun m hm => by rw [Function.iterate_succ_apply', hm, add_assoc, ← succ_nsmul]) j
  exact hiter ▸ Module.End.map_pow_grade_le (Module.End.map_bottomLayerGrade_le hfG hf k) j μ
    ⟨Submodule.Quotient.mk ⟨u, hu⟩, ⟨⟨u, hu⟩, huG, rfl⟩, rfl⟩

theorem Module.End.linearIndependent_pow_bottomLayerMap_of_ne_zero [IsDomain R] [IsCancelAdd ι]
    [DecidableEq ι] {δ₁ : ι} {r : ℕ} [Module.IsTorsionFree R (Module.End.BottomLayer e k)]
    (heG : Module.End.IsGradedShift G e δ₁)
    (hinj : Function.Injective fun j : Fin r => μ + j.1 • δf)
    (hne : ∀ j : Fin r, (Module.End.BottomLayer.map hf k ^ j.1)
      (Submodule.Quotient.mk ⟨u, hu⟩) ≠ 0) :
    LinearIndependent R fun j : Fin r =>
      (Module.End.BottomLayer.map hf k ^ j.1) (Submodule.Quotient.mk ⟨u, hu⟩) :=
  (((Module.End.isInternal_bottomLayerGrade heG.isInternal (add_left_injective δ₁) heG.map_le k
    ).submodule_iSupIndep).comp hinj).linearIndependent _
    (fun j => pow_bottomLayerMap_mk_mem_grade hfG hf hu huG j.1) hne

end GradedBottomLayerRing

section GradedBottomLayerAdjoint

/-- Bundled witness that `(e, e')` and `(f, f')` are commuting `B`-adjoint pairs. -/
structure LinearMap.IsCommutingAdjointPair {R M P : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P] {I : R →+* R}
    (B : M →ₗ[R] M →ₛₗ[I] P) (e e' f f' : Module.End R M) : Prop where
  adj_e : B.IsAdjointPair B e e'
  adj_f : B.IsAdjointPair B f f'
  comm : f ∘ₗ e = e ∘ₗ f
  comm' : f' ∘ₗ e' = e' ∘ₗ f'

variable {R P ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup P] [Module R P]
  [AddCommMonoid ι] [IsCancelAdd ι] [DecidableEq ι] {δ₁ δf μ : ι} {k r : ℕ}

/-- Graded chain linear-independence witness in `BottomLayer e k` (non-vacuous for all `k : ℕ`)
from a single nonvanishing pairing `B ((f ^ (r - 1)) x) y ≠ 0` of commuting adjoint pairs. -/
theorem LinearMap.linearIndependent_pow_bottomLayerMap_of_adjoint {M : Type*} [AddCommGroup M]
    [Module R M] {I : R →+* R} {B : M →ₗ[R] M →ₛₗ[I] P} {G : ι → Submodule R M}
    {e e' f f' : Module.End R M} [Module.IsTorsionFree R (Module.End.BottomLayer e k)]
    (heG : Module.End.IsGradedShift G e δ₁) (hfG : ∀ d, (G d).map f ≤ G (d + δf))
    (hpair : B.IsCommutingAdjointPair e e' f f')
    {x y : M} (hx : x ∈ G μ ⊓ (LinearMap.ker e ⊓ LinearMap.range (e ^ k)))
    (hy : y ∈ LinearMap.ker (e' ^ (k + 1)))
    (hinj : Function.Injective fun j : Fin r => μ + j.1 • δf)
    (hBxy : B ((f ^ (r - 1)) x) y ≠ 0) :
    LinearIndependent R fun j : Fin r =>
      (Module.End.BottomLayer.map hpair.comm k ^ j.1) (Submodule.Quotient.mk ⟨x, hx.2⟩) :=
  Module.End.linearIndependent_pow_bottomLayerMap_of_ne_zero hfG hpair.comm hx.2 hx.1 heG hinj
    fun j => LinearMap.pow_bottomLayerMap_mk_ne_zero_of_adjoint hpair.adj_e hpair.comm k hx.2 hy
      hpair.adj_f hpair.comm' (Nat.le_sub_one_of_lt j.2) hBxy

/-- Commutative algebra Frobenius-pairing specialization of
`LinearMap.linearIndependent_pow_bottomLayerMap_of_adjoint` for all `k : ℕ`. -/
theorem LinearMap.linearIndependent_pow_bottomLayerMap_mulLeft {A : Type*} [Ring A]
    [IsMulCommutative A] [Algebra R A] {G : ι → Submodule R A} {a₁ af : A}
    [Module.IsTorsionFree R (Module.End.BottomLayer (LinearMap.mulLeft R a₁) k)]
    (τ : A →ₗ[R] P) (ha₁G : Module.End.IsGradedShift G (LinearMap.mulLeft R a₁) δ₁)
    (hafG : ∀ d, (G d).map (LinearMap.mulLeft R af) ≤ G (d + δf))
    {x y : A} (hx : x ∈ G μ ⊓ (LinearMap.ker (LinearMap.mulLeft R a₁) ⊓
      LinearMap.range (LinearMap.mulLeft R a₁ ^ k)))
    (hy : a₁ ^ (k + 1) * y = 0)
    (hinj : Function.Injective fun j : Fin r => μ + j.1 • δf)
    (hτ : τ (af ^ (r - 1) * x * y) ≠ 0) :
    LinearIndependent R fun j : Fin r =>
      (Module.End.BottomLayer.map (LinearMap.mulLeft_comp_mulLeft (R := R) a₁ af) k ^ j.1)
        (Submodule.Quotient.mk ⟨x, hx.2⟩) :=
  LinearMap.linearIndependent_pow_bottomLayerMap_of_adjoint ha₁G hafG
    ⟨LinearMap.isSelfAdjoint_mulLeft_compr₂_mul τ a₁,
      LinearMap.isSelfAdjoint_mulLeft_compr₂_mul τ af,
      LinearMap.mulLeft_comp_mulLeft (R := R) a₁ af,
      LinearMap.mulLeft_comp_mulLeft (R := R) a₁ af⟩ hx
    (by simpa [LinearMap.mem_ker, LinearMap.pow_mulLeft] using hy) hinj
    (by simpa [LinearMap.pow_mulLeft] using hτ)

end GradedBottomLayerAdjoint

/-! ### Section 2: Canonical Functorial Gram-Determinant Pairing `exteriorPower.bilinForm` -/

namespace exteriorPower

section BilinForm

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Checking `IsAdjointPair` on `⋀[R]^a` reduces to pure alternating tensors `ιMulti`. -/
theorem isAdjointPair_of_ιMulti (a : ℕ)
    {B : LinearMap.BilinForm R ↥(⋀[R]^a M)} {B' : LinearMap.BilinForm R ↥(⋀[R]^a N)}
    {F : ↥(⋀[R]^a M) →ₗ[R] ↥(⋀[R]^a N)} {G : ↥(⋀[R]^a N) →ₗ[R] ↥(⋀[R]^a M)}
    (h : ∀ u v, B' (F (exteriorPower.ιMulti R a u)) (exteriorPower.ιMulti R a v) =
      B (exteriorPower.ιMulti R a u) (G (exteriorPower.ιMulti R a v))) :
    B.IsAdjointPair B' F G := by
  have heq : B'.compl₁₂ F LinearMap.id = B.compl₁₂ LinearMap.id G :=
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun u =>
      exteriorPower.linearMap_ext <| AlternatingMap.ext fun v => h u v
  exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun heq x) y

/-- Canonical Gram-determinant pairing `⋀[R]^a M × ⋀[R]^a N → R` induced by `B`. -/
noncomputable def bilinForm (a : ℕ) (B : M →ₗ[R] N →ₗ[R] R) :
    ↥(⋀[R]^a M) →ₗ[R] ↥(⋀[R]^a N) →ₗ[R] R :=
  exteriorPower.pairingDual R N a ∘ₗ exteriorPower.map a B

@[simp]
theorem bilinForm_ιMulti (a : ℕ) (B : M →ₗ[R] N →ₗ[R] R) (u : Fin a → M) (v : Fin a → N) :
    bilinForm a B (exteriorPower.ιMulti R a u) (exteriorPower.ιMulti R a v) =
      (Matrix.of fun i j => B (u i) (v j)).det := by
  rw [bilinForm, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
  rfl

theorem bilinForm_flip (a : ℕ) (B : M →ₗ[R] N →ₗ[R] R) :
    (bilinForm a B).flip = bilinForm a B.flip :=
  exteriorPower.linearMap_ext <| AlternatingMap.ext fun v =>
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun u => by
      change bilinForm a B (exteriorPower.ιMulti R a u) (exteriorPower.ιMulti R a v) =
        bilinForm a B.flip (exteriorPower.ιMulti R a v) (exteriorPower.ιMulti R a u)
      rw [bilinForm_ιMulti, bilinForm_ιMulti, ← Matrix.det_transpose]
      rfl

theorem bilinForm_isSymm (a : ℕ) {B : LinearMap.BilinForm R M} (hB : B.IsSymm) :
    (bilinForm a B).IsSymm := by
  have hflip : LinearMap.flip B = B := LinearMap.ext₂ fun x y => hB.eq y x
  exact ⟨fun x y => by
    change (bilinForm a B).flip y x = bilinForm a B y x
    rw [bilinForm_flip, hflip]⟩

theorem bilinForm_isAdjointPair_map (a : ℕ)
    {B : LinearMap.BilinForm R M} {B' : LinearMap.BilinForm R N}
    {f : M →ₗ[R] N} {g : N →ₗ[R] M} (h : B.IsAdjointPair B' f g) :
    (bilinForm a B).IsAdjointPair (bilinForm a B')
      (exteriorPower.map a f) (exteriorPower.map a g) :=
  isAdjointPair_of_ιMulti a fun u v => by
    simp only [exteriorPower.map_apply_ιMulti, bilinForm_ιMulti, Function.comp_apply]
    congr 1
    ext i j
    exact h (u i) (v j)

theorem bilinForm_isAdjointPair_deriv (a : ℕ) {B : LinearMap.BilinForm R M}
    {f g : Module.End R M} (h : B.IsAdjointPair B f g) :
    (bilinForm a B).IsAdjointPair (bilinForm a B)
      (exteriorPower.deriv a f) (exteriorPower.deriv a g) :=
  isAdjointPair_of_ιMulti a fun u v => by
    simp only [exteriorPower.deriv_ιMulti, map_sum, LinearMap.sum_apply, bilinForm_ιMulti,
      Matrix.det_apply]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.smul_sum, ← Finset.smul_sum]
    refine congrArg (Equiv.Perm.sign σ • ·) (Fintype.sum_equiv σ.symm _ _ fun k => ?_)
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = σ.symm k
    · subst hi
      simpa using h (u k) (v (σ.symm k))
    · have hσ : σ i ≠ k := fun hEq => hi (by rw [← hEq, Equiv.symm_apply_apply])
      simp [hi, hσ]

theorem bilinForm_bijective [Module.Free R N] [Module.Finite R N] (a : ℕ)
    {B : M →ₗ[R] N →ₗ[R] R} (hB : Function.Bijective B) :
    Function.Bijective (bilinForm a B) := by
  have hmap : Function.Bijective (exteriorPower.map a B) := by
    have h : exteriorPower.map a B =
        (exteriorPower.mapEquiv a (LinearEquiv.ofBijective B hB)).toLinearMap :=
      (exteriorPower.mapEquiv_toLinearMap a (LinearEquiv.ofBijective B hB)).symm
    rw [h]
    exact (exteriorPower.mapEquiv a (LinearEquiv.ofBijective B hB)).bijective
  exact (exteriorPower.bijective_pairingDual R N a).comp hmap

/-- Nondegeneracy of `exteriorPower.bilinForm a B` requiring only `[Module.Free R N]`,
`[Module.Finite R N]`, and `Function.Bijective B`. -/
theorem bilinForm_nondegenerate [Module.Free R N] [Module.Finite R N] (a : ℕ)
    {B : M →ₗ[R] N →ₗ[R] R} (hB : Function.Bijective B) :
    (bilinForm a B).Nondegenerate := by
  have hbij := bilinForm_bijective a hB
  let e : ↥(⋀[R]^a M) ≃ₗ[R] Module.Dual R ↥(⋀[R]^a N) := LinearEquiv.ofBijective _ hbij
  have : Module.Free R ↥(⋀[R]^a N) := exteriorPower.instFree R a
  have : Module.Finite R ↥(⋀[R]^a N) := exteriorPower.instFinite
  have hflip : (bilinForm a B).flip =
      e.dualMap.toLinearMap ∘ₗ (Module.evalEquiv R ↥(⋀[R]^a N)).toLinearMap :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  refine ⟨LinearMap.separatingLeft_iff_ker_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hbij.1),
    LinearMap.separatingRight_iff_flip_ker_eq_bot.mpr (LinearMap.ker_eq_bot.mpr ?_)⟩
  rw [hflip]
  exact (e.dualMap.bijective.comp (Module.evalEquiv R ↥(⋀[R]^a N)).bijective).1

/-- Grade-orthogonality of `exteriorPower.bilinForm a B` at center `a • c`. -/
theorem bilinForm_grade_orth {ι : Type*} [AddCommMonoid ι] (a : ℕ)
    {G₁ : ι → Submodule R M} {G₂ : ι → Submodule R N} {B : M →ₗ[R] N →ₗ[R] R} {c : ι}
    (hB : ∀ d₁ d₂, d₁ + d₂ ≠ c → ∀ x ∈ G₁ d₁, ∀ y ∈ G₂ d₂, B x y = 0)
    {d₁ d₂ : ι} (hne : d₁ + d₂ ≠ a • c) {x : ↥(⋀[R]^a M)} {y : ↥(⋀[R]^a N)}
    (hx : x ∈ (TensorPower.PermSplitting.exteriorPower R M a).grade G₁ d₁)
    (hy : y ∈ (TensorPower.PermSplitting.exteriorPower R N a).grade G₂ d₂) :
    bilinForm a B x y = 0 := by
  rcases hx with ⟨z₁, hz₁, rfl⟩
  rcases hy with ⟨z₂, hz₂, rfl⟩
  have hstep : (PiTensorProduct.sumGrade (fun _ : Fin a => G₁) d₁).map
      ((bilinForm a B).flip (exteriorPower.fromTensorPower R N a z₂) ∘ₗ
        exteriorPower.fromTensorPower R M a) ≤ ⊥ :=
    (PiTensorProduct.map_sumGrade_le_iff (fun _ : Fin a => G₁) d₁ _ _).mpr fun p hp u hu =>
      ((PiTensorProduct.map_sumGrade_le_iff (fun _ : Fin a => G₂) d₂
        (bilinForm a B (exteriorPower.fromTensorPower R M a (PiTensorProduct.tprod R u)) ∘ₗ
          exteriorPower.fromTensorPower R N a) ⊥).mpr fun q hq v hv => by
        rw [Submodule.mem_bot, LinearMap.comp_apply, exteriorPower.fromTensorPower_tprod,
          exteriorPower.fromTensorPower_tprod, bilinForm_ιMulti, Matrix.det_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hex : ∃ i : Fin a, p (σ i) + q i ≠ c := by
          by_contra hall
          push Not at hall
          apply hne
          calc d₁ + d₂ = (∑ i : Fin a, p (σ i)) + ∑ i : Fin a, q i := by
                rw [Equiv.sum_comp σ p, hp, hq]
            _ = ∑ i : Fin a, (p (σ i) + q i) := (Finset.sum_add_distrib).symm
            _ = a • c := by simp [hall]
        obtain ⟨i, hi⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hB _ _ hi _ (hu (σ i)) _ (hv i)), smul_zero])
        ⟨z₂, hz₂, rfl⟩
  simpa [TensorPower.PermSplitting.exteriorPower] using hstep ⟨z₁, hz₁, rfl⟩

end BilinForm

/-! ### Section 3: Order-Reversing Basis Evaluation and Canonical Reversal Pairing -/

section ReversalPairing

/-- Gram-determinant evaluation on exterior-power basis elements for any linearly ordered basis `b`
and order-reversing equivalence `τ : I ≃ I`. -/
theorem bilinForm_basis_apply_of_strictAnti {R M I : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [LinearOrder I] (a : ℕ) (b : Module.Basis I R M) (τ : I ≃ I) (hτ : StrictAnti τ)
    {B : LinearMap.BilinForm R M} (hB : ∀ i j, B (b i) (b j) = if j = τ i then 1 else 0)
    (s t : Set.powersetCard I a) :
    bilinForm a B (b.exteriorPower a s) (b.exteriorPower a t) =
      if t.1 = s.1.image τ then (Equiv.Perm.sign (Fin.revPerm (n := a)) : R) else 0 := by
  let es := s.1.orderEmbOfFin s.2
  let et := t.1.orderEmbOfFin t.2
  have heval : bilinForm a B (b.exteriorPower a s) (b.exteriorPower a t) =
      (Matrix.of fun i j : Fin a => if et j = τ (es i) then (1 : R) else 0).det := by
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_family, bilinForm_ιMulti]
    congr 1
    ext i j
    exact hB (es i) (et j)
  rw [heval]
  split_ifs with hts
  · have het : ∀ j : Fin a, et j = τ (es j.rev) := fun j => by
      have huniq := Finset.orderEmbOfFin_unique t.2
        (f := fun k : Fin a => τ (es k.rev))
        (fun k => hts ▸ Finset.mem_image_of_mem τ (Finset.orderEmbOfFin_mem s.1 s.2 k.rev))
        fun k₁ k₂ hk => hτ (es.strictMono (Fin.rev_lt_rev.mpr hk))
      exact (congrFun huniq j).symm
    have hmat : (Matrix.of fun i j : Fin a => if et j = τ (es i) then (1 : R) else 0) =
        (1 : Matrix (Fin a) (Fin a) R).submatrix Fin.revPerm id := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
        Fin.revPerm_apply, het j, τ.injective.eq_iff, es.injective.eq_iff]
      exact if_congr (by rw [Fin.rev_eq_iff, eq_comm]) rfl rfl
    rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
  · have hnsub : ¬ s.1.image τ ⊆ t.1 := fun hsub =>
      hts (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ τ.injective, s.2, t.2])).symm
    obtain ⟨x, hx, hxt⟩ := Finset.not_subset.mp hnsub
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' : y ∈ Set.range es := by
      rw [show Set.range es = (s.1 : Set I) from Finset.range_orderEmbOfFin s.1 s.2]
      exact hy
    obtain ⟨i, hi⟩ := hy'
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.of_apply, hi]
    exact ite_eq_right_iff.mpr fun heq => absurd (heq ▸ Finset.orderEmbOfFin_mem t.1 t.2 j) hxt

variable (R : Type*) [CommRing R]

/-- Canonical symmetric nondegenerate reversal bilinear pairing on `⋀[R]^a (Fin d → R)` pairing
basis tuple `s` with `s.image Fin.rev` to `+1`. -/
noncomputable def reversalBilinForm (a d : ℕ) :
    LinearMap.BilinForm R ↥(⋀[R]^a (Fin d → R)) :=
  (Equiv.Perm.sign (Fin.revPerm (n := a)) : R) • bilinForm a (JordanBlock.bilinForm R d)

theorem reversalBilinForm_basis_apply (a d : ℕ) (s t : Set.powersetCard (Fin d) a) :
    reversalBilinForm R a d
      ((Pi.basisFun R (Fin d)).exteriorPower a s) ((Pi.basisFun R (Fin d)).exteriorPower a t) =
      if t.1 = s.1.image Fin.rev then 1 else 0 := by
  have hB : ∀ i j : Fin d, JordanBlock.bilinForm R d
      (Pi.basisFun R (Fin d) i) (Pi.basisFun R (Fin d) j) = if j = Fin.revPerm i then 1 else 0 :=
    fun i j => by
      rw [JordanBlock.bilinForm_apply, Pi.basisFun_apply, Pi.basisFun_apply,
        Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
          (fun h => absurd (Finset.mem_univ _) h)]
      simp [Pi.single_apply, Fin.revPerm_apply, eq_comm]
  rw [reversalBilinForm, LinearMap.smul_apply, LinearMap.smul_apply,
    bilinForm_basis_apply_of_strictAnti a (Pi.basisFun R (Fin d)) Fin.revPerm
      (fun _ _ h => Fin.rev_lt_rev.mpr h) hB]
  change ((Equiv.Perm.sign (Fin.revPerm (n := a)) : ℤ) : R) •
    (if t.1 = s.1.image Fin.rev then ((Equiv.Perm.sign (Fin.revPerm (n := a)) : ℤ) : R) else 0) = _
  split_ifs
  · rw [smul_eq_mul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one]
  · simp

theorem reversalBilinForm_isSymm (a d : ℕ) : (reversalBilinForm R a d).IsSymm :=
  ⟨fun x y => congrArg ((Equiv.Perm.sign (Fin.revPerm (n := a)) : R) • ·)
    ((bilinForm_isSymm a (JordanBlock.bilinForm_isSymm R d)).eq x y)⟩

theorem reversalBilinForm_nondegenerate (a d : ℕ) : (reversalBilinForm R a d).Nondegenerate := by
  have hnd := bilinForm_nondegenerate a (JordanBlock.bilinForm_bijective R d)
  let u : Rˣ := Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign (Fin.revPerm (n := a)))
  exact ⟨fun x hx => hnd.1 x fun y => u.mul_right_eq_zero.mp (by
      simpa [reversalBilinForm, u] using hx y),
    fun y hy => hnd.2 y fun x => u.mul_right_eq_zero.mp (by
      simpa [reversalBilinForm, u] using hy x)⟩

theorem reversalBilinForm_isSelfAdjoint_deriv (a d : ℕ) :
    (reversalBilinForm R a d).IsSelfAdjoint (exteriorPower.deriv a (JordanBlock.shift R d)) :=
  fun x y => congrArg ((Equiv.Perm.sign (Fin.revPerm (n := a)) : R) • ·)
    (bilinForm_isAdjointPair_deriv a (JordanBlock.bilinForm_isSelfAdjoint_shift R d) x y)

theorem reversalBilinForm_isSelfAdjoint_map (a d : ℕ) :
    (reversalBilinForm R a d).IsSelfAdjoint (exteriorPower.map a (JordanBlock.shift R d)) :=
  fun x y => congrArg ((Equiv.Perm.sign (Fin.revPerm (n := a)) : R) • ·)
    (bilinForm_isAdjointPair_map a (JordanBlock.bilinForm_isSelfAdjoint_shift R d) x y)

end ReversalPairing

end exteriorPower
