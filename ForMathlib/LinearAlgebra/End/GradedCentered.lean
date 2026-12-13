/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.BilinearForm.SelfAdjointLayer
import ForMathlib.LinearAlgebra.End.NilpotentHomology
import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded Endomorphism Bottom Layers, Retract Descent, and Self-Dual Centeredness

1. Graded submodules, subquotients, arbitrary-shift `BottomLayer` gradings, semilinear subquotient
   vanishing, and retract / quasi-retract descent (`DirectSum.IsInternal.map_of_surjective`,
   `Submodule.subquotientGrade_eq_bot_of_injective`, `Module.End.IsCenteredBottomLayer`).
2. Subtraction-free graded nondegeneracy and self-dual centeredness over
   `[AddCommMonoid ι] [IsCancelAdd ι]` (`LinearMap.eq_zero_or_exists_mem_grade_of_mem_range`,
   `LinearMap.Nondegenerate.domRestrict₁₂_of_orthogonal`,
   `LinearMap.BilinForm.isCenteredBottomLayer_of_finrank_le_one`).
-/

open scoped DirectSum

/-! ### Section 1: Graded Submodules, Subquotients, `BottomLayer` Grading, and Retract Descent -/

section GradedSemiring

variable {R M M' ι ι' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M']

section InternalSemiring

variable [DecidableEq ι] {G : ι → Submodule R M} (hG : DirectSum.IsInternal G)
include hG

/-- A homogeneous submodule of an internally graded module inherits an internal grading. -/
theorem DirectSum.IsInternal.submoduleOf_of_iSup_inf_eq {P : Submodule R M}
    (hP : ⨆ d, P ⊓ G d = P) :
    DirectSum.IsInternal (fun d => (G d).submoduleOf P) := by
  let f := DirectSum.coeAddMonoidHom (fun d => (G d).submoduleOf P)
  let emb : (⨁ d, ↥((G d).submoduleOf P)) →+ (⨁ d, ↥(G d)) :=
    DirectSum.map fun d => ⟨⟨fun x => ⟨x.1.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩
  have hemb : ∀ z, DirectSum.coeAddMonoidHom G (emb z) = (f z : M) := fun z =>
    DirectSum.induction_on z (by simp) (fun d x => by simp [emb, f])
      (fun x y hx hy => by simp [map_add, hx, hy])
  refine ⟨fun z₁ z₂ h => ?_, fun ⟨x, hxP⟩ => ?_⟩
  · have hEq : emb z₁ = emb z₂ := hG.1 (by rw [hemb, hemb, h])
    ext d
    exact congrArg (Subtype.val : ↥(G d) → M) (DFunLike.congr_fun hEq d)
  · obtain ⟨z, hz⟩ : ∃ z, (f z : M) = x :=
      Submodule.iSup_induction (fun d => P ⊓ G d) (motive := fun y => ∃ z, (f z : M) = y)
        (hP.symm ▸ hxP) (fun d y hy => ⟨DirectSum.of _ d ⟨⟨y, hy.1⟩, hy.2⟩, by simp [f]⟩)
        ⟨0, by simp⟩ (fun _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => ⟨z₁ + z₂, by simp [map_add, hz₁, hz₂]⟩)
    exact ⟨z, Subtype.ext hz⟩

/-- The intersection of two homogeneous submodules is homogeneous. -/
theorem DirectSum.IsInternal.iSup_inf_inf {P Q : Submodule R M}
    (hP : ⨆ d, P ⊓ G d = P) (hQ : ⨆ d, Q ⊓ G d = Q) :
    ⨆ d, (P ⊓ Q) ⊓ G d = P ⊓ Q := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hG
  have hmem : ∀ (S : Submodule R M), ⨆ d, S ⊓ G d = S →
      ∀ x ∈ S, ∀ d, ((e.symm x) d : M) ∈ S := by
    intro S hS x hx
    refine Submodule.iSup_induction (fun d => S ⊓ G d)
      (motive := fun y => ∀ d, ((e.symm y) d : M) ∈ S) (hS.symm ▸ hx) ?_ (fun _ => by simp)
      (fun _ _ h₁ h₂ d => by simpa [map_add] using add_mem (h₁ d) (h₂ d))
    intro i y hy d
    have hsymm : e.symm y = DirectSum.lof R ι (fun j => ↥(G j)) i ⟨y, hy.2⟩ :=
      e.injective (by
        rw [LinearEquiv.apply_symm_apply]
        exact (DirectSum.coeLinearMap_of G i ⟨y, hy.2⟩).symm)
    rw [hsymm, DirectSum.lof_eq_of]
    rcases eq_or_ne d i with rfl | hdi
    · simpa using hy.1
    · simp [DirectSum.of_eq_of_ne _ _ _ hdi]
  exact hG.iSup_inf_eq_of_component_mem (P ⊓ Q) fun x hx d =>
    ⟨hmem P hP x hx.1 d, hmem Q hQ x hx.2 d⟩

end InternalSemiring

/-- The range of a degree-shifting linear map from a spanning graded family is homogeneous. -/
theorem LinearMap.range_eq_iSup_inf_of_map_le {G : ι → Submodule R M} {G' : ι' → Submodule R M'}
    {σ : ι → ι'} (f : M →ₗ[R] M') (hG : ⨆ d, G d = ⊤) (hf : ∀ d, (G d).map f ≤ G' (σ d)) :
    LinearMap.range f = ⨆ d', LinearMap.range f ⊓ G' d' := by
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  conv_lhs => rw [← Submodule.map_top, ← hG, Submodule.map_iSup]
  refine iSup_le fun d => le_iSup_of_le (σ d) (le_inf ?_ (hf d))
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

section ShiftRange

variable {G : ι → Submodule R M} {N : Module.End R M} {σ : ι → ι}
  (hN : ∀ d, (G d).map N ≤ G (σ d))
include hN

/-- Powers of a `σ`-shifting endomorphism shift grade by `σ^[k]`. -/
theorem Module.End.map_pow_grade_le (k : ℕ) (d : ι) :
    (G d).map (N ^ k) ≤ G (σ^[k] d) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp, Function.iterate_succ_apply']
    exact (Submodule.map_mono ih).trans (hN _)

/-- The range of `N ^ k` is homogeneous for any arbitrary-shift endomorphism `N`. -/
theorem Module.End.iSup_inf_range_pow (hG : ⨆ d, G d = ⊤) (k : ℕ) :
    ⨆ d, LinearMap.range (N ^ k) ⊓ G d = LinearMap.range (N ^ k) :=
  (LinearMap.range_eq_iSup_inf_of_map_le (N ^ k) hG (map_pow_grade_le hN k)).symm

/-- `range (N ^ k)` inherits an internal grading for any arbitrary-shift endomorphism `N`. -/
theorem Module.End.isInternal_range_pow [DecidableEq ι] (hG : DirectSum.IsInternal G) (k : ℕ) :
    DirectSum.IsInternal (fun d => (G d).submoduleOf (LinearMap.range (N ^ k))) :=
  hG.submoduleOf_of_iSup_inf_eq (iSup_inf_range_pow hN hG.submodule_iSup_eq_top k)

end ShiftRange

end GradedSemiring

section GradedRing

variable {R M M' ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- The induced `d`-th graded piece of a subquotient `↥P ⧸ Q.submoduleOf P`. -/
def Submodule.subquotientGrade (G : ι → Submodule R M) (P Q : Submodule R M) (d : ι) :
    Submodule R (↥P ⧸ Q.submoduleOf P) :=
  ((G d).submoduleOf P).map (Q.submoduleOf P).mkQ

/-- The `d`-th graded piece of `BottomLayer N k`. -/
abbrev Module.End.bottomLayerGrade (G : ι → Submodule R M) (N : Module.End R M) (k : ℕ) (d : ι) :
    Submodule R (Module.End.BottomLayer N k) :=
  Submodule.subquotientGrade G (LinearMap.ker N ⊓ LinearMap.range (N ^ k))
    (LinearMap.ker N ⊓ LinearMap.range (N ^ (k + 1))) d

section InternalRing

variable [DecidableEq ι] {G : ι → Submodule R M} (hG : DirectSum.IsInternal G)
include hG

/-- The image of an internal grading under any surjective linear map with homogeneous kernel is an
internal grading. -/
theorem DirectSum.IsInternal.map_of_surjective {f : M →ₗ[R] M'} (hf : Function.Surjective f)
    (hker : ⨆ d, LinearMap.ker f ⊓ G d = LinearMap.ker f) :
    DirectSum.IsInternal (fun d => (G d).map f) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hG.submodule_iSupIndep.map_of_ker_inf_iSup_le f
      (by rw [hG.submodule_iSup_eq_top, inf_top_eq, hker]))
    (by rw [← Submodule.map_iSup, hG.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf])

/-- A subquotient of two homogeneous submodules inherits an internal grading. -/
theorem DirectSum.IsInternal.subquotientGrade {P Q : Submodule R M}
    (hP : ⨆ d, P ⊓ G d = P) (hQ : ⨆ d, Q ⊓ G d = Q) :
    DirectSum.IsInternal (Submodule.subquotientGrade G P Q) :=
  (hG.submoduleOf_of_iSup_inf_eq hP).map_of_surjective (Submodule.mkQ_surjective _) <| by
    rw [Submodule.ker_mkQ]
    refine Submodule.map_injective_of_injective P.injective_subtype ?_
    simp only [Submodule.map_iSup, Submodule.submoduleOf, ← Submodule.comap_inf,
      Submodule.map_comap_subtype]
    simpa [inf_left_comm, inf_assoc] using hG.iSup_inf_inf hP hQ

/-- A retract `r ∘ₗ s = id` whose idempotent `s ∘ₗ r` preserves grade transports an internal
grading to the target module. -/
theorem DirectSum.IsInternal.map_of_retract {s : M' →ₗ[R] M} {r : M →ₗ[R] M'}
    (hrs : r ∘ₗ s = LinearMap.id) (hdeg : ∀ d, (G d).map (s ∘ₗ r) ≤ G d) :
    DirectSum.IsInternal (fun d => (G d).map r) := by
  have hker : LinearMap.ker r = LinearMap.ker (s ∘ₗ r) :=
    (LinearMap.ker_comp_of_ker_eq_bot r (LinearMap.ker_eq_bot.mpr
      (Function.LeftInverse.injective fun y => LinearMap.congr_fun hrs y))).symm
  exact hG.map_of_surjective (fun y => ⟨s y, LinearMap.congr_fun hrs y⟩) <|
    hker ▸ (LinearMap.ker_eq_iSup_inf_of_map_le (s ∘ₗ r) hG.submodule_iSup_eq_top
      hG.submodule_iSupIndep hdeg).symm

section ShiftKer

variable {N : Module.End R M} {σ : ι → ι} (hσ : Function.Injective σ)
  (hN : ∀ d, (G d).map N ≤ G (σ d))
include hσ hN

/-- The kernel of `N ^ k` is homogeneous for any injectively shifting endomorphism `N`. -/
theorem Module.End.iSup_inf_ker_pow (k : ℕ) :
    ⨆ d, LinearMap.ker (N ^ k) ⊓ G d = LinearMap.ker (N ^ k) :=
  (LinearMap.ker_eq_iSup_inf_of_map_le (N ^ k) hG.submodule_iSup_eq_top
    (hG.submodule_iSupIndep.comp (hσ.iterate k)) (map_pow_grade_le hN k)).symm

/-- `ker (N ^ k)` inherits an internal grading for any injectively shifting endomorphism `N`. -/
theorem Module.End.isInternal_ker_pow (k : ℕ) :
    DirectSum.IsInternal (fun d => (G d).submoduleOf (LinearMap.ker (N ^ k))) :=
  hG.submoduleOf_of_iSup_inf_eq (iSup_inf_ker_pow hG hσ hN k)

/-- `BottomLayer N k` inherits an internal grading for any injectively shifting endomorphism `N`. -/
theorem Module.End.isInternal_bottomLayerGrade (k : ℕ) :
    DirectSum.IsInternal (bottomLayerGrade G N k) :=
  hG.subquotientGrade
    (hG.iSup_inf_inf (by simpa using iSup_inf_ker_pow hG hσ hN 1)
      (iSup_inf_range_pow hN hG.submodule_iSup_eq_top k))
    (hG.iSup_inf_inf (by simpa using iSup_inf_ker_pow hG hσ hN 1)
      (iSup_inf_range_pow hN hG.submodule_iSup_eq_top (k + 1)))

end ShiftKer

end InternalRing

/-- Vanishing of a graded subquotient piece descends along any injective semilinear subquotient
map preserving that degree. -/
theorem Submodule.subquotientGrade_eq_bot_of_injective {R' M'' ι' : Type*} [Ring R']
    [AddCommGroup M''] [Module R' M''] {σ : R →+* R'}
    {G : ι → Submodule R M} {G' : ι' → Submodule R' M''}
    {p q : Submodule R M} {p' q' : Submodule R' M''}
    {T : M →ₛₗ[σ] M''} {hp : p ≤ p'.comap T} {hq : p ⊓ q ≤ q'.comap T}
    (hinj : Function.Injective (Submodule.subquotientMap T hp hq))
    {d : ι} {d' : ι'} (hG : G d ≤ (G' d').comap T)
    (hbot : Submodule.subquotientGrade G' p' q' d' = ⊥) :
    Submodule.subquotientGrade G p q d = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨x, hxp⟩, hxG, rfl⟩
  have hmem : Submodule.subquotientMap T hp hq (Submodule.Quotient.mk ⟨x, hxp⟩) ∈
      Submodule.subquotientGrade G' p' q' d' :=
    ⟨⟨T x, hp hxp⟩, hG hxG, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hinj (hmem.trans (map_zero _).symm)

/-- `BottomLayer N k` is centered at center `c` and shift `δ` when every grade `d` with
`2 • d ≠ c + k • δ` vanishes. -/
def Module.End.IsCenteredBottomLayer [AddCommMonoid ι] (G : ι → Submodule R M)
    (N : Module.End R M) (δ c : ι) (k : ℕ) : Prop :=
  ∀ d : ι, 2 • d ≠ c + k • δ → bottomLayerGrade G N k d = ⊥

/-- Centeredness of `BottomLayer` descends along any degree-preserving `SemilinearRetract`. -/
theorem Module.End.IsCenteredBottomLayer.of_retract {R' M'' : Type*} [Ring R']
    [AddCommGroup M''] [Module R' M''] [AddCommMonoid ι]
    {σ : R' →+* R} {σ' : R →+* R'} [RingHomCompTriple σ σ' (RingHom.id R')]
    {G : ι → Submodule R M} {G' : ι → Submodule R' M''}
    {N : Module.End R M} {N' : Module.End R' M''}
    (ret : Module.End.SemilinearRetract (σ := σ) (σ' := σ') N' N)
    (hG : ∀ d, G' d ≤ (G d).comap ret.i) {δ c : ι} {k : ℕ}
    (hc : IsCenteredBottomLayer G N δ c k) :
    IsCenteredBottomLayer G' N' δ c k := fun d hd => by
  have hcomp : (BottomLayer.map ret.intertwine_r k).comp (BottomLayer.map ret.intertwine_i k) =
      LinearMap.id := by
    rw [← BottomLayer.map_comp ret.intertwine_i ret.intertwine_r (by rw [ret.retract]; rfl)]
    simp [ret.retract]
  exact Submodule.subquotientGrade_eq_bot_of_injective
    (Function.LeftInverse.injective fun z => LinearMap.congr_fun hcomp z) (hG d) (hc d hd)

end GradedRing

section QuasiRetract

variable {R M Q ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]
  {proj : M →ₗ[R] Q} {incl : Q →ₗ[R] M} {factor : R}
  (hpi : proj ∘ₗ incl = factor • LinearMap.id) (hfac : IsUnit factor)
include hpi hfac

/-- A quasi-retract `proj ∘ₗ incl = factor • id` with `IsUnit factor` and degree-preserving
`incl ∘ₗ proj` transports an internal grading to `Q`. -/
theorem DirectSum.IsInternal.map_of_quasiRetract [DecidableEq ι] {G : ι → Submodule R M}
    (hG : DirectSum.IsInternal G) (hdeg : ∀ d, (G d).map (incl ∘ₗ proj) ≤ G d) :
    DirectSum.IsInternal (fun d => (G d).map proj) := by
  let r : M →ₗ[R] Q := (↑hfac.unit⁻¹ : R) • proj
  have hrs : r ∘ₗ incl = LinearMap.id := LinearMap.ext fun q => by
    change (↑hfac.unit⁻¹ : R) • ((proj ∘ₗ incl) q) = q
    rw [hpi, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hfac.val_inv_mul, one_smul]
  have hdeg' : ∀ d, (G d).map (incl ∘ₗ r) ≤ G d := fun d _ ⟨x, hx, hx'⟩ => by
    rw [← hx']
    simpa [r, map_smul] using Submodule.smul_mem _ (↑hfac.unit⁻¹ : R) (hdeg d ⟨x, hx, rfl⟩)
  have heq : (fun d => (G d).map r) = fun d => (G d).map proj := funext fun d => le_antisymm
    (fun _ ⟨x, hx, hx'⟩ => ⟨(↑hfac.unit⁻¹ : R) • x, Submodule.smul_mem _ _ hx, by
      simpa [r, map_smul] using hx'⟩)
    (fun _ ⟨x, hx, hx'⟩ => ⟨factor • x, Submodule.smul_mem _ _ hx, by
      simpa [r, map_smul, smul_smul, hfac.val_inv_mul] using hx'⟩)
  exact heq ▸ hG.map_of_retract hrs hdeg'

/-- A quasi-retract `proj ∘ₗ incl = factor • id` (`IsUnit factor`) intertwining `N` and `D`
whose quasi-idempotent `incl ∘ₗ proj` commutes with `N` yields a `SemilinearRetract`. -/
noncomputable def Module.End.SemilinearRetract.ofQuasiRetract {N : Module.End R M}
    {D : Module.End R Q} (hD : proj ∘ₗ N = D ∘ₗ proj)
    (hcomm : (incl ∘ₗ proj) ∘ₗ N = N ∘ₗ (incl ∘ₗ proj)) :
    Module.End.SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R) D N where
  i := incl
  r := (↑hfac.unit⁻¹ : R) • proj
  intertwine_i := LinearMap.ext fun q => by
    have hq : proj (incl ((↑hfac.unit⁻¹ : R) • q)) = q := by
      simpa [LinearMap.comp_apply, smul_smul, hfac.mul_val_inv] using
        LinearMap.congr_fun hpi ((↑hfac.unit⁻¹ : R) • q)
    rw [← hq]
    have h1 := LinearMap.congr_fun hD (incl ((↑hfac.unit⁻¹ : R) • q))
    have h2 := LinearMap.congr_fun hcomm (incl ((↑hfac.unit⁻¹ : R) • q))
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    rw [← h1, h2]
  intertwine_r := LinearMap.ext fun x => by
    simpa [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] using
      congrArg ((↑hfac.unit⁻¹ : R) • ·) (LinearMap.congr_fun hD x)
  retract := LinearMap.ext fun q => by
    change (↑hfac.unit⁻¹ : R) • ((proj ∘ₗ incl) q) = q
    rw [hpi, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hfac.val_inv_mul, one_smul]

/-- Centeredness of `BottomLayer` descends along any degree-preserving quasi-retract. -/
theorem Module.End.IsCenteredBottomLayer.of_quasiRetract [AddCommMonoid ι]
    {G : ι → Submodule R M} {N : Module.End R M} {D : Module.End R Q}
    (hdeg : ∀ d, (G d).map (incl ∘ₗ proj) ≤ G d)
    (hD : proj ∘ₗ N = D ∘ₗ proj) (hcomm : (incl ∘ₗ proj) ∘ₗ N = N ∘ₗ (incl ∘ₗ proj))
    {δ c : ι} {k : ℕ} (hc : IsCenteredBottomLayer G N δ c k) :
    IsCenteredBottomLayer (fun d => (G d).map proj) D δ c k :=
  hc.of_retract (G' := fun d => (G d).map proj)
    (Module.End.SemilinearRetract.ofQuasiRetract hpi hfac hD hcomm)
    fun d _ ⟨x, hx, hx'⟩ => hx' ▸ hdeg d ⟨x, hx, rfl⟩

end QuasiRetract

/-! ### Section 2: Graded Nondegeneracy and Self-Dual `BottomLayer` Centeredness -/

section GradedNondegeneracy

/-- A homogeneous element in the range of an injectively shifting linear map is either `0` or the
image of a homogeneous element in the unique preimage grade. -/
theorem LinearMap.eq_zero_or_exists_mem_grade_of_mem_range {R M M' ι ι' : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    [DecidableEq ι] [DecidableEq ι']
    {G : ι → Submodule R M} (hG : DirectSum.IsInternal G)
    {G' : ι' → Submodule R M'} (hG' : DirectSum.IsInternal G')
    {f : M →ₗ[R] M'} {σ : ι → ι'} (hσ : Function.Injective σ)
    (hf : ∀ i, (G i).map f ≤ G' (σ i)) {d' : ι'} {u : M'}
    (hu : u ∈ LinearMap.range f) (hgd : u ∈ G' d') :
    u = 0 ∨ ∃ i, σ i = d' ∧ ∃ y ∈ G i, f y = u := by
  classical
  let _ := hG.chooseDecomposition G
  let _ := hG'.chooseDecomposition G'
  obtain ⟨w, rfl⟩ := hu
  by_cases hex : ∃ i, σ i = d'
  · obtain ⟨i, rfl⟩ := hex
    refine Or.inr ⟨i, rfl, (DirectSum.decompose G w i : M), (DirectSum.decompose G w i).2, ?_⟩
    have hshift := DirectSum.map_decompose_shift G G' f.toAddMonoidHom σ hσ
      (fun j x hx => hf j ⟨x, hx, rfl⟩) i w
    change f (DirectSum.decompose G w i : M) =
      (DirectSum.decompose G' (f w) (σ i) : M') at hshift
    rwa [DirectSum.decompose_of_mem_same G' hgd] at hshift
  · refine Or.inl ?_
    have hsum : f w =
        ∑ i ∈ (DirectSum.decompose G w).support, f (DirectSum.decompose G w i : M) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose G w]
      rw [map_sum]
    have hcomp := congrArg (fun z : M' => (DirectSum.decomposeAddEquiv G' z d' : M')) hsum
    change (DirectSum.decompose G' (f w) d' : M') = _ at hcomp
    rw [DirectSum.decompose_of_mem_same G' hgd] at hcomp
    refine hcomp.trans ?_
    rw [map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_eq_zero fun i _ =>
      DirectSum.decompose_of_mem_ne G' (hf i ⟨_, (DirectSum.decompose G w i).2, rfl⟩)
        (fun h => hex ⟨i, h⟩)

section SeparatingPairings

variable {R R₁ R₂ M M₁ M₂ ι₁ ι₂ : Type*}
  [CommSemiring R] [AddCommMonoid M] [Module R M]
  [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁]
  [CommSemiring R₂] [AddCommMonoid M₂] [Module R₂ M₂]
  {I₁ : R₁ →+* R} {I₂ : R₂ →+* R} {B : M₁ →ₛₗ[I₁] M₂ →ₛₗ[I₂] M}

/-- Under a left-separating pairing, any submodule orthogonal to a spanning family vanishes. -/
theorem LinearMap.SeparatingLeft.eq_bot_of_iSup_eq_top (hB : B.SeparatingLeft)
    {U : Submodule R₁ M₁} {G₂ : ι₂ → Submodule R₂ M₂} (hG₂ : ⨆ d₂, G₂ d₂ = ⊤)
    (horth : ∀ d₂, ∀ x ∈ U, ∀ y ∈ G₂ d₂, B x y = 0) : U = ⊥ :=
  eq_bot_iff.mpr fun x hx => hB x fun y =>
    Submodule.iSup_induction G₂ (motive := fun y => B x y = 0) (by rw [hG₂]; trivial)
      (fun d₂ y hy => horth d₂ x hx y hy) (map_zero _)
      (fun _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])

/-- Left separation restricts to `(U, G₂ d₂)` when `U` is orthogonal to every other `G₂ j`. -/
theorem LinearMap.SeparatingLeft.domRestrict₁₂_of_iSup_eq_top (hB : B.SeparatingLeft)
    {U : Submodule R₁ M₁} {G₂ : ι₂ → Submodule R₂ M₂} (hG₂ : ⨆ d₂, G₂ d₂ = ⊤) {d₂ : ι₂}
    (horth : ∀ j, j ≠ d₂ → ∀ x ∈ U, ∀ y ∈ G₂ j, B x y = 0) :
    (B.domRestrict₁₂ U (G₂ d₂)).SeparatingLeft := by
  rintro ⟨x, hx⟩ hxy
  apply Subtype.ext
  refine hB x fun y =>
    Submodule.iSup_induction G₂ (motive := fun y => B x y = 0) (by rw [hG₂]; trivial)
      (fun j y hy => ?_) (map_zero _) (fun _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
  rcases eq_or_ne j d₂ with rfl | hj
  · exact hxy ⟨y, hy⟩
  · exact horth j hj x hx y hy

/-- Nondegeneracy restricts to any mutually orthogonal pair `(G₁ d₁, G₂ d₂)`. -/
theorem LinearMap.Nondegenerate.domRestrict₁₂_of_orthogonal (hB : B.Nondegenerate)
    {G₁ : ι₁ → Submodule R₁ M₁} {G₂ : ι₂ → Submodule R₂ M₂}
    (hG₁ : ⨆ d₁, G₁ d₁ = ⊤) (hG₂ : ⨆ d₂, G₂ d₂ = ⊤) {d₁ : ι₁} {d₂ : ι₂}
    (horth₁ : ∀ j₂, j₂ ≠ d₂ → ∀ x ∈ G₁ d₁, ∀ y ∈ G₂ j₂, B x y = 0)
    (horth₂ : ∀ j₁, j₁ ≠ d₁ → ∀ x ∈ G₁ j₁, ∀ y ∈ G₂ d₂, B x y = 0) :
    (B.domRestrict₁₂ (G₁ d₁) (G₂ d₂)).Nondegenerate :=
  ⟨hB.1.domRestrict₁₂_of_iSup_eq_top hG₂ horth₁,
   LinearMap.flip_separatingLeft.mp <|
     (LinearMap.flip_separatingLeft.mpr hB.2).domRestrict₁₂_of_iSup_eq_top hG₁
       fun j₁ hj₁ y hy x hx => horth₂ j₁ hj₁ x hx y hy⟩

end SeparatingPairings

/-- Two disjoint equidimensional subspaces of a space of dimension `≤ 1` vanish. -/
theorem Submodule.eq_bot_of_disjoint_of_finrank_eq_of_le_one {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hfin : Module.finrank K V ≤ 1) {U W : Submodule K V}
    (hdisj : Disjoint U W) (heq : Module.finrank K U = Module.finrank K W) :
    U = ⊥ := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  have hle : Module.finrank K (U ⊔ W : Submodule K V) ≤ Module.finrank K V := Submodule.finrank_le _
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Degree vanishing of `bottomLayerPairing` over `[AddCommMonoid ι] [IsCancelAdd ι]`. -/
theorem LinearMap.bottomLayerPairing_eq_zero_of_ne {R M P ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] {I : R →+* R}
    [AddCommMonoid ι] [IsCancelAdd ι] [DecidableEq ι] {G : ι → Submodule R M}
    (hG : DirectSum.IsInternal G) {B : M →ₗ[R] M →ₛₗ[I] P} {N N' : Module.End R M}
    (he : B.IsAdjointPair B N N') {δ c : ι} (hN' : ∀ d, (G d).map N' ≤ G (d + δ))
    (hBdeg : ∀ d₁ d₂, d₁ + d₂ ≠ c → ∀ x ∈ G d₁, ∀ y ∈ G d₂, B x y = 0)
    {k : ℕ} {d₁ d₂ : ι} (hne : d₁ + d₂ ≠ c + k • δ)
    {x : Module.End.BottomLayer N k} {y : Module.End.BottomLayer N' k}
    (hx : x ∈ Module.End.bottomLayerGrade G N k d₁)
    (hy : y ∈ Module.End.bottomLayerGrade G N' k d₂) :
    B.bottomLayerPairing he k x y = 0 := by
  rcases hx with ⟨⟨u, hu⟩, huG, rfl⟩
  rcases hy with ⟨⟨v, hv⟩, hvG, rfl⟩
  have hN'pow : ∀ d, (G d).map (N' ^ k) ≤ G (d + k • δ) := fun d => by
    have hiter : ∀ n : ℕ, (· + δ)^[n] d = d + n • δ := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih, add_nsmul, one_nsmul, add_assoc]
    simpa [hiter k] using Module.End.map_pow_grade_le (σ := (· + δ)) hN' k d
  rcases LinearMap.eq_zero_or_exists_mem_grade_of_mem_range hG hG (add_left_injective (k • δ))
      hN'pow hv.2 hvG with rfl | ⟨i, hi, w, hwG, rfl⟩
  · change B.bottomLayerPairing he k _ 0 = 0
    simp
  · have hwker : w ∈ LinearMap.ker (N' ^ (k + 1)) := by
      rw [LinearMap.mem_ker, pow_succ', Module.End.mul_apply]
      exact LinearMap.mem_ker.mp hv.1
    change B.bottomLayerPairing he k (Submodule.Quotient.mk ⟨u, hu⟩)
      (Submodule.Quotient.mk ⟨(N' ^ k) w, hv⟩) = 0
    rw [B.bottomLayerPairing_mk_shift he k ⟨u, hu⟩ hwker hv]
    exact hBdeg d₁ i (fun h => hne (by rw [← hi, ← add_assoc, h])) u huG w hwG

section SelfDualCentered

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommMonoid ι] [IsCancelAdd ι] [DecidableEq ι]
  {G : ι → Submodule K V} (hG : DirectSum.IsInternal G)
  {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) {δ c : ι}
  (hBdeg : ∀ d₁ d₂, d₁ + d₂ ≠ c → ∀ x ∈ G d₁, ∀ y ∈ G d₂, B x y = 0)
include hG hB hBdeg

section AdjointGrades

variable {N N' : Module.End K V} (he : B.IsAdjointPair B N N')
  (hN : ∀ d, (G d).map N ≤ G (d + δ)) (hN' : ∀ d, (G d).map N' ≤ G (d + δ))
include he hN hN'

/-- Nondegeneracy of `bottomLayerPairing` on complementary grades `d₁ + d₂ = c + k • δ`. -/
theorem LinearMap.BilinForm.nondegenerate_bottomLayerPairing_grade
    (k : ℕ) {d₁ d₂ : ι} (hd : d₁ + d₂ = c + k • δ) :
    ((B.bottomLayerPairing he k).domRestrict₁₂
      (Module.End.bottomLayerGrade G N k d₁)
      (Module.End.bottomLayerGrade G N' k d₂)).Nondegenerate :=
  (B.nondegenerate_bottomLayerPairing hB he k).domRestrict₁₂_of_orthogonal
    (Module.End.isInternal_bottomLayerGrade hG (add_left_injective δ) hN k).submodule_iSup_eq_top
    (Module.End.isInternal_bottomLayerGrade hG (add_left_injective δ) hN' k).submodule_iSup_eq_top
    (fun _ hj₂ _ hx _ hy => B.bottomLayerPairing_eq_zero_of_ne hG he hN' hBdeg
      (fun h => hj₂ (add_left_cancel (h.trans hd.symm))) hx hy)
    (fun _ hj₁ _ hx _ hy => B.bottomLayerPairing_eq_zero_of_ne hG he hN' hBdeg
      (fun h => hj₁ (add_right_cancel (h.trans hd.symm))) hx hy)

/-- Complementary grades `d₁ + d₂ = c + k • δ` of `BottomLayer N k` and `BottomLayer N' k` have
equal dimension. -/
theorem LinearMap.BilinForm.finrank_bottomLayerGrade_eq
    (k : ℕ) {d₁ d₂ : ι} (hd : d₁ + d₂ = c + k • δ) :
    Module.finrank K (Module.End.bottomLayerGrade G N k d₁) =
      Module.finrank K (Module.End.bottomLayerGrade G N' k d₂) :=
  (B.nondegenerate_bottomLayerPairing_grade hG hB hBdeg he hN hN' k hd).finrank_eq

end AdjointGrades

/-- A self-adjoint shifting endomorphism with `finrank (BottomLayer N k) ≤ 1` is centered. -/
theorem LinearMap.BilinForm.isCenteredBottomLayer_of_finrank_le_one {N : Module.End K V}
    (he : B.IsSelfAdjoint N) (hN : ∀ d, (G d).map N ≤ G (d + δ)) {k : ℕ}
    (hmult : Module.finrank K (Module.End.BottomLayer N k) ≤ 1) :
    Module.End.IsCenteredBottomLayer G N δ c k := fun d hd => by
  have hInt := Module.End.isInternal_bottomLayerGrade hG (add_left_injective δ) hN k
  by_cases hex : ∃ d₂, d + d₂ = c + k • δ
  · obtain ⟨d₂, hd₂⟩ := hex
    have hne : d ≠ d₂ := fun h => hd (by rw [two_nsmul, ← hd₂, h])
    exact Submodule.eq_bot_of_disjoint_of_finrank_eq_of_le_one hmult
      (hInt.submodule_iSupIndep.pairwiseDisjoint hne)
      (B.finrank_bottomLayerGrade_eq hG hB hBdeg he hN hN k hd₂)
  · exact (B.nondegenerate_bottomLayerPairing hB he k).1.eq_bot_of_iSup_eq_top
      hInt.submodule_iSup_eq_top fun d₂ x hx y hy =>
        B.bottomLayerPairing_eq_zero_of_ne hG he hN hBdeg (fun h => hex ⟨d₂, h⟩) hx hy

end SelfDualCentered

end GradedNondegeneracy
