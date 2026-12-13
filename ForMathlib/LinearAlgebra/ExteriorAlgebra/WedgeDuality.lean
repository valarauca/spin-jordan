/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.MackeyTensor
import ForMathlib.LinearAlgebra.CyclicModule.RegularMatrix
import ForMathlib.LinearAlgebra.ExteriorAlgebra.ShearLayer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Basis-Free Wedge Duality, Exterior Subquotients, and `psl_n` Identification

Over an arbitrary `[CommRing R]`:
* Finitely generated exterior vanishing (`exteriorPower.subsingleton_of_span_eq_top`,
  `exteriorPower.subsingleton_of_finrank_lt`), rank inference (`finrank_eq_of_equiv`), top-degree
  determinant action (`map_top_eq_det_smul`, `map_eq_det_smul_of_equiv`), and `topBasisEquiv`.
* Basis-free wedge duality (`wedgeDualEquiv`, `wedgeDualEndEquiv`), trace/codifferential/naturality
  identities, unconditional `exteriorFEquivPslEnd`, and rank-`(n - 1)` `exteriorFEquivSelfOfSubOne`.
* Module-level nilpotency (`exteriorFMap_sub_one_pow_eq_zero`), determinant identities
  (`det_permEnd`, `det_regularShift`, `JordanBlock.det_of_comm_shift`, `JordanBlock.det_unip`),
  and `psl_n(R)` identifications (`exteriorFRegularEquivPsl`, `exteriorFUnipEquivPsl`).
-/

open scoped TensorProduct
open LinearMap Module Module.End

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `⋀[R]^m M` is subsingleton whenever `M` is spanned by fewer than `m` elements, over any
`[CommRing R]` without `Module.Free`, `Basis`, or `Nontrivial R`. -/
theorem subsingleton_of_span_eq_top {ι : Type*} [Fintype ι] (v : ι → M)
    (hspan : Submodule.span R (Set.range v) = ⊤) {m : ℕ} (hm : Fintype.card ι < m) :
    Subsingleton ↥(⋀[R]^m M) := by
  let f : (Fin (Fintype.card ι) → R) →ₗ[R] M :=
    (Pi.basisFun R (Fin (Fintype.card ι))).constr R (v ∘ (Fintype.equivFin ι).symm)
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Module.Basis.constr_range, Set.range_comp,
      Equiv.range_eq_univ, Set.image_univ, hspan]
  have : IsEmpty (Set.powersetCard (Fin (Fintype.card ι)) m) := ⟨fun s => by
    have hle := Finset.card_le_univ s.1
    rw [Fintype.card_fin, Set.powersetCard.mem_iff.mp s.2] at hle
    omega⟩
  have : Subsingleton ↥(⋀[R]^m (Fin (Fintype.card ι) → R)) :=
    ⟨fun x y => ((Pi.basisFun R (Fin (Fintype.card ι))).exteriorPower m).repr.injective
      (Subsingleton.elim _ _)⟩
  exact (exteriorPower.map_surjective (n := m) hf).subsingleton

/-- Volume form `⋀[R]^n M ≃ₗ[R] R` induced by any finite basis of cardinality `n`. -/
noncomputable def topBasisEquiv {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    {n : ℕ} (hn : Fintype.card κ = n) : ↥(⋀[R]^n M) ≃ₗ[R] R := by
  let b' : Module.Basis (Fin n) R M := b.reindex ((Fintype.equivFin κ).trans (finCongr hn))
  letI : Unique (Set.powersetCard (Fin n) n) :=
    { default := ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (by simp)⟩
      uniq := fun s => Subtype.ext <|
        Finset.eq_univ_of_card s.1 (by simp [Set.powersetCard.mem_iff.mp s.2]) }
  exact (b'.exteriorPower n).equivFun.trans (LinearEquiv.funUnique (Set.powersetCard (Fin n) n) R R)

section FiniteFree

variable [Module.Free R M] [Module.Finite R M]

/-- `⋀[R]^m M` is subsingleton for any finite free module with `Module.finrank R M < m`. -/
theorem subsingleton_of_finrank_lt {m : ℕ} (hm : Module.finrank R M < m) :
    Subsingleton ↥(⋀[R]^m M) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Module.subsingleton R _
  · have : StrongRankCondition R := commRing_strongRankCondition R
    exact subsingleton_of_span_eq_top (Module.finBasis R M) (Module.finBasis R M).span_eq
      (by simpa using hm)

/-- For a nontrivial commutative ring, `1 ≤ n` and `⋀[R]^n M ≃ₗ[R] R` force `finrank R M = n`. -/
theorem finrank_eq_of_equiv [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) (ω : ↥(⋀[R]^n M) ≃ₗ[R] R) :
    Module.finrank R M = n := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  have hchoose : (Module.finrank R M).choose n = 1 := by
    have h1 := Module.finrank_eq_card_basis ((Module.finBasis R M).exteriorPower n)
    rw [ω.finrank_eq, Module.finrank_self] at h1
    have hcard : Fintype.card (Set.powersetCard (Fin (Module.finrank R M)) n) =
        (Module.finrank R M).choose n := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := (· ∈ Finset.powersetCard n Finset.univ))
        fun s => by simp [Set.powersetCard.mem_iff]), Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    exact hcard.symm.trans h1.symm
  rcases lt_trichotomy (Module.finrank R M) n with hlt | heq | hgt
  · exact absurd (Nat.choose_eq_zero_of_lt hlt ▸ hchoose) zero_ne_one
  · exact heq
  · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank R M ≠ 0 by omega)
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [hr', hn', Nat.choose_succ_succ] at hchoose
    simp only [Nat.succ_eq_add_one] at hchoose hr' hn'
    have hc1 := Nat.choose_pos (show n' ≤ r' by omega)
    have hc2 := Nat.choose_pos (show n' + 1 ≤ r' by omega)
    omega

/-- On the top exterior power `⋀[R]^(finrank R M) M`, `exteriorPower.map` acts as `det f • id`. -/
theorem map_top_eq_det_smul (f : Module.End R M) :
    exteriorPower.map (Module.finrank R M) f = LinearMap.det f • LinearMap.id := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R ↥(⋀[R]^(Module.finrank R M) M)
    exact Subsingleton.elim _ _
  · have : StrongRankCondition R := commRing_strongRankCondition R
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    have h := AlternatingMap.congr_fun
      (AlternatingMap.compLinearMap_eq_det_smul (Module.finBasis R M)
        (exteriorPower.ιMulti R (Module.finrank R M)) f) v
    simpa [exteriorPower.map_apply_ιMulti] using h

/-- Whenever `1 ≤ n` and `⋀[R]^n M ≃ₗ[R] R`, `exteriorPower.map n f = det f • id`. -/
theorem map_eq_det_smul_of_equiv {n : ℕ} (hn : 1 ≤ n) (ω : ↥(⋀[R]^n M) ≃ₗ[R] R)
    (f : Module.End R M) :
    exteriorPower.map n f = LinearMap.det f • LinearMap.id := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R ↥(⋀[R]^n M)
    exact Subsingleton.elim _ _
  · exact finrank_eq_of_equiv hn ω ▸ map_top_eq_det_smul f

end FiniteFree

end exteriorPower

namespace ExteriorAlgebra

/-- `exteriorF R M n` is subsingleton whenever `⋀[R]^(n - 1) M` is subsingleton. -/
theorem subsingleton_exteriorF_of_subsingleton (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] (n : ℕ) [Subsingleton ↥(⋀[R]^(n - 1) M)] :
    Subsingleton (exteriorF R M n) := by
  have h0 : ∀ t : (⋀[R]^(n - 1) M) ⊗[R] M, t = 0 := fun t =>
    TensorProduct.inductionOn t (fun α _ => by rw [Subsingleton.elim α 0, TensorProduct.zero_tmul])
      (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
  exact ⟨fun a b => Submodule.Quotient.induction_on _ a fun ⟨x, _⟩ =>
    Submodule.Quotient.induction_on _ b fun ⟨y, _⟩ =>
      congrArg Submodule.Quotient.mk (Subtype.ext ((h0 x).trans (h0 y).symm))⟩

/-- General module-level nilpotency of `exteriorFMap R g n - 1` whenever `g ^ m = 1` and middle
binomials of `m ≥ 1` vanish in `R`. -/
theorem exteriorFMap_sub_one_pow_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (hchoose : ∀ k, 0 < k → k < m → (m.choose k : R) = 0)
    {g : Module.End R M} (hg : g ^ m = 1) :
    (exteriorFMap R g n - 1) ^ m = 0 :=
  sub_one_pow_eq_zero_of_pow_eq_one (exteriorFMapHom R M n g) hm
    (fun k hk₀ hk => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk₀ hk))
    (by rw [← map_pow, hg, map_one])

/-- Abstract projective traceless endomorphism subquotient `ker(trace) ⧸ (R ∙ id)`. -/
abbrev pslEnd (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Type _ :=
  ↥(LinearMap.ker (LinearMap.trace R M)) ⧸
    (R ∙ (LinearMap.id : Module.End R M)).submoduleOf (LinearMap.ker (LinearMap.trace R M))

section WedgeDuality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

section VolumeForm

variable {n : ℕ} (hn : 1 ≤ n) (ω : ↥(⋀[R]^n M) ≃ₗ[R] R)
include hn ω

/-- Canonical wedge-duality isomorphism `⋀[R]^(n - 1) M ≃ₗ[R] Module.Dual R M` sending
`α` to `u ↦ ω (wedgeRight R M n (α ⊗ₜ u))`. -/
noncomputable def wedgeDualEquiv : ↥(⋀[R]^(n - 1) M) ≃ₗ[R] Module.Dual R M :=
  LinearEquiv.ofBijective (TensorProduct.curry (ω.toLinearMap ∘ₗ wedgeRight R M n)) <| by
    rcases subsingleton_or_nontrivial R with _ | _
    · have := Module.subsingleton R ↥(⋀[R]^(n - 1) M)
      have := Module.subsingleton R (Module.Dual R M)
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hdim : Module.finrank R M = n := exteriorPower.finrank_eq_of_equiv hn ω
      let ω' : ↥(⋀[R]^(Module.finrank R M) M) ≃ₗ[R] R :=
        (LinearEquiv.ofEq _ _ (congrArg (fun d => ⋀[R]^d M) hdim)).trans ω
      have hkl : n - 1 + 1 = Module.finrank R M := by omega
      have hperf : (exteriorPower.wedgePairing ω' hkl).IsPerfPair :=
        exteriorPower.instIsPerfPairWedgePairing ω' hkl
      have hcast : ∀ {a b : ℕ} (hab : a = b) (hbn : b = n) (x : ↥(⋀[R]^a M)) (y : ↥(⋀[R]^n M)),
          x.1 = y.1 →
          (hab ▸ ((LinearEquiv.ofEq (⋀[R]^b M) (⋀[R]^n M) (congrArg (fun d => ⋀[R]^d M) hbn)).trans
            ω).toLinearMap) x = ω y := by
        rintro a _ rfl rfl x y hxy
        exact congrArg ω (Subtype.ext hxy)
      have heq : TensorProduct.curry (ω.toLinearMap ∘ₗ wedgeRight R M n) =
          (exteriorPower.oneEquiv R M).symm.dualMap.toLinearMap ∘ₗ
            exteriorPower.wedgePairing ω' hkl :=
        LinearMap.ext fun α => LinearMap.ext fun u => by
          simp only [TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.dualMap_apply, exteriorPower.wedgePairing, LinearMap.compr₂_apply, ω']
          exact (hcast hkl hdim _ _ <| by
            rw [coe_wedgeRight_tmul R M hn]
            exact congrArg (α.1 * ·) (coe_oneEquiv_symm R u)).symm
      rw [heq]
      exact (exteriorPower.oneEquiv R M).symm.dualMap.bijective.comp hperf.bijective_left

/-- Canonical basis-free wedge-duality equivalence `(⋀[R]^(n - 1) M) ⊗[R] M ≃ₗ[R] Module.End R M`
sending `α ⊗ₜ v` to `u ↦ ω (wedgeRight R M n (α ⊗ₜ u)) • v`. -/
noncomputable def wedgeDualEndEquiv : (⋀[R]^(n - 1) M) ⊗[R] M ≃ₗ[R] Module.End R M :=
  (TensorProduct.congr (wedgeDualEquiv hn ω) (LinearEquiv.refl R M)).trans
    (dualTensorHomEquiv R M M)

@[simp] theorem wedgeDualEndEquiv_tmul_apply (α : ⋀[R]^(n - 1) M) (v u : M) :
    wedgeDualEndEquiv hn ω (α ⊗ₜ[R] v) u = ω (wedgeRight R M n (α ⊗ₜ[R] u)) • v := by
  simp [wedgeDualEndEquiv, wedgeDualEquiv, dualTensorHomEquiv_tmul]

/-- Structural Identity 1: `LinearMap.trace R M ∘ Φ = ω ∘ wedgeRight`. -/
theorem trace_wedgeDualEndEquiv (z : (⋀[R]^(n - 1) M) ⊗[R] M) :
    LinearMap.trace R M (wedgeDualEndEquiv hn ω z) = ω (wedgeRight R M n z) := by
  refine TensorProduct.inductionOn z (fun α v => ?_)
    (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂])
  have hsmul : wedgeDualEndEquiv hn ω (α ⊗ₜ[R] v) = (wedgeDualEquiv hn ω α).smulRight v :=
    LinearMap.ext fun u => by simp [wedgeDualEquiv]
  rw [hsmul, LinearMap.trace_smulRight]
  rfl

/-- Structural Identity 2: `Φ (codiff R M n x) = ω x • LinearMap.id`. -/
theorem wedgeDualEndEquiv_codiff (x : ⋀[R]^n M) :
    wedgeDualEndEquiv hn ω (codiff R M n x) = ω x • LinearMap.id := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (Module.End R M)
    exact Subsingleton.elim _ _
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hdim : Module.finrank R M = m + 1 := exteriorPower.finrank_eq_of_equiv hn ω
    have : Subsingleton ↥(⋀[R]^(m + 1 + 1) M) := exteriorPower.subsingleton_of_finrank_lt (by omega)
    refine LinearMap.ext fun u => ?_
    let z : ⋀[R]^1 M := (exteriorPower.oneEquiv R M).symm u
    have hmul : ∀ α : ⋀[R]^m M,
        GradedAlgebra.mulRightShift (fun i => ⋀[R]^i M) z.2 (m + 1) α =
          wedgeRight R M (m + 1) (α ⊗ₜ[R] u) := fun α =>
      Subtype.ext (by simp [GradedAlgebra.mulRightShift, GradedAlgebra.mapDegShiftOne, z,
        coe_wedgeRight_tmul R M hn])
    have h0 := (isSignedPrimitivelyGenerated R M).comulProjOf_mul_right_deg_one (m + 1) x z
    have hxz0 : (⟨x.1 * z.1, SetLike.mul_mem_graded (A := fun i => ⋀[R]^i M) x.2 z.2⟩ :
        ⋀[R]^(m + 1 + 1) M) = 0 := Subsingleton.elim _ _
    rw [hxz0, map_zero, neg_one_smul, eq_comm, add_neg_eq_zero] at h0
    let φ := (TensorProduct.lid R M).toLinearMap ∘ₗ
      TensorProduct.map ω.toLinearMap (exteriorPower.oneEquiv R M).toLinearMap
    have hstep : ∀ w : (⋀[R]^m M) ⊗[R] (⋀[R]^1 M),
        wedgeDualEndEquiv hn ω
            (TensorProduct.map LinearMap.id (exteriorPower.oneEquiv R M).toLinearMap w) u =
          φ (TensorProduct.map (GradedAlgebra.mulRightShift (fun i => ⋀[R]^i M) z.2 (m + 1))
            LinearMap.id w) := fun w =>
      TensorProduct.inductionOn w
        (fun α y => by
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
            wedgeDualEndEquiv_tmul_apply, φ, LinearMap.comp_apply, TensorProduct.lid_tmul, hmul])
        (fun _ _ h₁ h₂ => by simp only [map_add, LinearMap.add_apply, h₁, h₂])
    calc wedgeDualEndEquiv hn ω (codiff R M (m + 1) x) u
        = φ (TensorProduct.map (GradedAlgebra.mulRightShift (fun i => ⋀[R]^i M) z.2 (m + 1))
            LinearMap.id (GradedAlgebra.comulProjOf (fun i => ⋀[R]^i M) (comul R M)
              (m + 1) m 1 x)) := hstep _
      _ = φ (x ⊗ₜ[R] z) := congrArg φ h0.symm
      _ = (ω x • LinearMap.id) u := by simp [φ, z]

/-- Structural Identity 3 (arbitrary endomorphism `f`): determinant-twisted naturality. -/
theorem wedgeDualEndEquiv_map_comp (f : Module.End R M) (z : (⋀[R]^(n - 1) M) ⊗[R] M) :
    wedgeDualEndEquiv hn ω (TensorProduct.map (exteriorPower.map (n - 1) f) f z) ∘ₗ f =
      LinearMap.det f • (f ∘ₗ wedgeDualEndEquiv hn ω z) := by
  refine TensorProduct.inductionOn z (fun α v => LinearMap.ext fun u => ?_)
    (fun _ _ h₁ h₂ => by
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, smul_add, h₁, h₂])
  have hnat := LinearMap.congr_fun (wedgeRight_naturality R f n) (α ⊗ₜ[R] u)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hnat
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, wedgeDualEndEquiv_tmul_apply,
    LinearMap.smul_apply, ← hnat, exteriorPower.map_eq_det_smul_of_equiv hn ω f,
    LinearMap.id_apply, map_smul, smul_eq_mul, smul_smul]

/-- Structural Identity 3 (arbitrary automorphism `g : M ≃ₗ[R] M`): `det g`-twisted conjugation
naturality. -/
theorem wedgeDualEndEquiv_map_equiv (g : M ≃ₗ[R] M) (z : (⋀[R]^(n - 1) M) ⊗[R] M) :
    wedgeDualEndEquiv hn ω
        (TensorProduct.map (exteriorPower.map (n - 1) g.toLinearMap) g.toLinearMap z) =
      LinearMap.det g.toLinearMap • g.conj (wedgeDualEndEquiv hn ω z) := by
  have h := congrArg (· ∘ₗ g.symm.toLinearMap) (wedgeDualEndEquiv_map_comp hn ω g.toLinearMap z)
  simpa only [LinearMap.comp_assoc, g.comp_symm, LinearMap.comp_id, LinearMap.smul_comp,
    LinearEquiv.conj_apply] using h

/-- Canonical basis-free isomorphism `exteriorF R M n ≃ₗ[R] pslEnd R M` over every `[CommRing R]`
(no `(n : R) = 0` required). -/
noncomputable def exteriorFEquivPslEnd : exteriorF R M n ≃ₗ[R] pslEnd R M :=
  Submodule.subquotientEquivOfComap (wedgeDualEndEquiv hn ω)
    (Submodule.ker_eq_comap_ker_of_comp
      (LinearMap.ext (trace_wedgeDualEndEquiv hn ω)) ω.injective)
    (Submodule.ext fun z => by
      simp only [LinearMap.mem_range, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        Submodule.mem_span_singleton, ← (wedgeDualEndEquiv hn ω).injective.eq_iff,
        wedgeDualEndEquiv_codiff]
      exact ⟨fun ⟨x, hx⟩ => ⟨ω x, hx⟩, fun ⟨r, hr⟩ => ⟨ω.symm r, by simpa using hr⟩⟩)

/-- Conjugation naturality of `exteriorFEquivPslEnd` for every `g : M ≃ₗ[R] M`. -/
theorem exteriorFEquivPslEnd_natural (g : M ≃ₗ[R] M) :
    (exteriorFEquivPslEnd hn ω).toLinearMap ∘ₗ exteriorFMap R g.toLinearMap n =
      Submodule.subquotientMap (LinearMap.det g.toLinearMap • g.conj.toLinearMap)
        (fun f hf => by simp [LinearMap.mem_ker.mp hf])
        (fun f hf => by
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hf.2
          rw [Submodule.mem_comap]
          refine Submodule.mem_span_singleton.mpr ⟨LinearMap.det g.toLinearMap * r, ?_⟩
          have hid : g.conj (LinearMap.id : Module.End R M) = LinearMap.id :=
            LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply]
          simp only [← hr, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_smul, hid,
            mul_smul]
          exact smul_comm _ _ _) ∘ₗ
        (exteriorFEquivPslEnd hn ω).toLinearMap :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨t, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext (wedgeDualEndEquiv_map_equiv hn ω g t))

end VolumeForm

/-- Rank-`(n - 1)` identification `exteriorF R M n ≃ₗ[R] M` intertwining `exteriorFMap R f n`
with `LinearMap.det f • f`. -/
noncomputable def exteriorFEquivSelfOfSubOne {n : ℕ} (hn : 2 ≤ n)
    (ω : ↥(⋀[R]^(n - 1) M) ≃ₗ[R] R) :
    exteriorF R M n ≃ₗ[R] M := by
  have : Subsingleton ↥(⋀[R]^n M) := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Module.subsingleton R _
    · have := exteriorPower.finrank_eq_of_equiv (by omega : 1 ≤ n - 1) ω
      exact exteriorPower.subsingleton_of_finrank_lt (by omega)
  have hker : LinearMap.ker (wedgeRight R M n) = ⊤ :=
    eq_top_iff.mpr fun _ _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  have hrange : LinearMap.range (codiff R M n) = ⊥ :=
    eq_bot_iff.mpr fun _ ⟨x, hx⟩ => by rw [← hx, Subsingleton.elim x 0, map_zero]; rfl
  exact (((Submodule.subquotientEquivOfEq hker (by rw [hker, hrange])).trans
    (Submodule.quotientEquivSubquotientTop ⊥).symm).trans
    (Submodule.quotEquivOfEqBot ⊥ rfl)).trans
    ((TensorProduct.congr ω (LinearEquiv.refl R M)).trans (TensorProduct.lid R M))

theorem exteriorFEquivSelfOfSubOne_natural {n : ℕ} (hn : 2 ≤ n)
    (ω : ↥(⋀[R]^(n - 1) M) ≃ₗ[R] R) (f : Module.End R M) :
    (exteriorFEquivSelfOfSubOne hn ω).toLinearMap ∘ₗ exteriorFMap R f n =
      (LinearMap.det f • f) ∘ₗ (exteriorFEquivSelfOfSubOne hn ω).toLinearMap := by
  refine LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨t, _⟩ => ?_
  change (TensorProduct.lid R M) (TensorProduct.congr ω (.refl R M)
      (TensorProduct.map (exteriorPower.map (n - 1) f) f t)) =
    (LinearMap.det f • f) ((TensorProduct.lid R M) (TensorProduct.congr ω (.refl R M) t))
  refine TensorProduct.inductionOn t (fun α v => ?_)
    (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂])
  simp [exteriorPower.map_eq_det_smul_of_equiv (by omega : 1 ≤ n - 1) ω f, smul_smul, mul_comm]

end WedgeDuality

end ExteriorAlgebra

theorem Module.Basis.det_permEnd {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (σ : Equiv.Perm ι) :
    LinearMap.det (b.permEnd σ) = (Equiv.Perm.sign σ : R) := by
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (b.permEnd σ) =
      (1 : Matrix ι ι R).submatrix σ.symm _root_.id := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply,
      Equiv.eq_symm_apply, eq_comm]
  rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one,
    show σ.symm = σ⁻¹ from rfl, map_inv, Int.units_inv_eq_self]

section DeterminantsAndPsl

variable (R : Type*) [CommRing R]

theorem Module.End.det_regularShift (n : ℕ) [NeZero n] :
    LinearMap.det (Module.End.regularShift R n) = (-1 : R) ^ (n - 1) := by
  rw [Module.End.regularShift, Module.Basis.det_permEnd]
  have hconj : Equiv.addRight (1 : ZMod n) =
      (ZMod.finEquiv n).toEquiv.permCongr (finRotate n) := by
    ext a
    obtain ⟨i, rfl⟩ := (ZMod.finEquiv n).surjective a
    have hrot : finRotate n i = i + 1 := by
      rcases n with _ | _ | k
      · exact absurd rfl (NeZero.ne 0)
      · exact Fin.ext (by omega)
      · simp [finRotate_apply]
    change (ZMod.finEquiv n) i + 1 =
      (ZMod.finEquiv n) (finRotate n ((ZMod.finEquiv n).symm ((ZMod.finEquiv n) i)))
    rw [RingEquiv.symm_apply_apply, hrot, map_add, map_one]
  rw [hconj, Equiv.Perm.sign_permCongr, sign_finRotate]
  simp

/-- Determinant of any endomorphism commuting with `JordanBlock.shift R d` (`1 ≤ d`), companion
to `JordanBlock.trace_of_comm_shift`. -/
theorem JordanBlock.det_of_comm_shift {d : ℕ} (hd : 1 ≤ d)
    {T : Module.End R (Fin d → R)} (hT : Commute T (JordanBlock.shift R d)) :
    LinearMap.det T = (T (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩) ^ d := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun R (Fin d))]
  have hentry : ∀ i j : Fin d,
      LinearMap.toMatrix (Pi.basisFun R (Fin d)) (Pi.basisFun R (Fin d)) T i j =
        if h : j.1 ≤ i.1 then T (Pi.single ⟨0, hd⟩ 1) ⟨i.1 - j.1, by omega⟩ else 0 := fun i j => by
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      JordanBlock.comm_shift_single R hd hT j, JordanBlock.shift_pow_apply]
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    have hlt : i.1 < j.1 := OrderDual.toDual_lt_toDual.mp hij
    rw [hentry, dite_eq_right (by omega)]]
  calc ∏ i : Fin d, LinearMap.toMatrix (Pi.basisFun R (Fin d)) (Pi.basisFun R (Fin d)) T i i
      = ∏ _ : Fin d, T (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩ := Finset.prod_congr rfl fun i _ => by
        rw [hentry, dite_eq_left le_rfl]
        exact congrArg (T (Pi.single ⟨0, hd⟩ 1)) (Fin.ext (Nat.sub_self i.1))
    _ = (T (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩) ^ d := by simp

theorem JordanBlock.det_unip (n : ℕ) :
    LinearMap.det (JordanBlock.unip R n) = 1 := by
  cases n with
  | zero =>
    rw [← LinearMap.det_toMatrix (Pi.basisFun R (Fin 0))]
    exact Matrix.det_isEmpty
  | succ m =>
    rw [JordanBlock.unip, JordanBlock.det_of_comm_shift R (Nat.succ_pos m)
      ((Commute.one_left _).add_left (Commute.refl _))]
    simp

namespace ExteriorAlgebra

/-- Canonical isomorphism `exteriorF R (ZMod n → R) n ≃ₗ[R] Matrix.pslQuotient R n hn0` over
any `[CommRing R]` with `[NeZero n]` and `(n : R) = 0`. -/
noncomputable def exteriorFRegularEquivPsl (n : ℕ) [NeZero n] (hn0 : (n : R) = 0) :
    exteriorF R (ZMod n → R) n ≃ₗ[R] Matrix.pslQuotient R n hn0 :=
  let b₀ := Pi.basisFun R (ZMod n)
  let e₁ := exteriorFEquivPslEnd (NeZero.one_le (n := n))
    (exteriorPower.topBasisEquiv b₀ (ZMod.card n))
  let e₂ := Submodule.subquotientEquivOfComap (LinearMap.toMatrix b₀ b₀)
    (Submodule.ext fun f => by
      simp [LinearMap.mem_ker, Matrix.slSubmodule, LinearMap.trace_eq_matrix_trace R b₀])
    (Submodule.ext fun f => by
      simp [Submodule.mem_span_singleton, ← (LinearMap.toMatrix b₀ b₀).injective.eq_iff])
  let e₃ := Submodule.quotEquivOfEq
    ((R ∙ (1 : Matrix (ZMod n) (ZMod n) R)).submoduleOf (Matrix.slSubmodule R n))
    (R ∙ Matrix.oneSl R n hn0)
    (Submodule.ext fun ⟨_, _⟩ => by
      simp [Submodule.submoduleOf, Submodule.mem_span_singleton, Matrix.oneSl, Subtype.ext_iff])
  (e₁.trans e₂).trans e₃

theorem exteriorFRegularEquivPsl_intertwine (n : ℕ) [NeZero n] (hn0 : (n : R) = 0)
    (hsign : (-1 : R) ^ (n - 1) = 1) :
    (exteriorFRegularEquivPsl R n hn0).toLinearMap ∘ₗ
        (exteriorFMap R (Module.End.regularShift R n) n - 1) =
      Matrix.pslShiftSubOne R n hn0 ∘ₗ (exteriorFRegularEquivPsl R n hn0).toLinearMap := by
  let b₀ := Pi.basisFun R (ZMod n)
  let g : (ZMod n → R) ≃ₗ[R] (ZMod n → R) :=
    LinearEquiv.funCongrLeft R R (Equiv.subRight (1 : ZMod n))
  have hg : g.toLinearMap = Module.End.regularShift R n :=
    LinearMap.ext fun f => funext fun a => by simp [g, Module.End.regularShift_apply]
  have hdet : LinearMap.det g.toLinearMap = 1 := by
    rw [hg, Module.End.det_regularShift, hsign]
  have hmat_conj : ∀ f : Module.End R (ZMod n → R),
      LinearMap.toMatrix b₀ b₀ (g.conj f) = Matrix.conjShift R n (LinearMap.toMatrix b₀ b₀ f) := by
    intro f
    ext a b
    have hgs : g.symm (b₀ b) = b₀ (b - 1) := funext fun x => by
      simp [g, b₀, Pi.single_apply, eq_sub_iff_add_eq]
    simp only [LinearMap.toMatrix_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, hgs, Matrix.conjShift_apply]
    rfl
  refine LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨t, ht⟩ => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, exteriorFRegularEquivPsl, LinearEquiv.trans_apply,
    exteriorFEquivPslEnd, Submodule.subquotientEquivOfComap_mk, Submodule.quotEquivOfEq_mk,
    exteriorFMap, Submodule.subquotientMapOfKerRange, Submodule.subquotientMap_mk,
    Matrix.pslShiftSubOne, Submodule.mapQ_apply, ← Submodule.Quotient.mk_sub]
  refine congrArg (Submodule.Quotient.mk (p := R ∙ Matrix.oneSl R n hn0)) (Subtype.ext ?_)
  simp only [Equiv.refl_apply, LinearMap.restrict_apply, LinearEquiv.coe_toLinearMap,
    Submodule.coe_sub, Matrix.coe_slShiftSubOne_apply, map_sub, ← hg,
    wedgeDualEndEquiv_map_equiv, hdet, one_smul]
  rw [hmat_conj]
  rfl

section UnipPsl

variable {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- Canonical ring-level isomorphism `exteriorF R (Fin n → R) n ≃ₗ[R] Matrix.pslQuotient R n _`
for any `2 ≤ n` with vanishing middle binomials (covering all primes `p` and prime powers `p^e`). -/
noncomputable def exteriorFUnipEquivPsl :
    exteriorF R (Fin n → R) n ≃ₗ[R]
      Matrix.pslQuotient R n (Matrix.natCast_eq_zero_of_choose R hn hchoose) :=
  (exteriorFEquiv R (Module.End.regularShiftEquivJordanBlock R n hchoose) n).trans
    (exteriorFRegularEquivPsl R n (Matrix.natCast_eq_zero_of_choose R hn hchoose))

theorem exteriorFUnipEquivPsl_intertwine :
    (exteriorFUnipEquivPsl R hn hchoose).toLinearMap ∘ₗ
        (exteriorFMap R (JordanBlock.unip R n) n - 1) =
      Matrix.pslShiftSubOne R n (Matrix.natCast_eq_zero_of_choose R hn hchoose) ∘ₗ
        (exteriorFUnipEquivPsl R hn hchoose).toLinearMap :=
  Module.End.trans_intertwine
    (exteriorFEquiv_intertwine R (Module.End.regularShiftEquivJordanBlock R n hchoose) n
      (Module.End.regularShiftEquivJordanBlock_intertwine_unip R n hchoose))
    (exteriorFRegularEquivPsl_intertwine R n (Matrix.natCast_eq_zero_of_choose R hn hchoose)
      (neg_one_pow_sub_one_eq_one (by omega) hchoose))

end UnipPsl

end ExteriorAlgebra

end DeterminantsAndPsl
