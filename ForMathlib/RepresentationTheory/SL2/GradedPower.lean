/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.Derivation.CartierSplitting
import ForMathlib.LinearAlgebra.End.JordanBlockTensor
import ForMathlib.RepresentationTheory.PiTensorDistrib
import ForMathlib.RepresentationTheory.SL2.TensorCasimir
import ForMathlib.RepresentationTheory.SL2.WeightGap
import ForMathlib.RepresentationTheory.Symmetric.GradedCoinvariants

/-!
# `Dist(SL₂)`-Module Structures on Coinvariants, `Sym^n`, and `TruncSym^n`

1. Universal `DistSl2.coinvariantsSubmodule` / `distSl2ModuleCoinvariants`,
   `piOp_tprod_eq_sum_piFinset`, and functorial `DistSl2Module` on `Sym^n M`.
2. Arbitrary `n ≠ 0` vanishing-binomial Frobenius twist (`frobTwistSubmodule`,
   `frobTwist_weightSpace_eq_bot_of_not_dvd`, `distSl2ModuleOfChooseEqZero`,
   `frobTwistSubmodule_le_principalBlock`) via `AddMonoidAlgebra (SymmetricAlgebra R M) α`.
3. `unipNilp_trivial_tensor`, `tensorFinTwoEquivProd` shear/functoriality lemmas, and
   `trivialTensorStdOneEquiv`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

section CommRingLayer

variable {R : Type*} [CommRing R]

/-! ### Section 1: Universal `DistSl2` Coinvariants and `piOp` Sum Form -/

section Coinvariants

variable {G M : Type*} [Monoid G] [AddCommGroup M] [Module R M] [DistSl2Module R M]

/-- The coinvariant kernel submodule `span { ρ g x - x }` as a `DistSl2.Submodule`. -/
def coinvariantsSubmodule (ρ : Representation R G M) (hρ : ∀ g, IsHom R (ρ g)) :
    DistSl2.Submodule R M :=
  have hgen {T : Module.End R M} (hT : ∀ g, ρ g ∘ₗ T = T ∘ₗ ρ g) :
      ∀ x ∈ Set.range (fun p : G × M => ρ p.1 p.2 - p.2),
        T x ∈ _root_.Submodule.span R (Set.range fun p : G × M => ρ p.1 p.2 - p.2) := by
    rintro _ ⟨⟨g, y⟩, rfl⟩
    rw [map_sub, ← LinearMap.comp_apply, ← hT g, LinearMap.comp_apply]
    exact _root_.Submodule.subset_span ⟨(g, T y), rfl⟩
  Submodule.ofSpan (Set.range fun p : G × M => ρ p.1 p.2 - p.2)
    (fun μ => hgen fun g => (hρ g).map_weightProj μ)
    (fun r => hgen fun g => (hρ g).map_E r)
    (fun r => hgen fun g => (hρ g).map_F r)

/-- Canonical `DistSl2Module` on `Representation.Coinvariants ρ` when `G` acts by `IsHom`s. -/
@[instance_reducible]
noncomputable def distSl2ModuleCoinvariants (ρ : Representation R G M) (hρ : ∀ g, IsHom R (ρ g)) :
    DistSl2Module R (Representation.Coinvariants ρ) :=
  DistSl2Module.ofSurjective (Representation.Coinvariants.mk_surjective ρ)
    (coinvariantsSubmodule ρ hρ) (_root_.Submodule.ker_mkQ (Representation.Coinvariants.ker ρ)).symm

theorem coinvariants_mk_isHom (ρ : Representation R G M) (hρ : ∀ g, IsHom R (ρ g)) :
    letI := distSl2ModuleCoinvariants ρ hρ
    IsHom R (Representation.Coinvariants.mk ρ) :=
  DistSl2Module.ofSurjective_isHom (Representation.Coinvariants.mk_surjective ρ)
    (coinvariantsSubmodule ρ hρ) (_root_.Submodule.ker_mkQ (Representation.Coinvariants.ker ρ)).symm

noncomputable instance instDistSl2ModuleCoinvariantsReindex {ι : Type*} [Fintype ι] :
    DistSl2Module R (Representation.Coinvariants (PiTensorProduct.reindexRepresentation R M ι)) :=
  distSl2ModuleCoinvariants _ fun σ => PiTensorProduct.reindex_isHom σ

noncomputable instance instDistSl2ModuleCoinvariantsReindexCharTwist {ι : Type*} [Fintype ι]
    (χ : Equiv.Perm ι →* Rˣ) :
    DistSl2Module R (Representation.Coinvariants
      ((PiTensorProduct.reindexRepresentation R M ι).charTwist χ)) :=
  distSl2ModuleCoinvariants _ fun σ => (PiTensorProduct.reindex_isHom σ).smul _

end Coinvariants

theorem piOp_tprod_eq_sum_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (T : ∀ i, ℕ → Module.End R (M i)) (r : ℕ) (x : ∀ i, M i) :
    piOp T r (PiTensorProduct.tprod R x) =
      ∑ a ∈ (Fintype.piFinset fun _ : ι => Finset.range (r + 1)).filter (fun a => ∑ i, a i = r),
        PiTensorProduct.tprod R (fun i => T i (a i) (x i)) := by
  have hdec :
      @Finset.finsuppAntidiag ι ℕ (fun _ _ => Classical.propDecidable _) _ _ _ Finset.univ r =
        (Finset.univ : Finset ι).finsuppAntidiag r :=
    Finset.ext fun _ => by simp [Finset.mem_finsuppAntidiag]
  rw [piOp, LinearMap.sum_apply, hdec]
  refine Finset.sum_nbij' (fun a i => a i) (fun f => Finsupp.equivFunOnFinite.symm f)
    (fun a ha => by
      have hsum : ∑ i, a i = r := (Finset.mem_finsuppAntidiag.mp ha).1
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hsum⟩
      have hle : a i ≤ ∑ j, a j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega)
    (fun f hf => Finset.mem_finsuppAntidiag.mpr
      ⟨by simpa using (Finset.mem_filter.mp hf).2, Finset.subset_univ _⟩)
    (fun a _ => by ext i; simp) (fun f _ => by ext i; simp)
    (fun a _ => PiTensorProduct.map_tprod _ x)

theorem PiTensorProduct.hasWeightBound_fin {M : Type*} [AddCommGroup M] [Module R M]
    [DistSl2Module R M] {B : ℕ} (hB : HasWeightBound R M B) (n : ℕ) :
    HasWeightBound R (⨂[R] _ : Fin n, M) (n * B) := by
  simpa [Finset.sum_const, Finset.card_fin] using
    PiTensorProduct.hasWeightBound fun _ : Fin n => hB

theorem PiTensorProduct.hasWeightParity_fin {M : Type*} [AddCommGroup M] [Module R M]
    [DistSl2Module R M] {c : ℤ} (hpar : HasWeightParity R M c) (n : ℕ) :
    HasWeightParity R (⨂[R] _ : Fin n, M) (n * c) := by
  simpa [Finset.sum_const, Finset.card_fin] using
    PiTensorProduct.hasWeightParity fun _ : Fin n => hpar

theorem unipNilp_eq_of_surjective_tensorPower {M Q : Type*} [AddCommGroup M] [Module R M]
    [DistSl2Module R M] [AddCommGroup Q] [Module R Q] [DistSl2Module R Q] {n B : ℕ}
    {q : (⨂[R] _ : Fin n, M) →ₗ[R] Q} (hq : Function.Surjective q) (hqH : IsHom R q)
    (hB : HasWeightBound R M B) {g : Module.End R Q}
    (hg : g ∘ₗ q = q ∘ₗ PiTensorProduct.map (fun _ : Fin n => 1 + unipNilp R (M := M))) :
    unipNilp R (M := Q) = g - 1 :=
  unipNilp_eq_of_surjective hq hqH (PiTensorProduct.hasWeightBound fun _ : Fin n => hB)
    (hg.trans (congrArg (q ∘ₗ ·) (PiTensorProduct.map_one_add_unipNilp fun _ : Fin n => hB)))

/-! ### Section 2: `DistSl2Module` on `Sym^n M` -/

namespace SymmetricAlgebra

section SymDist

variable {M N : Type*} [AddCommGroup M] [Module R M] [DistSl2Module R M]

noncomputable instance instDistSl2Module (n : ℕ) :
    DistSl2Module R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) :=
  DistSl2Module.ofLinearEquiv (_root_.SymmetricAlgebra.coinvariantsEquivHomogeneous R M n).symm

theorem coinvariantsEquivHomogeneous_isHom (n : ℕ) :
    IsHom R (_root_.SymmetricAlgebra.coinvariantsEquivHomogeneous R M n).toLinearMap :=
  (DistSl2Module.ofLinearEquiv_isHom
    (_root_.SymmetricAlgebra.coinvariantsEquivHomogeneous R M n).symm).symm

theorem fromTensorPower_isHom (n : ℕ) :
    IsHom R (_root_.SymmetricAlgebra.fromTensorPower R M n) := by
  have h := (coinvariantsEquivHomogeneous_isHom (R := R) (M := M) n).comp
    (coinvariants_mk_isHom (PiTensorProduct.reindexRepresentation R M (Fin n))
      (fun σ => PiTensorProduct.reindex_isHom σ))
  have heq : (_root_.SymmetricAlgebra.coinvariantsEquivHomogeneous R M n).toLinearMap ∘ₗ
      Representation.Coinvariants.mk _ = _root_.SymmetricAlgebra.fromTensorPower R M n :=
    LinearMap.ext fun x => _root_.SymmetricAlgebra.coinvariantsEquivHomogeneous_mk R M n x
  exact heq ▸ h

theorem hasWeightBound {B : ℕ} (hB : HasWeightBound R M B) (n : ℕ) :
    HasWeightBound R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) (n * B) :=
  (fromTensorPower_isHom n).hasWeightBound_of_surjective
    (_root_.SymmetricAlgebra.fromTensorPower_surjective R M n)
    (PiTensorProduct.hasWeightBound_fin hB n)

theorem hasWeightParity {c : ℤ} (hpar : HasWeightParity R M c) (n : ℕ) :
    HasWeightParity R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) (n * c) :=
  (fromTensorPower_isHom n).hasWeightParity_of_surjective
    (_root_.SymmetricAlgebra.fromTensorPower_surjective R M n)
    (PiTensorProduct.hasWeightParity_fin hpar n)

theorem mapDeg_isHom [AddCommGroup N] [Module R N] [DistSl2Module R N]
    {f : M →ₗ[R] N} (hf : IsHom R f) (n : ℕ) :
    IsHom R (_root_.SymmetricAlgebra.mapDeg R f n) :=
  isHom_of_surjective_tensorPower (_root_.SymmetricAlgebra.fromTensorPower_surjective R M n)
    (fromTensorPower_isHom n) (fromTensorPower_isHom n) hf
    (_root_.SymmetricAlgebra.mapDeg_comp_fromTensorPower f n)

theorem unipNilp_eq {B : ℕ} (hB : HasWeightBound R M B) (n : ℕ) :
    unipNilp R (M := ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n)) =
      _root_.SymmetricAlgebra.mapDeg R (1 + unipNilp R (M := M)) n - 1 :=
  unipNilp_eq_of_surjective_tensorPower (_root_.SymmetricAlgebra.fromTensorPower_surjective R M n)
    (fromTensorPower_isHom n) hB (_root_.SymmetricAlgebra.mapDeg_comp_fromTensorPower _ n)

end SymDist

end SymmetricAlgebra

/-! ### Section 3: Arbitrary-`n` Frobenius Twist and `DistSl2Module` on `TruncSym^n M` -/

namespace TruncatedSymmetricAlgebra

section FrobeniusPower

variable {M : Type*} [AddCommGroup M] [Module R M] [DistSl2Module R M]

private theorem frobTwistPow_weightProj_eq {n : ℕ} (hn : n ≠ 0)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) (μ : ℤ) (v : M) :
    open scoped Classical in
    (weightProj R (M := ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n)) μ
        (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).1 :
        _root_.SymmetricAlgebra R M) =
      ∑ ν ∈ (weightEquiv R M v).support.filter (fun ν => (n : ℤ) * ν = μ),
        (_root_.SymmetricAlgebra.ι R M (weightProj R ν v)) ^ n := by
  classical
  have hft : (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).1 =
      _root_.SymmetricAlgebra.fromTensorPower R M n (PiTensorProduct.tprod R fun _ : Fin n => v) :=
    Subtype.ext <| by simp [_root_.TruncatedSymmetricAlgebra.frobTwistPow]
  rw [hft, ← LinearMap.comp_apply, ← (SymmetricAlgebra.fromTensorPower_isHom n).map_weightProj μ,
    LinearMap.comp_apply]
  have hv : (fun _ : Fin n => v) = fun _ : Fin n =>
      ∑ ν ∈ (weightEquiv R M v).support, weightProj R ν v :=
    funext fun _ => (sum_support_weightProj (R := R) v).symm
  rw [hv, (PiTensorProduct.tprod R).map_sum_finset, map_sum, map_sum,
    AddSubmonoidClass.coe_finsetSum]
  have hterm : ∀ a : Fin n → ℤ,
      (_root_.SymmetricAlgebra.fromTensorPower R M n
        (weightProj R μ (PiTensorProduct.tprod R fun i => weightProj R (a i) v)) :
          _root_.SymmetricAlgebra R M) =
        if ∑ i, a i = μ then ∏ i : Fin n, _root_.SymmetricAlgebra.ι R M (weightProj R (a i) v)
        else 0 := fun a => by
    have hmem := PiTensorProduct.tprod_mem_weightSpace a (fun i => weightProj R (a i) v)
      fun i => weightProj_mem (a i) v
    by_cases hsum : ∑ i, a i = μ
    · simp only [hsum, ↓reduceIte]
      rw [weightProj_apply_of_mem (hsum ▸ hmem),
        _root_.SymmetricAlgebra.coe_fromTensorPower_tprod]
    · simp only [hsum, ↓reduceIte]
      rw [weightProj_apply_of_ne (Ne.symm hsum) hmem, map_zero, Submodule.coe_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  simpa only [nsmul_eq_mul] using
    _root_.TruncatedSymmetricAlgebra.sum_piFinset_prod_ι_eq_of_choose_eq_zero (R := R) (M := M)
      hn hchoose (weightEquiv R M v).support (fun ν => weightProj R ν v) μ

/-- `frobTwist R M n ≤ Sym^n M` is a `DistSl2.Submodule` for every `n ≠ 0` with vanishing middle
binomials in `R`. -/
noncomputable def frobTwistSubmodule {n : ℕ} (hn : n ≠ 0)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) :
    DistSl2.Submodule R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) :=
  have hspan_eq : _root_.Submodule.span R
      (Set.range (Subtype.val ∘ _root_.TruncatedSymmetricAlgebra.frobTwistPow R M n)) =
      _root_.TruncatedSymmetricAlgebra.frobTwist R M n := by
    have h := congrArg
      (_root_.Submodule.map (_root_.TruncatedSymmetricAlgebra.frobTwist R M n).subtype)
      (_root_.TruncatedSymmetricAlgebra.span_range_frobTwistPow R M n)
    simpa [_root_.Submodule.map_span, ← Set.range_comp] using h
  have hOp : ∀ (T : ℕ → Module.End R M)
      (TS : ℕ → Module.End R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n)),
      (∀ r, _root_.SymmetricAlgebra.fromTensorPower R M n ∘ₗ piOp (fun _ : Fin n => T) r =
        TS r ∘ₗ _root_.SymmetricAlgebra.fromTensorPower R M n) →
      ∀ r v, TS r (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).1 ∈
        _root_.TruncatedSymmetricAlgebra.frobTwist R M n := fun T TS hTS r v => by
    have hft : (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).1 =
        _root_.SymmetricAlgebra.fromTensorPower R M n
          (PiTensorProduct.tprod R fun _ : Fin n => v) :=
      Subtype.ext <| by simp [_root_.TruncatedSymmetricAlgebra.frobTwistPow]
    have hsum_eq : TS r (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).1 =
        ∑ k ∈ (Finset.range (r + 1)).filter (fun k => n * k = r),
          (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n (T k v)).1 := Subtype.ext <| by
      rw [hft, ← LinearMap.comp_apply, ← hTS r, LinearMap.comp_apply, piOp_tprod_eq_sum_piFinset,
        map_sum, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
      simp_rw [_root_.SymmetricAlgebra.coe_fromTensorPower_tprod]
      simpa only [smul_eq_mul, _root_.TruncatedSymmetricAlgebra.frobTwistPow] using
        _root_.TruncatedSymmetricAlgebra.sum_piFinset_prod_ι_eq_of_choose_eq_zero (R := R) (M := M)
          hn hchoose (Finset.range (r + 1)) (fun k => T k v) r
    rw [hsum_eq]
    exact _root_.Submodule.sum_mem _ fun k _ =>
      (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n (T k v)).2
  let S := Submodule.ofSpan
    (Set.range (Subtype.val ∘ _root_.TruncatedSymmetricAlgebra.frobTwistPow R M n))
    (fun μ _ ⟨v, hv⟩ => by
      classical
      subst hv
      rw [hspan_eq]
      have hsum_eq : weightProj R μ (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).1 =
          ∑ ν ∈ (weightEquiv R M v).support.filter (fun ν => (n : ℤ) * ν = μ),
            (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n (weightProj R ν v)).1 :=
        Subtype.ext <| by
          rw [frobTwistPow_weightProj_eq hn hchoose μ v, AddSubmonoidClass.coe_finsetSum]
          rfl
      dsimp only [Function.comp_apply]
      rw [hsum_eq]
      exact _root_.Submodule.sum_mem _ fun ν _ =>
        (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n (weightProj R ν v)).2)
    (fun r _ ⟨v, hv⟩ => by
      subst hv
      rw [hspan_eq]
      exact hOp (E R) (E R) (SymmetricAlgebra.fromTensorPower_isHom n).map_E r v)
    (fun r _ ⟨v, hv⟩ => by
      subst hv
      rw [hspan_eq]
      exact hOp (F R) (F R) (SymmetricAlgebra.fromTensorPower_isHom n).map_F r v)
  ⟨_root_.TruncatedSymmetricAlgebra.frobTwist R M n,
    fun μ x hx => by rw [← hspan_eq] at hx ⊢; exact S.weightProj_mem μ x hx,
    fun r x hx => by rw [← hspan_eq] at hx ⊢; exact S.E_mem r x hx,
    fun r x hx => by rw [← hspan_eq] at hx ⊢; exact S.F_mem r x hx⟩

/-- Every weight `μ` not divisible by `n` vanishes on `frobTwistSubmodule`. -/
theorem frobTwist_weightSpace_eq_bot_of_not_dvd {n : ℕ} (hn : n ≠ 0)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) {μ : ℤ} (hμ : ¬ ((n : ℤ) ∣ μ)) :
    weightSpace R (frobTwistSubmodule (M := M) hn hchoose) μ = ⊥ := by
  classical
  let S := frobTwistSubmodule (M := M) hn hchoose
  have hzero : weightProj R (M := S) μ = 0 :=
    _root_.TruncatedSymmetricAlgebra.frobTwist_linearMap_ext R
      (g₁ := weightProj R (M := S) μ) (g₂ := 0) fun v =>
      Subtype.ext <| Subtype.ext <| by
        have hcoe := DistSl2.Submodule.coe_weightProj S μ
          ⟨(_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).1,
            (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).2⟩
        change ((weightProj R (M := S) μ
            ⟨(_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).1,
              (_root_.TruncatedSymmetricAlgebra.frobTwistPow R M n v).2⟩ :
            ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n)) :
            _root_.SymmetricAlgebra R M) = 0
        rw [hcoe, frobTwistPow_weightProj_eq hn hchoose μ v]
        have hemp : (weightEquiv R M v).support.filter (fun ν => (n : ℤ) * ν = μ) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun ν _ h => hμ ⟨ν, h.symm⟩
        simp [hemp]
  exact eq_bot_iff.mpr fun x hx => by
    simpa [weightProj_apply_of_mem hx] using LinearMap.congr_fun hzero x

/-- `DistSl2Module` on `TruncSym^n M` for every `n ≠ 0` with vanishing middle binomials in `R`. -/
@[instance_reducible]
noncomputable def distSl2ModuleOfChooseEqZero {n : ℕ} (hn : n ≠ 0)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) :
    DistSl2Module R ↥(_root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R n M n) :=
  DistSl2Module.ofSurjective (_root_.TruncatedSymmetricAlgebra.mkDeg_surjective R n M n)
    (frobTwistSubmodule hn hchoose) rfl

noncomputable instance instDistSl2Module {p : ℕ} [Fact p.Prime] [CharP R p] :
    DistSl2Module R ↥(_root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R p M p) :=
  distSl2ModuleOfChooseEqZero (Fact.out : p.Prime).ne_zero fun k h0 hk => by
    simpa using choose_prime_pow_eq_zero (R := R) (p := p) 1 k h0 (by simpa using hk)

theorem mkDeg_isHom {n : ℕ} (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) :
    letI := distSl2ModuleOfChooseEqZero (M := M) hn hchoose
    IsHom R (_root_.TruncatedSymmetricAlgebra.mkDeg R n M n) :=
  DistSl2Module.ofSurjective_isHom (_root_.TruncatedSymmetricAlgebra.mkDeg_surjective R n M n)
    (frobTwistSubmodule hn hchoose) rfl

theorem mapDeg_isHom {N : Type*} [AddCommGroup N] [Module R N] [DistSl2Module R N]
    {n : ℕ} (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    {f : M →ₗ[R] N} (hf : IsHom R f) :
    letI := distSl2ModuleOfChooseEqZero (M := M) hn hchoose
    letI := distSl2ModuleOfChooseEqZero (M := N) hn hchoose
    IsHom R (_root_.TruncatedSymmetricAlgebra.mapDeg R n f n) :=
  let _ := distSl2ModuleOfChooseEqZero (M := M) hn hchoose
  let _ := distSl2ModuleOfChooseEqZero (M := N) hn hchoose
  IsHom.of_surjective_comp (_root_.TruncatedSymmetricAlgebra.mkDeg_surjective R n M n)
    (mkDeg_isHom hn hchoose) (mkDeg_isHom hn hchoose) (SymmetricAlgebra.mapDeg_isHom hf n)
    (_root_.TruncatedSymmetricAlgebra.mapDeg_comp_mkDeg f n)

theorem unipNilp_eq {n : ℕ} (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    {B : ℕ} (hB : HasWeightBound R M B) :
    letI := distSl2ModuleOfChooseEqZero (M := M) hn hchoose
    unipNilp R (M := ↥(_root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R n M n)) =
      _root_.TruncatedSymmetricAlgebra.mapDeg R n (1 + unipNilp R (M := M)) n - 1 := by
  let _ := distSl2ModuleOfChooseEqZero (M := M) hn hchoose
  refine unipNilp_eq_of_surjective (_root_.TruncatedSymmetricAlgebra.mkDeg_surjective R n M n)
    (mkDeg_isHom hn hchoose) (SymmetricAlgebra.hasWeightBound hB n) ?_
  rw [SymmetricAlgebra.unipNilp_eq hB n, add_sub_cancel]
  exact _root_.TruncatedSymmetricAlgebra.mapDeg_comp_mkDeg _ n

/-- Whenever `n ≠ 0` is odd with `(n : R) = 0` and vanishing middle binomials, `frobTwistSubmodule`
lies in the principal Casimir generalized eigenspace `maxGenEigenspace 1`. -/
theorem frobTwistSubmodule_le_principalBlock {n : ℕ} (hn : n ≠ 0) (hodd : Odd n)
    (hn0 : (n : R) = 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    (hB : HasWeightBound R M 1) (hpar : HasWeightParity R M 1) :
    (frobTwistSubmodule (R := R) (M := M) hn hchoose).toSubmodule ≤
      (casimir R).maxGenEigenspace (1 : R) := by
  let S := frobTwistSubmodule (R := R) (M := M) hn hchoose
  have hBsym : HasWeightBound R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) n := by
    simpa using SymmetricAlgebra.hasWeightBound hB n
  have hparsym : HasWeightParity R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) n := by
    simpa using SymmetricAlgebra.hasWeightParity hpar n
  have hcas : casimir R (M := S) = LinearMap.id :=
    linearMap_ext_of_weightSpace fun μ v hv => Subtype.ext <| by
      rw [S.coe_casimir, LinearMap.id_apply]
      have hvM : v.1 ∈ weightSpace R _ μ := hv
      by_cases hdvd : (n : ℤ) ∣ μ
      · obtain ⟨k, rfl⟩ := hdvd
        by_cases hk : |k| ≤ 1
        · have hk3 : k = 0 ∨ k = 1 ∨ k = -1 := by
            rcases abs_le.mp hk with ⟨h1, h2⟩
            omega
          rcases hk3 with rfl | rfl | rfl
          · have h0 : v.1 = 0 := (_root_.Submodule.mem_bot R).mp
              (hparsym 0 (by rcases hodd with ⟨m, rfl⟩; push_cast; omega) ▸
                (by simpa using hvM))
            simp [h0]
          · rw [mul_one] at hvM
            have hE : E R 1 v.1 = 0 := hBsym.eq_zero_of_mem (DistSl2Module.E_mapsTo 1 _ _ hvM)
              (lt_abs.mpr (Or.inl (by omega)))
            rw [casimir_apply_of_mem hvM, hE, map_zero, smul_zero, zero_add,
              ← Int.cast_smul_eq_zsmul R]
            simp [hn0]
          · rw [mul_neg_one] at hvM
            have hF : F R 1 v.1 = 0 := hBsym.eq_zero_of_mem (DistSl2Module.F_mapsTo 1 _ _ hvM)
              (lt_abs.mpr (Or.inr (by omega)))
            have hEF := DistSl2Module.E_F_comm (R := R) 1 1 (-(n : ℤ)) v.1 hvM
            simp only [hF, map_zero, min_self, Finset.sum_range_succ, Finset.sum_range_zero,
              zero_add, Nat.sub_zero, Nat.sub_self, Ring.choose_zero_right, Ring.choose_one_right,
              one_zsmul, F_zero_apply, E_zero_apply, add_sub_cancel_right] at hEF
            have hFE : F R 1 (E R 1 v.1) = (n : ℤ) • v.1 := by
              rw [eq_neg_of_add_eq_zero_left hEF.symm, ← neg_zsmul, neg_neg]
            rw [casimir_apply_of_mem hvM, hFE, smul_smul, ← add_zsmul, ← Int.cast_smul_eq_zsmul R]
            push_cast
            simp [hn0]
        · have h0 : v.1 = 0 := hBsym.eq_zero_of_mem hvM <| by
            rw [abs_mul, Nat.abs_cast]
            have : 2 ≤ |k| := by omega
            have hn1 : 1 ≤ (n : ℤ) := by omega
            nlinarith
          simp [h0]
      · have h0 : v = 0 := (_root_.Submodule.mem_bot R).mp
          ((frobTwist_weightSpace_eq_bot_of_not_dvd (R := R) (M := M) hn hchoose hdvd) ▸ hv)
        simp [h0]
  intro x hx
  refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩
  have hx' : casimir R x = x := by
    simpa [S.coe_casimir] using congrArg Subtype.val (LinearMap.congr_fun hcas ⟨x, hx⟩)
  simp [pow_one, hx']

end FrobeniusPower

end TruncatedSymmetricAlgebra

/-! ### Section 4: `StandardModule R 1`, `tensorFinTwoEquivProd`, and `trivialTensorStdOneEquiv` -/

section TensorTwo

variable (R : Type*) [CommRing R]

theorem _root_.Module.End.tensorFinTwoEquivProd_lTensor_unip (V : Type*)
    [AddCommGroup V] [Module R V] :
    (Module.End.tensorFinTwoEquivProd R V).toLinearMap ∘ₗ (JordanBlock.unip R 2).lTensor V =
      LinearMap.prodShear R V ∘ₗ (Module.End.tensorFinTwoEquivProd R V).toLinearMap :=
  TensorProduct.ext' fun v x => Prod.ext
    (by simp [Module.End.tensorFinTwoEquivProd, JordanBlock.unip])
    (by simp [Module.End.tensorFinTwoEquivProd, JordanBlock.unip, add_comm])

/-- Canonical equivalence `Trivial V ⊗[R] StandardModule R 1 ≃ₗ[R] V × V` factored through
`Module.End.tensorFinTwoEquivProd`. -/
noncomputable def trivialTensorStdOneEquiv (V : Type*) [AddCommGroup V] [Module R V] :
    (Trivial V ⊗[R] StandardModule R 1) ≃ₗ[R] V × V :=
  (TensorProduct.congr (Trivial.equiv R V).symm (StandardModule.equiv R 1)).trans
    (Module.End.tensorFinTwoEquivProd R V)

variable {R} {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem _root_.Module.End.tensorFinTwoEquivProd_rTensor (f : V →ₗ[R] W) :
    (Module.End.tensorFinTwoEquivProd R W).toLinearMap ∘ₗ f.rTensor (Fin 2 → R) =
      f.prodMap f ∘ₗ (Module.End.tensorFinTwoEquivProd R V).toLinearMap :=
  TensorProduct.ext' fun _ _ => by simp [Module.End.tensorFinTwoEquivProd]

theorem trivialTensorStdOneEquiv_rTensor (f : V →ₗ[R] W) :
    (trivialTensorStdOneEquiv R W).toLinearMap ∘ₗ
        (Trivial.map R f).rTensor (StandardModule R 1) =
      f.prodMap f ∘ₗ (trivialTensorStdOneEquiv R V).toLinearMap :=
  TensorProduct.ext' fun u x => by
    simpa [trivialTensorStdOneEquiv, Trivial.map] using
      LinearMap.congr_fun (Module.End.tensorFinTwoEquivProd_rTensor f)
        ((Trivial.equiv R V).symm u ⊗ₜ[R] StandardModule.equiv R 1 x)

theorem unipNilp_trivial_tensor {M : Type*} [AddCommGroup M] [Module R M] [DistSl2Module R M]
    {B : ℕ} (hB : HasWeightBound R M B) :
    unipNilp R (M := Trivial V ⊗[R] M) = (unipNilp R (M := M)).lTensor (Trivial V) :=
  TensorProduct.ext' fun u x =>
    (TensorProduct.congr (Trivial.equiv R V).symm (LinearEquiv.refl R M)).injective <| by
      simpa only [trivialTensorIsotypicEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearMap.lTensor_tmul] using
        LinearMap.congr_fun ((trivialTensorIsotypicEquiv R V M).map_unipNilp hB) (u ⊗ₜ[R] x)

theorem trivialTensorStdOneEquiv_one_add_unipNilp (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] :
    (trivialTensorStdOneEquiv R V).toLinearMap ∘ₗ
        (1 + unipNilp R (M := Trivial V ⊗[R] StandardModule R 1)) =
      LinearMap.prodShear R V ∘ₗ (trivialTensorStdOneEquiv R V).toLinearMap :=
  Module.End.trans_intertwine (TensorProduct.ext' fun u x => by
    have h2 := LinearMap.congr_fun (StandardModule.jordanEquiv_one R ▸
      (Module.End.symm_comp_eq_comp_symm
        (StandardModule.jordanEquiv_intertwine_unip (R := R) (a := 1) (by simp))).symm) x
    simpa [unipNilp_trivial_tensor (StandardModule.hasWeightBound R 1), ← TensorProduct.tmul_add]
      using congrArg ((Trivial.equiv R V).symm u ⊗ₜ[R] ·) (by simpa using h2.symm))
    (Module.End.tensorFinTwoEquivProd_lTensor_unip R V)

end TensorTwo

end CommRingLayer

/-- Finite sums of `Dist(SL₂)`-homomorphisms are `Dist(SL₂)`-homomorphisms over any `[Ring R]`. -/
theorem IsHom.finset_sum {R ι M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DistSl2Module R M] [AddCommGroup N] [Module R N] [DistSl2Module R N]
    {s : Finset ι} {f : ι → M →ₗ[R] N} (hf : ∀ i ∈ s, IsHom R (f i)) :
    IsHom R (∑ i ∈ s, f i) := by
  have hsum {A : Module.End R M} {B : Module.End R N} (h : ∀ i ∈ s, f i ∘ₗ A = B ∘ₗ f i) :
      (∑ i ∈ s, f i) ∘ₗ A = B ∘ₗ ∑ i ∈ s, f i :=
    LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun i hi => LinearMap.congr_fun (h i hi) x
  exact ⟨fun μ => hsum fun i hi => (hf i hi).map_weightProj μ,
    fun r => hsum fun i hi => (hf i hi).map_E r, fun r => hsum fun i hi => (hf i hi).map_F r⟩

end DistSl2
