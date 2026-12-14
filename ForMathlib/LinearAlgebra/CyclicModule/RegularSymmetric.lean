/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularNorm
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.ShearLayer

/-!
# Monomial Bases and Regular-Shift Applications for `Sym` and `TruncSym`

* Unified `permFinsuppSubtype` permutation on any `σ`-invariant monomial index predicate
  `P : (ι →₀ ℕ) → Prop` and unified `regularShift` `BottomLayer` / `IsFreeNilpotent` theorems.
* `SymmetricAlgebra.monomialBasis`, `TruncatedSymmetricAlgebra.monomialBasis` (for arbitrary
  `[CommRing R]`, `Basis ι R M`, and binomial-vanishing `n ≠ 0`), and `permEnd` compatibility.
* `regularShift R p` applications on `SymmetricAlgebra` and `TruncatedSymmetricAlgebra` in all
  degrees `b : ℕ` over `[CommRing R]` (`p.Prime`, `(p : R) = 0`) and `[Fact p.Prime] [CharP R p]`.
-/

open Module Module.End

section MonomialPerm

theorem finsupp_degree_mapDomain_equiv {ι : Type*} (σ : Equiv.Perm ι) (d : ι →₀ ℕ) :
    (Finsupp.mapDomain σ d).degree = d.degree := by
  change (Finsupp.mapDomain σ d).sum (fun _ v => v) = d.sum (fun _ v => v)
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- Permutation induced by `σ : Equiv.Perm ι` on any `σ`-invariant subtype of `ι →₀ ℕ`. -/
noncomputable def permFinsuppSubtype {ι : Type*} (σ : Equiv.Perm ι) (P : (ι →₀ ℕ) → Prop)
    (hP : ∀ d, P (Finsupp.mapDomain σ d) ↔ P d) : Equiv.Perm {d : ι →₀ ℕ // P d} where
  toFun d := ⟨Finsupp.mapDomain σ d.1, (hP d.1).mpr d.2⟩
  invFun d := ⟨Finsupp.mapDomain σ.symm d.1, (hP _).mp (by
    rw [← Finsupp.mapDomain_comp]
    simpa using d.2)⟩
  left_inv d := Subtype.ext (by
    dsimp only
    rw [← Finsupp.mapDomain_comp]
    simp)
  right_inv d := Subtype.ext (by
    dsimp only
    rw [← Finsupp.mapDomain_comp]
    simp)

theorem permFinsuppSubtype_pow_val {ι : Type*} (σ : Equiv.Perm ι) (P : (ι →₀ ℕ) → Prop)
    (hP : ∀ d, P (Finsupp.mapDomain σ d) ↔ P d) (k : ℕ) (d : {d : ι →₀ ℕ // P d}) :
    ((permFinsuppSubtype σ P hP ^ k) d).1 = Finsupp.mapDomain (σ ^ k) d.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.coe_mul, Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain σ) ih

theorem degree_invariant_mapDomain {ι : Type*} (σ : Equiv.Perm ι) (m : ℕ) (d : ι →₀ ℕ) :
    (Finsupp.mapDomain σ d).degree = m ↔ d.degree = m := by
  rw [finsupp_degree_mapDomain_equiv]

theorem trunc_invariant_mapDomain {ι : Type*} (σ : Equiv.Perm ι) (n m : ℕ) (d : ι →₀ ℕ) :
    ((Finsupp.mapDomain σ d).degree = m ∧ ∀ i, Finsupp.mapDomain σ d i < n) ↔
      (d.degree = m ∧ ∀ i, d i < n) := by
  rw [finsupp_degree_mapDomain_equiv]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
  · simpa [Finsupp.mapDomain_equiv_apply] using h (σ i)
  · rw [Finsupp.mapDomain_equiv_apply]
    exact h (σ.symm i)

theorem addRight_pow_eq_one {d : ℕ} [NeZero d] :
    (Equiv.addRight (1 : ZMod d)) ^ d = 1 := by
  ext a
  have h : ∀ k : ℕ, ((Equiv.addRight (1 : ZMod d)) ^ k) a = a + k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [Nat.cast_succ, add_assoc]
  rw [h d]
  simp

theorem mapDomain_addRight_eq_self_iff {p : ℕ} [NeZero p] (d : ZMod p →₀ ℕ) :
    Finsupp.mapDomain (Equiv.addRight (1 : ZMod p)) d = d ↔ ∀ a, d a = d 0 := by
  constructor
  · intro h a
    have hstep : ∀ x : ZMod p, d (x + 1) = d x := fun x => by
      have hx := congrArg (fun f : ZMod p →₀ ℕ => f (x + 1)) h
      rw [Finsupp.mapDomain_equiv_apply] at hx
      simpa using hx.symm
    have hnat : ∀ k : ℕ, d (k : ZMod p) = d 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => simpa [Nat.cast_succ] using (hstep (k : ZMod p)).trans ih
    simpa [ZMod.natCast_zmod_val] using hnat a.val
  · intro h
    ext a
    rw [Finsupp.mapDomain_equiv_apply, h, ← h a]

/-- Constant exponent vector on `ZMod p` with value `c` everywhere. -/
noncomputable def constFinsupp (p c : ℕ) [NeZero p] : ZMod p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ => c

@[simp] theorem constFinsupp_apply (p c : ℕ) [NeZero p] (a : ZMod p) :
    constFinsupp p c a = c := rfl

theorem eq_constFinsupp_of_forall_eq {p : ℕ} [NeZero p] {d : ZMod p →₀ ℕ} {c : ℕ}
    (h : ∀ a, d a = c) : d = constFinsupp p c :=
  Finsupp.ext h

theorem degree_constFinsupp (p c : ℕ) [NeZero p] : (constFinsupp p c).degree = p * c := by
  change (constFinsupp p c).sum (fun _ v => v) = p * c
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [ZMod.card]

section UnifiedMonomialShift

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) [NeZero p]
  {P : (ZMod p →₀ ℕ) → Prop}
  (hP : ∀ d, P (Finsupp.mapDomain (Equiv.addRight (1 : ZMod p)) d) ↔ P d)
  (b : Module.Basis {d : ZMod p →₀ ℕ // P d} R M)

theorem permFinsuppSubtype_addRight_pow :
    (permFinsuppSubtype (Equiv.addRight (1 : ZMod p)) P hP) ^ p = 1 :=
  Equiv.ext fun d => Subtype.ext (by
    rw [permFinsuppSubtype_pow_val, addRight_pow_eq_one]
    simp)

include hp hp0 in
/-- Any shift-invariant monomial basis with no constant exponent vector is `p`-free. -/
theorem isFreeNilpotent_permFinsuppSubtype_regularShift (hfree : ∀ c, ¬ P (constFinsupp p c)) :
    IsFreeNilpotent (b.permEnd (permFinsuppSubtype (Equiv.addRight (1 : ZMod p)) P hP) - 1) p :=
  b.isFreeNilpotent_permEnd_sub_one_prime hp hp0 (permFinsuppSubtype_addRight_pow hP) fun d hfix =>
    have hcon := (mapDomain_addRight_eq_self_iff d.1).mp (congrArg Subtype.val hfix)
    hfree (d.1 0) (eq_constFinsupp_of_forall_eq hcon ▸ d.2)

include hp hp0 in
/-- Any shift-invariant monomial basis with a unique constant exponent vector `constFinsupp p c`
has `BottomLayer 0 ≃ₗ[R] R`. -/
noncomputable def permFinsuppSubtype_regularShift_bottomLayer_zero_equiv {c : ℕ}
    (hc : P (constFinsupp p c)) (huniq : ∀ c', P (constFinsupp p c') → c' = c) :
    BottomLayer (b.permEnd (permFinsuppSubtype (Equiv.addRight (1 : ZMod p)) P hP) - 1) 0 ≃ₗ[R]
      R := by
  let σ := permFinsuppSubtype (Equiv.addRight (1 : ZMod p)) P hP
  haveI : Unique {d // σ d = d} :=
    { default := ⟨⟨constFinsupp p c, hc⟩,
        Subtype.ext ((mapDomain_addRight_eq_self_iff _).mpr fun _ => rfl)⟩
      uniq := fun ⟨d, hd⟩ => Subtype.ext (Subtype.ext (by
        have hcon := (mapDomain_addRight_eq_self_iff d.1).mp (congrArg Subtype.val hd)
        have heq := eq_constFinsupp_of_forall_eq hcon
        rw [heq, huniq (d.1 0) (heq ▸ d.2)])) }
  exact ((b.permEnd_sub_one_bottomLayer_zero_equiv_prime hp hp0
    (permFinsuppSubtype_addRight_pow hP)).trans
    (Finsupp.linearEquivFunOnFinite R R _)).trans (LinearEquiv.funUnique _ R R)

include hp hp0 in
/-- Intermediate bottom layers `1 ≤ k < p - 1` vanish for every shift-invariant monomial basis. -/
theorem permFinsuppSubtype_regularShift_subsingleton_bottomLayer {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < p - 1) :
    Subsingleton (BottomLayer
      (b.permEnd (permFinsuppSubtype (Equiv.addRight (1 : ZMod p)) P hP) - 1) k) :=
  b.permEnd_sub_one_subsingleton_bottomLayer_prime hp hp0 (permFinsuppSubtype_addRight_pow hP)
    hk1 hkp

end UnifiedMonomialShift

end MonomialPerm

section MonomialBases

namespace SymmetricAlgebra

variable (R : Type*) [CommSemiring R] {M κ : Type*} [AddCommMonoid M] [Module R M]
  (b : Module.Basis κ R M)

/-- Ungraded monomial basis of `SymmetricAlgebra R M` indexed by `κ →₀ ℕ`. -/
noncomputable def basisMonomials : Module.Basis (κ →₀ ℕ) R (SymmetricAlgebra R M) :=
  (MvPolynomial.basisMonomials κ R).map (equivMvPolynomial b).symm.toLinearEquiv

@[simp] theorem equivMvPolynomial_basisMonomials (d : κ →₀ ℕ) :
    equivMvPolynomial b (basisMonomials R b d) = MvPolynomial.monomial d 1 := by
  simp [basisMonomials]

theorem coe_basisMonomials (d : κ →₀ ℕ) :
    basisMonomials R b d = d.prod fun i e => (ι R M (b i)) ^ e := by
  apply (equivMvPolynomial b).injective
  rw [equivMvPolynomial_basisMonomials, MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
  refine Finsupp.prod_congr fun i _ => ?_
  rw [map_pow, ← equivMvPolynomial_symm_X b i, AlgEquiv.apply_symm_apply]

/-- Monomial basis of `Sym^m M` indexed by degree-`m` finitely supported exponents. -/
noncomputable def monomialBasis (m : ℕ) :
    Module.Basis {d : κ →₀ ℕ // d.degree = m} R
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M m) :=
  (b.symmetricAlgebraHomogeneous m).reindex (Sym.equivFinsuppDegree κ m)

@[simp] theorem equivMvPolynomial_monomialBasis (m : ℕ)
    (d : {d : κ →₀ ℕ // d.degree = m}) :
    equivMvPolynomial b (monomialBasis R b m d).1 = MvPolynomial.monomial d.1 1 := by
  simp [monomialBasis, TauCeti.SymmetricAlgebra.equivMvPolynomial_symmetricAlgebraHomogeneous_apply]

theorem coe_monomialBasis_eq_basisMonomials (m : ℕ) (d : {d : κ →₀ ℕ // d.degree = m}) :
    (monomialBasis R b m d : SymmetricAlgebra R M) = basisMonomials R b d.1 :=
  (equivMvPolynomial b).injective (by simp)

theorem coe_monomialBasis (m : ℕ) (d : {d : κ →₀ ℕ // d.degree = m}) :
    (monomialBasis R b m d : SymmetricAlgebra R M) = d.1.prod fun i e => (ι R M (b i)) ^ e :=
  (coe_monomialBasis_eq_basisMonomials R b m d).trans (coe_basisMonomials R b d.1)

theorem basisMonomials_mem_homogeneousSubmodule (d : κ →₀ ℕ) :
    basisMonomials R b d ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M d.degree :=
  coe_monomialBasis_eq_basisMonomials R b d.degree ⟨d, rfl⟩ ▸
    (monomialBasis R b d.degree ⟨d, rfl⟩).2

theorem equivMvPolynomial_map_permEnd (σ : Equiv.Perm κ) (x : SymmetricAlgebra R M) :
    equivMvPolynomial b (map R (b.permEnd σ) x) =
      MvPolynomial.rename σ (equivMvPolynomial b x) := by
  have h : (equivMvPolynomial b).toAlgHom.comp (map R (b.permEnd σ)) =
      (MvPolynomial.rename σ).comp (equivMvPolynomial b).toAlgHom := by
    refine algHom_ext (b.ext fun i => ?_)
    change equivMvPolynomial b (map R (b.permEnd σ) (ι R M (b i))) =
      MvPolynomial.rename σ (equivMvPolynomial b (ι R M (b i)))
    rw [map_apply_ι, Module.Basis.permEnd_apply, equivMvPolynomial_ι, equivMvPolynomial_ι,
      Basis.constr_basis, Basis.constr_basis, MvPolynomial.rename_X]
  exact AlgHom.congr_fun h x

/-- `SymmetricAlgebra.mapDeg` of a basis permutation equals the induced `permEnd` on monomials. -/
theorem mapDeg_permEnd (σ : Equiv.Perm κ) (m : ℕ) :
    mapDeg R (b.permEnd σ) m =
      (monomialBasis R b m).permEnd (permFinsuppSubtype σ _ (degree_invariant_mapDomain σ m)) := by
  refine (monomialBasis R b m).ext fun d => Subtype.ext ((equivMvPolynomial b).injective ?_)
  change equivMvPolynomial b (map R (b.permEnd σ) (monomialBasis R b m d).1) =
    equivMvPolynomial b ((monomialBasis R b m).permEnd _ (monomialBasis R b m d)).1
  rw [Module.Basis.permEnd_apply, equivMvPolynomial_map_permEnd,
    equivMvPolynomial_monomialBasis, equivMvPolynomial_monomialBasis, MvPolynomial.rename_monomial]
  rfl

theorem ι_mul_basisMonomials (i : κ) (d : κ →₀ ℕ) :
    ι R M (b i) * basisMonomials R b d = basisMonomials R b (d + Finsupp.single i 1) := by
  classical
  apply (equivMvPolynomial b).injective
  rw [map_mul, equivMvPolynomial_basisMonomials, equivMvPolynomial_basisMonomials,
    equivMvPolynomial_ι, Module.Basis.constr_basis]
  simp [MvPolynomial.X, add_comm]

theorem map_proj_basisMonomials (p : κ → Prop) [DecidablePred p] (d : κ →₀ ℕ) :
    map R (b.constr R fun i => if p i then b i else 0) (basisMonomials R b d) =
      if ∀ i ∈ d.support, p i then basisMonomials R b d else 0 := by
  rw [coe_basisMonomials, map_finsuppProd]
  by_cases h : ∀ i ∈ d.support, p i
  · rw [ite_eq_left h]
    refine Finsupp.prod_congr fun i hi => ?_
    rw [map_pow, map_apply_ι, Module.Basis.constr_basis, ite_eq_left (h i hi)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hni⟩ := h
    refine Finset.prod_eq_zero hi ?_
    dsimp only
    rw [map_pow, map_apply_ι, Module.Basis.constr_basis, ite_eq_right hni, _root_.map_zero,
      zero_pow (Finsupp.mem_support_iff.mp hi)]

end SymmetricAlgebra

namespace TruncatedSymmetricAlgebra

variable (R : Type*) [CommRing R] {n : ℕ} {M κ : Type*} [AddCommMonoid M] [Module R M]
  (b : Module.Basis κ R M) (hn : n ≠ 0)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)

/-- Monomial basis of `TruncSym^m M` indexed by degree-`m` exponents bounded by `< n`. -/
noncomputable def monomialBasis (m : ℕ) :
    Module.Basis {d : κ →₀ ℕ // d.degree = m ∧ ∀ i, d i < n} R
      ↥(homogeneousSubmodule R n M m) := by
  classical
  let bs := SymmetricAlgebra.monomialBasis R b m
  let v : {d : κ →₀ ℕ // d.degree = m ∧ ∀ i, d i < n} → ↥(homogeneousSubmodule R n M m) :=
    fun d => mkDeg R n M m (bs ⟨d.1, d.2.1⟩)
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff']
    intro s g hsum d hds
    let y : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M m) :=
      ∑ e ∈ s, g e • bs ⟨e.1, e.2.1⟩
    have hy0 : mkDeg R n M m y = 0 := by simpa [y, v, _root_.map_sum, map_smul] using hsum
    have hymem : y.1 ∈ truncIdeal R n M :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hy0)
    have hp : SymmetricAlgebra.equivMvPolynomial b y.1 ∈
        Ideal.span (Set.range fun i : κ => (MvPolynomial.X i : MvPolynomial κ R) ^ n) :=
      ideal_map_equivMvPolynomial_truncIdeal R hn hchoose b ▸ Ideal.mem_map_of_mem _ hymem
    have hcoeff := (MvPolynomial.mem_ideal_span_X_pow_iff _).mp hp d.1 d.2.2
    have heval : (SymmetricAlgebra.equivMvPolynomial b y.1).coeff d.1 = g d := by
      dsimp only [y, bs]
      rw [AddSubmonoidClass.coe_finsetSum, _root_.map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single d]
      · rw [SetLike.val_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_monomialBasis,
          MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        simp
      · intro e _ hed
        rw [SetLike.val_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_monomialBasis,
          MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h) hed, smul_zero]
      · intro h
        exact absurd hds h
    exact heval ▸ hcoeff
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro x _
    obtain ⟨y, rfl⟩ := mkDeg_surjective R n M m x
    rw [← bs.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
      _root_.map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    rw [map_smul]
    by_cases hlt : ∀ i, d.1 i < n
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d.1, d.2, hlt⟩, rfl⟩)
    · have hzero : mkDeg R n M m (bs d) = 0 := by
        apply Subtype.ext
        change Ideal.Quotient.mk (truncIdeal R n M) (bs d).1 = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have hmem : SymmetricAlgebra.equivMvPolynomial b (bs d).1 ∈
            Ideal.map (SymmetricAlgebra.equivMvPolynomial b).toRingHom (truncIdeal R n M) := by
          rw [ideal_map_equivMvPolynomial_truncIdeal R hn hchoose b,
            MvPolynomial.mem_ideal_span_X_pow_iff]
          intro e he
          rw [SymmetricAlgebra.equivMvPolynomial_monomialBasis, MvPolynomial.coeff_monomial]
          exact ite_eq_right_iff.mpr fun hde => absurd (hde ▸ he) hlt
        obtain ⟨z, hz, hzeq⟩ :=
          (Ideal.mem_map_iff_of_surjective _ (SymmetricAlgebra.equivMvPolynomial b).surjective).mp
            hmem
        exact (SymmetricAlgebra.equivMvPolynomial b).injective hzeq ▸ hz
      rw [hzero, smul_zero]
      exact zero_mem _
  exact Module.Basis.mk hli hsp

@[simp] theorem monomialBasis_apply (m : ℕ)
    (d : {d : κ →₀ ℕ // d.degree = m ∧ ∀ i, d i < n}) :
    monomialBasis R b hn hchoose m d =
      mkDeg R n M m (SymmetricAlgebra.monomialBasis R b m ⟨d.1, d.2.1⟩) := by
  simp [monomialBasis]

theorem coe_monomialBasis (m : ℕ) (d : {d : κ →₀ ℕ // d.degree = m ∧ ∀ i, d i < n}) :
    (monomialBasis R b hn hchoose m d).1 = d.1.prod fun i e => (ι R n M (b i)) ^ e := by
  rw [monomialBasis_apply, coe_mkDeg_apply, SymmetricAlgebra.coe_monomialBasis, map_finsuppProd]
  exact Finsupp.prod_congr fun i _ => by rw [map_pow, mk_ι]

/-- `TruncatedSymmetricAlgebra.mapDeg` of a basis permutation equals `permEnd` on monomials. -/
theorem mapDeg_permEnd (σ : Equiv.Perm κ) (m : ℕ) :
    mapDeg R n (b.permEnd σ) m = (monomialBasis R b hn hchoose m).permEnd
      (permFinsuppSubtype σ _ (trunc_invariant_mapDomain σ n m)) := by
  refine (monomialBasis R b hn hchoose m).ext fun d => Subtype.ext ?_
  rw [Module.Basis.permEnd_apply, monomialBasis_apply, monomialBasis_apply, coe_mkDeg_apply]
  change map R n (b.permEnd σ) (mk R n M (SymmetricAlgebra.monomialBasis R b m ⟨d.1, d.2.1⟩).1) =
    mk R n M (SymmetricAlgebra.monomialBasis R b m ⟨Finsupp.mapDomain σ d.1, _⟩).1
  rw [← AlgHom.comp_apply, map_comp_mk, AlgHom.comp_apply]
  have hsym := congrArg (fun f => (f (SymmetricAlgebra.monomialBasis R b m ⟨d.1, d.2.1⟩)).1)
    (SymmetricAlgebra.mapDeg_permEnd R b σ m)
  rw [Module.Basis.permEnd_apply] at hsym
  exact congrArg (mk R n M) hsym

end TruncatedSymmetricAlgebra

end MonomialBases

section FixedMonomial

variable {R : Type*} [CommRing R] {p n : ℕ} [NeZero p] (hn : n ≠ 0)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- Explicit product formula for the unique `regularShift`-fixed monomial in degree `b = p * c`. -/
theorem truncatedSymmetricAlgebra_fixedMonomial_eq {b c : ℕ} (hb : b = p * c) (hc : c < n) :
    (TruncatedSymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod p)) hn hchoose b
      ⟨constFinsupp p c, (degree_constFinsupp p c).trans hb.symm,
        fun _ => by simpa using hc⟩).1 =
      ∏ a : ZMod p, (TruncatedSymmetricAlgebra.ι R n (ZMod p → R) (Pi.single a 1)) ^ c := by
  rw [TruncatedSymmetricAlgebra.coe_monomialBasis, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Pi.basisFun_apply]

/-- Squarefree specialization (`b = p`, `c = 1`, `1 < n`) of the unique fixed monomial. -/
theorem truncatedSymmetricAlgebra_fixedMonomial_one_eq (hn1 : 1 < n) :
    (TruncatedSymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod p)) hn hchoose p
      ⟨constFinsupp p 1, (degree_constFinsupp p 1).trans (mul_one p),
        fun _ => by simpa using hn1⟩).1 =
      ∏ a : ZMod p, TruncatedSymmetricAlgebra.ι R n (ZMod p → R) (Pi.single a 1) := by
  simpa using truncatedSymmetricAlgebra_fixedMonomial_eq (R := R) hn hchoose (mul_one p).symm hn1

/-- The unique monomial `∏ a, ι(e_a)^c` in degree `b = p * c` is fixed by `regularShift R p`. -/
theorem truncatedSymmetricAlgebra_mapDeg_regularShift_fixedMonomial {b c : ℕ} (hb : b = p * c)
    (hc : c < n) :
    TruncatedSymmetricAlgebra.mapDeg R n (regularShift R p) b
      (TruncatedSymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod p)) hn hchoose b
        ⟨constFinsupp p c, (degree_constFinsupp p c).trans hb.symm,
          fun _ => by simpa using hc⟩) =
      TruncatedSymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod p)) hn hchoose b
        ⟨constFinsupp p c, (degree_constFinsupp p c).trans hb.symm,
          fun _ => by simpa using hc⟩ := by
  rw [regularShift, TruncatedSymmetricAlgebra.mapDeg_permEnd R _ hn hchoose,
    Module.Basis.permEnd_apply]
  congr 1
  exact Subtype.ext ((mapDomain_addRight_eq_self_iff _).mpr fun _ => rfl)

end FixedMonomial

section RegularShiftSymmetric

variable {R : Type*} [CommRing R] {p : ℕ} [NeZero p] (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

noncomputable def symmetricAlgebra_mapDeg_regularShift_bottomLayer_zero_equiv {b c : ℕ}
    (hb : b = p * c) :
    BottomLayer (SymmetricAlgebra.mapDeg R (regularShift R p) b - 1) 0 ≃ₗ[R] R := by
  subst hb
  rw [regularShift, SymmetricAlgebra.mapDeg_permEnd]
  exact permFinsuppSubtype_regularShift_bottomLayer_zero_equiv hp hp0 _ _ (degree_constFinsupp p c)
    fun c' hc' => Nat.eq_of_mul_eq_mul_left hp.pos ((degree_constFinsupp p c').symm.trans hc')

theorem symmetricAlgebra_mapDeg_regularShift_subsingleton_bottomLayer (b : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < p - 1) :
    Subsingleton (BottomLayer (SymmetricAlgebra.mapDeg R (regularShift R p) b - 1) k) := by
  rw [regularShift, SymmetricAlgebra.mapDeg_permEnd]
  exact permFinsuppSubtype_regularShift_subsingleton_bottomLayer hp hp0 _ _ hk1 hkp

section Truncated

variable {n : ℕ} (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

theorem isFreeNilpotent_truncatedSymmetricAlgebra_mapDeg_regularShift {b : ℕ}
    (hb : ¬ p ∣ b ∨ p * n ≤ b) :
    IsFreeNilpotent (TruncatedSymmetricAlgebra.mapDeg R n (regularShift R p) b - 1) p := by
  rw [regularShift, TruncatedSymmetricAlgebra.mapDeg_permEnd R _ hn hchoose]
  refine isFreeNilpotent_permFinsuppSubtype_regularShift hp hp0 _ _ fun c ⟨hdeg, hlt⟩ => ?_
  have hb' : b = p * c := hdeg.symm.trans (degree_constFinsupp p c)
  rcases hb with hndvd | hge
  · exact hndvd ⟨c, hb'⟩
  · have hcn : c < n := by simpa using hlt 0
    have := Nat.mul_lt_mul_of_pos_left hcn hp.pos
    omega

noncomputable def truncatedSymmetricAlgebra_mapDeg_regularShift_bottomLayer_zero_equiv
    {b c : ℕ} (hb : b = p * c) (hc : c < n) :
    BottomLayer (TruncatedSymmetricAlgebra.mapDeg R n (regularShift R p) b - 1) 0 ≃ₗ[R] R := by
  subst hb
  rw [regularShift, TruncatedSymmetricAlgebra.mapDeg_permEnd R _ hn hchoose]
  exact permFinsuppSubtype_regularShift_bottomLayer_zero_equiv hp hp0 _ _
    ⟨degree_constFinsupp p c, fun _ => hc⟩ fun c' hc' =>
      Nat.eq_of_mul_eq_mul_left hp.pos ((degree_constFinsupp p c').symm.trans hc'.1)

theorem truncatedSymmetricAlgebra_mapDeg_regularShift_subsingleton_bottomLayer (b : ℕ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p - 1) :
    Subsingleton (BottomLayer
      (TruncatedSymmetricAlgebra.mapDeg R n (regularShift R p) b - 1) k) := by
  rw [regularShift, TruncatedSymmetricAlgebra.mapDeg_permEnd R _ hn hchoose]
  exact permFinsuppSubtype_regularShift_subsingleton_bottomLayer hp hp0 _ _ hk1 hkp

end Truncated

end RegularShiftSymmetric

section RegularShiftCharP

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

theorem isFreeNilpotent_truncatedSymmetricAlgebra_regularShift_charP {b : ℕ}
    (hb : ¬ p ∣ b ∨ p * p ≤ b) :
    IsFreeNilpotent (TruncatedSymmetricAlgebra.mapDeg R p (regularShift R p) b - 1) p :=
  isFreeNilpotent_truncatedSymmetricAlgebra_mapDeg_regularShift hp.out (CharP.cast_eq_zero R p)
    hp.out.ne_zero
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp.out (CharP.cast_eq_zero R p)) hb

noncomputable def truncatedSymmetricAlgebra_regularShift_deg_prime_bottomLayer_zero_equiv :
    BottomLayer (TruncatedSymmetricAlgebra.mapDeg R p (regularShift R p) p - 1) 0 ≃ₗ[R] R :=
  truncatedSymmetricAlgebra_mapDeg_regularShift_bottomLayer_zero_equiv
    (R := R) hp.out (CharP.cast_eq_zero R p) hp.out.ne_zero
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp.out (CharP.cast_eq_zero R p))
    (mul_one p).symm hp.out.one_lt

theorem truncatedSymmetricAlgebra_regularShift_charP_subsingleton_bottomLayer (b : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < p - 1) :
    Subsingleton
      (BottomLayer (TruncatedSymmetricAlgebra.mapDeg R p (regularShift R p) b - 1) k) :=
  truncatedSymmetricAlgebra_mapDeg_regularShift_subsingleton_bottomLayer hp.out
    (CharP.cast_eq_zero R p) hp.out.ne_zero
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp.out (CharP.cast_eq_zero R p)) b hk1 hkp

end RegularShiftCharP
