/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.MackeyTensor

/-!
# Prime-Power Symmetric Orbits and Degree-`p` Coset/Free Decomposition

Prime-power `ZMod (p ^ N)` (`p.Prime`, `(p : R) = 0`, `1 ≤ N`) monomial orbit dichotomy
(`zmodPrimePowEquiv`, `liftCoset`, `cosetMonomial`, `minimalPeriod_permFinsupp_prime_pow_eq_iff`,
`isFreeNilpotent_tensorMap_permFinsupp_prime_pow`) and degree-`p` coset/free decomposition
(`cosetSubmodule`, `freeSubmodule`, `zmodCastDegPProj`, `zmodCastDegPSection`,
`isFreeNilpotent_ker_purePowProj_zmodCast`).
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Module.End

/-- A monomial predicate on `ZMod q →₀ ℕ` is invariant under cyclic index shift `+ 1`. -/
abbrev IsAddRightInvariant (q : ℕ) (P : (ZMod q →₀ ℕ) → Prop) : Prop :=
  ∀ d, P (Finsupp.mapDomain (Equiv.addRight (1 : ZMod q)) d) ↔ P d

section PrimePowerCosets

variable {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
include hp hN

/-- Coset decomposition `ZMod (p ^ (N - 1)) × Fin p ≃ ZMod (p ^ N)` for `p.Prime` and `1 ≤ N`. -/
def zmodPrimePowEquiv : ZMod (p ^ (N - 1)) × Fin p ≃ ZMod (p ^ N) :=
  have hq' : 0 < p ^ (N - 1) := pow_pos hp.pos _
  have hq : p ^ N = p ^ (N - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hN]
  haveI : NeZero p := ⟨hp.ne_zero⟩
  { toFun := fun ⟨a, j⟩ => ((a.val + j.1 * p ^ (N - 1) : ℕ) : ZMod (p ^ N))
    invFun := fun x =>
      (((x.val % p ^ (N - 1) : ℕ) : ZMod (p ^ (N - 1))),
        ⟨x.val / p ^ (N - 1), (Nat.div_lt_iff_lt_mul hq').mpr (by
          rw [mul_comm, ← hq]; exact x.val_lt)⟩)
    left_inv := fun ⟨a, j⟩ => by
      have hlt : a.val + j.1 * p ^ (N - 1) < p ^ N :=
        lt_of_lt_of_le (Nat.add_lt_add_right a.val_lt _) (by
          rw [add_comm (p ^ (N - 1)), ← Nat.succ_mul, hq, mul_comm (p ^ (N - 1))]
          exact Nat.mul_le_mul_right _ j.2)
      have hval := ZMod.val_natCast_of_lt hlt
      exact Prod.ext (by dsimp; rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.val_lt,
          ZMod.natCast_zmod_val])
        (Fin.ext <| by dsimp; rw [hval, Nat.add_mul_div_right _ _ hq',
          Nat.div_eq_of_lt a.val_lt, zero_add])
    right_inv := fun x => by
      dsimp
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq'), mul_comm (x.val / p ^ (N - 1)),
        add_comm (x.val % p ^ (N - 1)), Nat.div_add_mod, ZMod.natCast_zmod_val] }

@[simp] theorem zmodCastHom_zmodPrimePowEquiv (a : ZMod (p ^ (N - 1))) (j : Fin p) :
    ZMod.castHom (pow_dvd_pow p (Nat.sub_le N 1)) (ZMod (p ^ (N - 1)))
      (zmodPrimePowEquiv hp hN (a, j)) = a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  dsimp only [zmodPrimePowEquiv, Equiv.coe_fn_mk]
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
    mul_zero, add_zero]

/-- Exponent vector on `ZMod (p ^ N)` constant with value `c a` on each coset `a + ⟨p^(N-1)⟩`. -/
noncomputable def liftCoset (c : ZMod (p ^ (N - 1)) → ℕ) : ZMod (p ^ N) →₀ ℕ :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  Finsupp.equivFunOnFinite.symm fun x => c ((zmodPrimePowEquiv hp hN).symm x).1

@[simp] theorem liftCoset_apply (c : ZMod (p ^ (N - 1)) → ℕ) (x : ZMod (p ^ N)) :
    liftCoset hp hN c x =
      c (ZMod.castHom (pow_dvd_pow p (Nat.sub_le N 1)) (ZMod (p ^ (N - 1))) x) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨⟨a, j⟩, rfl⟩ := (zmodPrimePowEquiv hp hN).surjective x
  rw [zmodCastHom_zmodPrimePowEquiv]
  simp [liftCoset]

theorem degree_liftCoset (c : ZMod (p ^ (N - 1)) → ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (liftCoset hp hN c).degree = p * ∑ a : ZMod (p ^ (N - 1)), c a := by
  let : NeZero p := ⟨hp.ne_zero⟩
  change (liftCoset hp hN c).sum (fun _ v => v) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
    ← Fintype.sum_equiv (zmodPrimePowEquiv hp hN) (fun q => c q.1) _ (fun ⟨_, _⟩ => by
      rw [liftCoset_apply, zmodCastHom_zmodPrimePowEquiv]),
    Fintype.sum_prod_type]
  simp [Finset.mul_sum]

/-- Single-coset indicator monomial of degree `p` on `ZMod (p ^ N)`. -/
noncomputable def cosetMonomial (a : ZMod (p ^ (N - 1))) : ZMod (p ^ N) →₀ ℕ :=
  liftCoset hp hN (Pi.single a 1)

theorem degree_cosetMonomial (a : ZMod (p ^ (N - 1))) : (cosetMonomial hp hN a).degree = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simp [cosetMonomial, degree_liftCoset]

theorem cosetMonomial_injective : Function.Injective (cosetMonomial hp hN) := fun a b h => by
  have hx := congrArg (fun d : ZMod (p ^ N) →₀ ℕ => d (zmodPrimePowEquiv hp hN (a, ⟨0, hp.pos⟩))) h
  simp only [cosetMonomial, liftCoset_apply, zmodCastHom_zmodPrimePowEquiv, Pi.single_eq_same] at hx
  by_contra hne
  simp [Pi.single_eq_of_ne hne] at hx

theorem mapDomain_addRight_cosetMonomial (a : ZMod (p ^ (N - 1))) :
    Finsupp.mapDomain (Equiv.addRight (1 : ZMod (p ^ N))) (cosetMonomial hp hN a) =
      cosetMonomial hp hN (a + 1) := by
  ext x
  rw [Finsupp.mapDomain_equiv_apply]
  simp only [cosetMonomial, liftCoset_apply, Equiv.addRight_symm, Equiv.coe_addRight,
    map_add, map_neg, map_one, Pi.single_apply, add_neg_eq_iff_eq_add]

theorem mapDomain_castHom_cosetMonomial (a : ZMod (p ^ (N - 1))) :
    Finsupp.mapDomain (ZMod.castHom (pow_dvd_pow p (Nat.sub_le N 1)) (ZMod (p ^ (N - 1))))
      (cosetMonomial hp hN a) = Finsupp.single a p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  ext b
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.finsetSum_apply,
    ← Fintype.sum_equiv (zmodPrimePowEquiv hp hN)
      (fun q => Finsupp.single q.1 ((Pi.single a (1 : ℕ) : ZMod (p ^ (N - 1)) → ℕ) q.1) b) _
      (fun ⟨_, _⟩ => by simp only [cosetMonomial, liftCoset_apply, zmodCastHom_zmodPrimePowEquiv]),
    Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [Finsupp.single_apply, Pi.single_eq_same]
  · intro x _ hxa; simp [Pi.single_eq_of_ne hxa]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- Unified prime-power orbit dichotomy for any `Equiv.addRight 1`-invariant monomial predicate `P`:
a monomial `d` has full period `p ^ N` iff it is not constant on `⟨p ^ (N - 1)⟩`-cosets. -/
theorem minimalPeriod_permFinsupp_prime_pow_eq_iff {P : (ZMod (p ^ N) →₀ ℕ) → Prop}
    (hP : IsAddRightInvariant (p ^ N) P) (d : {d : ZMod (p ^ N) →₀ ℕ // P d}) :
    Function.minimalPeriod (permFinsuppSubtype (Equiv.addRight (1 : ZMod (p ^ N))) P hP) d =
        p ^ N ↔
      ¬ ∃ c, d.1 = liftCoset hp hN c := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let σ : Equiv.Perm (ZMod (p ^ N)) := Equiv.addRight (1 : ZMod (p ^ N))
  let τ := permFinsuppSubtype σ P hP
  have hσpow : ∀ (m : ℕ) (x : ZMod (p ^ N)), (σ ^ m) x = x + m := fun m x =>
    Nat.rec (by simp) (fun m ih => by
      rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [σ, Nat.cast_succ, add_assoc]) m
  have hτapply : ∀ (m : ℕ) (x : ZMod (p ^ N)), ((τ ^ m) d).1 x = d.1 (x - m) := fun m x => by
    rw [permFinsuppSubtype_pow_val, Finsupp.mapDomain_equiv_apply,
      (σ ^ m).symm_apply_eq.mpr (by rw [hσpow, sub_add_cancel])]
  have hτpow : τ ^ (p ^ N) = 1 :=
    Equiv.ext fun e => Subtype.ext (by rw [permFinsuppSubtype_pow_val, addRight_pow_eq_one]; simp)
  have hper_iff : Function.minimalPeriod τ d = p ^ N ↔ (τ ^ (p ^ (N - 1))) d ≠ d := by
    refine ⟨fun heq hfix => ?_, fun hne => ?_⟩
    · exact absurd (Nat.le_of_dvd (pow_pos hp.pos _) (heq ▸ minimalPeriod_dvd_of_pow_apply_eq hfix))
        (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (by omega)))
    · obtain ⟨k, hkN, hk⟩ := (Nat.dvd_prime_pow hp).mp
        (minimalPeriod_dvd_of_pow_apply_eq (n := p ^ N) (i := d) (by rw [hτpow]; rfl))
      by_contra hne'
      have hkle : k ≤ N - 1 := by
        have := lt_of_le_of_ne hkN fun h => hne' (by rw [hk, h]); omega
      have hpt := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (hk ▸ pow_dvd_pow p hkle)
      exact hne (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hpt)
  rw [hper_iff, not_iff_not]
  refine ⟨fun hfix => ?_, fun ⟨c, hc⟩ => Subtype.ext (Finsupp.ext fun x => ?_)⟩
  · have hstep : ∀ x : ZMod (p ^ N), d.1 (x + (p ^ (N - 1) : ℕ)) = d.1 x := fun x => by
      simpa [hτapply, add_sub_cancel_right] using
        (congrArg (fun e : {e // P e} => e.1 (x + (p ^ (N - 1) : ℕ))) hfix).symm
    have hmul : ∀ (j : ℕ) (x : ZMod (p ^ N)), d.1 (x + (j * p ^ (N - 1) : ℕ)) = d.1 x :=
      fun j => Nat.rec (fun _ => by simp) (fun j ih x => by
        rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hstep, ih]) j
    refine ⟨fun a => d.1 (zmodPrimePowEquiv hp hN (a, ⟨0, hp.pos⟩)), Finsupp.ext fun x => ?_⟩
    obtain ⟨⟨a, j⟩, rfl⟩ := (zmodPrimePowEquiv hp hN).surjective x
    simp only [liftCoset_apply, zmodCastHom_zmodPrimePowEquiv]
    change d.1 ((a.val + j.1 * p ^ (N - 1) : ℕ) : ZMod (p ^ N)) =
      d.1 ((a.val + 0 * p ^ (N - 1) : ℕ) : ZMod (p ^ N))
    rw [Nat.cast_add, hmul, zero_mul, add_zero]
  · rw [hτapply, hc, liftCoset_apply, liftCoset_apply, map_sub, map_natCast, ZMod.natCast_self,
      sub_zero]

end PrimePowerCosets

section UnifiedPrimePowerFreeness

variable {R : Type*} [CommRing R]

/-- Drop a trivial left tensor factor `R` (`g₁ = 1`) from `TensorProduct.map 1 g - 1`. -/
theorem isFreeNilpotent_of_tensorMap_one {M : Type*} [AddCommGroup M] [Module R M]
    {g : Module.End R M} {q : ℕ}
    (h : IsFreeNilpotent (TensorProduct.map (1 : Module.End R R) g - 1) q) :
    IsFreeNilpotent (g - 1) q :=
  (isFreeNilpotent_iff_of_equiv (TensorProduct.lid R M)
    (TensorProduct.ext' fun _ _ => by simp [TensorProduct.lid_tmul, smul_sub])).mp h

variable {p N : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) (hN : 1 ≤ N)
include hp hp0 hN

/-- Unified ring-level Mackey tensor-freeness for ANY `addRight 1`-invariant monomial predicate `P`
excluding coset-constant exponent vectors `liftCoset hp hN c`. -/
theorem isFreeNilpotent_tensorMap_permFinsupp_prime_pow {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {g₁ : Module.End R M₁} (hg₁ : g₁ ^ (p ^ N) = 1)
    {P : (ZMod (p ^ N) →₀ ℕ) → Prop} (hP : IsAddRightInvariant (p ^ N) P)
    (hfree : ∀ c, ¬ P (liftCoset hp hN c))
    (b : Module.Basis {d : ZMod (p ^ N) →₀ ℕ // P d} R M₂) :
    IsFreeNilpotent
      (TensorProduct.map g₁
        (b.permEnd (permFinsuppSubtype (Equiv.addRight (1 : ZMod (p ^ N))) P hP)) - 1)
      (p ^ N) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact isFreeNilpotent_tensorMap_permEnd_sub_one
    (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 N) hg₁ b fun d =>
      (minimalPeriod_permFinsupp_prime_pow_eq_iff hp hN hP d).mpr fun ⟨c, hc⟩ =>
        hfree c (hc ▸ d.2)

/-- Ring-level Mackey tensor-freeness of `M₁ ⊗ Sym^b(ZMod (p^N) → R)` whenever `¬ p ∣ b`. -/
theorem isFreeNilpotent_tensorMap_symmetricAlgebra_regularShift {M₁ : Type*}
    [AddCommGroup M₁] [Module R M₁] {b : ℕ} (hb : ¬ p ∣ b)
    {g₁ : Module.End R M₁} (hg₁ : g₁ ^ (p ^ N) = 1) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    IsFreeNilpotent
      (TensorProduct.map g₁ (SymmetricAlgebra.mapDeg R (regularShift R (p ^ N)) b) - 1)
      (p ^ N) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [regularShift, SymmetricAlgebra.mapDeg_permEnd]
  exact isFreeNilpotent_tensorMap_permFinsupp_prime_pow hp hp0 hN hg₁
    (degree_invariant_mapDomain _ b)
    (fun c hc => hb (by rw [← hc, degree_liftCoset]; exact dvd_mul_right p _))
    (SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod (p ^ N))) b)

/-- `Sym^b(regularShift R (p ^ N)) - 1` is `p ^ N`-free whenever `¬ p ∣ b` (all `N ≥ 1`). -/
theorem isFreeNilpotent_symmetricAlgebra_regularShift_prime_pow {b : ℕ} (hb : ¬ p ∣ b) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    IsFreeNilpotent (SymmetricAlgebra.mapDeg R (regularShift R (p ^ N)) b - 1) (p ^ N) :=
  isFreeNilpotent_of_tensorMap_one <|
    isFreeNilpotent_tensorMap_symmetricAlgebra_regularShift hp hp0 hN hb
      (g₁ := (1 : Module.End R R)) (one_pow _)

end UnifiedPrimePowerFreeness

section CosetFreeSplitting

/-- Basis of `Submodule.span R (Set.range (b ∘ f))` for any basis `b` and injective `f`. -/
noncomputable def basisSpanRange {R M ι α : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) {f : α → ι} (hf : ∀ a c, f a = f c → a = c) :
    Module.Basis α R ↥(Submodule.span R (Set.range (b ∘ f))) :=
  let v : α → ↥(Submodule.span R (Set.range (b ∘ f))) := fun a =>
    ⟨b (f a), Submodule.subset_span ⟨a, rfl⟩⟩
  Basis.mk (v := v)
    (LinearIndependent.of_comp (Submodule.span R (Set.range (b ∘ f))).subtype
      (by convert b.linearIndependent.comp f (fun _ _ h => hf _ _ h); rfl))
    fun x _ => by
      obtain ⟨y, hy, hyx⟩ : x.1 ∈ (Submodule.span R (Set.range v)).map
          (Submodule.span R (Set.range (b ∘ f))).subtype := by
        rw [Submodule.map_span, show _ '' Set.range v = Set.range (b ∘ f) from
          Set.ext fun _ => by simp [v]]
        exact x.2
      exact Subtype.ext hyx ▸ hy

/-- Submodule of `Sym^m(ZMod q → R)` spanned by a family `f` of degree-`m` monomials. -/
noncomputable abbrev zmodMonomialSpan (R : Type*) [CommRing R] {q m : ℕ} [NeZero q] {α : Type*}
    (f : α → {d : ZMod q →₀ ℕ // d.degree = m}) :
    Submodule R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ZMod q → R) m) :=
  Submodule.span R (Set.range (SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod q)) m ∘ f))

/-- Any `addRight 1`-closed family of degree-`m` monomials spans a `Sym^m(regularShift)`-invariant
submodule. -/
theorem symmetricAlgebra_mapDeg_regularShift_span_invariant {R α : Type*} [CommRing R] {q m : ℕ}
    [NeZero q] (f : α → {d : ZMod q →₀ ℕ // d.degree = m})
    (hσ : ∀ a, ∃ a', Finsupp.mapDomain (Equiv.addRight (1 : ZMod q)) (f a).1 = (f a').1) :
    ∀ x ∈ zmodMonomialSpan R f,
      SymmetricAlgebra.mapDeg R (regularShift R q) m x ∈ zmodMonomialSpan R f := by
  change zmodMonomialSpan R f ≤
    (zmodMonomialSpan R f).comap (SymmetricAlgebra.mapDeg R (regularShift R q) m)
  refine Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun a => ?_
  obtain ⟨a', ha'⟩ := hσ a
  let B := SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod q)) m
  change SymmetricAlgebra.mapDeg R (regularShift R q) m (B (f a)) ∈
    Submodule.span R (Set.range (B ∘ f))
  rw [regularShift, SymmetricAlgebra.mapDeg_permEnd, Basis.permEnd_apply]
  exact Submodule.subset_span ⟨a', congrArg B (Subtype.ext ha'.symm)⟩

/-- Two `T`-invariant complements `F₀, K` of a `T`-invariant submodule `M₀` are equivariantly
isomorphic via `M ⧸ M₀`, so `q`-freeness transfers between them. -/
theorem isFreeNilpotent_of_isCompl_same {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {M₀ F₀ K : Submodule R M} {q : ℕ}
    (hF : IsCompl M₀ F₀) (hK : IsCompl M₀ K) (hM₀ : ∀ x ∈ M₀, T x ∈ M₀)
    {hF₀ : ∀ x ∈ F₀, T x ∈ F₀} {hK₀ : ∀ x ∈ K, T x ∈ K}
    (hfree : IsFreeNilpotent (T.restrict hF₀) q) :
    IsFreeNilpotent (T.restrict hK₀) q := by
  let qK := Submodule.quotientEquivOfIsCompl M₀ K hK
  let e := (Submodule.quotientEquivOfIsCompl M₀ F₀ hF).symm.trans qK
  refine (isFreeNilpotent_iff_of_equiv e (LinearMap.ext fun x => qK.symm.injective ?_)).mp hfree
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, e, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  change Submodule.Quotient.mk (T x.1) =
    Submodule.Quotient.mk (T (qK (Submodule.Quotient.mk x.1)).1)
  rw [Submodule.Quotient.eq, ← map_sub]
  exact hM₀ _ <| (Submodule.Quotient.eq (p := M₀)).mp
    (qK.symm_apply_apply (Submodule.Quotient.mk x.1)).symm

variable (R : Type*) [CommRing R] {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
include hp hN

/-- Predicate identifying the degree-`p` non-coset monomials on `ZMod (p ^ N)`. -/
abbrev isFreeDegPMonomial (d : ZMod (p ^ N) →₀ ℕ) : Prop :=
  d.degree = p ∧ ¬ ∃ a, d = cosetMonomial hp hN a

theorem isFreeDegPMonomial_invariant : IsAddRightInvariant (p ^ N) (isFreeDegPMonomial hp hN) :=
  fun d => by
    simp only [isFreeDegPMonomial, finsupp_degree_mapDomain_equiv]
    refine and_congr_right fun _ =>
      not_congr ⟨fun ⟨a, ha⟩ => ⟨a - 1, ?_⟩, fun ⟨a, ha⟩ => ⟨a + 1, ?_⟩⟩
    · have h1 := mapDomain_addRight_cosetMonomial hp hN (a - 1)
      rw [sub_add_cancel] at h1
      exact Finsupp.mapDomain_injective (Equiv.injective _) (ha.trans h1.symm)
    · rw [ha, mapDomain_addRight_cosetMonomial]

/-- Coset-monomial submodule `M₀ ≤ S^p(ZMod (p^N) → R)` spanned by `{cosetMonomial a}`. -/
noncomputable abbrev cosetSubmodule :
    Submodule R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ZMod (p ^ N) → R) p) :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  zmodMonomialSpan R fun a : ZMod (p ^ (N - 1)) =>
    ⟨cosetMonomial hp hN a, degree_cosetMonomial hp hN a⟩

/-- Complementary free-orbit submodule `F₀ ≤ S^p(ZMod (p^N) → R)` spanned by non-coset monomials. -/
noncomputable abbrev freeSubmodule :
    Submodule R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ZMod (p ^ N) → R) p) :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  zmodMonomialSpan R fun d : {d : ZMod (p ^ N) →₀ ℕ // isFreeDegPMonomial hp hN d} => ⟨d.1, d.2.1⟩

theorem isCompl_cosetSubmodule_freeSubmodule :
    IsCompl (cosetSubmodule R hp hN) (freeSubmodule R hp hN) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let B := SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod (p ^ N))) p
  let s : Set {d : ZMod (p ^ N) →₀ ℕ // d.degree = p} := {d | ∃ a, d.1 = cosetMonomial hp hN a}
  have hcos : cosetSubmodule R hp hN = Submodule.span R (B '' s) :=
    congrArg (Submodule.span R) <| Set.ext fun _ =>
      ⟨fun ⟨a, ha⟩ => ⟨⟨cosetMonomial hp hN a, degree_cosetMonomial hp hN a⟩, ⟨a, rfl⟩, ha⟩,
       fun ⟨_, ⟨a, ha⟩, hd⟩ => ⟨a, by convert hd using 1; exact congrArg B (Subtype.ext ha.symm)⟩⟩
  have hfr : freeSubmodule R hp hN = Submodule.span R (B '' sᶜ) :=
    congrArg (Submodule.span R) <| Set.ext fun _ =>
      ⟨fun ⟨d, hd⟩ => ⟨⟨d.1, d.2.1⟩, d.2.2, hd⟩, fun ⟨d, hnd, hd⟩ => ⟨⟨d.1, d.2, hnd⟩, hd⟩⟩
  rw [hcos, hfr]
  exact ⟨B.linearIndependent.disjoint_span_image disjoint_compl_right, by
    rw [codisjoint_iff, ← Submodule.span_union, ← Set.image_union, Set.union_compl_self,
      Set.image_univ, B.span_eq]⟩

/-- Equivariant basis equivalence `(ZMod (p ^ (N - 1)) → R) ≃ₗ[R] cosetSubmodule R hp hN`. -/
noncomputable def cosetSubmoduleEquiv :
    (ZMod (p ^ (N - 1)) → R) ≃ₗ[R] ↥(cosetSubmodule R hp hN) :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  (Pi.basisFun R (ZMod (p ^ (N - 1)))).equiv
    (basisSpanRange (SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod (p ^ N))) p)
      (f := fun a : ZMod (p ^ (N - 1)) => ⟨cosetMonomial hp hN a, degree_cosetMonomial hp hN a⟩)
      fun _ _ h => cosetMonomial_injective hp hN (congrArg Subtype.val h))
    (Equiv.refl _)

theorem cosetSubmoduleEquiv_single (a : ZMod (p ^ (N - 1))) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (cosetSubmoduleEquiv R hp hN (Pi.single a 1)).1 =
      SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod (p ^ N))) p
        ⟨cosetMonomial hp hN a, degree_cosetMonomial hp hN a⟩ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  unfold cosetSubmoduleEquiv
  rw [← Pi.basisFun_apply R (ZMod (p ^ (N - 1))) a, Basis.equiv_apply, Equiv.refl_apply]
  simp only [basisSpanRange, Basis.mk_apply]

theorem cosetSubmoduleEquiv_intertwine :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (cosetSubmodule R hp hN).subtype ∘ₗ (cosetSubmoduleEquiv R hp hN).toLinearMap ∘ₗ
        regularShift R (p ^ (N - 1)) =
      SymmetricAlgebra.mapDeg R (regularShift R (p ^ N)) p ∘ₗ
        (cosetSubmodule R hp hN).subtype ∘ₗ (cosetSubmoduleEquiv R hp hN).toLinearMap := by
  let : NeZero p := ⟨hp.ne_zero⟩
  refine (Pi.basisFun R (ZMod (p ^ (N - 1)))).ext fun a => ?_
  simp only [comp_apply, Pi.basisFun_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
    regularShift_single, cosetSubmoduleEquiv_single]
  rw [regularShift, SymmetricAlgebra.mapDeg_permEnd, Basis.permEnd_apply]
  exact congrArg _ (Subtype.ext (mapDomain_addRight_cosetMonomial hp hN a).symm)

/-- Degree-`p` regular-shift nilpotent endomorphism `Sym^p(regularShift R (p ^ N)) - 1`. -/
noncomputable abbrev regularShiftSymDegPSubOne :
    Module.End R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ZMod (p ^ N) → R) p) :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  SymmetricAlgebra.mapDeg R (regularShift R (p ^ N)) p - 1

section DegreePChar

variable (hp0 : (p : R) = 0)
include hp0

omit hN in
/-- Degree-`p` pure-power projection `S^p M →ₗ[R] frobTwist (ZMod (p ^ k) → R)` along `f`. -/
noncomputable def zmodPurePowProj {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ)
    (f : M →ₗ[R] (ZMod (p ^ k) → R)) :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  purePowProj hp.ne_zero (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0)
    (Pi.basisFun R (ZMod (p ^ k))) ∘ₗ SymmetricAlgebra.mapDeg R f p

omit hN in
theorem zmodPurePowProj_intertwine {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ)
    {g : Module.End R M} {f : M →ₗ[R] (ZMod (p ^ k) → R)}
    (hf : ∀ [NeZero p], f ∘ₗ g = regularShift R (p ^ k) ∘ₗ f) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    zmodPurePowProj R hp hp0 k f ∘ₗ SymmetricAlgebra.mapDeg R g p =
      TruncatedSymmetricAlgebra.frobTwistMap R p (regularShift R (p ^ k)) ∘ₗ
        zmodPurePowProj R hp hp0 k f := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [zmodPurePowProj, comp_assoc, ← SymmetricAlgebra.mapDeg_comp, hf, SymmetricAlgebra.mapDeg_comp,
    ← comp_assoc, regularShift, purePowProj_intertwine_permEnd, comp_assoc]

/-- Canonical projection `S^p(ZMod (p^N) → R) →ₗ[R] frobTwist R (ZMod (p^(N-1)) → R) p`. -/
noncomputable abbrev zmodCastDegPProj :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  zmodPurePowProj R hp hp0 (N - 1)
    (funPushforward R (ZMod.castHom (pow_dvd_pow p (Nat.sub_le N 1)) (ZMod (p ^ (N - 1)))))

/-- `zmodCastDegPProj` sends each coset monomial `e_a` to `frobTwistPow (Pi.single a 1)`. -/
theorem purePowProj_mapDeg_zmodCast_cosetSubmoduleEquiv (a : ZMod (p ^ (N - 1))) :
    zmodCastDegPProj R hp hp0 (cosetSubmoduleEquiv R hp hN (Pi.single a 1)).1 =
      TruncatedSymmetricAlgebra.frobTwistPow R (ZMod (p ^ (N - 1)) → R) p (Pi.single a 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  dsimp only [zmodCastDegPProj, zmodPurePowProj, comp_apply]
  rw [cosetSubmoduleEquiv_single, SymmetricAlgebra.mapDeg_funPushforward,
    ← Pi.basisFun_apply R (ZMod (p ^ (N - 1))) a]
  convert purePowProj_monomialBasis_single hp.ne_zero
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0) (Pi.basisFun R _) a using 1
  exact congrArg _ (congrArg _ (Subtype.ext (mapDomain_castHom_cosetMonomial hp hN a)))

/-- `freeSubmodule` is `p ^ N`-free via `isFreeNilpotent_tensorMap_permFinsupp_prime_pow`. -/
theorem isFreeNilpotent_freeSubmodule :
    IsFreeNilpotent ((regularShiftSymDegPSubOne R hp).restrict (p := freeSubmodule R hp hN)
      fun x hx => sub_mem
        (letI : NeZero p := ⟨hp.ne_zero⟩
        symmetricAlgebra_mapDeg_regularShift_span_invariant _
          (fun d => ⟨permFinsuppSubtype (Equiv.addRight (1 : ZMod (p ^ N))) _
            (isFreeDegPMonomial_invariant hp hN) d, rfl⟩) x hx) hx) (p ^ N) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let b_free := basisSpanRange (SymmetricAlgebra.monomialBasis R (Pi.basisFun R (ZMod (p ^ N))) p)
    (f := fun d : {d : ZMod (p ^ N) →₀ ℕ // isFreeDegPMonomial hp hN d} => ⟨d.1, d.2.1⟩)
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hfree_pred : ∀ c, ¬ isFreeDegPMonomial hp hN (liftCoset hp hN c) := fun c ⟨hdeg, hnc⟩ => by
    have hsum : ∑ a : ZMod (p ^ (N - 1)), c a = 1 :=
      Nat.eq_of_mul_eq_mul_left hp.pos ((degree_liftCoset hp hN c ▸ hdeg).trans (mul_one p).symm)
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ a, c a ≠ 0)
    have hrest : ∀ a, a ≠ a₀ → c a = 0 := fun a hne => by
      have hle : c a₀ + c a ≤ 1 := hsum ▸ Finset.add_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a₀) (Finset.mem_univ a) hne.symm
      omega
    have hca₀ : c a₀ = 1 := by rwa [Finset.sum_eq_single a₀ (fun a _ => hrest a) (by simp)] at hsum
    exact hnc ⟨a₀, congrArg (liftCoset hp hN) (funext fun a => by
      rcases eq_or_ne a a₀ with rfl | h <;> simp [*, Pi.single_eq_of_ne])⟩
  have hperm : ∀ hf, (regularShiftSymDegPSubOne R hp).restrict (p := freeSubmodule R hp hN) hf =
      b_free.permEnd (permFinsuppSubtype (Equiv.addRight (1 : ZMod (p ^ N))) _
        (isFreeDegPMonomial_invariant hp hN)) - 1 := fun _ =>
    b_free.ext fun d => Subtype.ext <| by
      simp only [LinearMap.restrict_apply, regularShiftSymDegPSubOne, LinearMap.sub_apply,
        Module.End.one_eq_id, id_apply, Submodule.coe_sub, Basis.permEnd_apply]
      simp only [b_free, basisSpanRange, Basis.mk_apply]
      rw [regularShift, SymmetricAlgebra.mapDeg_permEnd, Basis.permEnd_apply]
      rfl
  rw [hperm]
  exact isFreeNilpotent_of_tensorMap_one <|
    isFreeNilpotent_tensorMap_permFinsupp_prime_pow hp hp0 hN (g₁ := (1 : Module.End R R))
      (one_pow _) (isFreeDegPMonomial_invariant hp hN) hfree_pred b_free

/-- `ker (zmodCastDegPProj R hp hp0)` is `p ^ N`-free via `freeSubmodule`. -/
theorem isFreeNilpotent_ker_purePowProj_zmodCast :
    IsFreeNilpotent ((regularShiftSymDegPSubOne R (N := N) hp).restrict
      (p := LinearMap.ker (zmodCastDegPProj R (N := N) hp hp0)) fun x hx =>
        LinearMap.mem_ker.mpr <| by
          have : NeZero p := ⟨hp.ne_zero⟩
          simpa [regularShiftSymDegPSubOne, map_sub, LinearMap.mem_ker.mp hx] using
            LinearMap.congr_fun (zmodPurePowProj_intertwine R hp hp0 (N - 1)
              (f := funPushforward R (ZMod.castHom (pow_dvd_pow p (Nat.sub_le N 1)) _))
              (g := regularShift R (p ^ N)) ((Pi.basisFun R _).ext fun _ => by
                simp [regularShift_single, map_add, map_one])) x) (p ^ N) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let Φ := zmodCastDegPProj R (N := N) hp hp0
  let bpow := TruncatedSymmetricAlgebra.powBasis R hp.ne_zero
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0) (Pi.basisFun R (ZMod (p ^ (N - 1))))
  let e_cos := (bpow.equiv (Pi.basisFun R (ZMod (p ^ (N - 1)))) (Equiv.refl _)).trans
    (cosetSubmoduleEquiv R hp hN)
  let s := (cosetSubmodule R hp hN).subtype ∘ₗ e_cos.toLinearMap
  have hΦs : Φ ∘ₗ s = LinearMap.id := bpow.ext fun a => by
    simp only [comp_apply, id_apply, s, e_cos, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
      LinearEquiv.trans_apply, Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply]
    rw [TruncatedSymmetricAlgebra.powBasis_apply, Pi.basisFun_apply]
    exact purePowProj_mapDeg_zmodCast_cosetSubmoduleEquiv R hp hN hp0 a
  have hcomplK : IsCompl (cosetSubmodule R hp hN) (LinearMap.ker Φ) :=
    ⟨Submodule.disjoint_def.mpr fun x hxM hxK => by
        have h := congrArg s (LinearMap.congr_fun hΦs (e_cos.symm ⟨x, hxM⟩))
        simpa only [s, comp_apply, id_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
          LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp hxK, map_zero] using h.symm,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ => by
        rw [show x = s (Φ x) + (x - s (Φ x)) by abel]
        exact Submodule.add_mem_sup (e_cos (Φ x)).2
          (LinearMap.mem_ker.mpr (by rw [map_sub, ← comp_apply, hΦs, id_apply, sub_self]))⟩
  refine isFreeNilpotent_of_isCompl_same (isCompl_cosetSubmodule_freeSubmodule R hp hN) hcomplK
    (fun x hx => sub_mem (symmetricAlgebra_mapDeg_regularShift_span_invariant (R := R)
      (fun a : ZMod (p ^ (N - 1)) => ⟨cosetMonomial hp hN a, degree_cosetMonomial hp hN a⟩)
      (fun a => ⟨a + 1, mapDomain_addRight_cosetMonomial hp hN a⟩) x hx) hx)
    (isFreeNilpotent_freeSubmodule R hp hN hp0)

end DegreePChar

end CosetFreeSplitting

end Module.End
