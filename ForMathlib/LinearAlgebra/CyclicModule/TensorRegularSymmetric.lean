/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.MackeyTensor
import ForMathlib.LinearAlgebra.End.CyclicSplit
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.Comul

/-!
# Symmetric Powers of `V ⊗ J_p` Under `1 + shift_p.lTensor V`

Generalizes `RegularSymmetric.lean` from `V = R` to an arbitrary free `R`-module `V` over
`[CommRing R]` in independent universes `{R : Type u}`, `{V : Type v}` (no `[Module.Finite]`):
`tensorUnipShortExact`, Mackey `p`-freeness `isFreeNilpotent_tensorMap_symmetricAlgebra_lTensor_shift`,
and `symDegP_lTensor_kerSplitData` / `symDegP_lTensor_kerBottomLayerEquiv` for ALL primes `p`.
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Module.End

universe u v

/-- Split short exact sequence `0 → V ⊗ J_{n-1} → V ⊗ J_n → V ⊗ J_1 → 0` for `1 ≤ n` over an
arbitrary `[CommRing R]` and arbitrary `R`-module `V`. -/
noncomputable def tensorUnipShortExact {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V]
    [Module R V] {n : ℕ} (hn : 1 ≤ n) :
    ShortExact (1 + (JordanBlock.shift R (n - 1)).lTensor V)
      (1 + (JordanBlock.shift R n).lTensor V) (1 + (JordanBlock.shift R 1).lTensor V) := by
  let S := (JordanBlock.unipShortExact R hn).lTensorOfSplit (V := V) (JordanBlock.«section» R hn)
    (JordanBlock.proj_comp_section R hn)
  have hunip : ∀ d, (1 : Module.End R (V ⊗[R] (Fin d → R))) + (JordanBlock.shift R d).lTensor V =
      (JordanBlock.unip R d).lTensor V := fun d =>
    TensorProduct.ext' fun _ _ => by simp [JordanBlock.unip]
  exact
    { i := S.i, q := S.q, injective_i := S.injective_i, surjective_q := S.surjective_q
      exact := S.exact
      intertwine_i := by rw [hunip, hunip]; exact S.intertwine_i
      intertwine_q := by rw [hunip, hunip]; exact S.intertwine_q }

section OrbitMonomials

variable {ι : Type*} {p : ℕ} [NeZero p]

/-- Coordinatewise shift `(i, z) ↦ (i, z + 1)` on `ι × ZMod p`. -/
def prodShiftPerm : Equiv.Perm (ι × ZMod p) :=
  Equiv.prodCongr (Equiv.refl ι) (Equiv.addRight (1 : ZMod p))

/-- Induced permutation of degree-`a` monomials in `ι × ZMod p →₀ ℕ`. -/
noncomputable def prodShiftPermDeg (a : ℕ) :
    Equiv.Perm {d : ι × ZMod p →₀ ℕ // d.degree = a} :=
  permFinsuppSubtype (prodShiftPerm (ι := ι) (p := p)) _ (degree_invariant_mapDomain _ a)

/-- Restriction of `prodShiftPermDeg a` to non-fixed degree-`a` monomials. -/
noncomputable def prodShiftPermNonFix (a : ℕ) :
    Equiv.Perm {d // prodShiftPermDeg (ι := ι) (p := p) a d ≠ d} where
  toFun x := ⟨prodShiftPermDeg a x.1, fun h => x.2 ((prodShiftPermDeg a).injective h)⟩
  invFun x := ⟨(prodShiftPermDeg a).symm x.1, fun h =>
    x.2 (by simpa using congrArg (prodShiftPermDeg a) h)⟩
  left_inv x := Subtype.ext ((prodShiftPermDeg a).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((prodShiftPermDeg a).apply_symm_apply x.1)

theorem prodShiftPermDeg_pow (a : ℕ) :
    (prodShiftPermDeg (ι := ι) (p := p) a) ^ p = 1 := by
  have hpow : ∀ k : ℕ, (prodShiftPerm (ι := ι) (p := p)) ^ k =
      Equiv.prodCongr (Equiv.refl ι) ((Equiv.addRight (1 : ZMod p)) ^ k) := fun k => by
    induction k with
    | zero => ext ⟨_, _⟩ <;> rfl
    | succ k ih =>
      rw [pow_succ', ih]
      ext ⟨_, _⟩ <;> simp [prodShiftPerm, pow_succ', add_assoc]
  exact Equiv.ext fun d => Subtype.ext <| by
    rw [prodShiftPermDeg, permFinsuppSubtype_pow_val, hpow, addRight_pow_eq_one]
    simp

theorem mapDomain_prodShiftPerm_fixed_iff (d : ι × ZMod p →₀ ℕ) :
    Finsupp.mapDomain (prodShiftPerm (ι := ι) (p := p)) d = d ↔
      ∀ i z, d (i, z) = d (i, 0) := by
  refine ⟨fun h i => ?_, fun h => Finsupp.ext fun ⟨i, z⟩ => by
    rw [Finsupp.mapDomain_equiv_apply]
    simp [prodShiftPerm, h i]⟩
  have hstep : ∀ z : ZMod p, d (i, z + 1) = d (i, z) := fun z => by
    have hz := congrArg (fun f : ι × ZMod p →₀ ℕ => f (i, z + 1)) h
    rw [Finsupp.mapDomain_equiv_apply] at hz
    simpa [prodShiftPerm] using hz.symm
  have hnat : ∀ k : ℕ, d (i, (k : ZMod p)) = d (i, 0) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => simpa [Nat.cast_succ] using (hstep (k : ZMod p)).trans ih
  exact fun z => by simpa [ZMod.natCast_zmod_val] using hnat z.val

variable [DecidableEq ι]

theorem degree_eq_mul_of_prodShiftPerm_fixed {d : ι × ZMod p →₀ ℕ}
    (h : Finsupp.mapDomain (prodShiftPerm (ι := ι) (p := p)) d = d) :
    d.degree = p * ∑ i ∈ (d.support.image Prod.fst), d (i, 0) := by
  have hcon := (mapDomain_prodShiftPerm_fixed_iff d).mp h
  have hsub : d.support ⊆ (d.support.image Prod.fst) ×ˢ (Finset.univ : Finset (ZMod p)) :=
    fun ⟨i, z⟩ hm => Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_, hm, rfl⟩, Finset.mem_univ z⟩
  change ∑ x ∈ d.support, d x = _
  rw [Finset.sum_subset hsub (fun _ _ hne => Finsupp.notMem_support_iff.mp hne),
    Finset.sum_product, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [hcon i, ZMod.card]

/-- The degree-`p` orbit monomial `∑_{z : ZMod p} e_{(i, z)}` in `ι × ZMod p →₀ ℕ`. -/
noncomputable def orbitFinsupp (i : ι) : ι × ZMod p →₀ ℕ :=
  ∑ z : ZMod p, Finsupp.single (i, z) 1

theorem orbitFinsupp_apply (i j : ι) (a : ZMod p) :
    orbitFinsupp (p := p) i (j, a) = if j = i then 1 else 0 := by
  simp only [orbitFinsupp, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  split_ifs with hj
  · subst hj
    simp
  · simp [Ne.symm hj]

theorem orbitFinsupp_support (i : ι) :
    (orbitFinsupp (p := p) i).support = Finset.univ.image (fun z : ZMod p => (i, z)) := by
  ext ⟨j, a⟩
  simp only [Finsupp.mem_support_iff, orbitFinsupp_apply, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, Ne.symm hj]

omit [DecidableEq ι] in
theorem degree_orbitFinsupp (i : ι) : (orbitFinsupp (p := p) i).degree = p := by
  classical
  change ∑ x ∈ (orbitFinsupp (p := p) i).support, orbitFinsupp i x = p
  rw [orbitFinsupp_support, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  simp [orbitFinsupp_apply, ZMod.card]

omit [DecidableEq ι] in
theorem fixed_deg_p_iff {d : ι × ZMod p →₀ ℕ} (hd : d.degree = p) :
    Finsupp.mapDomain (prodShiftPerm (ι := ι) (p := p)) d = d ↔
      ∃ i : ι, d = orbitFinsupp i := by
  classical
  refine ⟨fun hfix => ?_, fun ⟨i, hi⟩ => hi ▸ (mapDomain_prodShiftPerm_fixed_iff _).mpr fun j z =>
    by simp [orbitFinsupp_apply]⟩
  have hsum1 : ∑ i ∈ d.support.image Prod.fst, d (i, 0) = 1 :=
    Nat.eq_of_mul_eq_mul_left (NeZero.pos p)
      (by simpa [hd] using (degree_eq_mul_of_prodShiftPerm_fixed hfix).symm)
  obtain ⟨i₀, hi₀, hne0⟩ : ∃ i₀ ∈ d.support.image Prod.fst, d (i₀, 0) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega)
  have hsum_erase := Finset.add_sum_erase (d.support.image Prod.fst) (fun i => d (i, 0)) hi₀
  have hrest : ∑ i ∈ (d.support.image Prod.fst).erase i₀, d (i, 0) = 0 := by omega
  refine ⟨i₀, Finsupp.ext fun ⟨j, a⟩ => ?_⟩
  rw [(mapDomain_prodShiftPerm_fixed_iff d).mp hfix j a, orbitFinsupp_apply]
  by_cases hj : j = i₀
  · subst hj
    simp [show d (j, 0) = 1 by omega]
  · simp only [hj, ↓reduceIte]
    by_contra hne
    exact hne ((Finset.sum_eq_zero_iff.mp hrest) j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hne, rfl⟩⟩))

end OrbitMonomials

/-- Equivalence splitting degree-`p` monomials into fixed orbits `ι` and non-fixed monomials. -/
noncomputable def orbitSplitEquiv (ι : Type*) (p : ℕ) [NeZero p] :
    ι ⊕ {d // prodShiftPermDeg (ι := ι) (p := p) p d ≠ d} ≃
      {d : ι × ZMod p →₀ ℕ // d.degree = p} := by
  classical
  let σp := prodShiftPermDeg (ι := ι) (p := p) p
  exact
    { toFun := Sum.elim (fun i => ⟨orbitFinsupp i, degree_orbitFinsupp i⟩) Subtype.val
      invFun := fun d => if h : σp d = d then
          Sum.inl ((fixed_deg_p_iff d.2).mp (congrArg Subtype.val h)).choose
        else Sum.inr ⟨d, h⟩
      left_inv := fun s => by
        rcases s with i | ⟨d, hd⟩
        · have hfix : σp ⟨orbitFinsupp i, degree_orbitFinsupp i⟩ =
              ⟨orbitFinsupp i, degree_orbitFinsupp i⟩ :=
            Subtype.ext ((fixed_deg_p_iff (degree_orbitFinsupp i)).mpr ⟨i, rfl⟩)
          simp only [Sum.elim_inl, hfix, ↓reduceDIte, Sum.inl.injEq]
          by_contra hne
          have h0 := congrArg (fun f : ι × ZMod p →₀ ℕ => f (i, (0 : ZMod p)))
            ((fixed_deg_p_iff (degree_orbitFinsupp (p := p) i)).mp
              (congrArg Subtype.val hfix)).choose_spec
          simp [orbitFinsupp_apply, Ne.symm hne] at h0
        · exact dite_eq_right hd
      right_inv := fun d => by
        by_cases h : σp d = d
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
          exact Subtype.ext ((fixed_deg_p_iff d.2).mp (congrArg Subtype.val h)).choose_spec.symm
        · simp only [h, ↓reduceDIte, Sum.elim_inr] }

/-- Linear equivalence splitting degree-`p` monomials into fixed-orbit and non-fixed parts. -/
noncomputable def orbitFinsuppSplitEquiv (R : Type u) [CommRing R] (ι : Type v) (p : ℕ)
    [NeZero p] :
    ({d : ι × ZMod p →₀ ℕ // d.degree = p} →₀ R) ≃ₗ[R]
      (ι →₀ R) × ({d // prodShiftPermDeg (ι := ι) (p := p) p d ≠ d} →₀ R) :=
  (Finsupp.domLCongr (orbitSplitEquiv ι p).symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp R)

/-- Permutation endomorphism induced by `prodShiftPermNonFix p` on non-fixed monomials. -/
noncomputable def nonFixPermEnd (R : Type u) [CommRing R] (ι : Type v) (p : ℕ) [NeZero p] :
    Module.End R ({d // prodShiftPermDeg (ι := ι) (p := p) p d ≠ d} →₀ R) :=
  (Finsupp.basisSingleOne (ι := {d // prodShiftPermDeg (ι := ι) (p := p) p d ≠ d})
    (R := R)).permEnd (prodShiftPermNonFix (ι := ι) (p := p) p)

theorem isFreeNilpotent_nonFixPermEnd {R : Type u} [CommRing R] {ι : Type v}
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp0 : (p : R) = 0) :
    IsFreeNilpotent (nonFixPermEnd R ι p - 1) p := by
  have hval : ∀ k (x : {d // prodShiftPermDeg (ι := ι) (p := p) p d ≠ d}),
      (((prodShiftPermNonFix (ι := ι) (p := p) p) ^ k) x).1 =
        ((prodShiftPermDeg (ι := ι) (p := p) p) ^ k) x.1 := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact congrArg (prodShiftPermDeg p) ih
  exact Module.Basis.isFreeNilpotent_permEnd_sub_one_prime
    (b := Finsupp.basisSingleOne (ι := {d // prodShiftPermDeg (ι := ι) (p := p) p d ≠ d}) (R := R))
    hp hp0 (Equiv.ext fun x => Subtype.ext (by rw [hval, prodShiftPermDeg_pow]; rfl))
    fun x h => x.2 (congrArg Subtype.val h)

theorem orbitFinsuppSplitEquiv_intertwine (R : Type u) [CommRing R] (ι : Type v) (p : ℕ)
    [NeZero p] :
    (orbitFinsuppSplitEquiv R ι p).toLinearMap ∘ₗ
        Finsupp.lmapDomain R R (prodShiftPermDeg (ι := ι) (p := p) p) =
      LinearMap.id.prodMap (nonFixPermEnd R ι p) ∘ₗ
        (orbitFinsuppSplitEquiv R ι p).toLinearMap := by
  refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring <| ?_
  obtain ⟨s, rfl⟩ := (orbitSplitEquiv ι p).surjective d
  rcases s with i | x
  · have hfix : prodShiftPermDeg (ι := ι) (p := p) p (orbitSplitEquiv ι p (Sum.inl i)) =
        orbitSplitEquiv ι p (Sum.inl i) :=
      Subtype.ext ((fixed_deg_p_iff (degree_orbitFinsupp i)).mpr ⟨i, rfl⟩)
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hfix, orbitFinsuppSplitEquiv,
      LinearEquiv.trans_apply, Finsupp.domLCongr_single, Equiv.symm_apply_apply]
    ext j <;> simp
  · have hstep : prodShiftPermDeg (ι := ι) (p := p) p (orbitSplitEquiv ι p (Sum.inr x)) =
        orbitSplitEquiv ι p (Sum.inr (prodShiftPermNonFix p x)) := rfl
    have hR : ∀ y : {d // prodShiftPermDeg (ι := ι) (p := p) p d ≠ d},
        (Finsupp.sumFinsuppLEquivProdFinsupp R
          (Finsupp.single (Sum.inr (α := ι) y) (1 : R))).2 = Finsupp.single y 1 :=
      fun y => by ext k; simp
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hstep, orbitFinsuppSplitEquiv,
      LinearEquiv.trans_apply, Finsupp.domLCongr_single, Equiv.symm_apply_apply]
    ext j
    · simp
    · rw [hR, prodMap_apply, hR]
      change (Finsupp.single (prodShiftPermNonFix p x) (1 : R)) j =
        (Finsupp.basisSingleOne.permEnd (prodShiftPermNonFix p) (Finsupp.basisSingleOne x)) j
      rw [Basis.permEnd_apply]
      rfl

/-- Canonical right-unit equivalence `V ⊗[R] (Fin 1 → R) ≃ₗ[R] V`. -/
noncomputable def tensorFinOneEquiv (R : Type u) [CommRing R] (V : Type v) [AddCommGroup V]
    [Module R V] : (V ⊗[R] (Fin 1 → R)) ≃ₗ[R] V :=
  (TensorProduct.congr (.refl R V) (LinearEquiv.funUnique (Fin 1) R R)).trans
    (TensorProduct.rid R V)

section TensorRegularSym

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V] [Module.Free R V]
  {p : ℕ} [NeZero p] (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

/-- Conjugation equivalence `V ⊗ J_p ≃ₗ[R] V ⊗ (ZMod p → R)` intertwining `1 + shift_p.lTensor V`
with `permEnd prodShiftPerm`. -/
noncomputable def regularShiftTensorEquiv :
    (V ⊗[R] (Fin p → R)) ≃ₗ[R] (V ⊗[R] (ZMod p → R)) :=
  TensorProduct.congr (.refl R V)
    (regularShiftEquivJordanBlock R p fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0)

theorem regularShiftTensorEquiv_intertwine :
    let bE := (Module.Free.chooseBasis R V).tensorProduct (Pi.basisFun R (ZMod p))
    (regularShiftTensorEquiv (V := V) hp hp0).toLinearMap ∘ₗ
        (1 + (JordanBlock.shift R p).lTensor V) =
      bE.permEnd prodShiftPerm ∘ₗ (regularShiftTensorEquiv (V := V) hp hp0).toLinearMap := by
  intro bE
  have hperm : bE.permEnd prodShiftPerm = (regularShift R p).lTensor V :=
    bE.ext fun ⟨i, z⟩ => by
      rw [Basis.permEnd_apply]
      simp [bE, prodShiftPerm, regularShift_single]
  rw [hperm]
  exact TensorProduct.ext' fun v u => by
    have hu := LinearMap.congr_fun
      (regularShiftEquivJordanBlock_intertwine_unip R p fun _ =>
        choose_prime_eq_zero_of_natCast_eq_zero hp hp0) u
    simpa [regularShiftTensorEquiv, JordanBlock.unip, TensorProduct.tmul_add] using
      congrArg (v ⊗ₜ[R] ·) hu

theorem mapDeg_regularShiftTensorEquiv_intertwine (a : ℕ) :
    let bE := (Module.Free.chooseBasis R V).tensorProduct (Pi.basisFun R (ZMod p))
    (SymmetricAlgebra.mapDegEquiv R (regularShiftTensorEquiv (V := V) hp hp0) a).toLinearMap ∘ₗ
        SymmetricAlgebra.mapDeg R (1 + (JordanBlock.shift R p).lTensor V) a =
      (SymmetricAlgebra.monomialBasis R bE a).permEnd (prodShiftPermDeg a) ∘ₗ
        (SymmetricAlgebra.mapDegEquiv R
          (regularShiftTensorEquiv (V := V) hp hp0) a).toLinearMap := by
  dsimp only
  rw [prodShiftPermDeg, ← SymmetricAlgebra.mapDeg_permEnd]
  exact (SymmetricAlgebra.mapDeg_comp R _ _ a).symm.trans
    ((congrArg (fun u => SymmetricAlgebra.mapDeg R u a)
      (regularShiftTensorEquiv_intertwine (V := V) hp hp0)).trans
      (SymmetricAlgebra.mapDeg_comp R _ _ a))

/-- Ring-level Mackey `p`-freeness of `g₁ ⊗ S^a(1 + shift_p.lTensor V) - 1` whenever `g₁ ^ p = 1`
and `¬ p ∣ a`, over arbitrary `[CommRing R]`, free `V`, and arbitrary `M₁`. -/
theorem isFreeNilpotent_tensorMap_symmetricAlgebra_lTensor_shift
    {M₁ : Type*} [AddCommGroup M₁] [Module R M₁] {g₁ : Module.End R M₁} (hg₁ : g₁ ^ p = 1)
    {a : ℕ} (ha : ¬ p ∣ a) :
    IsFreeNilpotent (TensorProduct.map g₁
      (SymmetricAlgebra.mapDeg R (1 + (JordanBlock.shift R p).lTensor V) a) - 1) p := by
  classical
  let bE := (Module.Free.chooseBasis R V).tensorProduct (Pi.basisFun R (ZMod p))
  have hper : ∀ d, Function.minimalPeriod
      (prodShiftPermDeg (ι := Module.Free.ChooseBasisIndex R V) (p := p) a) d = p := fun d =>
    ((Nat.dvd_prime hp).mp (minimalPeriod_dvd_of_pow_apply_eq
      (by rw [prodShiftPermDeg_pow]; rfl))).resolve_left fun h1 => ha
      ⟨_, d.2.symm.trans (degree_eq_mul_of_prodShiftPerm_fixed
        (congrArg Subtype.val (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)))⟩
  let eT := TensorProduct.congr (.refl R M₁)
    (SymmetricAlgebra.mapDegEquiv R (regularShiftTensorEquiv (V := V) hp hp0) a)
  exact (isFreeNilpotent_iff_of_equiv eT
      (intertwine_sub_one_iff.mpr <| TensorProduct.ext' fun ω s => by
        simp only [comp_apply, LinearEquiv.coe_toLinearMap, eT, TensorProduct.congr_tmul,
          LinearEquiv.refl_apply, TensorProduct.map_tmul]
        exact congrArg (g₁ ω ⊗ₜ[R] ·)
          (LinearMap.congr_fun (mapDeg_regularShiftTensorEquiv_intertwine (V := V) hp hp0 a) s))).mpr
    (isFreeNilpotent_tensorMap_permEnd_sub_one
      (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0) hg₁
      (SymmetricAlgebra.monomialBasis R bE a) hper)

private theorem symDegP_lTensor_hcomp_inl :
    let π₀ : (V ⊗[R] (Fin p → R)) →ₗ[R] V :=
      (tensorFinOneEquiv R V).toLinearMap ∘ₗ (JordanBlock.proj R hp.one_le).lTensor V
    let bV := Module.Free.chooseBasis R V
    let bE := bV.tensorProduct (Pi.basisFun R (ZMod p))
    let eAll := ((SymmetricAlgebra.mapDegEquiv R (regularShiftTensorEquiv (V := V) hp hp0) p).trans
      (SymmetricAlgebra.monomialBasis R bE p).repr).trans
        (orbitFinsuppSplitEquiv R (Module.Free.ChooseBasisIndex R V) p)
    SymmetricAlgebra.mapDeg R π₀ p ∘ₗ eAll.symm.toLinearMap ∘ₗ inl R _ _ =
      (TruncatedSymmetricAlgebra.frobTwist R V p).subtype ∘ₗ
        (TruncatedSymmetricAlgebra.powBasis R hp.ne_zero
          (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0) bV).repr.symm.toLinearMap := by
  classical
  intro π₀ bV bE eAll
  let ι := Module.Free.ChooseBasisIndex R V
  let eReg := regularShiftTensorEquiv (V := V) hp hp0
  have hp1_unip : JordanBlock.proj R hp.one_le ∘ₗ JordanBlock.unip R p =
      JordanBlock.proj R hp.one_le :=
    LinearMap.ext fun _ => funext fun _ => by
      simp [JordanBlock.proj, JordanBlock.unip, JordanBlock.shift]
  refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring <| Subtype.ext ?_
  have heinv : eAll.symm (Finsupp.single i 1, 0) = (SymmetricAlgebra.mapDegEquiv R eReg p).symm
      (SymmetricAlgebra.monomialBasis R bE p (orbitSplitEquiv ι p (Sum.inl i))) :=
    eAll.injective <| by
      rw [eAll.apply_symm_apply]
      simp only [eAll, eReg, ι, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        Basis.repr_self, orbitFinsuppSplitEquiv, Finsupp.domLCongr_single]
      ext j <;> simp
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lsingle_apply, inl_apply, heinv,
    Basis.repr_symm_single, TruncatedSymmetricAlgebra.powBasis_apply, Submodule.coe_subtype,
    one_smul]
  change SymmetricAlgebra.map R π₀ (SymmetricAlgebra.map R eReg.symm.toLinearMap
    (SymmetricAlgebra.monomialBasis R bE p ⟨orbitFinsupp i, degree_orbitFinsupp i⟩).1) =
    (SymmetricAlgebra.ι R V (bV i)) ^ p
  rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, SymmetricAlgebra.coe_monomialBasis,
    map_finsuppProd]
  have hproj : ∀ z : ZMod p, (π₀ ∘ₗ eReg.symm.toLinearMap) (bE (i, z)) = bV i := fun z => by
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, bE, Basis.tensorProduct_apply,
      Pi.basisFun_apply, eReg, regularShiftTensorEquiv, TensorProduct.congr_symm,
      TensorProduct.congr_tmul, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
      regularShiftEquivJordanBlock_symm_single, π₀, LinearMap.lTensor_tmul]
    rw [← comp_apply,
      show JordanBlock.proj R hp.one_le ∘ₗ (JordanBlock.unip R p ^ z.val) =
          JordanBlock.proj R hp.one_le by
        simpa [one_pow, id_comp] using comp_pow_eq_pow_comp (by simpa using hp1_unip :
          JordanBlock.proj R hp.one_le ∘ₗ JordanBlock.unip R p =
            LinearMap.id ∘ₗ JordanBlock.proj R hp.one_le) z.val,
      JordanBlock.proj_single_zero R hp.one_le Nat.zero_lt_one]
    simp [tensorFinOneEquiv]
  rw [Finsupp.prod, Finset.prod_congr rfl fun x _ => map_pow _ _ _,
    orbitFinsupp_support, Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  simp [SymmetricAlgebra.map_apply_ι, hproj, orbitFinsupp_apply, ZMod.card]

/-- Bundled `KerSplitData` splitting `S^p(V ⊗ J_p) - 1` into fixed orbit monomials (`frobTwist`)
and `p`-free non-fixed monomials for all primes `p` over `[CommRing R] [Module.Free R V]`. -/
noncomputable def symDegP_lTensor_kerSplitData :
    KerSplitData
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R V p)
      (Module.Free.ChooseBasisIndex R V →₀ R)
      (SymmetricAlgebra.mapDeg R (1 + (JordanBlock.shift R p).lTensor V) p - 1)
      (nonFixPermEnd R (Module.Free.ChooseBasisIndex R V) p - 1) p where
  hn := hp.two_le
  hF := isFreeNilpotent_nonFixPermEnd hp hp0
  π := SymmetricAlgebra.mapDeg R
    ((tensorFinOneEquiv R V).toLinearMap ∘ₗ (JordanBlock.proj R hp.one_le).lTensor V) p
  surjective_π := SymmetricAlgebra.mapDeg_surjective R (fun v =>
    ⟨(JordanBlock.«section» R hp.one_le).lTensor V ((tensorFinOneEquiv R V).symm v), by
      change (tensorFinOneEquiv R V) (((JordanBlock.proj R hp.one_le).lTensor V ∘ₗ
        (JordanBlock.«section» R hp.one_le).lTensor V) ((tensorFinOneEquiv R V).symm v)) = v
      rw [← LinearMap.lTensor_comp, JordanBlock.proj_comp_section, LinearMap.lTensor_id,
        id_apply, LinearEquiv.apply_symm_apply]⟩) p
  π_comp_N := by
    have hπ₀ : ((tensorFinOneEquiv R V).toLinearMap ∘ₗ (JordanBlock.proj R hp.one_le).lTensor V) ∘ₗ
        (1 + (JordanBlock.shift R p).lTensor V) =
        (tensorFinOneEquiv R V).toLinearMap ∘ₗ (JordanBlock.proj R hp.one_le).lTensor V :=
      TensorProduct.ext' fun v u => by
        simp only [comp_apply, LinearMap.add_apply, one_apply, LinearMap.lTensor_tmul,
          LinearEquiv.coe_toLinearMap, ← TensorProduct.tmul_add]
        exact congrArg (fun w => tensorFinOneEquiv R V (v ⊗ₜ[R] w)) (funext fun _ => by
          simp [JordanBlock.proj, JordanBlock.shift])
    rw [comp_sub, ← SymmetricAlgebra.mapDeg_comp, hπ₀, Module.End.one_eq_id, comp_id, sub_self]
  S := TruncatedSymmetricAlgebra.frobTwist R V p
  e := ((SymmetricAlgebra.mapDegEquiv R (regularShiftTensorEquiv (V := V) hp hp0) p).trans
    (SymmetricAlgebra.monomialBasis R ((Module.Free.chooseBasis R V).tensorProduct
      (Pi.basisFun R (ZMod p))) p).repr).trans
      (orbitFinsuppSplitEquiv R (Module.Free.ChooseBasisIndex R V) p)
  intertwine_e := by
    rw [show (0 : Module.End R (Module.Free.ChooseBasisIndex R V →₀ R)).prodMap
        (nonFixPermEnd R (Module.Free.ChooseBasisIndex R V) p - 1) =
        LinearMap.id.prodMap (nonFixPermEnd R (Module.Free.ChooseBasisIndex R V) p) - 1 from
      LinearMap.ext fun ⟨_, _⟩ => Prod.ext (by simp) (by simp)]
    refine intertwine_sub_one_iff.mpr <| LinearMap.ext fun z => ?_
    let bE := (Module.Free.chooseBasis R V).tensorProduct (Pi.basisFun R (ZMod p))
    have hz1 := LinearMap.congr_fun
      (mapDeg_regularShiftTensorEquiv_intertwine (V := V) hp hp0 p) z
    have hz2 := LinearMap.congr_fun ((SymmetricAlgebra.monomialBasis R bE p).permEnd_repr
      (prodShiftPermDeg p)) (SymmetricAlgebra.mapDegEquiv R (regularShiftTensorEquiv hp hp0) p z)
    have hz3 := LinearMap.congr_fun
      (orbitFinsuppSplitEquiv_intertwine R (Module.Free.ChooseBasisIndex R V) p)
      ((SymmetricAlgebra.monomialBasis R bE p).repr
        (SymmetricAlgebra.mapDegEquiv R (regularShiftTensorEquiv hp hp0) p z))
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply] at hz1 hz2 hz3 ⊢
    rw [hz1, hz2, hz3]
  injective_N := (symDegP_lTensor_hcomp_inl (V := V) hp hp0) ▸
    Subtype.val_injective.comp (LinearEquiv.injective _)
  range_eq := by
    rw [symDegP_lTensor_hcomp_inl (V := V) hp hp0, LinearMap.range_comp, LinearEquiv.range,
      Submodule.map_top, Submodule.range_subtype]

/-- Canonical equivalence `BottomLayer (symDegP_lTensor_kerSplitData hp hp0).kerEnd (p - 2) ≃ₗ[R]
S̄^p(V)` over `[CommRing R] [Module.Free R V]`. -/
noncomputable def symDegP_lTensor_kerBottomLayerEquiv :
    BottomLayer (symDegP_lTensor_kerSplitData (V := V) hp hp0).kerEnd (p - 2) ≃ₗ[R]
      ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R p V p) :=
  (symDegP_lTensor_kerSplitData (V := V) hp hp0).bottomLayerQuotEquiv
    (TruncatedSymmetricAlgebra.mkDeg_surjective R p V p) rfl

end TensorRegularSym

section TwoFreeModules

variable {R : Type u} [CommRing R] {V₁ : Type v} {V₂ : Type*}
  [AddCommGroup V₁] [Module R V₁] [Module.Free R V₁]
  [AddCommGroup V₂] [Module R V₂] [Module.Free R V₂]

omit [Module.Free R V₁] [Module.Free R V₂] in
theorem symDegP_lTensor_intertwine {p : ℕ} (f : V₁ →ₗ[R] V₂) :
    SymmetricAlgebra.mapDeg R (f.rTensor (Fin p → R)) p ∘ₗ
        (SymmetricAlgebra.mapDeg R (1 + (JordanBlock.shift R p).lTensor V₁) p - 1) =
      (SymmetricAlgebra.mapDeg R (1 + (JordanBlock.shift R p).lTensor V₂) p - 1) ∘ₗ
        SymmetricAlgebra.mapDeg R (f.rTensor (Fin p → R)) p :=
  intertwine_sub_one_iff.mpr <| by
    rw [← SymmetricAlgebra.mapDeg_comp, ← SymmetricAlgebra.mapDeg_comp]
    exact congrArg (fun u => SymmetricAlgebra.mapDeg R u p)
      (TensorProduct.ext' fun _ _ => by simp)

theorem symDegP_lTensor_kerSplitData_π_intertwine {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp0 : (p : R) = 0) (f : V₁ →ₗ[R] V₂) :
    (symDegP_lTensor_kerSplitData (V := V₂) hp hp0).π ∘ₗ
        SymmetricAlgebra.mapDeg R (f.rTensor (Fin p → R)) p =
      SymmetricAlgebra.mapDeg R f p ∘ₗ (symDegP_lTensor_kerSplitData (V := V₁) hp hp0).π := by
  change SymmetricAlgebra.mapDeg R _ p ∘ₗ _ = _ ∘ₗ SymmetricAlgebra.mapDeg R _ p
  rw [← SymmetricAlgebra.mapDeg_comp, ← SymmetricAlgebra.mapDeg_comp]
  exact congrArg (fun u => SymmetricAlgebra.mapDeg R u p)
    (TensorProduct.ext' fun _ _ => by simp [tensorFinOneEquiv])

/-- Two-object naturality of `symDegP_lTensor_kerBottomLayerEquiv` for any `f : V₁ →ₗ[R] V₂`. -/
theorem symDegP_lTensor_kerBottomLayerEquiv_natural
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp0 : (p : R) = 0) (f : V₁ →ₗ[R] V₂)
    {hmaps : ∀ x ∈ ker (symDegP_lTensor_kerSplitData (V := V₁) hp hp0).π,
      SymmetricAlgebra.mapDeg R (f.rTensor (Fin p → R)) p x ∈
        ker (symDegP_lTensor_kerSplitData (V := V₂) hp hp0).π}
    (hint : (SymmetricAlgebra.mapDeg R (f.rTensor (Fin p → R)) p).restrict hmaps ∘ₗ
          (symDegP_lTensor_kerSplitData (V := V₁) hp hp0).kerEnd =
        (symDegP_lTensor_kerSplitData (V := V₂) hp hp0).kerEnd ∘ₗ
          (SymmetricAlgebra.mapDeg R (f.rTensor (Fin p → R)) p).restrict hmaps) :
    (symDegP_lTensor_kerBottomLayerEquiv (V := V₂) hp hp0).toLinearMap ∘ₗ
        BottomLayer.map hint (p - 2) =
      TruncatedSymmetricAlgebra.mapDeg R p f p ∘ₗ
        (symDegP_lTensor_kerBottomLayerEquiv (V := V₁) hp hp0).toLinearMap :=
  (symDegP_lTensor_kerSplitData (V := V₁) hp hp0).bottomLayerQuotEquiv_natural
    (symDegP_lTensor_kerSplitData (V := V₂) hp hp0)
    (TruncatedSymmetricAlgebra.mkDeg_surjective R p V₁ p)
    (TruncatedSymmetricAlgebra.mkDeg_surjective R p V₂ p) rfl rfl (symDegP_lTensor_intertwine f)
    (symDegP_lTensor_kerSplitData_π_intertwine hp hp0 f)
    (TruncatedSymmetricAlgebra.mapDeg_comp_mkDeg f p) hint

end TwoFreeModules

end Module.End
