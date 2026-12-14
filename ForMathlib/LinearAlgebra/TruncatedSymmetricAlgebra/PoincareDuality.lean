/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularSymmetric
import ForMathlib.LinearAlgebra.End.DualLayer
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Ring-Level Truncated Symmetric Poincaré Duality and Field-Level `BottomLayer` Symmetry

Establishes basis-free Poincaré duality for `TruncatedSymmetricAlgebra R n M`:
* `TruncatedSymmetricAlgebra.topMonomial`, `TruncatedSymmetricAlgebra.span_topMonomial_eq_top`,
  and `TruncatedSymmetricAlgebra.topEquiv`: top-degree orientation
  `homogeneousSubmodule R n M (Module.finrank R M * (n - 1)) ≃ₗ[R] R` over arbitrary
  `[CommRing R] [Module.Free R M] [Module.Finite R M]` with `1 ≤ n` and vanishing middle binomials.
* `TruncatedSymmetricAlgebra.mulPairing` and `TruncatedSymmetricAlgebra.poincareDualEquiv`:
  ring-level Poincaré duality
  `homogeneousSubmodule R n M a ≃ₗ[R] Module.Dual R (homogeneousSubmodule R n M b)` for
  `a + b = Module.finrank R M * (n - 1)`.
* `TruncatedSymmetricAlgebra.mapDeg_top_eq_det_pow_smul`: over arbitrary `[Field K]` and
  `[Module.Finite K V]`, `mapDeg K n f (Module.finrank K V * (n - 1)) = det f ^ (n - 1) • id` for
  ALL `n : ℕ` and ALL `f : Module.End K V` (no vanishing-binomial hypothesis required).
* `TruncatedSymmetricAlgebra.finrank_bottomLayer_poincareDual`: basis-free `BottomLayer` symmetry
  for ANY `g : V ≃ₗ[K] V` with `LinearMap.det g.toLinearMap ^ (n - 1) = 1`. At `n = 1` or
  `Module.finrank K V = 0`, `a + b = finrank K V * (n - 1)` forces `a = b = 0`; non-degenerate
  for `2 ≤ n` and `1 ≤ Module.finrank K V`.
-/

open LinearMap Module Module.End

namespace TruncatedSymmetricAlgebra

section TopOrientation

variable {R M κ : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

private theorem finsupp_degree_eq_sum [Fintype κ] (d : κ →₀ ℕ) :
    d.degree = ∑ i : κ, d i :=
  Finsupp.sum_fintype d (fun _ a => a) fun _ => rfl

private theorem topDeg_finsupp_eq {n : ℕ} [Fintype κ] {d : κ →₀ ℕ}
    (hdeg : d.degree = Fintype.card κ * (n - 1)) (hlt : ∀ i, d i < n) :
    d = Finsupp.equivFunOnFinite.symm (fun _ => n - 1) := by
  have hle : ∀ i ∈ (Finset.univ : Finset κ), d i ≤ n - 1 := fun i _ => by have := hlt i; omega
  have hsum : ∑ i : κ, d i = ∑ _i : κ, (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hdeg, finsupp_degree_eq_sum]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  exact Finsupp.ext fun i => by simpa using heq i (Finset.mem_univ i)

private noncomputable def topDegIdx (κ : Type*) [Fintype κ] {n : ℕ} (hn : 1 ≤ n) :
    { d : κ →₀ ℕ // d.degree = Fintype.card κ * (n - 1) ∧ ∀ i, d i < n } :=
  ⟨Finsupp.equivFunOnFinite.symm (fun _ => n - 1),
    by rw [finsupp_degree_eq_sum]; simp [Finset.sum_const],
    fun _ => by simp; omega⟩

/-- Finite instance for bounded degree-`m` exponent vectors on a finite index type `κ`. -/
@[instance_reducible]
noncomputable def fintypeTruncExponents (κ : Type*) [Fintype κ] (n m : ℕ) :
    Fintype { e : κ →₀ ℕ // e.degree = m ∧ ∀ i, e i < n } := by
  classical
  exact Fintype.ofInjective (fun e => (fun i => (⟨e.1 i, e.2.2 i⟩ : Fin n))) fun _ _ h =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))

/-- Top-degree monomial `∏ i, (ι (b i))^(n - 1)`. -/
noncomputable def topMonomial (n : ℕ) [Fintype κ] (b : Module.Basis κ R M) :
    homogeneousSubmodule R n M (Fintype.card κ * (n - 1)) :=
  mkDeg R n M _ (SymmetricAlgebra.monomialBasis R b (Fintype.card κ * (n - 1))
    ⟨Finsupp.equivFunOnFinite.symm (fun _ => n - 1),
      by rw [finsupp_degree_eq_sum]; simp [Finset.sum_const]⟩)

theorem coe_topMonomial (n : ℕ) [Fintype κ] (b : Module.Basis κ R M) :
    (topMonomial n b : TruncatedSymmetricAlgebra R n M) =
      ∏ i : κ, (ι R n M (b i)) ^ (n - 1) := by
  rw [topMonomial, coe_mkDeg_apply, SymmetricAlgebra.coe_monomialBasis, map_finsuppProd,
    Finsupp.prod_fintype _ _ fun _ => by simp]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- Over any `[CommRing R]` (without vanishing-binomial hypotheses), `topMonomial n b` spans the
top degree `homogeneousSubmodule R n M (Fintype.card κ * (n - 1))`. -/
theorem span_topMonomial_eq_top (n : ℕ) [Fintype κ] (b : Module.Basis κ R M) :
    Submodule.span R ({topMonomial n b} :
      Set (homogeneousSubmodule R n M (Fintype.card κ * (n - 1)))) = ⊤ := by
  classical
  let bs := SymmetricAlgebra.monomialBasis R b (Fintype.card κ * (n - 1))
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨y, rfl⟩ := mkDeg_surjective R n M _ x
  rw [← bs.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum, _root_.map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [map_smul]
  by_cases hlt : ∀ i, d.1 i < n
  · have hd : d = ⟨Finsupp.equivFunOnFinite.symm (fun _ => n - 1),
        by rw [finsupp_degree_eq_sum]; simp [Finset.sum_const]⟩ :=
      Subtype.ext (topDeg_finsupp_eq d.2 hlt)
    rw [hd]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hlt
    have hzero : mkDeg R n M _ (bs d) = 0 := Subtype.ext <| by
      rw [coe_mkDeg_apply, SymmetricAlgebra.coe_monomialBasis, map_finsuppProd,
        Finsupp.prod_fintype _ _ fun _ => by simp,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        map_pow, mk_ι, show d.1 i₀ = n + (d.1 i₀ - n) by omega, pow_add, ι_pow_eq_zero,
        zero_mul, zero_mul, Submodule.coe_zero]
    rw [hzero, smul_zero]
    exact zero_mem _

section BasisTop

variable {n : ℕ} (hn : 1 ≤ n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
  [Fintype κ] (b : Module.Basis κ R M)

/-- Basis-dependent top-degree orientation `TruncSym^{card κ * (n - 1)} M ≃ₗ[R] R`. -/
noncomputable def topEquivOfBasis :
    homogeneousSubmodule R n M (Fintype.card κ * (n - 1)) ≃ₗ[R] R := by
  haveI : Unique { d : κ →₀ ℕ // d.degree = Fintype.card κ * (n - 1) ∧ ∀ i, d i < n } :=
    ⟨⟨topDegIdx κ hn⟩, fun d => Subtype.ext (topDeg_finsupp_eq d.2.1 d.2.2)⟩
  exact ((monomialBasis R b (by omega) hchoose (Fintype.card κ * (n - 1))).equivFun).trans
    (LinearEquiv.funUnique _ R R)

@[simp] theorem topEquivOfBasis_topMonomial :
    topEquivOfBasis hn hchoose b (topMonomial n b) = 1 := by
  classical
  change (monomialBasis R b (by omega) hchoose _).repr (topMonomial n b) (topDegIdx κ hn) = 1
  rw [show topMonomial n b = monomialBasis R b (by omega) hchoose _ (topDegIdx κ hn) from
      (monomialBasis_apply R b (by omega) hchoose _ (topDegIdx κ hn)).symm,
    Module.Basis.repr_self, Finsupp.single_eq_same]

end BasisTop

end TopOrientation

section RingPoincare

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- Canonical top-degree orientation `TruncSym^{finrank M * (n - 1)} M ≃ₗ[R] R`. -/
noncomputable def topEquiv {n : ℕ} (hn : 1 ≤ n)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) :
    homogeneousSubmodule R n M (Module.finrank R M * (n - 1)) ≃ₗ[R] R := by
  by_cases hR : Nontrivial R
  · have : StrongRankCondition R := commRing_strongRankCondition R
    exact (LinearEquiv.ofEq _ _ (by rw [Fintype.card_fin])).trans
      (topEquivOfBasis hn hchoose (Module.finBasis R M))
  · rw [not_nontrivial_iff_subsingleton] at hR
    have := Module.subsingleton R (homogeneousSubmodule R n M (Module.finrank R M * (n - 1)))
    exact LinearEquiv.ofLinearMap 0 0 (Subsingleton.elim _ _) (Subsingleton.elim _ _)

section Pairing

variable {n a b : ℕ}
  (vol : homogeneousSubmodule R n M (Module.finrank R M * (n - 1)) ≃ₗ[R] R)
  (hab : a + b = Module.finrank R M * (n - 1))

/-- Complementary-degree multiplication pairing `TruncSym^a M →ₗ[R] TruncSym^b M →ₗ[R] R`. -/
noncomputable def mulPairing :
    homogeneousSubmodule R n M a →ₗ[R] homogeneousSubmodule R n M b →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => vol ⟨x.1 * y.1, hab ▸ SetLike.mul_mem_graded x.2 y.2⟩)
    (fun _ _ _ => by rw [← _root_.map_add]; exact congrArg vol (Subtype.ext (add_mul _ _ _)))
    (fun _ _ _ => by rw [← map_smul]; exact congrArg vol (Subtype.ext (smul_mul_assoc _ _ _)))
    (fun _ _ _ => by rw [← _root_.map_add]; exact congrArg vol (Subtype.ext (mul_add _ _ _)))
    (fun _ _ _ => by rw [← map_smul]; exact congrArg vol (Subtype.ext (mul_smul_comm _ _ _)))

/-- Ring-level Poincaré duality
`homogeneousSubmodule R n M a ≃ₗ[R] Module.Dual R (homogeneousSubmodule R n M b)` over an arbitrary
`[CommRing R]` and `[Module.Free R M] [Module.Finite R M]`, for any `1 ≤ n`, vanishing middle
binomials, `a + b = Module.finrank R M * (n - 1)`, and top-degree orientation `vol`. -/
noncomputable def poincareDualEquiv (hn : 1 ≤ n)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0) :
    homogeneousSubmodule R n M a ≃ₗ[R] Module.Dual R (homogeneousSubmodule R n M b) := by
  classical
  refine LinearEquiv.ofBijective (mulPairing vol hab) ?_
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (homogeneousSubmodule R n M a)
    have := Module.subsingleton R (Module.Dual R (homogeneousSubmodule R n M b))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · have : StrongRankCondition R := commRing_strongRankCondition R
    let bas := Module.finBasis R M
    let d := Module.finrank R M
    let vol₀ : homogeneousSubmodule R n M (d * (n - 1)) ≃ₗ[R] R :=
      (LinearEquiv.ofEq _ _ (by rw [Fintype.card_fin])).trans (topEquivOfBasis hn hchoose bas)
    let eR : R ≃ₗ[R] R := vol₀.symm.trans vol
    have hvol (z) : vol z = eR 1 * vol₀ z := by
      have h1 := map_smul eR (vol₀ z) (1 : R)
      rw [smul_eq_mul, mul_one, smul_eq_mul] at h1
      have hz : vol z = eR (vol₀ z) := by simp [eR]
      rw [hz, h1, mul_comm]
    have hc : IsUnit (eR 1) := by
      refine ⟨⟨eR 1, eR.symm 1, ?_, ?_⟩, rfl⟩
      · have h := map_smul eR (eR.symm 1) (1 : R)
        rw [smul_eq_mul, mul_one, smul_eq_mul, eR.apply_symm_apply, mul_comm] at h
        exact h.symm
      · have h := map_smul eR.symm (eR 1) (1 : R)
        rw [smul_eq_mul, mul_one, smul_eq_mul, eR.symm_apply_apply, mul_comm] at h
        exact h.symm
    let ba := monomialBasis R bas (by omega) hchoose a
    let bb := monomialBasis R bas (by omega) hchoose b
    let flip {x y : ℕ} (hxy : x + y = d * (n - 1))
        (e : { e : Fin d →₀ ℕ // e.degree = x ∧ ∀ i, e i < n }) :
        { e : Fin d →₀ ℕ // e.degree = y ∧ ∀ i, e i < n } :=
      ⟨Finsupp.equivFunOnFinite.symm (fun i => n - 1 - e.1 i), by
        rw [finsupp_degree_eq_sum]
        have hs : ∑ i : Fin d, (n - 1 - e.1 i) + ∑ i : Fin d, e.1 i = ∑ _i : Fin d, (n - 1) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by have := e.2.2 i; omega)
        have he : ∑ i : Fin d, e.1 i = x := by rw [← finsupp_degree_eq_sum, e.2.1]
        rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
        simpa using (show ∑ i : Fin d, (n - 1 - e.1 i) = y by omega),
       fun i => by simp; omega⟩
    have hinv {x y : ℕ} (hxy : x + y = d * (n - 1))
        (e : { e : Fin d →₀ ℕ // e.degree = x ∧ ∀ i, e i < n }) :
        flip (by omega) (flip hxy e) = e :=
      Subtype.ext (Finsupp.ext fun i => by have := e.2.2 i; simp [flip]; omega)
    have hab' : b + a = d * (n - 1) := by dsimp [d]; omega
    let comp : { e : Fin d →₀ ℕ // e.degree = a ∧ ∀ i, e i < n } ≃
        { e : Fin d →₀ ℕ // e.degree = b ∧ ∀ i, e i < n } :=
      ⟨flip hab, flip hab', hinv hab, hinv hab'⟩
    have := fintypeTruncExponents (Fin d) n b
    let eDual := ba.equiv (bb.dualBasis.reindex comp.symm) (Equiv.refl _)
    have hmap : mulPairing vol hab = eR 1 • eDual.toLinearMap :=
      ba.ext fun e₁ => bb.ext fun e₂ => by
      simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, eDual, Module.Basis.equiv_apply,
        Equiv.refl_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Module.Basis.dualBasis_apply_self, smul_eq_mul]
      change vol ⟨(ba e₁).1 * (bb e₂).1, _⟩ = eR 1 * (if e₂ = comp e₁ then (1 : R) else 0)
      rw [hvol]
      have hmul : (ba e₁).1 * (bb e₂).1 =
          ∏ i : Fin d, (ι R n M (bas i)) ^ (e₁.1 i + e₂.1 i) := by
        rw [coe_monomialBasis, coe_monomialBasis,
          Finsupp.prod_fintype _ _ fun _ => pow_zero _,
          Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
      by_cases hcmp : e₂ = comp e₁
      · subst hcmp
        rw [ite_eq_left rfl, mul_one]
        have htop : (⟨(ba e₁).1 * (bb (comp e₁)).1,
            hab ▸ SetLike.mul_mem_graded (ba e₁).2 (bb (comp e₁)).2⟩ :
            homogeneousSubmodule R n M (d * (n - 1))) =
            ⟨(topMonomial n bas).1, by simpa [Fintype.card_fin] using (topMonomial n bas).2⟩ :=
          Subtype.ext <| hmul.trans <| (Finset.prod_congr rfl fun i _ =>
            congrArg (ι R n M (bas i) ^ ·) (by have := e₁.2.2 i; simp [comp, flip]; omega)).trans
              (coe_topMonomial n bas).symm
        rw [htop, show vol₀ ⟨(topMonomial n bas).1, _⟩ = 1 from
          topEquivOfBasis_topMonomial hn hchoose bas, mul_one]
      · rw [ite_eq_right hcmp, mul_zero]
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, n ≤ e₁.1 i + e₂.1 i := by
          by_contra hall
          push Not at hall
          have hsum : ∑ i : Fin d, (e₁.1 i + e₂.1 i) = ∑ _i : Fin d, (n - 1) := by
            rw [Finset.sum_add_distrib, ← finsupp_degree_eq_sum, ← finsupp_degree_eq_sum,
              e₁.2.1, e₂.2.1, hab, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
          have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ => by have := hall i; omega)).mp hsum
          exact hcmp (Subtype.ext (Finsupp.ext fun i => by
            have := heq i (Finset.mem_univ i); simp [comp, flip]; omega))
        have hzero : (ba e₁).1 * (bb e₂).1 = 0 := by
          rw [hmul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            show e₁.1 i₀ + e₂.1 i₀ = n + (e₁.1 i₀ + e₂.1 i₀ - n) by omega, pow_add,
            ι_pow_eq_zero, zero_mul, zero_mul]
        rw [show (⟨(ba e₁).1 * (bb e₂).1, _⟩ : homogeneousSubmodule R n M (d * (n - 1))) = 0 from
          Subtype.ext hzero, _root_.map_zero, mul_zero]
    rw [hmap]
    rcases hc with ⟨u, hu⟩
    rw [← hu]
    refine ⟨fun x y hxy => eDual.injective (by
        have h' := congrArg ((↑u⁻¹ : R) • ·) hxy
        simpa [smul_smul] using h'),
      fun φ => ⟨eDual.symm ((↑u⁻¹ : R) • φ), by
        change (u : R) • eDual (eDual.symm ((↑u⁻¹ : R) • φ)) = φ
        rw [eDual.apply_symm_apply, smul_smul, Units.mul_inv, one_smul]⟩⟩

end Pairing

end RingPoincare

section FieldPoincare

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Top-degree determinant power law: over arbitrary `[Field K]` and `[Module.Finite K V]`,
`mapDeg K n f (finrank K V * (n - 1)) = (det f)^(n - 1) • id` for ALL `n : ℕ` and ALL
`f : Module.End K V` (no vanishing-binomial hypothesis required). Note: `n = 0` collapses
`TruncatedSymmetricAlgebra K 0 V` to `Subsingleton` (and `n = 1` or `finrank K V = 0` gives the
degree-`0` identity). -/
theorem mapDeg_top_eq_det_pow_smul (n : ℕ) (f : Module.End K V) :
    mapDeg K n f (Module.finrank K V * (n - 1)) =
      LinearMap.det f ^ (n - 1) • LinearMap.id := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (TruncatedSymmetricAlgebra K 0 V) :=
      subsingleton_of_zero_eq_one (by simpa [pow_zero] using (ι_pow_eq_zero K 0 V 0).symm)
    exact LinearMap.ext fun _ => Subtype.ext (Subsingleton.elim _ _)
  let d := Module.finrank K V
  let b := Module.finBasis K V
  have hcheck (A : Matrix (Fin d) (Fin d) K)
      (hA : map K n (Matrix.toLin b b A) (∏ i : Fin d, (ι K n V (b i)) ^ (n - 1)) =
        A.det ^ (n - 1) • ∏ i : Fin d, (ι K n V (b i)) ^ (n - 1)) :
      mapDeg K n (Matrix.toLin b b A) (d * (n - 1)) = A.det ^ (n - 1) • LinearMap.id :=
    LinearMap.ext fun x => by
      have hx : (⟨x.1, by rw [Fintype.card_fin]; exact x.2⟩ :
          homogeneousSubmodule K n V (Fintype.card (Fin d) * (n - 1))) ∈
          Submodule.span K ({topMonomial n b} : Set _) :=
        span_topMonomial_eq_top n b ▸ Submodule.mem_top
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
      have hxv : x.1 = r • ∏ i : Fin d, (ι K n V (b i)) ^ (n - 1) := by
        simpa [coe_topMonomial] using (congrArg Subtype.val hr).symm
      refine Subtype.ext ?_
      change map K n (Matrix.toLin b b A) x.1 = A.det ^ (n - 1) • x.1
      rw [hxv, map_smul, smul_comm]
      exact congrArg (r • ·) hA
  have hmat : ∀ M : Matrix (Fin d) (Fin d) K,
      mapDeg K n (Matrix.toLin b b M) (d * (n - 1)) = M.det ^ (n - 1) • LinearMap.id := fun M => by
    refine Matrix.diagonal_transvection_induction
      (P := fun A => mapDeg K n (Matrix.toLin b b A) (d * (n - 1)) =
        A.det ^ (n - 1) • LinearMap.id) M ?_ ?_ ?_
    · intro D _
      refine hcheck (Matrix.diagonal D) ?_
      rw [map_prod, Matrix.det_diagonal]
      have hdiag (i : Fin d) :
          map K n (Matrix.toLin b b (Matrix.diagonal D)) ((ι K n V (b i)) ^ (n - 1)) =
            (D i ^ (n - 1)) • (ι K n V (b i)) ^ (n - 1) := by
        rw [map_pow, map_ι, Matrix.toLin_self, Finset.sum_eq_single i
            (fun j _ hji => by simp [Matrix.diagonal_apply_ne _ hji])
            (fun h => absurd (Finset.mem_univ i) h),
          Matrix.diagonal_apply_eq, map_smul, smul_pow]
      simp_rw [hdiag]
      have hsmul : ∀ s : Finset (Fin d),
          ∏ i ∈ s, (D i ^ (n - 1)) • (ι K n V (b i)) ^ (n - 1) =
            (∏ i ∈ s, D i ^ (n - 1)) • ∏ i ∈ s, (ι K n V (b i)) ^ (n - 1) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
            smul_mul_smul_comm]
      rw [hsmul Finset.univ, Finset.prod_pow]
    · intro t
      refine hcheck t.toMatrix ?_
      rw [Matrix.TransvectionStruct.det, one_pow, one_smul]
      have hcol (k : Fin d) : Matrix.toLin b b t.toMatrix (b k) =
          if k = t.j then b t.j + t.c • b t.i else b k := by
        rw [Matrix.toLin_self]
        simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.add_apply,
          Matrix.one_apply, Matrix.single_apply, add_smul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single k (fun _ _ h => by simp [h])
          (fun h => absurd (Finset.mem_univ k) h), ite_eq_left rfl, one_smul]
        by_cases hkj : k = t.j
        · subst hkj
          rw [ite_eq_left rfl, Finset.sum_eq_single t.i (fun _ _ h => by simp [Ne.symm h])
            (fun h => absurd (Finset.mem_univ t.i) h), ite_eq_left ⟨rfl, rfl⟩]
        · rw [ite_eq_right hkj, Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hkj]), add_zero]
      let f_k (k : Fin d) := (ι K n V (b k)) ^ (n - 1)
      let g_k (k : Fin d) := (ι K n V (Matrix.toLin b b t.toMatrix (b k))) ^ (n - 1)
      have hpair : g_k t.i * g_k t.j = f_k t.i * f_k t.j := by
        simp only [g_k, f_k, hcol t.i, hcol t.j, ite_eq_right t.hij, ↓reduceIte,
          _root_.map_add, map_smul, add_pow, Finset.mul_sum]
        rw [Finset.sum_eq_single (n - 1) (fun r hr hrn => by
            have hlt : r < n - 1 := by have := Finset.mem_range.mp hr; omega
            rw [smul_pow, mul_assoc, mul_left_comm (ι K n V (b t.j) ^ _), ← mul_assoc,
              mul_smul_comm, ← pow_add, show n - 1 + (n - 1 - r) = n + (n - 2 - r) by omega,
              pow_add, ι_pow_eq_zero, zero_mul, smul_zero, zero_mul])
          (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)]
        simp
      have hj : t.j ∈ Finset.univ.erase t.i := Finset.mem_erase.mpr ⟨t.hij.symm, Finset.mem_univ _⟩
      rw [map_prod]
      simp_rw [map_pow, map_ι]
      change ∏ k : Fin d, g_k k = ∏ k : Fin d, f_k k
      rw [← Finset.mul_prod_erase Finset.univ g_k (Finset.mem_univ t.i),
        ← Finset.mul_prod_erase (Finset.univ.erase t.i) g_k hj, ← mul_assoc,
        ← Finset.mul_prod_erase Finset.univ f_k (Finset.mem_univ t.i),
        ← Finset.mul_prod_erase (Finset.univ.erase t.i) f_k hj, ← mul_assoc, hpair]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => by
        simp only [g_k, f_k, hcol k, ite_eq_right (Finset.mem_erase.mp hk).1])
    · intro A B hA hB
      rw [Matrix.toLin_mul b b b, mapDeg_comp, hA, hB, Matrix.det_mul, mul_pow,
        LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, smul_smul]
  have hf := hmat (LinearMap.toMatrix b b f)
  rwa [Matrix.toLin_toMatrix, LinearMap.det_toMatrix] at hf

/-- Functorial `(det f)^(n - 1)`-scaling law for `mulPairing` over arbitrary `[Field K]`. -/
theorem mulPairing_map {n a b : ℕ}
    (vol : homogeneousSubmodule K n V (Module.finrank K V * (n - 1)) ≃ₗ[K] K)
    (hab : a + b = Module.finrank K V * (n - 1)) (f : Module.End K V)
    (x : homogeneousSubmodule K n V a) (y : homogeneousSubmodule K n V b) :
    mulPairing vol hab (mapDeg K n f a x) (mapDeg K n f b y) =
      LinearMap.det f ^ (n - 1) * mulPairing vol hab x y := by
  let z : homogeneousSubmodule K n V (Module.finrank K V * (n - 1)) :=
    ⟨x.1 * y.1, hab ▸ SetLike.mul_mem_graded x.2 y.2⟩
  have hmap : (⟨(mapDeg K n f a x).1 * (mapDeg K n f b y).1,
      hab ▸ SetLike.mul_mem_graded (mapDeg K n f a x).2 (mapDeg K n f b y).2⟩ :
      homogeneousSubmodule K n V (Module.finrank K V * (n - 1))) =
      mapDeg K n f (Module.finrank K V * (n - 1)) z :=
    Subtype.ext (map_mul (map K n f) x.1 y.1).symm
  change vol _ = _
  rw [hmap, mapDeg_top_eq_det_pow_smul, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    smul_eq_mul]
  rfl

section FinrankPoincare

variable {n a b : ℕ} (hn : 1 ≤ n)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : K) = 0)
  (hab : a + b = Module.finrank K V * (n - 1))

include hn hchoose hab

/-- Exact basis-free `BottomLayer` Poincaré duality for `TruncatedSymmetricAlgebra K n V` over an
arbitrary `[Field K]` and `[Module.Finite K V]`: for `1 ≤ n`, vanishing middle binomials,
`a + b = Module.finrank K V * (n - 1)`, and ANY automorphism `g : V ≃ₗ[K] V` with
`LinearMap.det g.toLinearMap ^ (n - 1) = 1`, `BottomLayer (mapDeg K n g a - 1) j` and
`BottomLayer (mapDeg K n g b - 1) j` have equal dimension for all `j : ℕ`.
(At `n = 1` or `Module.finrank K V = 0`, `hab` forces `a = b = 0`; non-degenerate for `2 ≤ n`
and `1 ≤ Module.finrank K V`.) -/
theorem finrank_bottomLayer_poincareDual
    (g : V ≃ₗ[K] V) (hdet : LinearMap.det g.toLinearMap ^ (n - 1) = 1) (j : ℕ) :
    Module.finrank K (BottomLayer (mapDeg K n g.toLinearMap a - 1) j) =
      Module.finrank K (BottomLayer (mapDeg K n g.toLinearMap b - 1) j) := by
  have := fintypeTruncExponents (Fin (Module.finrank K V)) n a
  have : Module.Finite K (homogeneousSubmodule K n V a) :=
    Module.Finite.of_basis (monomialBasis K (Module.finBasis K V) (by omega) hchoose a)
  let vol := topEquiv (R := K) (M := V) hn hchoose
  let B := mulPairing vol hab
  have hB : B.Nondegenerate := by
    have hbij := (poincareDualEquiv vol hab hn hchoose).bijective
    refine ⟨LinearMap.separatingLeft_iff_ker_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hbij.1),
      fun y hy => ?_⟩
    let bb := monomialBasis K (Module.finBasis K V) (by omega) hchoose b
    refine bb.repr.injective (Finsupp.ext fun i => ?_)
    obtain ⟨x, hx⟩ := hbij.2 (bb.coord i)
    have hxy := hy x
    change B x = bb.coord i at hx
    rw [hx] at hxy
    simpa [Module.Basis.coord_apply] using hxy
  rw [← mapDegEquiv_toLinearMap n g a, ← mapDegEquiv_toLinearMap n g b]
  exact finrank_bottomLayer_of_invariant_pairing hB (mapDegEquiv n g a) (mapDegEquiv n g b)
    (fun x y => by
      change B (mapDeg K n g.toLinearMap a x) (mapDeg K n g.toLinearMap b y) = B x y
      rw [mulPairing_map, hdet, one_mul]) j

/-- Dimension Poincaré duality `finrank K (S̄_n^a(V)) = finrank K (S̄_n^b(V))` whenever
`a + b = finrank K V * (n - 1)`, `1 ≤ n`, and middle binomials vanish. -/
theorem finrank_homogeneousSubmodule_poincareDual :
    Module.finrank K (homogeneousSubmodule K n V a) =
      Module.finrank K (homogeneousSubmodule K n V b) := by
  have := fintypeTruncExponents (Fin (Module.finrank K V)) n b
  have : Module.Finite K (homogeneousSubmodule K n V b) :=
    Module.Finite.of_basis (monomialBasis K (Module.finBasis K V) (by omega) hchoose b)
  exact (poincareDualEquiv (topEquiv (R := K) (M := V) hn hchoose) hab hn hchoose).finrank_eq.trans
    Subspace.dual_finrank_eq

end FinrankPoincare

end FieldPoincare

end TruncatedSymmetricAlgebra
