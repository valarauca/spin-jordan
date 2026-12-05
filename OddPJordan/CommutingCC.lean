module

public import OddPJordan.LayerSplitting
public import OddPJordan.K1AndTheorem1

set_option linter.style.header false

/-!
# Commuting `(CC)` Criterion, Theorem D, Surviving Theorem E, `c = p`, and `(SPLIT)`

Formalizes the independently verified theorems of `results/half-spin-oddp-kgen-phi-extend.md`
(§5 Thm. D, `25a6757`), `results/half-spin-oddp-kgen-phi-factcheck-extend.md` (§§3.1–3.2,
`25a6757`), `results/half-spin-oddp-ar-referee.md` (§§3.1, 3.4, `4e66299`), and
`results/half-spin-oddp-level72-check.md` (§2 top-chain formula, `88c314b` / `a392de0`) over any
field `K` of odd prime characteristic `p`, with zero external axioms:

1. **Poincaré duality for `sdimLambdaPoly` and `commutingCCPoly`**: palindromicity
   `coeff (N - j) = coeff j` for every unipotent commuting pair `(D, x)`.
2. **`ar_referee_sec34_CC_low_high` & `ar_referee_sec34_CC_lt_two_mul`**: `(CC)` holds in all low
   and high degrees `j < p ∨ c * dim A - p < j` for every unipotent `A` and `1 ≤ c ≤ p`, hence in
   all degrees whenever `c * dim A < 2 * p`.
3. **Theorem D (`kgen_phi_theoremD`) & `lambda_sdim_unconditional_lt_two_mul`**: `Q3a` holds for
   every odd `p`, `i ≥ 1`, `1 ≤ r ≤ p - 1`, and `(Λ-sdim)` (with its odd companion) holds
   unconditionally for all `m < 2 * p`.
4. **Fact-check §3.1 (`kgen_phi_factcheck_sec31_CC_c_eq_p`)**: `(CC)` holds at `c = p` for every
   unipotent `A`, yielding the `p = 3` equivalence with `Q3a` (`kgen_phi_factcheck_sec31_p3_equiv`)
   and the `level72-check` top-chain identity (`level72_check_top_chain`).
5. **Fact-check §3.2 (`kgen_phi_factcheck_sec32_Q3a_r_eq_p`)**: `Q3a` holds at `r = p` for every
   `i ≥ 1`.
6. **Surviving Theorem E (`ar_referee_sec34_surviving_thmE`)**: `(Λ-sdim)` holds for `m = a * p + b`
   whenever both factors `(p - b, a)` and `(b, a + 1)` satisfy `d * c < 2 * p ∨ c = 1 ∨ c = p`.
7. **`ar_referee_lemmaM`**: `P`-splitting Lemma M for tilting-type decompositions
   `M|_P ≅ ⨁_a (T_a ⊗ M_a)` (proving negligibility of `φ.conj x - x^split` without any
   `c = p` assumption; the `SL_2`-equivariant `(SPLIT)` counterexample from `ar-referee.md` §3.3
   is formalized in `OddPBarrier.barrier_SPLIT_counterexample`).
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier Polynomial
open scoped TensorProduct

section Definitions

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The `(CC)` prediction polynomial `P̄_A((-1)^(c-1) * X) ^ c`. -/
noncomputable def ccExpectedPoly [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) (c : ℕ) :
    (ZMod p)[X] :=
  ((sdimLambdaPoly p x).comp (if Even c then -X else X)) ^ c

/-- Helper: `ccExpectedPoly` at `c = 1` equals `sdimLambdaPoly`. -/
lemma ccExpectedPoly_one [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) :
    ccExpectedPoly p x 1 = sdimLambdaPoly p x := by
  simp [ccExpectedPoly]

/-- Helper: `ccExpectedPoly` at `c = 2` equals `(sdimLambdaPoly p x).comp (-X) ^ 2`. -/
lemma ccExpectedPoly_two [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) :
    ccExpectedPoly p x 2 = (sdimLambdaPoly p x).comp (-X) ^ 2 := by
  simp [ccExpectedPoly]

/-- Helper: `ccExpectedPoly` at odd `c` equals `(sdimLambdaPoly p x) ^ c`. -/
lemma ccExpectedPoly_of_odd [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) {c : ℕ}
    (hc : Odd c) : ccExpectedPoly p x c = (sdimLambdaPoly p x) ^ c := by
  have hne : ¬ Even c := Nat.not_even_iff_odd.mpr hc
  simp [ccExpectedPoly, hne]

/-- Helper: `coeff` of `P.comp (-X)` is `(-1)^j * P.coeff j`. -/
lemma coeff_comp_neg_X {R : Type*} [CommRing R] (P : R[X]) (j : ℕ) :
    (P.comp (-X)).coeff j = (-1 : R) ^ j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow]
    rw [show Polynomial.C a * ((-1 : R[X]) ^ n * X ^ n) =
        Polynomial.monomial n (a * (-1 : R) ^ n) by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg, map_one]; ring]
    simp only [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring

/-- Helper: `coeff` of `ccExpectedPoly p x c` is `(-1)^((c-1)*j) * ((sdimLambdaPoly p x)^c)[j]`. -/
lemma coeff_ccExpectedPoly [FiniteDimensional K M] (p : ℕ) (x : Module.End K M) (c j : ℕ) :
    (ccExpectedPoly p x c).coeff j =
      (-1 : ZMod p) ^ ((c - 1) * j) * ((sdimLambdaPoly p x) ^ c).coeff j := by
  rw [ccExpectedPoly, ← Polynomial.pow_comp]
  by_cases hc : Even c
  · simp only [hc, ↓reduceIte, coeff_comp_neg_X]
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · simp only [Nat.zero_sub, zero_mul, pow_zero, one_mul, pow_zero, Polynomial.coeff_one]
      split_ifs with hj
      · subst hj; simp
      · simp
    · obtain ⟨t, ht⟩ := hc
      have hodd : Odd (c - 1) := ⟨t - 1, by omega⟩
      have hpow : (-1 : ZMod p) ^ ((c - 1) * j) = (-1 : ZMod p) ^ j := by
        rw [pow_mul, hodd.neg_one_pow]
      rw [hpow]
  · simp only [hc, ↓reduceIte, Polynomial.comp_X]
    have hodd : Odd c := Nat.not_even_iff_odd.mp hc
    obtain ⟨t, ht⟩ := hodd
    have hev : Even ((c - 1) * j) := (show Even (c - 1) from ⟨t, by omega⟩).mul_right j
    rw [hev.neg_one_pow, one_mul]

/-- The `Q3a` relation at `(s = p^i, r)` (`1 ≤ r ≤ s`). -/
def Q3aHolds (K : Type*) [Field K] (p i r : ℕ) : Prop :=
  sdimLambdaPoly (K := K) p (jordanBlock K (p ^ i + r)) =
    sdimLambdaPoly (K := K) p (jordanBlock K (p ^ i - r)) *
      (sdimLambdaPoly (K := K) p (jordanBlock K r)).comp (-X) ^ 2

end Definitions

/-! ### 1. Core Building Blocks (Poincaré duality, low-degree `(CC)`, and `c = p`) -/

section CoreBuildingBlocks

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Helper: `sdim` is invariant under `LinearMap.dualMap`. -/
private lemma sdim_dualMap [FiniteDimensional K M] (p : ℕ) (f : Module.End K M) :
    sdim p f.dualMap = sdim p f := by
  simp only [sdim, Subspace.dual_finrank_eq, blockCount_dualMap]

/-- Helper: `sdim` is invariant under replacing an invertible linear map by its inverse. -/
private lemma sdim_symm_eq [FiniteDimensional K M] (p : ℕ) (e : M ≃ₗ[K] M) :
    sdim p (e.symm : Module.End K M) = sdim p (e : Module.End K M) := by
  simp only [sdim, blockCount_symm_eq]

/-- Helper: `sdimSP` is invariant under replacing `x` by its inverse when `x` is a `LinearEquiv`. -/
private lemma sdimSP_symm_eq [FiniteDimensional K M] (p : ℕ) {D : Module.End K M}
    (e : M ≃ₗ[K] M) (hDe : Commute D (e : Module.End K M))
    (hDe' : Commute D (e.symm : Module.End K M)) :
    sdimSP p D (e.symm : Module.End K M) hDe' = sdimSP p D (e : Module.End K M) hDe := by
  rw [sdimSP, sdimSP]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  have h1 : (bottomLayerMap D (e : Module.End K M) hDe c).comp
      (bottomLayerMap D (e.symm : Module.End K M) hDe' c) = LinearMap.id := by
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply, bottomLayerMap_mkQ, bottomLayerMap_mkQ]
    congr 1; apply Subtype.ext; exact e.apply_symm_apply u
  have h2 : (bottomLayerMap D (e.symm : Module.End K M) hDe' c).comp
      (bottomLayerMap D (e : Module.End K M) hDe c) = LinearMap.id := by
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply, bottomLayerMap_mkQ, bottomLayerMap_mkQ]
    congr 1; apply Subtype.ext; exact e.symm_apply_apply u
  let ec : BottomLayer D c ≃ₗ[K] BottomLayer D c :=
    LinearEquiv.ofLinearMap (bottomLayerMap D (e : Module.End K M) hDe c)
      (bottomLayerMap D (e.symm : Module.End K M) hDe' c) h1 h2
  exact sdim_symm_eq p ec

/-- Helper: multiplying `D` by a commuting unit `u` leaves `sdimSP p D x` unchanged. -/
private lemma sdimSP_unit_mul [FiniteDimensional K M] (p : ℕ) {D x : Module.End K M}
    (u : (Module.End K M)ˣ) (huD : Commute (u : Module.End K M) D)
    (hDx : Commute D x) (huDx : Commute ((u : Module.End K M) * D) x) :
    sdimSP p ((u : Module.End K M) * D) x huDx = sdimSP p D x hDx := by
  have hker : LinearMap.ker ((u : Module.End K M) * D) = LinearMap.ker D := by
    ext v; simp only [LinearMap.mem_ker, Module.End.mul_apply]
    constructor
    · intro h
      have h0 := congrArg ((u⁻¹ : (Module.End K M)ˣ) : Module.End K M) h
      rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_zero] at h0
      exact h0
    · intro h; rw [h, map_zero]
  have hrng : ∀ k : ℕ, LinearMap.range (((u : Module.End K M) * D) ^ k) =
      LinearMap.range (D ^ k) := fun k ↦ by
    rw [huD.mul_pow]
    ext v; simp only [LinearMap.mem_range, Module.End.mul_apply]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨((u : Module.End K M) ^ k) w, ?_⟩
      have hcommk : Commute ((u : Module.End K M) ^ k) (D ^ k) := (huD.pow_left k).pow_right k
      exact LinearMap.congr_fun hcommk.eq.symm w
    · rintro ⟨w, rfl⟩
      refine ⟨(((u⁻¹ : (Module.End K M)ˣ) : Module.End K M) ^ k) w, ?_⟩
      have hcommk : Commute ((u : Module.End K M) ^ k) (D ^ k) := (huD.pow_left k).pow_right k
      rw [← Module.End.mul_apply, hcommk.eq, Module.End.mul_apply,
        ← Module.End.mul_apply ((u : Module.End K M) ^ k),
        ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        inv_pow, mul_inv_cancel, Units.val_one, Module.End.one_apply]
  have hnum : ∀ c, layerNum ((u : Module.End K M) * D) c = layerNum D c := fun c ↦ by
    simp only [layerNum, hker, hrng]
  rw [sdimSP, sdimSP]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  let eNum : layerNum ((u : Module.End K M) * D) c ≃ₗ[K] layerNum D c :=
    LinearEquiv.ofEq _ _ (hnum c)
  have hden_map : (layerDen ((u : Module.End K M) * D) c).map eNum.toLinearMap = layerDen D c := by
    ext ⟨v, hv⟩
    constructor
    · rintro ⟨⟨w, hw⟩, hmem, heq⟩
      have hvw : w = v := congrArg Subtype.val heq
      subst hvw
      exact ⟨by rw [← hker]; exact hmem.1, by rw [← hrng c]; exact hmem.2⟩
    · intro hmem
      refine ⟨⟨v, by rw [hnum c]; exact hv⟩,
        ⟨by rw [hker]; exact hmem.1, by rw [hrng c]; exact hmem.2⟩, rfl⟩
  let eL : BottomLayer ((u : Module.End K M) * D) c ≃ₗ[K] BottomLayer D c :=
    Submodule.Quotient.equiv (layerDen ((u : Module.End K M) * D) c) (layerDen D c) eNum hden_map
  refine OddPBarrier.sdim_conj p _ _ eL fun z ↦ ?_
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
  rfl

/-- Helper: `(D.dualMap ^ k) ψ v = ψ ((D ^ k) v)`. -/
private lemma dualMap_pow_apply (D : Module.End K M) (k : ℕ) (ψ : Module.Dual K M) (v : M) :
    ((D.dualMap ^ k) ψ) v = ψ ((D ^ k) v) := by
  induction k generalizing ψ v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.dualMap_apply', LinearMap.comp_apply, ih]

/-- Helper: `sdimSP` is invariant under passing to dual maps `(D*, x*)`. -/
private lemma sdimSP_dualMap [FiniteDimensional K M] (p : ℕ) {D x : Module.End K M}
    (hDx : Commute D x) (hDx_dual : Commute D.dualMap x.dualMap) :
    sdimSP p D.dualMap x.dualMap hDx_dual = sdimSP p D x hDx := by
  classical
  rw [sdimSP, sdimSP]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  congr 1
  -- Define the canonical nondegenerate pairing `B : BottomLayer D c →ₗ Dual K (BottomLayer D* c)`
  -- sending `[D^{c-1} u], [(D*)^{c-1} ψ] ↦ ψ(D^{c-1} u) = ((D*)^{c-1} ψ)(u)`.
  have hraw : ∀ (v : layerNum D c) (φ : layerNum D.dualMap c),
      ∀ (u : M), (D ^ (c - 1)) u = v.1 →
      ∀ (ψ : Module.Dual K M), (D.dualMap ^ (c - 1)) ψ = φ.1 →
      ψ v.1 = φ.1 u := fun v φ u hu ψ hψ ↦ by
    rw [← hu, ← dualMap_pow_apply, hψ]
  let liftVal : layerNum D c → layerNum D.dualMap c → K := fun v φ ↦
    (Classical.choose φ.2.2) v.1
  have hliftVal_eq_psi : ∀ (v : layerNum D c) (φ : layerNum D.dualMap c) (ψ : Module.Dual K M),
      (D.dualMap ^ (c - 1)) ψ = φ.1 → liftVal v φ = ψ v.1 := fun v φ ψ hψ ↦ by
    obtain ⟨u, hu⟩ := v.2.2
    dsimp only [liftVal]
    rw [hraw v φ u hu (Classical.choose φ.2.2) (Classical.choose_spec φ.2.2),
      ← hraw v φ u hu ψ hψ]
  have hliftVal_eq_u : ∀ (v : layerNum D c) (φ : layerNum D.dualMap c) (u : M),
      (D ^ (c - 1)) u = v.1 → liftVal v φ = φ.1 u := fun v φ u hu ↦
    hraw v φ u hu (Classical.choose φ.2.2) (Classical.choose_spec φ.2.2)
  have hliftVal_zero_left : ∀ (v : layerNum D c) (φ : layerNum D.dualMap c),
      v ∈ layerDen D c → liftVal v φ = 0 := fun v φ hv ↦ by
    obtain ⟨w, hw⟩ := hv.2
    obtain ⟨ψ, hψ⟩ := φ.2.2
    change (D ^ c) w = v.1 at hw
    have hpow : D.dualMap ^ c = D.dualMap * D.dualMap ^ (c - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hc1]
    rw [hliftVal_eq_psi v φ ψ hψ, ← hw, ← dualMap_pow_apply, hpow,
      Module.End.mul_apply, hψ, LinearMap.mem_ker.mp φ.2.1, LinearMap.zero_apply]
  have hliftVal_zero_right : ∀ (v : layerNum D c) (φ : layerNum D.dualMap c),
      φ ∈ layerDen D.dualMap c → liftVal v φ = 0 := fun v φ hφ ↦ by
    obtain ⟨u, hu⟩ := v.2.2
    obtain ⟨η, hη⟩ := hφ.2
    change (D.dualMap ^ c) η = φ.1 at hη
    rw [hliftVal_eq_u v φ u hu, ← hη, dualMap_pow_apply, ← Nat.sub_add_cancel hc1,
      pow_succ', Module.End.mul_apply, hu, LinearMap.mem_ker.mp v.2.1, map_zero]
  let pairNum : layerNum D c →ₗ[K] layerNum D.dualMap c →ₗ[K] K :=
    { toFun := fun v ↦
        { toFun := fun φ ↦ liftVal v φ
          map_add' := fun φ₁ φ₂ ↦ by
            obtain ⟨u, hu⟩ := v.2.2
            rw [hliftVal_eq_u v (φ₁ + φ₂) u hu, hliftVal_eq_u v φ₁ u hu,
              hliftVal_eq_u v φ₂ u hu]; rfl
          map_smul' := fun a φ ↦ by
            obtain ⟨u, hu⟩ := v.2.2
            rw [hliftVal_eq_u v (a • φ) u hu, hliftVal_eq_u v φ u hu]; simp }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun φ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, liftVal,
          Submodule.coe_add, map_add]
      map_smul' := fun a v ↦ LinearMap.ext fun φ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, liftVal,
          SetLike.val_smul, map_smul, RingHom.id_apply] }
  let pairMid : layerNum D c →ₗ[K] Module.Dual K (BottomLayer D.dualMap c) :=
    { toFun := fun v ↦ (layerDen D.dualMap c).liftQ (pairNum v) fun φ hφ ↦ by
        rw [LinearMap.mem_ker]; exact hliftVal_zero_right v φ hφ
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun z ↦ by
        rcases Submodule.Quotient.mk_surjective _ z with ⟨φ, rfl⟩
        change liftVal (v₁ + v₂) φ = liftVal v₁ φ + liftVal v₂ φ
        simp [liftVal, map_add]
      map_smul' := fun a v ↦ LinearMap.ext fun z ↦ by
        rcases Submodule.Quotient.mk_surjective _ z with ⟨φ, rfl⟩
        change liftVal (a • v) φ = a * liftVal v φ
        simp [liftVal, map_smul] }
  let pairMap : BottomLayer D c →ₗ[K] Module.Dual K (BottomLayer D.dualMap c) :=
    (layerDen D c).liftQ pairMid fun v hv ↦ by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨φ, rfl⟩
      exact hliftVal_zero_left v φ hv
  have hpair_inj : Function.Injective pairMap := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨v.2.1, ?_⟩
    by_contra hnot
    let q : M →ₗ[K] (M ⧸ LinearMap.range (D ^ c)) := (LinearMap.range (D ^ c)).mkQ
    have hqv : q v.1 ≠ 0 := by
      intro h0
      exact hnot ((Submodule.Quotient.mk_eq_zero _).mp h0)
    let bQ := Module.finBasis K (M ⧸ LinearMap.range (D ^ c))
    have hex : ∃ i, bQ.repr (q v.1) i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : bQ.repr (q v.1) = 0 := Finsupp.ext hall
      exact hqv (bQ.repr.injective (by rw [h0, map_zero]))
    obtain ⟨i, hi⟩ := hex
    let ψ : Module.Dual K M := (bQ.coord i).comp q
    have hψ_ker : (D.dualMap ^ c) ψ = 0 := by
      apply LinearMap.ext; intro w
      rw [dualMap_pow_apply, LinearMap.zero_apply]
      change bQ.coord i (q ((D ^ c) w)) = 0
      have hq0 : q ((D ^ c) w) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩
      rw [hq0, map_zero]
    let φ : layerNum D.dualMap c := ⟨(D.dualMap ^ (c - 1)) ψ,
      ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ',
            Nat.sub_add_cancel hc1, hψ_ker],
        ⟨ψ, rfl⟩⟩⟩
    have h0 : pairMap (Submodule.Quotient.mk v) (Submodule.Quotient.mk φ) = 0 := by
      rw [hz, LinearMap.zero_apply]
    change liftVal v φ = 0 at h0
    rw [hliftVal_eq_psi v φ ψ rfl] at h0
    exact hi h0
  have hfin_eq : finrank K (BottomLayer D c) =
      finrank K (Module.Dual K (BottomLayer D.dualMap c)) := by
    rw [Subspace.dual_finrank_eq]
    have h1 := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + D) hc1
    have h2 := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + D.dualMap) hc1
    rw [add_sub_cancel_left] at h1 h2
    rw [h1, h2]
    have h1D : (1 + D).dualMap = 1 + D.dualMap := by
      apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro v; simp
    rw [← h1D, blockCount_dualMap]
  let eDual : BottomLayer D c ≃ₗ[K] Module.Dual K (BottomLayer D.dualMap c) :=
    LinearEquiv.ofBijective pairMap
      ⟨hpair_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hpair_inj⟩
  have hconj : ∀ z, eDual (bottomLayerMap D x hDx c z) =
      (bottomLayerMap D.dualMap x.dualMap hDx_dual c).dualMap (eDual z) := by
    intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
    apply LinearMap.ext; intro w
    rcases Submodule.Quotient.mk_surjective _ w with ⟨φ, rfl⟩
    change liftVal ⟨x v.1, _⟩ φ = liftVal v ⟨x.dualMap φ.1, _⟩
    obtain ⟨ψ, hψ⟩ := φ.2.2
    rw [hliftVal_eq_psi _ φ ψ hψ]
    have hcomm_pow : (D.dualMap ^ (c - 1)) (x.dualMap ψ) = x.dualMap φ.1 := by
      rw [← hψ, ← Module.End.mul_apply, ← Module.End.mul_apply, (hDx_dual.pow_left (c - 1)).eq]
    rw [hliftVal_eq_psi v _ (x.dualMap ψ) hcomm_pow]
    rfl
  symm
  rw [OddPBarrier.sdim_conj p _ _ eDual hconj, sdim_dualMap]

/-- **Poincaré duality for `sdimSP`** on exterior powers of a commuting `(D, x)`-module with
`D^p = 0` and unipotent `x`: `sdimSP(Λ^{N-j} M) = sdimSP(Λ^j M)` for `j ≤ N = dim M`. -/
theorem sdimSP_extMap_compl [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    {D x : Module.End K M} (hD : D ^ p = 0) (hDx : Commute D x) (hx : IsUnipotent x)
    {j : ℕ} (hj : j ≤ finrank K M) :
    sdimSP p (extMap (finrank K M - j) (1 + D) - 1) (extMap (finrank K M - j) x)
        (commute_extMap_diff hDx (finrank K M - j)) =
      sdimSP p (extMap j (1 + D) - 1) (extMap j x) (commute_extMap_diff hDx j) := by
  classical
  let r := finrank K M - j
  have hrs : r + j = finrank K M := Nat.sub_add_cancel hj
  let b := Module.finBasis K M
  let vol : (⋀[K]^(finrank K M) M) ≃ₗ[K] K := b.exteriorPowerTopEquiv
  let B : (⋀[K]^r M) →ₗ[K] (⋀[K]^j M) →ₗ[K] K := exteriorPower.wedgePairing vol hrs
  have hB : (exteriorPower.wedgePairing vol hrs).IsPerfPair := inferInstance
  let e : (⋀[K]^r M) ≃ₗ[K] Module.Dual K (⋀[K]^j M) :=
    LinearEquiv.ofBijective B hB.bijective_left
  have hinv : ∀ (f : Module.End K M) (hf : IsUnipotent f) (u : ⋀[K]^r M) (v : ⋀[K]^j M),
      B (extMap r f u) (extMap j f v) = B u v := fun f hf ↦ by
    have hcomp : B.compl₁₂ (extMap r f) (extMap j f) = B := by
      apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun u ↦ ?_
      apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun v ↦ ?_
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply,
        extMap, exteriorPower.map_apply_ιMulti, B, exteriorPower.wedgePairing,
        LinearMap.compr₂_apply, exteriorPower.wedge_ιMulti]
      have happ : Fin.append (f ∘ u) (f ∘ v) = f ∘ Fin.append u v := by
        funext i; refine Fin.addCases ?_ ?_ i <;> intro t <;>
          simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
      rw [happ]
      have hmap : ∀ {n : ℕ} (h : r + j = n) (vol' : (⋀[K]^n M) ≃ₗ[K] K)
          (h1 : extMap n f = 1),
          (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
            (exteriorPower.ιMulti K (r + j) (f ∘ Fin.append u v)) =
          (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
            (exteriorPower.ιMulti K (r + j) (Fin.append u v)) := by
        intro n h vol' h1; subst h
        change vol' (exteriorPower.ιMulti K (r + j) (f ∘ Fin.append u v)) =
          vol' (exteriorPower.ιMulti K (r + j) (Fin.append u v))
        rw [← exteriorPower.map_apply_ιMulti, ← extMap, h1, Module.End.one_apply]
      exact hmap hrs vol (extMap_finrank_eq_one hf)
    intro u v; exact LinearMap.congr_fun (LinearMap.congr_fun hcomp u) v
  have h1D : IsUnipotent (1 + D) := ⟨p, by rw [add_sub_cancel_left]; exact hD⟩
  let eD : (⋀[K]^j M) ≃ₗ[K] (⋀[K]^j M) := extMapEquiv h1D j
  let ex : (⋀[K]^j M) ≃ₗ[K] (⋀[K]^j M) := extMapEquiv hx j
  have hconj_map : ∀ (f : Module.End K M) (hf : IsUnipotent f) (u : ⋀[K]^r M),
      e (extMap r f u) = ((extMapEquiv hf j).symm : Module.End K (⋀[K]^j M)).dualMap (e u) := by
    intro f hf u; apply LinearMap.ext; intro v
    change B (extMap r f u) v = B u ((extMapEquiv hf j).symm v)
    have hv : v = extMap j f ((extMapEquiv hf j).symm v) :=
      ((extMapEquiv hf j).apply_symm_apply v).symm
    conv_lhs => rw [hv]
    exact hinv f hf u ((extMapEquiv hf j).symm v)
  have hconj_D : ∀ u, e ((extMap r (1 + D) - 1) u) =
      ((eD.symm : Module.End K (⋀[K]^j M)) - 1).dualMap (e u) := fun u ↦ by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hconj_map (1 + D) h1D u]
    apply LinearMap.ext; intro v; simp [eD]
  have hconj_x : ∀ u, e (extMap r x u) =
      (ex.symm : Module.End K (⋀[K]^j M)).dualMap (e u) := hconj_map x hx
  have hcomm_eDx : Commute (eD : Module.End K (⋀[K]^j M)) (ex : Module.End K (⋀[K]^j M)) := by
    have hcomm1 : Commute (1 + D) x := (Commute.one_left x).add_left hDx
    change extMap j (1 + D) * extMap j x = extMap j x * extMap j (1 + D)
    dsimp only [extMap]
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← exteriorPower.map_comp, ← exteriorPower.map_comp,
      ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hcomm1.eq]
  have hcomm_eD_ex' : Commute (eD : Module.End K (⋀[K]^j M))
      (ex.symm : Module.End K (⋀[K]^j M)) := by
    apply LinearMap.ext; intro v
    have h1 := LinearMap.congr_fun hcomm_eDx.eq (ex.symm v)
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1 ⊢
    exact (ex.symm_apply_eq.mpr h1).symm
  have hcomm_symm : Commute (eD.symm : Module.End K (⋀[K]^j M))
      (ex.symm : Module.End K (⋀[K]^j M)) := by
    apply LinearMap.ext; intro v
    have h1 := LinearMap.congr_fun hcomm_eD_ex'.eq (eD.symm v)
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1 ⊢
    exact eD.symm_apply_eq.mpr h1.symm
  have hcomm_sub : Commute ((eD.symm : Module.End K (⋀[K]^j M)) - 1)
      (ex.symm : Module.End K (⋀[K]^j M)) :=
    hcomm_symm.sub_left (Commute.one_left _)
  have hcomm_dual : Commute (((eD.symm : Module.End K (⋀[K]^j M)) - 1).dualMap)
      (ex.symm : Module.End K (⋀[K]^j M)).dualMap := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro v
    change ψ ((ex.symm : Module.End K (⋀[K]^j M)) (((eD.symm : Module.End K (⋀[K]^j M)) - 1) v)) =
      ψ ((((eD.symm : Module.End K (⋀[K]^j M)) - 1)) ((ex.symm : Module.End K (⋀[K]^j M)) v))
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, hcomm_sub.eq]
  rw [sdimSP_conj p (commute_extMap_diff hDx r) hcomm_dual e hconj_D hconj_x,
    sdimSP_dualMap p hcomm_sub hcomm_dual]
  let uNeg : (Module.End K (⋀[K]^j M))ˣ :=
    { val := -(eD.symm : Module.End K (⋀[K]^j M))
      inv := -(eD : Module.End K (⋀[K]^j M))
      val_inv := by
        rw [neg_mul_neg]; apply LinearMap.ext; intro v; exact eD.symm_apply_apply v
      inv_val := by
        rw [neg_mul_neg]; apply LinearMap.ext; intro v; exact eD.apply_symm_apply v }
  have huEq : ((eD.symm : Module.End K (⋀[K]^j M)) - 1) =
      (uNeg : Module.End K (⋀[K]^j M)) * ((eD : Module.End K (⋀[K]^j M)) - 1) := by
    apply LinearMap.ext; intro v
    simp only [uNeg, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.neg_apply, Module.End.one_apply, map_sub, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    abel
  have huD : Commute (uNeg : Module.End K (⋀[K]^j M)) ((eD : Module.End K (⋀[K]^j M)) - 1) := by
    apply LinearMap.ext; intro v
    simp only [uNeg, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.neg_apply, Module.End.one_apply, map_sub, map_neg, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    abel
  have hcomm_D_ex' : Commute ((eD : Module.End K (⋀[K]^j M)) - 1)
      (ex.symm : Module.End K (⋀[K]^j M)) :=
    hcomm_eD_ex'.sub_left (Commute.one_left _)
  have hcomm_uD : Commute ((uNeg : Module.End K (⋀[K]^j M)) *
      ((eD : Module.End K (⋀[K]^j M)) - 1)) (ex.symm : Module.End K (⋀[K]^j M)) := by
    rw [← huEq]; exact hcomm_sub
  have hstep1 : sdimSP p ((eD.symm : Module.End K (⋀[K]^j M)) - 1)
      (ex.symm : Module.End K (⋀[K]^j M)) hcomm_sub =
      sdimSP p ((uNeg : Module.End K (⋀[K]^j M)) * ((eD : Module.End K (⋀[K]^j M)) - 1))
        (ex.symm : Module.End K (⋀[K]^j M)) hcomm_uD := by
    congr 1
  rw [hstep1, sdimSP_unit_mul p uNeg huD hcomm_D_ex' hcomm_uD]
  exact sdimSP_symm_eq p ex (commute_extMap_diff hDx j) hcomm_D_ex'

/-- Helper: `shift K (k + 1) (Pi.single 0 1) = 0` and
`shift K (k + 1) (Pi.single j.succ 1) = Pi.single j.castSucc 1`. -/
private lemma shift_single_zero (k : ℕ) :
    shift K (k + 1) (Pi.single (M := fun _ : Fin (k + 1) ↦ K) 0 1) = 0 := by
  funext i
  simp only [shift, LinearMap.pi_apply, Pi.zero_apply]
  split_ifs with h
  · simp only [LinearMap.proj_apply]
    exact Pi.single_eq_of_ne (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega) 1
  · rfl

private lemma shift_single_succ {k : ℕ} (j : Fin k) :
    shift K (k + 1) (Pi.single (M := fun _ : Fin (k + 1) ↦ K) j.succ 1) =
      Pi.single (M := fun _ : Fin (k + 1) ↦ K) j.castSucc 1 := by
  funext i
  simp only [shift, LinearMap.pi_apply]
  by_cases hi : i = j.castSucc
  · subst hi
    have hlt : j.1 + 1 < k + 1 := by omega
    simp only [Fin.val_castSucc, hlt, ↓reduceDIte, LinearMap.proj_apply, Pi.single_eq_same]
    have heq : (⟨j.1 + 1, hlt⟩ : Fin (k + 1)) = j.succ := rfl
    rw [heq, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hi]
    split_ifs with hlt
    · simp only [LinearMap.proj_apply]
      refine Pi.single_eq_of_ne ?_ 1
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      exact hi (Fin.ext (by dsimp; omega))
    · rfl

/-- Helper: `G`-equivariant `P`-splitting of any finite-dimensional `K`-vector space with a
nilpotent operator `D` (`D^k = 0`) and a commuting action of a finite group `G` with
`(|G| : K) ≠ 0`. -/
private lemma exists_equivariant_pSplit {V G : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (hG : (Fintype.card G : K) ≠ 0)
    (k : ℕ) (D : Module.End K V) (hDk : D ^ k = 0)
    (ρ : G →* Module.End K V) (hρD : ∀ g, Commute (ρ g) D) :
    ∃ (dimW : Fin k → ℕ) (ρW : ∀ r : Fin k, G →* Module.End K (Fin (dimW r) → K))
      (φ : V ≃ₗ[K] ∀ r : Fin k, (Fin (dimW r) → K) ⊗[K] (Fin (r.1 + 1) → K)),
      (∀ v, φ (D v) =
        LinearMap.piMap
          (fun r ↦ LinearMap.lTensor (Fin (dimW r) → K) (shift K (r.1 + 1))) (φ v)) ∧
      (∀ g v, φ (ρ g v) =
        LinearMap.piMap
          (fun r ↦ LinearMap.rTensor (Fin (r.1 + 1) → K) (ρW r g)) (φ v)) := by
  classical
  induction k generalizing V with
  | zero =>
    have h1 : (1 : Module.End K V) = 0 := by simpa using hDk
    have hsub : Subsingleton V := ⟨fun x y ↦ by
      have hx : x = 0 := by simpa using LinearMap.congr_fun h1 x
      have hy : y = 0 := by simpa using LinearMap.congr_fun h1 y
      rw [hx, hy]⟩
    refine ⟨Fin.elim0, fun r ↦ r.elim0,
      { toFun := fun _ r ↦ r.elim0
        invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ funext fun r ↦ r.elim0
        map_smul' := fun _ _ ↦ funext fun r ↦ r.elim0
        left_inv := fun v ↦ Subsingleton.elim _ _
        right_inv := fun w ↦ funext fun r ↦ r.elim0 },
      fun _ ↦ funext fun r ↦ r.elim0, fun _ _ ↦ funext fun r ↦ r.elim0⟩
  | succ k ih =>
    let Kk : Submodule K V := LinearMap.ker (D ^ k)
    let Q := V ⧸ Kk
    have hρ_mem : ∀ (g : G) (v : V), v ∈ Kk → ρ g v ∈ Kk := fun g v hv ↦ by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← Module.End.mul_apply, ((hρD g).pow_right k).eq.symm, Module.End.mul_apply, hv, map_zero]
    let ρQ_fun : G → Module.End K Q := fun g ↦ Kk.mapQ Kk (ρ g) (fun v hv ↦ hρ_mem g v hv)
    let ρQ : G →* Module.End K Q :=
      { toFun := ρQ_fun
        map_one' := by
          apply LinearMap.ext; intro q
          rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
          change Kk.mkQ (ρ 1 v) = Kk.mkQ v; rw [map_one]; rfl
        map_mul' := fun g h ↦ by
          apply LinearMap.ext; intro q
          rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
          change Kk.mkQ (ρ (g * h) v) = Kk.mkQ (ρ g (ρ h v)); rw [map_mul]; rfl }
    have hmkQ_ρ : ∀ (g : G) (v : V), Kk.mkQ (ρ g v) = ρQ g (Kk.mkQ v) := fun _ _ ↦ rfl
    -- Build a `G`-equivariant section `s : Q →ₗ[K] V` of `Kk.mkQ`.
    let bQ := Module.finBasis K Q
    let s₀ : Q →ₗ[K] V :=
      bQ.constr K fun i ↦ Classical.choose (Submodule.Quotient.mk_surjective _ (bQ i))
    have hs₀_sec : ∀ q : Q, Kk.mkQ (s₀ q) = q := by
      suffices h : Kk.mkQ.comp s₀ = LinearMap.id from LinearMap.congr_fun h
      apply bQ.ext; intro i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, s₀, Basis.constr_basis]
      exact Classical.choose_spec (Submodule.Quotient.mk_surjective _ (bQ i))
    let s : Q →ₗ[K] V :=
      (Fintype.card G : K)⁻¹ • ∑ g : G, (ρ g).comp (s₀.comp (ρQ g⁻¹))
    have hs_sec : ∀ q : Q, Kk.mkQ (s q) = q := fun q ↦ by
      simp only [s, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
        map_smul, map_sum, hmkQ_ρ, hs₀_sec, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, Module.End.one_apply, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hG, one_smul]
    have hs_eqv : ∀ (h : G) (q : Q), s (ρQ h q) = ρ h (s q) := fun h q ↦ by
      simp only [s, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
        map_smul, map_sum]
      congr 1
      rw [← Equiv.sum_comp (Equiv.mulLeft h)]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      change ρ (h * g) (s₀ (ρQ (h * g)⁻¹ (ρQ h q))) = ρ h (ρ g (s₀ (ρQ g⁻¹ q)))
      rw [map_mul, Module.End.mul_apply, ← Module.End.mul_apply (ρQ (h * g)⁻¹),
        ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    -- Define the top-layer embedding `ι : Q ⊗ (Fin (k + 1) → K) →ₗ[K] V`.
    let ι : (Q ⊗[K] (Fin (k + 1) → K)) →ₗ[K] V :=
      TensorProduct.lift
        { toFun := fun q ↦
            { toFun := fun f ↦ ∑ j : Fin (k + 1), f j • (D ^ (k - j.1)) (s q)
              map_add' := fun f₁ f₂ ↦ by
                simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
              map_smul' := fun a f ↦ by
                simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
                  RingHom.id_apply] }
          map_add' := fun q₁ q₂ ↦ LinearMap.ext fun f ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add,
              Finset.sum_add_distrib]
          map_smul' := fun a q ↦ LinearMap.ext fun f ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
              smul_comm _ a, Finset.smul_sum, RingHom.id_apply] }
    have hι_single : ∀ (q : Q) (j : Fin (k + 1)),
        ι (q ⊗ₜ Pi.single (M := fun _ : Fin (k + 1) ↦ K) j 1) = (D ^ (k - j.1)) (s q) := by
      intro q j
      simp only [ι, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hι_D : ∀ z, D (ι z) = ι (LinearMap.lTensor Q (shift K (k + 1)) z) := by
      suffices h : D.comp ι = ι.comp (LinearMap.lTensor Q (shift K (k + 1))) from
        LinearMap.congr_fun h
      apply TensorProduct.ext'; intro q f
      have hf : f = ∑ j : Fin (k + 1), f j • Pi.single (M := fun _ : Fin (k + 1) ↦ K) j 1 := by
        funext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [hf]
      conv_rhs => rw [hf]
      simp only [LinearMap.comp_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        map_sum, map_smul, LinearMap.lTensor_tmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [hι_single]
      refine Fin.cases ?_ ?_ j
      · rw [shift_single_zero, TensorProduct.tmul_zero, map_zero, Fin.val_zero, Nat.sub_zero,
          ← Module.End.mul_apply, ← pow_succ', hDk, LinearMap.zero_apply]
      · intro r
        rw [shift_single_succ, hι_single, Fin.val_succ, Fin.val_castSucc, ← Module.End.mul_apply,
          ← pow_succ', show k - (r.1 + 1) + 1 = k - r.1 by omega]
    have hι_G : ∀ (g : G) (z : Q ⊗[K] (Fin (k + 1) → K)),
        ρ g (ι z) = ι (LinearMap.rTensor (Fin (k + 1) → K) (ρQ g) z) := by
      intro g
      suffices h : (ρ g).comp ι = ι.comp (LinearMap.rTensor (Fin (k + 1) → K) (ρQ g)) from
        LinearMap.congr_fun h
      apply TensorProduct.ext'; intro q f
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, ι, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [← Module.End.mul_apply, ((hρD g).pow_right (k - j.1)).eq, Module.End.mul_apply, hs_eqv]
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      -- Expand `z = ∑ j, q_j ⊗ₜ e_j` using `TensorProduct.piScalarRight`.
      let eZ : (Q ⊗[K] (Fin (k + 1) → K)) ≃ₗ[K] (Fin (k + 1) → Q) :=
        TensorProduct.piScalarRight K K Q (Fin (k + 1))
      have hz_sum : z = ∑ j : Fin (k + 1), eZ z j ⊗ₜ Pi.single j (1 : K) := by
        apply eZ.injective
        rw [map_sum]
        funext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp [eZ, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
        · intro j _ hj
          simp [eZ, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
            Pi.single_eq_of_ne (Ne.symm hj)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hvan : ∀ m : ℕ, m ≤ k + 1 → ∀ j : Fin (k + 1), k + 1 - m ≤ j.1 → eZ z j = 0 := by
        intro m
        induction m with
        | zero => intro _ j hj; omega
        | succ m ihm =>
          intro hm j hj
          by_cases hgt : k + 1 - m ≤ j.1
          · exact ihm (by omega) j hgt
          · have hjeq : j.1 = k - m := by omega
            have hDk_z : (D ^ j.1) (ι z) = 0 := by rw [hz, map_zero]
            rw [hz_sum, map_sum, map_sum] at hDk_z
            have hterm : ∀ i : Fin (k + 1),
                (D ^ j.1) (ι (eZ z i ⊗ₜ Pi.single i (1 : K))) =
                  if i = j then (D ^ k) (s (eZ z j)) else 0 := fun i ↦ by
              rw [hι_single, ← Module.End.mul_apply, ← pow_add]
              by_cases hij : i = j
              · subst hij
                simp only [↓reduceIte, show i.1 + (k - i.1) = k by omega]
              · simp only [hij, ↓reduceIte]
                by_cases hlt : i.1 < j.1
                · have hge : k + 1 ≤ j.1 + (k - i.1) := by omega
                  have hpow : D ^ (j.1 + (k - i.1)) = 0 := by
                    rw [show j.1 + (k - i.1) = (k + 1) + (j.1 + (k - i.1) - (k + 1)) by omega,
                      pow_add, hDk, zero_mul]
                  rw [hpow, LinearMap.zero_apply]
                · have hgt' : k + 1 - m ≤ i.1 := by
                    have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
                    omega
                  rw [ihm (by omega) i hgt', map_zero, map_zero]
            simp_rw [hterm] at hDk_z
            rw [Finset.sum_ite_eq' Finset.univ j] at hDk_z
            simp only [Finset.mem_univ, ↓reduceIte] at hDk_z
            have hmem : s (eZ z j) ∈ Kk := LinearMap.mem_ker.mpr hDk_z
            have hq0 : Kk.mkQ (s (eZ z j)) = 0 := (Submodule.Quotient.mk_eq_zero Kk).mpr hmem
            rwa [hs_sec] at hq0
      rw [hz_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hvan (k + 1) le_rfl j (by omega), TensorProduct.zero_tmul]
    -- Build the `K[D]`-retraction `π₀(v) = ∑ j, p_top(D^j v) ⊗ₜ e_j`, then average over `G`.
    let T := LinearMap.range ι
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl T
    let eT : (Q ⊗[K] (Fin (k + 1) → K)) ≃ₗ[K] T := LinearEquiv.ofInjective ι hι_inj
    let projT : V →ₗ[K] T :=
      (LinearMap.fst K T C).comp (Submodule.prodEquivOfIsCompl T C hC).symm.toLinearMap
    have hprojT_ι : ∀ z, projT (ι z) = eT z := fun z ↦ by
      have h1 : (Submodule.prodEquivOfIsCompl T C hC) (eT z, (0 : C)) = ι z := by
        change (T.subtype.coprod C.subtype) (eT z, (0 : C)) = ι z
        simp only [LinearMap.coprod_apply, Submodule.coe_subtype, Submodule.coe_zero, add_zero]
        rfl
      have h2 := congrArg (Submodule.prodEquivOfIsCompl T C hC).symm h1
      rw [LinearEquiv.symm_apply_apply] at h2
      change ((Submodule.prodEquivOfIsCompl T C hC).symm (ι z)).1 = eT z
      rw [← h2]
    let eval0 : (Q ⊗[K] (Fin (k + 1) → K)) →ₗ[K] Q :=
      TensorProduct.lift
        { toFun := fun q ↦
            { toFun := fun f ↦ f 0 • q
              map_add' := fun f₁ f₂ ↦ by simp [add_smul]
              map_smul' := fun a f ↦ by simp [mul_smul] }
          map_add' := fun q₁ q₂ ↦ LinearMap.ext fun f ↦ by simp [smul_add]
          map_smul' := fun a q ↦ LinearMap.ext fun f ↦ by simp [smul_comm _ a] }
    let pTop : V →ₗ[K] Q := eval0.comp (eT.symm.toLinearMap.comp projT)
    have hpTop_ι : ∀ (q : Q) (j : Fin (k + 1)),
        pTop ((D ^ (k - j.1)) (s q)) = if j = 0 then q else 0 := fun q j ↦ by
      rw [← hι_single]
      simp only [pTop, LinearMap.comp_apply, LinearEquiv.coe_coe, hprojT_ι,
        LinearEquiv.symm_apply_apply, eval0, TensorProduct.lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    let π₀ : V →ₗ[K] (Q ⊗[K] (Fin (k + 1) → K)) :=
      ∑ j : Fin (k + 1),
        { toFun := fun v ↦ pTop ((D ^ j.1) v) ⊗ₜ Pi.single (M := fun _ : Fin (k + 1) ↦ K) j 1
          map_add' := fun u v ↦ by simp [map_add, TensorProduct.add_tmul]
          map_smul' := fun a v ↦ by simp [map_smul, TensorProduct.smul_tmul'] }
    have hπ₀_apply : ∀ v, π₀ v =
        ∑ j : Fin (k + 1), pTop ((D ^ j.1) v) ⊗ₜ Pi.single (M := fun _ : Fin (k + 1) ↦ K) j 1 := by
      intro v; simp only [π₀, LinearMap.sum_apply]; rfl
    have hπ₀_D : ∀ v, π₀ (D v) = LinearMap.lTensor Q (shift K (k + 1)) (π₀ v) := fun v ↦ by
      rw [hπ₀_apply, hπ₀_apply, map_sum]
      simp only [LinearMap.lTensor_tmul]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_last, ← Module.End.mul_apply, ← pow_succ, hDk, LinearMap.zero_apply,
        map_zero, TensorProduct.zero_tmul, add_zero, shift_single_zero, TensorProduct.tmul_zero,
        zero_add, Fin.val_castSucc, Fin.val_succ, shift_single_succ]
    have hπ₀_ι : ∀ z, π₀ (ι z) = z := by
      suffices h : π₀.comp ι = LinearMap.id from LinearMap.congr_fun h
      apply TensorProduct.ext'; intro q f
      have hf : f = ∑ r : Fin (k + 1), f r • Pi.single (M := fun _ : Fin (k + 1) ↦ K) r 1 := by
        funext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [hf]
      conv_rhs => rw [hf]
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.tmul_sum,
        TensorProduct.tmul_smul, map_sum, map_smul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [hι_single, hπ₀_apply, Finset.sum_eq_single r]
      · rw [← Module.End.mul_apply, ← pow_add, show r.1 + (k - r.1) = k by omega]
        have h0 := hpTop_ι q 0
        simp only [Fin.val_zero, Nat.sub_zero, ↓reduceIte] at h0
        rw [h0]
      · intro j _ hj
        rw [← Module.End.mul_apply, ← pow_add]
        by_cases hgt : r.1 < j.1
        · have hpow : D ^ (j.1 + (k - r.1)) = 0 := by
            rw [show j.1 + (k - r.1) = (k + 1) + (j.1 + (k - r.1) - (k + 1)) by omega,
              pow_add, hDk, zero_mul]
          rw [hpow, LinearMap.zero_apply, map_zero, TensorProduct.zero_tmul]
        · have hlt : j.1 < r.1 := by have : j.1 ≠ r.1 := fun h ↦ hj (Fin.ext h); omega
          let t : Fin (k + 1) := ⟨r.1 - j.1, by omega⟩
          have htne : t ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [t] at this; omega
          have heq : j.1 + (k - r.1) = k - t.1 := by dsimp [t]; omega
          rw [heq, hpTop_ι q t]
          simp only [htne, ↓reduceIte, TensorProduct.zero_tmul]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Average `π₀` over `G` to get a `G`- and `D`-equivariant retraction `π`.
    let π : V →ₗ[K] (Q ⊗[K] (Fin (k + 1) → K)) :=
      (Fintype.card G : K)⁻¹ •
        ∑ g : G, (LinearMap.rTensor (Fin (k + 1) → K) (ρQ g)).comp (π₀.comp (ρ g⁻¹))
    have hπ_D : ∀ v, π (D v) = LinearMap.lTensor Q (shift K (k + 1)) (π v) := fun v ↦ by
      simp only [π, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.comp_apply, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← Module.End.mul_apply, (hρD g⁻¹).eq, Module.End.mul_apply, hπ₀_D]
      have hcomm : (LinearMap.rTensor (Fin (k + 1) → K) (ρQ g)).comp
          (LinearMap.lTensor Q (shift K (k + 1))) =
          (LinearMap.lTensor Q (shift K (k + 1))).comp
            (LinearMap.rTensor (Fin (k + 1) → K) (ρQ g)) := by
        apply TensorProduct.ext'; intro q f; simp
      exact LinearMap.congr_fun hcomm (π₀ (ρ g⁻¹ v))
    have hπ_G : ∀ (h : G) (v : V),
        π (ρ h v) = LinearMap.rTensor (Fin (k + 1) → K) (ρQ h) (π v) := fun h v ↦ by
      simp only [π, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.comp_apply, map_smul, map_sum]
      congr 1
      rw [← Equiv.sum_comp (Equiv.mulLeft h)]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      change LinearMap.rTensor (Fin (k + 1) → K) (ρQ (h * g)) (π₀ (ρ (h * g)⁻¹ (ρ h v))) =
        LinearMap.rTensor (Fin (k + 1) → K) (ρQ h)
          (LinearMap.rTensor (Fin (k + 1) → K) (ρQ g) (π₀ (ρ g⁻¹ v)))
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
        map_mul, Module.End.mul_eq_comp, LinearMap.rTensor_comp]
      rfl
    have hπ_ι : ∀ z, π (ι z) = z := fun z ↦ by
      simp only [π, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
      have hterm : ∀ g : G,
          LinearMap.rTensor (Fin (k + 1) → K) (ρQ g) (π₀ (ρ g⁻¹ (ι z))) = z := fun g ↦ by
        rw [hι_G, hπ₀_ι, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
          ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id,
          LinearMap.rTensor_id, LinearMap.id_apply]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
        inv_mul_cancel₀ hG, one_smul]
    -- Restrict `D` and `ρ` to `V' = ker π`, where `D^k = 0`.
    let V' := LinearMap.ker π
    have hD_V' : ∀ v ∈ V', D v ∈ V' := fun v hv ↦ by
      rw [LinearMap.mem_ker] at hv ⊢; rw [hπ_D, hv, map_zero]
    have hρ_V' : ∀ (g : G) (v : V), v ∈ V' → ρ g v ∈ V' := fun g v hv ↦ by
      rw [LinearMap.mem_ker] at hv ⊢; rw [hπ_G, hv, map_zero]
    let D' : Module.End K V' := LinearMap.restrict D hD_V'
    have hD'_pow : ∀ (m : ℕ) (v : V'), ((D' ^ m) v : V) = (D ^ m) v.1 := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change D ((D' ^ m) v).1 = D ((D ^ m) v.1); rw [ihm]
    have hD'_k : D' ^ k = 0 := by
      apply LinearMap.ext; intro v
      apply Subtype.ext
      rw [hD'_pow, LinearMap.zero_apply, Submodule.coe_zero]
      -- `D^k v = D^k (s (mkQ v)) = ι(mkQ v ⊗ₜ e_0)`, and `π(D^k v) = (id ⊗ shift)^k (π v) = 0`.
      have hdiff : v.1 - s (Kk.mkQ v.1) ∈ Kk := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change Kk.mkQ (v.1 - s (Kk.mkQ v.1)) = 0
        rw [map_sub, hs_sec, sub_self]
      have hDkv : (D ^ k) v.1 = ι (Kk.mkQ v.1 ⊗ₜ Pi.single (M := fun _ : Fin (k + 1) ↦ K) 0 1) := by
        rw [hι_single, Fin.val_zero, Nat.sub_zero]
        have h0 : (D ^ k) (v.1 - s (Kk.mkQ v.1)) = 0 := LinearMap.mem_ker.mp hdiff
        rw [map_sub, sub_eq_zero] at h0; exact h0
      have hπ_pow : ∀ m u, π ((D ^ m) u) =
          ((LinearMap.lTensor Q (shift K (k + 1))) ^ m) (π u) := fun m ↦ by
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro u; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
            hπ_D, ihm]
      have h0 : Kk.mkQ v.1 ⊗ₜ Pi.single (M := fun _ : Fin (k + 1) ↦ K) 0 1 = (0 : Q ⊗[K] _) := by
        rw [← hπ_ι (Kk.mkQ v.1 ⊗ₜ Pi.single 0 1), ← hDkv, hπ_pow, LinearMap.mem_ker.mp v.2,
          map_zero]
      have hq0 : Kk.mkQ v.1 = 0 := by
        have h' := congrArg eval0 h0
        simp only [eval0, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.single_eq_same, one_smul, map_zero] at h'
        exact h'
      rw [hDkv, hq0, TensorProduct.zero_tmul, map_zero]
    let ρ' : G →* Module.End K V' :=
      { toFun := fun g ↦ LinearMap.restrict (ρ g) (hρ_V' g)
        map_one' := by
          apply LinearMap.ext; intro v; apply Subtype.ext; change ρ 1 v.1 = v.1
          rw [map_one]; rfl
        map_mul' := fun g h ↦ by
          apply LinearMap.ext; intro v; apply Subtype.ext
          change ρ (g * h) v.1 = ρ g (ρ h v.1); rw [map_mul]; rfl }
    have hρ'D' : ∀ g, Commute (ρ' g) D' := fun g ↦ by
      apply LinearMap.ext; intro v; apply Subtype.ext
      change ρ g (D v.1) = D (ρ g v.1)
      exact LinearMap.congr_fun (hρD g).eq v.1
    obtain ⟨dimW', ρW', φ', hφ'D, hφ'G⟩ := ih D' hD'_k ρ' hρ'D'
    -- Convert `Q` to `Fin (finrank K Q) → K` via `bQ.equivFun`, and combine with `φ'`.
    let eQ : Q ≃ₗ[K] (Fin (finrank K Q) → K) := bQ.equivFun
    let ρQ_coord : G →* Module.End K (Fin (finrank K Q) → K) :=
      { toFun := fun g ↦ eQ.conj (ρQ g)
        map_one' := by
          apply LinearMap.ext; intro w; simp [LinearEquiv.conj_apply]
        map_mul' := fun g h ↦ by
          apply LinearMap.ext; intro w; simp [LinearEquiv.conj_apply] }
    let dimW : Fin (k + 1) → ℕ := Fin.snoc dimW' (finrank K Q)
    have hdim_cast : ∀ r : Fin k, dimW r.castSucc = dimW' r := fun r ↦ Fin.snoc_castSucc _ _ r
    have hdim_last : dimW (Fin.last k) = finrank K Q := Fin.snoc_last _ _
    let eDimCast : ∀ r : Fin k, (Fin (dimW' r) → K) ≃ₗ[K] (Fin (dimW r.castSucc) → K) := fun r ↦
      LinearEquiv.funCongrLeft K K (finCongr (hdim_cast r))
    let eDimLast : (Fin (finrank K Q) → K) ≃ₗ[K] (Fin (dimW (Fin.last k)) → K) :=
      LinearEquiv.funCongrLeft K K (finCongr hdim_last)
    let ρW : ∀ r : Fin (k + 1), G →* Module.End K (Fin (dimW r) → K) :=
      Fin.lastCases
        { toFun := fun g ↦ eDimLast.conj (ρQ_coord g)
          map_one' := by apply LinearMap.ext; intro w; simp [LinearEquiv.conj_apply]
          map_mul' := fun g h ↦ by apply LinearMap.ext; intro w; simp [LinearEquiv.conj_apply] }
        (fun r ↦
          { toFun := fun g ↦ (eDimCast r).conj (ρW' r g)
            map_one' := by apply LinearMap.ext; intro w; simp [LinearEquiv.conj_apply]
            map_mul' := fun g h ↦ by
              apply LinearMap.ext; intro w; simp [LinearEquiv.conj_apply] })
    -- Combine `V ≃ (Q ⊗ (Fin (k + 1) → K)) × V'` with `eQ` and `φ'`.
    have hsub_mem : ∀ v : V, v - ι (π v) ∈ V' := fun v ↦ by
      rw [LinearMap.mem_ker, map_sub, hπ_ι, sub_self]
    let eSplit : V ≃ₗ[K] ((Q ⊗[K] (Fin (k + 1) → K)) × V') :=
      { toFun := fun v ↦ (π v, ⟨v - ι (π v), hsub_mem v⟩)
        invFun := fun p ↦ ι p.1 + p.2.1
        map_add' := fun u v ↦ Prod.ext (map_add π u v) (Subtype.ext (by simp [map_add]; abel))
        map_smul' := fun a v ↦
          Prod.ext (map_smul π a v) (Subtype.ext (by simp [map_smul, smul_sub]))
        left_inv := fun v ↦ by simp
        right_inv := fun ⟨z, ⟨w, hw⟩⟩ ↦ Prod.ext
          (by change π (ι z + w) = z; rw [map_add, hπ_ι, LinearMap.mem_ker.mp hw, add_zero])
          (Subtype.ext (by
            change (ι z + w) - ι (π (ι z + w)) = w
            rw [map_add, hπ_ι, LinearMap.mem_ker.mp hw, add_zero]; abel)) }
    let eTop : (Q ⊗[K] (Fin (k + 1) → K)) ≃ₗ[K]
        ((Fin (dimW (Fin.last k)) → K) ⊗[K] (Fin ((Fin.last k).1 + 1) → K)) :=
      TensorProduct.congr (eQ.trans eDimLast) (LinearEquiv.refl K _)
    let eLow : V' ≃ₗ[K] ∀ r : Fin k,
        (Fin (dimW r.castSucc) → K) ⊗[K] (Fin (r.castSucc.1 + 1) → K) :=
      φ'.trans (LinearEquiv.piCongrRight fun r ↦
        TensorProduct.congr (eDimCast r) (LinearEquiv.refl K _))
    let eJoin :
        (((Fin (dimW (Fin.last k)) → K) ⊗[K] (Fin ((Fin.last k).1 + 1) → K)) ×
          (∀ r : Fin k, (Fin (dimW r.castSucc) → K) ⊗[K] (Fin (r.castSucc.1 + 1) → K))) ≃ₗ[K]
        (∀ r : Fin (k + 1), (Fin (dimW r) → K) ⊗[K] (Fin (r.1 + 1) → K)) :=
      { toFun := fun p r ↦ Fin.lastCases p.1 (fun r' ↦ p.2 r') r
        invFun := fun w ↦ (w (Fin.last k), fun r' ↦ w r'.castSucc)
        map_add' := fun _ _ ↦ funext fun r ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) r
        map_smul' := fun _ _ ↦ funext fun r ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) r
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun r' ↦ by simp)
        right_inv := fun w ↦ funext fun r ↦ Fin.lastCases (by simp) (fun r' ↦ by simp) r }
    let φ : V ≃ₗ[K] ∀ r : Fin (k + 1), (Fin (dimW r) → K) ⊗[K] (Fin (r.1 + 1) → K) :=
      eSplit.trans ((LinearEquiv.prodCongr eTop eLow).trans eJoin)
    refine ⟨dimW, ρW, φ, fun v ↦ ?_, fun g v ↦ ?_⟩
    · funext r
      dsimp only [LinearMap.piMap]
      rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      refine Fin.lastCases ?_ ?_ r
      · simp only [φ, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, eJoin,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.lastCases_last, eSplit]
        rw [hπ_D]
        induction π v using TensorProduct.inductionOn with
        | tmul q f => simp [eTop]
        | add u w hu hw => simp [map_add, hu, hw]
      · intro r'
        have hsubD : (eSplit (D v)).2 = D' (eSplit v).2 := Subtype.ext (by
          change D v - ι (π (D v)) = D (v - ι (π v))
          rw [map_sub, hπ_D, hι_D])
        simp only [φ, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, eJoin,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.lastCases_castSucc, eLow,
          LinearEquiv.piCongrRight_apply, hsubD, hφ'D]
        change TensorProduct.congr (eDimCast r') (LinearEquiv.refl K _)
            (LinearMap.lTensor (Fin (dimW' r') → K) (shift K (r'.1 + 1)) (φ' (eSplit v).2 r')) = _
        induction φ' (eSplit v).2 r' using TensorProduct.inductionOn with
        | tmul q f => simp
        | add u w hu hw => simp [map_add, hu, hw]
    · funext r
      dsimp only [LinearMap.piMap]
      rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      refine Fin.lastCases ?_ ?_ r
      · simp only [φ, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, eJoin,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.lastCases_last, eSplit]
        rw [hπ_G]
        induction π v using TensorProduct.inductionOn with
        | tmul q f =>
          simp [eTop, ρW, ρQ_coord, LinearEquiv.conj_apply]
        | add u w hu hw => simp [map_add, hu, hw]
      · intro r'
        have hsubG : (eSplit (ρ g v)).2 = ρ' g (eSplit v).2 := Subtype.ext (by
          change ρ g v - ι (π (ρ g v)) = ρ g (v - ι (π v))
          rw [map_sub, hπ_G, hι_G])
        simp only [φ, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, eJoin,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.lastCases_castSucc, eLow,
          LinearEquiv.piCongrRight_apply, hsubG, hφ'G]
        change TensorProduct.congr (eDimCast r') (LinearEquiv.refl K _)
            (LinearMap.rTensor (Fin (r'.1 + 1) → K) (ρW' r' g) (φ' (eSplit v).2 r')) = _
        induction φ' (eSplit v).2 r' using TensorProduct.inductionOn with
        | tmul q f =>
          simp [ρW, LinearEquiv.conj_apply]
        | add u w hu hw => simp [map_add, hu, hw]

/-- Helper: `tensorPowOp a 1 = 1`. -/
private lemma tensorPowOp_one (a : ℕ) {I : Type*} [Fintype I] [DecidableEq I] :
    tensorPowOp (K := K) a (1 : Module.End K (I → K)) = 1 := by
  apply LinearMap.ext; intro v; funext α
  simp only [tensorPowOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hne
    have hex : ∃ j : Fin a, β j ≠ α j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    have h0 : (∏ i : Fin a, Pi.single (M := fun _ : I ↦ K) (β i) (1 : K) (α i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne (Ne.symm hj) 1)
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `sdimSP` of `(lTensor U (shift K m), rTensor (Fin m → K) x)` equals
`sdimNat p m * sdim p x` for every `1 ≤ m ≤ p`. -/
private lemma sdimSP_lTensor_shift_rTensor {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (p : ℕ) [Fact p.Prime] {m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p)
    (x : Module.End K U)
    (hcomm : Commute (LinearMap.lTensor U (shift K m)) (LinearMap.rTensor (Fin m → K) x)) :
    sdimSP p (LinearMap.lTensor U (shift K m)) (LinearMap.rTensor (Fin m → K) x) hcomm =
      sdimNat p m * sdim p x := by
  have hp : p.Prime := Fact.out
  by_cases hmeq : m = p
  · subst hmeq
    have hsp : sdimNat m m = 0 := by simp [sdimNat]
    rw [hsp, zero_mul, sdimSP]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hc' := Finset.mem_Icc.mp hc
    have hsub := bottomLayerTensorShift_subsingleton_of_ne (K := K) U hp.pos
      (show c ≠ m by omega)
    have hfin : finrank K (BottomLayer (LinearMap.lTensor U (shift K m)) c) = 0 :=
      Module.finrank_zero_of_subsingleton
    simp [sdim, hfin]
  · have hmlt : m ≤ p - 1 := by omega
    rw [sdimSP, Finset.sum_eq_single m]
    · congr 1
      let e := bottomLayerTensorShiftEquiv (K := K) U hm1
      have hconj : ∀ z, e.symm (bottomLayerMap (LinearMap.lTensor U (shift K m))
          (LinearMap.rTensor (Fin m → K) x) hcomm m z) = x (e.symm z) := fun z ↦ by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply,
          ← bottomLayerTensorShiftEquiv_naturality (K := K) U U hm1 x,
          LinearEquiv.apply_symm_apply]
        rfl
      exact OddPBarrier.sdim_conj p _ _ e.symm hconj
    · intro c hc hne
      have hsub := bottomLayerTensorShift_subsingleton_of_ne (K := K) U hm1 hne
      have hfin : finrank K (BottomLayer (LinearMap.lTensor U (shift K m)) c) = 0 :=
        Module.finrank_zero_of_subsingleton
      simp [sdim, hfin]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hm1, hmlt⟩) h

/-- Helper: `sdim p (LinearMap.rTensor (Fin m → K) x) = (m : ZMod p) * sdim p x`. -/
private lemma sdim_rTensor_fin {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (p : ℕ) (m : ℕ) {x : Module.End K U} (hx : IsUnipotent x) :
    sdim p (LinearMap.rTensor (Fin m → K) x) = (m : ZMod p) * sdim p x := by
  let e : (U ⊗[K] (Fin m → K)) ≃ₗ[K] (Fin m → U) := TensorProduct.piScalarRight K K U (Fin m)
  have hconj : ∀ z, e (LinearMap.rTensor (Fin m → K) x z) =
      LinearMap.piMap (fun _ : Fin m ↦ x) (e z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u f =>
      funext i
      simp [e, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_smul]
    | add a b ha hb => simp [map_add, ha, hb]
  rw [OddPBarrier.sdim_conj p _ _ e hconj, sdim_piMap p _ (fun _ ↦ hx)]
  simp

/-- Helper: for an idempotent `Q : End K U`, `range (rTensor V Q) ≃ₗ[K] (range Q) ⊗[K] V`,
equivariantly for both `lTensor U g` and `rTensor V f` (`f` commuting with `Q`). -/
private lemma range_rTensor_idem_equiv {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] {Q : Module.End K U} (hQ : Q * Q = Q) :
    ∃ e : LinearMap.range (LinearMap.rTensor V Q) ≃ₗ[K] ((LinearMap.range Q) ⊗[K] V),
      (∀ (g : Module.End K V) (hinv : ∀ z ∈ LinearMap.range (LinearMap.rTensor V Q),
          LinearMap.lTensor U g z ∈ LinearMap.range (LinearMap.rTensor V Q)) (z),
        e (LinearMap.restrict (LinearMap.lTensor U g) hinv z) =
          LinearMap.lTensor (LinearMap.range Q) g (e z)) ∧
      (∀ (f : Module.End K U) (_hfQ : Commute Q f)
          (hinv : ∀ z ∈ LinearMap.range (LinearMap.rTensor V Q),
            LinearMap.rTensor V f z ∈ LinearMap.range (LinearMap.rTensor V Q))
          (hinvQ : ∀ u ∈ LinearMap.range Q, f u ∈ LinearMap.range Q) (z),
        e (LinearMap.restrict (LinearMap.rTensor V f) hinv z) =
          LinearMap.rTensor V (LinearMap.restrict f hinvQ) (e z)) := by
  let toF : LinearMap.range (LinearMap.rTensor V Q) →ₗ[K] ((LinearMap.range Q) ⊗[K] V) :=
    (LinearMap.rTensor V Q.rangeRestrict).comp (LinearMap.range (LinearMap.rTensor V Q)).subtype
  let invF : ((LinearMap.range Q) ⊗[K] V) →ₗ[K] LinearMap.range (LinearMap.rTensor V Q) :=
    TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun v ↦ ⟨u.1 ⊗ₜ v, by
              obtain ⟨w, hw⟩ := u.2
              exact ⟨w ⊗ₜ v, by simp [hw]⟩⟩
            map_add' := fun v₁ v₂ ↦ Subtype.ext (TensorProduct.tmul_add u.1 v₁ v₂)
            map_smul' := fun a v ↦ Subtype.ext (TensorProduct.tmul_smul a u.1 v) }
        map_add' := fun u₁ u₂ ↦
          LinearMap.ext fun v ↦ Subtype.ext (TensorProduct.add_tmul u₁.1 u₂.1 v)
        map_smul' := fun a u ↦
          LinearMap.ext fun v ↦ Subtype.ext (TensorProduct.smul_tmul' a u.1 v) }
  have hQ_fix : ∀ u : LinearMap.range Q, Q.rangeRestrict u.1 = u := fun ⟨u, ⟨w, hw⟩⟩ ↦
    Subtype.ext (by
      change Q u = u
      rw [← hw]
      exact LinearMap.congr_fun hQ w)
  have hlr : ∀ z, toF (invF z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [toF, invF, LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk, Submodule.coe_subtype, LinearMap.rTensor_tmul, hQ_fix]
    | add a b ha hb => simp [map_add, ha, hb]
  have hrl : ∀ z, invF (toF z) = z := by
    rintro ⟨z, ⟨w, rfl⟩⟩
    apply Subtype.ext
    change (invF (LinearMap.rTensor V Q.rangeRestrict (LinearMap.rTensor V Q w))).1 =
      LinearMap.rTensor V Q w
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul, invF, TensorProduct.lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk]
      change Q (Q u) ⊗ₜ v = Q u ⊗ₜ v
      rw [← Module.End.mul_apply, hQ]
    | add a b ha hb => simp [map_add, ha, hb]
  let e : LinearMap.range (LinearMap.rTensor V Q) ≃ₗ[K] ((LinearMap.range Q) ⊗[K] V) :=
    { toLinearMap := toF
      invFun := invF
      left_inv := hrl
      right_inv := hlr }
  refine ⟨e, fun g hinv z ↦ ?_, fun f hfQ hinv hinvQ z ↦ ?_⟩
  · rcases z with ⟨z, ⟨w, rfl⟩⟩
    change LinearMap.rTensor V Q.rangeRestrict (LinearMap.lTensor U g (LinearMap.rTensor V Q w)) =
      LinearMap.lTensor (LinearMap.range Q) g (LinearMap.rTensor V Q.rangeRestrict
        (LinearMap.rTensor V Q w))
    induction w using TensorProduct.inductionOn with
    | tmul u v => simp
    | add a b ha hb => simp [map_add, ha, hb]
  · rcases z with ⟨z, ⟨w, rfl⟩⟩
    change LinearMap.rTensor V Q.rangeRestrict (LinearMap.rTensor V f (LinearMap.rTensor V Q w)) =
      LinearMap.rTensor V (LinearMap.restrict f hinvQ) (LinearMap.rTensor V Q.rangeRestrict
        (LinearMap.rTensor V Q w))
    induction w using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul]
      congr 1; apply Subtype.ext
      change Q (f (Q u)) = f (Q (Q u))
      exact LinearMap.congr_fun hfQ.eq (Q u)
    | add a b ha hb => simp [map_add, ha, hb]

/-- Helper: distributing `A ⊗ (∀ r, W r ⊗ V r)` to `∀ r, (A ⊗ W r) ⊗ V r` over a finite index. -/
private noncomputable def tensorPiAssocEquiv {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module K A]
    (W V : ι → Type*) [∀ r, AddCommGroup (W r)] [∀ r, Module K (W r)]
    [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)] :
    (A ⊗[K] ∀ r : ι, W r ⊗[K] V r) ≃ₗ[K] (∀ r : ι, (A ⊗[K] W r) ⊗[K] V r) :=
  { toFun := fun z r ↦
      (TensorProduct.assoc K A (W r) (V r)).symm (LinearMap.lTensor A (LinearMap.proj r) z)
    invFun := fun g ↦ ∑ r : ι,
      LinearMap.lTensor A (LinearMap.single K (fun s ↦ W s ⊗[K] V s) r)
        (TensorProduct.assoc K A (W r) (V r) (g r))
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp [map_add]
    map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [map_smul]
    left_inv := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a f =>
        simp only [LinearMap.lTensor_tmul, LinearMap.proj_apply]
        have hterm : ∀ r : ι,
            LinearMap.lTensor A (LinearMap.single K (fun s ↦ W s ⊗[K] V s) r)
              (TensorProduct.assoc K A (W r) (V r)
                ((TensorProduct.assoc K A (W r) (V r)).symm (a ⊗ₜ f r))) =
              a ⊗ₜ Pi.single r (f r) := fun r ↦ by
          rw [LinearEquiv.apply_symm_apply]; simp
        simp_rw [hterm, ← TensorProduct.tmul_sum]
        congr 1; funext r
        rw [Finset.sum_apply, Finset.sum_eq_single r]
        · simp
        · intro s _ hs; simp [Pi.single_eq_of_ne (Ne.symm hs)]
        · intro h; exact absurd (Finset.mem_univ _) h
      | add u w hu hw => simp only [map_add, Finset.sum_add_distrib, hu, hw]
    right_inv := fun g ↦ funext fun r ↦ by
      simp only [map_sum]
      rw [Finset.sum_eq_single r]
      · have h1 : LinearMap.lTensor A (LinearMap.proj r)
            (LinearMap.lTensor A (LinearMap.single K (fun s ↦ W s ⊗[K] V s) r)
              (TensorProduct.assoc K A (W r) (V r) (g r))) =
            TensorProduct.assoc K A (W r) (V r) (g r) := by
          rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
          have hps : (LinearMap.proj r).comp
              (LinearMap.single K (fun s ↦ W s ⊗[K] V s) r) = LinearMap.id := by
            apply LinearMap.ext; intro u; simp
          rw [hps, LinearMap.lTensor_id, LinearMap.id_apply]
        rw [h1, LinearEquiv.symm_apply_apply]
      · intro s _ hs
        have h0 : LinearMap.lTensor A (LinearMap.proj r)
            (LinearMap.lTensor A (LinearMap.single K (fun t ↦ W t ⊗[K] V t) s)
              (TensorProduct.assoc K A (W s) (V s) (g s))) = 0 := by
          rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
          have hps : (LinearMap.proj r).comp
              (LinearMap.single K (fun t ↦ W t ⊗[K] V t) s) = 0 := by
            apply LinearMap.ext; intro u; simp [Pi.single_eq_of_ne (Ne.symm hs)]
          rw [hps, LinearMap.lTensor_zero, LinearMap.zero_apply]
        rw [h0, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h }

/-- Helper: `tensorPiAssocEquiv` on `a ⊗ₜ f` at coordinate `r` is `assoc.symm (a ⊗ₜ f r)`. -/
private lemma tensorPiAssocEquiv_tmul {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module K A]
    (W V : ι → Type*) [∀ r, AddCommGroup (W r)] [∀ r, Module K (W r)]
    [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)]
    (a : A) (f : ∀ r : ι, W r ⊗[K] V r) (r : ι) :
    tensorPiAssocEquiv (K := K) W V (a ⊗ₜ f) r =
      (TensorProduct.assoc K A (W r) (V r)).symm (a ⊗ₜ f r) := by
  simp [tensorPiAssocEquiv]

/-- Helper: `sdimLambdaPoly` is invariant under conjugation by a linear equivalence. -/
private lemma sdimLambdaPoly_conj {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [FiniteDimensional K M₁] [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (p : ℕ) (f₁ : Module.End K M₁) (f₂ : Module.End K M₂)
    (e : M₁ ≃ₗ[K] M₂) (he : ∀ v, e (f₁ v) = f₂ (e v)) :
    sdimLambdaPoly p f₁ = sdimLambdaPoly p f₂ := by
  ext n
  rw [coeff_sdimLambdaPoly, coeff_sdimLambdaPoly]
  refine OddPBarrier.sdim_conj p _ _ (extMapLinearEquiv n e) fun z ↦ ?_
  have hlin : (extMapLinearEquiv n e).toLinearMap.comp (extMap n f₁) =
      (extMap n f₂).comp (extMapLinearEquiv n e).toLinearMap := by
    apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun g ↦ ?_
    change exteriorPower.map n e.toLinearMap (exteriorPower.map n f₁ (exteriorPower.ιMulti K n g)) =
      exteriorPower.map n f₂ (exteriorPower.map n e.toLinearMap (exteriorPower.ιMulti K n g))
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
    congr 1; funext i; exact he (g i)
  exact LinearMap.congr_fun hlin z

/-- Helper: `LinearMap.rTensor V f` is unipotent whenever `f` is unipotent. -/
private lemma isUnipotent_rTensor {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] {f : Module.End K U} (hf : IsUnipotent f) :
    IsUnipotent (LinearMap.rTensor V f) := by
  have h1 : LinearMap.rTensor V f = TensorProduct.map f (1 : Module.End K V) := rfl
  rw [h1]
  exact OddPBarrier.IsUnipotent.tensorMap hf ⟨1, by simp⟩

/-- Helper 1 for `commutingCCPoly_coeff_lt_prime`: ambient equivalence on
`((Fin j → Fin d × Fin c) → K)` intertwining `altProj j`, `D`, and `x0`. -/
private lemma commutingCC_ambient_equiv (p d c j : ℕ) [Fact p.Prime]
    (x0 : Module.End K (Fin d → K)) (hj_fac : (Nat.factorial j : K) ≠ 0)
    (dimW : Fin p → ℕ)
    (ρW : ∀ r : Fin p, Equiv.Perm (Fin j) →* Module.End K (Fin (dimW r) → K))
    (φ : ((Fin j → Fin c) → K) ≃ₗ[K]
      ∀ r : Fin p, (Fin (dimW r) → K) ⊗[K] (Fin (r.1 + 1) → K))
    (hφD : ∀ v, φ ((tensorPowOp j (jordanBlock K c) - 1) v) =
      LinearMap.piMap
        (fun r : Fin p ↦ LinearMap.lTensor (Fin (dimW r) → K) (shift K (r.1 + 1))) (φ v))
    (hφG : ∀ (σ : Equiv.Perm (Fin j)) v, φ (permAct σ v) =
      LinearMap.piMap (fun r : Fin p ↦ LinearMap.rTensor (Fin (r.1 + 1) → K) (ρW r σ)) (φ v)) :
    let Q : ∀ r : Fin p, Module.End K (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)) := fun r ↦
      (Nat.factorial j : K)⁻¹ •
        ∑ σ : Equiv.Perm (Fin j),
          (Equiv.Perm.sign σ : K) • TensorProduct.map (permAct (K := K) (I := Fin d) σ) (ρW r σ)
    let X0 : ∀ r : Fin p, Module.End K (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)) := fun r ↦
      LinearMap.rTensor (Fin (dimW r) → K) (tensorPowOp j x0)
    (∀ r : Fin p, Q r * Q r = Q r) ∧
    ∃ eAmb : ((Fin j → Fin d × Fin c) → K) ≃ₗ[K]
      (∀ r : Fin p, (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)) ⊗[K] (Fin (r.1 + 1) → K)),
      (∀ w, eAmb (altProj j w) =
        LinearMap.piMap (fun r : Fin p ↦ LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)) (eAmb w)) ∧
      (∀ w, eAmb ((tensorPowOp j (prodFunOp 1 (jordanBlock K c)) - 1) w) =
        LinearMap.piMap (fun r : Fin p ↦
          LinearMap.lTensor (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)) (shift K (r.1 + 1)))
          (eAmb w)) ∧
      (∀ w, eAmb (tensorPowOp j (prodFunOp x0 1) w) =
        LinearMap.piMap (fun r : Fin p ↦ LinearMap.rTensor (Fin (r.1 + 1) → K) (X0 r))
          (eAmb w)) := by
  intro Q X0
  have hQ_perm : ∀ (r : Fin p) (τ : Equiv.Perm (Fin j)),
      TensorProduct.map (permAct (K := K) (I := Fin d) τ) (ρW r τ) * Q r =
        (Equiv.Perm.sign τ : K) • Q r := fun r τ ↦ by
    apply TensorProduct.ext'; intro a w
    simp only [Module.End.mul_apply, Q, LinearMap.smul_apply, LinearMap.sum_apply,
      TensorProduct.map_tmul, map_smul, map_sum]
    rw [smul_comm]
    congr 1
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (Equiv.Perm.sign (τ⁻¹ * σ) : K) •
        (permAct τ (permAct (τ⁻¹ * σ) a) ⊗ₜ ρW r τ (ρW r (τ⁻¹ * σ) w)) =
      (Equiv.Perm.sign τ : K) • ((Equiv.Perm.sign σ : K) • (permAct σ a ⊗ₜ ρW r σ w))
    have hperm : permAct (K := K) (I := Fin d) τ (permAct (τ⁻¹ * σ) a) = permAct σ a := by
      funext α
      dsimp only [permAct, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; funext i; simp [Function.comp_apply]
    have hρ : ρW r τ (ρW r (τ⁻¹ * σ) w) = ρW r σ w := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    have hsgn : (Equiv.Perm.sign (τ⁻¹ * σ) : K) =
        (Equiv.Perm.sign τ : K) * (Equiv.Perm.sign σ : K) := by
      rw [map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]
    rw [hperm, hρ, hsgn, smul_smul]
  have hQ_idem : ∀ r : Fin p, Q r * Q r = Q r := fun r ↦ by
    have h1 : Q r * Q r = (Nat.factorial j : K)⁻¹ • ∑ σ : Equiv.Perm (Fin j),
        (Equiv.Perm.sign σ : K) •
          (TensorProduct.map (permAct (K := K) (I := Fin d) σ) (ρW r σ) * Q r) := by
      conv_lhs => arg 1; dsimp only [Q]
      rw [smul_mul_assoc, Finset.sum_mul]; simp_rw [smul_mul_assoc]
    rw [h1]
    have hterm : ∀ σ : Equiv.Perm (Fin j),
        (Equiv.Perm.sign σ : K) •
          (TensorProduct.map (permAct (K := K) (I := Fin d) σ) (ρW r σ) * Q r) = Q r := fun σ ↦ by
      rw [hQ_perm, smul_smul]
      have hsq : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsq, one_smul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hj_fac, one_smul]
  obtain ⟨eSp, heSp_op, heSp_perm⟩ :=
    tensorPowOp_prodFunOp_split_forall (K := K) j (I₁ := Fin d) (I₂ := Fin c)
  let eDist := tensorPiAssocEquiv (K := K) (A := (Fin j → Fin d) → K)
    (fun r : Fin p ↦ Fin (dimW r) → K) (fun r : Fin p ↦ Fin (r.1 + 1) → K)
  let eAmb : ((Fin j → Fin d × Fin c) → K) ≃ₗ[K]
      (∀ r : Fin p, (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)) ⊗[K] (Fin (r.1 + 1) → K)) :=
    eSp.trans ((TensorProduct.congr (LinearEquiv.refl K _) φ).trans eDist)
  refine ⟨hQ_idem, eAmb, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · dsimp only [altProj, eAmb]
    simp only [LinearEquiv.trans_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum]
    funext r
    dsimp only [LinearMap.piMap]
    rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.smul_apply,
      Finset.sum_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin j),
        eDist (TensorProduct.congr (LinearEquiv.refl K _) φ (eSp (permAct σ w))) r =
          LinearMap.rTensor (Fin (r.1 + 1) → K)
            (TensorProduct.map (permAct (K := K) (I := Fin d) σ) (ρW r σ))
            (eDist (TensorProduct.congr (LinearEquiv.refl K _) φ (eSp w)) r) := fun σ ↦ by
      rw [heSp_perm]
      have hlin : ((LinearMap.proj r).comp (eDist.toLinearMap.comp
          ((TensorProduct.congr (LinearEquiv.refl K _) φ).toLinearMap.comp
            (TensorProduct.map (permAct (K := K) (I := Fin d) σ) (permAct σ))))) =
          ((LinearMap.rTensor (Fin (r.1 + 1) → K)
              (TensorProduct.map (permAct (K := K) (I := Fin d) σ) (ρW r σ))).comp
            ((LinearMap.proj r).comp (eDist.toLinearMap.comp
              (TensorProduct.congr (LinearEquiv.refl K _) φ).toLinearMap))) := by
        apply TensorProduct.ext'; intro a u
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
          TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          eDist, tensorPiAssocEquiv_tmul]
        rw [hφG]
        have hpi : (LinearMap.piMap
            (fun s : Fin p ↦ LinearMap.rTensor (Fin (s.1 + 1) → K) (ρW s σ)) (φ u)) r =
            LinearMap.rTensor (Fin (r.1 + 1) → K) (ρW r σ) (φ u r) := rfl
        rw [hpi]
        induction φ u r using TensorProduct.inductionOn with
        | tmul y f => rfl
        | add v₁ v₂ hv₁ hv₂ =>
          rw [LinearMap.map_add, TensorProduct.tmul_add, LinearEquiv.map_add,
            TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hv₁, hv₂]
      exact LinearMap.congr_fun hlin (eSp w)
    simp_rw [Pi.smul_apply, hterm]
    have hrsum : ∀ (s : Finset (Equiv.Perm (Fin j)))
        (f : Equiv.Perm (Fin j) → Module.End K (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)))
        (z : (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)) ⊗[K] (Fin (r.1 + 1) → K)),
        LinearMap.rTensor (Fin (r.1 + 1) → K) (∑ σ ∈ s, f σ) z =
          ∑ σ ∈ s, LinearMap.rTensor (Fin (r.1 + 1) → K) (f σ) z := fun s f z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x y => simp [LinearMap.sum_apply, TensorProduct.sum_tmul]
      | add a b ha hb =>
        rw [LinearMap.map_add, ha, hb, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (LinearMap.map_add _ _ _).symm
    dsimp only [Q]
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, hrsum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply]
  · dsimp only [eAmb]
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    simp only [LinearEquiv.trans_apply, heSp_op, tensorPowOp_one]
    funext r
    dsimp only [LinearMap.piMap]
    rw [Pi.sub_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have hlin : ((LinearMap.proj r).comp (eDist.toLinearMap.comp
          ((TensorProduct.congr (LinearEquiv.refl K _) φ).toLinearMap.comp
            (TensorProduct.map (1 : Module.End K ((Fin j → Fin d) → K))
              (tensorPowOp j (jordanBlock K c)))))) -
        ((LinearMap.proj r).comp (eDist.toLinearMap.comp
          (TensorProduct.congr (LinearEquiv.refl K _) φ).toLinearMap)) =
        (LinearMap.lTensor (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K))
            (shift K (r.1 + 1))).comp
          ((LinearMap.proj r).comp (eDist.toLinearMap.comp
            (TensorProduct.congr (LinearEquiv.refl K _) φ).toLinearMap)) := by
      apply TensorProduct.ext'; intro a u
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.proj_apply, TensorProduct.map_tmul, Module.End.one_apply,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, eDist, tensorPiAssocEquiv_tmul]
      have hsub_assoc : ∀ x y : ((Fin j → Fin d) → K) ⊗[K]
            ((Fin (dimW r) → K) ⊗[K] (Fin (r.1 + 1) → K)),
          (TensorProduct.assoc K ((Fin j → Fin d) → K) (Fin (dimW r) → K)
              (Fin (r.1 + 1) → K)).symm x -
            (TensorProduct.assoc K ((Fin j → Fin d) → K) (Fin (dimW r) → K)
              (Fin (r.1 + 1) → K)).symm y =
          (TensorProduct.assoc K ((Fin j → Fin d) → K) (Fin (dimW r) → K)
              (Fin (r.1 + 1) → K)).symm (x - y) := fun x y ↦
        (LinearMap.map_sub (TensorProduct.assoc K ((Fin j → Fin d) → K) (Fin (dimW r) → K)
          (Fin (r.1 + 1) → K)).symm.toLinearMap x y).symm
      have hsub_φ : φ (tensorPowOp j (jordanBlock K c) u) - φ u =
          φ ((tensorPowOp j (jordanBlock K c) - 1) u) := (map_sub φ _ _).symm
      rw [hsub_assoc, ← TensorProduct.tmul_sub, ← Pi.sub_apply, hsub_φ, hφD]
      have hpi : (LinearMap.piMap
          (fun s : Fin p ↦ LinearMap.lTensor (Fin (dimW s) → K) (shift K (s.1 + 1))) (φ u)) r =
          LinearMap.lTensor (Fin (dimW r) → K) (shift K (r.1 + 1)) (φ u r) := rfl
      rw [hpi]
      induction φ u r using TensorProduct.inductionOn with
      | tmul y f => rfl
      | add v₁ v₂ hv₁ hv₂ =>
        rw [LinearMap.map_add, TensorProduct.tmul_add, LinearEquiv.map_add,
          TensorProduct.tmul_add, LinearEquiv.map_add, LinearMap.map_add, hv₁, hv₂]
    exact LinearMap.congr_fun hlin (eSp w)
  · dsimp only [eAmb]
    simp only [LinearEquiv.trans_apply, heSp_op, tensorPowOp_one]
    funext r
    dsimp only [LinearMap.piMap]
    rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have hlin : ((LinearMap.proj r).comp (eDist.toLinearMap.comp
          ((TensorProduct.congr (LinearEquiv.refl K _) φ).toLinearMap.comp
            (TensorProduct.map (tensorPowOp j x0) (1 : Module.End K ((Fin j → Fin c) → K)))))) =
        (LinearMap.rTensor (Fin (r.1 + 1) → K) (X0 r)).comp
          ((LinearMap.proj r).comp (eDist.toLinearMap.comp
            (TensorProduct.congr (LinearEquiv.refl K _) φ).toLinearMap)) := by
      apply TensorProduct.ext'; intro a u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
        TensorProduct.map_tmul, Module.End.one_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, eDist, tensorPiAssocEquiv_tmul]
      induction φ u r using TensorProduct.inductionOn with
      | tmul y f => rfl
      | add v₁ v₂ hv₁ hv₂ =>
        rw [TensorProduct.tmul_add, LinearEquiv.map_add, TensorProduct.tmul_add,
          LinearEquiv.map_add, LinearMap.map_add, hv₁, hv₂]
    exact LinearMap.congr_fun hlin (eSp w)

/-- Helper 2 for `commutingCCPoly_coeff_lt_prime`: abstract restriction from an ambient
`altProj`-equivariant decomposition to `⋀^j ((Fin d → K) ⊗ (Fin c → K))`. -/
private lemma commutingCC_lt_prime_restrict (p d c j : ℕ)
    (x0 : Module.End K (Fin d → K)) (hj_fac : (Nat.factorial j : K) ≠ 0)
    (U : Fin p → Type*) [∀ r, AddCommGroup (U r)] [∀ r, Module K (U r)]
    (Q X0 : ∀ r : Fin p, Module.End K (U r))
    (hQ_idem : ∀ r : Fin p, Q r * Q r = Q r)
    (hQX0 : ∀ r : Fin p, Commute (Q r) (X0 r))
    (eAmb : ((Fin j → Fin d × Fin c) → K) ≃ₗ[K]
      (∀ r : Fin p, U r ⊗[K] (Fin (r.1 + 1) → K)))
    (heAmb_P : ∀ w, eAmb (altProj j w) =
      LinearMap.piMap (fun r : Fin p ↦ LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)) (eAmb w))
    (heAmb_D : ∀ w, eAmb ((tensorPowOp j (prodFunOp 1 (jordanBlock K c)) - 1) w) =
      LinearMap.piMap (fun r : Fin p ↦ LinearMap.lTensor (U r) (shift K (r.1 + 1))) (eAmb w))
    (heAmb_x : ∀ w, eAmb (tensorPowOp j (prodFunOp x0 1) w) =
      LinearMap.piMap (fun r : Fin p ↦ LinearMap.rTensor (Fin (r.1 + 1) → K) (X0 r)) (eAmb w)) :
    let Xr : ∀ r : Fin p, Module.End K (LinearMap.range (Q r)) := fun r ↦
      LinearMap.restrict (X0 r) (fun u hu ↦ by
        obtain ⟨w, rfl⟩ := hu; exact ⟨X0 r w, LinearMap.congr_fun (hQX0 r).eq w⟩)
    ∃ eFinal : (⋀[K]^j ((Fin d → K) ⊗[K] (Fin c → K))) ≃ₗ[K]
      (∀ r : Fin p, (LinearMap.range (Q r)) ⊗[K] (Fin (r.1 + 1) → K)),
      (∀ z, eFinal ((extMap j (1 + LinearMap.lTensor (Fin d → K) (shift K c)) - 1) z) =
        LinearMap.piMap
          (fun r : Fin p ↦ LinearMap.lTensor (LinearMap.range (Q r)) (shift K (r.1 + 1)))
          (eFinal z)) ∧
      (∀ z, eFinal (extMap j (LinearMap.rTensor (Fin c → K) x0) z) =
        LinearMap.piMap (fun r : Fin p ↦ LinearMap.rTensor (Fin (r.1 + 1) → K) (Xr r))
          (eFinal z)) := by
  intro Xr
  let P_all : Module.End K (∀ r : Fin p, U r ⊗[K] (Fin (r.1 + 1) → K)) :=
    LinearMap.piMap fun r ↦ LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)
  let eProd := (prodFunEquivTensor K (Fin d) (Fin c)).symm
  obtain ⟨eAlt, heAlt⟩ := extMap_equiv_range_altProj_forall (K := K) (I := Fin d × Fin c) hj_fac
  let eRngP : LinearMap.range (altProj (K := K) (I := Fin d × Fin c) j) ≃ₗ[K]
      LinearMap.range P_all :=
    { toFun := fun y ↦ ⟨eAmb y.1, by
        obtain ⟨w, hw⟩ := y.2; exact ⟨eAmb w, by rw [← heAmb_P, hw]⟩⟩
      invFun := fun y ↦ ⟨eAmb.symm y.1, by
        obtain ⟨w, hw⟩ := y.2
        exact ⟨eAmb.symm w, eAmb.injective (by
          rw [eAmb.apply_symm_apply, heAmb_P, eAmb.apply_symm_apply, hw])⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add eAmb _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eAmb _ _)
      left_inv := fun y ↦ Subtype.ext (eAmb.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (eAmb.apply_symm_apply y.1) }
  let ePiRng : LinearMap.range P_all ≃ₗ[K]
      (∀ r : Fin p, LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r))) :=
    { toFun := fun y r ↦ ⟨y.1 r, by
        obtain ⟨w, hw⟩ := y.2
        refine ⟨w r, ?_⟩
        have hr := congrFun hw r
        dsimp only [P_all, LinearMap.piMap] at hr
        rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply] at hr
        exact hr⟩
      invFun := fun f ↦ ⟨fun r ↦ (f r).1, ⟨fun r ↦ Classical.choose (f r).2, funext fun r ↦ by
        dsimp only [P_all, LinearMap.piMap]
        rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        exact Classical.choose_spec (f r).2⟩⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  have hex_r : ∀ r : Fin p,
      ∃ e : LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)) ≃ₗ[K]
        ((LinearMap.range (Q r)) ⊗[K] (Fin (r.1 + 1) → K)),
      (∀ (g : Module.End K (Fin (r.1 + 1) → K))
          (hinv : ∀ z ∈ LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)),
            LinearMap.lTensor (U r) g z ∈
              LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)))
          (z),
        e (LinearMap.restrict (LinearMap.lTensor (U r) g) hinv z) =
          LinearMap.lTensor (LinearMap.range (Q r)) g (e z)) ∧
      (∀ (f : Module.End K (U r)) (hfQ : Commute (Q r) f)
          (hinv : ∀ z ∈ LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)),
            LinearMap.rTensor (Fin (r.1 + 1) → K) f z ∈
              LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)))
          (hinvQ : ∀ u ∈ LinearMap.range (Q r), f u ∈ LinearMap.range (Q r)) (z),
        e (LinearMap.restrict (LinearMap.rTensor (Fin (r.1 + 1) → K) f) hinv z) =
          LinearMap.rTensor (Fin (r.1 + 1) → K) (LinearMap.restrict f hinvQ) (e z)) := fun r ↦
    range_rTensor_idem_equiv (hQ_idem r)
  choose eR heR_l heR_r using hex_r
  let eFinal : (⋀[K]^j ((Fin d → K) ⊗[K] (Fin c → K))) ≃ₗ[K]
      (∀ r : Fin p, (LinearMap.range (Q r)) ⊗[K] (Fin (r.1 + 1) → K)) :=
    (extMapLinearEquiv j eProd).trans
      (eAlt.trans (eRngP.trans (ePiRng.trans (LinearEquiv.piCongrRight eR))))
  have heProd_1D : ∀ z, eProd ((1 + LinearMap.lTensor (Fin d → K) (shift K c)) z) =
      prodFunOp (1 : Module.End K (Fin d → K)) (jordanBlock K c) (eProd z) := fun z ↦ by
    apply (prodFunEquivTensor K (Fin d) (Fin c)).injective
    rw [LinearEquiv.apply_symm_apply, prodFunEquivTensor_map, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.lTensor_tmul,
        TensorProduct.map_tmul, ← TensorProduct.tmul_add]; rfl
    | add u w hu hw => simp [map_add, hu, hw]
  have heProd_x : ∀ z, eProd (LinearMap.rTensor (Fin c → K) x0 z) =
      prodFunOp x0 (1 : Module.End K (Fin c → K)) (eProd z) := fun z ↦ by
    apply (prodFunEquivTensor K (Fin d) (Fin c)).injective
    rw [LinearEquiv.apply_symm_apply, prodFunEquivTensor_map, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a v => simp
    | add u w hu hw => simp [map_add, hu, hw]
  have heFinal_apply : ∀ u r,
      eFinal u r = eR r (ePiRng (eRngP (eAlt (extMapLinearEquiv j eProd u))) r) := fun _ _ ↦ rfl
  refine ⟨eFinal, fun z ↦ ?_, fun z ↦ ?_⟩
  · have h1 : extMapLinearEquiv j eProd
        (extMap j (1 + LinearMap.lTensor (Fin d → K) (shift K c)) z) =
        extMap j (prodFunOp (1 : Module.End K (Fin d → K)) (jordanBlock K c))
          (extMapLinearEquiv j eProd z) := by
      have hlin : (extMapLinearEquiv j eProd).toLinearMap.comp
          (extMap j (1 + LinearMap.lTensor (Fin d → K) (shift K c))) =
          (extMap j (prodFunOp (1 : Module.End K (Fin d → K)) (jordanBlock K c))).comp
            (extMapLinearEquiv j eProd).toLinearMap := by
        apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f ↦ ?_
        change exteriorPower.map j eProd.toLinearMap
            (exteriorPower.map j _ (exteriorPower.ιMulti K j f)) =
          exteriorPower.map j _
            (exteriorPower.map j eProd.toLinearMap (exteriorPower.ιMulti K j f))
        rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
          exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
        congr 1; funext i; exact heProd_1D (f i)
      exact LinearMap.congr_fun hlin z
    have h2 := heAlt (prodFunOp (1 : Module.End K (Fin d → K)) (jordanBlock K c))
      (extMapLinearEquiv j eProd z)
    funext r
    dsimp only [LinearMap.piMap]
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, Pi.sub_apply,
      LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      heFinal_apply, heFinal_apply, h1, h2, ← map_sub]
    have hinv_l : ∀ u ∈ LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)),
        LinearMap.lTensor (U r) (shift K (r.1 + 1)) u ∈
          LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)) := fun u hu ↦ by
      obtain ⟨w, rfl⟩ := hu
      refine ⟨LinearMap.lTensor (U r) (shift K (r.1 + 1)) w, ?_⟩
      induction w using TensorProduct.inductionOn with
      | tmul a f => simp
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have hsub_eq : ePiRng (eRngP (eAlt (extMap j (prodFunOp (1 : Module.End K (Fin d → K))
            (jordanBlock K c)) (extMapLinearEquiv j eProd z)))) r -
        ePiRng (eRngP (eAlt (extMapLinearEquiv j eProd z))) r =
        LinearMap.restrict (LinearMap.lTensor (U r) (shift K (r.1 + 1))) hinv_l
          (ePiRng (eRngP (eAlt (extMapLinearEquiv j eProd z))) r) := by
      apply Subtype.ext
      rw [h2]
      change eAmb (tensorPowOp j (prodFunOp 1 (jordanBlock K c))
          (eAlt (extMapLinearEquiv j eProd z)).1) r -
          eAmb (eAlt (extMapLinearEquiv j eProd z)).1 r = _
      rw [← Pi.sub_apply, ← map_sub]
      have hD := congrFun (heAmb_D (eAlt (extMapLinearEquiv j eProd z)).1) r
      dsimp only [LinearMap.piMap] at hD
      rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply] at hD
      exact hD
    rw [← h2, hsub_eq, heR_l r (shift K (r.1 + 1)) hinv_l]
  · have h1 : extMapLinearEquiv j eProd (extMap j (LinearMap.rTensor (Fin c → K) x0) z) =
        extMap j (prodFunOp x0 (1 : Module.End K (Fin c → K)))
          (extMapLinearEquiv j eProd z) := by
      have hlin : (extMapLinearEquiv j eProd).toLinearMap.comp
          (extMap j (LinearMap.rTensor (Fin c → K) x0)) =
          (extMap j (prodFunOp x0 (1 : Module.End K (Fin c → K)))).comp
            (extMapLinearEquiv j eProd).toLinearMap := by
        apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f ↦ ?_
        change exteriorPower.map j eProd.toLinearMap
            (exteriorPower.map j _ (exteriorPower.ιMulti K j f)) =
          exteriorPower.map j _
            (exteriorPower.map j eProd.toLinearMap (exteriorPower.ιMulti K j f))
        rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
          exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
        congr 1; funext i; exact heProd_x (f i)
      exact LinearMap.congr_fun hlin z
    have h2 := heAlt (prodFunOp x0 (1 : Module.End K (Fin c → K)))
      (extMapLinearEquiv j eProd z)
    funext r
    dsimp only [LinearMap.piMap]
    rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      heFinal_apply, heFinal_apply, h1, h2]
    have hinv_r : ∀ u ∈ LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)),
        LinearMap.rTensor (Fin (r.1 + 1) → K) (X0 r) u ∈
          LinearMap.range (LinearMap.rTensor (Fin (r.1 + 1) → K) (Q r)) := fun u hu ↦ by
      obtain ⟨w, rfl⟩ := hu
      refine ⟨LinearMap.rTensor (Fin (r.1 + 1) → K) (X0 r) w, ?_⟩
      induction w using TensorProduct.inductionOn with
      | tmul a f =>
        simp only [LinearMap.rTensor_tmul]; congr 1
        exact LinearMap.congr_fun (hQX0 r).eq a
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have hx_eq : ePiRng (eRngP (eAlt (extMap j (prodFunOp x0 (1 : Module.End K (Fin c → K)))
          (extMapLinearEquiv j eProd z)))) r =
        LinearMap.restrict (LinearMap.rTensor (Fin (r.1 + 1) → K) (X0 r)) hinv_r
          (ePiRng (eRngP (eAlt (extMapLinearEquiv j eProd z))) r) := by
      apply Subtype.ext
      rw [h2]
      have hx := congrFun (heAmb_x (eAlt (extMapLinearEquiv j eProd z)).1) r
      dsimp only [LinearMap.piMap] at hx
      rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply] at hx
      exact hx
    rw [← h2, hx_eq, heR_r r (X0 r) (hQX0 r) hinv_r]

/-- **Low-degree `(CC)` (`j < p`)**: for every odd prime `p`, finite-dimensional `M`, unipotent `x`,
`1 ≤ c ≤ p`, and `j < p`, `(commutingCCPoly p x c).coeff j = (ccExpectedPoly p x c).coeff j`. -/
theorem commutingCCPoly_coeff_lt_prime [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {x : Module.End K M} (hx : IsUnipotent x)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) {j : ℕ} (hj : j < p) :
    (commutingCCPoly p x c).coeff j = (ccExpectedPoly p x c).coeff j := by
  classical
  have hp : p.Prime := Fact.out
  have hj_fac : (Nat.factorial j : K) ≠ 0 := natCast_factorial_ne_zero p hj
  -- Reduce to coordinate model `x0 : End K (Fin d → K)` via `Module.finBasis K M`.
  let d := finrank K M
  let b := Module.finBasis K M
  let x0 : Module.End K (Fin d → K) := b.equivFun.conj x
  have hx0 : IsUnipotent x0 :=
    isUnipotent_conj b.equivFun.symm (fun w ↦ by simp [x0, LinearEquiv.conj_apply]) hx
  have hCC_x0 : commutingCCPoly p x c = commutingCCPoly p x0 c := by
    let eM : (M ⊗[K] (Fin c → K)) ≃ₗ[K] ((Fin d → K) ⊗[K] (Fin c → K)) :=
      TensorProduct.congr b.equivFun (LinearEquiv.refl K _)
    refine sdimSPPoly_conj p _ _ eM (fun z ↦ ?_) (fun z ↦ ?_)
    · induction z using TensorProduct.inductionOn with
      | tmul m v => simp [eM]
      | add u w hu hw => simp [map_add, hu, hw]
    · induction z using TensorProduct.inductionOn with
      | tmul m v => simp [eM, x0, LinearEquiv.conj_apply]
      | add u w hu hw => simp [map_add, hu, hw]
  have hexp_x0 : ccExpectedPoly p x c = ccExpectedPoly p x0 c := by
    dsimp only [ccExpectedPoly]
    rw [sdimLambdaPoly_conj p x x0 b.equivFun (fun v ↦ by simp [x0, LinearEquiv.conj_apply])]
  rw [hCC_x0, hexp_x0]
  -- Apply `exists_equivariant_pSplit` to `((Fin j → Fin c) → K)` under `S_j × P`.
  let DJ : Module.End K ((Fin j → Fin c) → K) := tensorPowOp j (jordanBlock K c) - 1
  have hDJ_pow : DJ ^ p = 0 := by
    have hJc_sub_p : (jordanBlock K c - 1) ^ p = 0 := by
      rw [jordanBlock_sub_one, show p = c + (p - c) by omega, pow_add, shift_pow_self, zero_mul]
    have hJc_p : jordanBlock K c ^ p = 1 := by
      have hsub := sub_one_pow_prime_pow (K := K) p (jordanBlock K c) 1
      simp only [pow_one] at hsub
      rw [← sub_eq_zero, ← hsub]; exact hJc_sub_p
    have hten_p : tensorPowOp j (jordanBlock K c) ^ p = 1 :=
      tensorPowOp_pow_eq_one j p hJc_p
    have hsub := sub_one_pow_prime_pow (K := K) p (tensorPowOp j (jordanBlock K c)) 1
    simp only [pow_one] at hsub
    dsimp only [DJ]; rw [hsub, hten_p, sub_self]
  let ρJ : Equiv.Perm (Fin j) →* Module.End K ((Fin j → Fin c) → K) :=
    { toFun := fun σ ↦ permAct σ
      map_one' := by apply LinearMap.ext; intro v; funext α; rfl
      map_mul' := fun σ τ ↦ by apply LinearMap.ext; intro v; funext α; rfl }
  have hρJ_D : ∀ σ, Commute (ρJ σ) DJ := fun σ ↦
    (permAct_comm_tensorPowOp j (jordanBlock K c) σ).sub_right (Commute.one_right _)
  have hcardG : (Fintype.card (Equiv.Perm (Fin j)) : K) ≠ 0 := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact hj_fac
  obtain ⟨dimW, ρW, φ, hφD, hφG⟩ := exists_equivariant_pSplit hcardG p DJ hDJ_pow ρJ hρJ_D
  -- Check `blockCount (tensorPowOp j (jordanBlock K c)) (r.1 + 1) = dimW r` for `r : Fin p`.
  have hbc_dimW : ∀ r : Fin p, blockCount (tensorPowOp j (jordanBlock K c)) (r.1 + 1) = dimW r := by
    intro r
    have hφ1D : ∀ v, φ (tensorPowOp j (jordanBlock K c) v) =
        LinearMap.piMap (fun s : Fin p ↦
          LinearMap.lTensor (Fin (dimW s) → K) (jordanBlock K (s.1 + 1))) (φ v) := fun v ↦ by
      have h1 : tensorPowOp j (jordanBlock K c) v = v + DJ v := by simp [DJ]
      rw [h1, map_add, hφD v]
      funext s
      change φ v s + LinearMap.lTensor (Fin (dimW s) → K) (shift K (s.1 + 1)) (φ v s) =
        LinearMap.lTensor (Fin (dimW s) → K) (jordanBlock K (s.1 + 1)) (φ v s)
      induction φ v s using TensorProduct.inductionOn with
      | tmul u f =>
        simp only [LinearMap.lTensor_tmul, ← TensorProduct.tmul_add]
        congr 1
      | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]; abel
    rw [blockCount_conj' _ _ φ hφ1D (r.1 + 1), blockCount_piMap, Finset.sum_eq_single r]
    · let eL : ((Fin (dimW r) → K) ⊗[K] (Fin (r.1 + 1) → K)) ≃ₗ[K]
          (Fin (dimW r) → (Fin (r.1 + 1) → K)) :=
        (TensorProduct.comm K _ _).trans (TensorProduct.piScalarRight K K _ (Fin (dimW r)))
      have heL : ∀ z, eL (LinearMap.lTensor (Fin (dimW r) → K) (jordanBlock K (r.1 + 1)) z) =
          LinearMap.piMap (fun _ : Fin (dimW r) ↦ jordanBlock K (r.1 + 1)) (eL z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul u f =>
          funext i
          simp [eL, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
            map_smul]
        | add a b ha hb => simp [map_add, ha, hb]
      rw [blockCount_conj' _ _ eL heL (r.1 + 1), blockCount_piMap]
      simp [blockCount_jordanBlock K (Nat.succ_pos r.1), Finset.sum_const, Fintype.card_fin]
    · intro s _ hs
      let eL : ((Fin (dimW s) → K) ⊗[K] (Fin (s.1 + 1) → K)) ≃ₗ[K]
          (Fin (dimW s) → (Fin (s.1 + 1) → K)) :=
        (TensorProduct.comm K _ _).trans (TensorProduct.piScalarRight K K _ (Fin (dimW s)))
      have heL : ∀ z, eL (LinearMap.lTensor (Fin (dimW s) → K) (jordanBlock K (s.1 + 1)) z) =
          LinearMap.piMap (fun _ : Fin (dimW s) ↦ jordanBlock K (s.1 + 1)) (eL z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul u f =>
          funext i
          simp [eL, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
            map_smul]
        | add a b ha hb => simp [map_add, ha, hb]
      rw [blockCount_conj' _ _ eL heL (r.1 + 1), blockCount_piMap]
      have hne : r.1 + 1 ≠ s.1 + 1 := fun h ↦ hs (Fin.ext (by omega)).symm
      simp only [blockCount_jordanBlock K (Nat.succ_pos s.1), hne, ↓reduceIte,
        Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Obtain the simultaneous splitting `eFinal` via `commutingCC_ambient_equiv` + `restrict`.
  obtain ⟨hQ_idem, eAmb, heAmb_P, heAmb_D, heAmb_x⟩ :=
    commutingCC_ambient_equiv p d c j x0 hj_fac dimW ρW φ hφD hφG
  let Q : ∀ r : Fin p, Module.End K (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)) := fun r ↦
    (Nat.factorial j : K)⁻¹ •
      ∑ σ : Equiv.Perm (Fin j),
        (Equiv.Perm.sign σ : K) • TensorProduct.map (permAct (K := K) (I := Fin d) σ) (ρW r σ)
  let X0 : ∀ r : Fin p, Module.End K (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)) := fun r ↦
    LinearMap.rTensor (Fin (dimW r) → K) (tensorPowOp j x0)
  have hQX0 : ∀ r : Fin p, Commute (Q r) (X0 r) := fun r ↦ by
    dsimp only [Q, X0]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun σ _ ↦ Commute.smul_left ?_ _) _
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    apply TensorProduct.ext'; intro a w
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul]
    congr 1; exact LinearMap.congr_fun (permAct_comm_tensorPowOp j x0 σ).eq a
  obtain ⟨eFinal, heFinal_D, heFinal_x⟩ := commutingCC_lt_prime_restrict p d c j x0 hj_fac
    (fun r : Fin p ↦ ((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K))
    Q X0 hQ_idem hQX0 eAmb heAmb_P heAmb_D heAmb_x
  let Xr : ∀ r : Fin p, Module.End K (LinearMap.range (Q r)) := fun r ↦
    LinearMap.restrict (X0 r) (fun u hu ↦ by
      obtain ⟨w, rfl⟩ := hu; exact ⟨X0 r w, LinearMap.congr_fun (hQX0 r).eq w⟩)
  have hXr_unip : ∀ r : Fin p, IsUnipotent (Xr r) := fun r ↦ by
    have hX0_unip : IsUnipotent (X0 r) := isUnipotent_rTensor (isUnipotent_tensorPowOp j hx0)
    obtain ⟨m, hm⟩ := hX0_unip
    refine ⟨m, ?_⟩
    have hpow : ∀ (k : ℕ) (u : LinearMap.range (Q r)),
        (((Xr r - 1) ^ k) u).1 = ((X0 r - 1) ^ k) u.1 :=
      fun k ↦ by
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro u
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          change (X0 r - 1) (((Xr r - 1) ^ k) u).1 = (X0 r - 1) (((X0 r - 1) ^ k) u.1)
          rw [ih]
    apply LinearMap.ext; intro u; apply Subtype.ext
    rw [hpow m u, hm, LinearMap.zero_apply, LinearMap.zero_apply, Submodule.coe_zero]
  have hten_unip : ∀ r : Fin p, IsUnipotent (LinearMap.rTensor (Fin (r.1 + 1) → K) (Xr r)) :=
    fun r ↦ isUnipotent_rTensor (hXr_unip r)
  -- Equation 1: `commutingCCPoly` coefficient via `eFinal`.
  have hcomm_r : ∀ r : Fin p,
      Commute (LinearMap.lTensor (LinearMap.range (Q r)) (shift K (r.1 + 1)))
        (LinearMap.rTensor (Fin (r.1 + 1) → K) (Xr r)) := fun r ↦ by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    apply TensorProduct.ext'; intro a f; simp
  have hcomm_pi : Commute
      (LinearMap.piMap fun r : Fin p ↦
        LinearMap.lTensor (LinearMap.range (Q r)) (shift K (r.1 + 1)))
      (LinearMap.piMap fun r : Fin p ↦
        LinearMap.rTensor (Fin (r.1 + 1) → K) (Xr r)) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; funext r
    dsimp only [LinearMap.piMap]
    simp only [Module.End.mul_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact LinearMap.congr_fun (hcomm_r r).eq (v r)
  have hLHS : (commutingCCPoly p x0 c).coeff j =
      ∑ r : Fin p, sdimNat p (r.1 + 1) * sdim p (Xr r) := by
    rw [commutingCCPoly, coeff_sdimSPPoly_eq_sdimSP,
      sdimSP_conj p _ hcomm_pi eFinal heFinal_D heFinal_x,
      sdimSP_piMap (Q := fun r : Fin p ↦ (LinearMap.range (Q r)) ⊗[K] (Fin (r.1 + 1) → K))
        p hcomm_r hten_unip]
    refine Finset.sum_congr rfl fun r _ ↦
      sdimSP_lTensor_shift_rTensor p (Nat.succ_pos r.1) r.2 (Xr r) (hcomm_r r)
  -- Equation 2: `((sdimLambdaPoly p x0) ^ c).coeff j` via forgetting `D`.
  have hRHS_pow : ((sdimLambdaPoly p x0) ^ c).coeff j =
      ∑ r : Fin p, ((r.1 + 1 : ℕ) : ZMod p) * sdim p (Xr r) := by
    let eC : ((Fin d → K) ⊗[K] (Fin c → K)) ≃ₗ[K] (Fin c → (Fin d → K)) :=
      TensorProduct.piScalarRight K K (Fin d → K) (Fin c)
    have heC : ∀ z, eC (LinearMap.rTensor (Fin c → K) x0 z) =
        LinearMap.piMap (fun _ : Fin c ↦ x0) (eC z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul u f =>
        funext i
        simp [eC, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_smul]
      | add a b ha hb => simp [map_add, ha, hb]
    have hpoly : sdimLambdaPoly p (LinearMap.rTensor (Fin c → K) x0) =
        (sdimLambdaPoly p x0) ^ c := by
      rw [sdimLambdaPoly_conj p _ _ eC heC,
        sdimLambdaPoly_piMap p hp_odd (fun _ : Fin c ↦ x0) (fun _ ↦ hx0)]
      simp
    rw [← hpoly, coeff_sdimLambdaPoly, OddPBarrier.sdim_conj p _ _ eFinal heFinal_x,
      sdim_piMap p _ hten_unip]
    refine Finset.sum_congr rfl fun r _ ↦ sdim_rTensor_fin p (r.1 + 1) (hXr_unip r)
  -- Equation 3: Parity of `tensorPowOp j (jordanBlock K c)` pulls `(-1)^((c - 1) * j)` out.
  have hpar_Jc : HasParity p (jordanBlock K c) (c : ZMod 2) := by
    intro m hm hne
    rw [blockCount_jordanBlock K (by omega : 0 < c)] at hne
    have hmc : m = c := by by_contra h; simp [h] at hne
    rw [hmc]
  have hpar_ten := hasParity_tensorPowOp p hp_odd j (isUnipotent_jordanBlock K c) hpar_Jc
  rw [hLHS, coeff_ccExpectedPoly, hRHS_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrp : r.1 + 1 = p
  · have hsp : sdimNat p p = 0 := by simp [sdimNat]
    rw [hrp, hsp, zero_mul, ZMod.natCast_self, zero_mul, mul_zero]
  · by_cases hdim0 : dimW r = 0
    · have hsubW : Subsingleton (Fin (dimW r) → K) := by rw [hdim0]; infer_instance
      have hsubT : Subsingleton (((Fin j → Fin d) → K) ⊗[K] (Fin (dimW r) → K)) := inferInstance
      have hsubQ : Subsingleton (LinearMap.range (Q r)) := inferInstance
      have hfin0 : finrank K (LinearMap.range (Q r)) = 0 := Module.finrank_zero_of_subsingleton
      simp [sdim, hfin0]
    · have hndvd : ¬ p ∣ (r.1 + 1) := fun h ↦ by
        have := Nat.le_of_dvd (Nat.succ_pos r.1) h; omega
      have hbc_ne : blockCount (tensorPowOp j (jordanBlock K c)) (r.1 + 1) ≠ 0 := by
        rw [hbc_dimW r]; exact hdim0
      have hmod2 := hpar_ten (r.1 + 1) hndvd hbc_ne
      have hpar_eq : ((r.1 : ZMod 2)) = (((c - 1) * j : ℕ) : ZMod 2) := by
        have h1 : (((r.1 + 1 : ℕ) : ZMod 2)) = (r.1 : ZMod 2) + 1 := by push_cast; rfl
        have h2 : (c : ZMod 2) = ((c - 1 : ℕ) : ZMod 2) + 1 := by
          rw [← Nat.cast_one (R := ZMod 2), ← Nat.cast_add, Nat.sub_add_cancel hc1]
        rw [h1, h2] at hmod2
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        have h3 : (j : ZMod 2) * (((c - 1 : ℕ) : ZMod 2) + 1 + 1) + 1 =
            (j : ZMod 2) * ((c - 1 : ℕ) : ZMod 2) + 1 := by
          rw [add_assoc, h11, add_zero]
        rw [h3] at hmod2
        have h4 : (r.1 : ZMod 2) = (j : ZMod 2) * ((c - 1 : ℕ) : ZMod 2) :=
          add_right_cancel hmod2
        rw [h4, Nat.cast_mul, mul_comm]
      have hpow_eq : (-1 : ZMod p) ^ r.1 = (-1 : ZMod p) ^ ((c - 1) * j) := by
        have heven_iff : Even r.1 ↔ Even ((c - 1) * j) := by
          simp only [← ZMod.natCast_eq_zero_iff_even, hpar_eq]
        by_cases hev : Even r.1
        · rw [hev.neg_one_pow, (heven_iff.mp hev).neg_one_pow]
        · have hodd1 : Odd r.1 := Nat.not_even_iff_odd.mp hev
          have hodd2 : Odd ((c - 1) * j) := Nat.not_even_iff_odd.mp (fun h ↦ hev (heven_iff.mpr h))
          rw [hodd1.neg_one_pow, hodd2.neg_one_pow]
      rw [sdimNat, show r.1 + 1 + 1 = r.1 + 2 by omega, pow_add,
        show (-1 : ZMod p) ^ 2 = 1 by ring, mul_one, hpow_eq]; ring

/-- Base change commutes with `bottomLayerMap` up to `K`-linear equivalence. -/
private lemma bottomLayerMap_baseChange_equiv {K₀ K M : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup M] [Module K₀ M] [FiniteDimensional K₀ M]
    {D x : Module.End K₀ M} (hDx : Commute D x)
    (hDxK : Commute (D.baseChange K) (x.baseChange K)) {c : ℕ} (hc1 : 1 ≤ c) :
    ∃ eB : (K ⊗[K₀] BottomLayer D c) ≃ₗ[K] BottomLayer (D.baseChange K) c,
      ∀ z, eB ((bottomLayerMap D x hDx c).baseChange K z) =
        bottomLayerMap (D.baseChange K) (x.baseChange K) hDxK c (eB z) := by
  classical
  have hbc_pow : ∀ (f : Module.End K₀ M) (k : ℕ),
      (f.baseChange K) ^ k = (f ^ k).baseChange K := fun f k ↦ by
    induction k with
    | zero =>
      apply LinearMap.restrictScalars_injective K₀
      apply TensorProduct.ext'; intro a m; simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.baseChange_comp]
  have hbc_sub1 : ∀ (f : Module.End K₀ M),
      f.baseChange K - 1 = (f - 1).baseChange K := fun f ↦ by
    apply LinearMap.restrictScalars_injective K₀
    apply TensorProduct.ext'; intro a m
    simp [LinearMap.sub_apply]
  have hbc_add1 : ∀ (f : Module.End K₀ M),
      1 + f.baseChange K = (1 + f).baseChange K := fun f ↦ by
    apply LinearMap.restrictScalars_injective K₀
    apply TensorProduct.ext'; intro a m
    simp [LinearMap.add_apply]
  have hbc_rankSeq : ∀ (f : Module.End K₀ M) (k : ℕ),
      rankSeq (f.baseChange K) k = rankSeq f k := fun f k ↦ by
    rw [rankSeq, rankSeq, hbc_sub1, hbc_pow]
    exact finrank_range_baseChange ((f - 1) ^ k)
  have hbc_bc : ∀ (f : Module.End K₀ M) (d : ℕ),
      blockCount (f.baseChange K) d = blockCount f d := fun f d ↦ by
    cases d with
    | zero => simp [blockCount]
    | succ d => simp only [blockCount, hbc_rankSeq]
  let bB := Module.finBasis K₀ (BottomLayer D c)
  let m := finrank K₀ (BottomLayer D c)
  have hmk_mem : ∀ (a : K) (w : layerNum D c),
      (a ⊗ₜ[K₀] w.1 : K ⊗[K₀] M) ∈ layerNum (D.baseChange K) c := fun a w ↦ by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.baseChange_tmul,
        LinearMap.mem_ker.mp w.2.1, TensorProduct.tmul_zero]
    · obtain ⟨u, hu⟩ := w.2.2
      refine ⟨a ⊗ₜ[K₀] u, ?_⟩
      rw [hbc_pow, LinearMap.baseChange_tmul, hu]
  let liftNum : K → layerNum D c → BottomLayer (D.baseChange K) c := fun a w ↦
    Submodule.Quotient.mk ⟨a ⊗ₜ[K₀] w.1, hmk_mem a w⟩
  let v : Fin m → layerNum D c := fun i ↦
    Classical.choose (Submodule.Quotient.mk_surjective _ (bB i))
  have hv_mk : ∀ i : Fin m, Submodule.Quotient.mk (v i) = bB i := fun i ↦
    Classical.choose_spec (Submodule.Quotient.mk_surjective _ (bB i))
  let bBK : Module.Basis (Fin m) K (K ⊗[K₀] BottomLayer D c) := bB.baseChange K
  let Φ : (K ⊗[K₀] BottomLayer D c) →ₗ[K] BottomLayer (D.baseChange K) c :=
    bBK.constr K fun i ↦ liftNum 1 (v i)
  have hΦ_tmul : ∀ (a : K) (w : layerNum D c),
      Φ (a ⊗ₜ[K₀] Submodule.Quotient.mk w) = liftNum a w := fun a w ↦ by
    let coeff : Fin m → K₀ := fun i ↦ bB.repr (Submodule.Quotient.mk w) i
    have hw_sum : Submodule.Quotient.mk w = ∑ i : Fin m, coeff i • bB i :=
      (bB.sum_repr (Submodule.Quotient.mk w)).symm
    have hdiff_den : w - ∑ i : Fin m, coeff i • v i ∈ layerDen D c := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (layerDen D c).mkQ (w - ∑ i : Fin m, coeff i • v i) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hv_mk, ← hw_sum, sub_self]
    obtain ⟨u, hu⟩ := hdiff_den.2
    simp only [Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_sum,
      SetLike.val_smul] at hu
    have htmul_eq : (a ⊗ₜ[K₀] Submodule.Quotient.mk w : K ⊗[K₀] BottomLayer D c) =
        ∑ i : Fin m, (a * algebraMap K₀ K (coeff i)) • bBK i := by
      rw [hw_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
      conv_lhs =>
        rw [← mul_one (a * algebraMap K₀ K (coeff i)), ← smul_eq_mul, ← TensorProduct.smul_tmul']
      rw [show bBK i = (1 : K) ⊗ₜ[K₀] bB i from bB.baseChange_apply K i]
    rw [htmul_eq, map_sum]
    have hΦ_term : ∀ i : Fin m,
        Φ ((a * algebraMap K₀ K (coeff i)) • bBK i) =
          liftNum (a * algebraMap K₀ K (coeff i)) (v i) := fun i ↦ by
      rw [map_smul, show Φ (bBK i) = liftNum 1 (v i) from bBK.constr_basis K _ i]
      change (a * algebraMap K₀ K (coeff i)) •
          Submodule.Quotient.mk (p := layerDen (D.baseChange K) c)
            ⟨(1 : K) ⊗ₜ[K₀] (v i).1, hmk_mem 1 (v i)⟩ = _
      rw [← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext
      change (a * algebraMap K₀ K (coeff i)) • ((1 : K) ⊗ₜ[K₀] (v i).1) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp_rw [hΦ_term]
    have hsum_mk : (∑ i : Fin m, liftNum (a * algebraMap K₀ K (coeff i)) (v i)) =
        Submodule.Quotient.mk ⟨∑ i : Fin m, (a * algebraMap K₀ K (coeff i)) ⊗ₜ[K₀] (v i).1,
          Submodule.sum_mem _ fun i _ ↦ hmk_mem _ (v i)⟩ := by
      change (∑ i : Fin m, (layerDen (D.baseChange K) c).mkQ
          ⟨(a * algebraMap K₀ K (coeff i)) ⊗ₜ[K₀] (v i).1, hmk_mem _ (v i)⟩) = _
      rw [← map_sum]; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; simp
    rw [hsum_mk, Submodule.Quotient.eq]
    refine ⟨?_, ?_⟩
    · change (D.baseChange K)
        ((∑ i : Fin m, (a * algebraMap K₀ K (coeff i)) ⊗ₜ[K₀] (v i).1) - a ⊗ₜ[K₀] w.1) = 0
      rw [map_sub, map_sum]
      have h1 : ∀ i : Fin m,
          (D.baseChange K) ((a * algebraMap K₀ K (coeff i)) ⊗ₜ[K₀] (v i).1) = 0 := fun i ↦ by
        rw [LinearMap.baseChange_tmul, LinearMap.mem_ker.mp (v i).2.1, TensorProduct.tmul_zero]
      simp_rw [h1, Finset.sum_const_zero, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp w.2.1,
        TensorProduct.tmul_zero, sub_self]
    · refine ⟨-(a ⊗ₜ[K₀] u), ?_⟩
      change ((D.baseChange K) ^ c) (-(a ⊗ₜ[K₀] u)) =
        (∑ i : Fin m, (a * algebraMap K₀ K (coeff i)) ⊗ₜ[K₀] (v i).1) - a ⊗ₜ[K₀] w.1
      rw [map_neg, hbc_pow, LinearMap.baseChange_tmul, hu, TensorProduct.tmul_sub,
        TensorProduct.tmul_sum, neg_sub]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
  have hΦ_inj : Function.Injective Φ := by
    let q : M →ₗ[K₀] (M ⧸ LinearMap.range (D ^ c)) := (LinearMap.range (D ^ c)).mkQ
    have hli : LinearIndependent K₀ (fun i : Fin m ↦ q (v i).1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hker : ∑ j : Fin m, g j • (v j).1 ∈ LinearMap.range (D ^ c) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change q (∑ j : Fin m, g j • (v j).1) = 0
        rw [map_sum]; simp_rw [map_smul]; exact hg
      have hden : ∑ j : Fin m, g j • v j ∈ layerDen D c := by
        refine ⟨?_, ?_⟩
        · simp only [Submodule.coe_subtype, Submodule.coe_sum, SetLike.val_smul,
            SetLike.mem_coe, LinearMap.mem_ker]
          rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [map_smul, LinearMap.mem_ker.mp (v j).2.1, smul_zero]
        · simp only [Submodule.coe_subtype, Submodule.coe_sum, SetLike.val_smul]
          exact SetLike.mem_coe.mpr hker
      have h0 : ∑ j : Fin m, g j • bB j = 0 := by
        have hmk0 : (layerDen D c).mkQ (∑ j : Fin m, g j • v j) =
            (0 : BottomLayer D c) := (Submodule.Quotient.mk_eq_zero _).mpr hden
        rw [map_sum] at hmk0
        simp_rw [map_smul, Submodule.mkQ_apply, hv_mk] at hmk0
        exact hmk0
      exact Fintype.linearIndependent_iff.mp bB.linearIndependent g h0 i
    let S := Submodule.span K₀ (Set.range (fun i : Fin m ↦ q (v i).1))
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
    let bS : Module.Basis (Fin m) K₀ S := Module.Basis.span hli
    let r : (M ⧸ LinearMap.range (D ^ c)) →ₗ[K₀] (Fin m → K₀) :=
      bS.equivFun.toLinearMap.comp
        ((LinearMap.fst K₀ S C).comp (Submodule.prodEquivOfIsCompl S C hC).symm.toLinearMap)
    have hr_v : ∀ i : Fin m, r (q (v i).1) = Pi.single i 1 := fun i ↦ by
      have h1 : (Submodule.prodEquivOfIsCompl S C hC) (bS i, (0 : C)) = q (v i).1 := by
        change (S.subtype.coprod C.subtype) (bS i, (0 : C)) = q (v i).1
        simp only [LinearMap.coprod_apply, Submodule.coe_subtype, ZeroMemClass.coe_zero, add_zero]
        exact congrArg Subtype.val (Module.Basis.span_apply hli i)
      have h2 := congrArg (Submodule.prodEquivOfIsCompl S C hC).symm h1
      rw [LinearEquiv.symm_apply_apply] at h2
      have h3 : ((Submodule.prodEquivOfIsCompl S C hC).symm (q (v i).1)).1 = bS i := by rw [← h2]
      change bS.equivFun ((Submodule.prodEquivOfIsCompl S C hC).symm (q (v i).1)).1 = _
      rw [h3]
      funext j
      simp [Pi.single_apply, eq_comm]
    let ψ : M →ₗ[K₀] (Fin m → K₀) := r.comp q
    have hψ_Dc : ψ.comp (D ^ c) = 0 := by
      apply LinearMap.ext; intro u
      simp only [ψ, LinearMap.comp_apply, LinearMap.zero_apply]
      have hq0 : q ((D ^ c) u) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
      rw [hq0, map_zero]
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz_sum : z = ∑ i : Fin m, (bBK.repr z i) • bBK i := (bBK.sum_repr z).symm
    have hΦz : Φ z = Submodule.Quotient.mk ⟨∑ i : Fin m, (bBK.repr z i) ⊗ₜ[K₀] (v i).1,
        Submodule.sum_mem _ fun i _ ↦ hmk_mem _ (v i)⟩ := by
      conv_lhs => rw [hz_sum, map_sum]
      have hterm : ∀ i : Fin m, Φ ((bBK.repr z i) • bBK i) = liftNum (bBK.repr z i) (v i) := by
        intro i
        rw [map_smul, show Φ (bBK i) = liftNum 1 (v i) from bBK.constr_basis K _ i]
        change (bBK.repr z i) •
            Submodule.Quotient.mk (p := layerDen (D.baseChange K) c)
              ⟨(1 : K) ⊗ₜ[K₀] (v i).1, hmk_mem 1 (v i)⟩ = _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        change (bBK.repr z i) • ((1 : K) ⊗ₜ[K₀] (v i).1) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp_rw [hterm]
      change (∑ i : Fin m, (layerDen (D.baseChange K) c).mkQ
          ⟨(bBK.repr z i) ⊗ₜ[K₀] (v i).1, hmk_mem _ (v i)⟩) = _
      rw [← map_sum]; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; simp
    rw [hΦz, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨w, hw⟩ := hz.2
    change ((D.baseChange K) ^ c) w = ∑ i : Fin m, (bBK.repr z i) ⊗ₜ[K₀] (v i).1 at hw
    have hrepr0 : ∀ j : Fin m, bBK.repr z j = 0 := fun j ↦ by
      let ψj : M →ₗ[K₀] K₀ := (LinearMap.proj j).comp ψ
      have hψj_Dc : ψj.comp (D ^ c) = 0 := by
        rw [LinearMap.comp_assoc, hψ_Dc, LinearMap.comp_zero]
      have h0 : (ψj.baseChange K) (∑ i : Fin m, (bBK.repr z i) ⊗ₜ[K₀] (v i).1) = 0 := by
        rw [← hw, hbc_pow, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hψj_Dc,
          LinearMap.baseChange_zero, LinearMap.zero_apply]
      rw [map_sum] at h0
      have h0' := congrArg (TensorProduct.rid K₀ K) h0
      rw [map_sum, map_zero, Finset.sum_eq_single j] at h0'
      · simpa [ψj, ψ, hr_v] using h0'
      · intro i _ hi
        simp [ψj, ψ, hr_v, Pi.single_eq_of_ne (Ne.symm hi)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hz_sum]
    refine Finset.sum_eq_zero fun j _ ↦ by rw [hrepr0 j, zero_smul]
  have hfin_eq : finrank K (K ⊗[K₀] BottomLayer D c) =
      finrank K (BottomLayer (D.baseChange K) c) := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul]
    have h1 := finrank_bottomLayer_eq_blockCount (K := K₀) (u := 1 + D) hc1
    have h2 := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + D.baseChange K) hc1
    rw [add_sub_cancel_left] at h1 h2
    rw [h1, h2, hbc_add1, hbc_bc]
  let eB : (K ⊗[K₀] BottomLayer D c) ≃ₗ[K] BottomLayer (D.baseChange K) c :=
    LinearEquiv.ofBijective Φ
      ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΦ_inj⟩
  refine ⟨eB, ?_⟩
  suffices h : eB.toLinearMap.comp ((bottomLayerMap D x hDx c).baseChange K) =
      (bottomLayerMap (D.baseChange K) (x.baseChange K) hDxK c).comp eB.toLinearMap from
    LinearMap.congr_fun h
  apply bBK.ext; intro i
  change Φ ((bottomLayerMap D x hDx c).baseChange K (bBK i)) =
    bottomLayerMap (D.baseChange K) (x.baseChange K) hDxK c (Φ (bBK i))
  rw [Module.Basis.baseChange_apply, ← hv_mk i, LinearMap.baseChange_tmul, bottomLayerMap_mkQ,
    hΦ_tmul, hΦ_tmul]
  rfl

/-- Base change preserves Jordan block multiplicities of `bottomLayerMap` across field
extensions. -/
theorem blockCount_bottomLayerMap_baseChange {K₀ K M : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup M] [Module K₀ M] [FiniteDimensional K₀ M]
    {D x : Module.End K₀ M} (hDx : Commute D x)
    (hDxK : Commute (D.baseChange K) (x.baseChange K)) {c : ℕ} (hc1 : 1 ≤ c) (d : ℕ) :
    blockCount (bottomLayerMap (D.baseChange K) (x.baseChange K) hDxK c) d =
      blockCount (bottomLayerMap D x hDx c) d := by
  obtain ⟨eB, heB⟩ := bottomLayerMap_baseChange_equiv hDx hDxK hc1
  rw [← blockCount_conj' _ _ eB heB d]
  set fB := bottomLayerMap D x hDx c
  have hpowB : ∀ k, (fB.baseChange K - 1) ^ k = ((fB - 1) ^ k).baseChange K := fun k ↦ by
    have h1 : fB.baseChange K - 1 = (fB - 1).baseChange K := by
      apply LinearMap.restrictScalars_injective K₀
      apply TensorProduct.ext'; intro a v; simp [LinearMap.sub_apply]
    rw [h1]
    induction k with
    | zero =>
      apply LinearMap.restrictScalars_injective K₀
      apply TensorProduct.ext'; intro a v; simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.baseChange_comp]
  have hrankB : ∀ k, rankSeq (fB.baseChange K) k = rankSeq fB k := fun k ↦ by
    rw [rankSeq, rankSeq, hpowB]
    exact finrank_range_baseChange ((fB - 1) ^ k)
  cases d with
  | zero => simp [blockCount]
  | succ d => simp only [blockCount, hrankB]

/-- Helper: base change preserves `sdimSP` of a commuting pair `(D, x)` across field extensions. -/
private lemma sdimSP_baseChange_pair {K₀ K M : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup M] [Module K₀ M] [FiniteDimensional K₀ M]
    (p : ℕ) {D x : Module.End K₀ M} (hDx : Commute D x)
    (hDxK : Commute (D.baseChange K) (x.baseChange K)) :
    sdimSP p (D.baseChange K) (x.baseChange K) hDxK = sdimSP p D x hDx := by
  rw [sdimSP, sdimSP]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  congr 1
  obtain ⟨eB, heB⟩ := bottomLayerMap_baseChange_equiv hDx hDxK hc1
  rw [← OddPBarrier.sdim_conj p _ _ eB heB]
  have hbc : ∀ d, blockCount ((bottomLayerMap D x hDx c).baseChange K) d =
      blockCount (bottomLayerMap D x hDx c) d := fun d ↦ by
    rw [blockCount_conj' _ _ eB heB d, blockCount_bottomLayerMap_baseChange hDx hDxK hc1 d]
  simp only [sdim, Module.finrank_tensorProduct, Module.finrank_self, one_mul, hbc]

/-- Helper: `prodFunOp 1 (jordanBlock R p) - 1` commutes with `prodFunOp (jordanBlock R d) 1`. -/
private lemma commute_prodFunOp_jordanBlock {R : Type*} [Field R] (p d : ℕ) :
    Commute (prodFunOp (1 : Module.End R (Fin d → R)) (jordanBlock R p) - 1)
      (prodFunOp (jordanBlock R d) (1 : Module.End R (Fin p → R))) := by
  rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
  apply (prodFunEquivTensor R (Fin d) (Fin p)).injective
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    prodFunEquivTensor_map]
  have hcomm : ∀ z : (Fin d → R) ⊗[R] (Fin p → R),
      TensorProduct.map (1 : Module.End R (Fin d → R)) (jordanBlock R p)
        (TensorProduct.map (jordanBlock R d) (1 : Module.End R (Fin p → R)) z) =
      TensorProduct.map (jordanBlock R d) (1 : Module.End R (Fin p → R))
        (TensorProduct.map (1 : Module.End R (Fin d → R)) (jordanBlock R p) z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u w hu hw => simp [map_add, hu, hw]
  rw [hcomm]

/-- Helper: `commutingCCPoly` of `jordanBlock R d` at `c = p` expressed via `prodFunOp`. -/
private lemma commutingCCPoly_jordanBlock_eq_prodFunOp {R : Type*} [Field R] (p d : ℕ) :
    commutingCCPoly (K := R) p (jordanBlock R d) p =
      sdimSPPoly p (prodFunOp (1 : Module.End R (Fin d → R)) (jordanBlock R p) - 1)
        (prodFunOp (jordanBlock R d) (1 : Module.End R (Fin p → R)))
        (commute_prodFunOp_jordanBlock p d) := by
  let eR := (prodFunEquivTensor R (Fin d) (Fin p)).symm
  refine sdimSPPoly_conj p _ _ eR (fun z ↦ ?_) (fun z ↦ ?_)
  · apply (prodFunEquivTensor R (Fin d) (Fin p)).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      prodFunEquivTensor_map, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, Module.End.one_apply,
        ← TensorProduct.tmul_sub]
      congr 1; simp [jordanBlock]
    | add u w hu hw =>
      rw [map_add, map_add, hu, hw]; abel
  · apply (prodFunEquivTensor R (Fin d) (Fin p)).injective
    rw [LinearEquiv.apply_symm_apply, prodFunEquivTensor_map, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u w hu hw => simp [map_add, hu, hw]

/-- Helper: `sdimSP` depends only on the underlying operators, not the commutativity proof. -/
private lemma sdimSP_congr_ops {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) {D₁ D₂ x₁ x₂ : Module.End K M}
    (hD : D₁ = D₂) (hx : x₁ = x₂) (h₁ : Commute D₁ x₁) (h₂ : Commute D₂ x₂) :
    sdimSP p D₁ x₁ h₁ = sdimSP p D₂ x₂ h₂ := by
  subst hD; subst hx; rfl

/-- Helper: `blockCount` of `bottomLayerMap` on `⋀^r (I → ·)` for mapped matrices `AD₀, Ax₀` over
`ZMod p` vs `K`. -/
private lemma blockCount_bottomLayer_extMap_baseChange_matrix {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {I : Type*} [Fintype I] [LinearOrder I]
    (AD₀ Ax₀ : Matrix I I (ZMod p)) (r : ℕ)
    (hcomm0 : Commute (extMap r AD₀.toLin' - 1) (extMap r Ax₀.toLin'))
    (hcommK : Commute
      (extMap r ((ZMod.castHom (dvd_refl p) K).mapMatrix AD₀).toLin' - 1)
      (extMap r ((ZMod.castHom (dvd_refl p) K).mapMatrix Ax₀).toLin'))
    {c : ℕ} (hc1 : 1 ≤ c) (d : ℕ) :
    blockCount (bottomLayerMap
      (extMap r ((ZMod.castHom (dvd_refl p) K).mapMatrix AD₀).toLin' - 1)
      (extMap r ((ZMod.castHom (dvd_refl p) K).mapMatrix Ax₀).toLin') hcommK c) d =
    blockCount (bottomLayerMap (extMap r AD₀.toLin' - 1) (extMap r Ax₀.toLin') hcomm0 c) d := by
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let _ : Algebra (ZMod p) K := φ.toAlgebra
  let b₀ := (Pi.basisFun (ZMod p) I).exteriorPower r
  let bK := (Pi.basisFun K I).exteriorPower r
  let eB : (K ⊗[ZMod p] ⋀[ZMod p]^r (I → ZMod p)) ≃ₗ[K] ⋀[K]^r (I → K) :=
    (b₀.baseChange K).equiv bK (Equiv.refl _)
  have heB_mat : ∀ (A : Matrix I I (ZMod p)) (z),
      eB ((extMap r A.toLin').baseChange K z) = extMap r (φ.mapMatrix A).toLin' (eB z) := by
    intro A
    suffices h : eB.toLinearMap.comp ((extMap r A.toLin').baseChange K) =
        (extMap r (φ.mapMatrix A).toLin').comp eB.toLinearMap from LinearMap.congr_fun h
    apply (b₀.baseChange K).ext; intro S
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.baseChange_apply,
      LinearMap.baseChange_tmul]
    have hM := RingHom.map_toMatrix_exteriorPower φ r A
    have h0 : extMap r A.toLin' (b₀ S) =
        ∑ T, LinearMap.toMatrix b₀ b₀ (extMap r A.toLin') T S • b₀ T := by
      conv_lhs => rw [← b₀.sum_repr (extMap r A.toLin' (b₀ S))]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [LinearMap.toMatrix_apply]
    have hK : extMap r (φ.mapMatrix A).toLin' (bK S) =
        ∑ T, LinearMap.toMatrix bK bK (extMap r (φ.mapMatrix A).toLin') T S • bK T := by
      conv_lhs => rw [← bK.sum_repr (extMap r (φ.mapMatrix A).toLin' (bK S))]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [LinearMap.toMatrix_apply]
    have heB_S : eB ((1 : K) ⊗ₜ[ZMod p] b₀ S) = bK S := by
      rw [← b₀.baseChange_apply K S]
      simp only [eB, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [heB_S, h0, hK, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul K, ← b₀.baseChange_apply K T, map_smul]
    have heB_T : eB ((b₀.baseChange K) T) = bK T := by
      simp only [eB, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [heB_T]
    congr 1
    have hTS := congrFun (congrFun hM T) S
    rw [RingHom.mapMatrix_apply, Matrix.map_apply] at hTS
    exact hTS
  have heB_D : ∀ z, eB ((extMap r AD₀.toLin' - 1).baseChange K z) =
      (extMap r (φ.mapMatrix AD₀).toLin' - 1) (eB z) := fun z ↦ by
    have hsub : (extMap r AD₀.toLin' - 1).baseChange K =
        (extMap r AD₀.toLin').baseChange K - 1 := by
      apply LinearMap.restrictScalars_injective (ZMod p)
      apply TensorProduct.ext'; intro a u; simp [LinearMap.sub_apply]
    rw [hsub, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
      map_sub, heB_mat AD₀ z]
  have heB_x : ∀ z, eB ((extMap r Ax₀.toLin').baseChange K z) =
      extMap r (φ.mapMatrix Ax₀).toLin' (eB z) := heB_mat Ax₀
  have hcomm_bc : Commute ((extMap r AD₀.toLin' - 1).baseChange K)
      ((extMap r Ax₀.toLin').baseChange K) := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hcomm0.eq]
  rw [← blockCount_bottomLayerMap_baseChange hcomm0 hcomm_bc hc1 d]
  exact (blockCount_conj' _ _ (bottomLayerEquiv _ _ eB heB_D c)
    (bottomLayerEquiv_map hcomm_bc hcommK eB heB_D heB_x c) d).symm

/-- Helper: `sdimSP` on `⋀^r (I → ·)` for mapped matrices `AD₀, Ax₀` over `ZMod p` vs `K`. -/
private lemma sdimSP_extMap_baseChange_matrix {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {I : Type*} [Fintype I] [LinearOrder I]
    (AD₀ Ax₀ : Matrix I I (ZMod p)) (r : ℕ)
    (hcomm0 : Commute (extMap r AD₀.toLin' - 1) (extMap r Ax₀.toLin'))
    (hcommK : Commute
      (extMap r ((ZMod.castHom (dvd_refl p) K).mapMatrix AD₀).toLin' - 1)
      (extMap r ((ZMod.castHom (dvd_refl p) K).mapMatrix Ax₀).toLin')) :
    sdimSP p (extMap r ((ZMod.castHom (dvd_refl p) K).mapMatrix AD₀).toLin' - 1)
      (extMap r ((ZMod.castHom (dvd_refl p) K).mapMatrix Ax₀).toLin') hcommK =
    sdimSP p (extMap r AD₀.toLin' - 1) (extMap r Ax₀.toLin') hcomm0 := by
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let _ : Algebra (ZMod p) K := φ.toAlgebra
  let b₀ := (Pi.basisFun (ZMod p) I).exteriorPower r
  let bK := (Pi.basisFun K I).exteriorPower r
  let eB : (K ⊗[ZMod p] ⋀[ZMod p]^r (I → ZMod p)) ≃ₗ[K] ⋀[K]^r (I → K) :=
    (b₀.baseChange K).equiv bK (Equiv.refl _)
  have heB_mat : ∀ (A : Matrix I I (ZMod p)) (z),
      eB ((extMap r A.toLin').baseChange K z) = extMap r (φ.mapMatrix A).toLin' (eB z) := by
    intro A
    suffices h : eB.toLinearMap.comp ((extMap r A.toLin').baseChange K) =
        (extMap r (φ.mapMatrix A).toLin').comp eB.toLinearMap from LinearMap.congr_fun h
    apply (b₀.baseChange K).ext; intro S
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.baseChange_apply,
      LinearMap.baseChange_tmul]
    have hM := RingHom.map_toMatrix_exteriorPower φ r A
    have h0 : extMap r A.toLin' (b₀ S) =
        ∑ T, LinearMap.toMatrix b₀ b₀ (extMap r A.toLin') T S • b₀ T := by
      conv_lhs => rw [← b₀.sum_repr (extMap r A.toLin' (b₀ S))]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [LinearMap.toMatrix_apply]
    have hK : extMap r (φ.mapMatrix A).toLin' (bK S) =
        ∑ T, LinearMap.toMatrix bK bK (extMap r (φ.mapMatrix A).toLin') T S • bK T := by
      conv_lhs => rw [← bK.sum_repr (extMap r (φ.mapMatrix A).toLin' (bK S))]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [LinearMap.toMatrix_apply]
    have heB_S : eB ((1 : K) ⊗ₜ[ZMod p] b₀ S) = bK S := by
      rw [← b₀.baseChange_apply K S]
      simp only [eB, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [heB_S, h0, hK, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul K, ← b₀.baseChange_apply K T, map_smul]
    have heB_T : eB ((b₀.baseChange K) T) = bK T := by
      simp only [eB, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [heB_T]
    congr 1
    have hTS := congrFun (congrFun hM T) S
    rw [RingHom.mapMatrix_apply, Matrix.map_apply] at hTS
    exact hTS
  have heB_D : ∀ z, eB ((extMap r AD₀.toLin' - 1).baseChange K z) =
      (extMap r (φ.mapMatrix AD₀).toLin' - 1) (eB z) := fun z ↦ by
    have hsub : (extMap r AD₀.toLin' - 1).baseChange K =
        (extMap r AD₀.toLin').baseChange K - 1 := by
      apply LinearMap.restrictScalars_injective (ZMod p)
      apply TensorProduct.ext'; intro a u; simp [LinearMap.sub_apply]
    rw [hsub, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
      map_sub, heB_mat AD₀ z]
  have heB_x : ∀ z, eB ((extMap r Ax₀.toLin').baseChange K z) =
      extMap r (φ.mapMatrix Ax₀).toLin' (eB z) := heB_mat Ax₀
  have hcomm_bc : Commute ((extMap r AD₀.toLin' - 1).baseChange K)
      ((extMap r Ax₀.toLin').baseChange K) := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hcomm0.eq]
  symm
  rw [← sdimSP_baseChange_pair (K₀ := ZMod p) (K := K) p hcomm0 hcomm_bc]
  exact sdimSP_conj p hcomm_bc hcommK eB heB_D heB_x

/-- Helper: mapping the matrix of `prodFunOp f₀ g₀` along `φ : ZMod p →+* K`. -/
private lemma mapMatrix_toMatrix'_prodFunOp {K : Type*} [Field K] {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : ℕ) [Fact p.Prime] (φ : ZMod p →+* K)
    (f₀ : Module.End (ZMod p) (α → ZMod p)) (g₀ : Module.End (ZMod p) (β → ZMod p))
    (fK : Module.End K (α → K)) (gK : Module.End K (β → K))
    (hf : ∀ i j, φ (f₀ (Pi.single i 1) j) = fK (Pi.single i 1) j)
    (hg : ∀ a b, φ (g₀ (Pi.single a 1) b) = gK (Pi.single a 1) b) :
    (φ.mapMatrix (LinearMap.toMatrix' (prodFunOp f₀ g₀))).toLin' = prodFunOp fK gK := by
  apply (Pi.basisFun K (α × β)).ext; rintro ⟨i, a⟩; funext ⟨j, b⟩
  simp only [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix'_apply]
  rw [Finset.sum_eq_single (i, a)]
  · simp only [Pi.single_eq_same, mul_one, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
      · simp only [Pi.single_eq_same, mul_one, map_mul, hf, hg]
      · intro y _ hy
        have hne : (i, y) ≠ (i, a) := fun h ↦ hy (Prod.mk.inj h).2
        simp [Pi.single_eq_of_ne (M := fun _ : α × β ↦ K) hne]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        have hne : (i, y) ≠ (i, a) := fun h ↦ hy (Prod.mk.inj h).2
        simp [Pi.single_eq_of_ne (M := fun _ : α × β ↦ ZMod p) hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : (x, y) ≠ (i, a) := fun h ↦ hx (Prod.mk.inj h).1
      simp [Pi.single_eq_of_ne (M := fun _ : α × β ↦ K) hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : (x, y) ≠ (i, a) := fun h ↦ hx (Prod.mk.inj h).1
      simp [Pi.single_eq_of_ne (M := fun _ : α × β ↦ ZMod p) hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `commutingCCPoly` of a single Jordan block `jordanBlock K d` at `c = p` is independent
of the characteristic-`p` field `K`. -/
private lemma commutingCCPoly_jordanBlock_eq_zmod (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    commutingCCPoly (K := K) p (jordanBlock K d) p =
      commutingCCPoly (K := ZMod p) p (jordanBlock (ZMod p) d) p := by
  classical
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hjb_map : ∀ (n : ℕ) (i j : Fin n),
      φ (jordanBlock (ZMod p) n (Pi.single i 1) j) = jordanBlock K n (Pi.single i 1) j := by
    intro n i j
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
      LinearMap.pi_apply, map_add]
    congr 1
    · simp [Pi.single_apply, apply_ite φ]
    · split_ifs <;> simp [Pi.single_apply, apply_ite φ]
  have hone_map : ∀ (n : ℕ) (i j : Fin n),
      φ ((1 : Module.End (ZMod p) (Fin n → ZMod p)) (Pi.single i 1) j) =
        (1 : Module.End K (Fin n → K)) (Pi.single i 1) j := by
    intro n i j; simp [Pi.single_apply, apply_ite φ]
  -- Introduce opaque matrices and an opaque `LinearOrder` so kernel `whnf` never unfolds them.
  obtain ⟨AD₀, hAD₀, hADK⟩ :
      ∃ AD₀ : Matrix (Fin d × Fin p) (Fin d × Fin p) (ZMod p),
        AD₀.toLin' = prodFunOp 1 (jordanBlock (ZMod p) p) ∧
        (φ.mapMatrix AD₀).toLin' = prodFunOp 1 (jordanBlock K p) :=
    ⟨LinearMap.toMatrix' (prodFunOp (1 : Module.End (ZMod p) (Fin d → ZMod p))
        (jordanBlock (ZMod p) p)),
      by simp, mapMatrix_toMatrix'_prodFunOp p φ _ _ _ _ (hone_map d) (hjb_map p)⟩
  obtain ⟨Ax₀, hAx₀, hAxK⟩ :
      ∃ Ax₀ : Matrix (Fin d × Fin p) (Fin d × Fin p) (ZMod p),
        Ax₀.toLin' = prodFunOp (jordanBlock (ZMod p) d) 1 ∧
        (φ.mapMatrix Ax₀).toLin' = prodFunOp (jordanBlock K d) 1 :=
    ⟨LinearMap.toMatrix' (prodFunOp (jordanBlock (ZMod p) d)
        (1 : Module.End (ZMod p) (Fin p → ZMod p))),
      by simp, mapMatrix_toMatrix'_prodFunOp p φ _ _ _ _ (hjb_map d) (hone_map p)⟩
  obtain ⟨hLO, _⟩ : ∃ _ : LinearOrder (Fin d × Fin p), True :=
    ⟨LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective, trivial⟩
  -- Conjugate `(Fin d → R) ⊗ (Fin p → R)` to `(Fin d × Fin p → R)` over both `K` and `ZMod p`.
  rw [commutingCCPoly_jordanBlock_eq_prodFunOp (R := K),
    commutingCCPoly_jordanBlock_eq_prodFunOp (R := ZMod p)]
  ext r
  rw [coeff_sdimSPPoly_eq_sdimSP, coeff_sdimSPPoly_eq_sdimSP]
  have hDK_eq : extMap r (1 + (prodFunOp (1 : Module.End K (Fin d → K))
      (jordanBlock K p) - 1)) - 1 = extMap r (φ.mapMatrix AD₀).toLin' - 1 := by
    rw [add_sub_cancel, hADK]
  have hxK_eq : extMap r (prodFunOp (jordanBlock K d) (1 : Module.End K (Fin p → K))) =
      extMap r (φ.mapMatrix Ax₀).toLin' := by rw [hAxK]
  have hD0_eq : extMap r (1 + (prodFunOp (1 : Module.End (ZMod p) (Fin d → ZMod p))
      (jordanBlock (ZMod p) p) - 1)) - 1 = extMap r AD₀.toLin' - 1 := by
    rw [add_sub_cancel, hAD₀]
  have hx0_eq : extMap r (prodFunOp (jordanBlock (ZMod p) d)
      (1 : Module.End (ZMod p) (Fin p → ZMod p))) = extMap r Ax₀.toLin' := by rw [hAx₀]
  have hcommK : Commute (extMap r (φ.mapMatrix AD₀).toLin' - 1)
      (extMap r (φ.mapMatrix Ax₀).toLin') := by
    rw [← hDK_eq, ← hxK_eq]
    exact commute_extMap_diff (commute_prodFunOp_jordanBlock (R := K) p d) r
  have hcomm0 : Commute (extMap r AD₀.toLin' - 1) (extMap r Ax₀.toLin') := by
    rw [← hD0_eq, ← hx0_eq]
    exact commute_extMap_diff (commute_prodFunOp_jordanBlock (R := ZMod p) p d) r
  rw [sdimSP_congr_ops p hDK_eq hxK_eq _ hcommK, sdimSP_congr_ops p hD0_eq hx0_eq _ hcomm0]
  exact @sdimSP_extMap_baseChange_matrix K _ p _ _ (Fin d × Fin p) _ hLO AD₀ Ax₀ r hcomm0 hcommK

/-- Helper: injectivity of `normWedgeLift ∘ ⋀^n sec` on `Fin d × ZMod p` under cycle shift `σ`. -/
private lemma normWedgeLift_comp_sec_injective (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (d n : ℕ)
    (σ : Equiv.Perm (Fin d × ZMod p))
    (hσ : ∀ x : Fin d × ZMod p, σ x = (x.1, x.2 + 1))
    (hσ_pow : ∀ (t : ℕ) (x : Fin d × ZMod p), (σ ^ t) x = (x.1, x.2 + t))
    (hσ_p : σ ^ p = 1)
    (hy_pow : ∀ (t : ℕ) (v : (Fin d × ZMod p) → ZMod p),
      (permOp (ZMod p) σ ^ t) v = permOp (ZMod p) (σ ^ t) v)
    (hy_p : (permOp (ZMod p) σ) ^ p = 1)
    (sec : (Fin d → ZMod p) →ₗ[ZMod p] ((Fin d × ZMod p) → ZMod p))
    (hsec_single : ∀ i : Fin d, sec (Pi.single i 1) = Pi.single (i, (0 : ZMod p)) 1) :
    Function.Injective ((normWedgeLift p hp_odd (permOp (ZMod p) σ) hy_p n).comp
      (exteriorPower.map n sec)) := by
  classical
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let X := Fin d × ZMod p
  let N := X → ZMod p
  let y : Module.End (ZMod p) N := permOp (ZMod p) σ
  let Dnp := extMap (n * p) y - 1
  let _ : LinearOrder X :=
    LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let bd := (Pi.basisFun (ZMod p) (Fin d)).exteriorPower n
  let bX := (Pi.basisFun (ZMod p) X).exteriorPower (n * p)
  let preimg (A : Set.powersetCard (Fin d) n) : Set.powersetCard X (n * p) :=
    ⟨A.1 ×ˢ (Finset.univ : Finset (ZMod p)), by
      change (A.1 ×ˢ (Finset.univ : Finset (ZMod p))).card = n * p
      rw [Finset.card_product, A.2, Finset.card_univ, ZMod.card]⟩
  have hpreimg_mem : ∀ (A : Set.powersetCard (Fin d) n) (x : X),
      x ∈ (preimg A).1 ↔ x.1 ∈ A.1 := fun A ⟨i, a⟩ ↦ by
    change (i, a) ∈ A.1 ×ˢ (Finset.univ : Finset (ZMod p)) ↔ i ∈ A.1
    rw [Finset.mem_product]; simp
  have hpreimg_inj : Function.Injective preimg := by
    intro A₁ A₂ hEq; apply Subtype.ext; ext i
    have hiff := iff_of_eq (congrArg (fun S : Set.powersetCard X (n * p) ↦
      (i, (0 : ZMod p)) ∈ S.1) hEq)
    rwa [hpreimg_mem, hpreimg_mem] at hiff
  have hpreimg_stab : ∀ A, mapSubsetEquiv (n * p) σ (preimg A) = preimg A := fun A ↦ by
    apply Subtype.ext; ext ⟨i, a⟩
    simp only [mapSubsetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply,
      hpreimg_mem]
    constructor
    · rintro ⟨⟨j, b⟩, hj, hEq⟩
      rw [hσ] at hEq
      have hji : j = i := congrArg Prod.fst hEq
      rwa [← hji]
    · intro hi
      exact ⟨(i, a - 1), hi, by rw [hσ]; exact Prod.ext rfl (by ring)⟩
  have hφ_kill : ∀ S : Set.powersetCard X (n * p), mapSubsetEquiv (n * p) σ S = S →
      ∀ z : ⋀[ZMod p]^(n * p) N, bX.repr (Dnp z) S = 0 := fun S hS z ↦ by
    let ψ : (⋀[ZMod p]^(n * p) N) →ₗ[ZMod p] ZMod p :=
      ((Finsupp.lapply S).comp bX.repr.toLinearMap).comp Dnp
    suffices hψ : ψ = 0 from LinearMap.congr_fun hψ z
    apply bX.ext; intro T
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      LinearMap.zero_apply, Dnp, LinearMap.sub_apply, Module.End.one_apply, map_sub]
    obtain ⟨π, hπ_eq, hπ⟩ := extMap_permOp_basis (K := ZMod p) (n * p) σ T
    rw [show extMap (n * p) y (bX T) =
        (Equiv.Perm.sign π : ZMod p) • bX (mapSubsetEquiv (n * p) σ T) from hπ,
      map_smul, Finsupp.smul_apply, smul_eq_mul, bX.repr_self, bX.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hTS : T = S
    · subst hTS
      have hπ_eq' : ∀ t, σ (Set.powersetCard.ofFinEmbEquiv.symm T t) =
          Set.powersetCard.ofFinEmbEquiv.symm T (π t) := fun t ↦ by rw [hπ_eq t]; congr 2
      rw [hS]
      have hπp : π ^ p = 1 := by
        refine Equiv.ext fun t ↦ ?_
        apply (Set.powersetCard.ofFinEmbEquiv.symm T).injective
        have hiter : ∀ (k : ℕ) (t : Fin (n * p)),
            (σ ^ k) (Set.powersetCard.ofFinEmbEquiv.symm T t) =
              Set.powersetCard.ofFinEmbEquiv.symm T ((π ^ k) t) := fun k ↦ by
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro t
            rw [pow_succ', Equiv.Perm.mul_apply, ih, hπ_eq', ← Equiv.Perm.mul_apply,
              ← pow_succ']
        rw [← hiter p t, hσ_p]; simp
      have hsp : (Equiv.Perm.sign π) ^ p = 1 := by rw [← map_pow, hπp, map_one]
      have hs1 : Equiv.Perm.sign π = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
        · exact h
        · rw [h, hp_odd.neg_one_pow] at hsp
          exact absurd (congrArg Units.val hsp) (by decide)
      simp [hs1]
    · have hne : mapSubsetEquiv (n * p) σ T ≠ S := fun h ↦
        hTS ((mapSubsetEquiv (n * p) σ).injective (h.trans hS.symm))
      simp [hTS, hne]
  let φBar (A : Set.powersetCard (Fin d) n) : BottomLayer Dnp 1 →ₗ[ZMod p] ZMod p :=
    Submodule.liftQ (layerDen Dnp 1)
      (((Finsupp.lapply (preimg A)).comp bX.repr.toLinearMap).comp (layerNum Dnp 1).subtype)
      (by
        rintro u hu
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
          Finsupp.lapply_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
        obtain ⟨w₀, hw₀⟩ := hu.2
        rw [pow_one, Submodule.coe_subtype] at hw₀
        rw [← hw₀]
        exact hφ_kill (preimg A) (hpreimg_stab A) w₀)
  have hΘ_basis : ∀ B : Set.powersetCard (Fin d) n, ∃ (π : Equiv.Perm (Fin (n * p))),
      normWedge p y n (sec ∘ (Pi.basisFun (ZMod p) (Fin d) ∘
        Set.powersetCard.ofFinEmbEquiv.symm B)) =
        (Equiv.Perm.sign π : ZMod p) • bX (preimg B) := fun B ↦ by
    let fB : Fin n ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm B
    let g_raw : Fin (n * p) → X := fun t ↦
      (fB ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩, ((t.1 % p : ℕ) : ZMod p))
    have hg_inj : Function.Injective g_raw := fun t₁ t₂ hEq ↦ by
      have h1 : t₁.1 / p = t₂.1 / p := congrArg Fin.val (fB.injective (congrArg Prod.fst hEq))
      have h2 : t₁.1 % p = t₂.1 % p := by
        have hz := congrArg ZMod.val (congrArg Prod.snd hEq)
        dsimp [g_raw] at hz
        rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos),
          ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)] at hz
      exact Fin.ext (by rw [← Nat.div_add_mod t₁.1 p, ← Nat.div_add_mod t₂.1 p, h1, h2])
    have hg_mem : ∀ t : Fin (n * p), g_raw t ∈ (preimg B).1 := fun t ↦ by
      rw [hpreimg_mem]
      dsimp only [g_raw]
      have hfn := congrArg (fun f : Fin n ↪o Fin d ↦
          f ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩)
        (Set.powersetCard.ofFinEmbEquiv_symm_apply B)
      rw [show fB _ = B.1.orderEmbOfFin B.2 _ from hfn]
      exact Finset.orderEmbOfFin_mem B.1 B.2 _
    let S := preimg B
    let fπ : Fin (n * p) → Fin (n * p) :=
      fun t ↦ (S.1.orderIsoOfFin S.2).symm ⟨g_raw t, hg_mem t⟩
    have hfπ_inj : Function.Injective fπ := fun t₁ t₂ h ↦ by
      have h1 := congrArg (fun a ↦ ((S.1.orderIsoOfFin S.2) a : X)) h
      simp only [fπ, OrderIso.apply_symm_apply] at h1
      exact hg_inj h1
    let π : Equiv.Perm (Fin (n * p)) := Equiv.ofBijective fπ
      ⟨hfπ_inj, Finite.injective_iff_surjective.mp hfπ_inj⟩
    refine ⟨π, ?_⟩
    rw [normWedge]
    have hvec : (fun t : Fin (n * p) ↦ (y ^ (t.1 % p))
        ((sec ∘ (Pi.basisFun (ZMod p) (Fin d) ∘ fB))
          ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩)) =
        (fun t : Fin (n * p) ↦
          Pi.basisFun (ZMod p) X (Set.powersetCard.ofFinEmbEquiv.symm S t)) ∘ π := by
      funext t
      simp only [Function.comp_apply, Pi.basisFun_apply, hsec_single]
      rw [show y = permOp (ZMod p) σ from rfl, hy_pow]
      have hperm_single : permOp (ZMod p) (σ ^ (t.1 % p))
          (Pi.single (fB ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩, (0 : ZMod p))
            (1 : ZMod p)) = Pi.single (g_raw t) 1 := by
        funext ⟨j, a⟩
        simp only [permOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, g_raw]
        have hiff : (σ ^ (t.1 % p)).symm (j, a) =
            (fB ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩, 0) ↔
            (j, a) = (fB ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩,
              ((t.1 % p : ℕ) : ZMod p)) := by
          rw [Equiv.symm_apply_eq, hσ_pow, zero_add]
        simp only [hiff]
      rw [hperm_single]
      congr 1
      have hord : Set.powersetCard.ofFinEmbEquiv.symm S (π t) =
          (S.1.orderIsoOfFin S.2) (π t) := by
        have h1 := congrArg (fun f : Fin (n * p) ↪o X ↦ f (π t))
          (Set.powersetCard.ofFinEmbEquiv_symm_apply S)
        exact h1
      rw [hord]
      change g_raw t = ((S.1.orderIsoOfFin S.2) (fπ t) : X)
      simp [fπ]
    rw [hvec, (exteriorPower.ιMulti (ZMod p) (n * p)).map_perm, Units.smul_def,
      ← Int.cast_smul_eq_zsmul (ZMod p)]
    congr 1
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rfl
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hrepr : ∀ A : Set.powersetCard (Fin d) n, bd.repr z A = 0 := fun A ↦ by
    have h0 : φBar A (((normWedgeLift p hp_odd y hy_p n).comp
        (exteriorPower.map n sec)) z) = 0 := by
      rw [hz, map_zero]
    rw [← bd.sum_repr z, map_sum, map_sum] at h0
    have hterm : ∀ B : Set.powersetCard (Fin d) n,
        φBar A (((normWedgeLift p hp_odd y hy_p n).comp (exteriorPower.map n sec))
            ((bd.repr z B) • bd B)) =
          if B = A then
            (bd.repr z A) *
              (φBar A (((normWedgeLift p hp_odd y hy_p n).comp (exteriorPower.map n sec)) (bd A)))
          else 0 := fun B ↦ by
      rw [map_smul, map_smul, smul_eq_mul]
      by_cases hBA : B = A
      · subst hBA; simp
      · simp only [hBA, ↓reduceIte]
        have hB0 : φBar A (((normWedgeLift p hp_odd y hy_p n).comp (exteriorPower.map n sec))
            (bd B)) = 0 := by
          obtain ⟨π, hπ⟩ := hΘ_basis B
          have hbd : bd B = exteriorPower.ιMulti (ZMod p) n
              (Pi.basisFun (ZMod p) (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm B) := by
            rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
          change φBar A (normWedgeLift p hp_odd y hy_p n (exteriorPower.map n sec (bd B))) = 0
          rw [hbd, exteriorPower.map_apply_ιMulti, normWedgeLift_ιMulti]
          change bX.repr (normWedge p y n (sec ∘ (Pi.basisFun (ZMod p) (Fin d) ∘
            Set.powersetCard.ofFinEmbEquiv.symm B))) (preimg A) = 0
          have hne : preimg B ≠ preimg A := fun h ↦ hBA (hpreimg_inj h)
          rw [hπ, map_smul, Finsupp.smul_apply, smul_eq_mul, bX.repr_self,
            Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
        rw [hB0, mul_zero]
    simp_rw [hterm] at h0
    rw [Finset.sum_ite_eq' Finset.univ A] at h0
    simp only [Finset.mem_univ, ↓reduceIte] at h0
    obtain ⟨π, hπ⟩ := hΘ_basis A
    have hunit : φBar A (((normWedgeLift p hp_odd y hy_p n).comp (exteriorPower.map n sec))
        (bd A)) = (Equiv.Perm.sign π : ZMod p) := by
      have hbd : bd A = exteriorPower.ιMulti (ZMod p) n
          (Pi.basisFun (ZMod p) (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm A) := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      change φBar A (normWedgeLift p hp_odd y hy_p n (exteriorPower.map n sec (bd A))) = _
      rw [hbd, exteriorPower.map_apply_ιMulti, normWedgeLift_ιMulti]
      change bX.repr (normWedge p y n (sec ∘ (Pi.basisFun (ZMod p) (Fin d) ∘
        Set.powersetCard.ofFinEmbEquiv.symm A))) (preimg A) = _
      rw [hπ, map_smul, Finsupp.smul_apply, smul_eq_mul, bX.repr_self,
        Finsupp.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    rw [hunit] at h0
    rcases mul_eq_zero.mp h0 with h | hs
    · exact h
    · exfalso
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
      · rw [h1, Units.val_one, Int.cast_one] at hs; exact one_ne_zero hs
      · rw [h1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_eq_zero] at hs
        exact one_ne_zero hs
  rw [← bd.sum_repr z]
  refine Finset.sum_eq_zero fun A _ ↦ by rw [hrepr A, zero_smul]

/-- Helper: `(CC)` at `c = p` for a single Jordan block `jordanBlock (ZMod p) d` over `ZMod p`. -/
private lemma commutingCCPoly_jordanBlock_p_zmod (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (d : ℕ) :
    commutingCCPoly (K := ZMod p) p (jordanBlock (ZMod p) d) p =
      (sdimLambdaPoly (K := ZMod p) p (jordanBlock (ZMod p) d)) ^ p := by
  classical
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  -- Conjugate `(Fin d → ZMod p) ⊗ (Fin p → ZMod p)` to `N = (Fin d × ZMod p → ZMod p)`.
  let X := Fin d × ZMod p
  let N := X → ZMod p
  let σ : Equiv.Perm X :=
    { toFun := fun x ↦ (x.1, x.2 + 1)
      invFun := fun x ↦ (x.1, x.2 - 1)
      left_inv := fun ⟨i, a⟩ ↦ by simp
      right_inv := fun ⟨i, a⟩ ↦ by simp }
  let y : Module.End (ZMod p) N := permOp (ZMod p) σ
  let xN : Module.End (ZMod p) N :=
    prodFunOp (jordanBlock (ZMod p) d) (1 : Module.End (ZMod p) (ZMod p → ZMod p))
  have hσ_pow : ∀ (t : ℕ) (x : X), (σ ^ t) x = (x.1, x.2 + t) := fun t x ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [σ, Nat.cast_succ, add_assoc]
  have hσ_p : σ ^ p = 1 := by
    ext ⟨i, a⟩
    · simp [hσ_pow]
    · simp [hσ_pow]
  have hy_pow : ∀ (t : ℕ) (v : N), (y ^ t) v = permOp (ZMod p) (σ ^ t) v := fun t ↦ by
    induction t with
    | zero => intro v; funext x; rfl
    | succ t ih =>
      intro v; rw [pow_succ', Module.End.mul_apply, ih]
      funext x
      change v ((σ ^ t).symm (σ.symm x)) = v ((σ * σ ^ t).symm x)
      simp only [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]
  have hy_p : y ^ p = 1 := by
    apply LinearMap.ext; intro v; rw [hy_pow, hσ_p]; funext x; rfl
  have hxy : ∀ v : N, xN (y v) = y (xN v) := fun v ↦ by
    have hy_prod : y = prodFunOp (1 : Module.End (ZMod p) (Fin d → ZMod p))
        (cycOp (ZMod p) p) := by
      apply LinearMap.ext; intro u; funext ⟨i, a⟩
      simp only [y, permOp, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply,
        cycOp]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (a - 1)]
        · simp [σ]
        · intro b _ hb
          have hne : b ≠ a - 1 := hb
          simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply (prodFunEquivTensor (ZMod p) (Fin d) (ZMod p)).injective
    rw [hy_prod, prodFunEquivTensor_map, prodFunEquivTensor_map, prodFunEquivTensor_map,
      prodFunEquivTensor_map]
    induction prodFunEquivTensor (ZMod p) (Fin d) (ZMod p) v using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u w hu hw => simp [map_add, hu, hw]
  have hcomm_yx : Commute (y - 1) xN := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub, hxy]
  let eFinP : (Fin p → ZMod p) ≃ₗ[ZMod p] (Fin (p ^ 1) → ZMod p) :=
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr (pow_one p))
  let eZModP : (ZMod (p ^ 1) → ZMod p) ≃ₗ[ZMod p] (ZMod p → ZMod p) :=
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (ZMod.ringEquivCongr (pow_one p).symm).toEquiv
  let eP : (Fin p → ZMod p) ≃ₗ[ZMod p] (ZMod p → ZMod p) :=
    eFinP.trans ((cycOpEquiv (ZMod p) p 1).trans eZModP)
  have heP_map : ∀ v, eP (jordanBlock (ZMod p) p v) = cycOp (ZMod p) p (eP v) := by
    intro v
    have h1 : eFinP (jordanBlock (ZMod p) p v) = jordanBlock (ZMod p) (p ^ 1) (eFinP v) := by
      funext i
      simp only [eFinP, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, jordanBlock,
        LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift, LinearMap.pi_apply]
      congr 1
      have hlt_iff : (finCongr (pow_one p) i).1 + 1 < p ↔ i.1 + 1 < p ^ 1 := by
        simp [pow_one]
      split_ifs with h1 h2 h2
      · simp only [LinearMap.proj_apply]; congr 1
      · exfalso; exact h2 (hlt_iff.mp h1)
      · exfalso; exact h1 (hlt_iff.mpr h2)
      · rfl
    have h2 : ∀ w, eZModP (cycOp (ZMod p) (p ^ 1) w) = cycOp (ZMod p) p (eZModP w) := fun w ↦ by
      funext a
      simp only [eZModP, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, cycOp,
        LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      change (ZMod.ringEquivCongr (pow_one p).symm) a - 1 =
        (ZMod.ringEquivCongr (pow_one p).symm) (a - 1)
      rw [map_sub, map_one]
    simp only [eP, LinearEquiv.trans_apply, h1, cycOpEquiv_map p 1, h2]
  let eModel : ((Fin d → ZMod p) ⊗[ZMod p] (Fin p → ZMod p)) ≃ₗ[ZMod p] N :=
    (TensorProduct.congr (LinearEquiv.refl (ZMod p) _) eP).trans
      (prodFunEquivTensor (ZMod p) (Fin d) (ZMod p)).symm
  have heModel_D : ∀ z, eModel (LinearMap.lTensor (Fin d → ZMod p) (shift (ZMod p) p) z) =
      (y - 1) (eModel z) := fun z ↦ by
    have hy_prod : y = prodFunOp (1 : Module.End (ZMod p) (Fin d → ZMod p))
        (cycOp (ZMod p) p) := by
      apply LinearMap.ext; intro u; funext ⟨i, a⟩
      simp only [y, permOp, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply,
        cycOp]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (a - 1)]
        · simp [σ]
        · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply (prodFunEquivTensor (ZMod p) (Fin d) (ZMod p)).injective
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hy_prod, prodFunEquivTensor_map]
    simp only [eModel, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.map_tmul, Module.End.one_apply, ← TensorProduct.tmul_sub]
      congr 1
      have hjb : shift (ZMod p) p b = jordanBlock (ZMod p) p b - b := by simp [jordanBlock]
      rw [hjb, map_sub, heP_map]
    | add u w hu hw => rw [map_add, map_add, map_add, map_add, hu, hw]; abel
  have heModel_x : ∀ z, eModel (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) d) z) =
      xN (eModel z) := fun z ↦ by
    apply (prodFunEquivTensor (ZMod p) (Fin d) (ZMod p)).injective
    rw [show xN = prodFunOp (jordanBlock (ZMod p) d)
        (1 : Module.End (ZMod p) (ZMod p → ZMod p)) from rfl, prodFunEquivTensor_map]
    simp only [eModel, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u w hu hw => simp [map_add, hu, hw]
  have hCC_model : commutingCCPoly (K := ZMod p) p (jordanBlock (ZMod p) d) p =
      sdimSPPoly p (y - 1) xN hcomm_yx :=
    sdimSPPoly_conj p _ hcomm_yx eModel heModel_D heModel_x
  rw [hCC_model]
  -- Expand `(sdimLambdaPoly p (jordanBlock (ZMod p) d)) ^ p` by Frobenius on `(ZMod p)[X]`.
  have hPpow : (sdimLambdaPoly (K := ZMod p) p (jordanBlock (ZMod p) d)) ^ p =
      ∑ k ∈ Finset.range (d + 1),
        C (sdim p (extMap k (jordanBlock (ZMod p) d))) * Polynomial.X ^ (p * k) := by
    have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → (ZMod p)[X]),
        (∑ k ∈ s, f k) ^ p = ∑ k ∈ s, f k ^ p := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp [zero_pow hp.ne_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
    conv_lhs => dsimp only [sdimLambdaPoly]; rw [finrank_fin_fun]
    rw [hsum_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm k p]
    have hpow_card : ∀ a : ZMod p, a ^ p = a := fun a ↦ by
      rw [← ZMod.natCast_zmod_val a]
      induction a.val with
      | zero => simp [zero_pow hp.ne_zero]
      | succ n ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
    rw [hpow_card]
  ext r
  rw [coeff_sdimSPPoly_eq_sdimSP, hPpow, Polynomial.finsetSum_coeff]
  have h1y : 1 + (y - 1) = y := by abel
  have hbc_y := blockCount_extMap_permOp_prime (K := ZMod p) p hp_odd d r
  dsimp only at hbc_y
  have hD_y : extMap r (1 + (y - 1)) - 1 = extMap r y - 1 := by rw [h1y]
  -- Eliminate all `2 ≤ c ≤ p - 1` from `sdimSP`.
  have hother_zero : ∀ c ∈ Finset.Icc 1 (p - 1), c ≠ 1 →
      sdimNat p c * sdim p (bottomLayerMap (extMap r (1 + (y - 1)) - 1) (extMap r xN)
        (commute_extMap_diff hcomm_yx r) c) = 0 := fun c hc hc1 ↦ by
    have hc' := Finset.mem_Icc.mp hc
    have hfin : finrank (ZMod p) (BottomLayer (extMap r (1 + (y - 1)) - 1) c) = 0 := by
      have hbl := finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap r y) hc'.1
      rw [hD_y, hbl]
      exact hbc_y.1 c hc1 (by omega)
    simp [sdim, hfin]
  by_cases hdvd : p ∣ r
  · -- `r = n * p`: only `c = 1` survives, and `normWedgeLift ∘ ⋀^n sec` is an `x`-isomorphism!
    obtain ⟨n, hn⟩ := hdvd
    have hr_eq : r = n * p := by rw [hn, mul_comm]
    -- Compute RHS coefficient at `r = n * p`.
    have hRHS : (∑ k ∈ Finset.range (d + 1),
        (C (sdim p (extMap k (jordanBlock (ZMod p) d))) * Polynomial.X ^ (p * k)).coeff r) =
        sdim p (extMap n (jordanBlock (ZMod p) d)) := by
      by_cases hnd : n ≤ d
      · rw [Finset.sum_eq_single n]
        · rw [Polynomial.coeff_C_mul_X_pow]
          have heq : r = p * n := hn
          simp [heq]
        · intro k _ hkn
          rw [Polynomial.coeff_C_mul_X_pow]
          have hne : r ≠ p * k := fun h ↦
            hkn (Nat.eq_of_mul_eq_mul_left hp.pos (hn.symm.trans h)).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · have hzero : sdim p (extMap n (jordanBlock (ZMod p) d)) = 0 := by
          have hfin : finrank (ZMod p) (⋀[ZMod p]^n (Fin d → ZMod p)) = 0 := by
            rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)]
          simp [sdim, hfin]
        rw [hzero]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : r ≠ p * k := fun h ↦ by
          have hkn : n = k := Nat.eq_of_mul_eq_mul_left hp.pos (hn.symm.trans h)
          omega
        simp [hne]
    rw [hRHS]
    subst hr_eq
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (p - 1) := by
      have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
      exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [sdimSP, Finset.sum_eq_single 1 hother_zero (fun h ↦ absurd h1_mem h)]
    have hs1 : sdimNat p 1 = 1 := by simp [sdimNat]
    rw [hs1, one_mul]
    -- Build the `x`-equivariant isomorphism `Θ : ⋀^n (Fin d → ZMod p) ≃ₗ BottomLayer Dnp 1`.
    let sec : (Fin d → ZMod p) →ₗ[ZMod p] N :=
      { toFun := fun v x ↦ if x.2 = 0 then v x.1 else 0
        map_add' := fun u v ↦ funext fun x ↦ by
          change (if x.2 = 0 then u x.1 + v x.1 else 0) =
            (if x.2 = 0 then u x.1 else 0) + (if x.2 = 0 then v x.1 else 0)
          by_cases hx : x.2 = 0 <;> simp [hx]
        map_smul' := fun c v ↦ funext fun x ↦ by
          change (if x.2 = 0 then c * v x.1 else 0) = c * (if x.2 = 0 then v x.1 else 0)
          by_cases hx : x.2 = 0 <;> simp [hx] }
    have hsec_single : ∀ i : Fin d, sec (Pi.single i 1) = Pi.single (i, (0 : ZMod p)) 1 := by
      intro i; funext ⟨j, a⟩
      simp only [sec, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      by_cases ha : a = 0
      · subst ha; simp
      · simp [ha]
    have hsec_comm : ∀ u : Fin d → ZMod p, sec (jordanBlock (ZMod p) d u) = xN (sec u) := by
      intro u; funext ⟨j, a⟩
      simp only [sec, xN, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
      have hjb : ∀ w : Fin d → ZMod p,
          jordanBlock (ZMod p) d w j =
            ∑ i : Fin d, w i * jordanBlock (ZMod p) d (Pi.single i 1) j := by
        intro w
        have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ZMod p) := by
          funext t; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte]
        rw [hjb u]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (0 : ZMod p)]
        · simp only [↓reduceIte, Pi.single_eq_same, one_mul, mul_comm]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ha, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hb : b = 0
        · subst hb; simp [Pi.single_eq_of_ne ha]
        · simp [hb]
    let Dnp := extMap (n * p) y - 1
    have hcomm_np : Commute Dnp (extMap (n * p) xN) := by
      have h := commute_extMap_diff hcomm_yx (n * p)
      rwa [h1y] at h
    let Θ : (⋀[ZMod p]^n (Fin d → ZMod p)) →ₗ[ZMod p] BottomLayer Dnp 1 :=
      (normWedgeLift p hp_odd y hy_p n).comp (exteriorPower.map n sec)
    have hΘ_inj : Function.Injective Θ :=
      normWedgeLift_comp_sec_injective p hp_odd d n σ (fun _ ↦ rfl) hσ_pow hσ_p hy_pow hy_p
        sec hsec_single
    have hfin_eq : finrank (ZMod p) (⋀[ZMod p]^n (Fin d → ZMod p)) =
        finrank (ZMod p) (BottomLayer Dnp 1) := by
      rw [exteriorPower.finrank_eq, finrank_fin_fun]
      have hbl := finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap (n * p) y) le_rfl
      rw [show Dnp = extMap (n * p) y - 1 from rfl, hbl, hbc_y.2]
      have hdvd' : p ∣ n * p := dvd_mul_left p n
      simp [hdvd', Nat.mul_div_cancel n hp.pos]
    let eΘ : (⋀[ZMod p]^n (Fin d → ZMod p)) ≃ₗ[ZMod p] BottomLayer Dnp 1 :=
      LinearEquiv.ofBijective Θ
        ⟨hΘ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΘ_inj⟩
    have heΘ_map : ∀ z, eΘ (extMap n (jordanBlock (ZMod p) d) z) =
        bottomLayerMap Dnp (extMap (n * p) xN) hcomm_np 1 (eΘ z) := fun z ↦
      normWedgeLift_comp_equivariant p hp_odd y xN hy_p hxy (jordanBlock (ZMod p) d) sec
        (fun u ↦ by rw [hsec_comm u, sub_self]; simp) n hcomm_np z
    have hsdim_eq : sdim p (bottomLayerMap (extMap (n * p) (1 + (y - 1)) - 1) (extMap (n * p) xN)
          (commute_extMap_diff hcomm_yx (n * p)) 1) =
        sdim p (bottomLayerMap Dnp (extMap (n * p) xN) hcomm_np 1) := by
      have haux : ∀ {D₁ D₂ : Module.End (ZMod p) (⋀[ZMod p]^(n * p) N)} (hD : D₁ = D₂)
          (h₁ : Commute D₁ (extMap (n * p) xN)) (h₂ : Commute D₂ (extMap (n * p) xN)),
          sdim p (bottomLayerMap D₁ (extMap (n * p) xN) h₁ 1) =
            sdim p (bottomLayerMap D₂ (extMap (n * p) xN) h₂ 1) := by
        rintro D₁ _ rfl _ _; rfl
      exact haux hD_y _ hcomm_np
    rw [hsdim_eq, ← OddPBarrier.sdim_conj p _ _ eΘ heΘ_map]
  · -- `¬ p ∣ r`: both sides are `0`!
    have hLHS : sdimSP p (extMap r (1 + (y - 1)) - 1) (extMap r xN)
        (commute_extMap_diff hcomm_yx r) = 0 := by
      rw [sdimSP]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      by_cases hc1 : c = 1
      · subst hc1
        have hfin : finrank (ZMod p) (BottomLayer (extMap r (1 + (y - 1)) - 1) 1) = 0 := by
          have hbl := finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap r y) le_rfl
          rw [hD_y, hbl, hbc_y.2]
          simp [hdvd]
        simp [sdim, hfin]
      · exact hother_zero c hc hc1
    rw [hLHS]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have hne : r ≠ p * k := fun h ↦ hdvd ⟨k, h⟩
    simp [hne]

/-- Helper: `blockCount` of `bottomLayerMap` depends only on the underlying operators. -/
private lemma blockCount_bottomLayer_congr_ops {R M : Type*} [Field R] [AddCommGroup M]
    [Module R M] [FiniteDimensional R M] {D₁ D₂ x₁ x₂ : Module.End R M}
    (hD : D₁ = D₂) (hx : x₁ = x₂) (h₁ : Commute D₁ x₁) (h₂ : Commute D₂ x₂) (c₀ d₀ : ℕ) :
    blockCount (bottomLayerMap D₁ x₁ h₁ c₀) d₀ = blockCount (bottomLayerMap D₂ x₂ h₂ c₀) d₀ := by
  subst hD; subst hx; rfl

/-- Helper: transport `blockCount` of `bottomLayerMap` on `Λ^r(J_w ⊠ J_p^P)` to `prodFunOp`. -/
private lemma blockCount_bottomLayer_extMap_tensor_prodFunOp {R : Type*} [Field R]
    (p w r c' d : ℕ)
    (hT : Commute (LinearMap.lTensor (Fin w → R) (shift R p))
      (LinearMap.rTensor (Fin p → R) (jordanBlock R w))) :
    blockCount (bottomLayerMap
        (extMap r (1 + LinearMap.lTensor (Fin w → R) (shift R p)) - 1)
        (extMap r (LinearMap.rTensor (Fin p → R) (jordanBlock R w)))
        (commute_extMap_diff hT r) c') d =
    blockCount (bottomLayerMap
        (extMap r (1 + (prodFunOp (1 : Module.End R (Fin w → R)) (jordanBlock R p) - 1)) - 1)
        (extMap r (prodFunOp (jordanBlock R w) (1 : Module.End R (Fin p → R))))
        (commute_extMap_diff (commute_prodFunOp_jordanBlock (R := R) p w) r) c') d := by
  let eR := (prodFunEquivTensor R (Fin w) (Fin p)).symm
  have heD : ∀ z, eR (LinearMap.lTensor (Fin w → R) (shift R p) z) =
      (prodFunOp (1 : Module.End R (Fin w → R)) (jordanBlock R p) - 1) (eR z) := fun z ↦ by
    apply (prodFunEquivTensor R (Fin w) (Fin p)).injective
    rw [LinearEquiv.apply_symm_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      prodFunEquivTensor_map, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, Module.End.one_apply,
        ← TensorProduct.tmul_sub]
      congr 1; simp [jordanBlock]
    | add u v hu hv => rw [map_add, map_add, hu, hv]; abel
  have hex : ∀ z, eR (LinearMap.rTensor (Fin p → R) (jordanBlock R w) z) =
      prodFunOp (jordanBlock R w) (1 : Module.End R (Fin p → R)) (eR z) := fun z ↦ by
    apply (prodFunEquivTensor R (Fin w) (Fin p)).injective
    rw [LinearEquiv.apply_symm_apply, prodFunEquivTensor_map, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp [map_add, hu, hv]
  have heExt_D : ∀ z, extMapLinearEquiv r eR
      ((extMap r (1 + LinearMap.lTensor (Fin w → R) (shift R p)) - 1) z) =
      (extMap r (1 + (prodFunOp (1 : Module.End R (Fin w → R)) (jordanBlock R p) - 1)) - 1)
        (extMapLinearEquiv r eR z) := fun z ↦ by
    have hlin : (exteriorPower.map r eR.toLinearMap).comp
        (exteriorPower.map r (1 + LinearMap.lTensor (Fin w → R) (shift R p))) =
        (exteriorPower.map r (1 + (prodFunOp (1 : Module.End R (Fin w → R))
          (jordanBlock R p) - 1))).comp (exteriorPower.map r eR.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
        Module.End.one_apply, map_add, heD]
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    congr 1
    exact LinearMap.congr_fun hlin z
  have heExt_x : ∀ z, extMapLinearEquiv r eR
      (extMap r (LinearMap.rTensor (Fin p → R) (jordanBlock R w)) z) =
      extMap r (prodFunOp (jordanBlock R w) (1 : Module.End R (Fin p → R)))
        (extMapLinearEquiv r eR z) := fun z ↦ by
    have hlin : (exteriorPower.map r eR.toLinearMap).comp
        (exteriorPower.map r (LinearMap.rTensor (Fin p → R) (jordanBlock R w))) =
        (exteriorPower.map r (prodFunOp (jordanBlock R w) (1 : Module.End R (Fin p → R)))).comp
          (exteriorPower.map r eR.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; exact hex
    exact LinearMap.congr_fun hlin z
  exact blockCount_conj' _ _
    (bottomLayerEquiv _ _ (extMapLinearEquiv r eR) heExt_D c')
    (bottomLayerEquiv_map _ _ (extMapLinearEquiv r eR) heExt_D heExt_x c') d

/-- **Module-level `c = p` exterior-power `P`-layers over any field `K` of odd prime characteristic
`p`**: for `M = J_w ⊠ J_p^P` (`D = 1 ⊗ shift K p`, `x = jordanBlock K w ⊗ 1`), every non-free
`P`-layer `F_{c'}^P(Λ^r M)` (`1 ≤ c' ≤ p - 1`) has exact `x`-Jordan block counts:
`0` for `2 ≤ c' ≤ p - 1`, and at `c' = 1`: `0` when `¬ p ∣ r` and
`blockCount (extMap (r / p) (jordanBlock K w)) d` when `p ∣ r`. -/
theorem blockCount_bottomLayer_extMap_jordanBlock_prime {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (w r : ℕ)
    (hcomm : Commute (LinearMap.lTensor (Fin w → K) (shift K p))
      (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap
        (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
        (extMap r (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
        (commute_extMap_diff hcomm r) c') d =
      if c' = 1 ∧ p ∣ r then blockCount (extMap (r / p) (jordanBlock K w)) d else 0 := by
  classical
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hzmod : ∀ (hcomm0 : Commute (LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p))
      (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w))),
      blockCount (bottomLayerMap
          (extMap r (1 + LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p)) - 1)
          (extMap r (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w)))
          (commute_extMap_diff hcomm0 r) c') d =
        if c' = 1 ∧ p ∣ r then blockCount (extMap (r / p) (jordanBlock (ZMod p) w)) d else 0 := by
    intro hcomm0
    let X := Fin w × ZMod p
    let N := X → ZMod p
    let σ : Equiv.Perm X :=
      { toFun := fun x ↦ (x.1, x.2 + 1)
        invFun := fun x ↦ (x.1, x.2 - 1)
        left_inv := fun ⟨i, a⟩ ↦ by simp
        right_inv := fun ⟨i, a⟩ ↦ by simp }
    let y : Module.End (ZMod p) N := permOp (ZMod p) σ
    let xN : Module.End (ZMod p) N :=
      prodFunOp (jordanBlock (ZMod p) w) (1 : Module.End (ZMod p) (ZMod p → ZMod p))
    have hσ_pow : ∀ (t : ℕ) (x : X), (σ ^ t) x = (x.1, x.2 + t) := fun t x ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [σ, Nat.cast_succ, add_assoc]
    have hσ_p : σ ^ p = 1 := by
      ext ⟨i, a⟩ <;> simp [hσ_pow]
    have hy_pow : ∀ (t : ℕ) (v : N), (y ^ t) v = permOp (ZMod p) (σ ^ t) v := fun t ↦ by
      induction t with
      | zero => intro v; funext x; rfl
      | succ t ih =>
        intro v; rw [pow_succ', Module.End.mul_apply, ih]; funext x
        change v ((σ ^ t).symm (σ.symm x)) = v ((σ * σ ^ t).symm x)
        simp only [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]
    have hy_p : y ^ p = 1 := by
      apply LinearMap.ext; intro v; rw [hy_pow, hσ_p]; funext x; rfl
    have hy_prod : y = prodFunOp (1 : Module.End (ZMod p) (Fin w → ZMod p))
        (cycOp (ZMod p) p) := by
      apply LinearMap.ext; intro u; funext ⟨i, a⟩
      simp only [y, permOp, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply,
        cycOp]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (a - 1)]
        · simp [σ]
        · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hxy : ∀ v : N, xN (y v) = y (xN v) := fun v ↦ by
      apply (prodFunEquivTensor (ZMod p) (Fin w) (ZMod p)).injective
      rw [hy_prod, prodFunEquivTensor_map, prodFunEquivTensor_map, prodFunEquivTensor_map,
        prodFunEquivTensor_map]
      induction prodFunEquivTensor (ZMod p) (Fin w) (ZMod p) v using TensorProduct.inductionOn with
      | tmul a b => simp
      | add u v hu hv => simp [map_add, hu, hv]
    have hcomm_yx : Commute (y - 1) xN := by
      rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
      simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub, hxy]
    let eFinP : (Fin p → ZMod p) ≃ₗ[ZMod p] (Fin (p ^ 1) → ZMod p) :=
      LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr (pow_one p))
    let eZModP : (ZMod (p ^ 1) → ZMod p) ≃ₗ[ZMod p] (ZMod p → ZMod p) :=
      LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (ZMod.ringEquivCongr (pow_one p).symm).toEquiv
    let eP : (Fin p → ZMod p) ≃ₗ[ZMod p] (ZMod p → ZMod p) :=
      eFinP.trans ((cycOpEquiv (ZMod p) p 1).trans eZModP)
    have heP_map : ∀ v, eP (jordanBlock (ZMod p) p v) = cycOp (ZMod p) p (eP v) := by
      intro v
      have h1 : eFinP (jordanBlock (ZMod p) p v) = jordanBlock (ZMod p) (p ^ 1) (eFinP v) := by
        funext i
        simp only [eFinP, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, jordanBlock,
          LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift, LinearMap.pi_apply]
        congr 1
        have hlt_iff : (finCongr (pow_one p) i).1 + 1 < p ↔ i.1 + 1 < p ^ 1 := by simp [pow_one]
        split_ifs with h1 h2 h2
        · simp only [LinearMap.proj_apply]; congr 1
        · exfalso; exact h2 (hlt_iff.mp h1)
        · exfalso; exact h1 (hlt_iff.mpr h2)
        · rfl
      have h2 : ∀ u, eZModP (cycOp (ZMod p) (p ^ 1) u) = cycOp (ZMod p) p (eZModP u) := fun u ↦ by
        funext a
        simp only [eZModP, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, cycOp,
          LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        change (ZMod.ringEquivCongr (pow_one p).symm) a - 1 =
          (ZMod.ringEquivCongr (pow_one p).symm) (a - 1)
        rw [map_sub, map_one]
      simp only [eP, LinearEquiv.trans_apply, h1, cycOpEquiv_map p 1, h2]
    let eModel : ((Fin w → ZMod p) ⊗[ZMod p] (Fin p → ZMod p)) ≃ₗ[ZMod p] N :=
      (TensorProduct.congr (LinearEquiv.refl (ZMod p) _) eP).trans
        (prodFunEquivTensor (ZMod p) (Fin w) (ZMod p)).symm
    have heModel_D : ∀ z, eModel (LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p) z) =
        (y - 1) (eModel z) := fun z ↦ by
      apply (prodFunEquivTensor (ZMod p) (Fin w) (ZMod p)).injective
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hy_prod, prodFunEquivTensor_map]
      simp only [eModel, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          TensorProduct.map_tmul, Module.End.one_apply, ← TensorProduct.tmul_sub]
        congr 1
        have hjb : shift (ZMod p) p b = jordanBlock (ZMod p) p b - b := by simp [jordanBlock]
        rw [hjb, map_sub, heP_map]
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]; abel
    have heModel_x : ∀ z, eModel (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w) z) =
        xN (eModel z) := fun z ↦ by
      apply (prodFunEquivTensor (ZMod p) (Fin w) (ZMod p)).injective
      rw [show xN = prodFunOp (jordanBlock (ZMod p) w)
          (1 : Module.End (ZMod p) (ZMod p → ZMod p)) from rfl, prodFunEquivTensor_map]
      simp only [eModel, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp
      | add u v hu hv => simp [map_add, hu, hv]
    have heExt_x : ∀ z, extMapLinearEquiv r eModel
        (extMap r (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w)) z) =
        extMap r xN (extMapLinearEquiv r eModel z) := fun z ↦ by
      have hlin : (exteriorPower.map r eModel.toLinearMap).comp
          (exteriorPower.map r (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w))) =
          (exteriorPower.map r xN).comp (exteriorPower.map r eModel.toLinearMap) := by
        rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
        congr 1; apply LinearMap.ext; exact heModel_x
      exact LinearMap.congr_fun hlin z
    have heExt_D : ∀ z, extMapLinearEquiv r eModel
        ((extMap r (1 + LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p)) - 1) z) =
        (extMap r (1 + (y - 1)) - 1) (extMapLinearEquiv r eModel z) := fun z ↦ by
      have hlin : (exteriorPower.map r eModel.toLinearMap).comp
          (exteriorPower.map r (1 + LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p))) =
          (exteriorPower.map r (1 + (y - 1))).comp (exteriorPower.map r eModel.toLinearMap) := by
        rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
        congr 1; apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
          Module.End.one_apply, map_add, heModel_D]
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
      congr 1; exact LinearMap.congr_fun hlin z
    have hconj_model : blockCount (bottomLayerMap
          (extMap r (1 + LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p)) - 1)
          (extMap r (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w)))
          (commute_extMap_diff hcomm0 r) c') d =
        blockCount (bottomLayerMap (extMap r (1 + (y - 1)) - 1) (extMap r xN)
          (commute_extMap_diff hcomm_yx r) c') d :=
      blockCount_conj' _ _
        (bottomLayerEquiv _ _ (extMapLinearEquiv r eModel) heExt_D c')
        (bottomLayerEquiv_map _ _ (extMapLinearEquiv r eModel) heExt_D heExt_x c') d
    rw [hconj_model]
    have h1y : 1 + (y - 1) = y := by abel
    have hD_y : extMap r (1 + (y - 1)) - 1 = extMap r y - 1 := by rw [h1y]
    have hbc_y := blockCount_extMap_permOp_prime (K := ZMod p) p hp_odd w r
    dsimp only at hbc_y
    by_cases hc1' : c' = 1
    · subst hc1'
      by_cases hdvd : p ∣ r
      · obtain ⟨n, hn⟩ := hdvd
        have hr_eq : r = n * p := by rw [hn, mul_comm]
        have hdiv : r / p = n := by rw [hr_eq, Nat.mul_div_cancel n hp.pos]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, ⟨n, hn⟩⟩ h), hdiv]
        subst hr_eq
        let sec : (Fin w → ZMod p) →ₗ[ZMod p] N :=
          { toFun := fun v x ↦ if x.2 = 0 then v x.1 else 0
            map_add' := fun u v ↦ funext fun x ↦ by
              change (if x.2 = 0 then u x.1 + v x.1 else 0) =
                (if x.2 = 0 then u x.1 else 0) + (if x.2 = 0 then v x.1 else 0)
              by_cases hx : x.2 = 0 <;> simp [hx]
            map_smul' := fun c v ↦ funext fun x ↦ by
              change (if x.2 = 0 then c * v x.1 else 0) = c * (if x.2 = 0 then v x.1 else 0)
              by_cases hx : x.2 = 0 <;> simp [hx] }
        have hsec_single : ∀ i : Fin w, sec (Pi.single i 1) = Pi.single (i, (0 : ZMod p)) 1 := by
          intro i; funext ⟨j, a⟩
          simp only [sec, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
          by_cases ha : a = 0
          · subst ha; simp
          · simp [ha]
        have hsec_comm : ∀ u : Fin w → ZMod p, sec (jordanBlock (ZMod p) w u) = xN (sec u) := by
          intro u; funext ⟨j, a⟩
          simp only [sec, xN, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
          have hjb : ∀ v : Fin w → ZMod p,
              jordanBlock (ZMod p) w v j =
                ∑ i : Fin w, v i * jordanBlock (ZMod p) w (Pi.single i 1) j := by
            intro v
            have hv : v = ∑ i : Fin w, v i • Pi.single i (1 : ZMod p) := by
              funext t; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hv, map_sum]
            simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
          by_cases ha : a = 0
          · subst ha; simp only [↓reduceIte]; rw [hjb u]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single (0 : ZMod p)]
            · simp only [↓reduceIte, Pi.single_eq_same, one_mul, mul_comm]
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [ha, ↓reduceIte]; symm
            refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
            by_cases hb : b = 0
            · subst hb; simp [Pi.single_eq_of_ne ha]
            · simp [hb]
        let Dnp := extMap (n * p) y - 1
        have hcomm_np : Commute Dnp (extMap (n * p) xN) := by
          have h := commute_extMap_diff hcomm_yx (n * p); rwa [h1y] at h
        let Θ : (⋀[ZMod p]^n (Fin w → ZMod p)) →ₗ[ZMod p] BottomLayer Dnp 1 :=
          (normWedgeLift p hp_odd y hy_p n).comp (exteriorPower.map n sec)
        have hΘ_inj : Function.Injective Θ :=
          normWedgeLift_comp_sec_injective p hp_odd w n σ (fun _ ↦ rfl) hσ_pow hσ_p hy_pow hy_p
            sec hsec_single
        have hfin_eq : finrank (ZMod p) (⋀[ZMod p]^n (Fin w → ZMod p)) =
            finrank (ZMod p) (BottomLayer Dnp 1) := by
          rw [exteriorPower.finrank_eq, finrank_fin_fun]
          have hbl := finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap (n * p) y) le_rfl
          rw [show Dnp = extMap (n * p) y - 1 from rfl, hbl, hbc_y.2]
          have hdvd' : p ∣ n * p := dvd_mul_left p n
          simp [hdvd', Nat.mul_div_cancel n hp.pos]
        let eΘ : (⋀[ZMod p]^n (Fin w → ZMod p)) ≃ₗ[ZMod p] BottomLayer Dnp 1 :=
          LinearEquiv.ofBijective Θ
            ⟨hΘ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΘ_inj⟩
        have heΘ_map : ∀ z, eΘ (extMap n (jordanBlock (ZMod p) w) z) =
            bottomLayerMap Dnp (extMap (n * p) xN) hcomm_np 1 (eΘ z) := fun z ↦
          normWedgeLift_comp_equivariant p hp_odd y xN hy_p hxy (jordanBlock (ZMod p) w) sec
            (fun u ↦ by rw [hsec_comm u, sub_self]; simp) n hcomm_np z
        rw [blockCount_bottomLayer_congr_ops hD_y rfl _ hcomm_np 1 d,
          ← blockCount_conj' _ _ eΘ heΘ_map d]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hdvd)]
        have hfin : finrank (ZMod p) (BottomLayer (extMap r (1 + (y - 1)) - 1) 1) = 0 := by
          have hbl := finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap r y) le_rfl
          rw [hD_y, hbl, hbc_y.2]; simp [hdvd]
        have _ : Subsingleton (BottomLayer (extMap r (1 + (y - 1)) - 1) 1) :=
          Module.finrank_zero_iff.mp hfin
        exact blockCount_of_subsingleton _ d
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hc1')]
      have hfin : finrank (ZMod p) (BottomLayer (extMap r (1 + (y - 1)) - 1) c') = 0 := by
        have hbl := finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap r y) hc1
        rw [hD_y, hbl]; exact hbc_y.1 c' hc1' (by omega)
      have _ : Subsingleton (BottomLayer (extMap r (1 + (y - 1)) - 1) c') :=
        Module.finrank_zero_iff.mp hfin
      exact blockCount_of_subsingleton _ d
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hjb_map : ∀ (n : ℕ) (i j : Fin n),
      φ (jordanBlock (ZMod p) n (Pi.single i 1) j) = jordanBlock K n (Pi.single i 1) j := by
    intro n i j
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
      LinearMap.pi_apply, map_add]
    congr 1
    · simp [Pi.single_apply, apply_ite φ]
    · split_ifs <;> simp [Pi.single_apply, apply_ite φ]
  have hone_map : ∀ (n : ℕ) (i j : Fin n),
      φ ((1 : Module.End (ZMod p) (Fin n → ZMod p)) (Pi.single i 1) j) =
        (1 : Module.End K (Fin n → K)) (Pi.single i 1) j := fun n i j ↦ by
    simp [Pi.single_apply, apply_ite φ]
  obtain ⟨AD₀, hAD₀, hADK⟩ :
      ∃ AD₀ : Matrix (Fin w × Fin p) (Fin w × Fin p) (ZMod p),
        AD₀.toLin' = prodFunOp 1 (jordanBlock (ZMod p) p) ∧
        (φ.mapMatrix AD₀).toLin' = prodFunOp 1 (jordanBlock K p) :=
    ⟨LinearMap.toMatrix' (prodFunOp (1 : Module.End (ZMod p) (Fin w → ZMod p))
        (jordanBlock (ZMod p) p)),
      by simp, mapMatrix_toMatrix'_prodFunOp p φ _ _ _ _ (hone_map w) (hjb_map p)⟩
  obtain ⟨Ax₀, hAx₀, hAxK⟩ :
      ∃ Ax₀ : Matrix (Fin w × Fin p) (Fin w × Fin p) (ZMod p),
        Ax₀.toLin' = prodFunOp (jordanBlock (ZMod p) w) 1 ∧
        (φ.mapMatrix Ax₀).toLin' = prodFunOp (jordanBlock K w) 1 :=
    ⟨LinearMap.toMatrix' (prodFunOp (jordanBlock (ZMod p) w)
        (1 : Module.End (ZMod p) (Fin p → ZMod p))),
      by simp, mapMatrix_toMatrix'_prodFunOp p φ _ _ _ _ (hjb_map w) (hone_map p)⟩
  obtain ⟨hLO, _⟩ : ∃ _ : LinearOrder (Fin w × Fin p), True :=
    ⟨LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective, trivial⟩
  have hcomm0 : Commute (LinearMap.lTensor (Fin w → ZMod p) (shift (ZMod p) p))
      (LinearMap.rTensor (Fin p → ZMod p) (jordanBlock (ZMod p) w)) := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    apply TensorProduct.ext'; intro a b; simp
  rw [blockCount_bottomLayer_extMap_tensor_prodFunOp p w r c' d hcomm]
  have hDK_eq : extMap r (1 + (prodFunOp (1 : Module.End K (Fin w → K))
      (jordanBlock K p) - 1)) - 1 = extMap r (φ.mapMatrix AD₀).toLin' - 1 := by
    rw [add_sub_cancel, hADK]
  have hxK_eq : extMap r (prodFunOp (jordanBlock K w) (1 : Module.End K (Fin p → K))) =
      extMap r (φ.mapMatrix Ax₀).toLin' := by rw [hAxK]
  have hD0_eq : extMap r (1 + (prodFunOp (1 : Module.End (ZMod p) (Fin w → ZMod p))
      (jordanBlock (ZMod p) p) - 1)) - 1 = extMap r AD₀.toLin' - 1 := by
    rw [add_sub_cancel, hAD₀]
  have hx0_eq : extMap r (prodFunOp (jordanBlock (ZMod p) w)
      (1 : Module.End (ZMod p) (Fin p → ZMod p))) = extMap r Ax₀.toLin' := by rw [hAx₀]
  have hcommK_mat : Commute (extMap r (φ.mapMatrix AD₀).toLin' - 1)
      (extMap r (φ.mapMatrix Ax₀).toLin') := by
    rw [← hDK_eq, ← hxK_eq]
    exact commute_extMap_diff (commute_prodFunOp_jordanBlock (R := K) p w) r
  have hcomm0_mat : Commute (extMap r AD₀.toLin' - 1) (extMap r Ax₀.toLin') := by
    rw [← hD0_eq, ← hx0_eq]
    exact commute_extMap_diff (commute_prodFunOp_jordanBlock (R := ZMod p) p w) r
  rw [blockCount_bottomLayer_congr_ops hDK_eq hxK_eq _ hcommK_mat c' d]
  have hbc_mat : blockCount (bottomLayerMap (extMap r (φ.mapMatrix AD₀).toLin' - 1)
      (extMap r (φ.mapMatrix Ax₀).toLin') hcommK_mat c') d =
      blockCount (bottomLayerMap (extMap r AD₀.toLin' - 1)
      (extMap r Ax₀.toLin') hcomm0_mat c') d :=
    @blockCount_bottomLayer_extMap_baseChange_matrix K _ p _ _ (Fin w × Fin p) _ hLO
      AD₀ Ax₀ r hcomm0_mat hcommK_mat c' hc1 d
  rw [hbc_mat,
    ← blockCount_bottomLayer_congr_ops hD0_eq hx0_eq
      (commute_extMap_diff (commute_prodFunOp_jordanBlock (R := ZMod p) p w) r) hcomm0_mat c' d,
    ← blockCount_bottomLayer_extMap_tensor_prodFunOp p w r c' d hcomm0, hzmod hcomm0]
  split_ifs with hcond
  · exact (blockCount_extMap_jordanBlock_eq_zmod (K := K) p w (r / p) d).symm
  · rfl

/-- Helper: `commutingCCPoly p (LinearMap.prodMap f₁ f₂) p` splits multiplicatively. -/
private lemma commutingCCPoly_prodMap {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {f₁ : Module.End K M₁} {f₂ : Module.End K M₂}
    (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) :
    commutingCCPoly p (LinearMap.prodMap f₁ f₂) p =
      commutingCCPoly p f₁ p * commutingCCPoly p f₂ p := by
  let toF : ((M₁ × M₂) ⊗[K] (Fin p → K)) →ₗ[K]
      ((M₁ ⊗[K] (Fin p → K)) × (M₂ ⊗[K] (Fin p → K))) :=
    (LinearMap.rTensor (Fin p → K) (LinearMap.fst K M₁ M₂)).prod
      (LinearMap.rTensor (Fin p → K) (LinearMap.snd K M₁ M₂))
  let invF : ((M₁ ⊗[K] (Fin p → K)) × (M₂ ⊗[K] (Fin p → K))) →ₗ[K]
      ((M₁ × M₂) ⊗[K] (Fin p → K)) :=
    (LinearMap.rTensor (Fin p → K) (LinearMap.inl K M₁ M₂)).coprod
      (LinearMap.rTensor (Fin p → K) (LinearMap.inr K M₁ M₂))
  let eDist : ((M₁ × M₂) ⊗[K] (Fin p → K)) ≃ₗ[K]
      ((M₁ ⊗[K] (Fin p → K)) × (M₂ ⊗[K] (Fin p → K))) :=
    LinearEquiv.ofLinearMap toF invF
      (by
        apply LinearMap.ext; rintro ⟨z₁, z₂⟩
        change (LinearMap.rTensor (Fin p → K) (LinearMap.fst K M₁ M₂)
              (LinearMap.rTensor (Fin p → K) (LinearMap.inl K M₁ M₂) z₁ +
                LinearMap.rTensor (Fin p → K) (LinearMap.inr K M₁ M₂) z₂),
            LinearMap.rTensor (Fin p → K) (LinearMap.snd K M₁ M₂)
              (LinearMap.rTensor (Fin p → K) (LinearMap.inl K M₁ M₂) z₁ +
                LinearMap.rTensor (Fin p → K) (LinearMap.inr K M₁ M₂) z₂)) = (z₁, z₂)
        have h1 : ∀ u : M₁ ⊗[K] (Fin p → K),
            (LinearMap.rTensor (Fin p → K) (LinearMap.fst K M₁ M₂)
                (LinearMap.rTensor (Fin p → K) (LinearMap.inl K M₁ M₂) u),
              LinearMap.rTensor (Fin p → K) (LinearMap.snd K M₁ M₂)
                (LinearMap.rTensor (Fin p → K) (LinearMap.inl K M₁ M₂) u)) = (u, 0) := fun u ↦ by
          induction u using TensorProduct.inductionOn with
          | tmul m v => simp
          | add a b ha hb =>
            have h := congrArg₂ (· + ·) ha hb
            simpa [map_add] using h
        have h2 : ∀ u : M₂ ⊗[K] (Fin p → K),
            (LinearMap.rTensor (Fin p → K) (LinearMap.fst K M₁ M₂)
                (LinearMap.rTensor (Fin p → K) (LinearMap.inr K M₁ M₂) u),
              LinearMap.rTensor (Fin p → K) (LinearMap.snd K M₁ M₂)
                (LinearMap.rTensor (Fin p → K) (LinearMap.inr K M₁ M₂) u)) = (0, u) := fun u ↦ by
          induction u using TensorProduct.inductionOn with
          | tmul m v => simp
          | add a b ha hb =>
            have h := congrArg₂ (· + ·) ha hb
            simpa [map_add] using h
        have h1' := h1 z₁; have h2' := h2 z₂
        rw [Prod.ext_iff] at h1' h2' ⊢
        dsimp only at h1' h2' ⊢
        rw [map_add, map_add, h1'.1, h1'.2, h2'.1, h2'.2, add_zero, zero_add]
        exact ⟨rfl, rfl⟩)
      (by
        apply TensorProduct.ext'; rintro ⟨m₁, m₂⟩ v
        change LinearMap.rTensor (Fin p → K) (LinearMap.inl K M₁ M₂)
            (LinearMap.rTensor (Fin p → K) (LinearMap.fst K M₁ M₂) ((m₁, m₂) ⊗ₜ[K] v)) +
          LinearMap.rTensor (Fin p → K) (LinearMap.inr K M₁ M₂)
            (LinearMap.rTensor (Fin p → K) (LinearMap.snd K M₁ M₂) ((m₁, m₂) ⊗ₜ[K] v)) =
          (m₁, m₂) ⊗ₜ[K] v
        simp only [LinearMap.rTensor_tmul, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearMap.inl_apply, LinearMap.inr_apply, ← TensorProduct.add_tmul, Prod.mk_add_mk,
          add_zero, zero_add])
  have hDM1 : (LinearMap.lTensor M₁ (shift K p)) ^ p = 0 := by
    have hpow : ∀ k, (LinearMap.lTensor M₁ (shift K p)) ^ k =
        LinearMap.lTensor M₁ (shift K p ^ k) := fun k ↦ by
      induction k with
      | zero => apply TensorProduct.ext'; intro a b; simp
      | succ k ih =>
        rw [pow_succ', pow_succ', ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.lTensor_comp]
    rw [hpow, shift_pow_self, LinearMap.lTensor_zero]
  have hDM2 : (LinearMap.lTensor M₂ (shift K p)) ^ p = 0 := by
    have hpow : ∀ k, (LinearMap.lTensor M₂ (shift K p)) ^ k =
        LinearMap.lTensor M₂ (shift K p ^ k) := fun k ↦ by
      induction k with
      | zero => apply TensorProduct.ext'; intro a b; simp
      | succ k ih =>
        rw [pow_succ', pow_succ', ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.lTensor_comp]
    rw [hpow, shift_pow_self, LinearMap.lTensor_zero]
  have hcomm1 : Commute (LinearMap.lTensor M₁ (shift K p)) (LinearMap.rTensor (Fin p → K) f₁) := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    apply TensorProduct.ext'; intro a b; simp
  have hcomm2 : Commute (LinearMap.lTensor M₂ (shift K p)) (LinearMap.rTensor (Fin p → K) f₂) := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    apply TensorProduct.ext'; intro a b; simp
  have hconj : commutingCCPoly p (LinearMap.prodMap f₁ f₂) p =
      sdimSPPoly p
        (LinearMap.prodMap (LinearMap.lTensor M₁ (shift K p)) (LinearMap.lTensor M₂ (shift K p)))
        (LinearMap.prodMap (LinearMap.rTensor (Fin p → K) f₁) (LinearMap.rTensor (Fin p → K) f₂))
        (commute_prodMap hcomm1 hcomm2) := by
    refine sdimSPPoly_conj p _ _ eDist (fun z ↦ ?_) (fun z ↦ ?_)
    · induction z using TensorProduct.inductionOn with
      | tmul pq v => rcases pq with ⟨m₁, m₂⟩; simp [eDist, toF]
      | add a b ha hb => simp [map_add, ha, hb]
    · induction z using TensorProduct.inductionOn with
      | tmul pq v => rcases pq with ⟨m₁, m₂⟩; simp [eDist, toF]
      | add a b ha hb => simp [map_add, ha, hb]
  rw [hconj, sdimSPPoly_prodMap p hp_odd hDM1 hDM2 hcomm1 hcomm2
    (isUnipotent_rTensor hf₁) (isUnipotent_rTensor hf₂)]
  rfl

/-- **Fact-check §3.1 (`(CC)` at `c = p` for every unipotent `A`)**
(`results/half-spin-oddp-kgen-phi-factcheck-extend.md` §3.1, `25a6757`):
for every odd prime `p`, field `K` of characteristic `p`, finite-dimensional `M`, and unipotent
`x : End K M`, `commutingCCPoly p x p = (sdimLambdaPoly p x) ^ p`. -/
theorem kgen_phi_factcheck_sec31_CC_c_eq_p [FiniteDimensional K M] (p : ℕ) [Fact p.Prime]
    [CharP K p] (hp_odd : Odd p) {x : Module.End K M} (hx : IsUnipotent x) :
    commutingCCPoly p x p = (sdimLambdaPoly p x) ^ p := by
  classical
  -- Reduce to a direct sum of Jordan blocks `∀ i : Fin k, Fin (d i) → K`.
  obtain ⟨k, d, e, hpos, he, hbc⟩ := exists_piMap_jordanBlock hx
  have hCC_conj : commutingCCPoly p x p =
      commutingCCPoly p (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)) p := by
    let eM := TensorProduct.congr e (LinearEquiv.refl K (Fin p → K))
    refine sdimSPPoly_conj p _ _ eM (fun z ↦ ?_) (fun z ↦ ?_)
    · induction z using TensorProduct.inductionOn with
      | tmul m v => simp [eM]
      | add a b ha hb => simp [map_add, ha, hb]
    · induction z using TensorProduct.inductionOn with
      | tmul m v => simp [eM, he]
      | add a b ha hb => simp [map_add, ha, hb]
  rw [hCC_conj, sdimLambdaPoly_conj p x _ e he]
  clear hx e hpos he hbc hCC_conj
  induction k with
  | zero =>
    have h0_cc : commutingCCPoly (K := K) p
        (LinearMap.piMap fun i : Fin 0 ↦ jordanBlock K (d i)) p = 1 := by
      ext j
      by_cases hj : j = 0
      · subst hj
        rw [commutingCCPoly, coeff_sdimSPPoly_eq_sdimSP,
          sdimSP_extMap_zero p _ _ (by
            rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
            apply TensorProduct.ext'; intro a c; simp),
          Polynomial.coeff_one_zero]
      · have hdim0 : finrank K ((∀ i : Fin 0, Fin (d i) → K) ⊗[K] (Fin p → K)) = 0 := by
          rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype, Finset.univ_eq_empty,
            Finset.sum_empty, zero_mul]
        rw [commutingCCPoly, coeff_sdimSPPoly_eq_sdimSP]
        have hfin_ext :
            finrank K (⋀[K]^j ((∀ i : Fin 0, Fin (d i) → K) ⊗[K] (Fin p → K))) = 0 := by
          rw [exteriorPower.finrank_eq, hdim0, Nat.choose_eq_zero_of_lt (by omega)]
        rw [sdimSP, Finset.sum_eq_zero (fun c _ ↦ by
          have : Subsingleton (⋀[K]^j ((∀ i : Fin 0, Fin (d i) → K) ⊗[K] (Fin p → K))) :=
            Module.finrank_zero_iff.mp hfin_ext
          have hfinL : finrank K (BottomLayer (extMap j
              (1 + LinearMap.lTensor (∀ i : Fin 0, Fin (d i) → K) (shift K p)) - 1) c) = 0 :=
            Module.finrank_zero_of_subsingleton
          simp [sdim, hfinL]), Polynomial.coeff_one]
        simp [hj]
    have h0_ls : sdimLambdaPoly (K := K) p
        (LinearMap.piMap fun i : Fin 0 ↦ jordanBlock K (d i)) = 1 := by
      rw [sdimLambdaPoly_piMap p hp_odd _ (fun i ↦ isUnipotent_jordanBlock K (d i))]
      simp
    rw [h0_cc, h0_ls, one_pow]
  | succ k ih =>
    let ePi : (∀ i : Fin (k + 1), Fin (d i) → K) ≃ₗ[K]
        ((Fin (d 0) → K) × (∀ i : Fin k, Fin (d i.succ) → K)) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        invFun := fun p' i ↦ Fin.cases p'.1 p'.2 i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hePi : ∀ v, ePi (LinearMap.piMap (fun i : Fin (k + 1) ↦ jordanBlock K (d i)) v) =
        LinearMap.prodMap (jordanBlock K (d 0))
          (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i.succ)) (ePi v) := fun _ ↦ rfl
    have hCC_split : commutingCCPoly (K := K) p
        (LinearMap.piMap fun i : Fin (k + 1) ↦ jordanBlock K (d i)) p =
        commutingCCPoly (K := K) p (jordanBlock K (d 0)) p *
        commutingCCPoly (K := K) p
          (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i.succ)) p := by
      have h1 : commutingCCPoly (K := K) p
          (LinearMap.piMap fun i : Fin (k + 1) ↦ jordanBlock K (d i)) p =
          commutingCCPoly (K := K) p (LinearMap.prodMap (jordanBlock K (d 0))
            (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i.succ))) p := by
        let eM := TensorProduct.congr ePi (LinearEquiv.refl K (Fin p → K))
        refine sdimSPPoly_conj p _ _ eM (fun z ↦ ?_) (fun z ↦ ?_)
        · induction z using TensorProduct.inductionOn with
          | tmul m v => simp [eM]
          | add a b ha hb => simp [map_add, ha, hb]
        · induction z using TensorProduct.inductionOn with
          | tmul m v =>
            simp only [eM, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
              LinearMap.rTensor_tmul]
            rw [hePi]
          | add a b ha hb => simp [map_add, ha, hb]
      have htail_unip : IsUnipotent
          (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i.succ)) := by
        refine ⟨∑ i : Fin k, d i.succ + 1, ?_⟩
        apply LinearMap.ext; intro v; funext i
        have hpow : ∀ (m : ℕ) (w : ∀ j : Fin k, Fin (d j.succ) → K),
            ((LinearMap.piMap (fun j : Fin k ↦ jordanBlock K (d j.succ)) - 1) ^ m) w i =
              (shift K (d i.succ) ^ m) (w i) := fun m ↦ by
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro w
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
            change (jordanBlock K (d i.succ) - 1)
              (((LinearMap.piMap (fun j : Fin k ↦ jordanBlock K (d j.succ)) - 1) ^ m) w i) = _
            rw [ihm, jordanBlock_sub_one]
        rw [hpow]
        have hge : d i.succ ≤ ∑ j : Fin k, d j.succ + 1 := by
          have hle : d i.succ ≤ ∑ j : Fin k, d j.succ :=
            Finset.single_le_sum (f := fun j : Fin k ↦ d j.succ)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        rw [show ∑ j : Fin k, d j.succ + 1 = (∑ j : Fin k, d j.succ + 1 - d i.succ) + d i.succ by
            omega, pow_add, shift_pow_self, mul_zero, LinearMap.zero_apply]
        rfl
      rw [h1, commutingCCPoly_prodMap p hp_odd (isUnipotent_jordanBlock K (d 0)) htail_unip]
    have hLS_split : sdimLambdaPoly (K := K) p
        (LinearMap.piMap fun i : Fin (k + 1) ↦ jordanBlock K (d i)) =
        sdimLambdaPoly (K := K) p (jordanBlock K (d 0)) *
        sdimLambdaPoly (K := K) p (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i.succ)) := by
      rw [sdimLambdaPoly_piMap p hp_odd _ (fun i ↦ isUnipotent_jordanBlock K (d i)),
        sdimLambdaPoly_piMap p hp_odd _ (fun i ↦ isUnipotent_jordanBlock K (d i.succ)),
        Fin.prod_univ_succ]
    have hsingle : commutingCCPoly (K := K) p (jordanBlock K (d 0)) p =
        (sdimLambdaPoly (K := K) p (jordanBlock K (d 0))) ^ p := by
      have hls_eq : sdimLambdaPoly (K := K) p (jordanBlock K (d 0)) =
          sdimLambdaPoly (K := ZMod p) p (jordanBlock (ZMod p) (d 0)) := by
        ext r
        rw [coeff_sdimLambdaPoly, coeff_sdimLambdaPoly]
        simp only [sdim, exteriorPower.finrank_eq, finrank_fin_fun,
          blockCount_extMap_jordanBlock_eq_zmod p (d 0) r]
      rw [commutingCCPoly_jordanBlock_eq_zmod p (d 0), hls_eq]
      exact commutingCCPoly_jordanBlock_p_zmod p hp_odd (d 0)
    rw [hCC_split, hLS_split, mul_pow, hsingle, ih (fun i ↦ d i.succ)]

end CoreBuildingBlocks

/-! ### 2. Palindromicity, Low/High `(CC)`, Theorem D, and Surviving Theorem E -/

section MainTheorems

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Helper: `(commutingCCPoly p x c).coeff j = 0` for `j > c * finrank K M`. -/
lemma coeff_commutingCCPoly_eq_zero_of_lt [FiniteDimensional K M] (p : ℕ)
    (x : Module.End K M) (c : ℕ) {j : ℕ} (hj : c * finrank K M < j) :
    (commutingCCPoly p x c).coeff j = 0 := by
  rw [commutingCCPoly, coeff_sdimSPPoly_eq_sdimSP]
  have hdim : finrank K (⋀[K]^j (M ⊗[K] (Fin c → K))) = 0 := by
    rw [exteriorPower.finrank_eq, Module.finrank_tensorProduct, Module.finrank_fin_fun]
    exact Nat.choose_eq_zero_of_lt (by rw [mul_comm]; exact hj)
  have _ : Subsingleton (⋀[K]^j (M ⊗[K] (Fin c → K))) := Module.finrank_zero_iff.mp hdim
  exact sdimSP_of_subsingleton p _ _ _

/-- Helper: `(sdimLambdaPoly p x).coeff j = 0` for `j > finrank K M`. -/
lemma coeff_sdimLambdaPoly_eq_zero_of_lt [FiniteDimensional K M] (p : ℕ)
    (x : Module.End K M) {j : ℕ} (hj : finrank K M < j) :
    (sdimLambdaPoly p x).coeff j = 0 := by
  rw [coeff_sdimLambdaPoly]
  exact sdim_eq_zero_of_inIp p fun d _ ↦ blockCount_extMap_of_finrank_lt x hj d

/-- Palindromicity of `sdimLambdaPoly p x`: `coeff (dim M - j) = coeff j`. -/
theorem sdimLambdaPoly_palindromic [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    {x : Module.End K M} (hx : IsUnipotent x) {j : ℕ} (hj : j ≤ finrank K M) :
    (sdimLambdaPoly p x).coeff (finrank K M - j) = (sdimLambdaPoly p x).coeff j := by
  rw [coeff_sdimLambdaPoly, coeff_sdimLambdaPoly]
  have hcompl := blockCount_extMap_compl hx (Nat.add_sub_of_le hj)
  exact sdim_eq_of_sameModIp p (isUnipotent_extMap p hx _) (isUnipotent_extMap p hx _)
    (fun d _ ↦ (hcompl d).symm)

/-- Palindromicity of `P ^ c` when `P` is palindromic of degree `d`. -/
private lemma pow_palindromic {R : Type*} [CommRing R] (P : R[X]) (d : ℕ)
    (hdeg : ∀ j, d < j → P.coeff j = 0) (hpal : ∀ j ≤ d, P.coeff (d - j) = P.coeff j) :
    ∀ c : ℕ, (∀ j, c * d < j → (P ^ c).coeff j = 0) ∧
      (∀ j ≤ c * d, (P ^ c).coeff (c * d - j) = (P ^ c).coeff j) := by
  intro c
  induction c with
  | zero =>
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [zero_mul] at hj
      rw [pow_zero, Polynomial.coeff_one]; simp [Nat.ne_of_gt hj]
    · simp only [zero_mul, Nat.le_zero] at hj; subst hj; simp
  | succ c ih =>
    have hmul_zero : ∀ j, (c + 1) * d < j → (P ^ (c + 1)).coeff j = 0 := fun j hj ↦ by
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases h1 : c * d < ab.1
      · rw [ih.1 ab.1 h1, zero_mul]
      · rw [hdeg ab.2 (by nlinarith), mul_zero]
    refine ⟨hmul_zero, fun j hj ↦ ?_⟩
    rw [pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    let S₁ := (Finset.antidiagonal ((c + 1) * d - j)).filter (fun ab ↦ ab.1 ≤ c * d ∧ ab.2 ≤ d)
    let S₂ := (Finset.antidiagonal j).filter (fun ab ↦ ab.1 ≤ c * d ∧ ab.2 ≤ d)
    have hfilter₁ : ∑ ab ∈ Finset.antidiagonal ((c + 1) * d - j),
          (P ^ c).coeff ab.1 * P.coeff ab.2 =
        ∑ ab ∈ S₁, (P ^ c).coeff ab.1 * P.coeff ab.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot ↦ ?_
      rw [Finset.mem_filter, not_and] at hnot
      have hfail := hnot hab
      by_cases h1 : ab.1 ≤ c * d
      · have h2 : d < ab.2 := by omega
        rw [hdeg ab.2 h2, mul_zero]
      · rw [ih.1 ab.1 (by omega), zero_mul]
    have hfilter₂ : ∑ ab ∈ Finset.antidiagonal j, (P ^ c).coeff ab.1 * P.coeff ab.2 =
        ∑ ab ∈ S₂, (P ^ c).coeff ab.1 * P.coeff ab.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot ↦ ?_
      rw [Finset.mem_filter, not_and] at hnot
      have hfail := hnot hab
      by_cases h1 : ab.1 ≤ c * d
      · have h2 : d < ab.2 := by omega
        rw [hdeg ab.2 h2, mul_zero]
      · rw [ih.1 ab.1 (by omega), zero_mul]
    rw [hfilter₁, hfilter₂]
    refine Finset.sum_bij (fun ab _ ↦ (c * d - ab.1, d - ab.2)) ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab ⊢
      have hcd : (c + 1) * d = c * d + d := by ring
      refine ⟨by dsimp only; omega, Nat.sub_le _ _, Nat.sub_le _ _⟩
    · intro ab₁ hab₁ ab₂ hab₂ heq
      rw [Finset.mem_filter] at hab₁ hab₂
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      exact Prod.ext (by omega) (by omega)
    · intro ab hab
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab
      have hcd : (c + 1) * d = c * d + d := by ring
      refine ⟨(c * d - ab.1, d - ab.2), ?_, Prod.ext (by omega) (by omega)⟩
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨by dsimp only; omega, Nat.sub_le _ _, Nat.sub_le _ _⟩
    · intro ab hab
      rw [Finset.mem_filter] at hab
      rw [ih.2 ab.1 hab.2.1, hpal ab.2 hab.2.2]

/-- Palindromicity of `ccExpectedPoly p x c`: `coeff (c * dim M - j) = coeff j`. -/
lemma ccExpectedPoly_palindromic [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    {x : Module.End K M} (hx : IsUnipotent x) (c : ℕ) {j : ℕ} (hj : j ≤ c * finrank K M) :
    (ccExpectedPoly p x c).coeff (c * finrank K M - j) = (ccExpectedPoly p x c).coeff j := by
  rw [coeff_ccExpectedPoly, coeff_ccExpectedPoly]
  have hpal := (pow_palindromic (sdimLambdaPoly p x) (finrank K M)
    (fun k hk ↦ coeff_sdimLambdaPoly_eq_zero_of_lt p x hk)
    (fun k hk ↦ sdimLambdaPoly_palindromic p hx hk) c).2 j hj
  rw [hpal]
  congr 1
  -- `(c - 1) * (c * d - j) ≡ (c - 1) * j (mod 2)` because `(c - 1) * c` is always even!
  have hmod : ((c - 1) * (c * finrank K M - j)) % 2 = ((c - 1) * j) % 2 := by
    have hev : Even ((c - 1) * c) := by
      rcases Nat.even_or_odd c with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨(c - 1) * t, by rw [ht]; ring⟩
      · have hsub : c - 1 = 2 * t := by omega
        exact ⟨t * c, by rw [hsub]; ring⟩
    obtain ⟨q, hq⟩ := hev
    have hmul : (c - 1) * (c * finrank K M - j) + (c - 1) * j = 2 * (q * finrank K M) := by
      have h1 : (c - 1) * (c * finrank K M - j) + (c - 1) * j = (c - 1) * (c * finrank K M) := by
        rw [← mul_add, Nat.sub_add_cancel hj]
      rw [h1, ← mul_assoc, hq]; ring
    omega
  have hpow2 : ∀ n : ℕ, (-1 : ZMod p) ^ n = (-1 : ZMod p) ^ (n % 2) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]; norm_num
  rw [hpow2 ((c - 1) * (c * finrank K M - j)), hpow2 ((c - 1) * j), hmod]

/-- Palindromicity of `commutingCCPoly p x c`: `coeff (c * dim M - j) = coeff j`. -/
lemma commutingCCPoly_palindromic [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    {x : Module.End K M} (hx : IsUnipotent x) {c : ℕ} (hcp : c ≤ p)
    {j : ℕ} (hj : j ≤ c * finrank K M) :
    (commutingCCPoly p x c).coeff (c * finrank K M - j) = (commutingCCPoly p x c).coeff j := by
  rw [commutingCCPoly, coeff_sdimSPPoly_eq_sdimSP, coeff_sdimSPPoly_eq_sdimSP]
  have hfin : finrank K (M ⊗[K] (Fin c → K)) = c * finrank K M := by
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, mul_comm]
  have hD : (LinearMap.lTensor M (shift K c)) ^ p = 0 := by
    have hlpow : ∀ t, (LinearMap.lTensor M (shift K c)) ^ t =
        LinearMap.lTensor M (shift K c ^ t) := fun t ↦ by
      induction t with
      | zero => ext u w; simp
      | succ t iht => ext u w; simp [pow_succ, Module.End.mul_apply, iht]
    rw [hlpow, show p = c + (p - c) by omega, pow_add, shift_pow_self, zero_mul,
      LinearMap.lTensor_zero]
  have hcomm : Commute (LinearMap.lTensor M (shift K c)) (LinearMap.rTensor (Fin c → K) x) := by
    rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a b; simp
  have hx' : IsUnipotent (LinearMap.rTensor (Fin c → K) x) :=
    IsUnipotent.tensorMap hx (isUnipotent_one (K := K))
  have hdual := sdimSP_extMap_compl p hD hcomm hx' (j := j) (by rwa [hfin])
  generalize finrank K (M ⊗[K] (Fin c → K)) = N at hfin hdual
  subst hfin
  exact hdual

/-- **Low/High-Degree `(CC)` (`ar-referee.md` §3.4, `4e66299`)**:
for every odd prime `p`, field `K` of characteristic `p`, finite-dimensional `M`, unipotent
`x : End K M`, `1 ≤ c ≤ p`, and every degree `j` outside `[p, c * dim M - p]`
(i.e. `j < p` or `c * dim M - p < j`), `(CC)` holds in degree `j`. -/
theorem ar_referee_sec34_CC_low_high [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {x : Module.End K M} (hx : IsUnipotent x)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) {j : ℕ}
    (hj : j < p ∨ c * finrank K M - p < j) :
    (commutingCCPoly p x c).coeff j = (ccExpectedPoly p x c).coeff j := by
  rcases hj with hlow | hhigh
  · exact commutingCCPoly_coeff_lt_prime p hp_odd hx hc1 hcp hlow
  · by_cases hle : j ≤ c * finrank K M
    · have hj' : c * finrank K M - j < p := by omega
      have h1 := commutingCCPoly_palindromic p hx hcp (j := c * finrank K M - j) (Nat.sub_le _ _)
      have h2 := ccExpectedPoly_palindromic p hx c (j := c * finrank K M - j) (Nat.sub_le _ _)
      have hsub : c * finrank K M - (c * finrank K M - j) = j := Nat.sub_sub_self hle
      rw [hsub] at h1 h2
      rw [h1, h2]
      exact commutingCCPoly_coeff_lt_prime p hp_odd hx hc1 hcp hj'
    · rw [coeff_commutingCCPoly_eq_zero_of_lt p x c (by omega), coeff_ccExpectedPoly]
      have h0 := (pow_palindromic (sdimLambdaPoly p x) (finrank K M)
        (fun k hk ↦ coeff_sdimLambdaPoly_eq_zero_of_lt p x hk)
        (fun k hk ↦ sdimLambdaPoly_palindromic p hx hk) c).1 j (by omega)
      rw [h0, mul_zero]

/-- **Full `(CC)` when `c * dim M < 2 * p` (`ar-referee.md` §3.4, `4e66299`)**:
whenever `1 ≤ c ≤ p` and `c * dim M < 2 * p`, `(CC)` holds in EVERY degree. -/
theorem ar_referee_sec34_CC_lt_two_mul [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {x : Module.End K M} (hx : IsUnipotent x)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) (hdim : c * finrank K M < 2 * p) :
    commutingCCPoly p x c = ccExpectedPoly p x c := by
  ext j
  exact ar_referee_sec34_CC_low_high p hp_odd hx hc1 hcp (by omega)

/-- **Theorem D (`kgen-phi-extend.md` §5, `25a6757`; verified in `ar-referee.md` §5, `4e66299`)**:
for every odd prime `p`, field `K` of characteristic `p`, `i ≥ 1`, and `1 ≤ r ≤ p - 1`,
`Q3a` holds at `(p^i, r)` and `qPoly K p r = (sdimLambdaPoly p (jordanBlock K r)).comp (-X) ^ 2`. -/
theorem kgen_phi_theoremD (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i r : ℕ} (hi : 1 ≤ i) (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) :
    qPoly K p r = (sdimLambdaPoly (K := K) p (jordanBlock K r)).comp (-X) ^ 2 ∧
    Q3aHolds K p i r := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hQ : qPoly K p r = (sdimLambdaPoly (K := K) p (jordanBlock K r)).comp (-X) ^ 2 := by
    rw [qPoly, ← ccExpectedPoly_two]
    exact ar_referee_sec34_CC_lt_two_mul p hp_odd (isUnipotent_jordanBlock K r)
      (by omega : 1 ≤ 2) (by omega : 2 ≤ p) (by rw [finrank_fin_fun]; omega)
  refine ⟨hQ, ?_⟩
  have hrle : r ≤ p ^ i := by
    have h1 : p ≤ p ^ i := by simpa using Nat.pow_le_pow_right hp.pos hi
    omega
  exact (kgen_phi_corollaryC_Q3a (K := K) p hp_odd hi hr1 hrle).2.mpr hQ

/-- **Unconditional `(Λ-sdim)` (and its odd companion) for all `m < 2 * p`**
(`kgen-phi-extend.md` §5, `ar-referee.md` §3.4):
for every odd prime `p`, field `K` of characteristic `p`, and EVERY `m < 2 * p` (even or odd),
`HasLambdaSdim p (jordanBlock K m)`. -/
theorem lambda_sdim_unconditional_lt_two_mul (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {m : ℕ} (hm : m < 2 * p) :
    HasLambdaSdim p (jordanBlock K m) := by
  refine hasLambdaSdim_of_hasParity p fun r ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    cases r with
    | zero =>
      intro c _ hne; rw [blockCount_extMap_zero] at hne
      have : c = 1 := by by_contra h; simp [h] at hne
      rw [this]
    | succ r =>
      exact hasParity_of_inIp (fun c _ ↦
        blockCount_extMap_of_finrank_lt (jordanBlock K 0) (by simp) c) _
  · by_cases hrm : r ≤ m
    · by_cases hrp : r < p
      · exact solve_prop64 p hp_odd (by omega) hrp
      · exact solve_cor65 p hp_odd (by omega) hrm (by omega)
    · exact hasParity_of_inIp (fun c _ ↦
        blockCount_extMap_of_finrank_lt (jordanBlock K m) (by rw [finrank_fin_fun]; omega) c) _

/-- **Fact-check §3.2 (`Q3a` for `r = p` at every `i ≥ 1`)**
(`results/half-spin-oddp-kgen-phi-factcheck-extend.md` §3.2, `25a6757`):
for every odd prime `p`, field `K` of characteristic `p`, and `i ≥ 1`, `Q3a` holds at `(p^i, p)`. -/
theorem kgen_phi_factcheck_sec32_Q3a_r_eq_p (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) :
    qPoly K p p = (sdimLambdaPoly (K := K) p (jordanBlock K p)).comp (-X) ^ 2 ∧
    Q3aHolds K p i p := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have h2p : HasLambdaSdim (K := K) p (jordanBlock K (2 * p)) := by
    have h := hasLambdaSdim_of_hasParity (K := K) p (m := p ^ 1 * 2)
      (theorem3_prime_pow_mul p hp_odd (by omega : 1 ≤ 2) (by omega : 2 < p) 1)
    rwa [pow_one, mul_comm] at h
  have hp_ls : HasLambdaSdim (K := K) p (jordanBlock K p) :=
    lambda_sdim_unconditional_lt_two_mul p hp_odd (by omega)
  have h0_ls : sdimLambdaPoly (K := K) p (jordanBlock K 0) = 1 := by
    have h0 := lambda_sdim_unconditional_lt_two_mul (K := K) p hp_odd (m := 0) (by omega)
    dsimp only [HasLambdaSdim] at h0; simpa using h0
  have hQ : qPoly K p p = (sdimLambdaPoly (K := K) p (jordanBlock K p)).comp (-X) ^ 2 := by
    have hC := (kgen_phi_corollaryC_Q3a (K := K) p hp_odd (i := 1) le_rfl (r := p) (by omega)
      (by rw [pow_one])).1
    rw [pow_one, Nat.sub_self, show p + p = 2 * p by omega, h0_ls, one_mul] at hC
    rw [← hC]
    dsimp only [HasLambdaSdim] at h2p hp_ls
    rw [finrank_fin_fun] at h2p hp_ls
    have hsign_2p : (-1 : ZMod p) ^ (2 * p + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hsign_p : (-1 : ZMod p) ^ (p + 1) = 1 := by
      have hev : Even (p + 1) := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t + 1, by omega⟩
      exact hev.neg_one_pow
    rw [h2p, hp_ls, hsign_2p, hsign_p]
    simp only [map_neg, map_one, neg_mul, one_mul, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp, ← pow_mul, mul_comm p 2]
  refine ⟨hQ, ?_⟩
  have hple : p ≤ p ^ i := by simpa using Nat.pow_le_pow_right hp.pos hi
  exact (kgen_phi_corollaryC_Q3a (K := K) p hp_odd hi (by omega) hple).2.mpr hQ

/-- Helper: algebraic identity combining `(1 + (-1)^(s - b + 1) * (-1)^(a + 1) * X)^(a * (s - b))`
and `(1 + (-1)^(b + 1) * (-1)^a * X)^((a + 1) * b)` into `(1 + (-1)^(a*s + b + 1) * X)^(a*s + b)`
for odd `s`. -/
private lemma lambda_sdim_combine_poly (p : ℕ) {s a b : ℕ} (hs_odd : Odd s) (hbs : b ≤ s) :
    ((1 + C ((-1 : ZMod p) ^ (s - b + 1)) * X) ^ (s - b)).comp (if Even a then -X else X) ^ a *
      ((1 + C ((-1 : ZMod p) ^ (b + 1)) * X) ^ b).comp (if Even (a + 1) then -X else X) ^ (a + 1) =
    (1 + C ((-1 : ZMod p) ^ (a * s + b + 1)) * X) ^ (a * s + b) := by
  have hcomp_sign : ∀ (k e : ℕ),
      ((1 + C ((-1 : ZMod p) ^ (k + 1)) * X) ^ k).comp (if Even e then -X else X) =
        (1 + C ((-1 : ZMod p) ^ (k + e)) * X) ^ k := fun k e ↦ by
    rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp]
    by_cases he : Even e
    · simp only [he, ↓reduceIte, Polynomial.X_comp, mul_neg, ← neg_mul, ← map_neg]
      congr 3
      obtain ⟨t, ht⟩ := he
      rw [ht, pow_add, pow_add, pow_one, show t + t = 2 * t by omega, pow_mul]; norm_num
    · simp only [he, ↓reduceIte, Polynomial.X_comp]
      congr 3
      obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp he
      rw [ht, pow_add, pow_add, pow_one, pow_add, pow_mul]; norm_num
  rw [hcomp_sign (s - b) a, hcomp_sign b (a + 1), ← pow_mul, ← pow_mul]
  have hpow2 : ∀ n : ℕ, (-1 : ZMod p) ^ n = (-1 : ZMod p) ^ (n % 2) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]; norm_num
  have hs1 : s % 2 = 1 := by obtain ⟨t, ht⟩ := hs_odd; omega
  have hmod1 : (s - b + a) % 2 = (a * s + b + 1) % 2 := by
    obtain ⟨t, ht⟩ := hs_odd
    have hmul : a * s = 2 * (a * t) + a := by rw [ht]; ring
    omega
  have hmod2 : (b + (a + 1)) % 2 = (a * s + b + 1) % 2 := by
    obtain ⟨t, ht⟩ := hs_odd
    have hmul : a * s = 2 * (a * t) + a := by rw [ht]; ring
    omega
  rw [hpow2 (s - b + a), hpow2 (b + (a + 1)), hpow2 (a * s + b + 1), hmod1, hmod2, ← pow_add]
  congr 1
  have hmul_sub : (s - b) * a + b * (a + 1) = a * s + b := by
    have h1 : (s - b) * a + b * a = s * a := by rw [← add_mul, Nat.sub_add_cancel hbs]
    nlinarith
  exact hmul_sub

/-- **Surviving Theorem E (`ar-referee.md` §3.4, `4e66299`)**:
for every odd prime `p`, field `K` of characteristic `p`, and `m = a * p + b` (`1 ≤ a ≤ p - 1`,
`1 ≤ b ≤ p - 1`), if both factors `(p - b, a)` and `(b, a + 1)` lie in the proved `(CC)` range
(`d * c < 2 * p ∨ c = 1 ∨ c = p`), then `HasLambdaSdim p (jordanBlock K (a * p + b))`. -/
theorem ar_referee_sec34_surviving_thmE (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {a b : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p - 1) (hb1 : 1 ≤ b) (hbp : b ≤ p - 1)
    (hfac1 : a * (p - b) < 2 * p ∨ a = 1)
    (hfac2 : (a + 1) * b < 2 * p ∨ a + 1 = p) :
    HasLambdaSdim (K := K) p (jordanBlock K (a * p + b)) := by
  have hp : p.Prime := Fact.out
  dsimp only [HasLambdaSdim]
  rw [finrank_fin_fun]
  have hC := kgen_phi_corollaryC (K := K) p hp_odd (i := 1) le_rfl ha1 hap hb1
    (by rw [pow_one]; omega)
  dsimp only at hC
  rw [pow_one] at hC
  rw [hC]
  have hcc1 : commutingCCPoly (K := K) p (jordanBlock K (p - b)) a =
      ccExpectedPoly (K := K) p (jordanBlock K (p - b)) a := by
    rcases hfac1 with hlt | rfl
    · exact ar_referee_sec34_CC_lt_two_mul p hp_odd (isUnipotent_jordanBlock K (p - b))
        ha1 (by omega) (by rw [finrank_fin_fun]; exact hlt)
    · rw [ccExpectedPoly_one]
      exact sdimSPPoly_outer_one p hp_odd (isUnipotent_jordanBlock K (p - b))
  have hcc2 : commutingCCPoly (K := K) p (jordanBlock K b) (a + 1) =
      ccExpectedPoly (K := K) p (jordanBlock K b) (a + 1) := by
    rcases hfac2 with hlt | hEq
    · exact ar_referee_sec34_CC_lt_two_mul p hp_odd (isUnipotent_jordanBlock K b)
        (by omega) (by omega) (by rw [finrank_fin_fun]; exact hlt)
    · rw [hEq, ccExpectedPoly_of_odd p _ hp_odd]
      exact kgen_phi_factcheck_sec31_CC_c_eq_p p hp_odd (isUnipotent_jordanBlock K b)
  rw [hcc1, hcc2, ccExpectedPoly, ccExpectedPoly]
  have hls1 := lambda_sdim_unconditional_lt_two_mul (K := K) p hp_odd (m := p - b) (by omega)
  have hls2 := lambda_sdim_unconditional_lt_two_mul (K := K) p hp_odd (m := b) (by omega)
  dsimp only [HasLambdaSdim] at hls1 hls2
  rw [finrank_fin_fun] at hls1 hls2
  rw [hls1, hls2]
  exact lambda_sdim_combine_poly p hp_odd (by omega)

/-- **Fact-check §3.1 (`p = 3` equivalence with `Q3a`)**
(`results/half-spin-oddp-kgen-phi-factcheck-extend.md` §3.1, `25a6757`):
at `p = 3`, `(Λ-sdim)` (with its odd companion) for all `m ≤ 3^N` is equivalent to `Q3a` for all
`(i, r)` with `1 ≤ i < N` and `1 ≤ r ≤ 3^i`. -/
theorem kgen_phi_factcheck_sec31_p3_equiv [CharP K 3] (N : ℕ) :
    (∀ m ≤ 3 ^ N, HasLambdaSdim (K := K) 3 (jordanBlock K m)) ↔
      (∀ i, 1 ≤ i → i < N → ∀ r, 1 ≤ r → r ≤ 3 ^ i → Q3aHolds K 3 i r) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3_odd : Odd 3 := ⟨1, rfl⟩
  constructor
  · intro hAll i hi hiN r hr1 hrs
    dsimp only [Q3aHolds]
    have hpow_le : 3 ^ i * 3 ≤ 3 ^ N := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hls_add := hAll (3 ^ i + r) (by omega)
    have hls_sub := hAll (3 ^ i - r) (by omega)
    have hls_r := hAll r (by omega)
    dsimp only [HasLambdaSdim] at hls_add hls_sub hls_r
    rw [finrank_fin_fun] at hls_add hls_sub hls_r
    rw [hls_add, hls_sub, hls_r]
    have hcomb := lambda_sdim_combine_poly 3 (s := 3 ^ i) (a := 1) (b := r) (h3_odd.pow) hrs
    simp only [one_mul, show ¬ Even 1 by decide, ↓reduceIte, Polynomial.comp_X, pow_one,
      show Even (1 + 1) by decide] at hcomb
    exact hcomb.symm
  · intro hQ3a
    induction N with
    | zero =>
      intro m hm
      rw [pow_zero] at hm
      exact lambda_sdim_unconditional_lt_two_mul 3 h3_odd (by omega)
    | succ N ih =>
      have ih' := ih (fun i hi hiN r hr1 hrs ↦ hQ3a i hi (by omega) r hr1 hrs)
      intro m hm
      by_cases hm1 : m ≤ 3 ^ N
      · exact ih' m hm1
      · by_cases hN0 : N = 0
        · subst hN0; rw [pow_one] at hm
          exact lambda_sdim_unconditional_lt_two_mul 3 h3_odd (by omega)
        · have hN1 : 1 ≤ N := by omega
          by_cases hm2 : m ≤ 2 * 3 ^ N
          · set r := m - 3 ^ N
            have hm_eq : m = 3 ^ N + r := by omega
            have hr1 : 1 ≤ r := by omega
            have hrs : r ≤ 3 ^ N := by omega
            rw [hm_eq]
            dsimp only [HasLambdaSdim]; rw [finrank_fin_fun]
            rw [hQ3a N hN1 (Nat.lt_succ_self N) r hr1 hrs]
            have hls_sub := ih' (3 ^ N - r) (Nat.sub_le _ _)
            have hls_r := ih' r hrs
            dsimp only [HasLambdaSdim] at hls_sub hls_r
            rw [finrank_fin_fun] at hls_sub hls_r
            rw [hls_sub, hls_r]
            have hcomb := lambda_sdim_combine_poly 3 (s := 3 ^ N) (a := 1) (b := r)
              (h3_odd.pow) hrs
            simp only [one_mul, show ¬ Even 1 by decide, ↓reduceIte, Polynomial.comp_X, pow_one,
              show Even (1 + 1) by decide] at hcomb
            exact hcomb
          · set r := m - 2 * 3 ^ N
            have hm_eq : m = 2 * 3 ^ N + r := by omega
            have hr1 : 1 ≤ r := by omega
            have hrs : r ≤ 3 ^ N := by rw [pow_succ'] at hm; omega
            rw [hm_eq]
            dsimp only [HasLambdaSdim]; rw [finrank_fin_fun]
            have hC := kgen_phi_corollaryC (K := K) 3 h3_odd hN1 (k := 2) (by omega) (by omega)
              hr1 hrs
            dsimp only at hC
            rw [hC, kgen_phi_factcheck_sec31_CC_c_eq_p 3 h3_odd (isUnipotent_jordanBlock K r)]
            have hq_sr : commutingCCPoly (K := K) 3 (jordanBlock K (3 ^ N - r)) 2 =
                (sdimLambdaPoly (K := K) 3 (jordanBlock K (3 ^ N - r))).comp (-X) ^ 2 := by
              by_cases hsr0 : 3 ^ N - r = 0
              · rw [hsr0]
                have h0_cc : commutingCCPoly (K := K) 3 (jordanBlock K 0) 2 = 1 := by
                  ext j
                  by_cases hj : j = 0
                  · subst hj
                    rw [commutingCCPoly, coeff_sdimSPPoly_eq_sdimSP,
                      sdimSP_extMap_zero 3 _ _ (by
                        rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a c; simp),
                      Polynomial.coeff_one_zero]
                  · rw [coeff_commutingCCPoly_eq_zero_of_lt 3 _ 2 (by rw [finrank_fin_fun]; omega),
                      Polynomial.coeff_one]
                    simp [hj]
                have h0_ls : sdimLambdaPoly (K := K) 3 (jordanBlock K 0) = 1 := by
                  have h0 := ih' 0 (Nat.zero_le _)
                  dsimp only [HasLambdaSdim] at h0; simpa using h0
                rw [h0_cc, h0_ls]; simp
              · exact (kgen_phi_corollaryC_Q3a (K := K) 3 h3_odd hN1 (by omega)
                  (Nat.sub_le _ _)).2.mp (hQ3a N hN1 (Nat.lt_succ_self N) (3 ^ N - r) (by omega)
                    (Nat.sub_le _ _))
            rw [hq_sr]
            have hls_sub := ih' (3 ^ N - r) (Nat.sub_le _ _)
            have hls_r := ih' r hrs
            dsimp only [HasLambdaSdim] at hls_sub hls_r
            rw [finrank_fin_fun] at hls_sub hls_r
            rw [hls_sub, hls_r]
            have hcomb := lambda_sdim_combine_poly 3 (s := 3 ^ N) (a := 2) (b := r)
              (h3_odd.pow) hrs
            simp only [show Even 2 by decide, show ¬ Even (2 + 1) by decide, ↓reduceIte,
              Polynomial.comp_X] at hcomb
            exact hcomb

/-- **Level `(p, 2)` Top-Chain Formula (`level72-check.md` §2 `m ≥ 43`, `88c314b` / `a392de0`)**:
for every odd prime `p`, field `K` of characteristic `p`, and `1 ≤ b ≤ p - 1`,
`sdim p (Λ^p J_{(p-1)*p + b}) = sdimNat p b + sdimSP p (Λ^p(J_{p-b} ⊠ J_{p-1}))`. -/
theorem level72_check_top_chain (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {b : ℕ} (hb1 : 1 ≤ b) (hbp : b ≤ p - 1) :
    sdim p (extMap p (jordanBlock K ((p - 1) * p + b))) =
      sdimNat p b +
        sdimSP p (extMap p (1 + LinearMap.lTensor (Fin (p - b) → K) (shift K (p - 1))) - 1)
          (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K (p - b))))
          (commute_extMap_diff (by
            rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a c; simp) p) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hC := kgen_phi_corollaryC (K := K) p hp_odd (i := 1) le_rfl (k := p - 1)
    (by omega) le_rfl hb1 (by rw [pow_one]; omega)
  dsimp only at hC
  rw [pow_one, show p - 1 + 1 = p by omega,
    kgen_phi_factcheck_sec31_CC_c_eq_p p hp_odd (isUnipotent_jordanBlock K b)] at hC
  have hcoeff := congrArg (fun f : (ZMod p)[X] ↦ f.coeff p) hC
  rw [coeff_sdimLambdaPoly, Polynomial.coeff_mul] at hcoeff
  rw [hcoeff]
  -- Compute `(sdimLambdaPoly p (jordanBlock K b) ^ p).coeff j` for `0 ≤ j ≤ p`:
  -- `1` at `j = 0`, `sdimNat p b` at `j = p`, and `0` for `0 < j < p`.
  have hPpow : (sdimLambdaPoly (K := K) p (jordanBlock K b)) ^ p =
      ∑ r ∈ Finset.range (b + 1),
        C ((sdimLambdaPoly (K := K) p (jordanBlock K b)).coeff r) * X ^ (p * r) := by
    have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → (ZMod p)[X]),
        (∑ r ∈ s, f r) ^ p = ∑ r ∈ s, f r ^ p := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [zero_pow hp.ne_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
    conv_lhs => dsimp only [sdimLambdaPoly]; rw [finrank_fin_fun]
    rw [hsum_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm r p, coeff_sdimLambdaPoly]
    have hpow_card : ∀ a : ZMod p, a ^ p = a := fun a ↦ by
      rw [← ZMod.natCast_zmod_val a]
      induction a.val with
      | zero => simp [zero_pow hp.ne_zero]
      | succ n ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
    rw [hpow_card]
  have hPcoeff : ∀ j ≤ p, ((sdimLambdaPoly (K := K) p (jordanBlock K b)) ^ p).coeff j =
      if j = 0 then 1 else if j = p then sdimNat p b else 0 := fun j hj ↦ by
    rw [hPpow, Polynomial.finsetSum_coeff]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp only [mul_zero, pow_zero, mul_one, Polynomial.coeff_C_zero, coeff_sdimLambdaPoly,
          extMap_zero, sdim_one, exteriorPower.finrank_eq, Nat.choose_zero_right, Nat.cast_one]
      · intro r _ hr0
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : 0 ≠ p * r := (mul_ne_zero hp.ne_zero hr0).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · by_cases hjp : j = p
      · rw [hjp]
        simp only [hp.ne_zero, ↓reduceIte]
        rw [Finset.sum_eq_single 1]
        · rw [mul_one, Polynomial.coeff_C_mul_X_pow, coeff_sdimLambdaPoly]
          simp only [↓reduceIte]
          have he1 : ∃ e : (⋀[K]^1 (Fin b → K)) ≃ₗ[K] (Fin b → K),
              ∀ v, e (extMap 1 (jordanBlock K b) v) = jordanBlock K b (e v) := by
            let alt : AlternatingMap K (Fin b → K) (Fin b → K) (Fin 1) :=
              { toFun := fun v ↦ v 0
                map_update_add' := fun _ i _ _ ↦ by fin_cases i; simp
                map_update_smul' := fun _ i _ _ ↦ by fin_cases i; simp
                map_eq_zero_of_eq' := fun _ i j _ h ↦ absurd (Subsingleton.elim i j) h }
            let toF := exteriorPower.alternatingMapLinearEquiv alt
            let invF : (Fin b → K) →ₗ[K] (⋀[K]^1 (Fin b → K)) :=
              { toFun := fun x ↦ exteriorPower.ιMulti K 1 (fun _ ↦ x)
                map_add' := fun x y ↦ by
                  have h := (exteriorPower.ιMulti K 1 (M := Fin b → K)).map_update_add
                    (fun _ ↦ x) 0 x y
                  have hu1 : Function.update (fun _ : Fin 1 ↦ x) 0 (x + y) = fun _ ↦ x + y := by
                    funext i; fin_cases i; simp
                  have hu2 : Function.update (fun _ : Fin 1 ↦ x) 0 x = fun _ ↦ x := by
                    funext i; fin_cases i; simp
                  have hu3 : Function.update (fun _ : Fin 1 ↦ x) 0 y = fun _ ↦ y := by
                    funext i; fin_cases i; simp
                  rw [hu1, hu2, hu3] at h; exact h
                map_smul' := fun c x ↦ by
                  have h := (exteriorPower.ιMulti K 1 (M := Fin b → K)).map_update_smul
                    (fun _ ↦ x) 0 c x
                  have hu1 : Function.update (fun _ : Fin 1 ↦ x) 0 (c • x) = fun _ ↦ c • x := by
                    funext i; fin_cases i; simp
                  have hu2 : Function.update (fun _ : Fin 1 ↦ x) 0 x = fun _ ↦ x := by
                    funext i; fin_cases i; simp
                  rw [hu1, hu2] at h; exact h }
            have hlr : toF.comp invF = LinearMap.id := by
              apply LinearMap.ext; intro x
              simp [toF, invF, alt]
            have hrl : invF.comp toF = LinearMap.id := by
              apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f ↦ ?_
              simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
                LinearMap.id_apply, toF, invF, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
                alt, AlternatingMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
              congr 1; funext i; fin_cases i; rfl
            refine ⟨LinearEquiv.ofLinearMap toF invF hlr hrl, fun v ↦ ?_⟩
            have hlin : toF.comp (extMap 1 (jordanBlock K b)) = (jordanBlock K b).comp toF := by
              apply exteriorPower.linearMap_ext; refine AlternatingMap.ext fun f ↦ ?_
              simp [toF, extMap, alt]
            exact LinearMap.congr_fun hlin v
          obtain ⟨e, he⟩ := he1
          rw [OddPBarrier.sdim_conj p _ _ e he, sdimNat_eq_sdim_jordanBlock (K := K) p hb1]
        · intro r _ hr1
          rw [Polynomial.coeff_C_mul_X_pow]
          have hne : p ≠ p * r := by
            intro heq
            have h1 : 1 * p = r * p := by linarith
            exact hr1 (Nat.eq_of_mul_eq_mul_right hp.pos h1.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · simp only [hj0, hjp, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : j ≠ p * r := by
          intro heq
          rcases r with _ | _ | r
          · omega
          · omega
          · nlinarith
        simp [hne]
  -- Evaluate the convolution at `p`: only `(0, p)` and `(p, 0)` survive!
  have hkeep : ∑ ab ∈ Finset.antidiagonal p,
        (commutingCCPoly (K := K) p (jordanBlock K (p - b)) (p - 1)).coeff ab.1 *
          ((sdimLambdaPoly (K := K) p (jordanBlock K b)) ^ p).coeff ab.2 =
      (commutingCCPoly (K := K) p (jordanBlock K (p - b)) (p - 1)).coeff 0 * sdimNat p b +
      (commutingCCPoly (K := K) p (jordanBlock K (p - b)) (p - 1)).coeff p * 1 := by
    have hpair : ({(0, p), (p, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal p := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Finset.mem_antidiagonal]
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; dsimp at this; omega),
        hPcoeff p le_rfl, hPcoeff 0 (Nat.zero_le _)]
      simp [hp.ne_zero]
    · intro ab hab hnot
      have hsum := Finset.mem_antidiagonal.mp hab
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hne0 : ab.2 ≠ 0 := fun h ↦ hnot.2 (Prod.ext (by omega) h)
      have hnep : ab.2 ≠ p := fun h ↦ hnot.1 (Prod.ext (by omega) h)
      rw [hPcoeff ab.2 (by omega)]
      simp [hne0, hnep]
  rw [hkeep]
  have hc0 : (commutingCCPoly (K := K) p (jordanBlock K (p - b)) (p - 1)).coeff 0 = 1 := by
    rw [commutingCCPoly, coeff_sdimSPPoly_eq_sdimSP, sdimSP_extMap_zero p _ _ (by
      rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a c; simp)]
  rw [hc0, one_mul, mul_one, commutingCCPoly, coeff_sdimSPPoly_eq_sdimSP]

end MainTheorems

/-! ### 3. Abstract Lemma M and Counterexample to General `(SPLIT)` (`ar-referee.md` §§3.1, 3.3) -/

section LemmaMAndSplitCounterexample

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **Lemma M (`ar-referee.md` §3.1, `4e66299`)**:
for any commuting pair `(D, x)` on `M` with `D^p = 0`, suppose `M|_P` decomposes via
`φ : M ≃ₗ[K] ⨁_a (T_a ⊗ M_a)` where `T_{idx c} ≅ J_{c+1}` for `c < p - 1`, `T_a` is free over `P`
(`BottomLayer (DT a) c = 0` for `1 ≤ c ≤ p - 1`) for `a ∉ range idx`, and on each low-weight block
`idx c` the diagonal block of `φ.conj x` is `id ⊗ x_c` (from `End_{SL_2}(L(c)) = K`; no hypothesis
is placed on off-diagonal blocks or on the free summands `a ∉ range idx`). Then:
1. `φ.conj x - x^split` is `P`-negligible (`IsNegligible D0 D0 (φ.conj x - x^split)`, vanishing on
   every non-free layer `F_1, …, F_{p - 1}` with no `F_p` restriction),
2. for every `1 ≤ c ≤ p - 1`, `F_c(M)` is isomorphic as a `K[x]`-module to `M_{c-1}` with `x_{c-1}`,
3. `sdimSP p D x = ∑_{a=0}^{p-2} (-1)^a (a + 1) * sdim(x_a)`. -/
theorem ar_referee_lemmaM (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {D x : Module.End K M} (hDp : D ^ p = 0) (hDx : Commute D x)
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (T : ι → Type*) [∀ a, AddCommGroup (T a)] [∀ a, Module K (T a)]
    [∀ a, FiniteDimensional K (T a)]
    (Mmult : ι → Type*) [∀ a, AddCommGroup (Mmult a)] [∀ a, Module K (Mmult a)]
    [∀ a, FiniteDimensional K (Mmult a)]
    (DT : ∀ a, Module.End K (T a)) (xM : ∀ a, Module.End K (Mmult a))
    (idx : Fin (p - 1) ↪ ι)
    (hT_low : ∀ c : Fin (p - 1),
      ∃ e : T (idx c) ≃ₗ[K] (Fin (c.1 + 1) → K), ∀ v, e (DT (idx c) v) = shift K (c.1 + 1) (e v))
    (hT_free : ∀ a : ι, (∀ c : Fin (p - 1), a ≠ idx c) →
      ∀ c, 1 ≤ c → c ≤ p - 1 → Subsingleton (BottomLayer (DT a) c))
    (φ : M ≃ₗ[K] ∀ a : ι, T a ⊗[K] Mmult a)
    (hφD : ∀ v, φ (D v) =
      LinearMap.piMap (fun a ↦ LinearMap.rTensor (Mmult a) (DT a)) (φ v))
    (hdiag : ∀ (c : Fin (p - 1)) (z : T (idx c) ⊗[K] Mmult (idx c)),
      (φ.conj x (LinearMap.single K (fun a ↦ T a ⊗[K] Mmult a) (idx c) z)) (idx c) =
        LinearMap.lTensor (T (idx c)) (xM (idx c)) z) :
    let D0 : Module.End K (∀ a : ι, T a ⊗[K] Mmult a) :=
      LinearMap.piMap fun a ↦ LinearMap.rTensor (Mmult a) (DT a)
    let x0 : Module.End K (∀ a : ι, T a ⊗[K] Mmult a) :=
      LinearMap.piMap fun a ↦ LinearMap.lTensor (T a) (xM a)
    IsNegligible D0 D0 (φ.conj x - x0) ∧
    (∀ c : Fin (p - 1), ∃ e : BottomLayer D (c.1 + 1) ≃ₗ[K] Mmult (idx c),
      ∀ v, e (bottomLayerMap D x hDx (c.1 + 1) v) = xM (idx c) (e v)) ∧
    sdimSP p D x hDx = ∑ c : Fin (p - 1), sdimNat p (c.1 + 1) * sdim p (xM (idx c)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let D0 : Module.End K (∀ a : ι, T a ⊗[K] Mmult a) :=
    LinearMap.piMap fun a ↦ LinearMap.rTensor (Mmult a) (DT a)
  let x0 : Module.End K (∀ a : ι, T a ⊗[K] Mmult a) :=
    LinearMap.piMap fun a ↦ LinearMap.lTensor (T a) (xM a)
  have hD0x0 : Commute D0 x0 := by
    apply LinearMap.ext; intro v; funext a
    change LinearMap.rTensor (Mmult a) (DT a) (LinearMap.lTensor (T a) (xM a) (v a)) =
      LinearMap.lTensor (T a) (xM a) (LinearMap.rTensor (Mmult a) (DT a) (v a))
    induction v a using TensorProduct.inductionOn with
    | tmul t m => simp
    | add u w hu hw => simp [map_add, hu, hw]
  have hφD_symm : ∀ w, φ.symm (D0 w) = D (φ.symm w) := fun w ↦
    φ.injective (by rw [φ.apply_symm_apply, hφD, φ.apply_symm_apply])
  have hD0_pow : ∀ k w, (D0 ^ k) w = φ ((D ^ k) (φ.symm w)) := fun k ↦ by
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hφD]
  have hD0p : D0 ^ p = 0 := by
    apply LinearMap.ext; intro w; rw [hD0_pow, hDp, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]
  have hD0x' : Commute D0 (φ.conj x) := by
    apply LinearMap.ext; intro w
    have h := LinearMap.congr_fun hDx.eq (φ.symm w)
    simp only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at h ⊢
    rw [hφD_symm, ← h, hφD]
  have hsub_ne : ∀ (c : Fin (p - 1)) (a : ι), a ≠ idx c →
      Subsingleton (BottomLayer (LinearMap.rTensor (Mmult a) (DT a)) (c.1 + 1)) := by
    intro c a ha
    by_cases hex : ∃ c' : Fin (p - 1), a = idx c'
    · obtain ⟨c', rfl⟩ := hex
      have hne : c' ≠ c := fun h ↦ ha (congrArg idx h)
      obtain ⟨eT', heT'⟩ := hT_low c'
      let eF' : (T (idx c') ⊗[K] Mmult (idx c')) ≃ₗ[K]
          (Mmult (idx c') ⊗[K] (Fin (c'.1 + 1) → K)) :=
        (TensorProduct.comm K _ _).trans (TensorProduct.congr (LinearEquiv.refl K _) eT')
      have heF'_D : ∀ z, eF' (LinearMap.rTensor (Mmult (idx c')) (DT (idx c')) z) =
          LinearMap.lTensor (Mmult (idx c')) (shift K (c'.1 + 1)) (eF' z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul t m => simp [eF', heT']
        | add u w hu hw => simp [map_add, hu, hw]
      have hsub := bottomLayerTensorShift_subsingleton_of_ne (K := K) (Mmult (idx c'))
        (Nat.succ_pos c'.1) (show c.1 + 1 ≠ c'.1 + 1 from fun h ↦ hne (Fin.ext (by omega)))
      exact (bottomLayerEquiv _ _ eF' heF'_D (c.1 + 1)).toEquiv.subsingleton
    · push Not at hex
      have hsubT := hT_free a hex (c.1 + 1) (Nat.succ_pos c.1) (by omega)
      have hdimT : finrank K (BottomLayer (DT a) (c.1 + 1)) = 0 :=
        Module.finrank_zero_of_subsingleton
      have hbcT : blockCount (1 + DT a) (c.1 + 1) = 0 := by
        have h := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + DT a)
          (by omega : 1 ≤ c.1 + 1)
        rw [add_sub_cancel_left] at h; omega
      have hdim : finrank K (BottomLayer (LinearMap.rTensor (Mmult a) (DT a)) (c.1 + 1)) = 0 := by
        have h := finrank_bottomLayer_eq_blockCount (K := K)
          (u := 1 + LinearMap.rTensor (Mmult a) (DT a)) (by omega : 1 ≤ c.1 + 1)
        rw [add_sub_cancel_left] at h; rw [h]
        have h1 : 1 + LinearMap.rTensor (Mmult a) (DT a) =
            TensorProduct.map (1 + DT a) (1 : Module.End K (Mmult a)) := by
          ext t m; simp [TensorProduct.add_tmul]
        rw [h1]
        let bM := Module.finBasis K (Mmult a)
        let eM : (T a ⊗[K] Mmult a) ≃ₗ[K] (Fin (finrank K (Mmult a)) → T a) :=
          (TensorProduct.congr (LinearEquiv.refl K _) bM.equivFun).trans
            (TensorProduct.piScalarRight K K (T a) (Fin (finrank K (Mmult a))))
        have heM : ∀ z, eM (TensorProduct.map (1 + DT a) (1 : Module.End K (Mmult a)) z) =
            LinearMap.piMap (fun _ : Fin (finrank K (Mmult a)) ↦ 1 + DT a) (eM z) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul t m =>
            funext i
            simp [eM, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
              map_smul]
          | add u w hu hw => simp [map_add, hu, hw]
        rw [blockCount_conj' _ _ eM heM (c.1 + 1), blockCount_piMap]
        simp [hbcT]
      exact Module.finrank_zero_iff.mp hdim
  have hδ_comm : ∀ w, (φ.conj x - x0) (D0 w) = D0 ((φ.conj x - x0) w) := fun w ↦ by
    have h1 : D0 (φ.conj x w) = φ.conj x (D0 w) := LinearMap.congr_fun hD0x'.eq w
    have h2 : D0 (x0 w) = x0 (D0 w) := LinearMap.congr_fun hD0x0.eq w
    simp only [LinearMap.sub_apply, map_sub, h1, h2]
  let singleAt (a : ι) : (T a ⊗[K] Mmult a) →ₗ[K] (∀ b : ι, T b ⊗[K] Mmult b) :=
    LinearMap.single K (fun b ↦ T b ⊗[K] Mmult b) a
  have hδ_layer_zero : ∀ c : Fin (p - 1),
      bottomLayerHom D0 D0 (φ.conj x - x0) hδ_comm (c.1 + 1) = 0 := fun c ↦ by
    apply LinearMap.ext; intro z
    let ePi := bottomLayerPiEquiv (fun a ↦ LinearMap.rTensor (Mmult a) (DT a)) (c.1 + 1)
    rcases Submodule.Quotient.mk_surjective _ (ePi z (idx c)) with ⟨⟨u, hu⟩, hzu⟩
    have hsingle_mem : singleAt (idx c) u ∈ layerNum D0 (c.1 + 1) := by
      refine ⟨LinearMap.mem_ker.mpr ?_, ?_⟩
      · funext a
        by_cases ha : a = idx c
        · subst ha
          change LinearMap.rTensor (Mmult (idx c)) (DT (idx c)) (singleAt (idx c) u (idx c)) = 0
          simp only [singleAt, LinearMap.single_apply, Pi.single_eq_same]
          exact LinearMap.mem_ker.mp hu.1
        · change LinearMap.rTensor (Mmult a) (DT a) (singleAt (idx c) u a) = 0
          simp only [singleAt, LinearMap.single_apply, Pi.single_eq_of_ne ha, map_zero]
      · obtain ⟨v, hv⟩ := hu.2
        refine ⟨singleAt (idx c) v, ?_⟩
        have hpow_single : ∀ k (w : T (idx c) ⊗[K] Mmult (idx c)),
            (D0 ^ k) (singleAt (idx c) w) =
              singleAt (idx c) (((LinearMap.rTensor (Mmult (idx c)) (DT (idx c))) ^ k) w) := by
          intro k
          induction k with
          | zero => intro w; rfl
          | succ k ih =>
            intro w
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
            funext a
            by_cases ha : a = idx c
            · subst ha
              change LinearMap.rTensor _ _ (singleAt (idx c) _ (idx c)) = singleAt (idx c) _ (idx c)
              simp [singleAt]
            · change LinearMap.rTensor _ _ (singleAt (idx c) _ a) = singleAt (idx c) _ a
              simp [singleAt, Pi.single_eq_of_ne ha]
        rw [Nat.add_sub_cancel] at hv ⊢
        rw [hpow_single, hv]
    have hz_eq : z = Submodule.Quotient.mk (p := layerDen D0 (c.1 + 1))
        ⟨singleAt (idx c) u, hsingle_mem⟩ := by
      apply ePi.injective; funext a
      by_cases ha : a = idx c
      · subst ha
        rw [← hzu]
        have hval : singleAt (idx c) u (idx c) = u := by simp [singleAt]
        change Submodule.Quotient.mk (p := layerDen _ (c.1 + 1)) ⟨u, hu⟩ =
          Submodule.Quotient.mk (p := layerDen _ (c.1 + 1)) ⟨singleAt (idx c) u (idx c), _⟩
        exact congrArg (Submodule.Quotient.mk (p := layerDen _ (c.1 + 1))) (Subtype.ext hval.symm)
      · have _ := hsub_ne c a ha
        exact Subsingleton.elim _ _
    rw [hz_eq, bottomLayerHom_mkQ, LinearMap.zero_apply]
    apply ePi.injective; funext a
    rw [map_zero, Pi.zero_apply]
    by_cases ha : a = idx c
    · subst ha
      have hcoord : ((φ.conj x - x0) (singleAt (idx c) u)) (idx c) = 0 := by
        simp only [LinearMap.sub_apply, Pi.sub_apply]
        have hx0_s : (x0 (singleAt (idx c) u)) (idx c) =
            LinearMap.lTensor (T (idx c)) (xM (idx c)) u := by
          change LinearMap.lTensor (T (idx c)) (xM (idx c)) (singleAt (idx c) u (idx c)) = _
          simp [singleAt]
        rw [hdiag c u, hx0_s, sub_self]
      change Submodule.Quotient.mk (p := layerDen _ (c.1 + 1))
        ⟨((φ.conj x - x0) (singleAt (idx c) u)) (idx c), _⟩ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      convert Submodule.zero_mem _
      exact Subtype.ext hcoord
    · have _ := hsub_ne c a ha
      exact Subsingleton.elim _ _
  have hneg : IsNegligible D0 D0 (φ.conj x - x0) := by
    rw [isNegligible_iff_bottomLayerHom_zero p hD0p hD0p hδ_comm]
    intro c' hc1 hcp
    have heq : (⟨c' - 1, by omega⟩ : Fin (p - 1)).1 + 1 = c' := Nat.sub_add_cancel hc1
    rw [← heq]
    exact hδ_layer_zero ⟨c' - 1, by omega⟩
  have hlayer_eq : ∀ c : Fin (p - 1),
      bottomLayerMap D0 (φ.conj x) hD0x' (c.1 + 1) =
        bottomLayerMap D0 x0 hD0x0 (c.1 + 1) := fun c ↦ by
    have h0 := hδ_layer_zero c
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
    have hz := LinearMap.congr_fun h0 (Submodule.Quotient.mk ⟨u, hu⟩)
    rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hz
    rw [bottomLayerMap_mkQ, bottomLayerMap_mkQ, Submodule.Quotient.eq]
    exact hz
  have hiso : ∀ c : Fin (p - 1), ∃ e : BottomLayer D (c.1 + 1) ≃ₗ[K] Mmult (idx c),
      ∀ v, e (bottomLayerMap D x hDx (c.1 + 1) v) = xM (idx c) (e v) := by
    intro c
    obtain ⟨eT, heT⟩ := hT_low c
    let eFlip : (T (idx c) ⊗[K] Mmult (idx c)) ≃ₗ[K] (Mmult (idx c) ⊗[K] (Fin (c.1 + 1) → K)) :=
      (TensorProduct.comm K _ _).trans (TensorProduct.congr (LinearEquiv.refl K _) eT)
    have heFlip_D : ∀ z, eFlip (LinearMap.rTensor (Mmult (idx c)) (DT (idx c)) z) =
        LinearMap.lTensor (Mmult (idx c)) (shift K (c.1 + 1)) (eFlip z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul t m => simp [eFlip, heT]
      | add u w hu hw => simp [map_add, hu, hw]
    have heFlip_x : ∀ z, eFlip (LinearMap.lTensor (T (idx c)) (xM (idx c)) z) =
        LinearMap.rTensor (Fin (c.1 + 1) → K) (xM (idx c)) (eFlip z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul t m => simp [eFlip]
      | add u w hu hw => simp [map_add, hu, hw]
    let eProj : (∀ a : ι, BottomLayer (LinearMap.rTensor (Mmult a) (DT a)) (c.1 + 1)) ≃ₗ[K]
        BottomLayer (LinearMap.rTensor (Mmult (idx c)) (DT (idx c))) (c.1 + 1) :=
      { toFun := fun w ↦ w (idx c)
        invFun := fun z a ↦ if h : a = idx c then h ▸ z else 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun w ↦ funext fun a ↦ by
          by_cases h : a = idx c
          · subst h; simp
          · simp only [h, ↓reduceDIte]
            have _ := hsub_ne c a h
            exact Subsingleton.elim _ _
        right_inv := fun z ↦ by simp }
    let eAll : BottomLayer D (c.1 + 1) ≃ₗ[K] Mmult (idx c) :=
      (bottomLayerEquiv D D0 φ hφD (c.1 + 1)).trans
        ((bottomLayerPiEquiv (fun a ↦ LinearMap.rTensor (Mmult a) (DT a)) (c.1 + 1)).trans
          (eProj.trans
            ((bottomLayerEquiv _ _ eFlip heFlip_D (c.1 + 1)).trans
              (bottomLayerTensorShiftEquiv (K := K) (Mmult (idx c)) (Nat.succ_pos c.1)).symm)))
    refine ⟨eAll, fun v ↦ ?_⟩
    have h1 := bottomLayerEquiv_map hDx hD0x' φ hφD
      (fun w ↦ by simp [LinearEquiv.conj_apply]) (c.1 + 1) v
    have h2 := LinearMap.congr_fun (hlayer_eq c) (bottomLayerEquiv D D0 φ hφD (c.1 + 1) v)
    set z0 := bottomLayerEquiv D D0 φ hφD (c.1 + 1) v
    have hcomm_a : Commute (LinearMap.rTensor (Mmult (idx c)) (DT (idx c)))
        (LinearMap.lTensor (T (idx c)) (xM (idx c))) := by
      rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro t m; simp
    have hcomm_b : Commute (LinearMap.lTensor (Mmult (idx c)) (shift K (c.1 + 1)))
        (LinearMap.rTensor (Fin (c.1 + 1) → K) (xM (idx c))) := by
      rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro m t; simp
    have h3 : eProj (bottomLayerPiEquiv (fun a ↦ LinearMap.rTensor (Mmult a) (DT a)) (c.1 + 1)
          (bottomLayerMap D0 x0 hD0x0 (c.1 + 1) z0)) =
        bottomLayerMap (LinearMap.rTensor (Mmult (idx c)) (DT (idx c)))
          (LinearMap.lTensor (T (idx c)) (xM (idx c))) hcomm_a (c.1 + 1)
          (eProj (bottomLayerPiEquiv
            (fun a ↦ LinearMap.rTensor (Mmult a) (DT a)) (c.1 + 1) z0)) := by
      rcases Submodule.Quotient.mk_surjective _ z0 with ⟨⟨w, hw⟩, hz0⟩
      rw [← hz0]; rfl
    have h4 := bottomLayerEquiv_map hcomm_a hcomm_b eFlip heFlip_D heFlip_x (c.1 + 1)
      (eProj (bottomLayerPiEquiv (fun a ↦ LinearMap.rTensor (Mmult a) (DT a)) (c.1 + 1) z0))
    have h5 : ∀ y : BottomLayer (LinearMap.lTensor (Mmult (idx c)) (shift K (c.1 + 1))) (c.1 + 1),
        (bottomLayerTensorShiftEquiv (K := K) (Mmult (idx c)) (Nat.succ_pos c.1)).symm
          (bottomLayerMap _ _ hcomm_b (c.1 + 1) y) =
        xM (idx c) ((bottomLayerTensorShiftEquiv (K := K) (Mmult (idx c))
          (Nat.succ_pos c.1)).symm y) := by
      intro y
      apply (bottomLayerTensorShiftEquiv (K := K) (Mmult (idx c)) (Nat.succ_pos c.1)).injective
      rw [LinearEquiv.apply_symm_apply,
        ← bottomLayerTensorShiftEquiv_naturality (K := K) (Mmult (idx c)) (Mmult (idx c))
          (Nat.succ_pos c.1) (xM (idx c))]
      rw [LinearEquiv.apply_symm_apply]
      rfl
    simp only [eAll, LinearEquiv.trans_apply, h1]
    change (bottomLayerTensorShiftEquiv (K := K) (Mmult (idx c)) (Nat.succ_pos c.1)).symm
        (bottomLayerEquiv _ _ eFlip heFlip_D (c.1 + 1)
          (eProj (bottomLayerPiEquiv _ (c.1 + 1)
            (bottomLayerMap D0 (φ.conj x) hD0x' (c.1 + 1) z0)))) = _
    rw [h2, h3, h4, h5]
  refine ⟨hneg, hiso, ?_⟩
  rw [sdimSP]
  symm
  refine Finset.sum_bij (fun (c : Fin (p - 1)) _ ↦ c.1 + 1) ?_ ?_ ?_ ?_
  · intro c _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos c.1, by omega⟩
  · intro c₁ _ c₂ _ heq; exact Fin.ext (by omega)
  · intro c hc
    rw [Finset.mem_Icc] at hc
    exact ⟨⟨c - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro c _
    obtain ⟨e, he⟩ := hiso c
    congr 1
    exact (OddPBarrier.sdim_conj p _ _ e he).symm

end LemmaMAndSplitCounterexample

end OddPJordan
