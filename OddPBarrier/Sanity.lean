module

public import OddPBarrier.Statements
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

set_option linter.style.header false

/-!
# Non-Vacuity and Sanity Checks for `OddPBarrier`

Concrete instantiations over `ZMod 3`, `ZMod 5`, `ZMod 19`, `ℚ`, `CyclotomicField 3 ℚ`, and
`Multiplicative (ZMod 3)` demonstrating that the hypotheses of every formalized barrier theorem
in `OddPBarrier.Statements` are jointly satisfiable and non-vacuous.
-/

@[expose] public section

namespace OddPBarrier.Sanity

open Module SpinJordan TauCeti
open scoped MonoidAlgebra TensorProduct

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 3 ℚ

/-- **B5 and exterior-power symmetry witnesses**: `dim Λ^ev(𝔽_3^4) = dim Λ^odd(𝔽_3^4)`,
Hodge complement symmetry on `J_4`, and half-spin equality in odd dimension `J_3`. -/
theorem sanity_B5 :
    finrank (ZMod 3) (ExtEven (ZMod 3) (Fin 4 → ZMod 3)) =
      finrank (ZMod 3) (ExtOdd (ZMod 3) (Fin 4 → ZMod 3)) ∧
    blockCount (extMap 1 (jordanBlock (ZMod 3) 4)) 4 =
      blockCount (extMap 3 (jordanBlock (ZMod 3) 4)) 4 ∧
    (∀ c, blockCount (extEven (jordanBlock (ZMod 3) 3)) c =
      blockCount (extOdd (jordanBlock (ZMod 3) 3)) c) := by
  have h1 := finrank_extEven_eq_extOdd (K := ZMod 3) (M := Fin 4 → ZMod 3)
    (by rw [finrank_fin_fun]; omega)
  have h2 := blockCount_extMap_compl (isUnipotent_jordanBlock (ZMod 3) 4)
    (r := 1) (s := 3) (by rw [finrank_fin_fun]) 4
  have h3 := blockCount_extEven_eq_extOdd_of_odd_finrank (isUnipotent_jordanBlock (ZMod 3) 3)
    (by rw [finrank_fin_fun]; exact ⟨1, rfl⟩)
  exact ⟨h1, h2, h3⟩

/-- **B1 witnesses**: top exterior power `Λ^p(J_p)` over `𝔽_3` and `𝔽_5`, plus char-3 failure on
`J_2 ⊕ J_3`. -/
theorem sanity_B1 :
    (InIp 3 (jordanBlock (ZMod 3) 3) ∧ ¬ InIp 3 (extMap 3 (jordanBlock (ZMod 3) 3))) ∧
    (InIp 5 (jordanBlock (ZMod 5) 5) ∧ ¬ InIp 5 (extMap 5 (jordanBlock (ZMod 5) 5))) ∧
    ¬ HasParity 3 (extMap 3 (LinearMap.prodMap (jordanBlock (ZMod 3) 2)
      (jordanBlock (ZMod 3) 3))) 0 := by
  have h3 := b1_ext_top_jordanBlock (K := ZMod 3) 3
  have h5 := b1_ext_top_jordanBlock (K := ZMod 5) 5
  have hf := b1_parity_failure_char3 (K := ZMod 3)
  exact ⟨⟨h3.1, h3.2.1⟩, ⟨h5.1, h5.2.1⟩, hf.2.2.2.2⟩

/-- **B10 witness**: adjoining `J_3` to `J_2` over `𝔽_3` preserves `Λ^r` mod `I_3` for `r < 3`
yet forces `Λ^ev(J_2 ⊕ J_3)` and `Λ^odd(J_2 ⊕ J_3)` to have identical Jordan types. -/
theorem sanity_B10 :
    let X := LinearMap.prodMap (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 3)
    SameModIp 3 X (jordanBlock (ZMod 3) 2) ∧
      (∀ r < 3, SameModIp 3 (extMap r X) (extMap r (jordanBlock (ZMod 3) 2))) ∧
      (∀ d, blockCount (extEven X) d = blockCount (extOdd X) d) := by
  have _ := b10_ext_jordanBlock_prime_blockCount (K := ZMod 3) 3 (r := 1) (by decide) (by decide) 3
  have _ := b10_ext_jordanBlock_prime_inIp (K := ZMod 3) 3 (r := 1) (by decide) (by decide)
  have h := b10_blindness_below_p (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (K := ZMod 3) 2)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **B13 witness**: at `p = 3`, `i = 1` (`s = 3`, `n = 9`), `BottomLayer` vanishes on `J_9`
for `c = 1, 2` yet has dimension `≥ 3` on `Λ^3(J_9)`. -/
theorem sanity_B13 :
    finrank (ZMod 3) (BottomLayer ((jordanBlock (ZMod 3) (3 * 3 ^ 1)) ^ (3 ^ 1) - 1) 1) = 0 ∧
    3 ≤ finrank (ZMod 3)
      (BottomLayer ((extMap 3 (jordanBlock (ZMod 3) (3 * 3 ^ 1))) ^ (3 ^ 1) - 1) 1) := by
  have h0 := b13_bottomLayer_jordanBlock_zero (K := ZMod 3) 3 1 (c := 1) le_rfl (by decide)
  have h1 := b13_bottomLayer_ext_pos (K := ZMod 3) 3 (by decide) 1
  exact ⟨h0, h1.1⟩

/-- **B-K witness**: over `𝔽_3`, the Koszul sequence on `J_2` is exact, `S^3(J_2) ≅ J_3 ⊕ J_1`
has `sdim 3 = 1`, and `barrier_BK` rules out any Koszul-additive `sdim`-compatible invariant over
both `𝔽_3` and `𝔽_5`. -/
theorem sanity_BK :
    blockCount (symMap 3 (jordanBlock (ZMod 3) 2)) 3 = 1 ∧
    blockCount (symMap 3 (jordanBlock (ZMod 3) 2)) 1 = 1 ∧
    sdim 3 (symMap 3 (jordanBlock (ZMod 3) 2)) = 1 ∧
    LinearMap.range (koszulDiff (ZMod 3) (Fin 2 → ZMod 3) 3) =
      LinearMap.ker (symMul (ZMod 3) (Fin 2 → ZMod 3) 4) := by
  have h3 := blockCount_symMap_prime_jordanBlock_two (K := ZMod 3) 3 3
  have h1 := blockCount_symMap_prime_jordanBlock_two (K := ZMod 3) 3 1
  have hs := sdim_symMap_prime_jordanBlock_two (K := ZMod 3) 3
  have hk := koszul_exact_jordanBlock_two (K := ZMod 3) 3
  have _ := barrier_BK (K := ZMod 3) 3 (by decide)
  have _ := barrier_BK (K := ZMod 5) 5 (by decide)
  exact ⟨by simpa using h3, by simpa using h1, hs, hk.2.2.1⟩

/-- **B4 and Proposition 6.1 witness**: for `f = J_2` over `𝔽_3`, `¬ InIp 3 f` holds, so
`barrier_B4_restriction_blind` and `prop61_halfSpin_iff_sameModIp` both instantiate non-vacuously,
as does `prop61_res_injective_on_Ip` on `J_3`. -/
theorem sanity_B4_and_prop61 :
    (∀ c, blockCount ((extEven (jordanBlock (ZMod 3) 2)) ^ 3) c =
      blockCount ((extOdd (jordanBlock (ZMod 3) 2)) ^ 3) c) ∧
    ((∀ c, blockCount (extEven (jordanBlock (ZMod 3) 2)) c =
        blockCount (extOdd (jordanBlock (ZMod 3) 2)) c) ↔
      SameModIp 3 (extEven (jordanBlock (ZMod 3) 2)) (extOdd (jordanBlock (ZMod 3) 2))) := by
  have hnot : ¬ InIp 3 (jordanBlock (ZMod 3) 2) := by
    intro hIp
    have h0 := hIp 2 (by decide)
    rw [blockCount_jordanBlock (ZMod 3) (by decide : 0 < 2) 2] at h0
    simp at h0
  have hunip : IsUnipotent (jordanBlock (ZMod 3) 2) := isUnipotent_jordanBlock (ZMod 3) 2
  have _ := prop61_res_injective_on_Ip (K := ZMod 3) 3
    (isUnipotent_jordanBlock (ZMod 3) 3) (isUnipotent_jordanBlock (ZMod 3) 3)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨barrier_B4_restriction_blind 3 hunip hnot,
    prop61_halfSpin_iff_sameModIp 3 hunip hnot⟩

/-- **Stable `K_0` witness (`COD-343`)**: for `G = Multiplicative (ZMod 3)` over `k = ZMod 3`,
`G` is a finite `3`-group and `x = 2 • 1` has `finrankK0 = 2`, satisfying all hypotheses of
`stableK0_no_sdim_descend` and `stableK0_blind_to_halfSpin`. -/
theorem sanity_stableK0 :
    ¬ ∃ χ : ExactK0 (finiteModulesExactStructure (ZMod 3)[Multiplicative (ZMod 3)]) →+ ZMod 3,
        χ 1 = 1 ∧ χ ((2 : ℤ) • 1) = (-2 : ZMod 3) := by
  have hG : IsPGroup 3 (Multiplicative (ZMod 3)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; decide)
  have hx : finrankK0 (ZMod 3) (ZMod 3)[Multiplicative (ZMod 3)] ((2 : ℤ) • 1) = 2 := by
    rw [map_zsmul, finrankK0_one]
    rfl
  have _ := exactK0_eq_finrankK0_smul_one (k := ZMod 3) (G := Multiplicative (ZMod 3)) 3 hG
    ((2 : ℤ) • 1)
  have _ := stableK0_hom_eq_finrank_smul (k := ZMod 3) (G := Multiplicative (ZMod 3)) 3 hG
    (AddMonoidHom.mk' (fun _ ↦ (0 : ZMod 3)) (fun _ _ ↦ (zero_add 0).symm))
    (fun _ _ ↦ rfl)
  have _ := stableK0_hom_eq_of_finrank_eq (k := ZMod 3) (G := Multiplicative (ZMod 3)) 3 hG
    (finrankK0 (ZMod 3) (ZMod 3)[Multiplicative (ZMod 3)]) (x := (2 : ℤ) • 1) (y := (2 : ℤ) • 1) rfl
  have hblind := stableK0_blind_to_halfSpin (k := ZMod 3) (G := Multiplicative (ZMod 3)) 3 hG
    (M := Fin 2 → ZMod 3) (by rw [finrank_fin_fun]; omega)
    (finrankK0 (ZMod 3) (ZMod 3)[Multiplicative (ZMod 3)])
    (FDRep.of (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3))
      (ExtEven (ZMod 3) (Fin 2 → ZMod 3))))
    (FDRep.of (Representation.trivial (ZMod 3) (Multiplicative (ZMod 3))
      (ExtOdd (ZMod 3) (Fin 2 → ZMod 3))))
    rfl rfl
  have _ := hblind
  exact stableK0_no_sdim_descend (k := ZMod 3) (G := Multiplicative (ZMod 3)) 3 (by decide) hG
    ((2 : ℤ) • 1) hx

private lemma zmod6_units_val (u : (ZMod (2 * 3 ^ 1))ˣ) :
    (u : ZMod (2 * 3 ^ 1)).val = 1 ∨ (u : ZMod (2 * 3 ^ 1)).val = 5 := by
  revert u; decide

private lemma zmod6_units_card : Fintype.card (ZMod (2 * 3 ^ 1))ˣ = 2 := by decide

open scoped Classical in
/-- **Gauss circularity and Frobenius-twist witnesses** (non-degenerate `D_N = 2 ≠ 0`):
instantiates `gauss_step1_even_nNeg`, `gauss_prop31_a`, `gauss_prop31_b`, `gauss_prop31_c`,
`gauss_prop31_d_of_orbit`, and `gauss_cor32_circularity` over `K = CyclotomicField 3 ℚ` on the
nontrivial primitive-root orbit `Z = {ω, ω^2}` (`p = 3, N = 1, g = 1, D_1 = 2 ≠ 0`), plus
`frobTwist_jordanBlock_matrix` and `blockCount_frobTwist_piMap_jordanBlock` over `𝔽_3`. -/
theorem sanity_gauss_and_frob :
    let K := CyclotomicField 3 ℚ
    let ω : K := IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)
    let Z : Multiset K := {ω, ω ^ 2}
    rootDN 3 1 Z = 2 ∧
    rootPhi 3 Z = rootE0 1 Z + rootDN 3 1 Z ∧
    ((3 : ℤ) ^ 1 ∣ ((1 : ℤ) * rootPhi 3 Z - (-1 : ℤ))) ∧
    frobTwistMatrix 3
        (LinearMap.toMatrix (Pi.basisFun (ZMod 3) (Fin 6)) (Pi.basisFun (ZMod 3) (Fin 6))
          (jordanBlock (ZMod 3) 6)) =
      LinearMap.toMatrix (Pi.basisFun (ZMod 3) (Fin 6)) (Pi.basisFun (ZMod 3) (Fin 6))
        (jordanBlock (ZMod 3) 6) := by
  intro K ω Z
  have hω : IsPrimitiveRoot ω 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hω_ne1 : ω ≠ 1 := hω.ne_one (by decide)
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h ↦ by
    have hdvd : 3 ∣ 2 := hω.dvd_of_pow_eq_one 2 h
    exact absurd hdvd (by decide)
  have hω_ne_m1 : ω ≠ -1 := fun h ↦ by
    have h1 : (-1 : K) ^ 3 = 1 := by rw [← h, hω3]
    norm_num at h1
  have hω2_ne_m1 : ω ^ 2 ≠ -1 := fun h ↦ by
    have h1 : (-1 : K) ^ 3 = 1 := by
      rw [← h, ← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow]
    norm_num at h1
  have hZ6 : ∀ z ∈ Z, z ^ (2 * 3 ^ 1) = 1 := by
    intro z hz
    simp only [Z, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [show 2 * 3 ^ 1 = 3 * 2 by decide, pow_mul, hω3, one_pow]
    · rw [← pow_mul, show 2 * (2 * 3 ^ 1) = 3 * 4 by decide, pow_mul, hω3, one_pow]
  have hZ_prod : Z.prod = 1 := by
    simp only [Z, Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    rw [← pow_succ', hω3]
  have hZ_pow3 : ∀ z ∈ Z, z ^ (2 * 3) = 1 := fun z hz ↦ hZ6 z hz
  have _ := gauss_step1_even_nNeg (q := 3) Z hZ_pow3 hZ_prod
  have hω2_pow3 : (ω ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow]
  have h1_ne_m1 : (1 : K) ≠ -1 := by norm_num
  have hZ_eq : Z = ω ::ₘ (ω ^ 2 ::ₘ 0) := rfl
  have hDN : rootDN 3 1 Z = 2 := by
    have hf1 : (Multiset.filter (fun z : K ↦ z ^ 3 = 1 ∧ z ^ 1 ≠ 1) Z).card = 2 := by
      rw [hZ_eq, Multiset.filter_cons_of_pos _ (by rw [pow_one]; exact ⟨hω3, hω_ne1⟩),
        Multiset.filter_cons_of_pos _ (by rw [pow_one]; exact ⟨hω2_pow3, hω2_ne1⟩),
        Multiset.filter_zero]
      simp
    have hf2 : (Multiset.filter (fun z : K ↦ z ^ 3 = -1 ∧ z ^ 1 ≠ -1) Z).card = 0 := by
      rw [hZ_eq, Multiset.filter_cons_of_neg _ (fun h ↦ h1_ne_m1 (hω3.symm.trans h.1)),
        Multiset.filter_cons_of_neg _ (fun h ↦ h1_ne_m1 (hω2_pow3.symm.trans h.1)),
        Multiset.filter_zero]
      simp
    rw [rootDN, hf1, hf2]
    norm_num
  have hE0 : rootE0 1 Z = 0 := by
    have hf1 : (Multiset.filter (fun z : K ↦ z ^ 1 = 1) Z).card = 0 := by
      rw [hZ_eq, Multiset.filter_cons_of_neg _ (by rw [pow_one]; exact hω_ne1),
        Multiset.filter_cons_of_neg _ (by rw [pow_one]; exact hω2_ne1),
        Multiset.filter_zero]
      simp
    have hf2 : (Multiset.filter (fun z : K ↦ z ^ 1 = -1) Z).card = 0 := by
      rw [hZ_eq, Multiset.filter_cons_of_neg _ (by rw [pow_one]; exact hω_ne_m1),
        Multiset.filter_cons_of_neg _ (by rw [pow_one]; exact hω2_ne_m1),
        Multiset.filter_zero]
      simp
    rw [rootE0, hf1, hf2]
    norm_num
  have hZ' : ∀ z ∈ Z, z ^ (2 * (3 * 1)) = 1 := fun z hz ↦ by simpa using hZ6 z hz
  have ha := gauss_prop31_a (p := 3) (q' := 1) (by decide) Z hZ'
  have hc := gauss_prop31_c (p := 3) (q' := 1) (by decide) Z hZ'
  have _ := hc
  have hPhi : rootPhi 3 Z = 2 := by
    have h1 := ha.1
    rw [mul_one] at h1
    omega
  have hH : 1 * Nat.card (⊤ : Subgroup (ZMod (2 * 3 ^ 1))ˣ) = (3 - 1) * 3 ^ (1 - 1) := by
    have hcard : Nat.card (⊤ : Subgroup (ZMod (2 * 3 ^ 1))ˣ) = Nat.card (ZMod (2 * 3 ^ 1))ˣ :=
      Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [one_mul, hcard, Nat.card_eq_fintype_card, zmod6_units_card]
    decide
  have hH_stable : ∀ u ∈ (⊤ : Subgroup (ZMod (2 * 3 ^ 1))ˣ),
      Z.map (fun z ↦ z ^ (u : ZMod (2 * 3 ^ 1)).val) = Z := by
    intro u _
    rcases zmod6_units_val u with h1 | h5
    · simp only [Z, h1, pow_one, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
    · simp only [Z, h5, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      have hω5 : ω ^ 5 = ω ^ 2 := by
        rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, hω3, one_mul]
      have hω10 : (ω ^ 2) ^ 5 = ω := by
        rw [← pow_mul, show 2 * 5 = 3 * 3 + 1 by decide, pow_add, pow_mul, hω3, one_pow,
          one_mul, pow_one]
      rw [hω5, hω10]
      exact Multiset.pair_comm (ω ^ 2) ω
  have hb := gauss_prop31_b (p := 3) (N := 1) (g := 1) (by decide) le_rfl one_pos (one_dvd _)
    ⊤ hH Z hZ6 hH_stable
  have _ := hb
  have hd_orb := gauss_prop31_d_of_orbit (p := 3) (N := 1) (g := 1) (by decide) le_rfl one_pos
    (one_dvd _) ⊤ hH Z hZ6 hH_stable (S_prev := -1) (by
      rw [Nat.sub_self, pow_zero, pow_one, hE0, hPhi]; norm_num)
  have _ := gauss_prop31_d (p := 3) (N := 1) (g := 1) (by decide) le_rfl
    (Φ := rootPhi 3 Z) (e₀ := rootE0 1 Z) (D_N := rootDN 3 1 Z) (S_prev := -1)
    (by rw [hPhi, hE0, hDN]; norm_num) (by rw [hPhi, hE0]; norm_num)
  have _ := gauss_cor32_circularity (p := 3) (N := 1) (g := 1) Nat.prime_three one_pos
    (one_dvd _) (Φ := rootPhi 3 Z) (e₀ := rootE0 1 Z) (D_N := rootDN 3 1 Z) (S_prev := -1)
    (by rw [hPhi, hE0, hDN]; norm_num) (by rw [hPhi, hE0]; norm_num)
  have _ := blockCount_frobTwist_jordanBlock (K := ZMod 3) 3 6 6
  have _ := blockCount_frobTwist_piMap_jordanBlock (K := ZMod 3) 3 ![2, 4] 4
  exact ⟨hDN, by simpa using ha.1, by simpa using hd_orb,
    frobTwist_jordanBlock_matrix (K := ZMod 3) 3 6⟩

/-- **`(SPLIT)` counterexample witnesses**: over `𝔽_3` and `𝔽_5`, `x = 1 + splitRho K p` on
`T(p) = Sym^(p - 1)(K^2) ⊗ K^2` has `sdim p x = 4 ≠ 0 = sdim p 1`. -/
theorem sanity_SPLIT :
    sdim 3 (1 + splitRho (ZMod 3) 3) = 4 ∧
    sdim 5 (1 + splitRho (ZMod 5) 5) = 4 := by
  have _ := symContract_comp_symIncl (K := ZMod 3) 1
  have _ := blockCount_symMap_pred_jordanBlock_two (K := ZMod 3) 3 3
  exact ⟨(barrier_SPLIT_counterexample (K := ZMod 3) 3 (by decide)).2.2.2.2.2.2.2.1,
    (barrier_SPLIT_counterexample (K := ZMod 5) 5 (by decide)).2.2.2.2.2.2.2.1⟩

/-- **B-O1 / Q2 witness**: at `p = 3`, `d = 5`, `a = 1`, `k = 5`, all hypotheses of
`barrier_BO1_wrong_parity_gives_trivial_odd` hold (`Λ^1(J_5) ≅ J_5` has an odd block `J_5`
with `¬ 3 ∣ 5` in odd degree `a = 1`), yielding a concrete 3-block space with
`1 ≤ n1 (extOdd _)`. -/
theorem sanity_BO1 :
    blockCount (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2)) 3 = 1 ∧
    1 ≤ n1 (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2)) ∧
    ∃ m : ℕ, Even m ∧ 2 ≤ m ∧ ¬ 3 ∣ m ∧
      1 ≤ n1 (extOdd (LinearMap.prodMap (jordanBlock (ZMod 3) 5)
        (LinearMap.prodMap (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) m)))) := by
  have h22 : blockCount (TensorProduct.map (jordanBlock (ZMod 3) 2)
      (jordanBlock (ZMod 3) 2)) 3 = 1 := by
    rw [blockCount_tensor_jordanBlock_two (K := ZMod 3) 3 (m := 2) le_rfl (by decide) 3]
    simp
  have h1 := n1_tensor_self_pos (K := ZMod 3) 3 (k := 2) (by decide)
  have hpos : 0 < blockCount (extMap 1 (jordanBlock (ZMod 3) 5)) 5 := by
    rw [blockCount_extMap_one, blockCount_jordanBlock (ZMod 3) (by decide : 0 < 5) 5]
    simp
  have hbo1 := (barrier_BO1_wrong_parity_gives_trivial_odd (K := ZMod 3) 3 (by decide)
    (d := 5) (a := 1) (k := 5) (by decide) (by decide) hpos (by decide)).2 (by decide)
  exact ⟨h22, h1, hbo1.2⟩

/-- **B-A (Lie filter), weight grading, Hodge duality, and `J_8` half-spin equality witnesses**
over `𝔽_3`. -/
theorem sanity_BA_and_gysin :
    gradedOffset 0 7 3 6 ≡ 7 - (3 * (6 - 1) + 1) [ZMOD 2] ∧
    ¬ ((5 : ℤ) ∣ (5 - 12 : ℤ)) ∧
    blockCount (1 + derivationExt 3 (shift (ZMod 3) 6)) 7 = 2 ∧
    ¬ HasParity 3 (1 + derivationExt 3 (shift (ZMod 3) 6)) 0 ∧
    (∀ c, blockCount (oneAddDerivationExtEven (ZMod 3) 8) c =
      blockCount (oneAddDerivationExtOdd (ZMod 3) 8) c) ∧
    (∃ e : ExtEven (ZMod 3) (Fin 8 → ZMod 3) ≃ₗ[ZMod 3] ExtOdd (ZMod 3) (Fin 8 → ZMod 3),
      ∀ x, e (oneAddDerivationExtEven (ZMod 3) 8 x) =
        oneAddDerivationExtOdd (ZMod 3) 8 (e x)) := by
  have hgr := graded_block_offset_parity 0 7 3 6
  have hgy := gysin_offset_arithmetic 0 5 5 12
  have _ := gysin_short_exact_jordanBlock (K := ZMod 3) 4 2
  let S0 : Set.powersetCard (Fin 3) 1 := ⟨{0}, Finset.card_singleton 0⟩
  let S2 : Set.powersetCard (Fin 3) 1 := ⟨{2}, Finset.card_singleton 2⟩
  have _ := derivationExt_shift_pow_basis (K := ZMod 3) (d := 3) (a := 1) (m := 1) le_rfl S2
  have _ := derivationExt_shift_basis (K := ZMod 3) (d := 3) (a := 1) S2
  have hmem2 : (Pi.basisFun (ZMod 3) (Fin 3)).exteriorPower 1 S2 ∈
      extWeightSubspace (ZMod 3) 1 3 2 :=
    Submodule.subset_span ⟨S2, by decide, rfl⟩
  have hmem0 : (Pi.basisFun (ZMod 3) (Fin 3)).exteriorPower 1 S0 ∈
      extWeightSubspace (ZMod 3) 1 3 0 :=
    Submodule.subset_span ⟨S0, by decide, rfl⟩
  have _ := derivationExt_shift_mem_weightSubspace hmem2
  have _ := derivationExt_shift_weightZero hmem0
  have _ := graded_string_top_bottom_weight (K := ZMod 3) (a := 1) (d := 3) (wTop := 2) (m := 1)
    le_rfl hmem2 (by
      simpa using ((Pi.basisFun (ZMod 3) (Fin 3)).exteriorPower 1).ne_zero S2)
  have _ := derivationExt_pow_prime (K := ZMod 3) 3 3 (shift (ZMod 3) 6)
  have _ := derivationExtHodgeEquiv_comm (K := ZMod 3) (d := 6) (r := 2) (by decide) 0
  have _ := blockCount_one_add_derivationExt_sub (K := ZMod 3) (d := 6) (r := 2) (by decide) 1
  have hba := barrier_BA_lie_fails_char3 (K := ZMod 3)
  have hj8 := barrier_BA_lie_halfSpin_equal_J8_char3 (K := ZMod 3)
  exact ⟨hgr.1, hgy.2.2.1, hba.2.2.1, hba.2.2.2.2.2.1, hj8.1, hj8.2.2⟩

/-- **B11 and B12 witnesses**: instantiates `barrier_B11_prop31` and
`barrier_B11_of_brauerQuot_vanish` non-trivially on `J_3, r = 3` (`q7GenSubspace < ⊤`),
`finrank_brauerQuot_eq_sum_lt_prime` over `𝔽_3`, plus `betaMult3_fourier_eq`,
`betaMult3_4_eq`, `betaMult3_5_eq`, `betaMult3_7_eq`, `betaCharPoly_J7`,
`blockCount_extMap_3_J7_char3`, and `barrier_B12_beta_fails_char3` over `𝔽_3` and `𝔽_19` with
primitive 9th root `ζ = 4 : ZMod 19` (`4^6 + 4^3 + 1 = 0`). -/
theorem sanity_B11_and_B12 :
    finrank (ZMod 3) (BrauerQuot 3 (jordanBlock (ZMod 3) 2)) = 1 ∧
    q7GenSubspace 3 (jordanBlock (ZMod 3) 3) 3 < ⊤ ∧
    betaMult3 4 ⟨0, by decide⟩ = -2 / 3 ∧
    (∏ l ∈ ({0, 1, 2, 4, 5, 7, 8} : Finset ℕ),
      (1 + Polynomial.C ((4 : ZMod 19) ^ l) * Polynomial.X)).coeff 3 = -1 ∧
    ∑ c ∈ Finset.Icc 1 9,
      (blockCount (extMap 3 (jordanBlock (ZMod 3) 7)) c : ℤ) * sig3Lvl2 c = 2 := by
  have _ := relTraceMap_eq_sub_one_pow_pred (K := ZMod 3) 3 (jordanBlock (ZMod 3) 3)
  have _ := sum_pow_range_prime_pow_eq_sub_one_pow (K := ZMod 3) 3 1 (jordanBlock (ZMod 3) 3)
  have _ := map_relTraceMap_ker_pow_eq (K := ZMod 3) 3 (jordanBlock (ZMod 3) 3)
  have hbr : finrank (ZMod 3) (BrauerQuot 3 (jordanBlock (ZMod 3) 2)) = 1 := by
    rw [finrank_brauerQuot_eq_sum_lt_prime 3]
    rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide),
      blockCount_jordanBlock (ZMod 3) (by decide : 0 < 2) 1,
      blockCount_jordanBlock (ZMod 3) (by decide : 0 < 2) 2]
    decide
  have _ := barrier_B11_prop31 3 (jordanBlock (ZMod 3) 3) 3
  have hlow3 : ∀ s, Odd s → s < 3 → s ≤ 3 →
      finrank (ZMod 3) (BrauerQuot 3 (extMap s (jordanBlock (ZMod 3) 3))) = 0 := by
    intro s hs hlt _
    have hs1 : s = 1 := by obtain ⟨t, ht⟩ := hs; omega
    subst hs1
    rw [finrank_brauerQuot_eq_sum_lt_prime 3, show Finset.Ico 1 3 = {1, 2} by decide,
      Finset.sum_pair (by decide), blockCount_extMap_one, blockCount_extMap_one,
      blockCount_jordanBlock (ZMod 3) (by decide : 0 < 3) 1,
      blockCount_jordanBlock (ZMod 3) (by decide : 0 < 3) 2]
    decide
  have hpos3 : 0 < finrank (ZMod 3) (BrauerQuot 3 (extMap 3 (jordanBlock (ZMod 3) 3))) := by
    rw [finrank_brauerQuot_eq_sum_lt_prime 3, show Finset.Ico 1 3 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    have h1 : blockCount (extMap 3 (jordanBlock (ZMod 3) 3)) 1 = 1 := by
      have h := blockCount_extMap_finrank (isUnipotent_jordanBlock (ZMod 3) 3) 1
      rw [Module.finrank_fin_fun] at h
      simpa using h
    omega
  have hb11_lt := (barrier_B11_of_brauerQuot_vanish 3 (jordanBlock (ZMod 3) 3) 3 hlow3 hpos3).2.1
  have hζ : (4 : ZMod 19) ^ 6 + (4 : ZMod 19) ^ 3 + 1 = 0 := by decide
  have _ := betaMult3_fourier_eq (4 : ZMod 19) hζ 4 ⟨0, by decide⟩
  have _ := betaMult3_4_eq
  have _ := betaMult3_5_eq
  have _ := betaMult3_7_eq ⟨0, by decide⟩
  have _ := betaCharPoly_J7 (4 : ZMod 19) hζ
  have _ := blockCount_extMap_3_J7_char3 (K := ZMod 3) 7
  have hb12 := barrier_B12_beta_fails_char3 (K := ZMod 3) (4 : ZMod 19) hζ
  exact ⟨hbr, hb11_lt, hb12.1, hb12.2.2.2.1, hb12.2.2.2.2⟩

end OddPBarrier.Sanity
