module

public import OddPJordan.Statements
public import Mathlib.Algebra.Field.ZMod

set_option linter.style.header false

/-!
# Non-Vacuity and Sanity Checks for `OddPJordan`

Concrete instantiations over `ZMod 3`, `ZMod 5`, and `ZMod 7` demonstrating that the hypotheses of
every major formalized theorem in `OddPJordan.Statements` are jointly satisfiable and non-vacuous.
-/

@[expose] public section

namespace OddPJordan.Sanity

open Module Polynomial SpinJordan OddPBarrier OddPJordan
open scoped TensorProduct

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private lemma jordanBlock_two_pow_three : jordanBlock (ZMod 3) 2 ^ 3 = 1 := by
  have hjb : jordanBlock (ZMod 3) 2 = 1 + shift (ZMod 3) 2 := by
    rw [← jordanBlock_sub_one]; abel
  have hs2 : shift (ZMod 3) 2 ^ 2 = 0 := shift_pow_self (ZMod 3) 2
  have hmul : (1 + shift (ZMod 3) 2) * (1 + shift (ZMod 3) 2) =
      1 + (2 : ZMod 3) • shift (ZMod 3) 2 := by
    rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, ← sq, hs2, add_zero, add_assoc]
    congr 1
    rw [show (2 : ZMod 3) = 1 + 1 by decide, add_smul, one_smul]
  rw [hjb, pow_succ, pow_two, hmul, mul_add, mul_one, add_mul, one_mul,
    smul_mul_assoc, ← sq, hs2, smul_zero, add_zero, add_assoc]
  have h3 : (2 : ZMod 3) • shift (ZMod 3) 2 + shift (ZMod 3) 2 = 0 := by
    calc (2 : ZMod 3) • shift (ZMod 3) 2 + shift (ZMod 3) 2
        = ((2 : ZMod 3) + 1) • shift (ZMod 3) 2 := by rw [add_smul, one_smul]
      _ = (0 : ZMod 3) • shift (ZMod 3) 2 := by rw [show (2 : ZMod 3) + 1 = 0 by decide]
      _ = 0 := zero_smul (ZMod 3) _
  rw [h3, add_zero]

private lemma jordanBlock_four_sub_one_pow_nine :
    (jordanBlock (ZMod 3) 4 - 1) ^ (3 * 3 ^ 1) = 0 := by
  rw [jordanBlock_sub_one, show 3 * 3 ^ 1 = 4 + 5 by rfl, pow_add, shift_pow_self, zero_mul]

/-- **Layer-functor, Lemma Z, and `Δ`-adic layer witnesses** over `𝔽_3`. -/
theorem sanity_layerFunctors :
    finrank (ZMod 3) (BottomLayer (jordanBlock (ZMod 3) 2 - 1) 2) = 1 ∧
    blockCount (deltaLayerMap 3 (jordanBlock (ZMod 3) 4) 1) 1 = 1 ∧
    InIp 3 (jordanBlock (ZMod 3) 3) ∧
    (∀ a s, 1 ≤ s → s ≤ 2 → blockCount (deltaLayerMap 3 (jordanBlock (ZMod 3) 3) a) s = 0) ∧
    bottomLayerHom
      (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2) - 1)
      (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2) - 1)
      (TensorProduct.map (shift (ZMod 3) 2) LinearMap.id)
      (shift2_tensor_intertwine (jordanBlock (ZMod 3) 2)) 1 = 0 := by
  have hfin : finrank (ZMod 3) (BottomLayer (jordanBlock (ZMod 3) 2 - 1) 2) = 1 := by
    rw [finrank_bottomLayer_eq_blockCount _ (by decide),
      blockCount_jordanBlock (ZMod 3) (by decide : 0 < 2) 2]
    simp
  have hdel : blockCount (deltaLayerMap 3 (jordanBlock (ZMod 3) 4) 1) 1 = 1 := by
    rw [deltaLayer_blockCount (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 4) 1
      le_rfl (by decide), blockCount_jordanBlock (ZMod 3) (by decide : 0 < 4) 4]
    simp
  have hIp3 : InIp 3 (jordanBlock (ZMod 3) 3) := by
    intro c hc
    rw [blockCount_jordanBlock (ZMod 3) (by decide : 0 < 3) c]
    have hne : c ≠ 3 := by rintro rfl; exact hc (dvd_refl 3)
    simp [hne]
  have hdel3 := (inIp_iff_deltaLayer_free (K := ZMod 3) 3
    (isUnipotent_jordanBlock (ZMod 3) 3)).mp hIp3
  have _ := sdim_eq_sum_bottomLayer (K := ZMod 3) 3 (by decide) (i := 1) le_rfl
    jordanBlock_four_sub_one_pow_nine
  have _ := layer_parity_criterion (K := ZMod 3) 3 (by decide) (i := 1) le_rfl
    jordanBlock_four_sub_one_pow_nine 0
  have _ := square_zero_layer_readoff (K := ZMod 3) 3 1 (u := jordanBlock (ZMod 3) 2)
    (by rw [pow_one, jordanBlock_two_pow_three, sub_self, zero_pow (by decide)])
  have hz := (lemmaZ (K := ZMod 3) 3 jordanBlock_two_pow_three (k := 1) le_rfl (by decide)).2.2
  exact ⟨hfin, hdel, hIp3, hdel3, hz⟩

/-- **Kouwenhoven `(K2)` witnesses** over `𝔽_3` (`J_4`) and `𝔽_5` (`J_6`). -/
theorem sanity_K2 :
    (∀ m, 6 < m → blockCount (extMap 2 (jordanBlock (ZMod 3) 4)) m = 0) ∧
    blockCount (extMap 2 (jordanBlock (ZMod 3) 4)) 4 =
      blockCount (extMap 1 (jordanBlock (ZMod 3) 2)) 1 ∧
    (∀ m, 10 < m → blockCount (extMap 2 (jordanBlock (ZMod 5) 6)) m = 0) := by
  have hk3 := kouwenhoven_K2 (K := ZMod 3) 3 1 2
  have hk5 := kouwenhoven_K2 (K := ZMod 5) 5 1 2
  exact ⟨hk3.1, by simpa using hk3.2.1 1 le_rfl (by decide), hk5.1⟩

/-- **Heller shift, Kouwenhoven `(K1)`, and unconditional Theorem 1 witnesses** over `𝔽_3` and
`𝔽_5`. -/
theorem sanity_K1_and_theorem1 :
    blockCount (extMap 1 (jordanBlock (ZMod 3) 2)) 1 =
      blockCount (extMap 0 (jordanBlock (ZMod 3) 2)) 2 ∧
    blockCount (extMap 3 (jordanBlock (ZMod 3) 8)) 2 =
      blockCount (extMap 1 (jordanBlock (ZMod 3) 2)) 2 ∧
    HasParity 3 (extMap 3 (jordanBlock (ZMod 3) 8)) 0 ∧
    HasParity 3 (extMap 3 (jordanBlock (ZMod 3) 10)) 0 ∧
    ¬ SameModIp 3 (extEven (jordanBlock (ZMod 3) 2)) (extOdd (jordanBlock (ZMod 3) 2)) ∧
    ¬ SameModIp 5 (extEven (jordanBlock (ZMod 5) 6)) (extOdd (jordanBlock (ZMod 5) 6)) := by
  have hhs := heller_shift_extMap_jordanBlock_sub_one (K := ZMod 3) 3 1 1 (by decide)
    (j := 1) le_rfl (by decide)
  have hk1 := kouwenhoven_K1 (K := ZMod 3) 3 (by decide) 2 (by decide) 1
  have ht1s := theorem1_sub_one (K := ZMod 3) 3 (by decide) 2 3
  have ht1a := theorem1_add_one (K := ZMod 3) 3 (by decide) 2 (by decide) 3
  rw [show ((3 + 1 : ℕ) : ZMod 2) = 0 by decide] at ht1s ht1a
  have hsep3 := (theorem1_sub_one_half_spin_sep (K := ZMod 3) 3 (by decide) 1).2.2
  have hsep5 := (theorem1_add_one_half_spin_sep (K := ZMod 5) 5 (by decide) 1 le_rfl).2.2
  exact ⟨hhs, hk1.2.1 2 (by decide) (by decide), ht1s, ht1a, hsep3, hsep5⟩

/-- **Boolean rank fact and Theorem 2 (`Ten_{C_p}^{C_{p²}}(J_2)`) witnesses** over `𝔽_3`, `𝔽_5`,
and `𝔽_7`. -/
theorem sanity_theorem2 :
    Function.Injective (boolMulHomog (ZMod 5) 5 1 2) ∧
    Function.Surjective (boolMulHomog (ZMod 5) 5 1 2) ∧
    SameModIp 3 (tenJ2Op (ZMod 3) 3) (jordanBlock (ZMod 3) 8) ∧
    SameModIp 5 (tenJ2Op (ZMod 5) 5) (jordanBlock (ZMod 5) 22) ∧
    SameModIp 7 (tenJ2Op (ZMod 7) 7) (jordanBlock (ZMod 7) 44) :=
  ⟨boolean_rank_inj (K := ZMod 5) 5 (a := 1) (j := 2) (by decide) (by decide),
    boolean_rank_surj (K := ZMod 5) 5 (a := 1) (j := 2) (by decide) (by decide) (by decide),
    theorem2_ten_J2 (K := ZMod 3) 3 (by decide),
    theorem2_ten_J2 (K := ZMod 5) 5 (by decide),
    theorem2_ten_J2 (K := ZMod 7) 7 (by decide)⟩

/-- **Tensor induction, Ten–Heller Lemma, and Theorem T (Theorem 5) witnesses** over `𝔽_3` and
`𝔽_5`. -/
theorem sanity_tenHeller_and_theoremT :
    SameModIp 3 (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 2)) (jordanBlock (ZMod 3) 8) ∧
    SameModIp 5 (tenOp (ZMod 5) 5 (jordanBlock (ZMod 5) 4)) (jordanBlock (ZMod 5) 24) ∧
    SameModIp 3 (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 4))
      (LinearMap.prodMap (jordanBlock (ZMod 3) 26) (jordanBlock (ZMod 3) 8)) ∧
    SameModIp 5 (tenOp (ZMod 5) 5 (jordanBlock (ZMod 5) 6))
      (LinearMap.prodMap (jordanBlock (ZMod 5) 122) (jordanBlock (ZMod 5) 24)) ∧
    blockCount (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 4)) 5 = 0 := by
  have hinf := tenOp_inflation (K := ZMod 3) 3 (k := 1) (h := jordanBlock (ZMod 3) 3)
    (by rw [pow_one, jordanBlock_sub_one]; exact shift_pow_self (ZMod 3) 3)
  have _ := hinf
  have _ := tenOp_jordanBlock_prime_pow_free (K := ZMod 3) 3 (i := 1) le_rfl 1 (by decide)
  exact ⟨tenOp_jordanBlock_two_sameModIp (K := ZMod 3) 3 (by decide),
    tenHeller_J_sub_one (K := ZMod 5) 5 (by decide) (i := 1) le_rfl,
    theoremT (K := ZMod 3) 3 (by decide) (i := 1) le_rfl,
    theoremT (K := ZMod 5) 5 (by decide) (i := 1) le_rfl,
    theoremT_even_parity (K := ZMod 3) 3 (by decide) (i := 1) le_rfl 5 (by decide) (by decide)⟩

/-- **Lucas closure, `J_1`-quotient algebra, and graded `Ten`/`Λ` witnesses** over `𝔽_3` and
`𝔽_5`. -/
theorem sanity_lucas_j1_and_tenExt :
    InIp 3 (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 3)) ∧
    blockCount (extMap 3 (jordanBlock (ZMod 5) 4)) 2 ≤
      blockCount (TensorProduct.map (extMap 1 (jordanBlock (ZMod 5) 4))
        (extMap 2 (jordanBlock (ZMod 5) 4))) 2 ∧
    finrank (ZMod 3) (j1ExtQuot (jordanBlock (ZMod 3) 4) 0) = 1 ∧
    Function.Injective (j1ExtProdMap (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2) 2) ∧
    SameModIp 3 (tenOp (ZMod 3) 3 (sumFunOp (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2)))
      (LinearMap.prodMap (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 2))
        (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 2))) ∧
    InIp 3 (tenOp (ZMod 3) 3 (curryIndOp 3 (jordanBlock (ZMod 3) 2))) ∧
    InIp 3 (extMap 2 (jordanBlock (ZMod 3) 6)) ∧
    SameModIp 3 (extMap 3 (jordanBlock (ZMod 3) 6))
      (tenOp (ZMod 3) 3 (extMapBasisOp 1 (jordanBlock (ZMod 3) 2))) := by
  have hIp3 : InIp 3 (jordanBlock (ZMod 3) 3) := by
    intro c hc
    rw [blockCount_jordanBlock (ZMod 3) (by decide : 0 < 3) c]
    have hne : c ≠ 3 := by rintro rfl; exact hc (dvd_refl 3)
    simp [hne]
  have _ := lucas_parity_closure_lt_two_mul 5 (d := 8) (by decide) Set.univ
    (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial)
  have _ := j1ExtMul_comm (jordanBlock (ZMod 3) 4) 1 1
  have _ := blockCount_tenOp_prodFunOp (K := ZMod 3) 3 (jordanBlock (ZMod 3) 2)
    (jordanBlock (ZMod 3) 2) 1
  have hpd := j1ExtQuot_poincare_duality (isUnipotent_jordanBlock (ZMod 3) 4)
  exact ⟨inIp_tensor_right (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 2)
      (isUnipotent_jordanBlock (ZMod 3) 3) hIp3,
    wedge_summand_of_choose_ne_zero (jordanBlock (ZMod 5) 4) (a := 3) (b := 1)
      (by decide) (by decide) 2,
    hpd.2.1,
    j1ExtProdMap_injective (isUnipotent_jordanBlock (ZMod 3) 2)
      (isUnipotent_jordanBlock (ZMod 3) 2) 2,
    tenOp_prodMap_sameModIp (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 2)
      (isUnipotent_jordanBlock (ZMod 3) 2),
    tenOp_cyclicIndOp_inIp (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 2),
    extMap_jordanBlock_mul_prime_inIp (K := ZMod 3) 3 (e := 2) (by decide) (a := 2) (by decide),
    extMap_jordanBlock_mul_prime_sameModIp (K := ZMod 3) 3 (by decide) (e := 2) (by decide) 1⟩

/-- **Quiet-species digit rule and `λ`-superdimension `(WB_core)` equivalence witnesses** over
`𝔽_3` and `𝔽_5`, including the unconditional half-spin separation of `J_4` over `𝔽_3` via
`half_spin_sep_of_sdim_extMap`. -/
theorem sanity_quiet_and_lambda :
    Fintype.card {lv : Fin 2 → Fin 3 //
      Odd (lv 0).1 ∧ ∀ i : Fin 2, 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} = 2 ∧
    Fintype.card {lv : Fin 2 → Fin 5 //
      Odd (lv 0).1 ∧ ∀ i : Fin 2, 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} = 6 ∧
    Fintype.card {lv : Fin 2 → Fin 3 // ∀ i : Fin 2, Even (lv i).1} = 4 ∧
    ((1 + X : (ZMod 5)[X]) ^ 0 * (1 - X) ^ 4) = (1 + C ((-1 : ZMod 5) ^ 5) * X) ^ 4 ∧
    sdim 3 (extEven (jordanBlock (ZMod 3) 4)) - sdim 3 (extOdd (jordanBlock (ZMod 3) 4)) =
      (2 : ZMod 3) ^ 4 ∧
    ¬ ∃ e : ExtEven (ZMod 3) (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] ExtOdd (ZMod 3) (Fin 4 → ZMod 3),
        ∀ x, e (extEven (jordanBlock (ZMod 3) 4) x) = extOdd (jordanBlock (ZMod 3) 4) (e x) := by
  have hq3 : Fintype.card {lv : Fin 2 → Fin 3 //
      Odd (lv 0).1 ∧ ∀ i : Fin 2, 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} = 2 := by
    simpa using card_quiet_species 3 (by decide) 1
  have hq5 : Fintype.card {lv : Fin 2 → Fin 5 //
      Odd (lv 0).1 ∧ ∀ i : Fin 2, 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} = 6 := by
    simpa using card_quiet_species 5 (by decide) 1
  have hm3 : Fintype.card {lv : Fin 2 → Fin 3 // ∀ i : Fin 2, Even (lv i).1} = 4 := by
    simpa using card_mirror_species 3 (by decide) 1
  have _ := quiet_species_digit_rule 3 (by decide) (-1 : (ZMod 3)ˣ) (RingHom.id _) rfl 1
  have _ := mirror_species_digit_rule 3 (by decide) (-1 : (ZMod 3)ˣ) (RingHom.id _) rfl 1
  have _ := poly_mod_p_factorization 5 (by decide) (n₁ := 2) (m₁ := 2) (n₂ := 2) (m₂ := 2) rfl
  have hcoeff1 : (((1 + X : (ZMod 5)[X]) ^ 0 * (1 - X) ^ 4).coeff 1) =
      (-1 : ZMod 5) ^ (4 + 1) * (4 : ZMod 5) := by
    rw [pow_zero, one_mul]
    have hsub : (1 - X : (ZMod 5)[X]) ^ 4 =
        1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4 := by ring
    rw [hsub]
    simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_one, mul_one, coeff_X_pow,
      OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, add_zero, sub_zero, Nat.reduceAdd, coeff_one]
    decide
  have hlam := lambda_sdim_of_lt_two_mul 5 (by decide) (m := 4) (nPos := 0) (nNeg := 4)
    rfl (by decide) (by decide) hcoeff1
  have _ := lambda_sdim_iff_wb_core 5 (by decide) (m := 4) (nPos := 0) (nNeg := 4)
    rfl (by decide) hcoeff1
  have hsdim4 : ∀ r ≤ finrank (ZMod 3) (Fin 4 → ZMod 3),
      sdim 3 (extMap r (jordanBlock (ZMod 3) 4)) =
        (-1 : ZMod 3) ^ r * ((finrank (ZMod 3) (Fin 4 → ZMod 3)).choose r : ZMod 3) := by
    intro r _
    exact sdim_extMap_of_hasParity 3 (isUnipotent_jordanBlock (ZMod 3) 4) r
      (theorem1_add_one (K := ZMod 3) 3 (by decide) 1 le_rfl r)
  have _ := wb_core_of_hasParity 3 (by decide) (isUnipotent_jordanBlock (ZMod 3) 4) 1
    (theorem1_add_one (K := ZMod 3) 3 (by decide) 1 le_rfl 3)
  have hsep := half_spin_sep_of_sdim_extMap 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 4) hsdim4
  have hsep1 : sdim 3 (extEven (jordanBlock (ZMod 3) 4)) -
      sdim 3 (extOdd (jordanBlock (ZMod 3) 4)) = (2 : ZMod 3) ^ 4 :=
    hsep.1.trans (congrArg ((2 : ZMod 3) ^ ·) (Module.finrank_fin_fun (ZMod 3)))
  exact ⟨hq3, hq5, hm3, hlam, hsep1, hsep.2⟩

end OddPJordan.Sanity
