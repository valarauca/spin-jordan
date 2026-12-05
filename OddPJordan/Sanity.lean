module

public import OddPJordan.Statements
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option linter.style.header false

/-!
# Non-Vacuity and Sanity Checks for `OddPJordan`

Concrete instantiations over `ZMod 2`, `ZMod 3`, `ZMod 5`, `ZMod 7`, `ℤ`, and `ℚ` demonstrating
that the hypotheses of every cataloged theorem in `OddPJordan.Statements` are jointly satisfiable
and non-vacuous.
-/

@[expose] public section

namespace OddPJordan.Sanity

open Module Polynomial SpinJordan OddPBarrier OddPJordan
open scoped TensorProduct

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private lemma jordanBlock_two_pow_three : jordanBlock (ZMod 3) 2 ^ 3 = 1 := by
  simpa [pow_one] using
    jordanBlock_pow_prime_pow (K := ZMod 3) 3 (d := 2) (e := 1) (by decide)

private lemma jordanBlock_four_sub_one_pow_nine :
    (jordanBlock (ZMod 3) 4 - 1) ^ (3 * 3 ^ 1) = 0 := by
  rw [jordanBlock_sub_one, show 3 * 3 ^ 1 = 4 + 5 by rfl, pow_add, shift_pow_self, zero_mul]

private lemma jordanBlock_three_inIp : InIp 3 (jordanBlock (ZMod 3) 3) := by
  intro c hc
  rw [blockCount_jordanBlock (ZMod 3) (by decide : 0 < 3) c]
  have hne : c ≠ 3 := by rintro rfl; exact hc (dvd_refl 3)
  simp [hne]

private lemma shift_two_pow_three : shift (ZMod 3) 2 ^ 3 = 0 :=
  shift_pow_eq_zero_of_le (ZMod 3) (by decide)

private lemma hasParity_J2_char3 : HasParity 3 (jordanBlock (ZMod 3) 2) 0 := by
  intro c hc hne
  rw [blockCount_jordanBlock (ZMod 3) (by decide : 0 < 2) c] at hne
  have h2 : c = 2 := by by_contra h; simp [h] at hne
  subst h2; decide

private lemma hasParity_J4_char3 : HasParity 3 (jordanBlock (ZMod 3) 4) 0 := by
  intro c hc hne
  rw [blockCount_jordanBlock (ZMod 3) (by decide : 0 < 4) c] at hne
  have h4 : c = 4 := by by_contra h; simp [h] at hne
  subst h4; decide

private lemma shift_two_inRad :
    IsInRad 3 (shift (ZMod 3) 2) (shift (ZMod 3) 2) (shift (ZMod 3) 2) := by
  refine ⟨fun _ ↦ rfl, fun c _ _ ↦ ?_⟩
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q fun v ↦ ?_
  rw [bottomLayerHom_mkQ, LinearMap.zero_apply]
  have hv0 : shift (ZMod 3) 2 v.1 = 0 := LinearMap.mem_ker.mp v.2.1
  have h0 : (⟨shift (ZMod 3) 2 v.1,
      mapsTo_ker_inf_range_pow_hom (shift (ZMod 3) 2) (fun _ ↦ rfl) (c - 1) ⟨v.1, v.2, rfl⟩⟩ :
      layerNum (shift (ZMod 3) 2) c) = 0 := Subtype.ext hv0
  rw [h0, Submodule.Quotient.mk_zero]

private lemma shift_two_ne_zero : shift (ZMod 3) 2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Module.End (ZMod 3) (Fin 2 → ZMod 3) ↦ f (Pi.single 1 1) 0) h
  simp [shift] at h1

/-- **Layer-functor, `Ver_p` tensor/negligibility, `p`-splitting, non-determination, Lemma Z, and
`Δ`-adic layer witnesses** over `𝔽_3`. -/
theorem sanity_layerFunctors :
    finrank (ZMod 3) (BottomLayer (jordanBlock (ZMod 3) 2 - 1) 2) = 1 ∧
    blockCount (deltaLayerMap 3 (jordanBlock (ZMod 3) 4) 1) 1 = 1 ∧
    InIp 3 (jordanBlock (ZMod 3) 3) ∧
    (∀ a s, 1 ≤ s → s ≤ 2 → blockCount (deltaLayerMap 3 (jordanBlock (ZMod 3) 3) a) s = 0) ∧
    bottomLayerHom
      (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2) - 1)
      (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2) - 1)
      (TensorProduct.map (shift (ZMod 3) 2) LinearMap.id)
      (shift2_tensor_intertwine (jordanBlock (ZMod 3) 2)) 1 = 0 ∧
    ¬ SameModIp 3 (jordanBlock (ZMod 3) 4)
      (LinearMap.prodMap (jordanBlock (ZMod 3) 8) (jordanBlock (ZMod 3) 2)) ∧
    IsNegligible (shift (ZMod 3) 2) (shift (ZMod 3) 2) (shift (ZMod 3) 2) ∧
    HasParity 3 (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 4)) 1 := by
  have hfin : finrank (ZMod 3) (BottomLayer (jordanBlock (ZMod 3) 2 - 1) 2) = 1 := by
    rw [finrank_bottomLayer_eq_blockCount _ (by decide),
      blockCount_jordanBlock (ZMod 3) (by decide : 0 < 2) 2]
    simp
  have hdel : blockCount (deltaLayerMap 3 (jordanBlock (ZMod 3) 4) 1) 1 = 1 := by
    rw [deltaLayer_blockCount (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 4) 1
      le_rfl (by decide), blockCount_jordanBlock (ZMod 3) (by decide : 0 < 4) 4]
    simp
  have hIp3 : InIp 3 (jordanBlock (ZMod 3) 3) := jordanBlock_three_inIp
  have hdel3 := (inIp_iff_deltaLayer_free (K := ZMod 3) 3
    (isUnipotent_jordanBlock (ZMod 3) 3)).mp hIp3
  have _ := blockCount_bottomLayerMap_eq_sum (K := ZMod 3) 3
    (isUnipotent_jordanBlock (ZMod 3) 4) 1 1 1 (by rw [Module.finrank_fin_fun])
  have _ := blockCount_bottomLayerMap_lt (K := ZMod 3) 3 (i := 1)
    jordanBlock_four_sub_one_pow_nine (c := 1) (β := 1) le_rfl (by decide) le_rfl (by decide)
  have _ := sameModIp_of_bottomLayer_sameModIp (K := ZMod 3) 3 (i := 1) le_rfl
    jordanBlock_four_sub_one_pow_nine jordanBlock_four_sub_one_pow_nine
    (fun _ _ _ _ _ ↦ rfl)
  have _ := sdim_eq_sum_bottomLayer (K := ZMod 3) 3 (by decide) (i := 1) le_rfl
    jordanBlock_four_sub_one_pow_nine
  have _ := layer_parity_criterion (K := ZMod 3) 3 (by decide) (i := 1) le_rfl
    jordanBlock_four_sub_one_pow_nine 0
  have _ := square_zero_layer_readoff (K := ZMod 3) 3 1 (u := jordanBlock (ZMod 3) 2)
    (by rw [pow_one, jordanBlock_two_pow_three, sub_self, zero_pow (by decide)])
  have hneg : IsNegligible (shift (ZMod 3) 2) (shift (ZMod 3) 2) (shift (ZMod 3) 2) :=
    (isNegligible_iff_bottomLayerHom_zero (K := ZMod 3) 3
      shift_two_pow_three shift_two_pow_three (f := shift (ZMod 3) 2) (fun _ ↦ rfl)).mpr
      (fun c hc1 hcp ↦ shift_two_inRad.2 c hc1 (by omega))
  have _ := isNegligible_tensor_right (K := ZMod 3) 3 shift_two_pow_three hneg
  have _ := isNegligible_tensor_left (K := ZMod 3) 3 shift_two_pow_three hneg
  have _ := exists_pSplit_equiv (K := ZMod 3) 3 shift_two_pow_three
  have hcomm2 : Commute (shift (ZMod 3) 2) (jordanBlock (ZMod 3) 2) := by
    rw [← jordanBlock_sub_one]; exact Commute.sub_left (Commute.refl _) (Commute.one_left _)
  have _ := blockCount_bottomLayerMap_tensor (K := ZMod 3) 3
    shift_two_pow_three shift_two_pow_three hcomm2 hcomm2 (c := 1) le_rfl (by decide) 1
  have hten := hasParity_tensor_unconditional (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_jordanBlock (ZMod 3) 4)
    hasParity_J2_char3 hasParity_J4_char3
  have _ := blockCount_tensor_jordanBlock_prime_pow (K := ZMod 3) 3 1
    (g := jordanBlock (ZMod 3) 2) (by simpa [pow_one] using jordanBlock_two_pow_three) 3
  have _ := blockCount_tensor_jordanBlock_sub_one (K := ZMod 3) 3 (i := 1) (b := 2)
    le_rfl (by decide) (by decide) 1
  have _ := blockCount_tensor_jordanBlock_add_one_le (K := ZMod 3) 3 (i := 1) (b := 2)
    (by decide) (by decide) 5
  have _ := bottomLayer_chain_ambiguity (K := ZMod 3) 3 (i := 1) (b := 1)
    le_rfl le_rfl (by decide) (by decide)
  have _ := blockCount_h0LayerMap_jordanBlock (K := ZMod 3) 3 (i := 1) (a := 1) (b := 1)
    (by decide) (by decide) 3
  have hz := (lemmaZ (K := ZMod 3) 3 jordanBlock_two_pow_three (k := 1) le_rfl (by decide)).2.2
  have hnd := (barrier_layers_lt_p_not_determining (K := ZMod 3)).2.2.2
  exact ⟨hfin, hdel, hIp3, hdel3, hz, hnd, hneg, by simpa using hten⟩

/-- **Kouwenhoven `(K2)` witnesses** over `𝔽_3` (`J_4`) and `𝔽_5` (`J_6`). -/
theorem sanity_K2 :
    (∀ m, 6 < m → blockCount (extMap 2 (jordanBlock (ZMod 3) 4)) m = 0) ∧
    blockCount (extMap 2 (jordanBlock (ZMod 3) 4)) 4 =
      blockCount (extMap 1 (jordanBlock (ZMod 3) 2)) 1 ∧
    (∀ m, 10 < m → blockCount (extMap 2 (jordanBlock (ZMod 5) 6)) m = 0) := by
  have hk3 := kouwenhoven_K2 (K := ZMod 3) 3 1 2
  have hk5 := kouwenhoven_K2 (K := ZMod 5) 5 1 2
  exact ⟨hk3.1, by simpa using hk3.2.1 1 le_rfl (by decide), hk5.1⟩

/-- **Heller shift, Kouwenhoven `(K1)` (including Lemmas 1–2 and char-2 counterexample), Nam–Oh
Lemma 4.7, Theorem 1, and B11 Cor. 3.2 witnesses** over `𝔽_2`, `𝔽_3`, and `𝔽_5`. -/
theorem sanity_K1_and_theorem1 :
    blockCount (extMap 1 (jordanBlock (ZMod 3) 2)) 1 =
      blockCount (extMap 0 (jordanBlock (ZMod 3) 2)) 2 ∧
    blockCount (extMap 3 (jordanBlock (ZMod 3) 8)) 2 =
      blockCount (extMap 1 (jordanBlock (ZMod 3) 2)) 2 ∧
    HasParity 3 (extMap 3 (jordanBlock (ZMod 3) 8)) 0 ∧
    HasParity 3 (extMap 3 (jordanBlock (ZMod 3) 10)) 0 ∧
    ¬ SameModIp 3 (extEven (jordanBlock (ZMod 3) 2)) (extOdd (jordanBlock (ZMod 3) 2)) ∧
    ¬ SameModIp 5 (extEven (jordanBlock (ZMod 5) 6)) (extOdd (jordanBlock (ZMod 5) 6)) ∧
    q7GenSubspace 3 (jordanBlock (ZMod 3) (3 ^ 2 - 1)) 3 < ⊤ ∧
    q7GenSubspace 5 (jordanBlock (ZMod 5) (5 ^ 2 - 1)) 5 < ⊤ ∧
    blockCount (extMap 2 (jordanBlock (ZMod 2) 3)) 3 = 1 := by
  let ι13 : (Fin 1 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
    LinearMap.single (ZMod 3) (fun _ : Fin 3 ↦ ZMod 3) 0 ∘ₗ LinearMap.proj 0
  let π32 : (Fin 3 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
    LinearMap.pi fun i : Fin 2 ↦ LinearMap.proj i.succ
  have hι_inj : Function.Injective ι13 := fun x y hxy ↦ by
    ext i; fin_cases i
    have := congrFun hxy 0
    simpa [ι13] using this
  have hπ_surj : Function.Surjective π32 := fun y ↦ by
    refine ⟨Fin.cons 0 y, ?_⟩
    ext i; simp [π32]
  have hexact : LinearMap.range ι13 = LinearMap.ker π32 := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ι13, π32, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.single_apply]
    constructor
    · rintro ⟨x, rfl⟩; ext i; simp [Fin.succ_ne_zero]
    · intro hv
      refine ⟨fun _ ↦ v 0, ?_⟩
      ext j
      refine Fin.cases (by simp) (fun i ↦ ?_) j
      have hi := congrFun hv i
      simpa [Fin.succ_ne_zero] using hi.symm
  have hι_map : ∀ a, ι13 (jordanBlock (ZMod 3) 1 a) = jordanBlock (ZMod 3) 3 (ι13 a) := by
    intro a; ext j
    fin_cases j <;> simp [ι13, jordanBlock, shift]
  have hπ_map : ∀ x, π32 (jordanBlock (ZMod 3) 3 x) = jordanBlock (ZMod 3) 2 (π32 x) := by
    intro x; ext i
    fin_cases i <;> simp [π32, jordanBlock, shift]
  have hfree3 : ∀ c, c ≠ 3 → blockCount (jordanBlock (ZMod 3) 3) c = 0 := fun c hc ↦ by
    rw [blockCount_jordanBlock (ZMod 3) (by decide : 0 < 3) c]; simp [hc]
  have _ := heller_shift_blockCount ι13 π32 hι_inj hπ_surj hexact hι_map hπ_map
    (by rw [jordanBlock_sub_one]; exact shift_pow_self (ZMod 3) 3) hfree3
  have hhs := heller_shift_extMap_jordanBlock_sub_one (K := ZMod 3) 3 1 1 (by decide)
    (j := 1) le_rfl (by decide)
  have _ := k1_lemma1 (K := ZMod 3) 3 (by decide) 2 (by decide) 1
  have hP2 : ∀ c, c ≠ 1 → c ≠ 3 →
      blockCount (jordanBlock (ZMod 3) 2 ^ (3 ^ (2 - 1))) c = 0 := by
    intro c hc1 _
    rw [show 3 ^ (2 - 1) = 3 by decide, jordanBlock_two_pow_three]
    have hrk : ∀ k, 1 ≤ k →
        rankSeq (1 : Module.End (ZMod 3) (Fin 2 → ZMod 3)) k = 0 := fun k hk ↦ by
      rw [rankSeq, sub_self, zero_pow (by omega), LinearMap.range_zero, finrank_bot]
    cases c with
    | zero => simp [blockCount]
    | succ c =>
      cases c with
      | zero => omega
      | succ c' =>
        simp only [blockCount, Nat.add_sub_cancel]
        rw [hrk (c' + 1) (by omega), hrk (c' + 2) (by omega), hrk (c' + 3) (by omega)]
  have _ := k1_lemma2 (K := ZMod 3) 3 (by decide) 2 (by decide) (jordanBlock (ZMod 3) 2)
    (by rw [jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le (ZMod 3) (by decide)) hP2
  have hk1 := kouwenhoven_K1 (K := ZMod 3) 3 (by decide) 2 (by decide) 1
  have ht1s := theorem1_sub_one (K := ZMod 3) 3 (by decide) 2 3
  have ht1a := theorem1_add_one (K := ZMod 3) 3 (by decide) 2 3
  rw [show ((3 + 1 : ℕ) : ZMod 2) = 0 by decide] at ht1s ht1a
  have hsep3 := (theorem1_sub_one_half_spin_sep (K := ZMod 3) 3 (by decide) 1).2.2
  have hsep5 := (theorem1_add_one_half_spin_sep (K := ZMod 5) 5 (by decide) 1).2.2
  have _ := nam_oh_lemma47 (K := ZMod 3) 3 (by decide) 2 (by decide) 1 (r := 1) (by decide)
  have hb11_3 := (barrier_B11_cor32_all_odd_p (K := ZMod 3) 3 (by decide)).2.2.1
  have hb11_5 := (barrier_B11_cor32_all_odd_p (K := ZMod 5) 5 (by decide)).2.2.1
  have hp2 := (k1_p2_counterexample (K := ZMod 2)).1
  exact ⟨hhs, hk1.2.1 2 (by decide) (by decide), ht1s, ht1a, hsep3, hsep5, hb11_3, hb11_5, hp2⟩

/-- **Boolean rank fact and Theorem 2 (`Ten_{C_p}^{C_{p²}}(J_2)`) witnesses** over `𝔽_3`, `𝔽_5`,
and `𝔽_7`. -/
theorem sanity_theorem2 :
    Function.Injective (boolMulHomog (ZMod 5) 5 1 2) ∧
    Function.Surjective (boolMulHomog (ZMod 5) 5 1 2) ∧
    SameModIp 3 (tenJ2Op (ZMod 3) 3) (jordanBlock (ZMod 3) 8) ∧
    SameModIp 5 (tenJ2Op (ZMod 5) 5) (jordanBlock (ZMod 5) 22) ∧
    SameModIp 7 (tenJ2Op (ZMod 7) 7) (jordanBlock (ZMod 7) 44) ∧
    blockCount (tenJ2Op (ZMod 3) 3) 8 = 1 :=
  ⟨boolean_rank_inj (K := ZMod 5) 5 (a := 1) (j := 2) (by decide) (by decide),
    boolean_rank_surj (K := ZMod 5) 5 (a := 1) (j := 2) (by decide) (by decide) (by decide),
    theorem2_ten_J2 (K := ZMod 3) 3 (by decide),
    theorem2_ten_J2 (K := ZMod 5) 5 (by decide),
    theorem2_ten_J2 (K := ZMod 7) 7 (by decide),
    by simpa using theorem2_ten_J2_blockCount (K := ZMod 3) 3 (by decide) 8 (by decide)⟩

/-- **Cyclic induction, twisted cyclic operators, Tensor induction, Ten–Heller Lemma, and Theorem T
(Theorem 5) witnesses** over `𝔽_3` and `𝔽_5`. -/
theorem sanity_tenHeller_and_theoremT :
    SameModIp 3 (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 2)) (jordanBlock (ZMod 3) 8) ∧
    SameModIp 5 (tenOp (ZMod 5) 5 (jordanBlock (ZMod 5) 4)) (jordanBlock (ZMod 5) 24) ∧
    SameModIp 3 (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 4))
      (LinearMap.prodMap (jordanBlock (ZMod 3) 26) (jordanBlock (ZMod 3) 8)) ∧
    SameModIp 5 (tenOp (ZMod 5) 5 (jordanBlock (ZMod 5) 6))
      (LinearMap.prodMap (jordanBlock (ZMod 5) 122) (jordanBlock (ZMod 5) 24)) ∧
    blockCount (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 4)) 5 = 0 ∧
    blockCount (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 2)) 8 = 1 := by
  have _ := blockCount_cyclicIndOp (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 2)
  have _ := inIp_of_cyclic_pieces (K := ZMod 3) 3
    (u := cyclicIndOp (ZMod 3) 3 (jordanBlock (ZMod 3) 2))
    (isUnipotent_jordanBlock (ZMod 3) 2) (LinearEquiv.refl _ _) (fun _ ↦ rfl)
  let A2 : Fin 3 → Module.End (ZMod 3) (Fin 2 → ZMod 3) := fun _ ↦ jordanBlock (ZMod 3) 2
  let A2i : Fin 3 → Module.End (ZMod 3) (Fin 2 → ZMod 3) := fun _ ↦ jordanBlock (ZMod 3) 2 ^ 2
  have hAI : ∀ i, A2 i * A2i i = 1 := fun _ ↦ by
    change jordanBlock (ZMod 3) 2 * jordanBlock (ZMod 3) 2 ^ 2 = 1
    rw [← pow_succ', jordanBlock_two_pow_three]
  have hIA : ∀ i, A2i i * A2 i = 1 := fun _ ↦ by
    change jordanBlock (ZMod 3) 2 ^ 2 * jordanBlock (ZMod 3) 2 = 1
    rw [← pow_succ, jordanBlock_two_pow_three]
  obtain ⟨eTw, heTw⟩ := twistedCyclicOp_conj_cyclicIndOp (K := ZMod 3) 3 A2 A2i hAI hIA
  have htw_unip : IsUnipotent (twistedCyclicOp (ZMod 3) 3 A2) := by
    have hmon_eq : A2 ⟨0, by decide⟩ * prefixProd A2 (3 - 1) (by decide) = 1 := by
      change jordanBlock (ZMod 3) 2 * (jordanBlock (ZMod 3) 2 * (jordanBlock (ZMod 3) 2 * 1)) = 1
      rw [mul_one, ← pow_two, ← pow_succ', jordanBlock_two_pow_three]
    have hpow3 : cyclicIndOp (ZMod 3) 3
        (A2 ⟨0, by decide⟩ * prefixProd A2 (3 - 1) (by decide)) ^ 3 = 1 := by
      rw [hmon_eq]
      apply LinearMap.ext; intro v; funext i
      rw [pow_succ', pow_succ', pow_one, Module.End.mul_apply, Module.End.mul_apply,
        Module.End.one_apply]
      fin_cases i <;> simp [cyclicIndOp]
    have hcyc3 : (cyclicIndOp (ZMod 3) 3
        (A2 ⟨0, by decide⟩ * prefixProd A2 (3 - 1) (by decide)) - 1) ^ 3 = 0 := by
      have h3 := sub_one_pow_prime_pow (K := ZMod 3) 3
        (cyclicIndOp (ZMod 3) 3 (A2 ⟨0, by decide⟩ * prefixProd A2 (3 - 1) (by decide))) 1
      rw [pow_one] at h3
      rw [h3, hpow3, sub_self]
    refine ⟨3, ?_⟩
    have hstep : ∀ n (v : Fin 3 → Fin 2 → ZMod 3),
        (((twistedCyclicOp (ZMod 3) 3 A2 - 1 : Module.End (ZMod 3) _) ^ n) :
          Module.End (ZMod 3) _) v =
        eTw.symm ((((cyclicIndOp (ZMod 3) 3
          (A2 ⟨0, by decide⟩ * prefixProd A2 (3 - 1) (by decide)) - 1 :
          Module.End (ZMod 3) _) ^ n) : Module.End (ZMod 3) _) (eTw v)) := by
      intro n
      induction n with
      | zero => intro v; simp
      | succ n ih =>
        intro v
        rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
        congr 2
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, heTw]
    apply LinearMap.ext; intro v
    rw [hstep 3 v, hcyc3]; simp
  have _ := inIp_of_twistedCyclicOp (K := ZMod 3) 3 htw_unip A2 (LinearEquiv.refl _ _) (fun _ ↦ rfl)
  have _ := tenOp_inflation (K := ZMod 3) 3 (k := 1) (h := jordanBlock (ZMod 3) 3)
    (by rw [pow_one, jordanBlock_sub_one]; exact shift_pow_self (ZMod 3) 3)
  have _ := tenOp_jordanBlock_prime_pow_free (K := ZMod 3) 3 (i := 1) le_rfl 1 (by decide)
  have hth_bc := tenHeller_J_sub_one_blockCount (K := ZMod 3) 3 (by decide) (i := 1) le_rfl 8
    (by decide)
  exact ⟨tenOp_jordanBlock_two_sameModIp (K := ZMod 3) 3 (by decide),
    tenHeller_J_sub_one (K := ZMod 5) 5 (by decide) (i := 1) le_rfl,
    theoremT (K := ZMod 3) 3 (by decide) (i := 1) le_rfl,
    theoremT (K := ZMod 5) 5 (by decide) (i := 1) le_rfl,
    theoremT_even_parity (K := ZMod 3) 3 (by decide) (i := 1) le_rfl 5 (by decide) (by decide),
    by simpa using hth_bc⟩

/-- **Lucas closure (non-vacuous at `d = 6, p = 3` and genuine parity sets), explicit wedge retract,
`J_1`-quotient Poincaré duality algebra, and graded `Ten`/`Λ` witnesses** over `𝔽_3` and `𝔽_5`. -/
theorem sanity_lucas_j1_and_tenExt :
    InIp 3 (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 3)) ∧
    InIp 3 (TensorProduct.map (jordanBlock (ZMod 3) 3) (jordanBlock (ZMod 3) 2)) ∧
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
      (tenOp (ZMod 3) 3 (extMapBasisOp 1 (jordanBlock (ZMod 3) 2))) ∧
    HasParity 3 (extMap 6 (jordanBlock (ZMod 3) 6)) ((6 + 1 : ℕ) : ZMod 2) := by
  have hIp3 : InIp 3 (jordanBlock (ZMod 3) 3) := jordanBlock_three_inIp
  have _ := wedge_retract_of_choose_ne_zero (jordanBlock (ZMod 5) 4) (a := 3) (b := 1)
    (by decide) (by decide)
  have hlaw3 := tensorParityLaw_unconditional (K := ZMod 3) 3 (by decide)
  have hlaw5 := tensorParityLaw_unconditional (K := ZMod 5) 5 (by decide)
  have _ := hasParity_tensor_of_tensorParityLaw (K := ZMod 3) 3 hlaw3
    (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_jordanBlock (ZMod 3) 4)
    hasParity_J2_char3 hasParity_J4_char3
  have hlow6 : ∀ r, r < 3 → r ≤ finrank (ZMod 3) (Fin 6 → ZMod 3) →
      HasParity 3 (extMap r (jordanBlock (ZMod 3) 6)) ((r + 1 : ℕ) : ZMod 2) :=
    fun r hr _ ↦ by
      have h := solve_prop64 (K := ZMod 3) 3 (by decide) (d := 6) (by decide) hr
      have heq : ((r * (6 - 1) + 1 : ℕ) : ZMod 2) = ((r + 1 : ℕ) : ZMod 2) := by
        change ((r * 5 + 1 : ℕ) : ZMod 2) = ((r + 1 : ℕ) : ZMod 2)
        push_cast; rw [show (5 : ZMod 2) = 1 by decide]; ring
      rwa [heq] at h
  have hb6 : ∀ j, 1 ≤ j → 2 * 3 ^ j ≤ finrank (ZMod 3) (Fin 6 → ZMod 3) →
      HasParity 3 (extMap (3 ^ j) (jordanBlock (ZMod 3) 6)) 0 := fun j hj hle ↦ by
    rw [Module.finrank_fin_fun] at hle
    have hj1 : j = 1 := by
      by_contra hne
      have h2 : 2 ≤ j := by omega
      have : 3 ^ 2 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) h2
      omega
    subst hj1
    have h3 := theorem3_prime_pow_mul (K := ZMod 3) 3 (by decide) (e := 2)
      (by decide) (by decide) 1 3
    have hpar0 : ((3 * (3 ^ 1 * 2 - 1) + 1 : ℕ) : ZMod 2) = 0 := by decide
    rw [hpar0] at h3
    exact h3
  have hev6 : Even (finrank (ZMod 3) (Fin 6 → ZMod 3)) := by
    rw [Module.finrank_fin_fun]; exact ⟨3, rfl⟩
  have hge6 : 2 ≤ finrank (ZMod 3) (Fin 6 → ZMod 3) := by
    rw [Module.finrank_fin_fun]; decide
  have hbc6 := hasParity_extMap_of_bCore 3 (by decide) hlaw3
    (isUnipotent_jordanBlock (ZMod 3) 6) hev6 hlow6 hb6 6 (by rw [Module.finrank_fin_fun])
  have _ := half_spin_sep_of_bCore 3 (by decide) hlaw3
    (isUnipotent_jordanBlock (ZMod 3) 6) hev6 hge6 hlow6 hb6
  have _ := lucas_parity_closure 3 6
    {a | HasParity 3 (extMap a (jordanBlock (ZMod 3) 6)) ((a + 1 : ℕ) : ZMod 2)}
    (fun a ha hle ↦ hlow6 a ha (by simpa [Module.finrank_fin_fun] using hle))
    (fun a hle ha c hc hne ↦ by
      rw [blockCount_extMap_compl (isUnipotent_jordanBlock (ZMod 3) 6)
        (r := 6 - a) (s := a) (by rw [Module.finrank_fin_fun]; omega)] at hne
      have hpa := ha c hc hne
      have heq : ((6 - a + 1 : ℕ) : ZMod 2) = ((a + 1 : ℕ) : ZMod 2) := by
        have h6 : 6 - a + a = 6 := Nat.sub_add_cancel hle
        have hmod : (6 - a + 1) % 2 = (a + 1) % 2 := by omega
        exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod
      rwa [heq])
    (fun a b hba _ hb hab hndvd c hc hne ↦ by
      have hnz : (a.choose b : ZMod 3) ≠ 0 := by
        rwa [Ne, ZMod.natCast_eq_zero_iff]
      have hle_bc := wedge_summand_of_choose_ne_zero (jordanBlock (ZMod 3) 6) hba hnz c
      have hne_t : blockCount (TensorProduct.map (extMap b (jordanBlock (ZMod 3) 6))
          (extMap (a - b) (jordanBlock (ZMod 3) 6))) c ≠ 0 := by omega
      have ht := hasParity_tensor_of_tensorParityLaw (K := ZMod 3) 3 hlaw3
        (OddPBarrier.isUnipotent_extMap 3 (isUnipotent_jordanBlock (ZMod 3) 6) b)
        (OddPBarrier.isUnipotent_extMap 3 (isUnipotent_jordanBlock (ZMod 3) 6) (a - b)) hb hab c hc
        hne_t
      have heq : (((b + 1 : ℕ) : ZMod 2) + ((a - b + 1 : ℕ) : ZMod 2) + 1) =
          ((a + 1 : ℕ) : ZMod 2) := by
        have : b + (a - b) = a := Nat.add_sub_of_le hba
        have hmod : (b + 1 + (a - b + 1) + 1) % 2 = (a + 1) % 2 := by omega
        have hc2 := (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod
        push_cast at hc2 ⊢
        exact hc2
      rwa [heq] at ht)
    (fun j hj hle ↦ by
      have h0 := hb6 j hj (by simpa [Module.finrank_fin_fun] using hle)
      have hodd : ((3 ^ j + 1 : ℕ) : ZMod 2) = 0 := by
        have : Odd (3 ^ j) := Odd.pow (by decide)
        obtain ⟨t, ht⟩ := this
        rw [ht]
        have hmod : (2 * t + 1 + 1) % 2 = 0 % 2 := by omega
        simpa using (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod
      change HasParity 3 (extMap (3 ^ j) (jordanBlock (ZMod 3) 6)) ((3 ^ j + 1 : ℕ) : ZMod 2)
      rwa [hodd])
  have _ := lucas_parity_closure_lt_two_mul 5 (d := 8) (by decide)
    {a | HasParity 5 (extMap a (jordanBlock (ZMod 5) 8)) ((a + 1 : ℕ) : ZMod 2)}
    (fun a ha _ ↦ by
      have h := solve_prop64 (K := ZMod 5) 5 (by decide) (d := 8) (by decide) ha
      have heq : ((a * (8 - 1) + 1 : ℕ) : ZMod 2) = ((a + 1 : ℕ) : ZMod 2) := by
        change ((a * 7 + 1 : ℕ) : ZMod 2) = ((a + 1 : ℕ) : ZMod 2)
        push_cast; rw [show (7 : ZMod 2) = 1 by decide]; ring
      rwa [heq] at h)
    (fun a hle ha c hc hne ↦ by
      rw [blockCount_extMap_compl (isUnipotent_jordanBlock (ZMod 5) 8)
        (r := 8 - a) (s := a) (by rw [Module.finrank_fin_fun]; omega)] at hne
      have hpa := ha c hc hne
      have heq : ((8 - a + 1 : ℕ) : ZMod 2) = ((a + 1 : ℕ) : ZMod 2) := by
        have hmod : (8 - a + 1) % 2 = (a + 1) % 2 := by omega
        exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod
      rwa [heq])
    (fun a b hba _ hb hab hndvd c hc hne ↦ by
      have hnz : (a.choose b : ZMod 5) ≠ 0 := by
        rwa [Ne, ZMod.natCast_eq_zero_iff]
      have hle_bc := wedge_summand_of_choose_ne_zero (jordanBlock (ZMod 5) 8) hba hnz c
      have hne_t : blockCount (TensorProduct.map (extMap b (jordanBlock (ZMod 5) 8))
          (extMap (a - b) (jordanBlock (ZMod 5) 8))) c ≠ 0 := by omega
      have ht := hasParity_tensor_of_tensorParityLaw (K := ZMod 5) 5 hlaw5
        (OddPBarrier.isUnipotent_extMap 5 (isUnipotent_jordanBlock (ZMod 5) 8) b)
        (OddPBarrier.isUnipotent_extMap 5 (isUnipotent_jordanBlock (ZMod 5) 8) (a - b)) hb hab c hc
        hne_t
      have heq : (((b + 1 : ℕ) : ZMod 2) + ((a - b + 1 : ℕ) : ZMod 2) + 1) =
          ((a + 1 : ℕ) : ZMod 2) := by
        have hmod : (b + 1 + (a - b + 1) + 1) % 2 = (a + 1) % 2 := by omega
        have hc2 := (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod
        push_cast at hc2 ⊢
        exact hc2
      rwa [heq] at ht)
  have hev4 : Even (finrank (ZMod 3) (Fin 4 → ZMod 3)) := by
    rw [Module.finrank_fin_fun]; exact ⟨2, rfl⟩
  have hge4 : 2 ≤ finrank (ZMod 3) (Fin 4 → ZMod 3) := by
    rw [Module.finrank_fin_fun]; decide
  have _ := n1_extEven_ge_two (isUnipotent_jordanBlock (ZMod 3) 4) hev4 hge4
  have hn1_odd4 : n1 (extOdd (jordanBlock (ZMod 3) 4)) = 0 :=
    n1_extOdd_eq_zero_of_parity 3 (jordanBlock (ZMod 3) 4) fun r hr ↦ by
      have ht := theorem1_add_one (K := ZMod 3) 3 (by decide) 1 r.1
      have hpar : ((r.1 + 1 : ℕ) : ZMod 2) = 0 := by
        obtain ⟨t, ht'⟩ := hr
        rw [ht']
        have hmod : (2 * t + 1 + 1) % 2 = 0 % 2 := by omega
        simpa using (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod
      simpa [hpar] using ht
  have _ := half_spin_sep_of_n1_extOdd_zero (isUnipotent_jordanBlock (ZMod 3) 4)
    hev4 hge4 hn1_odd4
  have _ := finrank_j1Quot_eq_n1 (jordanBlock (ZMod 3) 4)
  let B2 : (Fin 2 → ZMod 3) →ₗ[ZMod 3]
      Module.Dual (ZMod 3) (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    (LinearMap.id : Module.Dual (ZMod 3) (Fin 2 → ZMod 3) →ₗ[ZMod 3] _).flip
  have hB2_perf : B2.IsPerfPair :=
    ⟨(Module.evalEquiv (ZMod 3) (Fin 2 → ZMod 3)).bijective, Function.bijective_id⟩
  let g2 : Module.End (ZMod 3) (Module.Dual (ZMod 3) (Fin 2 → ZMod 3)) :=
    Module.Dual.transpose (jordanBlock (ZMod 3) 2 ^ 2)
  have hg2_unip : IsUnipotent g2 := by
    refine ⟨3, ?_⟩
    have hsub : (g2 - 1) ^ 3 = g2 ^ 3 - 1 := by
      simpa [pow_one] using sub_one_pow_prime_pow (K := ZMod 3) 3 g2 1
    have hpow : g2 ^ 3 = 1 := by
      rw [pow_succ, pow_succ, pow_one]
      apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro w
      simp only [g2, Module.End.mul_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
        Module.End.one_apply]
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add,
        show 2 + 2 + 2 = 3 * 2 by decide, pow_mul, jordanBlock_two_pow_three, one_pow,
        Module.End.one_apply]
    rw [hsub, hpow, sub_self]
  have hinv2 : ∀ x y, B2 (jordanBlock (ZMod 3) 2 x) (g2 y) = B2 x y := fun x y ↦ by
    change y ((jordanBlock (ZMod 3) 2 ^ 2) (jordanBlock (ZMod 3) 2 x)) = y x
    rw [← Module.End.mul_apply, ← pow_succ, jordanBlock_two_pow_three, Module.End.one_apply]
  have hf2_surj : Function.Surjective (jordanBlock (ZMod 3) 2) := fun v ↦
    ⟨(jordanBlock (ZMod 3) 2 ^ 2) v, by
      rw [← Module.End.mul_apply, ← pow_succ', jordanBlock_two_pow_three, Module.End.one_apply]⟩
  have hg2_surj : Function.Surjective g2 := fun φ ↦
    ⟨(Module.Dual.transpose (jordanBlock (ZMod 3) 2)) φ, by
      apply LinearMap.ext; intro v
      change φ (jordanBlock (ZMod 3) 2 ((jordanBlock (ZMod 3) 2 ^ 2) v)) = φ v
      rw [← Module.End.mul_apply, ← pow_succ', jordanBlock_two_pow_three, Module.End.one_apply]⟩
  have _ := j1QuotPairing_isPerfPair (isUnipotent_jordanBlock (ZMod 3) 2) hg2_unip hB2_perf hinv2
  have _ := j1QuotTensorMap_injective hf2_surj hg2_surj hf2_surj hg2_surj
    hB2_perf hinv2 hB2_perf hinv2
  have _ := j1ExtMul_comm (jordanBlock (ZMod 3) 4) 1 1
  have _ := tenOp_prodFunOp_conj (K := ZMod 3) 3 (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2) 0
  have _ := blockCount_tenOp_prodFunOp (K := ZMod 3) 3 (jordanBlock (ZMod 3) 2)
    (jordanBlock (ZMod 3) 2) 1
  have _ := extMap_cyclicIndOp_inIp_of_not_dvd (K := ZMod 3) 3
    (isUnipotent_jordanBlock (ZMod 3) 2) (a := 2) (by decide)
  have _ := extMap_cyclicIndOp_sameModIp_tenOp (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 2) 1
  have hpd := j1ExtQuot_poincare_duality (isUnipotent_jordanBlock (ZMod 3) 4)
  exact ⟨inIp_tensor_right (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 2)
      (isUnipotent_jordanBlock (ZMod 3) 3) hIp3,
    inIp_tensor_left (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 3)
      (isUnipotent_jordanBlock (ZMod 3) 2) hIp3,
    wedge_summand_of_choose_ne_zero (jordanBlock (ZMod 5) 4) (a := 3) (b := 1)
      (by decide) (by decide) 2,
    hpd.2.1,
    j1ExtProdMap_injective (isUnipotent_jordanBlock (ZMod 3) 2)
      (isUnipotent_jordanBlock (ZMod 3) 2) 2,
    tenOp_prodMap_sameModIp (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 2)
      (isUnipotent_jordanBlock (ZMod 3) 2),
    tenOp_cyclicIndOp_inIp (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 2),
    extMap_jordanBlock_mul_prime_inIp (K := ZMod 3) 3 (e := 2) (by decide) (a := 2) (by decide),
    extMap_jordanBlock_mul_prime_sameModIp (K := ZMod 3) 3 (by decide) (e := 2) (by decide) 1,
    hbc6⟩

/-- **Quiet-species digit rule, Benson-species `BottomLayer` recursion, `C2`/`C4` survival,
Level-2 equivalence, and `λ`-superdimension `(WB_core)` equivalence witnesses** over `𝔽_3`, `𝔽_5`,
`𝔽_7`, and `ℤ`. -/
theorem sanity_quiet_and_lambda :
    Fintype.card {lv : Fin 2 → Fin 3 //
      Odd (lv 0).1 ∧ ∀ i : Fin 2, 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} = 2 ∧
    Fintype.card {lv : Fin 2 → Fin 5 //
      Odd (lv 0).1 ∧ ∀ i : Fin 2, 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} = 6 ∧
    Fintype.card {lv : Fin 2 → Fin 3 // ∀ i : Fin 2, Even (lv i).1} = 4 ∧
    ((1 + X : (ZMod 5)[X]) ^ 0 * (1 - X) ^ 4) = (1 + C ((-1 : ZMod 5) ^ 5) * X) ^ 4 ∧
    sdim 3 (extEven (jordanBlock (ZMod 3) 4)) - sdim 3 (extOdd (jordanBlock (ZMod 3) 4)) =
      (2 : ZMod 3) ^ 4 ∧
    ¬ (∃ e : ExtEven (ZMod 3) (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] ExtOdd (ZMod 3) (Fin 4 → ZMod 3),
        ∀ x, e (extEven (jordanBlock (ZMod 3) 4) x) = extOdd (jordanBlock (ZMod 3) 4) (e x)) ∧
    (∑ r ∈ Finset.range (finrank (ZMod 3) (Fin 4 → ZMod 3) + 1),
        (-1 : ℤ) ^ r * ((-1 : ℤ) ^ r * ((4 : ℕ).choose r : ℤ))) ≠ 0 := by
  have _ := sdimNat_sub_prime_pow 3 (by decide) (N := 1) le_rfl (b := 1) (by decide)
  have _ := map_sLevel1_mod_p 3 (-1 : (ZMod 3)ˣ) (RingHom.id _) rfl 1 2
  have hq3 : Fintype.card {lv : Fin 2 → Fin 3 //
      Odd (lv 0).1 ∧ ∀ i : Fin 2, 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} = 2 := by
    simpa using card_quiet_species 3 (by decide) 1
  have hq5 : Fintype.card {lv : Fin 2 → Fin 5 //
      Odd (lv 0).1 ∧ ∀ i : Fin 2, 0 < i.1 → (lv i).1 = 0 ∨ Odd (lv i).1} = 6 := by
    simpa using card_quiet_species 5 (by decide) 1
  have hm3 : Fintype.card {lv : Fin 2 → Fin 3 // ∀ i : Fin 2, Even (lv i).1} = 4 := by
    simpa using card_mirror_species 3 (by decide) 1
  let ζ7 : (ZMod 7)ˣ := Units.mkOfMulEqOne 2 4 (by decide)
  have hs0_7 : sLevel1 ζ7 1 3 = 0 := by decide
  have _ := bensonSpecies_eq_sum_bottomLayerMap (K := ZMod 3) 3 ζ7 0
    (fun _ : Fin 2 ↦ ⟨1, by decide⟩) (by decide) hs0_7 (m := 4) (by decide) (by decide)
  have _ := quiet_species_digit_rule 3 (by decide) (-1 : (ZMod 3)ˣ) (RingHom.id _) rfl 1
  have _ := mirror_species_digit_rule 3 (by decide) (-1 : (ZMod 3)ˣ) (RingHom.id _) rfl 1
  have _ := quiet_referee_C2_all_ones 3 (by decide) (-1 : (ZMod 3)ˣ) (RingHom.id _) rfl 1 4
    (by decide) (by decide)
  have _ := mirror_all_p_sub_one 3 (by decide) (-1 : (ZMod 3)ˣ) (RingHom.id _) rfl 1 4
    (by decide) (by decide)
  have _ := bensonSpecies_inflation 3 (by decide) (-1 : (ZMod 3)ˣ) 0 (fun _ ↦ 0) (m := 2)
    (by decide)
  let z4 : Fin 4 → ZMod 5 := ![1, -1, 1, -1]
  have hz4 : ∀ i, z4 i = 1 ∨ z4 i = -1 := fun i ↦ by fin_cases i <;> decide
  have _ := poly_mod_p_of_roots 5 (by decide) z4 hz4
  have _ := even_nNeg_of_prod_eq_one 5 (by decide) z4 hz4 (by decide)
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
  have hcoeff1_6 : (((1 + X : (ZMod 3)[X]) ^ 0 * (1 - X) ^ 6).coeff 1) =
      (-1 : ZMod 3) ^ (6 + 1) * (6 : ZMod 3) := by
    rw [pow_zero, one_mul]
    have hsub : (1 - X : (ZMod 3)[X]) ^ 6 = 1 - 2 * X ^ 3 + X ^ 6 := by
      have h3 : (3 : (ZMod 3)[X]) = 0 := by
        rw [← C_ofNat]; simp [show (3 : ZMod 3) = 0 by decide]
      have h1 : (1 - X : (ZMod 3)[X]) ^ 3 = 1 - X ^ 3 := by
        have : (1 - X : (ZMod 3)[X]) ^ 3 = 1 - 3 * X + 3 * X ^ 2 - X ^ 3 := by ring
        rw [this, h3]; simp
      rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h1]; ring
    rw [hsub]
    simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_one,
      OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, sub_zero, add_zero]
    decide
  have _ := lambda_sdim_iff_wb_core 3 (by decide) (m := 6) (nPos := 0) (nNeg := 6)
    rfl (by decide) hcoeff1_6
  have _ := sdim_of_hasParity 3 (isUnipotent_jordanBlock (ZMod 3) 4) hasParity_J4_char3
  have _ := sdim_extEven_sub_extOdd 3 (isUnipotent_jordanBlock (ZMod 3) 4)
  have _ := sdim_eq_sub_two_mul_wrongParityMass 3 (isUnipotent_jordanBlock (ZMod 3) 4) 0
  have _ := kgen_phi_dossier_sec2_ii (K := ZMod 3) 3 (by decide) 4 2
  have _ := kgen_phi_dossier_sec2_iii_phi 3 (by decide) 9
    (fun m ↦ (-1 : ℤ) ^ (m + 1) * (m : ℤ)) (by simp) (by simp)
  have _ := kgen_phi_dossier_sec2_iii_sdim 3 (by decide) 9
    (fun m ↦ (1 + C ((-1 : ZMod 3) ^ (m + 1)) * X) ^ m) (by simp) (by simp)
  have _ := parity_note_sec7_level2_equiv 3 (by decide) (m := 6) (e₁ := 3) (e₂ := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsdim4 : ∀ r ≤ finrank (ZMod 3) (Fin 4 → ZMod 3),
      sdim 3 (extMap r (jordanBlock (ZMod 3) 4)) =
        (-1 : ZMod 3) ^ r * ((finrank (ZMod 3) (Fin 4 → ZMod 3)).choose r : ZMod 3) := by
    intro r _
    exact sdim_extMap_of_hasParity 3 (isUnipotent_jordanBlock (ZMod 3) 4) r
      (theorem1_add_one (K := ZMod 3) 3 (by decide) 1 r)
  have _ := wb_core_of_hasParity 3 (by decide) (isUnipotent_jordanBlock (ZMod 3) 4) 1
    (theorem1_add_one (K := ZMod 3) 3 (by decide) 1 3)
  have hsep := half_spin_sep_of_sdim_extMap 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 4) hsdim4
  have hsep1 : sdim 3 (extEven (jordanBlock (ZMod 3) 4)) -
      sdim 3 (extOdd (jordanBlock (ZMod 3) 4)) = (2 : ZMod 3) ^ 4 :=
    hsep.1.trans (congrArg ((2 : ZMod 3) ^ ·) (Module.finrank_fin_fun (ZMod 3)))
  have _ := half_spin_sep_of_sdim_ne 3 (f := jordanBlock (ZMod 3) 4) (by
    intro heq
    have h0 : sdim 3 (extEven (jordanBlock (ZMod 3) 4)) -
        sdim 3 (extOdd (jordanBlock (ZMod 3) 4)) = 0 := sub_eq_zero.mpr heq
    rw [hsep1] at h0
    exact absurd h0 (by decide))
  have hc4 := quiet_referee_C4_quiet_survival 3 (by decide) (Int.castRingHom (ZMod 3))
    (isUnipotent_jordanBlock (ZMod 3) 4) hsdim4
    (fun r ↦ (-1 : ℤ) ^ r * ((4 : ℕ).choose r : ℤ))
    (fun r hr ↦ by rw [hsdim4 r hr, Module.finrank_fin_fun]; simp)
  exact ⟨hq3, hq5, hm3, hlam, hsep1, hsep.2, hc4.2⟩

/-- **Unconditional `Ver_p` monoidality, `sdim` multiplicativity, Green recurrence, Parity Note
Thms. 3, 6, 7, Prop. 4, `adams-extend`, and unconditional `solve.md` Thms. 4.1, 6.8, 6.9, Prop. 6.4,
Cor. 6.5, Prop. 7.4 witnesses** over `𝔽_3` and `𝔽_5`. -/
theorem sanity_verP_and_theorems367 :
    sdim 3 (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 4)) =
      sdim 3 (jordanBlock (ZMod 3) 2) * sdim 3 (jordanBlock (ZMod 3) 4) ∧
    HasParity 3 (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 4)) 0 ∧
    sdim 3 (tenOp (ZMod 3) 3 (jordanBlock (ZMod 3) 4)) = sdim 3 (jordanBlock (ZMod 3) 4) ∧
    HasParity 5 (extMap 3 (jordanBlock (ZMod 5) 10)) ((3 * (10 - 1) + 1 : ℕ) : ZMod 2) ∧
    HasParity 5 (extMap 2 (jordanBlock (ZMod 5) 4)) ((2 * (4 - 1) + 1 : ℕ) : ZMod 2) ∧
    ¬ ∃ e : ExtEven (ZMod 5) (∀ i : Fin 2, Fin (![4, 8] i) → ZMod 5) ≃ₗ[ZMod 5]
        ExtOdd (ZMod 5) (∀ i : Fin 2, Fin (![4, 8] i) → ZMod 5),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 2 ↦ jordanBlock (ZMod 5) (![4, 8] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 2 ↦ jordanBlock (ZMod 5) (![4, 8] i)) (e x) := by
  have hsdim := sdim_tensorMap (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_jordanBlock (ZMod 3) 4)
  have _ := green_recurrence_mod_Ip (K := ZMod 5) 5 (i := 1) (a := 1) (b := 2)
    le_rfl le_rfl (by decide) (by decide) (by decide)
  have ht6 := theorem6_conjectureC (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 4) hasParity_J4_char3
  have _ := theorem6_conjectureC_jordanBlock (K := ZMod 3) 3 (by decide) 4 (by decide)
  have ht7 := theorem7_sdim_tenOp (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 4)
  have _ := theorem7_sdim_tenOp_jordanBlock (K := ZMod 3) 3 (by decide) 4 (by decide)
  have ht3 := theorem3_prime_pow_mul (K := ZMod 5) 5 (by decide) (e := 2)
    (by decide) (by decide) 1 3
  have hP2 : ∀ b,
      HasParity 3 (extMap b (jordanBlock (ZMod 3) 2)) ((b * (2 - 1) + 1 : ℕ) : ZMod 2) :=
    fun b ↦ by
      simpa using hasParity_extMap_jordanBlock_lt_two_mul (K := ZMod 3) 3 (by decide)
        (d := 2) ⟨1, rfl⟩ (by decide) b
  have _ := solve_prop74 (K := ZMod 3) 3 (by decide) (e := 2) (by decide) hP2 3
  have _ := theorem6_mul_prime_pow (K := ZMod 3) 3 (by decide) (e := 2) (by decide) 2 hP2 3
  have _ := sdimLambdaPoly_prodMap (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_jordanBlock (ZMod 3) 4)
  have _ := sdimLambdaPoly_piMap (K := ZMod 3) 3 (by decide)
    (fun i : Fin 2 ↦ jordanBlock (ZMod 3) (![2, 4] i))
    (fun i ↦ isUnipotent_jordanBlock (ZMod 3) (![2, 4] i))
  have _ := theorem7_lambda_sdim_mul_prime_pow (K := ZMod 5) 5 (by decide) (e := 4) (by decide) 1
    (lambda_sdim_unconditional_lt_two_mul (K := ZMod 5) 5 (by decide) (m := 4) (by decide))
  have _ := half_spin_sep_of_per_block_lambda_sdim (K := ZMod 5) 5 (by decide) (d := ![4, 8])
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by
      fin_cases i
      · exact lambda_sdim_unconditional_lt_two_mul (K := ZMod 5) 5 (by decide) (m := 4) (by decide)
      · exact lambda_sdim_unconditional_lt_two_mul (K := ZMod 5) 5 (by decide) (m := 8) (by decide))
  have _ := adams_extend_propE7_3 (K := ZMod 3) 3 (by decide) 2 3
  have _ := adams_extend_r2_rem2 (K := ZMod 5) 5 (by decide)
  have hp64 := solve_prop64 (K := ZMod 5) 5 (by decide) (d := 4) (a := 2) (by decide) (by decide)
  have _ := solve_cor65 (K := ZMod 5) 5 (by decide) (d := 6) (a := 4) (by decide) (by decide)
    (by decide)
  have _ := hasParity_extMap_piMap_of_blocks (K := ZMod 5) 5 (by decide) (d := ![4, 8])
    (fun i r ↦ by
      fin_cases i
      · exact hasParity_extMap_jordanBlock_lt_two_mul (K := ZMod 5) 5 (by decide)
          (d := 4) ⟨2, rfl⟩ (by decide) r
      · exact hasParity_extMap_jordanBlock_lt_two_mul (K := ZMod 5) 5 (by decide)
          (d := 8) ⟨4, rfl⟩ (by decide) r) 3
  have _ := proposition4_reduction (K := ZMod 3) 3 (by decide)
  have h68 := solve_thm68 (K := ZMod 5) 5 (by decide) (d := ![4, 8])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
  have _ := solve_thm41 (K := ZMod 5) 5 (by decide) (d := ![2, 4])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide) (by decide)
  have _ := solve_thm69 (K := ZMod 3) 3 (by decide) (d := ![4, 6])
    (fun i ↦ by fin_cases i <;> decide) (by decide) (fun i j hj hle ↦ by
      fin_cases i
      · dsimp at hle
        have : 3 ^ 1 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hj
        omega
      · dsimp at hle
        have hj1 : j = 1 := by
          by_contra hne
          have h2 : 2 ≤ j := by omega
          have : 3 ^ 2 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) h2
          omega
        subst hj1
        have h3 := theorem3_prime_pow_mul (K := ZMod 3) 3 (by decide) (e := 2)
          (by decide) (by decide) 1 3
        have hpar0 : ((3 * (3 ^ 1 * 2 - 1) + 1 : ℕ) : ZMod 2) = 0 := by decide
        rw [hpar0] at h3
        exact h3)
  have _ := corollary_sec3_half_spin_sep (K := ZMod 5) 5 (by decide) (d := ![4, 6]) (by decide)
    (fun i ↦ by
      fin_cases i
      · exact ⟨0, 4, by decide, by decide, Or.inl (by decide)⟩
      · exact ⟨0, 6, by decide, by decide, Or.inr (Or.inr ⟨1, by decide⟩)⟩)
  exact ⟨hsdim, ht6, ht7, by simpa using ht3, hp64, h68.2.2.2⟩

/-- **Green-ring `Q12`, `n1-contra`, `kgen-phi` Thms. A–D (with non-zero `ρ`, non-identity `x`, and
non-zero off-diagonal free-summand perturbation in Lemma M), and `(CC)` witnesses** over `𝔽_3` and
`𝔽_5`. -/
theorem sanity_kgen_normalForm_strand :
    blockCount (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2)) 1 = 1 ∧
    Fintype.card (GrIdx 3 2) = 6 ∧
    commutingCCPoly 3 (jordanBlock (ZMod 3) 2) 3 =
      (sdimLambdaPoly 3 (jordanBlock (ZMod 3) 2)) ^ 3 ∧
    HasLambdaSdim (K := ZMod 5) 5 (jordanBlock (ZMod 5) 8) ∧
    HasLambdaSdim (K := ZMod 5) 5 (jordanBlock (ZMod 5) 12) ∧
    shift (ZMod 3) 2 ≠ 0 := by
  have hn1 : blockCount (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2)) 1 =
      1 := by
    rw [n1_tensor_jordanBlock_iff 3 2 2]; decide
  have hcard : Fintype.card (GrIdx 3 2) = 6 := by simpa using card_grIdx 3 2 (by decide)
  have _ := n1_contra_prop62 (K := ZMod 3) 3 1
  have _ := n1_contra_cor63 (K := ZMod 3) 3 1 (by decide) le_rfl
  have hn1_24 : n1 (extOdd (LinearMap.prodMap (jordanBlock (ZMod 3) 2)
      (jordanBlock (ZMod 3) 4))) = 0 := by
    refine n1_extOdd_eq_zero_of_parity 3 _ fun r hr ↦ ?_
    have hpar_prod : HasParity 3 (extMap r.1 (LinearMap.prodMap (jordanBlock (ZMod 3) 2)
        (jordanBlock (ZMod 3) 4))) ((r.1 + 1 : ℕ) : ZMod 2) := by
      have h2 := hasParity_extMap_jordanBlock_lt_two_mul (K := ZMod 3) 3 (by decide)
        (d := 2) ⟨1, rfl⟩ (by decide)
      have h4 := hasParity_extMap_jordanBlock_lt_two_mul (K := ZMod 3) 3 (by decide)
        (d := 4) ⟨2, rfl⟩ (by decide)
      have hpi := hasParity_extMap_piMap_of_blocks (K := ZMod 3) 3 (by decide) (d := ![2, 4])
        (fun i s ↦ by fin_cases i <;> [exact h2 s; exact h4 s]) r.1
      let eProd : ((Fin 2 → ZMod 3) × (Fin 4 → ZMod 3)) ≃ₗ[ZMod 3]
          (∀ i : Fin 2, Fin (![2, 4] i) → ZMod 3) :=
        { toFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
          map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
          map_smul' := fun r p ↦ by ext i; fin_cases i <;> rfl
          invFun := fun f ↦ (f 0, f 1)
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
      have heq_bc : ∀ c, blockCount (extMap r.1 (LinearMap.prodMap (jordanBlock (ZMod 3) 2)
            (jordanBlock (ZMod 3) 4))) c =
          blockCount (extMap r.1 (LinearMap.piMap fun i : Fin 2 ↦
            jordanBlock (ZMod 3) (![2, 4] i))) c := fun c ↦
        blockCount_extMap_conj eProd (fun v ↦ by ext i; fin_cases i <;> rfl) r.1 c
      intro c hc hne
      exact hpi c hc (by rwa [← heq_bc c])
    have h0 : ((r.1 + 1 : ℕ) : ZMod 2) = 0 := by
      obtain ⟨t, ht⟩ := hr; rw [ht]
      have hmod : (2 * t + 1 + 1) % 2 = 0 % 2 := by omega
      simpa using (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod
    rwa [h0] at hpar_prod
  have _ := n1_contra_sec72_hereditary (isUnipotent_jordanBlock (ZMod 3) 2)
    (isUnipotent_jordanBlock (ZMod 3) 4) hn1_24
  have _ := n1_contra_sec72_mid_even (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 6) (m := 3) (by rw [Module.finrank_fin_fun]) (by decide)
  have _ := n1_contra_prop81_connecting_map (K := ZMod 3) (d := 4) (by decide) 1
  have _ := n1_extend_r2_lemma32_exp_action (K := ZMod 3) 3 (k := 1) (b := 2)
    (by decide) (by decide) (by decide) 1
  have _ := kgen_phi_theoremA (K := ZMod 3) 3
    (D := shift (ZMod 3) 2) (ρ := shift (ZMod 3) 2) shift_two_pow_three shift_two_inRad 1
  have hcomm2 : Commute (shift (ZMod 3) 2) (jordanBlock (ZMod 3) 2) := by
    rw [← jordanBlock_sub_one]; exact Commute.sub_left (Commute.refl _) (Commute.one_left _)
  have hx2_unit : IsUnit (jordanBlock (ZMod 3) 2) :=
    ⟨⟨jordanBlock (ZMod 3) 2, jordanBlock (ZMod 3) 2 ^ 2,
      by rw [← pow_succ', jordanBlock_two_pow_three],
      by rw [← pow_succ, jordanBlock_two_pow_three]⟩, rfl⟩
  have _ := kgen_phi_corollaryB (K := ZMod 3) 3
    (D := shift (ZMod 3) 2) (x := jordanBlock (ZMod 3) 2)
    shift_two_pow_three hcomm2 hx2_unit 1 (c' := 2) (by decide) (by decide)
  have _ := kgen_phi_lemma41 (K := ZMod 3) 3 (by decide)
    shift_two_pow_three shift_two_pow_three hcomm2 hcomm2
    (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_jordanBlock (ZMod 3) 2)
  have _ := sdimSP_outerTensor (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 2) shift_two_pow_three
  have _ := sdimSPPoly_prodMap (K := ZMod 3) 3 (by decide)
    shift_two_pow_three shift_two_pow_three hcomm2 hcomm2
    (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_jordanBlock (ZMod 3) 2)
  have _ := kgen_phi_corollaryC_general (K := ZMod 3) 3 (by decide) (i := 1) le_rfl
    jordanBlock_four_sub_one_pow_nine
  have _ := kgen_phi_corollaryC (K := ZMod 3) 3 (by decide) (i := 1) (k := 1) (r := 1)
    le_rfl le_rfl (by decide) le_rfl (by decide)
  have _ := kgen_phi_corollaryC_Q3a (K := ZMod 3) 3 (by decide) (i := 1) (r := 2)
    le_rfl (by decide) (by decide)
  have hcc := kgen_phi_factcheck_sec31_CC_c_eq_p (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 2)
  have _ := sdimLambdaPoly_palindromic (K := ZMod 3) 3
    (isUnipotent_jordanBlock (ZMod 3) 4) (j := 1) (by rw [Module.finrank_fin_fun]; decide)
  have _ := ar_referee_sec34_CC_low_high (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 2) (c := 2) (by decide) (by decide) (j := 1)
    (Or.inl (by decide))
  have _ := ar_referee_sec34_CC_lt_two_mul (K := ZMod 3) 3 (by decide)
    (isUnipotent_jordanBlock (ZMod 3) 2) (c := 2) (by decide) (by decide)
    (by rw [Module.finrank_fin_fun]; decide)
  have _ := kgen_phi_theoremD (K := ZMod 3) 3 (by decide) (i := 1) (r := 1)
    le_rfl le_rfl (by decide)
  have hlt := lambda_sdim_unconditional_lt_two_mul (K := ZMod 5) 5 (by decide) (m := 8) (by decide)
  have _ := kgen_phi_factcheck_sec32_Q3a_r_eq_p (K := ZMod 3) 3 (by decide) (i := 1) le_rfl
  have hthmE := ar_referee_sec34_surviving_thmE (K := ZMod 5) 5 (by decide) (a := 2) (b := 2)
    (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have _ := kgen_phi_factcheck_sec31_p3_equiv (K := ZMod 3) 2
  have _ := level72_check_top_chain (K := ZMod 3) 3 (by decide) (b := 1) le_rfl (by decide)
  let T3 : Fin 3 → Type := fun a ↦ Fin (a.1 + 1) → ZMod 3
  let M3 : Fin 3 → Type := fun _ ↦ ZMod 3
  let DT3 : ∀ a : Fin 3, Module.End (ZMod 3) (T3 a) := fun a ↦ shift (ZMod 3) (a.1 + 1)
  let xM3 : ∀ a : Fin 3, Module.End (ZMod 3) (M3 a) := fun _ ↦ 1
  let idx3 : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
  let V3 := ∀ a : Fin 3, T3 a ⊗[ZMod 3] M3 a
  let D3 : Module.End (ZMod 3) V3 :=
    LinearMap.piMap fun a ↦ LinearMap.rTensor (M3 a) (DT3 a)
  let emb02 : T3 0 →ₗ[ZMod 3] T3 2 :=
    LinearMap.single (ZMod 3) (fun _ : Fin 3 ↦ ZMod 3) 0 ∘ₗ LinearMap.proj 0
  let δ3 : Module.End (ZMod 3) V3 :=
    (LinearMap.single (ZMod 3) (fun a : Fin 3 ↦ T3 a ⊗[ZMod 3] M3 a) 2).comp
      ((LinearMap.rTensor (ZMod 3) emb02).comp
        (LinearMap.proj (R := ZMod 3) (φ := fun a : Fin 3 ↦ T3 a ⊗[ZMod 3] M3 a) 0))
  have hD3p : D3 ^ 3 = 0 := by
    apply LinearMap.ext; intro v; funext a
    have hpow : ∀ n (w : V3) b, (D3 ^ n) w b = LinearMap.rTensor (M3 b) (DT3 b ^ n) (w b) := by
      intro n
      induction n with
      | zero =>
        intro w b
        rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_eq_id, LinearMap.rTensor_id,
          LinearMap.id_apply]
      | succ n ih =>
        intro w b
        rw [pow_succ', Module.End.mul_apply]
        change LinearMap.rTensor (M3 b) (DT3 b) ((D3 ^ n) w b) = _
        rw [ih, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← Module.End.mul_eq_comp,
          ← pow_succ']
    rw [hpow 3 v a, show DT3 a ^ 3 = 0 from shift_pow_eq_zero_of_le (ZMod 3) (by omega)]
    simp only [LinearMap.rTensor_zero, LinearMap.zero_apply]; rfl
  have hD3δ : ∀ v, D3 (δ3 v) = 0 := fun v ↦ by
    funext a
    let z2 : T3 2 ⊗[ZMod 3] M3 2 := LinearMap.rTensor (ZMod 3) emb02 (v 0)
    fin_cases a
    · change LinearMap.rTensor (M3 0) (DT3 0)
        (Pi.single (M := fun i : Fin 3 ↦ T3 i ⊗[ZMod 3] M3 i) 2 z2 0) = 0
      simp
    · change LinearMap.rTensor (M3 1) (DT3 1)
        (Pi.single (M := fun i : Fin 3 ↦ T3 i ⊗[ZMod 3] M3 i) 2 z2 1) = 0
      simp
    · change LinearMap.rTensor (M3 2) (DT3 2)
        (Pi.single (M := fun i : Fin 3 ↦ T3 i ⊗[ZMod 3] M3 i) 2 z2 2) = 0
      rw [Pi.single_eq_same]
      change LinearMap.rTensor (M3 2) (DT3 2) (LinearMap.rTensor (M3 2) emb02 (v 0)) = 0
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      have h0 : DT3 2 ∘ₗ emb02 = 0 := by
        apply LinearMap.ext; intro w; funext j
        fin_cases j
        · simp [DT3, emb02, shift]; rfl
        · simp [DT3, emb02, shift]; rfl
        · simp [DT3, emb02, shift]; rfl
      rw [h0]; simp
  have hδD3 : ∀ v, δ3 (D3 v) = 0 := fun v ↦ by
    funext a
    let z0 : T3 2 ⊗[ZMod 3] M3 2 :=
      LinearMap.rTensor (ZMod 3) emb02 (LinearMap.rTensor (M3 0) (DT3 0) (v 0))
    change Pi.single (M := fun i : Fin 3 ↦ T3 i ⊗[ZMod 3] M3 i) 2 z0 a = 0
    have hz0 : z0 = 0 := by
      have h0 : DT3 0 = 0 := by
        apply LinearMap.ext; intro w; funext j; fin_cases j; rfl
      simp [z0, h0]
    simp [hz0]
  have hD3x : Commute D3 (1 + δ3) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
    simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, map_add,
      hD3δ, hδD3, add_zero]
  have hT3_low : ∀ c : Fin 2, ∃ e : T3 (idx3 c) ≃ₗ[ZMod 3] (Fin (c.1 + 1) → ZMod 3),
      ∀ v, e (DT3 (idx3 c) v) = shift (ZMod 3) (c.1 + 1) (e v) :=
    fun c ↦ ⟨LinearEquiv.refl _ _, fun _ ↦ rfl⟩
  have hT3_free : ∀ a : Fin 3, (∀ c : Fin 2, a ≠ idx3 c) →
      ∀ c, 1 ≤ c → c ≤ 3 - 1 → Subsingleton (BottomLayer (DT3 a) c) := by
    intro a ha c hc1 hcp
    have ha2 : a = 2 := by
      fin_cases a
      · exact absurd rfl (ha 0)
      · exact absurd rfl (ha 1)
      · rfl
    subst ha2
    refine (Module.finrank_zero_iff (R := ZMod 3)).mp ?_
    change finrank (ZMod 3) (BottomLayer (shift (ZMod 3) 3) c) = 0
    have hfin : finrank (ZMod 3) (BottomLayer (jordanBlock (ZMod 3) 3 - 1) c) =
        blockCount (jordanBlock (ZMod 3) 3) c :=
      finrank_bottomLayer_eq_blockCount (jordanBlock (ZMod 3) 3) hc1
    rw [jordanBlock_sub_one] at hfin
    rw [hfin, blockCount_jordanBlock (ZMod 3) (by decide : 0 < 3) c]
    have hne : c ≠ 3 := by omega
    simp [hne]
  have hdiag3 : ∀ (c : Fin 2) (z : T3 (idx3 c) ⊗[ZMod 3] M3 (idx3 c)),
      ((LinearEquiv.refl (ZMod 3) V3).conj (1 + δ3)
        (LinearMap.single (ZMod 3) (fun a : Fin 3 ↦ T3 a ⊗[ZMod 3] M3 a) (idx3 c) z)) (idx3 c) =
        LinearMap.lTensor (T3 (idx3 c)) (xM3 (idx3 c)) z := by
    intro c z
    have hne2 : idx3 c ≠ 2 := by fin_cases c <;> decide
    change (LinearMap.single (ZMod 3) (fun a : Fin 3 ↦ T3 a ⊗[ZMod 3] M3 a) (idx3 c) z +
      δ3 (LinearMap.single (ZMod 3) (fun a : Fin 3 ↦ T3 a ⊗[ZMod 3] M3 a) (idx3 c) z)) (idx3 c) =
      LinearMap.lTensor (T3 (idx3 c)) (1 : Module.End (ZMod 3) (M3 (idx3 c))) z
    rw [Pi.add_apply, LinearMap.single_apply, Pi.single_eq_same,
      Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.id_apply]
    change z + Pi.single (M := fun a : Fin 3 ↦ T3 a ⊗[ZMod 3] M3 a) 2 _ (idx3 c) = z
    rw [Pi.single_eq_of_ne hne2, add_zero]
  have _ := ar_referee_lemmaM (K := ZMod 3) 3 hD3p hD3x T3 M3 DT3 xM3 idx3
    hT3_low hT3_free (LinearEquiv.refl _ _) (fun _ ↦ rfl) hdiag3
  exact ⟨hn1, hcard, hcc, hlt, by simpa using hthmE, shift_two_ne_zero⟩

private lemma sanity_esymm_isHomogeneous (a k : ℕ) :
    (MvPolynomial.esymm (Fin a) (ZMod 3) k).IsHomogeneous k := by
  rw [MvPolynomial.esymm]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  have hprod : (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin a) (ZMod 3))).IsHomogeneous
      (∑ _i ∈ s, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ MvPolynomial.isHomogeneous_X (ZMod 3) i
  simpa [hcard] using hprod

private lemma sanity_cIdem_idem :
    permAlgOp (ZMod 3) 2 4 (fun σ ↦ (2 : ZMod 3)⁻¹ * (Equiv.Perm.sign σ : ZMod 3)) ∘ₗ
      permAlgOp (ZMod 3) 2 4 (fun σ ↦ (2 : ZMod 3)⁻¹ * (Equiv.Perm.sign σ : ZMod 3)) =
      permAlgOp (ZMod 3) 2 4 (fun σ ↦ (2 : ZMod 3)⁻¹ * (Equiv.Perm.sign σ : ZMod 3)) := by
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ s := by decide
  have hS : permAlgOp (ZMod 3) 2 4 (fun σ ↦ (2 : ZMod 3)⁻¹ * (Equiv.Perm.sign σ : ZMod 3)) =
      (2 : ZMod 3) • (LinearMap.id : Module.End (ZMod 3) (TruncPoly (ZMod 3) 2 4)) +
        (1 : ZMod 3) • (permTrunc (ZMod 3) 2 4 s).toLinearMap := by
    rw [permAlgOp, huniv, Finset.sum_pair hne]
    have hinv2 : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
    have h1 : (2 : ZMod 3)⁻¹ * ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : ZMod 3) = 2 := by
      simp only [hinv2, map_one, Units.val_one, Int.cast_one, mul_one]
    have hs : (2 : ZMod 3)⁻¹ * ((Equiv.Perm.sign s : ℤ) : ZMod 3) = 1 := by
      simp only [hinv2, s, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one]
      decide
    have hp1 : (permTrunc (ZMod 3) 2 4 (1 : Equiv.Perm (Fin 2))).toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change truncMk (ZMod 3) 2 4 (MvPolynomial.rename (1 : Equiv.Perm (Fin 2)) f) =
        truncMk (ZMod 3) 2 4 f
      simp
    rw [h1, hs, hp1]
  have hss : (permTrunc (ZMod 3) 2 4 s).toLinearMap ∘ₗ (permTrunc (ZMod 3) 2 4 s).toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext; intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change truncMk (ZMod 3) 2 4 (MvPolynomial.rename s (MvPolynomial.rename s f)) =
      truncMk (ZMod 3) 2 4 f
    rw [MvPolynomial.rename_rename]
    have hs2 : (s : Fin 2 → Fin 2) ∘ (s : Fin 2 → Fin 2) = id := by funext i; fin_cases i <;> rfl
    rw [hs2, MvPolynomial.rename_id]
    rfl
  rw [hS]
  apply LinearMap.ext; intro x
  have hssx : (permTrunc (ZMod 3) 2 4 s) ((permTrunc (ZMod 3) 2 4 s) x) = x :=
    LinearMap.congr_fun hss x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    AlgEquiv.toLinearMap_apply, map_add, map_smul, hssx, one_smul]
  rw [smul_add, smul_smul]
  have h4 : (2 : ZMod 3) * 2 = 1 := by decide
  have h22 : (2 : ZMod 3) + 2 = 1 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  rw [h4, one_smul]
  calc (x + (2 : ZMod 3) • (permTrunc (ZMod 3) 2 4 s) x) +
        ((2 : ZMod 3) • (permTrunc (ZMod 3) 2 4 s) x + x)
      = ((1 : ZMod 3) • x + (1 : ZMod 3) • x) +
        ((2 : ZMod 3) • (permTrunc (ZMod 3) 2 4 s) x +
          (2 : ZMod 3) • (permTrunc (ZMod 3) 2 4 s) x) := by simp only [one_smul]; abel
    _ = ((1 : ZMod 3) + 1) • x + ((2 : ZMod 3) + 2) • (permTrunc (ZMod 3) 2 4 s) x := by
        rw [← add_smul, ← add_smul]
    _ = (2 : ZMod 3) • x + (permTrunc (ZMod 3) 2 4 s) x := by rw [h11, h22, one_smul]

/-- **Normal-form reduction, Lefschetz/Pieri & McNinch–Schur (with non-empty `unchanged` and
non-empty `progressions` witnesses for `lefschetz_sec5_AB_implies_parity`), Degree-`p` Strand,
Cartier cohomology, Pairing & Hook (`A = J_3`) checks, and Char-0 Theorem 3.1 witnesses** over
`𝔽_3`, `𝔽_5`, and `ℚ`. -/
theorem sanity_normalForm_lefschetz_strand :
    powerSumIdeal (ZMod 3) 3 = nonPrimeEsymmIdeal (ZMod 3) 3 3 ∧
    blockCount (extMap 3 (jordanBlock (ZMod 3) 6)) 2 =
      blockCount (1 + altMulOp (ZMod 3) 3 6
        ((MvPolynomial.esymm_isSymmetric (Fin 3) (ZMod 3) 1).add
          (MvPolynomial.esymm_isSymmetric (Fin 3) (ZMod 3) 3))) 2 ∧
    HasParity 3 (extMap 3 (jordanBlock (ZMod 3) 7)) ((3 * (7 - 1) + 1 : ℕ) : ZMod 2) ∧
    HasParity 3 (extMap 3 (jordanBlock (ZMod 3) 8)) ((3 * (8 - 1) + 1 : ℕ) : ZMod 2) ∧
    moveSdimChange 5 3 1 ≠ 0 ∧
    ¬ ∃ e : ExtEven ℚ (∀ i : Fin 2, Fin (![2, 4] i) → ℚ) ≃ₗ[ℚ]
        ExtOdd ℚ (∀ i : Fin 2, Fin (![2, 4] i) → ℚ),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 2 ↦ jordanBlock ℚ (![2, 4] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 2 ↦ jordanBlock ℚ (![2, 4] i)) (e x) := by
  have _ := lefschetz_sec1_pieri_dictionary (K := ZMod 3) 2 4
  have hl1 := normal_form_lemma1_unit_and_subst (K := ZMod 3) (a := 2)
  have hsymC1 : (MvPolynomial.C (1 : ZMod 3) : MvPolynomial (Fin 2) (ZMod 3)).IsSymmetric :=
    fun σ ↦ MvPolynomial.rename_C σ 1
  have hu0 : (MvPolynomial.C (1 : ZMod 3) + MvPolynomial.esymm (Fin 2) (ZMod 3) 1).coeff 0 ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_zero_C]
    have he0 : (MvPolynomial.esymm (Fin 2) (ZMod 3) 1).coeff 0 = 0 :=
      (sanity_esymm_isHomogeneous 2 1).coeff_eq_zero (by simp)
    rw [he0, add_zero]
    exact one_ne_zero
  have _ := hl1.1 (hsymC1.add (MvPolynomial.esymm_isSymmetric (Fin 2) (ZMod 3) 1))
    (MvPolynomial.esymm_isSymmetric (Fin 2) (ZMod 3) 1) hu0 4
  have _ := hl1.2 (fun i : Fin 2 ↦ (1 : MvPolynomial (Fin 2) (ZMod 3)) + MvPolynomial.X i)
    1 one_ne_zero (fun i ↦ by simp [MvPolynomial.coeff_X])
    (fun σ i ↦ by simp) (MvPolynomial.esymm_isSymmetric (Fin 2) (ZMod 3) 1) 4
  have hnf2 := (normal_form_lemma2_powerSumIdeal (K := ZMod 3) 3 3).1
  have hord_hom : ∀ {a N : ℕ} {f : MvPolynomial (Fin a) (ZMod 3)},
      f.IsHomogeneous N → HasOrderGe f N := fun {a N f} hf m hm ↦ by
    have hw : Finsupp.weight 1 m = N := hf (MvPolynomial.mem_support_iff.mp hm)
    have hsum : Finsupp.weight 1 m = ∑ i : Fin a, m i := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
    omega
  have hsym13_4 : (MvPolynomial.esymm (Fin 3) (ZMod 3) 1 + MvPolynomial.esymm (Fin 3) (ZMod 3) 3 +
      MvPolynomial.esymm (Fin 3) (ZMod 3) 1 * MvPolynomial.esymm (Fin 3) (ZMod 3) 3).IsSymmetric :=
    ((MvPolynomial.esymm_isSymmetric (Fin 3) (ZMod 3) 1).add
      (MvPolynomial.esymm_isSymmetric (Fin 3) (ZMod 3) 3)).add
      ((MvPolynomial.esymm_isSymmetric (Fin 3) (ZMod 3) 1).mul
        (MvPolynomial.esymm_isSymmetric (Fin 3) (ZMod 3) 3))
  have _ := normal_form_lemma3_order_reduction (K := ZMod 3) 3 3 1 hsym13_4 (N := 4) (by decide)
    (by
      have hsub : MvPolynomial.esymm (Fin 3) (ZMod 3) 1 + MvPolynomial.esymm (Fin 3) (ZMod 3) 3 +
          MvPolynomial.esymm (Fin 3) (ZMod 3) 1 * MvPolynomial.esymm (Fin 3) (ZMod 3) 3 -
          (MvPolynomial.esymm (Fin 3) (ZMod 3) 1 +
            MvPolynomial.C (1 : ZMod 3) * MvPolynomial.esymm (Fin 3) (ZMod 3) 3) =
          MvPolynomial.esymm (Fin 3) (ZMod 3) 1 * MvPolynomial.esymm (Fin 3) (ZMod 3) 3 := by
        simp only [map_one, one_mul]; ring
      rw [hsub]
      exact hord_hom ((sanity_esymm_isHomogeneous 3 1).mul (sanity_esymm_isHomogeneous 3 3)))
  have _ := normal_form_theorem4_a_lt_p (K := ZMod 3) 3 (a := 2) (by decide)
    ((MvPolynomial.esymm_isSymmetric (Fin 2) (ZMod 3) 1).add
      (MvPolynomial.esymm_isSymmetric (Fin 2) (ZMod 3) 2))
    (by
      rw [add_sub_cancel_left]
      exact hord_hom (sanity_esymm_isHomogeneous 2 2)) 4
  have _ := normal_form_theorem4_p_le_a_lt_2p (K := ZMod 3) 3 (a := 3) le_rfl (by decide)
    ((MvPolynomial.esymm_isSymmetric (Fin 3) (ZMod 3) 1).add
      (MvPolynomial.esymm_isSymmetric (Fin 3) (ZMod 3) 3))
    (by
      rw [add_sub_cancel_left]
      intro m hm
      have h3 := hord_hom (sanity_esymm_isHomogeneous 3 3) m hm
      omega)
  have _ := normal_form_proposition5_group_lambda_one (K := ZMod 3) 3 (a := 3) le_rfl (by decide)
  have _ := normal_form_corollary6_a_lt_p (K := ZMod 3) 3 (a := 2) (by decide) 4 5
  have hnf6 := normal_form_corollary6_group_eq_e1_add_ep (K := ZMod 3) 3 (a := 3)
    le_rfl (by decide) 6 2
  have _ := lefschetz_sec3_mcninch_schur (K := ZMod 3) 2 4
    (fun σ ↦ (2 : ZMod 3)⁻¹ * (Equiv.Perm.sign σ : ZMod 3)) sanity_cIdem_idem
  have _ := lefschetz_sec3_cor2_lambda_p_diff_additive (K := ZMod 3) 3
    (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_jordanBlock (ZMod 3) 4) 1
  have hlef7 := lefschetz_sec5_AB_implies_parity (K := ZMod 3) 3 (by decide) 3 7 (by decide)
    (((9, 1) : ℤ × ℕ) ::ₘ ((6, 7) : ℤ × ℕ) ::ₘ 0) 0
    (fun u hu ↦ by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hu
      rcases hu with rfl | rfl <;> decide)
    (fun _ hq ↦ absurd hq (Multiset.notMem_zero _))
    (fun m hm1 hndvd ↦ by
      rw [blockCount_extMap_3_J7_char3]
      have hne9 : m ≠ 9 := fun h ↦ hndvd (by omega)
      simp only [hne9, ↓reduceIte, add_zero, Multiset.map_zero, Multiset.sum_zero]
      by_cases h1 : m = 1
      · subst h1; decide
      · by_cases h7 : m = 7
        · subst h7; decide
        · simp [h1, h7, Ne.symm, Multiset.filter_singleton])
  have hlef8 := lefschetz_sec5_AB_implies_parity (K := ZMod 3) 3 (by decide) 3 8 (by decide)
    0 ({(9, 1, 2)} : Multiset (ℤ × ℕ × ℕ))
    (fun _ hu ↦ absurd hu (Multiset.notMem_zero _))
    (fun q hq ↦ by
      simp only [Multiset.mem_singleton] at hq
      subst hq; refine ⟨by decide, by decide, by decide⟩)
    (fun m hm1 hndvd ↦ by
      have hk1 := kouwenhoven_K1 (K := ZMod 3) 3 (by decide) 2 (by decide) 1
      have hten12 : blockCount (TensorProduct.map (jordanBlock (ZMod 3) 1)
          (jordanBlock (ZMod 3) 2)) m = if m = 2 then 1 else 0 := by
        rw [blockCount_tensor_jordanBlock_one_left,
          blockCount_jordanBlock (ZMod 3) (by decide : 0 < 2) m]
      simp only [Multiset.filter_zero, Multiset.card_zero, zero_add, Multiset.map_singleton,
        Multiset.sum_singleton, hten12]
      by_cases hm3 : m ≤ 3
      · have hbc := hk1.2.1 m hm1 hm3
        have h1 : blockCount (extMap 1 (jordanBlock (ZMod 3) 2)) m =
            blockCount (jordanBlock (ZMod 3) 2) m :=
          blockCount_extMap_one (jordanBlock (ZMod 3) 2) m
        rw [show 3 ^ 2 - 1 = 8 by decide, show 1 * 3 = 3 by decide,
          show 3 ^ (2 - 1) - 1 = 2 by decide] at hbc
        rw [hbc, h1, blockCount_jordanBlock (ZMod 3) (by decide : 0 < 2) m]
      · have hgt3 : 3 < m := by omega
        have hne9 : m ≠ 9 := fun h ↦ hndvd (by omega)
        have hne2 : m ≠ 2 := by omega
        have hbc := hk1.1 m hgt3 hne9
        rw [show 3 ^ 2 - 1 = 8 by decide, show 1 * 3 = 3 by decide] at hbc
        simp [hbc, hne2])
  have _ := sdim_eq_rankSeq_sum (K := ZMod 3) 3 (isUnipotent_jordanBlock (ZMod 3) 4)
  have _ := elementary_move_sdim_change 5 (a := 3) (e := 1) le_rfl (by decide)
  have hmove := no_neutral_elementary_move_Cp 5 Nat.prime_five (by decide)
    (a := 3) (e := 1) le_rfl (by decide) (by decide)
  have _ := degPStrand_koszul_and_cartier (K := ZMod 3) 3 4 (jordanBlock (ZMod 3) 4)
  have _ := degPStrand_cartier_H1_finrank (K := ZMod 3) 3 4
  have _ := degPStrand_H_equiv_im_T (K := ZMod 3) 3 (by decide) 4 (jordanBlock (ZMod 3) 4)
  have _ := degPStrand_defect_telescoping 3 (by decide) le_rfl
    (fun b ↦ if b = 0 then 1 else if b = 1 then 2 else if b = 2 then 1 else 0)
    (fun b ↦ if b = 1 then 1 else 0) 1 1 rfl rfl rfl rfl
  have _ := degPStrand_E_module_structure (K := ZMod 3) 3 4
  have _ := degPStrand_canonical_filtration_pairing (K := ZMod 3) 3 4 (jordanBlock (ZMod 3) 4)
  have _ := pairing_check_c_lt_p_reduction 3 (by decide) (c := 2) (by decide) (by decide)
    (fun r ↦ ((-1 : ZMod 3) ^ (2 - 1)) ^ r * (Nat.choose (2 + r - 1) r : ZMod 3))
    (fun r ↦ if r = 3 then 0 else ((-1 : ZMod 3) ^ (2 - 1)) ^ r * (Nat.choose 2 r : ZMod 3))
    (by decide) rfl (fun _ _ _ ↦ rfl) (fun r _ hr ↦ by simp [show r ≠ 3 by omega])
  have _ := pairing_check_symP_norm_splitting (K := ZMod 3) 3 (c := 2) (by decide) (by decide)
  have _ := degPStrand_cartier_degree0_additivity (K := ZMod 3) 3 2 4
    (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 4)
    (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_jordanBlock (ZMod 3) 4)
  have _ := hook_check_claim1 (K := ZMod 3) 3 (by decide) (isUnipotent_jordanBlock (ZMod 3) 3)
  have _ := solve_thm31_charZero_block_parity (K := ℚ) (d := ![2, 4])
    (fun i ↦ by fin_cases i <;> decide) 1 4 (by
      rw [blockCount_extMap_one, blockCount_piMap (fun i : Fin 2 ↦ jordanBlock ℚ (![2, 4] i)) 4,
        Fin.sum_univ_two]
      change blockCount (jordanBlock ℚ 2) 4 + blockCount (jordanBlock ℚ 4) 4 ≠ 0
      rw [blockCount_jordanBlock ℚ (by decide : 0 < 2) 4,
        blockCount_jordanBlock ℚ (by decide : 0 < 4) 4]
      decide)
  have hchar0 := solve_thm31_charZero_half_spin_sep (K := ℚ) (d := ![2, 4])
    (fun i ↦ by fin_cases i <;> decide) ⟨0, by decide⟩
  exact ⟨hnf2, hnf6, hlef7, hlef8, hmove, hchar0.2.2⟩

/-- **Exact degree-`p` Symonds, Frobenius quotient, `c = p` and `c = p - 1` `P`-layer theorems,
exterior duality, unconditional degree-3 `(B_core)` for all `d`, extended `P(d)` families
(`d < 2 * p^2`, including `d = 14, 16` at `p = 3`, `d = 12, 18, 22, 28` at `p = 5`, and
`d = 24, 40, 44, 52` at `p = 7`), and extended multi-block `solve_thm69_extended` witnesses** over
`𝔽_2`, `𝔽_3`, `𝔽_5`, and `𝔽_7`. -/
theorem sanity_symPKoszul_and_bCoreFamilies :
    blockCount (polyDegAct (ZMod 2) (jordanBlock (ZMod 2) 2) 2) 1 = 1 ∧
    blockCount (polyDegAct (ZMod 5) (jordanBlock (ZMod 5) 4) 5) 1 = 1 ∧
    blockCount (symPModFrobAct (K := ZMod 5) 5 3) 3 = 1 ∧
    HasParity 3 (extMap 3 (jordanBlock (ZMod 3) 42)) 0 ∧
    HasParity 3 (extMap 5 (jordanBlock (ZMod 3) 14)) 0 ∧
    HasParity 5 (extMap 5 (jordanBlock (ZMod 5) 18)) 0 ∧
    HasParity 7 (extMap 7 (jordanBlock (ZMod 7) 24)) 0 ∧
    HasParity 5 (extMap 5 (jordanBlock (ZMod 5) 22)) 0 ∧
    HasParity 5 (extMap 5 (jordanBlock (ZMod 5) 28)) 0 ∧
    (¬ ∃ e : ExtEven (ZMod 3) (∀ i : Fin 3, Fin (![14, 16, 42] i) → ZMod 3) ≃ₗ[ZMod 3]
        ExtOdd (ZMod 3) (∀ i : Fin 3, Fin (![14, 16, 42] i) → ZMod 3),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 3 ↦ jordanBlock (ZMod 3) (![14, 16, 42] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 3 ↦ jordanBlock (ZMod 3) (![14, 16, 42] i)) (e x)) ∧
    (¬ ∃ e : ExtEven (ZMod 7) (∀ i : Fin 4, Fin (![24, 40, 44, 52] i) → ZMod 7) ≃ₗ[ZMod 7]
        ExtOdd (ZMod 7) (∀ i : Fin 4, Fin (![24, 40, 44, 52] i) → ZMod 7),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 4 ↦
            jordanBlock (ZMod 7) (![24, 40, 44, 52] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 4 ↦
            jordanBlock (ZMod 7) (![24, 40, 44, 52] i)) (e x)) := by
  have hbt := jordanBlock_blockTriangular (K := ZMod 3) 1 2
  have _ := koszulSub_exact (K := ZMod 3) (m := 1) (w := 2) (r := 3) (by decide)
    (jordanBlock (ZMod 3) 3) (jordanBlock (ZMod 3) 1) (jordanBlock (ZMod 3) 2) hbt.1 hbt.2
  have _ := polyDeg_jordanBlock_prime_pow_free (K := ZMod 3) 3 (N := 1) (k := 2)
    le_rfl (by decide) (by decide)
  have _ := polyDeg_jordanBlock_prime_pow_deg_p (K := ZMod 3) 3 (N := 2) (by decide)
  have _ := bottomLayer_heller_equiv (K := ZMod 3) 3
    (uAX := 1) (uAF := 1) (uAY := 1)
    (uPX := jordanBlock (ZMod 3) 1) (uPF := jordanBlock (ZMod 3) 3) (uPY := jordanBlock (ZMod 3) 2)
    (Commute.one_right _) (Commute.one_right _) (Commute.one_right _)
    (subIncl (ZMod 3) 1 2) (quotProj (ZMod 3) 1 2)
    (fun x y h ↦ by
      ext i; fin_cases i
      have h0 := congrFun h 0
      simpa [subIncl] using h0)
    (fun y ↦ ⟨fun i ↦ if h : i.1 < 1 then 0 else y ⟨i.1 - 1, by omega⟩, by
      ext i; fin_cases i <;> simp [quotProj]⟩)
    (by
      ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨x, rfl⟩; ext i; fin_cases i <;> simp [subIncl, quotProj]
      · intro hv
        refine ⟨fun _ ↦ v 0, ?_⟩
        ext j; fin_cases j
        · simp [subIncl]
        · have h0 := congrFun hv 0; simpa [subIncl, quotProj] using h0.symm
        · have h1 := congrFun hv 1; simpa [subIncl, quotProj] using h1.symm)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun v ↦ (hbt.1 v).symm) hbt.2
    (by rw [jordanBlock_sub_one]; exact shift_pow_self (ZMod 3) 3)
    (fun c hc ↦ by rw [blockCount_jordanBlock (ZMod 3) (by decide : 0 < 3) c]; simp [hc])
    (c := 2) (by decide) le_rfl
  have hsym2 : blockCount (polyDegAct (ZMod 2) (jordanBlock (ZMod 2) 2) 2) 1 = 1 := by
    simpa using symP_jordanBlock_le_prime (K := ZMod 2) 2 (w := 2) (by decide) le_rfl (c := 1)
      le_rfl (by decide)
  have hsym5 : blockCount (polyDegAct (ZMod 5) (jordanBlock (ZMod 5) 4) 5) 1 = 1 := by
    simpa using symP_jordanBlock_le_prime (K := ZMod 5) 5 (w := 4) (by decide) (by decide) (c := 1)
      le_rfl (by decide)
  have _ := symP_jordanBlock_blockCount (K := ZMod 3) 3 (by decide) (N := 2) (w := 5)
    (by decide) (by decide) (by decide) (c := 3) (by decide) (by decide)
  have _ := frobSub_invariant (K := ZMod 3) 3 4
  have _ := frob_kernel_gen_mem_range_pow (K := ZMod 3) 3 (N := 2) (w := 5)
    (by decide) (by decide) (by decide)
  have _ := symP_mod_frob_jordanBlock_blockCount (K := ZMod 3) 3 (by decide) (N := 2) (w := 5)
    (by decide) (by decide) (by decide) (c := 5) (by decide) (by decide)
  have _ := symP_mod_frob_jordanBlock_blockCount (K := ZMod 3) 3 (by decide) (N := 2) (w := 5)
    (by decide) (by decide) (by decide) (c := 7) (by decide) (by decide)
  have hsmf5 : blockCount (symPModFrobAct (K := ZMod 5) 5 3) 3 = 1 := by
    simpa using symP_mod_frob_jordanBlock_le_prime (K := ZMod 5) 5 (by decide) (w := 3)
      (by decide) (by decide) (c := 3) (by decide) (by decide)
  have _ := pSplit_jordanBlock_equiv (K := ZMod 3) 3 (i := 1) (k := 1) (r := 2)
    le_rfl (by decide) (by decide)
  have hcomm2 : Commute (shift (ZMod 3) 2) (jordanBlock (ZMod 3) 2) := by
    rw [← jordanBlock_sub_one]; exact Commute.sub_left (Commute.refl _) (Commute.one_left _)
  have _ := blockCount_bottomLayerMap_baseChange
    (K₀ := ZMod 3) (K := FractionRing (ZMod 3)[X])
    (D := shift (ZMod 3) 2) (x := jordanBlock (ZMod 3) 2) hcomm2
    (by rw [Commute, SemiconjBy, ← LinearMap.baseChange_mul, ← LinearMap.baseChange_mul, hcomm2.eq])
    (c := 2) (by decide) 1
  have _ := blockCount_bottomLayer_extMap_jordanBlock_prime (K := ZMod 3) 3 (by decide) 4 3
    (commute_tensor_jordanBlock 4 3) (c' := 1) le_rfl (by decide) 4
  have _ := bottomLayer_extMap_p_sub_one (K := ZMod 5) 5 (by decide) 3
    (commute_tensor_jordanBlock 3 4)
  have _ := extMap_tensor_jordanBlock_dual_equiv (K := ZMod 5) 3 2 2 (by decide)
  have _ := hasParity_extMap_jordanBlock_of_layerSplit (K := ZMod 3) 3 (by decide)
    (i := 1) (k := 1) (r := 2) (n := 3) le_rfl le_rfl (by decide) (by decide)
    (fun a ha ↦ by
      by_cases ha3 : a < 3
      · exact hasLayerParity_extMap_tensor_lt_prime 3 (by decide) (3 ^ 1 - 2) 1 a (by decide) ha3
      · have hae : a = 3 := by omega
        subst hae
        exact hasLayerParity_extMap_tensor_of_settled 3 (by decide) (by decide)
          (Or.inl (by decide)))
    (fun b hb ↦ by
      by_cases hb3 : b < 3
      · exact hasLayerParity_extMap_tensor_lt_prime 3 (by decide) 2 2 b (by decide) hb3
      · have hbe : b = 3 := by omega
        subst hbe
        exact hasLayerParity_extMap_tensor_of_settled 3 (by decide) (by decide)
          (Or.inl (by decide)))
  have hb3_42 : HasParity 3 (extMap 3 (jordanBlock (ZMod 3) 42)) 0 := by
    have h := bCore_deg3_all_d (K := ZMod 3) 42
    rwa [show ((3 : ZMod 2) * ((42 + 1 : ℕ) : ZMod 2) + 1) = 0 by decide] at h
  have _ := hasParity_extMap_jordanBlock_of_degP_lt_two_sq (K := ZMod 3) 3 (by decide)
    (d := 14) ⟨7, rfl⟩ (by decide) (bCore_deg3_all_d 14) 5
  have h14 : HasParity 3 (extMap 5 (jordanBlock (ZMod 3) 14)) 0 := by
    have h := hasParity_extMap_jordanBlock_char3_lt_18 (K := ZMod 3) (d := 14) ⟨7, rfl⟩
      (by decide) 5
    rwa [show ((5 + 1 : ℕ) : ZMod 2) = 0 by decide] at h
  have _ := bCore_degP_of_split (K := ZMod 5) 5 (by decide) (k := 2) (r := 2)
    (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have _ := bCore_degP_sq_sub (K := ZMod 5) 5 (by decide) (w := 3) (by decide)
  have _ := bCore_degP_sq_add (K := ZMod 5) 5 (by decide) (w := 3) (by decide)
  have _ := hasParity_extMap_jordanBlock_level2_settled (K := ZMod 5) 5 (by decide)
    (k := 2) (r := 2) (by decide) (by decide) (by decide) ⟨6, rfl⟩
    (Or.inl (by decide)) (Or.inl (by decide)) 5
  have h18 : HasParity 5 (extMap 5 (jordanBlock (ZMod 5) 18)) 0 := by
    have h := hasParity_extMap_jordanBlock_level2_settled (K := ZMod 5) 5 (by decide)
      (k := 3) (r := 3) (by decide) (by decide) (by decide) ⟨9, rfl⟩
      (Or.inl (by decide)) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))) 5
    rwa [show ((5 + 1 : ℕ) : ZMod 2) = 0 by decide] at h
  have h24 : HasParity 7 (extMap 7 (jordanBlock (ZMod 7) 24)) 0 := by
    have h := hasParity_extMap_jordanBlock_char7_24 (K := ZMod 7) 7
    rwa [show ((7 + 1 : ℕ) : ZMod 2) = 0 by decide] at h
  have h22 : HasParity 5 (extMap 5 (jordanBlock (ZMod 5) 22)) 0 := by
    have h := hasParity_extMap_jordanBlock_sq_sub (K := ZMod 5) 5 (by decide) (w := 3)
      (by decide) ⟨11, rfl⟩ 5
    rw [show ((5 + 1 : ℕ) : ZMod 2) = 0 by decide] at h
    exact h
  have h28 : HasParity 5 (extMap 5 (jordanBlock (ZMod 5) 28)) 0 := by
    have h := hasParity_extMap_jordanBlock_sq_add (K := ZMod 5) 5 (by decide) (w := 3)
      (by decide) ⟨14, rfl⟩ 5
    rw [show ((5 + 1 : ℕ) : ZMod 2) = 0 by decide] at h
    exact h
  have hext3 := solve_thm69_extended (K := ZMod 3) 3 (by decide) (d := ![14, 16, 42])
    (by decide) (fun i ↦ by
      fin_cases i
      · exact ⟨0, 14, ⟨7, rfl⟩, by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))⟩
      · exact ⟨0, 16, ⟨8, rfl⟩, by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))⟩
      · exact ⟨1, 14, ⟨7, rfl⟩, by decide, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))⟩)
  have hext7 := solve_thm69_extended (K := ZMod 7) 7 (by decide) (d := ![24, 40, 44, 52])
    (by decide) (fun i ↦ by
      fin_cases i
      · exact ⟨0, 24, ⟨12, rfl⟩, by decide,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨3, 3, by decide, by decide, by decide, by decide,
              Or.inl (by decide), Or.inl (by decide)⟩)))))⟩
      · exact ⟨0, 40, ⟨20, rfl⟩, by decide,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨5, 5, by decide, by decide, by decide, by decide,
              Or.inl (by decide), Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))⟩)))))⟩
      · exact ⟨0, 44, ⟨22, rfl⟩, by decide,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, by decide, by decide⟩))))⟩
      · exact ⟨0, 52, ⟨26, rfl⟩, by decide,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, by decide, by decide⟩)))))⟩)
  exact ⟨hsym2, hsym5, hsmf5, hb3_42, h14, h18, h24, h22, h28, hext3.2.2.2, hext7.2.2.2⟩

/-- **Characteristic-`3` complete Ammon's conjecture, `VerPMonoidal`, `TruncSym`,
`TruncSymSplitting`, `(TS)`, and `(TT)` witnesses** over `𝔽_3`, `𝔽_5`, and the non-prime
transcendental characteristic-`3` field `𝔽_3(X)`. -/
theorem sanity_char3Complete_and_verP_truncSym :
    Function.Bijective (ver3TensorMap₁ (shift (ZMod 3) 2) (shift (ZMod 3) 2)) ∧
    finrank (ZMod 5) (BottomLayer (truncSymMap (K := ZMod 5) 5 10 (1 + shift (ZMod 5) 5) - 1) 1) =
      1 ∧
    HasParity 3 (extMap 9 (jordanBlock (ZMod 3) 20)) 0 ∧
    HasParity 3 (extMap 11 (jordanBlock (ZMod 3) 29)) 1 ∧
    HasParity 3 (truncSymMap 3 15 (jordanBlock (ZMod 3) 22)) 0 ∧
    HasParity 3 (truncSymMap 3 17 (jordanBlock (ZMod 3) 34)) 0 ∧
    HasLambdaSdim 3 (jordanBlock (ZMod 3) 20) ∧
    HasLambdaSdim 3 (jordanBlock (ZMod 3) 29) ∧
    (¬ ∃ e : ExtEven (ZMod 3) (∀ i : Fin 3, Fin (![20, 22, 32] i) → ZMod 3) ≃ₗ[ZMod 3]
        ExtOdd (ZMod 3) (∀ i : Fin 3, Fin (![20, 22, 32] i) → ZMod 3),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 3 ↦ jordanBlock (ZMod 3) (![20, 22, 32] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 3 ↦ jordanBlock (ZMod 3) (![20, 22, 32] i)) (e x)) ∧
    (¬ ∃ e : ExtEven (FractionRing (ZMod 3)[X])
          (∀ i : Fin 3, Fin (![20, 22, 32] i) → FractionRing (ZMod 3)[X]) ≃ₗ[
            FractionRing (ZMod 3)[X]]
        ExtOdd (FractionRing (ZMod 3)[X])
          (∀ i : Fin 3, Fin (![20, 22, 32] i) → FractionRing (ZMod 3)[X]),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 3 ↦
            jordanBlock (FractionRing (ZMod 3)[X]) (![20, 22, 32] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 3 ↦
            jordanBlock (FractionRing (ZMod 3)[X]) (![20, 22, 32] i)) (e x)) := by
  have : CharP (FractionRing (ZMod 3)[X]) 3 :=
    charP_of_injective_algebraMap
      (IsFractionRing.injective (ZMod 3)[X] (FractionRing (ZMod 3)[X])) 3
  have hv3 := ver3TensorMap_bijective (K := ZMod 3) shift_two_pow_three shift_two_pow_three
  let e0 : Fin 2 → ZMod 3 := Pi.single 0 1
  let e1 : Fin 2 → ZMod 3 := Pi.single 1 1
  have hP0 : (1 + shift (ZMod 3) 2) e0 = e0 := by funext i; fin_cases i <;> simp [e0, shift]
  have hP1 : (1 + shift (ZMod 3) 2) e1 = e1 + e0 := by
    funext i; fin_cases i <;> simp [e0, e1, shift]
  let PT : TruncAlg (ZMod 3) 3 (Fin 2 → ZMod 3) →ₐ[ZMod 3] TruncAlg (ZMod 3) 3 (Fin 2 → ZMod 3) :=
    TruncAlg.map (p := 3) (1 + shift (ZMod 3) 2)
  let zT : layerNum (PT.toLinearMap - 1) 2 :=
    ⟨TruncAlg.ι (ZMod 3) 3 (Fin 2 → ZMod 3) e0,
      ⟨LinearMap.mem_ker.mpr (by
        change PT (TruncAlg.ι (ZMod 3) 3 _ e0) - TruncAlg.ι (ZMod 3) 3 _ e0 = 0
        rw [TruncAlg.map_ι, hP0, sub_self]),
       ⟨TruncAlg.ι (ZMod 3) 3 (Fin 2 → ZMod 3) e1, by
        change PT (TruncAlg.ι (ZMod 3) 3 _ e1) - TruncAlg.ι (ZMod 3) 3 _ e1 = _
        rw [TruncAlg.map_ι, hP1, map_add]; ring⟩⟩⟩
  have _ := Ver3Alg.odd_sq_zero (K := ZMod 3) PT (Submodule.Quotient.mk zT)
  let PE : ExteriorAlgebra (ZMod 3) (Fin 2 → ZMod 3) →ₐ[ZMod 3]
      ExteriorAlgebra (ZMod 3) (Fin 2 → ZMod 3) :=
    ExteriorAlgebra.map (1 + shift (ZMod 3) 2)
  have hPE1 : (PE.toLinearMap - 1) (ExteriorAlgebra.ι (ZMod 3) e1) =
      ExteriorAlgebra.ι (ZMod 3) e0 := by
    change PE (ExteriorAlgebra.ι (ZMod 3) e1) - ExteriorAlgebra.ι (ZMod 3) e1 = _
    rw [ExteriorAlgebra.map_apply_ι, hP1, map_add, add_sub_cancel_left]
  let zE : layerNum (PE.toLinearMap - 1) 2 :=
    ⟨ExteriorAlgebra.ι (ZMod 3) e0,
      ⟨LinearMap.mem_ker.mpr (by
        change PE (ExteriorAlgebra.ι (ZMod 3) e0) - ExteriorAlgebra.ι (ZMod 3) e0 = 0
        rw [ExteriorAlgebra.map_apply_ι, hP0, sub_self]),
       ⟨ExteriorAlgebra.ι (ZMod 3) e1, by simpa [pow_one] using hPE1⟩⟩⟩
  have hanti : ExteriorAlgebra.ι (ZMod 3) e0 * ExteriorAlgebra.ι (ZMod 3) e1 =
      -(ExteriorAlgebra.ι (ZMod 3) e1 * ExteriorAlgebra.ι (ZMod 3) e0) := by
    have hsq := ExteriorAlgebra.ι_sq_zero (R := ZMod 3) (e0 + e1)
    rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at hsq
    exact eq_neg_of_add_eq_zero_right hsq
  have hanti' : ExteriorAlgebra.ι (ZMod 3) e1 * ExteriorAlgebra.ι (ZMod 3) e0 =
      -(ExteriorAlgebra.ι (ZMod 3) e0 * ExteriorAlgebra.ι (ZMod 3) e1) := by
    rw [hanti, neg_neg]
  have _ := Ver3Alg.odd_comm (K := ZMod 3) zE zE hPE1 hPE1 hanti hanti'
  have _ := hasLayerParity_truncSym_prodMap (K := ZMod 3) 3 (by decide)
    (DM := LinearMap.lTensor (Fin 1 → ZMod 3) (shift (ZMod 3) 1))
    (DN := LinearMap.lTensor (Fin 2 → ZMod 3) (shift (ZMod 3) 2))
    (xM := LinearMap.rTensor (Fin 1 → ZMod 3) (jordanBlock (ZMod 3) 1))
    (xN := LinearMap.rTensor (Fin 2 → ZMod 3) (jordanBlock (ZMod 3) 2))
    (lTensor_shift_pow_prime 3 1 1 (by decide))
    (lTensor_shift_pow_prime 3 2 2 (by decide))
    (commute_tensor_jordanBlock 1 1) (commute_tensor_jordanBlock 2 2)
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock (ZMod 3) 1) (isUnipotent_one (K := ZMod 3)))
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_one (K := ZMod 3)))
    0 2
    (fun a _ ↦ by
      have h := hasLayerParity_truncSym_tensor_one (K := ZMod 3) 3 1 a
        (hasParity_truncSym_jordanBlock_char3_all 1 a)
      rw [show ((1 + 1 : ℕ) : ZMod 2) = 0 from by decide] at h; exact h)
    (fun b _ ↦ by
      have h := hasLayerParity_truncSym_tensor_J2_char3 (K := ZMod 3) 2 b
        (fun k _ ↦ hasParity_extMap_jordanBlock_char3_all 2 k)
      rw [show ((2 + 2 : ℕ) : ZMod 2) = 0 from by decide] at h; exact h)
  have _ := blockCount_bottomLayer_truncSym_jordanBlock_prime (K := ZMod 5) 5 2 10
    (commute_tensor_jordanBlock 2 5) (c' := 1) le_rfl (by decide) 1
  have _ := hasLayerParity_truncSym_tensor_prime (K := ZMod 5) 5 (by decide) 1 5
    (fun _ ↦ fun c _ hne ↦ by
      rw [show (5 / 5 : ℕ) = 1 from rfl,
        ← blockCount_conj' (jordanBlock (ZMod 5) 1) (truncSymMap 5 1 (jordanBlock (ZMod 5) 1))
          (truncSymOneEquiv 5 (Fin 1 → ZMod 5))
          (fun v ↦ (truncSymOneEquiv_map 5 (jordanBlock (ZMod 5) 1) v).symm) c] at hne
      rw [blockCount_jordanBlock (ZMod 5) (by decide : 0 < 1) c] at hne
      have hc1 : c = 1 := by by_contra h; simp [h] at hne
      subst hc1; decide)
  have hshift5 :
      finrank (ZMod 5) (BottomLayer (truncSymMap (K := ZMod 5) 5 10 (1 + shift (ZMod 5) 5) - 1) 1) =
        1 := by
    simpa using finrank_bottomLayer_truncSym_shift_prime (K := ZMod 5) 5 10 (c' := 1) le_rfl
      (by decide)
  have hcomm2 : Commute (shift (ZMod 3) 2) (jordanBlock (ZMod 3) 2) := by
    rw [← jordanBlock_sub_one]; exact Commute.sub_left (Commute.refl _) (Commute.one_left _)
  have _ := truncSym_theoremA_of_singleBlock (K := ZMod 3) 3
    truncSymSingleBlockSubOne_char3 truncSymSingleBlockMap_char3
    shift_two_pow_three shift_two_inRad 2
  have _ := truncSym_corollaryB_of_singleBlock (K := ZMod 3) 3
    truncSymSingleBlockSubOne_char3 truncSymSingleBlockMap_char3
    shift_two_pow_three hcomm2 (isUnit_of_isUnipotent (isUnipotent_jordanBlock (ZMod 3) 2)) 2
    (c' := 1) le_rfl (by decide)
  have _ := blockCount_bottomLayerMap_truncSym_pSplit_of_singleBlock (K := ZMod 3) 3
    truncSymSingleBlockSubOne_char3 truncSymSingleBlockMap_char3
    shift_two_pow_three hcomm2 (isUnit_of_isUnipotent (isUnipotent_jordanBlock (ZMod 3) 2)) 2
    (c' := 1) le_rfl (by decide) 1
  have _ := hasParity_truncSym_jordanBlock_of_layerSplit_of_singleBlock (K := ZMod 3) 3
    (by decide) truncSymSingleBlockSubOne_char3 truncSymSingleBlockMap_char3
    (i := 1) (k := 1) (r := 2) (n := 2) le_rfl le_rfl (by decide) (by decide)
    (fun a _ ↦ hasLayerParity_truncSym_tensor_one 3 (3 ^ 1 - 2) a
      (hasParity_truncSym_jordanBlock_char3_all (3 ^ 1 - 2) a))
    (fun b _ ↦ hasLayerParity_truncSym_tensor_J2_char3 2 b
      (fun k _ ↦ hasParity_extMap_jordanBlock_char3_all 2 k))
  have _ := truncSym_theoremA_char3 (K := ZMod 3) shift_two_pow_three shift_two_inRad 2
  have _ := truncSym_corollaryB_char3 (K := ZMod 3) shift_two_pow_three hcomm2
    (isUnit_of_isUnipotent (isUnipotent_jordanBlock (ZMod 3) 2)) 2 (c' := 1) le_rfl (by decide)
  have _ := hasParity_truncSym_jordanBlock_of_layerSplit_char3 (K := ZMod 3)
    (i := 1) (k := 1) (r := 2) (n := 2) le_rfl le_rfl (by decide) (by decide)
    (fun a _ ↦ hasLayerParity_truncSym_tensor_one 3 (3 ^ 1 - 2) a
      (hasParity_truncSym_jordanBlock_char3_all (3 ^ 1 - 2) a))
    (fun b _ ↦ hasLayerParity_truncSym_tensor_J2_char3 2 b
      (fun k _ ↦ hasParity_extMap_jordanBlock_char3_all 2 k))
  have _ := bottomLayer_extMap_tensor_J2_char3 (K := ZMod 3) (jordanBlock (ZMod 3) 4) 3
    (commute_tensor_jordanBlock 4 2)
  have _ := hasLayerParity_extMap_tensor_J2_char3 (K := ZMod 3) 4 3
    (hasParity_truncSym_jordanBlock_char3_all 4 3)
  have _ := bottomLayer_truncSym_tensor_J2_char3 (K := ZMod 3) 4 3
  have _ := hasLayerParity_truncSym_tensor_J2_char3 (K := ZMod 3) 4 3
    (fun k _ ↦ hasParity_extMap_jordanBlock_char3_all 4 k)
  have _ := hasLayerParity_extMap_tensor_prime (K := ZMod 5) 5 (by decide) 2 5
    (fun _ ↦ solve_prop64 5 (by decide) (by decide) (by decide))
  have _ := hasParity_extMap_and_truncSym_level_char3 (K := ZMod 3) 3 20 (by decide) 9
  have _ := hasParity_extMap_jordanBlock_char3_all (K := ZMod 3) 0 0
  have _ := hasParity_truncSym_jordanBlock_char3_all (K := ZMod 3) 0 0
  have hbc20 : HasParity 3 (extMap 9 (jordanBlock (ZMod 3) 20)) 0 :=
    bCore_char3_all (K := ZMod 3) 20 2 ⟨10, rfl⟩
  have hodd29 : HasParity 3 (extMap 11 (jordanBlock (ZMod 3) 29)) 1 := by
    have h := hasParity_extMap_jordanBlock_char3_all (K := ZMod 3) 29 11
    rwa [show ((11 * (29 - 1) + 1 : ℕ) : ZMod 2) = 1 from by decide] at h
  have hT22 : HasParity 3 (truncSymMap 3 15 (jordanBlock (ZMod 3) 22)) 0 := by
    have h := hasParity_truncSym_jordanBlock_char3_all (K := ZMod 3) 22 15
    rwa [show ((15 * (22 - 1) + 1 : ℕ) : ZMod 2) = 0 from by decide] at h
  have hT34 : HasParity 3 (truncSymMap 3 17 (jordanBlock (ZMod 3) 34)) 0 := by
    have h := hasParity_truncSym_jordanBlock_char3_all (K := ZMod 3) 34 17
    rwa [show ((17 * (34 - 1) + 1 : ℕ) : ZMod 2) = 0 from by decide] at h
  have hlam20 : HasLambdaSdim 3 (jordanBlock (ZMod 3) 20) := lambda_sdim_char3_all 20
  have hlam29 : HasLambdaSdim 3 (jordanBlock (ZMod 3) 29) := lambda_sdim_char3_all 29
  have hthm_zmod := solve_thm69_char3_unconditional (K := ZMod 3) (d := ![20, 22, 32])
    (fun i ↦ by fin_cases i <;> decide) (by decide)
  have hthm_rat := solve_thm69_char3_unconditional (K := FractionRing (ZMod 3)[X])
    (d := ![20, 22, 32]) (fun i ↦ by fin_cases i <;> decide) (by decide)
  exact ⟨hv3.1, hshift5, hbc20, hodd29, hT22, hT34, hlam20, hlam29,
    hthm_zmod.2.2.2, hthm_rat.2.2.2⟩

/-- **All-level general-`p` tower lifting (`OddPJordan.TowerLifting`) and non-commutativity
barrier for iterated `sdimSP` (`OddPJordan.DoubleSemisimpBarrier`) witnesses** over `𝔽_3`, `𝔽_5`,
and `𝔽_7` (including Level-3 multi-block `S⁺ ≇ S⁻` on `![118, 122, 128]` at `p = 5` and
`![334, 338, 346]` at `p = 7`, odd blocks, `(Λ-sdim)`, and `barrier_sdimSP_noncomm`). -/
theorem sanity_towerLifting_and_doubleSemisimpBarrier :
    FullParity (ZMod 3) 3 19 ∧
    FullParity (ZMod 3) 3 25 ∧
    FullParity (ZMod 5) 5 123 ∧
    HasLambdaSdim 3 (jordanBlock (ZMod 3) 20) ∧
    HasLambdaSdim 5 (jordanBlock (ZMod 5) 118) ∧
    HasLambdaSdim 7 (jordanBlock (ZMod 7) 334) ∧
    (¬ ∃ e : ExtEven (ZMod 3) (∀ i : Fin 4, Fin (![20, 22, 32, 34] i) → ZMod 3) ≃ₗ[ZMod 3]
        ExtOdd (ZMod 3) (∀ i : Fin 4, Fin (![20, 22, 32, 34] i) → ZMod 3),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 4 ↦
            jordanBlock (ZMod 3) (![20, 22, 32, 34] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 4 ↦
            jordanBlock (ZMod 3) (![20, 22, 32, 34] i)) (e x)) ∧
    (¬ ∃ e : ExtEven (ZMod 3) (∀ i : Fin 2, Fin (![36, 74] i) → ZMod 3) ≃ₗ[ZMod 3]
        ExtOdd (ZMod 3) (∀ i : Fin 2, Fin (![36, 74] i) → ZMod 3),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 2 ↦ jordanBlock (ZMod 3) (![36, 74] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 2 ↦ jordanBlock (ZMod 3) (![36, 74] i)) (e x)) ∧
    (¬ ∃ e : ExtEven (ZMod 5) (∀ i : Fin 3, Fin (![118, 122, 128] i) → ZMod 5) ≃ₗ[ZMod 5]
        ExtOdd (ZMod 5) (∀ i : Fin 3, Fin (![118, 122, 128] i) → ZMod 5),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 3 ↦
            jordanBlock (ZMod 5) (![118, 122, 128] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 3 ↦
            jordanBlock (ZMod 5) (![118, 122, 128] i)) (e x)) ∧
    (¬ ∃ e : ExtEven (ZMod 7) (∀ i : Fin 3, Fin (![334, 338, 346] i) → ZMod 7) ≃ₗ[ZMod 7]
        ExtOdd (ZMod 7) (∀ i : Fin 3, Fin (![334, 338, 346] i) → ZMod 7),
      ∀ x, e (extEven (LinearMap.piMap fun i : Fin 3 ↦
            jordanBlock (ZMod 7) (![334, 338, 346] i)) x) =
        extOdd (LinearMap.piMap fun i : Fin 3 ↦
            jordanBlock (ZMod 7) (![334, 338, 346] i)) (e x)) ∧
    (sdimSP 3 (doubleSemisimpD1 (ZMod 3) 3) (1 + doubleSemisimpD2 (ZMod 3) 3 (by omega))
        (commute_doubleSemisimpD1_one_add_D2 (ZMod 3) 3 (by omega)) ≠
      sdimSP 3 (doubleSemisimpD2 (ZMod 3) 3 (by omega)) (1 + doubleSemisimpD1 (ZMod 3) 3)
        (commute_doubleSemisimpD2_one_add_D1 (ZMod 3) 3 (by omega))) ∧
    (sdimSP 5 (doubleSemisimpD1 (ZMod 5) 5) (1 + doubleSemisimpD2 (ZMod 5) 5 (by omega))
        (commute_doubleSemisimpD1_one_add_D2 (ZMod 5) 5 (by omega)) ≠
      sdimSP 5 (doubleSemisimpD2 (ZMod 5) 5 (by omega)) (1 + doubleSemisimpD1 (ZMod 5) 5)
        (commute_doubleSemisimpD2_one_add_D1 (ZMod 5) 5 (by omega))) := by
  have _ := wedge_retract_of_choose_ne_zero_forall (K := ZMod 5) (M := Fin 4 → ZMod 5)
    (a := 3) (b := 1) (by decide) (by decide)
  have _ := hasLayerParity_extMap_of_choose_not_dvd (K := ZMod 5) 5 (by decide)
    (lTensor_shift_pow_prime 5 2 2 (by decide)) (commute_tensor_jordanBlock 2 2)
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock (ZMod 5) 2) (isUnipotent_one (K := ZMod 5)))
    ((2 + 2 : ℕ) : ZMod 2) (a := 3) (b := 1) (by decide) (by decide)
    (hasLayerParity_extMap_tensor_lt_prime 5 (by decide) 2 2 1 (by decide) (by decide))
    (hasLayerParity_extMap_tensor_lt_prime 5 (by decide) 2 2 2 (by decide) (by decide))
  have _ := hasLayerParity_extMap_all_of_mul_lt_two_sq (K := ZMod 5) 5 (by decide)
    (w := 3) (c := 4) (by decide) (by decide)
    (hasLayerParity_extMap_tensor_c_p_sub_one_le_prime 5 (by decide) (by decide)) 6
  have hlt5 : FullParity (ZMod 5) 5 7 := fullParity_of_lt_two_mul 5 (by decide) (by decide)
  have _ := hasLambdaSdim_of_fullParity (K := ZMod 5) 5 hlt5
  have _ := fullParity_mul_prime_pow (K := ZMod 5) 5 (by decide) 1 hlt5
  have _ := hasLayerParity_extMap_tensor_c_prime_all (K := ZMod 5) 5 (by decide) hlt5 5
  have _ := fullParity_of_degP_lt_two_sq (K := ZMod 3) 3 (by decide) (d := 14) (by decide)
    (bCore_deg3_all_d 14)
  have _ := fullParity_of_level2_settled (K := ZMod 5) 5 (by decide) (k := 2) (r := 2)
    (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
  have _ := fullParity_tower_sub_step (K := ZMod 5) 5 (by decide) (N := 2) (w := 3)
    (by decide) (by decide) (by decide)
    (hasLayerParity_extMap_tensor_c_p_sub_one_le_prime 5 (by decide) (by decide))
    (fullParity_of_lt_two_mul 5 (by decide) (by decide))
  have : CharP (FractionRing (ZMod 5)[X]) 5 :=
    charP_of_injective_algebraMap
      (IsFractionRing.injective (ZMod 5)[X] (FractionRing (ZMod 5)[X])) 5
  have _ := fullParity_prime_pow_sub_le_add_two (K := FractionRing (ZMod 5)[X]) 5 (by decide)
    (N := 3) (w := 7) (by decide) (by decide)
  have _ := fullParity_prime_pow_sub_of_settled_sq (K := ZMod 3) 3 (by decide) (N := 3) (w := 7)
    (by decide) (by decide) (by decide) (bCore_deg3_all_d (3 ^ 2 - 7))
  have _ := fullParity_tower_add_step (K := ZMod 5) 5 (by decide) (N := 2) (w := 2)
    (by decide) (by decide)
    (fullParity_prime_pow_sub_le_prime 5 (by decide) (by decide) (by decide))
    (hasLayerParity_extMap_all_of_mul_lt_two_sq 5 (by decide) (by decide) (by decide)
      (hasLayerParity_extMap_tensor_prime_of_mul_lt 5 (by decide) 2 2 (by decide) (by decide)))
  have _ := fullParity_prime_pow_add (K := ZMod 5) 5 (by decide) (N := 3) (w := 3)
    (by decide) (by decide)
  have _ := fullParity_char3_pow_sub (K := ZMod 3) (N := 3) (w := 7) (by decide) (by decide)
  have _ := fullParity_char3_pow_add (K := ZMod 3) (N := 3) (w := 7) (by decide) (by decide)
  have _ := hasParity_char3_20 (K := ZMod 3) 9
  have _ := hasParity_char3_22 (K := ZMod 3) 9
  have _ := hasParity_char3_32 (K := ZMod 3) 9
  have _ := hasParity_char3_34 (K := ZMod 3) 9
  have _ := hasParity_char5_118 (K := ZMod 5) 5
  have _ := hasParity_char5_122 (K := ZMod 5) 5
  have _ := hasParity_char5_128 (K := ZMod 5) 5
  have _ := hasParity_char7_334 (K := ZMod 7) 7
  have _ := hasParity_char7_338 (K := ZMod 7) 7
  have _ := hasParity_char7_346 (K := ZMod 7) 7
  have _ := fullParity_of_isTowerSettledBlock_even (K := ZMod 5) 5 (by decide) (e := 118)
    ⟨59, rfl⟩ (Or.inr (Or.inr (Or.inl ⟨3, 7, by omega, by omega, by decide⟩)))
  have _ := barrier_sdimSP_noncomm (ZMod 5) 5 (by decide)
  have h19 : FullParity (ZMod 3) 3 19 := fullParity_char3_lt_36 (by decide)
  have h25 : FullParity (ZMod 3) 3 25 := fullParity_char3_lt_36 (by decide)
  have h123 : FullParity (ZMod 5) 5 123 :=
    fullParity_prime_pow_sub_le_prime (K := ZMod 5) 5 ⟨2, rfl⟩ (N := 3) (w := 2)
      (by omega) (by omega)
  have hlam3 : HasLambdaSdim 3 (jordanBlock (ZMod 3) 20) := by
    have h := hasLambdaSdim_tower (K := ZMod 3) 3 ⟨1, rfl⟩ (k := 0) (e := 20) ⟨10, rfl⟩
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 3, 7, by omega, by omega, Or.inl (by decide)⟩))))
    rwa [pow_zero, one_mul] at h
  have hlam5 : HasLambdaSdim 5 (jordanBlock (ZMod 5) 118) := by
    have h := hasLambdaSdim_tower (K := ZMod 5) 5 ⟨2, rfl⟩ (k := 0) (e := 118) ⟨59, rfl⟩
      (Or.inr (Or.inr (Or.inl ⟨3, 7, by omega, by omega, by decide⟩)))
    rwa [pow_zero, one_mul] at h
  have hlam7 : HasLambdaSdim 7 (jordanBlock (ZMod 7) 334) := by
    have h := hasLambdaSdim_tower (K := ZMod 7) 7 ⟨3, rfl⟩ (k := 0) (e := 334) ⟨167, rfl⟩
      (Or.inr (Or.inr (Or.inl ⟨3, 9, by omega, by omega, by decide⟩)))
    rwa [pow_zero, one_mul] at h
  have hm3 := solve_thm69_tower (K := ZMod 3) 3 ⟨1, rfl⟩ ![20, 22, 32, 34] (by decide) fun i ↦ by
    fin_cases i
    · exact ⟨0, 20, ⟨10, rfl⟩, by simp, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, 3, 7, by omega, by omega, Or.inl (by decide)⟩)))⟩
    · exact ⟨0, 22, ⟨11, rfl⟩, by simp, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, 3, 5, by omega, by omega, Or.inl (by decide)⟩)))⟩
    · exact ⟨0, 32, ⟨16, rfl⟩, by simp, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, 3, 5, by omega, by omega, Or.inr (by decide)⟩)))⟩
    · exact ⟨0, 34, ⟨17, rfl⟩, by simp, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, 3, 7, by omega, by omega, Or.inr (by decide)⟩)))⟩
  have hm3b := solve_thm69_tower (K := ZMod 3) 3 ⟨1, rfl⟩ ![36, 74] (by decide) fun i ↦ by
    fin_cases i
    · exact ⟨2, 4, ⟨2, rfl⟩, by decide, Or.inl (Or.inl (by decide))⟩
    · exact ⟨0, 74, ⟨37, rfl⟩, by simp, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, 4, 7, by omega, by omega, Or.inl (by decide)⟩)))⟩
  have hm5 := solve_thm69_tower (K := ZMod 5) 5 ⟨2, rfl⟩ ![118, 122, 128] (by decide) fun i ↦ by
    fin_cases i
    · exact ⟨0, 118, ⟨59, rfl⟩, by simp,
        Or.inr (Or.inr (Or.inl ⟨3, 7, by omega, by omega, by decide⟩))⟩
    · exact ⟨0, 122, ⟨61, rfl⟩, by simp,
        Or.inr (Or.inl ⟨3, 3, by omega, by omega, by decide⟩)⟩
    · exact ⟨0, 128, ⟨64, rfl⟩, by simp,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨3, 3, by omega, by omega, by decide⟩)))⟩
  have hm7 := solve_thm69_tower (K := ZMod 7) 7 ⟨3, rfl⟩ ![334, 338, 346] (by decide) fun i ↦ by
    fin_cases i
    · exact ⟨0, 334, ⟨167, rfl⟩, by simp,
        Or.inr (Or.inr (Or.inl ⟨3, 9, by omega, by omega, by decide⟩))⟩
    · exact ⟨0, 338, ⟨169, rfl⟩, by simp,
        Or.inr (Or.inl ⟨3, 5, by omega, by omega, by decide⟩)⟩
    · exact ⟨0, 346, ⟨173, rfl⟩, by simp,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨3, 3, by omega, by omega, by decide⟩)))⟩
  have _ := doubleSemisimpD1_pow_apply (ZMod 3) 3 2 (by decide) 0 0
  have _ := doubleSemisimpD1_pow_prime (ZMod 3) 3 (by decide)
  have _ := doubleSemisimpD1_pow_sub_one_ne_zero (ZMod 3) 3 (by decide)
  have _ := doubleSemisimpD2_sq (ZMod 3) 3 (by decide)
  have _ := doubleSemisimpD2_ne_zero (ZMod 3) 3 (by decide)
  have _ := doubleSemisimpD2_pow_prime (ZMod 3) 3 (by decide)
  have _ := doubleSemisimpD1_mul_D2 (ZMod 3) 3 (by decide)
  have _ := doubleSemisimpD2_mul_D1 (ZMod 3) 3 (by decide)
  have hb3 : sdimSP 3 (doubleSemisimpD1 (ZMod 3) 3) (1 + doubleSemisimpD2 (ZMod 3) 3 (by omega))
        (commute_doubleSemisimpD1_one_add_D2 (ZMod 3) 3 (by omega)) ≠
      sdimSP 3 (doubleSemisimpD2 (ZMod 3) 3 (by omega)) (1 + doubleSemisimpD1 (ZMod 3) 3)
        (commute_doubleSemisimpD2_one_add_D1 (ZMod 3) 3 (by omega)) := by
    rw [sdimSP_doubleSemisimp_order1 (ZMod 3) 3 (by omega),
      sdimSP_doubleSemisimp_order2 (ZMod 3) 3 ⟨1, rfl⟩ (by omega)]
    decide
  have hb5 : sdimSP 5 (doubleSemisimpD1 (ZMod 5) 5) (1 + doubleSemisimpD2 (ZMod 5) 5 (by omega))
        (commute_doubleSemisimpD1_one_add_D2 (ZMod 5) 5 (by omega)) ≠
      sdimSP 5 (doubleSemisimpD2 (ZMod 5) 5 (by omega)) (1 + doubleSemisimpD1 (ZMod 5) 5)
        (commute_doubleSemisimpD2_one_add_D1 (ZMod 5) 5 (by omega)) := by
    rw [sdimSP_doubleSemisimp_order1 (ZMod 5) 5 (by omega),
      sdimSP_doubleSemisimp_order2 (ZMod 5) 5 ⟨2, rfl⟩ (by omega)]
    decide
  exact ⟨h19, h25, h123, hlam3, hlam5, hlam7, hm3.2.2.2, hm3b.2.2.2, hm5.2.2.2, hm7.2.2.2, hb3, hb5⟩

/-- **Verlinde-shaped `p ≥ 5` obstruction witnesses** (`OddPJordan.VerlindeObstruction`) over
`𝔽_3`, `𝔽_5`, `𝔽_7`, and the non-prime transcendental characteristic-`5` field `𝔽_5(X)`, directly
instantiating all 19 cataloged obstruction, Clebsch–Gordan, `(TS)`/`(TT)` failure, and `p = 3`
contrast theorems. -/
theorem sanity_verlindeObstruction :
    (verChebyshev (5 - 1)).eval 2 ≠ 0 ∧
    (¬ ∃ χ : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 5) V] [FiniteDimensional (ZMod 5) V],
        Module.End (ZMod 5) V → SVecK0,
      IsVerPFusionInvariant (ZMod 5) 5 SVecK0 χ) ∧
    (¬ ∃ χ : ∀ (V : Type) [AddCommGroup V] [Module (FractionRing (ZMod 5)[X]) V]
          [FiniteDimensional (FractionRing (ZMod 5)[X]) V],
        Module.End (FractionRing (ZMod 5)[X]) V → SVecK0,
      IsVerPFusionInvariant (FractionRing (ZMod 5)[X]) 5 SVecK0 χ) ∧
    blockCount (TensorProduct.map (jordanBlock (ZMod 5) 2) (jordanBlock (ZMod 5) 2)) 3 = 1 ∧
    nonFreeLayerDim (ZMod 5) 5
      (TensorProduct.map (jordanBlock (ZMod 5) 2) (jordanBlock (ZMod 5) 2)) = 2 ∧
    finrank (ZMod 5)
      (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → ZMod 5) (shift (ZMod 5) 2)) - 1) 1) =
      3 ∧
    finrank (ZMod 5)
      (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → ZMod 5) (shift (ZMod 5) 2)) - 1) 3) =
      1 ∧
    finrank (ZMod 5) (BottomLayer
      (truncSymMap (K := ZMod 5) 5 5
        (1 + LinearMap.lTensor (Fin 1 → ZMod 5) (shift (ZMod 5) 4)) - 1) 2) = 1 ∧
    finrank (ZMod 5) (BottomLayer
      (truncSymMap (K := ZMod 5) 5 5
        (1 + LinearMap.lTensor (Fin 1 → ZMod 5) (shift (ZMod 5) 4)) - 1) 4) = 0 ∧
    finrank (ZMod 7) (BottomLayer
      (truncSymMap (K := ZMod 7) 7 36
        (1 + LinearMap.lTensor (Fin 1 → ZMod 7) (shift (ZMod 7) 6)) - 1) 1) = 1 := by
  have : CharP (FractionRing (ZMod 5)[X]) 5 :=
    charP_of_injective_algebraMap
      (IsFractionRing.injective (ZMod 5)[X] (FractionRing (ZMod 5)[X])) 5
  have _ := verChebyshev_eval_neg_two_zmod 5 (by decide)
  have _ := verChebyshev_two_eval_pm_one
  have hcheb5 : (verChebyshev (5 - 1)).eval 2 ≠ 0 :=
    verChebyshev_eval_int_ne_zero_of_prime_ge_five Nat.prime_five (by decide) 2
  have _ := verChebyshev_eval_rat_ne_zero_of_prime_ge_five Nat.prime_seven (by decide) (3 / 2 : ℚ)
  have hv3 := ver3_sVec_fusion_invariant_exists (ZMod 3)
  have _ := isVerPFusionInvariant_jordanBlock_eq_chebyshev (K := ZMod 3) 3 hv3
    (c := 2) (by decide) (by decide)
  have _ := isVerPFusionInvariant_chebyshev_eq_zero (K := ZMod 3) 3 hv3
  have _ := barrier_verP_no_int_fusion_hom (K := ZMod 5) 5 (by decide)
  have _ := barrier_verP_no_rat_fusion_hom (K := ZMod 7) 7 (by decide)
  have hnoS5 := barrier_verP_no_sVec_fusion_hom (K := ZMod 5) 5 (by decide)
  have hnoS5X := barrier_verP_no_sVec_fusion_hom (K := FractionRing (ZMod 5)[X]) 5 (by decide)
  have _ := verP_clebsch_gordan (K := ZMod 7) 7 (a := 3) (b := 4) (c := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnp5 := barrier_verP_nonpointed_intermediate (K := ZMod 5) 5 (by decide)
    (c := 2) le_rfl (by decide)
  have hnf5 := barrier_verP_nonFreeLayerDim_not_mult (K := ZMod 5) 5 (by decide)
  have _ := ver3_nonFreeLayerDim_J2_mul (K := ZMod 3)
  have _ := barrier_verP_TS_multiLayer_intermediate (K := ZMod 7) 7 (by decide)
    (c := 3) (by decide) (by decide)
  have hts5 := barrier_verP_TS_multiLayer_J2_exact (K := ZMod 5) 5 (by decide)
  have _ := truncSymPrimeEquivSymPModFrob_map (K := ZMod 5) 5 4 0
  have _ := blockCount_truncSym_prime_jordanBlock_le_prime (K := ZMod 5) 5 (by decide)
    (w := 4) (by decide) (by decide) (c := 2) (by decide) (by decide)
  have htt5 := barrier_verP_TT_degree_p_wrong_layer (K := ZMod 5) 5 (by decide)
  have htt7 := barrier_verP_TT_top_degree_exceeds_exterior (K := ZMod 7) 7 (by decide)
  have htt7_1 : finrank (ZMod 7) (BottomLayer
      (truncSymMap (K := ZMod 7) 7 36
        (1 + LinearMap.lTensor (Fin 1 → ZMod 7) (shift (ZMod 7) 6)) - 1) 1) = 1 := by
    have h := htt7.2.1
    rw [show (7 - 1 : ℕ) ^ 2 = 36 by decide, show (7 - 1 : ℕ) = 6 by decide] at h
    exact h
  exact ⟨hcheb5, hnoS5, hnoS5X, hnp5.2.1, hnf5.2.1, hts5.1, hts5.2, htt5.1, htt5.2, htt7_1⟩

section SpinHalfSpinSanity

open CliffordAlgebra TauCeti

private lemma finrank_splitEvenSpace (K : Type*) [Field K] (n : ℕ) :
    finrank K (SplitEvenSpace K n) = 2 * n := by
  rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  omega

private lemma blockCount_odd_eq_zero_of_even_partition {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℕ} {d : Fin k → ℕ}
    (hd : ∀ i, Even (d i)) {f : Module.End K V}
    (hbc : ∀ m, blockCount f m = 2 * ∑ i : Fin k, if m = d i then 1 else 0) :
    ∀ m, Odd m → blockCount f m = 0 := by
  intro m hm
  rw [hbc m]
  have h0 : ∀ i : Fin k, m ≠ d i := fun i heq ↦ by
    subst heq; exact (Nat.not_even_iff_odd.mpr hm) (hd i)
  simp [h0]

private lemma sanity_spinBridge_charZero :
    ∃ u : spinGroup (splitEvenForm ℚ (∑ i : Fin 2, (![2, 4] : Fin 2 → ℕ) i)),
      IsUnipotent (spinVectorAction _ u).toLinearMap ∧
      ¬ ∃ e : spinPlus (splitEvenForm ℚ _) (splitEvenPolarization ℚ _) ≃ₗ[ℚ]
          spinMinus (splitEvenForm ℚ _) (splitEvenPolarization ℚ _),
        ∀ s, e (spinPlusAction _ _ (splitEvenPolarization_line ℚ _) (spinGroupToEven _ u) s) =
          spinMinusAction _ _ (splitEvenPolarization_line ℚ _) (spinGroupToEven _ u) (e s) := by
  have _ := extEvenToEvenOdd_bijective (K := ℚ) (M := Fin 2 → ℚ)
  have _ := extOddToEvenOdd_bijective (K := ℚ) (M := Fin 2 → ℚ)
  have _ := fun s ↦ evenOddZeroEquivExtEven_map (jordanBlock ℚ 2) s
  have _ := fun s ↦ evenOddZeroEquivExtOdd_map (jordanBlock ℚ 2) s
  have _ := fun z ↦ extEvenCongr_map (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    (f := jordanBlock ℚ 2) (g := jordanBlock ℚ 2) (fun _ ↦ rfl) z
  have _ := fun z ↦ extOddCongr_map (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    (f := jordanBlock ℚ 2) (g := jordanBlock ℚ 2) (fun _ ↦ rfl) z
  have _ := fun (s : CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 2 → ℚ)) 0) ↦
    exteriorAlgebra_map_mem_evenOdd (jordanBlock ℚ 2) s.2
  have _ := siegelTransvection_mem_spinGroup (splitEvenForm ℚ 2)
    ((0, Pi.single 0 1) : SplitEvenSpace ℚ 2)
    ((LinearMap.proj 0, 0) : SplitEvenSpace ℚ 2)
    ((0, Pi.single 1 1) : SplitEvenSpace ℚ 2)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hexQ := exists_unipotent_spinGroup_of_partition (K := ℚ) (![2, 4] : Fin 2 → ℕ) (by decide)
  rcases hexQ with ⟨uQ, huQ_unip, _, huQ_bc⟩
  have huQ_even : ∀ m, Odd m → blockCount (spinVectorAction _ uQ).toLinearMap m = 0 :=
    blockCount_odd_eq_zero_of_even_partition
      (fun i ↦ by fin_cases i <;> decide) huQ_bc
  have hV2Q : 2 ≤ finrank ℚ (SplitEvenSpace ℚ (∑ i : Fin 2, (![2, 4] : Fin 2 → ℕ) i)) := by
    rw [finrank_splitEvenSpace]; decide
  have _ := isUnit_one_add_of_isUnipotent huQ_unip
  have _ := cayleyNilpotent_mul_one_add huQ_unip
  have _ := one_add_mul_cayleyNilpotent huQ_unip
  have _ := isNilpotent_cayleyNilpotent huQ_unip
  have _ := cayleyNilpotent_pow_eq huQ_unip 2
  have _ := blockCount_one_add_cayleyNilpotent huQ_unip 2
  have _ := submodule_map_le_iff_cayley huQ_unip (splitEvenPolarization ℚ _).W
  have _ := cayleyNilpotent_skewAdjoint (splitEvenForm ℚ _).polarBilin huQ_unip
    (fun x y ↦ by simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add,
      spinVectorAction_map_app])
  have hp21Q := solve_prop21_lagrangian_normalForm (splitEvenForm ℚ _)
    (nondegenerate_splitEvenForm ℚ _) (spinVectorAction _ uQ)
    (spinVectorAction_map_app _ uQ) huQ_unip huQ_even
  rcases hp21Q with ⟨PQ', hWQ', hW'Q', _, _, hlineQ', _, _, _, _⟩
  have _ := even_blockCount_of_orthogonal_veryEven (splitEvenForm ℚ _)
    (nondegenerate_splitEvenForm ℚ _) (spinVectorAction _ uQ)
    (spinVectorAction_map_app _ uQ) huQ_unip huQ_even 2
  have _ := spinRep_eq_smul_exteriorAlgebra_map PQ' hlineQ' uQ hWQ' hW'Q'
  have _ := spinHalfSpin_equiv_of_polarizations hV2Q (splitEvenPolarization ℚ _) PQ'
    (splitEvenPolarization_line ℚ _) hlineQ'
  have _ := solve_prop22_spinGroup_halfSpin_model hV2Q (splitEvenPolarization ℚ _)
    (splitEvenPolarization_line ℚ _) uQ huQ_unip huQ_even
  have hsepQ := solve_thm31_charZero_spinGroup hV2Q (splitEvenPolarization ℚ _)
    (splitEvenPolarization_line ℚ _) uQ huQ_unip huQ_even
  exact ⟨uQ, huQ_unip, hsepQ⟩

private lemma sanity_spinBridge_algClosure :
    ∃ u : spinGroup (splitEvenForm (AlgebraicClosure ℚ) (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i)),
      ¬ ∃ e : spinPlus (splitEvenForm (AlgebraicClosure ℚ) _)
          (SpinPolarizationData.ofNondegenerate (splitEvenForm (AlgebraicClosure ℚ) _)
            (nondegenerate_splitEvenForm _ _)) ≃ₗ[AlgebraicClosure ℚ]
          spinMinus (splitEvenForm (AlgebraicClosure ℚ) _)
          (SpinPolarizationData.ofNondegenerate (splitEvenForm (AlgebraicClosure ℚ) _)
            (nondegenerate_splitEvenForm _ _)),
        ∀ s, e (spinPlusAction _ _
            ((SpinPolarizationData.ofNondegenerate (splitEvenForm (AlgebraicClosure ℚ) _)
              (nondegenerate_splitEvenForm _ _)).line_eq_bot_of_even_finrank
              (by rw [finrank_splitEvenSpace]; exact ⟨_, by ring⟩))
            (spinGroupToEven _ u) s) =
          spinMinusAction _ _
            ((SpinPolarizationData.ofNondegenerate (splitEvenForm (AlgebraicClosure ℚ) _)
              (nondegenerate_splitEvenForm _ _)).line_eq_bot_of_even_finrank
              (by rw [finrank_splitEvenSpace]; exact ⟨_, by ring⟩))
            (spinGroupToEven _ u) (e s) := by
  let _ : Invertible (2 : AlgebraicClosure ℚ) := invertibleOfNonzero (by norm_num)
  have hexA := exists_unipotent_spinGroup_of_partition (K := AlgebraicClosure ℚ)
    (![2] : Fin 1 → ℕ) (by decide)
  rcases hexA with ⟨uA, huA_unip, _, huA_bc⟩
  have huA_even : ∀ m, Odd m → blockCount (spinVectorAction _ uA).toLinearMap m = 0 :=
    blockCount_odd_eq_zero_of_even_partition
      (fun i ↦ by fin_cases i; decide) huA_bc
  have hV2A : 2 ≤ finrank (AlgebraicClosure ℚ) (SplitEvenSpace (AlgebraicClosure ℚ)
      (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i)) := by
    rw [finrank_splitEvenSpace]; decide
  have hVevA : Even (finrank (AlgebraicClosure ℚ) (SplitEvenSpace (AlgebraicClosure ℚ)
      (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i))) := by
    rw [finrank_splitEvenSpace]; exact ⟨_, by ring⟩
  exact ⟨uA, solve_thm31_charZero_spinGroup_ofNondegenerate
    (nondegenerate_splitEvenForm (AlgebraicClosure ℚ) _) hVevA hV2A uA huA_unip huA_even⟩

private lemma sanity_spinBridge_oddP :
    (∃ u : spinGroup (splitEvenForm (ZMod 3) (∑ i : Fin 2, (![2, 4] : Fin 2 → ℕ) i)),
      ¬ ∃ e : spinPlus (splitEvenForm (ZMod 3) _) (splitEvenPolarization (ZMod 3) _) ≃ₗ[ZMod 3]
          spinMinus (splitEvenForm (ZMod 3) _) (splitEvenPolarization (ZMod 3) _),
        ∀ s, e (spinPlusAction _ _ (splitEvenPolarization_line (ZMod 3) _)
            (spinGroupToEven _ u) s) =
          spinMinusAction _ _ (splitEvenPolarization_line (ZMod 3) _)
            (spinGroupToEven _ u) (e s)) ∧
    (∃ u : spinGroup (splitEvenForm (ZMod 5) (∑ i : Fin 2, (![2, 4] : Fin 2 → ℕ) i)),
      ¬ ∃ e : spinPlus (splitEvenForm (ZMod 5) _) (splitEvenPolarization (ZMod 5) _) ≃ₗ[ZMod 5]
          spinMinus (splitEvenForm (ZMod 5) _) (splitEvenPolarization (ZMod 5) _),
        ∀ s, e (spinPlusAction _ _ (splitEvenPolarization_line (ZMod 5) _)
            (spinGroupToEven _ u) s) =
          spinMinusAction _ _ (splitEvenPolarization_line (ZMod 5) _)
            (spinGroupToEven _ u) (e s)) ∧
    (∃ u : spinGroup (splitEvenForm (ZMod 7) (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i)),
      ¬ ∃ e : spinPlus (splitEvenForm (ZMod 7) _) (splitEvenPolarization (ZMod 7) _) ≃ₗ[ZMod 7]
          spinMinus (splitEvenForm (ZMod 7) _) (splitEvenPolarization (ZMod 7) _),
        ∀ s, e (spinPlusAction _ _ (splitEvenPolarization_line (ZMod 7) _)
            (spinGroupToEven _ u) s) =
          spinMinusAction _ _ (splitEvenPolarization_line (ZMod 7) _)
            (spinGroupToEven _ u) (e s)) := by
  let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (by decide)
  have hex3 := exists_unipotent_spinGroup_of_partition (K := ZMod 3) (![2, 4] : Fin 2 → ℕ)
    (by decide)
  rcases hex3 with ⟨u3, hu3_unip, _, hu3_bc⟩
  have hu3_even : ∀ m, Odd m → blockCount (spinVectorAction _ u3).toLinearMap m = 0 :=
    blockCount_odd_eq_zero_of_even_partition
      (fun i ↦ by fin_cases i <;> decide) hu3_bc
  have hV2_3 : 2 ≤ finrank (ZMod 3) (SplitEvenSpace (ZMod 3)
      (∑ i : Fin 2, (![2, 4] : Fin 2 → ℕ) i)) := by
    rw [finrank_splitEvenSpace]; decide
  have hsep3 := solve_thm69_char3_spinGroup hV2_3 (splitEvenPolarization (ZMod 3) _)
    (splitEvenPolarization_line (ZMod 3) _) u3 hu3_unip hu3_even
  let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (by decide)
  have hex5 := exists_unipotent_spinGroup_of_partition (K := ZMod 5) (![2, 4] : Fin 2 → ℕ)
    (by decide)
  rcases hex5 with ⟨u5, hu5_unip, _, hu5_bc⟩
  have hu5_even : ∀ m, Odd m → blockCount (spinVectorAction _ u5).toLinearMap m = 0 :=
    blockCount_odd_eq_zero_of_even_partition
      (fun i ↦ by fin_cases i <;> decide) hu5_bc
  have hu5_settled : ∀ m, blockCount (spinVectorAction _ u5).toLinearMap m ≠ 0 →
      ∃ ki ei, Even ei ∧ m = 5 ^ ki * ei ∧ IsTowerSettledBlock 5 ei := by
    intro m hm
    rw [hu5_bc m] at hm
    by_cases h2 : m = 2
    · subst h2; exact ⟨0, 2, ⟨1, rfl⟩, by simp, Or.inl (Or.inl (by decide))⟩
    · by_cases h4 : m = 4
      · subst h4; exact ⟨0, 4, ⟨2, rfl⟩, by simp, Or.inl (Or.inl (by decide))⟩
      · exfalso; apply hm
        have h0 : ∀ i : Fin 2, m ≠ (![2, 4] : Fin 2 → ℕ) i := by
          intro i; fin_cases i <;> assumption
        simp [h0]
  have hV2_5 : 2 ≤ finrank (ZMod 5) (SplitEvenSpace (ZMod 5)
      (∑ i : Fin 2, (![2, 4] : Fin 2 → ℕ) i)) := by
    rw [finrank_splitEvenSpace]; decide
  have hsep5 := solve_thm69_tower_spinGroup 5 ⟨2, rfl⟩ hV2_5 (splitEvenPolarization (ZMod 5) _)
    (splitEvenPolarization_line (ZMod 5) _) u5 hu5_unip hu5_even hu5_settled
  let _ : Invertible (2 : ZMod 7) := invertibleOfNonzero (by decide)
  have hex7 := exists_unipotent_spinGroup_of_partition (K := ZMod 7) (![2] : Fin 1 → ℕ) (by decide)
  rcases hex7 with ⟨u7, hu7_unip, _, hu7_bc⟩
  have hu7_even : ∀ m, Odd m → blockCount (spinVectorAction _ u7).toLinearMap m = 0 :=
    blockCount_odd_eq_zero_of_even_partition
      (fun i ↦ by fin_cases i; decide) hu7_bc
  have hu7_settled : ∀ m, blockCount (spinVectorAction _ u7).toLinearMap m ≠ 0 →
      ∃ ki ei, Even ei ∧ m = 7 ^ ki * ei ∧ IsTowerSettledBlock 7 ei := by
    intro m hm
    rw [hu7_bc m] at hm
    by_cases h2 : m = 2
    · subst h2; exact ⟨0, 2, ⟨1, rfl⟩, by simp, Or.inl (Or.inl (by decide))⟩
    · exfalso; apply hm; simp [h2]
  have hV2_7 : 2 ≤ finrank (ZMod 7) (SplitEvenSpace (ZMod 7)
      (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i)) := by
    rw [finrank_splitEvenSpace]; decide
  have hsep7 := solve_thm69_tower_spinGroup 7 ⟨3, rfl⟩ hV2_7 (splitEvenPolarization (ZMod 7) _)
    (splitEvenPolarization_line (ZMod 7) _) u7 hu7_unip hu7_even hu7_settled
  exact ⟨⟨u3, hsep3⟩, ⟨u5, hsep5⟩, ⟨u7, hsep7⟩⟩

/-- **Spin group & half-spin Lagrangian bridge witnesses** (`OddPJordan.SpinHalfSpinBridge`) over
`ℚ`, `AlgebraicClosure ℚ`, `𝔽_3`, `𝔽_5`, and `𝔽_7`, directly instantiating the exterior parity
grading bridge, Cayley helpers, Propositions 2.1 & 2.2, Siegel transvections, and all four
unconditional `CliffordAlgebra.spinGroup Q` half-spin separation theorems (`S⁺ ≇ S⁻`). -/
theorem sanity_spinHalfSpinBridge :
    (∃ u : spinGroup (splitEvenForm ℚ (∑ i : Fin 2, (![2, 4] : Fin 2 → ℕ) i)),
      IsUnipotent (spinVectorAction _ u).toLinearMap ∧
      ¬ ∃ e : spinPlus (splitEvenForm ℚ _) (splitEvenPolarization ℚ _) ≃ₗ[ℚ]
          spinMinus (splitEvenForm ℚ _) (splitEvenPolarization ℚ _),
        ∀ s, e (spinPlusAction _ _ (splitEvenPolarization_line ℚ _) (spinGroupToEven _ u) s) =
          spinMinusAction _ _ (splitEvenPolarization_line ℚ _) (spinGroupToEven _ u) (e s)) ∧
    (∃ u : spinGroup (splitEvenForm (AlgebraicClosure ℚ) (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i)),
      ¬ ∃ e : spinPlus (splitEvenForm (AlgebraicClosure ℚ) _)
          (SpinPolarizationData.ofNondegenerate (splitEvenForm (AlgebraicClosure ℚ) _)
            (nondegenerate_splitEvenForm _ _)) ≃ₗ[AlgebraicClosure ℚ]
          spinMinus (splitEvenForm (AlgebraicClosure ℚ) _)
          (SpinPolarizationData.ofNondegenerate (splitEvenForm (AlgebraicClosure ℚ) _)
            (nondegenerate_splitEvenForm _ _)),
        ∀ s, e (spinPlusAction _ _
            ((SpinPolarizationData.ofNondegenerate (splitEvenForm (AlgebraicClosure ℚ) _)
              (nondegenerate_splitEvenForm _ _)).line_eq_bot_of_even_finrank
              (by rw [finrank_splitEvenSpace]; exact ⟨_, by ring⟩))
            (spinGroupToEven _ u) s) =
          spinMinusAction _ _
            ((SpinPolarizationData.ofNondegenerate (splitEvenForm (AlgebraicClosure ℚ) _)
              (nondegenerate_splitEvenForm _ _)).line_eq_bot_of_even_finrank
              (by rw [finrank_splitEvenSpace]; exact ⟨_, by ring⟩))
            (spinGroupToEven _ u) (e s)) ∧
    (∃ u : spinGroup (splitEvenForm (ZMod 3) (∑ i : Fin 2, (![2, 4] : Fin 2 → ℕ) i)),
      ¬ ∃ e : spinPlus (splitEvenForm (ZMod 3) _) (splitEvenPolarization (ZMod 3) _) ≃ₗ[ZMod 3]
          spinMinus (splitEvenForm (ZMod 3) _) (splitEvenPolarization (ZMod 3) _),
        ∀ s, e (spinPlusAction _ _ (splitEvenPolarization_line (ZMod 3) _)
            (spinGroupToEven _ u) s) =
          spinMinusAction _ _ (splitEvenPolarization_line (ZMod 3) _)
            (spinGroupToEven _ u) (e s)) ∧
    (∃ u : spinGroup (splitEvenForm (ZMod 5) (∑ i : Fin 2, (![2, 4] : Fin 2 → ℕ) i)),
      ¬ ∃ e : spinPlus (splitEvenForm (ZMod 5) _) (splitEvenPolarization (ZMod 5) _) ≃ₗ[ZMod 5]
          spinMinus (splitEvenForm (ZMod 5) _) (splitEvenPolarization (ZMod 5) _),
        ∀ s, e (spinPlusAction _ _ (splitEvenPolarization_line (ZMod 5) _)
            (spinGroupToEven _ u) s) =
          spinMinusAction _ _ (splitEvenPolarization_line (ZMod 5) _)
            (spinGroupToEven _ u) (e s)) ∧
    (∃ u : spinGroup (splitEvenForm (ZMod 7) (∑ i : Fin 1, (![2] : Fin 1 → ℕ) i)),
      ¬ ∃ e : spinPlus (splitEvenForm (ZMod 7) _) (splitEvenPolarization (ZMod 7) _) ≃ₗ[ZMod 7]
          spinMinus (splitEvenForm (ZMod 7) _) (splitEvenPolarization (ZMod 7) _),
        ∀ s, e (spinPlusAction _ _ (splitEvenPolarization_line (ZMod 7) _)
            (spinGroupToEven _ u) s) =
          spinMinusAction _ _ (splitEvenPolarization_line (ZMod 7) _)
            (spinGroupToEven _ u) (e s)) :=
  ⟨sanity_spinBridge_charZero, sanity_spinBridge_algClosure, sanity_spinBridge_oddP⟩

end SpinHalfSpinSanity

section ExpAlgSplittingSanity

/-- **Generic `ExpAlgData` & shared-utility witnesses** over `𝔽_3` with a genuinely nonzero
radical operator `ρ = shift (ZMod 3) 2 ≠ 0`: directly instantiates `rad_jordanBlock_strictUpper`,
`ExpAlgData.piMap_rad_sub_one_isNegligible`, `theoremA_of_expAlg`, `corollaryB_of_theoremA`,
`ExpAlgData.hasLayerParity_prodMap`, `ExpAlgData.hasLayerParity_tensor_one` (at `w = 0` and
`w = 2`), `ExpAlgData.hasParity_jordanBlock_of_layerSplit_of_singleBlock`,
`hasLayerParity_expProd`, `hasLayerParity_of_zero_equiv`, `extExpAlgData`, `truncSymExpAlgData`,
and the consolidated `LayerFunctors` / `VerPAndGreenRecurrence` utilities. -/
theorem sanity_expAlgSplitting :
    let Fext := extExpAlgData (ZMod 3)
    let Fts := truncSymExpAlgData (ZMod 3) 3
    let D2 := shift (ZMod 3) 2
    D2 ≠ 0 ∧
    IsNegligible
      (Fext.hom 2 (1 + LinearMap.piMap (fun i : Fin 1 ↦ shift (ZMod 3) (![2] i))) - 1)
      (Fext.hom 2 (1 + LinearMap.piMap (fun i : Fin 1 ↦ shift (ZMod 3) (![2] i))) - 1)
      (Fext.hom 2 (1 + LinearMap.piMap (fun i : Fin 1 ↦ shift (ZMod 3) (![2] i))) - 1) ∧
    IsNegligible
      (Fts.hom 2 (1 + D2) - 1) (Fts.hom 2 (1 + D2) - 1) (Fts.hom 2 (1 + D2) - 1) ∧
    (∃ e : BottomLayer (Fts.hom 2 (1 + D2) - 1) 1 ≃ₗ[ZMod 3]
        BottomLayer (Fts.hom 2 (1 + pSplitDiff 3 D2) - 1) 1,
      ∀ v, e (bottomLayerMap (Fts.hom 2 (1 + D2) - 1) (Fts.hom 2 (1 + D2))
          (Fts.commute_diff (Commute.add_right (Commute.one_right D2) (Commute.refl D2)) 2) 1 v) =
        bottomLayerMap (Fts.hom 2 (1 + pSplitDiff 3 D2) - 1)
          (Fts.hom 2 (pSplitOp 3 D2 (1 + D2)
            (Commute.add_right (Commute.one_right D2) (Commute.refl D2))))
          (Fts.commute_diff (commute_pSplitDiff_pSplitOp 3 D2 (1 + D2) _) 2) 1 (e v)) ∧
    HasLayerParity 3
      (Fts.hom 2 (1 + LinearMap.lTensor (Fin 0 → ZMod 3) (shift (ZMod 3) 1)) - 1)
      (Fts.hom 2 (LinearMap.rTensor (Fin 1 → ZMod 3) (jordanBlock (ZMod 3) 0)))
      (Fts.commute_diff (commute_tensor_jordanBlock 0 1) 2)
      ((2 : ZMod 2) * ((0 + 1 : ℕ) : ZMod 2) + 1) ∧
    HasLayerParity 3
      (Fts.hom 2 (1 + LinearMap.lTensor (Fin 2 → ZMod 3) (shift (ZMod 3) 1)) - 1)
      (Fts.hom 2 (LinearMap.rTensor (Fin 1 → ZMod 3) (jordanBlock (ZMod 3) 2)))
      (Fts.commute_diff (commute_tensor_jordanBlock 2 1) 2)
      ((2 : ZMod 2) * ((2 + 1 : ℕ) : ZMod 2) + 1) ∧
    HasParity 3 (Fts.hom 2 (jordanBlock (ZMod 3) (1 * 3 ^ 1 + 1)))
      ((2 * (1 * 3 ^ 1 + 1 - 1) + 1 : ℕ) : ZMod 2) := by
  dsimp only
  let Fext := extExpAlgData (ZMod 3)
  let Fts := truncSymExpAlgData (ZMod 3) 3
  let D2 : Module.End (ZMod 3) (Fin 2 → ZMod 3) := shift (ZMod 3) 2
  have hD2_ne : D2 ≠ 0 := fun h0 ↦ by
    have hval := congrFun (LinearMap.congr_fun h0 (Pi.single 1 1)) 0
    have h1 : D2 (Pi.single 1 1) 0 = 1 := by simp [D2, shift]
    rw [h1, LinearMap.zero_apply, Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hD2_p : D2 ^ 3 = 0 := shift_pow_eq_zero_of_le (ZMod 3) (by decide : 2 ≤ 3)
  have hD2_rad : IsInRad 3 D2 D2 D2 := by
    refine ⟨fun _ ↦ rfl, fun c _ _ ↦ ?_⟩
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    have hv0 : D2 v = 0 := LinearMap.mem_ker.mp hv.1
    convert Submodule.zero_mem (layerDen D2 c)
    exact Subtype.ext hv0
  have _ := rad_jordanBlock_strictUpper 3 (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hD2_rad
  let Dpi : Module.End (ZMod 3) (∀ i : Fin 1, Fin (![2] i) → ZMod 3) :=
    LinearMap.piMap fun i : Fin 1 ↦ shift (ZMod 3) (![2] i)
  have hDpi_rad : IsInRad 3 Dpi Dpi Dpi := by
    refine ⟨fun _ ↦ rfl, fun c _ _ ↦ ?_⟩
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    have hv0 : Dpi v = 0 := LinearMap.mem_ker.mp hv.1
    convert Submodule.zero_mem (layerDen Dpi c)
    exact Subtype.ext hv0
  have hpi_ext := Fext.piMap_rad_sub_one_isNegligible 3
    (extExpAlgData_singleBlockSubOne 3) (extExpAlgData_singleBlockMap 3) 1 ![2]
    (fun i ↦ by fin_cases i; exact ⟨by decide, by decide⟩) Dpi hDpi_rad 2
  have hA_ts := (theoremA_of_expAlg Fts 3 truncSymSingleBlockSubOne_char3
    truncSymSingleBlockMap_char3 (Fts.hom 2) hD2_p hD2_rad 2
    (Fts.one_add_sub_one_pow_prime 3 hD2_p 2)
    (fun _ _ e ↦ ⟨Fts.mapEquiv 2 e, fun f w ↦
      Fts.mapEquiv_conj e (fun v ↦ by simp [LinearEquiv.conj_apply]) 2 w⟩)).1
  have hcomm1D2 : Commute D2 (1 + D2) :=
    Commute.add_right (Commute.one_right D2) (Commute.refl D2)
  have hB_ts := corollaryB_of_theoremA 3 hD2_p hcomm1D2
    (isUnit_of_isUnipotent ⟨3, by simpa using hD2_p⟩) (Fts.hom 2) (Fts.hom 2) (Fts.hom_mul 2)
    (Fts.commute_diff hcomm1D2 2) (fun hy ↦ Fts.commute_diff hy 2)
    (fun hρ ↦ (theoremA_of_expAlg Fts 3 truncSymSingleBlockSubOne_char3
      truncSymSingleBlockMap_char3 (Fts.hom 2) (pSplitDiff_pow_prime 3 D2) hρ 2
      (Fts.one_add_sub_one_pow_prime 3 (pSplitDiff_pow_prime 3 D2) 2)
      (fun _ _ e ↦ ⟨Fts.mapEquiv 2 e, fun f w ↦
        Fts.mapEquiv_conj e (fun v ↦ by simp [LinearEquiv.conj_apply]) 2 w⟩)).2)
    (fun φ ↦ ⟨Fts.mapEquiv 2 φ, fun f w ↦
      Fts.mapEquiv_conj φ (fun v ↦ by simp [LinearEquiv.conj_apply]) 2 w⟩)
    (c' := 1) le_rfl (by decide)
  have hL_ts0 := Fts.hasLayerParity_tensor_one 3 0 2
    (hasParity_truncSym_jordanBlock_char3_all 0 2)
  have hL_ts2 := Fts.hasLayerParity_tensor_one 3 2 2
    (hasParity_truncSym_jordanBlock_char3_all 2 2)
  have hsplit_ts := Fts.hasParity_jordanBlock_of_layerSplit_of_singleBlock 3 ⟨1, rfl⟩
    truncSymSingleBlockSubOne_char3 truncSymSingleBlockMap_char3 (i := 1) (k := 1) (r := 1) (n := 2)
    le_rfl le_rfl (by decide) (by decide)
    (fun a _ ↦ Fts.hasLayerParity_tensor_one 3 2 a (hasParity_truncSym_jordanBlock_char3_all 2 a))
    (fun b _ ↦ hasLayerParity_truncSym_tensor_J2_char3 1 b
      (fun m _ ↦ hasParity_extMap_jordanBlock_char3_all 1 m))
  have _ := Fts.hasLayerParity_prodMap 3 ⟨1, rfl⟩ (lTensor_shift_pow_prime 3 2 1 (by decide))
    (lTensor_shift_pow_prime 3 2 1 (by decide))
    (commute_tensor_jordanBlock 2 1) (commute_tensor_jordanBlock 2 1)
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_one (K := ZMod 3)))
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock (ZMod 3) 2) (isUnipotent_one (K := ZMod 3)))
    (((2 + 1 : ℕ) : ZMod 2)) 2
    (fun a _ ↦ Fts.hasLayerParity_tensor_one 3 2 a (hasParity_truncSym_jordanBlock_char3_all 2 a))
    (fun b _ ↦ Fts.hasLayerParity_tensor_one 3 2 b (hasParity_truncSym_jordanBlock_char3_all 2 b))
  have _ := hasLayerParity_expProd 3 ⟨1, rfl⟩ (((2 + 1 : ℕ) : ZMod 2)) 1
    (fun a _ ↦ Fts.one_add_sub_one_pow_prime 3 (lTensor_shift_pow_prime 3 2 1 (by decide)) a)
    (fun b _ ↦ Fts.one_add_sub_one_pow_prime 3 (lTensor_shift_pow_prime 3 2 1 (by decide)) b)
    (fun a ↦ Fts.commute_diff (commute_tensor_jordanBlock 2 1) a)
    (fun b ↦ Fts.commute_diff (commute_tensor_jordanBlock 2 1) b)
    (Fts.commute_diff (commute_prodMap (commute_tensor_jordanBlock 2 1)
      (commute_tensor_jordanBlock 2 1)) 1)
    (fun a _ ↦ Fts.isUnipotent_hom 3 (IsUnipotent.tensorMap (isUnipotent_jordanBlock (ZMod 3) 2)
      (isUnipotent_one (K := ZMod 3))) a)
    (fun b _ ↦ Fts.isUnipotent_hom 3 (IsUnipotent.tensorMap (isUnipotent_jordanBlock (ZMod 3) 2)
      (isUnipotent_one (K := ZMod 3))) b)
    (Fts.prodEquiv _ _ 1) (fun z ↦ (Fts.prodEquiv_diff _ _ 1 z).symm)
    (fun z ↦ (Fts.prodEquiv_naturality _ _ 1 z).symm)
    (fun a _ ↦ Fts.hasLayerParity_tensor_one 3 2 a (hasParity_truncSym_jordanBlock_char3_all 2 a))
    (fun b _ ↦ Fts.hasLayerParity_tensor_one 3 2 b (hasParity_truncSym_jordanBlock_char3_all 2 b))
  have _ := hasLayerParity_of_zero_equiv (Commute.zero_left (jordanBlock (ZMod 3) 1))
    (LinearEquiv.refl (ZMod 3) (Fin 1 → ZMod 3)) (xN := jordanBlock (ZMod 3) 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (p := 3) (ε := 1) (fun c _ hne ↦ by
      rw [blockCount_jordanBlock (ZMod 3) (by decide : 0 < 1)] at hne
      split_ifs at hne with hc
      · rw [hc, Nat.cast_one]
      · exact absurd rfl hne)
  have _ := blockCount_bottomLayerMap_of_retract hcomm1D2 hcomm1D2 LinearMap.id LinearMap.id rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) 1 1
  have _ := tensorMap_sub_one_pow_prime 3 (jordanBlock_sub_one_pow_eq_zero (K := ZMod 3)
    (by decide : 2 ≤ 3)) (jordanBlock_sub_one_pow_eq_zero (K := ZMod 3) (by decide : 2 ≤ 3))
  have _ := blockCount_inv_eq (LinearEquiv.refl (ZMod 3) (Fin 2 → ZMod 3)) 1
  have _ := blockCount_dual_inv_eq (LinearEquiv.refl (ZMod 3) (Fin 2 → ZMod 3)) 1
  have _ := eq_one_of_isUnipotent_of_finrank_le_one
    (isUnipotent_jordanBlock (ZMod 3) 1) (by rw [finrank_fin_fun])
  exact ⟨hD2_ne, hpi_ext, hA_ts, hB_ts, hL_ts0, hL_ts2, hsplit_ts⟩

end ExpAlgSplittingSanity

section TwoLayerSymmetrySanity

/-- **Two-layer symmetry, height-`∞` Legendre/divided-power collapse, universal `N = 1` `T^p(J_p)`
Lie foil, height `h ≥ 2` Hopf collapse, and graded `q`-binomial trace collapse witnesses** over
`𝔽_3`, `𝔽_5`, and `𝔽_7`. -/
theorem sanity_twoLayerSymmetry :
    SameModIp 3 (TensorProduct.map (jordanBlock (ZMod 3) 4) (jordanBlock (ZMod 3) 2))
      (jordanBlock (ZMod 3) 5) ∧
    SameModIp 3 (TensorProduct.map (jordanBlock (ZMod 3) 5) (jordanBlock (ZMod 3) 2))
      (jordanBlock (ZMod 3) 4) ∧
    SameModIp 3 (TensorProduct.map (jordanBlock (ZMod 3) 2) (jordanBlock (ZMod 3) 2))
      (jordanBlock (ZMod 3) 1) ∧
    (∃ (ε : Bool) (r0 : ℕ) (x : Fin 1 → ℕ),
      1 ≤ r0 ∧ r0 ≤ 1 ∧ Odd r0 ∧
      (∀ k : Fin 1, IsKpGenerator 3 (k.1 + 1) (x k) ∧ Odd (x k)) ∧
      (if ε then (1 : ZMod 2) else 0) = ((5 - 1 : ℕ) : ZMod 2) ∧
      SameModIp 3 (jordanBlock (ZMod 3) 5)
        (TensorProduct.map (jordanBlock (ZMod 3) (if ε then 2 else 1))
          (TensorProduct.map (jordanBlock (ZMod 3) r0) (tensorChainOp (ZMod 3) x)))) ∧
    padicValNat 3 ((3 * 4).factorial / (Nat.factorial 4) ^ 3) = (Nat.digits 3 4).sum ∧
    DividedPowerTrunc.dpBasis (ZMod 3) 10 ⟨2, by decide⟩ ^ 3 = 0 ∧
    (truncSymDeriv (K := ZMod 3) 3 3 (shift (ZMod 3) 3)) ^ 3 = 0 ∧
    (HasParity 3 (truncSymMap 3 3 (jordanBlock (ZMod 3) 3)) ((3 * (3 - 1) + 1 : ℕ) : ZMod 2) ∧
      1 ≤ blockCount (1 + truncSymDeriv 3 3 (shift (ZMod 3) 3)) 2 ∧
      ¬ HasParity 3 (1 + truncSymDeriv 3 3 (shift (ZMod 3) 3))
        ((3 * (3 - 1) + 1 : ℕ) : ZMod 2)) ∧
    (HasParity 5 (truncSymMap 5 5 (jordanBlock (ZMod 5) 5)) ((5 * (5 - 1) + 1 : ℕ) : ZMod 2) ∧
      1 ≤ blockCount (1 + truncSymDeriv 5 5 (shift (ZMod 5) 5)) 4 ∧
      ¬ HasParity 5 (1 + truncSymDeriv 5 5 (shift (ZMod 5) 5))
        ((5 * (5 - 1) + 1 : ℕ) : ZMod 2)) ∧
    (let F3 : MvPolynomial (Fin 2) (ZMod 3) :=
        MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 6
      let R := Polynomial (ZMod 3) ⧸ Ideal.span {(X : Polynomial (ZMod 3)) ^ 3}
      let x : R := Ideal.Quotient.mk _ X
      let y : R := Ideal.Quotient.mk _ (X ^ 2)
      MvPolynomial.aeval ![x, y] F3 = x + y) ∧
    qInt (2 : ZMod 7) 6 = 0 ∧
    gradedTraceLambdaPoly (2 : ZMod 7) 6 = (1 + X ^ 3) ^ 2 ∧
    gradedTraceLambdaPoly (3 : ZMod 7) 6 = (1 + C ((-1 : ZMod 7) ^ 3) * X ^ 3) ^ 2 := by
  have h1a := sameModIp_tensor_jordanBlock_mul_add_one (K := ZMod 3) 3 (i := 1) (a := 1) (r := 2)
    le_rfl le_rfl (by decide) (by decide) (by decide)
  have h1b := sameModIp_tensor_jordanBlock_mul_sub_one (K := ZMod 3) 3 (i := 1) (a := 2) (r := 2)
    le_rfl (by decide) (by decide) (by decide) (by decide)
  have _ := odd_of_isKpGenerator (p := 3) (i := 1) (x := 5) (by decide)
    (Or.inr ⟨1, le_rfl, by decide, Or.inl rfl⟩)
  have _ := ceo_eq54_step_factorization (K := ZMod 3) 3 (by decide) (i := 1) (d := 5)
    le_rfl (by decide) (by decide) (by decide)
  have h1c := (sVec_verPPlus_factorization_level1 (K := ZMod 3) 3 (by decide)).1
  have h1d := twoLayer_sVec_greenRing_factorization (K := ZMod 3) 3 (by decide) 2 (by decide) 5
    (by decide) (by decide) (by decide)
  have _ := twoLayer_sVec_greenRing_factorization (K := ZMod 5) 5 (by decide) 2 (by decide) 12
    (by decide) (by decide) (by decide)
  have _ := pow_factorial_dvd_mul_factorial 3 4
  have h2a := (padicValNat_prime_mul_factorial_div_pow 3 4).1
  have _ := DividedPowerTrunc.dpBasis_mul (K := ZMod 3) (q := 10) ⟨1, by decide⟩ ⟨2, by decide⟩
  have _ := DividedPowerTrunc.dpBasis_pow (K := ZMod 3) (q := 10) ⟨2, by decide⟩ 2
  have h2b := DividedPowerTrunc.dividedPower_basis_pow_prime_eq_zero (K := ZMod 3) 3 (q := 10)
    ⟨2, by decide⟩ (by decide)
  have _ := symDeriv_ι (shift (ZMod 3) 3) (Pi.single 0 1)
  have _ := truncAlgDeriv_ι (K := ZMod 3) 3 (shift (ZMod 3) 3) (Pi.single 0 1)
  have _ := truncAlgDeriv_mkₐ (K := ZMod 3) 3 (shift (ZMod 3) 3) 1
  have _ := truncAlgDeriv_mem_truncSym (K := ZMod 3) 3 (shift (ZMod 3) 3) (a := 3)
    (Submodule.zero_mem _)
  have _ := derivation_pow_mul (truncAlgDeriv (K := ZMod 3) 3 (shift (ZMod 3) 3)) 2 1 1
  have _ := truncAlgDeriv_pow_prime_eq_zero (K := ZMod 3) 3 (shift_pow_self (ZMod 3) 3)
  have h3a := truncSymDeriv_pow_prime_eq_zero (K := ZMod 3) 3 3 (shift_pow_self (ZMod 3) 3)
  have _ := shiftUp_single (K := ZMod 3) 3 ⟨0, by decide⟩
  have _ := mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow (K := ZMod 3) 3
  have _ := blockCount_pos_of_witness (K := ZMod 3) (N := shift (ZMod 3) 2) (k := 2) (by decide)
    (v := Pi.single 1 1) (by rw [shift_pow_self]; rfl) (by
      rintro ⟨u, hu⟩
      rw [shift_pow_self, LinearMap.zero_apply] at hu
      have h0 := congrFun hu 0
      simp [shift] at h0)
  have h3b := barrier_N1_truncSym_prime_height1_vs_lie (K := ZMod 3) 3 (by decide)
  have h3c := barrier_N1_truncSym_prime_height1_vs_lie (K := ZMod 5) 5 (by decide)
  let F3 : MvPolynomial (Fin 2) (ZMod 3) :=
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 6
  have hF3 : ∀ m ∈ (F3 - (MvPolynomial.X 0 + MvPolynomial.X 1)).support, 3 ^ 2 ≤ m 0 + m 1 := by
    intro m hm
    have hdiff : F3 - (MvPolynomial.X 0 + MvPolynomial.X 1) =
        MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 6) (1 : ZMod 3) := by
      dsimp [F3]
      rw [add_sub_cancel_left, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hdiff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with hEq
    · rw [← hEq]; simp
    · exact absurd rfl hm
  let I3 := Ideal.span {(X : Polynomial (ZMod 3)) ^ 3}
  let x3 : Polynomial (ZMod 3) ⧸ I3 := Ideal.Quotient.mk I3 X
  let y3 : Polynomial (ZMod 3) ⧸ I3 := Ideal.Quotient.mk I3 (X ^ 2)
  have hx3 : x3 ^ 3 = 0 := by
    change (Ideal.Quotient.mk I3 X) ^ 3 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hy3 : y3 ^ 3 = 0 := by
    change (Ideal.Quotient.mk I3 (X ^ 2)) ^ 3 = 0
    rw [← map_pow, ← pow_mul, show 2 * 3 = 3 + 3 by decide, pow_add, map_mul,
      show Ideal.Quotient.mk I3 (X ^ 3) = 0 from
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl),
      zero_mul]
  have _ := pow_mul_pow_eq_zero_of_add_ge hx3 hy3 (i := 3) (j := 6) (by decide)
  have h4 := (barrier_N1_height_ge_two_collapse (K := ZMod 3) 3 (by decide) F3 hF3).1 hx3 hy3
  have h5a := qInt_eq_zero_of_dvd (L := ZMod 7) (p := 3) (c := 6) (s := 2)
    (by decide) (by decide) (by decide) (by decide)
  have _ := gradedTraceLambdaPoly_eq_prod (2 : ZMod 7) 6
  have h5b := gradedTraceLambdaPoly_mul_prime_of_pow_eq_one (L := ZMod 7) 3 (by decide) 2 (s := 2)
    (by decide) (by decide)
  have h5c := gradedTraceLambdaPoly_mul_prime_of_pow_eq_neg_one (L := ZMod 7) 3 (by decide) 2
    (s := 3) (by decide) (by decide)
  exact ⟨h1a, h1b, h1c, h1d, h2a, h2b, h3a, ⟨h3b.1, h3b.2.1, h3b.2.2⟩, ⟨h3c.1, h3c.2.1, h3c.2.2⟩,
    h4, h5a, h5b, h5c⟩

end TwoLayerSymmetrySanity

end OddPJordan.Sanity
