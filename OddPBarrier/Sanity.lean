module

public import OddPBarrier.Statements
public import Mathlib.Algebra.Field.ZMod

set_option linter.style.header false

/-!
# Non-Vacuity and Sanity Checks for `OddPBarrier`

Concrete instantiations over `ZMod 3`, `ZMod 5`, `ℚ`, and `Multiplicative (ZMod 3)` demonstrating
that the hypotheses of every formalized barrier theorem in `OddPBarrier.Statements` are jointly
satisfiable and non-vacuous.
-/

@[expose] public section

namespace OddPBarrier.Sanity

open Module SpinJordan TauCeti
open scoped MonoidAlgebra TensorProduct

/-- `ZMod 3` and `ZMod 5` have prime characteristic `3` and `5`. -/
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **B5 witness**: `dim Λ^ev(𝔽_3^4) = dim Λ^odd(𝔽_3^4)`. -/
theorem sanity_B5 :
    finrank (ZMod 3) (ExtEven (ZMod 3) (Fin 4 → ZMod 3)) =
      finrank (ZMod 3) (ExtOdd (ZMod 3) (Fin 4 → ZMod 3)) :=
  finrank_extEven_eq_extOdd (K := ZMod 3) (M := Fin 4 → ZMod 3) (by rw [finrank_fin_fun]; omega)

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
has `sdim 3 = 1`, and `barrier_BK` rules out any exact-sequence-additive `sdim`-compatible
invariant over both `𝔽_3` and `𝔽_5`. -/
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

/-- **Gauss circularity and Frobenius-twist witnesses**: concrete instantiation of
`gauss_prop31_a`, `gauss_prop31_c`, `gauss_prop31_d`, and `gauss_cor32_circularity` at
`(p, q', N, g) = (3, 3, 2, 1)` on `Z = {1, 1, -1} ⊂ ℚ`, plus `frobTwist_jordanBlock_matrix`
over `𝔽_3` at `d = 6`. -/
theorem sanity_gauss_and_frob :
    let Z : Multiset ℚ := {1, 1, -1}
    rootPhi (3 * 3) Z = rootE0 3 Z + rootDN (3 * 3) 3 Z ∧
    (Z.map fun z ↦ cyclotomicTrace 3 (z ^ 3)).sum =
      (((3 : ℤ) * rootE0 3 Z - rootPhi (3 * 3) Z : ℤ) : ℚ) ∧
    ((3 : ℤ) ^ 2 ∣ ((1 : ℤ) * 1 - 1)) ∧
    (((1 : ℚ) / (1 : ℚ) = (1 : ℚ)) ↔ (0 : ℤ) = 0) ∧
    frobTwistMatrix 3
        (LinearMap.toMatrix (Pi.basisFun (ZMod 3) (Fin 6)) (Pi.basisFun (ZMod 3) (Fin 6))
          (jordanBlock (ZMod 3) 6)) =
      LinearMap.toMatrix (Pi.basisFun (ZMod 3) (Fin 6)) (Pi.basisFun (ZMod 3) (Fin 6))
        (jordanBlock (ZMod 3) 6) := by
  let Z : Multiset ℚ := {1, 1, -1}
  have hZ : ∀ z ∈ Z, z ^ (2 * (3 * 3)) = 1 := by
    intro z hz
    simp only [Z, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num
  have ha := gauss_prop31_a (K := ℚ) (p := 3) (q' := 3) (by decide) Z hZ
  have hc := gauss_prop31_c (K := ℚ) (p := 3) (q' := 3) (by decide) Z hZ
  have hd := gauss_prop31_d (p := 3) (N := 2) (g := 1) (by decide) (by decide)
    (Φ := 1) (e₀ := 1) (D_N := 0) (S_prev := 1) (by norm_num) (by norm_num)
  have hcor := gauss_cor32_circularity (p := 3) (N := 2) (g := 1) Nat.prime_three one_pos
    (by decide) (Φ := 1) (e₀ := 1) (D_N := 0) (S_prev := 1) (by norm_num) (by norm_num)
  exact ⟨ha.1, hc, hd.2 (by simp), hcor.2.1, frobTwist_jordanBlock_matrix (K := ZMod 3) 3 6⟩

/-- **`(SPLIT)` counterexample witnesses**: over `𝔽_3` and `𝔽_5`, `x = 1 + splitRho K p` on
`T(p) = Sym^(p - 1)(K^2) ⊗ K^2` has `sdim p x = 4 ≠ 0 = sdim p 1`. -/
theorem sanity_SPLIT :
    sdim 3 (1 + splitRho (ZMod 3) 3) = 4 ∧
    sdim 5 (1 + splitRho (ZMod 5) 5) = 4 :=
  ⟨(barrier_SPLIT_counterexample (K := ZMod 3) 3 (by decide)).2.2.2.2.2.2.2.1,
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

/-- **B-A (Lie filter) and Gysin offset witnesses**: concrete instantiations of
`graded_block_offset_parity`, `gysin_offset_arithmetic`, and `barrier_BA_lie_fails_char3`
over `𝔽_3`. -/
theorem sanity_BA_and_gysin :
    gradedOffset 0 7 3 6 ≡ 7 - (3 * (6 - 1) + 1) [ZMOD 2] ∧
    ¬ ((5 : ℤ) ∣ (5 - 12 : ℤ)) ∧
    ¬ HasParity 3 (1 + derivationExt 3 (shift (ZMod 3) 6)) 0 ∧
    ∃ c, blockCount (extMap 3 (jordanBlock (ZMod 3) 6)) c ≠
      blockCount (1 + derivationExt 3 (shift (ZMod 3) 6)) c := by
  have hgr := graded_block_offset_parity 0 7 3 6
  have hgy := gysin_offset_arithmetic 0 5 5 12
  have hba := barrier_BA_lie_fails_char3 (K := ZMod 3)
  exact ⟨hgr.1, hgy.2.2.1, hba.2.2.2.1, hba.2.2.2.2.2⟩

end OddPBarrier.Sanity
