/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.CartierLayer
import Core.GreenRingCongr
import Core.TensorIndBridge
import Theory.WittBorel.NormalForm

/-!
# Full Theorem 2 mod `I_p` for `tenOp p (J_2) - 1` and `⋀^p(J_{2p}) - 1`

* `Theory.WittBorel.blockCount_piTensorProduct_one_add_sub_one_peel`: peels one factor `e none`
  off `PiTensorProduct.map (fun i => 1 + D i) - 1` along any `e : Option α ≃ ι`.
* `Theory.WittBorel.piTensorProduct_unip_two_structure`: characteristic-free top block, nilpotency
  bound, and parity of `J_2^{⊗ ι} - 1` over arbitrary `[Field K]` and `[Fintype ι]` whenever
  `IsUnit ((Fintype.card ι).factorial : K)`.
* `Theory.WittBorel.blockCount_piTensorProduct_unip_two_prime`: exact `p`-block multiplicity
  `blockCount (J_2^{⊗ ι} - 1) p = 2` for every prime `p ≥ 2` (including `p = 2`) and any
  `[Fintype ι]` with `Fintype.card ι = p`.
* `Theory.WittBorel.sameModIp_tenOp_unip_two` and
  `Theory.WittBorel.sameModIp_exterior_unip_two_mul_prime`: full Theorem 2 mod `I_p` for every odd
  prime `p ≠ 2`.
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Theory.WittBorel

section Field

variable {K : Type*} [Field K]

/-- Peeling one factor `e none` off a tensor product of unipotent endomorphisms `1 + D i`
expands its Jordan block counts into a weighted sum of `lieTensor (shift K b) (D (e none))`. -/
theorem blockCount_piTensorProduct_one_add_sub_one_peel {α ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (e : Option α ≃ ι) [Module.Finite K (⨂[K] a : α, V (e (some a)))]
    [Module.Finite K (V (e none))] (D : ∀ i, Module.End K (V i)) {n : ℕ}
    (hA : (PiTensorProduct.map (fun a : α => 1 + D (e (some a))) - 1) ^ n = 0)
    (hD : IsUnit (1 + D (e none))) (c : ℕ) :
    blockCount (PiTensorProduct.map (fun i => 1 + D i) - 1) c =
      ∑ b ∈ Finset.Icc 1 n,
        blockCount (PiTensorProduct.map (fun a : α => 1 + D (e (some a))) - 1) b *
          blockCount (lieTensor (JordanBlock.shift K b) (D (e none))) c := by
  rw [blockCount_eq_of_equiv (PiTensorProduct.peelEquiv K V e)
      (PiTensorProduct.peelEquiv_intertwine_one_add_sub_one e D) c,
    ← blockCount_lieTensor_eq_groupTensor ⟨n, hA⟩ hD c,
    blockCount_lieTensor_eq_sum hA _ c]

/-- Characteristic-free top block, nilpotency bound, and parity of `J_2^{⊗ ι} - 1`
over an arbitrary `[Field K]` and arbitrary `[Fintype ι]` whenever
`IsUnit ((Fintype.card ι).factorial : K)`. -/
theorem piTensorProduct_unip_two_structure {ι : Type*} [Fintype ι]
    (hfac : IsUnit ((Fintype.card ι).factorial : K)) :
    let T : Module.End K (⨂[K] (_ : ι), (Fin 2 → K)) :=
      PiTensorProduct.map (fun _ : ι => JordanBlock.unip K 2) - 1
    T ^ (Fintype.card ι + 1) = 0 ∧
      blockCount T (Fintype.card ι + 1) = 1 ∧
      ∀ c, blockCount T c ≠ 0 → c % 2 = (Fintype.card ι + 1) % 2 := by
  generalize hn : Fintype.card ι = n
  rw [hn] at hfac
  induction n generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have hT0 : (PiTensorProduct.map (fun _ : ι => JordanBlock.unip K 2) - 1 :
        Module.End K (⨂[K] (_ : ι), (Fin 2 → K))) = 0 :=
      sub_eq_zero.mpr (PiTensorProduct.ext <| MultilinearMap.ext fun x =>
        (PiTensorProduct.map_tprod _ x).trans
          (congrArg _ (funext fun i => IsEmpty.elim ‹IsEmpty ι› i)))
    refine ⟨by rw [hT0, pow_one], ?_, fun c hc => ?_⟩
    · rw [hT0, blockCount, ite_eq_right (by omega),
        (BottomLayer.zeroZeroEquiv (R := K)).finrank_eq,
        (PiTensorProduct.isEmptyEquiv (R := K) (s := fun _ : ι => Fin 2 → K) ι).finrank_eq,
        Module.finrank_self]
    · rw [hT0] at hc
      rcases c with _ | _ | c
      · simp [blockCount] at hc
      · rfl
      · have := BottomLayer.subsingleton_zero (R := K)
          (M := ⨂[K] (_ : ι), (Fin 2 → K)) (k := c + 1) (Nat.succ_pos c)
        simp [blockCount, Module.finrank_zero_of_subsingleton] at hc
  | succ n ih =>
    classical
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    let eOpt := PiTensorProduct.optionSubtypeEquiv i₀
    have hcard_sub : Fintype.card { i : ι // i ≠ i₀ } = n := by simp [hn]
    have hfac_n : IsUnit (n.factorial : K) :=
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (Nat.le_succ n))) hfac
    obtain ⟨hApow, hAtop, hApar⟩ := ih hfac_n hcard_sub
    let A : Module.End K (⨂[K] (_ : { i : ι // i ≠ i₀ }), (Fin 2 → K)) :=
      PiTensorProduct.map (fun _ => JordanBlock.unip K 2) - 1
    let e := PiTensorProduct.peelEquiv K (fun _ : ι => Fin 2 → K) eOpt
    have hconj : e.toLinearMap ∘ₗ (PiTensorProduct.map (fun _ : ι => JordanBlock.unip K 2) - 1) =
        groupTensor A (JordanBlock.shift K 2) ∘ₗ e.toLinearMap :=
      PiTensorProduct.peelEquiv_intertwine_one_add_sub_one eOpt fun _ => JordanBlock.shift K 2
    have hunit2 : IsUnit (1 + JordanBlock.shift K 2) :=
      IsNilpotent.isUnit_one_add ⟨2, JordanBlock.shift_pow_self K 2⟩
    have hlie_pow : lieTensor A (JordanBlock.shift K 2) ^ (n + 2) = 0 := by
      rw [lieTensor_pow]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkle : k ≤ n + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkn : n + 1 ≤ k
      · rw [pow_eq_zero_of_le hkn hApow, TensorProduct.map_zero_left, smul_zero]
      · rw [pow_eq_zero_of_le (show 2 ≤ n + 2 - k by omega) (JordanBlock.shift_pow_self K 2),
          TensorProduct.map_zero_right, smul_zero]
    have hTpow : (PiTensorProduct.map (fun _ : ι => JordanBlock.unip K 2) - 1) ^ (n + 2) = 0 := by
      obtain ⟨eL, heL⟩ := exists_equiv_groupTensor_lieTensor ⟨n + 1, hApow⟩ hunit2
      exact pow_eq_zero_of_equiv (e.trans eL).symm
        (symm_comp_eq_comp_symm (trans_intertwine hconj heL)) hlie_pow
    have hbc : ∀ c, blockCount (PiTensorProduct.map (fun _ : ι => JordanBlock.unip K 2) - 1) c =
        ∑ b ∈ Finset.Icc 1 (n + 1), blockCount A b *
          (blockCount (JordanBlock.shift K (b + 1)) c +
            blockCount (JordanBlock.shift K (b - 1)) c) := fun c => by
      change blockCount (PiTensorProduct.map (fun _ : ι => 1 + JordanBlock.shift K 2) - 1) c = _
      rw [blockCount_piTensorProduct_one_add_sub_one_peel eOpt
        (fun _ => JordanBlock.shift K 2) hApow hunit2 c]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := Finset.mem_Icc.mp hb
      have hu : IsUnit (b : K) :=
        isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hb'.1 hb'.2)) hfac
      rw [blockCount_lieTensor_comm, blockCount_lieTensor_shift_two hb'.1 hu c]
      rfl
    refine ⟨hTpow, ?_, fun c hc => ?_⟩
    · rw [hbc (n + 2), Finset.sum_eq_single (n + 1)]
      · rw [hAtop, one_mul, blockCount_shift, blockCount_shift]
        simp
      · intro b hb hne
        have hb' := Finset.mem_Icc.mp hb
        rw [blockCount_shift, blockCount_shift, ite_eq_right (by omega), ite_eq_right (by omega),
          add_zero, mul_zero]
      · exact fun hnot => absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
    · rw [hbc c] at hc
      obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have hb' := Finset.mem_Icc.mp hb
      obtain ⟨hAb, hsh⟩ := mul_ne_zero_iff.mp hne
      have hpar_b := hApar b hAb
      rw [blockCount_shift, blockCount_shift] at hsh
      split_ifs at hsh <;> omega

section PrimeChar

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Exact `p`-block multiplicity of `J_2^{⊗ ι} - 1` for every prime `p` (including `p = 2`)
and any `[Fintype ι]` with `Fintype.card ι = p`. -/
theorem blockCount_piTensorProduct_unip_two_prime {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = p) :
    blockCount (PiTensorProduct.map (fun _ : ι => JordanBlock.unip K 2) - 1) p = 2 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ hp.pos)
  have hcard_sub : Fintype.card { i : ι // i ≠ i₀ } = p - 1 := by simp [hcard]
  obtain ⟨hApow, hAtop, hApar⟩ := piTensorProduct_unip_two_structure (K := K)
    (ι := { i : ι // i ≠ i₀ })
    (Ring.isUnit_factorial_of_lt (hcard_sub.symm ▸ Nat.sub_lt hp.pos Nat.one_pos))
  rw [hcard_sub, Nat.sub_add_cancel hp.one_le] at hApow hAtop hApar
  change blockCount (PiTensorProduct.map (fun _ : ι => 1 + JordanBlock.shift K 2) - 1) p = 2
  rw [blockCount_piTensorProduct_one_add_sub_one_peel (PiTensorProduct.optionSubtypeEquiv i₀)
      (fun _ => JordanBlock.shift K 2) hApow
      (IsNilpotent.isUnit_one_add ⟨2, JordanBlock.shift_pow_self K 2⟩) p,
    Finset.sum_eq_single p]
  · change blockCount (PiTensorProduct.map (fun _ => JordanBlock.unip K 2) - 1) p * _ = 2
    rw [hAtop, one_mul]
    have hfree : IsFreeNilpotent (lieTensor (JordanBlock.shift K p) (JordanBlock.shift K 2)) p :=
      isFreeNilpotent_lieTensor_shift_left
        (pow_eq_zero_of_le hp.two_le (JordanBlock.shift_pow_self K 2))
        hp.one_le fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)
    have hmul := mul_blockCount_eq_finrank_of_isFreeNilpotent hp.one_le hfree
    rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  · intro b hb hne
    have hb' := Finset.mem_Icc.mp hb
    by_cases hbm : b = p - 1
    · change blockCount (PiTensorProduct.map (fun _ => JordanBlock.unip K 2) - 1) b * _ = 0
      have hA0 : blockCount (PiTensorProduct.map
          (fun _ : { i : ι // i ≠ i₀ } => JordanBlock.unip K 2) - 1) b = 0 := by
        by_contra hAb
        have := hApar b hAb
        omega
      rw [hA0, zero_mul]
    · have hu : IsUnit (b : K) :=
        Ring.isUnit_natCast_of_not_dvd (Nat.not_dvd_of_pos_of_lt hb'.1 (by omega))
      rw [blockCount_lieTensor_comm, blockCount_lieTensor_shift_two hb'.1 hu p,
        blockCount_shift, blockCount_shift, ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero, mul_zero]
  · exact fun hnot => absurd (Finset.mem_Icc.mpr ⟨hp.one_le, le_rfl⟩) hnot

/-- **Full Theorem 2 (Tensor Induction):** for every odd prime `p ≠ 2`,
`tenOp p (JordanBlock.unip K 2) - 1 ≡ JordanBlock.shift K (p ^ 2 - p + 2) (mod I_p)`. -/
theorem sameModIp_tenOp_unip_two (hp2 : p ≠ 2) :
    SameModIp p
      (tenOp p (JordanBlock.unip K 2) - 1)
      (JordanBlock.shift K (p ^ 2 - p + 2)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  have hch : ∀ k, 0 < k → k < p → (p.choose k : K) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0
  let N := tenOp p (JordanBlock.unip K 2) - 1
  have hNp : N ^ p = PiTensorProduct.map (fun _ : Fin p => JordanBlock.unip K 2) - 1 :=
    tenOp_sub_one_pow_self hp.one_le hch _
  have hNp_pow : (N ^ p) ^ p = 0 := by
    rw [← pow_mul]
    exact tenOp_sub_one_pow_mul_eq_zero hp.one_le hch hp.one_le hch
      (by simpa [JordanBlock.unip] using
        pow_eq_zero_of_le hp.two_le (JordanBlock.shift_pow_self K 2))
  have hNp_par : HasParity p (N ^ p) 0 := by
    have hpar := (Core.hasParity_piTensorProduct_one_add_sub_one (K := K) (p := p) (ι := Fin p)
      (V := fun _ => Fin 2 → K) (D := fun _ => JordanBlock.shift K 2) (δ := fun _ => 2)
      (fun _ => ⟨2, JordanBlock.shift_pow_self K 2⟩) (fun _ => HasParity.shift fun _ => rfl)).2
    have hmod : ((∑ _ : Fin p, (2 + 1)) + 1) % 2 = 0 % 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    exact hNp ▸ hpar.congr_mod hmod
  have hNp_p : blockCount (N ^ p) p = 2 :=
    hNp ▸ blockCount_piTensorProduct_unip_two_prime (K := K) (ι := Fin p) (Fintype.card_fin p)
  have hp2sub : p ^ 2 - p = p * (p - 1) := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
  have hN_top : blockCount N (p ^ 2 - p + 2) = 1 := by
    have hndvd : ¬ p ∣ (p ^ 2 - p + 2) := fun hd => by
      rw [hp2sub, Nat.dvd_add_right (dvd_mul_right p (p - 1))] at hd
      exact Nat.not_dvd_of_pos_of_lt (by omega) hp3 hd
    have hsame := SameModIp.exteriorPower_primePow_unip (R := K) (r := 1) (e := 2) hp hp0
      (p ^ 2 - p + 2) hndvd
    rw [pow_one, mul_comm p 2] at hsame
    exact hsame.symm.trans (blockCount_exterior_unip_two_mul_prime_top (R := K) (p := p)).1
  have hfin : Module.rank K (⨂[K] (_ : Fin p), (Fin 2 → K)) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 K _
  have hvan : ∀ {s r}, 1 ≤ s → 1 ≤ r → r < p → blockCount (N ^ p) s = 0 →
      blockCount N (p * (s - 1) + r) = 0 ∧ blockCount N (p * s + r) = 0 :=
    fun {s r} hs hr1 hrp h0 => by
    have hpow := blockCount_pow N hp.one_le hs hfin
    have hlo := Finset.single_le_sum
      (f := fun r' => r' * blockCount N (p * (s - 1) + r'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨hr1, hrp⟩)
    have hhi := Finset.single_le_sum
      (f := fun r' => (p - r') * blockCount N (p * s + r'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨hr1, hrp⟩)
    exact ⟨(Nat.mul_eq_zero.mp (by omega : r * blockCount N (p * (s - 1) + r) = 0)).resolve_left
        (by omega),
      (Nat.mul_eq_zero.mp (by omega : (p - r) * blockCount N (p * s + r) = 0)).resolve_left
        (by omega)⟩
  have hNp_odd : ∀ {s}, 0 < s → s < p → s % 2 = 1 → blockCount (N ^ p) s = 0 :=
    fun {s} hs1 hsp hs_odd => by
    by_contra hne
    have := hNp_par s hs1 (Nat.not_dvd_of_pos_of_lt hs1 hsp) hne
    omega
  intro c hc
  obtain ⟨q, r, hc_eq, hrp⟩ : ∃ q r, p * q + r = c ∧ r < p :=
    ⟨c / p, c % p, Nat.div_add_mod c p, Nat.mod_lt c hp.pos⟩
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 =>
    hc (by rw [← hc_eq, h0, add_zero]; exact dvd_mul_right p q)
  rw [blockCount_shift]
  rcases lt_trichotomy q (p - 1) with hq_lt | hq_eq | hq_gt
  · have hc_ne : c ≠ p ^ 2 - p + 2 := by
      have : p * q + p ≤ p * (p - 1) := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left p (by omega)
      omega
    rw [ite_eq_right fun h => hc_ne h.2, ← hc_eq]
    by_cases hq2 : q % 2 = 0
    · exact (hvan (s := q + 1) (by omega) hr1 hrp (hNp_odd (by omega) (by omega) (by omega))).1
    · exact (hvan (s := q) (by omega) hr1 hrp (hNp_odd (by omega) (by omega) (by omega))).2
  · by_cases hr2 : r = 2
    · have hc_top : c = p ^ 2 - p + 2 := by rw [← hc_eq, hq_eq, hr2, hp2sub]
      rw [hc_top, hN_top, ite_eq_left ⟨by omega, rfl⟩]
    · have hc_ne : c ≠ p ^ 2 - p + 2 := by rw [← hc_eq, hq_eq, hp2sub]; omega
      rw [ite_eq_right fun h => hc_ne h.2, ← hc_eq, hq_eq]
      have hpow := blockCount_pow N hp.one_le hp.one_le hfin
      rw [hNp_p] at hpow
      have hsum_le : ∑ r' ∈ Finset.Ico 1 p, r' * blockCount N (p * (p - 1) + r') ≤ 2 := by omega
      have hN_top' : blockCount N (p * (p - 1) + 2) = 1 := hp2sub ▸ hN_top
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨by omega, hp3⟩ : 2 ∈ Finset.Ico 1 p),
        hN_top', mul_one] at hsum_le
      have hle := Finset.single_le_sum
        (f := fun r' => r' * blockCount N (p * (p - 1) + r'))
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hr2, Finset.mem_Ico.mpr ⟨hr1, hrp⟩⟩)
      exact (Nat.mul_eq_zero.mp (by omega : r * blockCount N (p * (p - 1) + r) = 0)).resolve_left
        (by omega)
  · have hc_ne : c ≠ p ^ 2 - p + 2 := by
      have : p * (p - 1) + p ≤ p * q := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
        exact Nat.mul_le_mul_left p (by omega)
      omega
    rw [ite_eq_right fun h => hc_ne h.2, ← hc_eq]
    exact (hvan (s := q + 1) (by omega) hr1 hrp
      (blockCount_eq_zero_of_pow_eq_zero hNp_pow (by omega))).1

/-- **Full Theorem 2 (Exterior Power):** for every odd prime `p ≠ 2`,
`⋀^p(J_{2p}) - 1 ≡ J_{p^2 - p + 2} (mod I_p)`. -/
theorem sameModIp_exterior_unip_two_mul_prime (hp2 : p ≠ 2) :
    SameModIp p
      (exteriorPower.map p (JordanBlock.unip K (2 * p)) - 1)
      (JordanBlock.shift K (p ^ 2 - p + 2)) := by
  have h := SameModIp.exteriorPower_primePow_unip (R := K) (r := 1) (e := 2)
    Fact.out (CharP.cast_eq_zero K p)
  rw [pow_one, mul_comm p 2] at h
  exact h.trans (sameModIp_tenOp_unip_two hp2)

end PrimeChar

end Field

end Theory.WittBorel
