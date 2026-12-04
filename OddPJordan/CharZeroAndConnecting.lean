module

public import OddPJordan.ExtContraction
public import OddPJordan.LayerFunctors
public import OddPJordan.LucasClosureAndJ1Algebra

set_option linter.style.header false

/-!
# Characteristic-`0` Half-Spin Separation, Connecting Map, and Exponential Action

Formalizes the verified results from:
1. `results/half-spin-oddp-solve.md` §3 (`f21407e`):
   * **Theorem 3.1** (`solve_thm31_charZero_block_parity`, `solve_thm31_charZero_half_spin_sep`):
     over any field of characteristic `0`, every Jordan block of `Λ^r(L)` for very even unipotent
     `L = ⊕ J_{d_i}` has size `≡ r + 1 (mod 2)`, hence `n_1(Λ^odd L) = 0`, `n_1(Λ^ev L) ≥ 2`, and
     `Λ^ev(L) ≇ Λ^odd(L)`.
2. `results/half-spin-oddp-n1-contra.md` §8.1 (`632c10a`) and
   `results/half-spin-oddp-n1-extend-r2.md` §3.2 (`6347a20`):
   * **Prop 8.1** (`n1_contra_prop81_connecting_map`): connecting-map criterion for lifting
     invariants from `Λ(J_{d-1})` to `Λ(J_d)`.
   * **Lemma 3.2** (`n1_extend_r2_lemma32_exp_action`): for `V = J_{s+b}` (`s = p^k`, `1 ≤ b < p`,
     `b ≤ s`), `Λ^r(u^s) = exp(𝓔_r)` and `F_c(Λ^r V)` agrees with the `c`-th layer of `𝓔_r`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section CharZeroHalfSpin

variable {K : Type*} [Field K] [CharZero K]

/-- Truncated exponential operator `∑_{j < D} (j!)⁻¹ • N^j`. -/
private noncomputable def expOp {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (N : Module.End L V) (D : ℕ) : Module.End L V :=
  ∑ j ∈ Finset.range D, ((j.factorial : L)⁻¹) • N ^ j

/-- Helper: `(m!)⁻¹ (derivationExt r N)^m` expands over multi-indices summing to `m`. -/
private lemma derivationExt_pow_div_fact {V : Type*} [AddCommGroup V] [Module K V]
    (r : ℕ) (N : Module.End K V) :
    ∀ (m : ℕ) (v : Fin r → V),
      ((m.factorial : K)⁻¹) • ((derivationExt r N) ^ m) (exteriorPower.ιMulti K r v) =
        ∑ a ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (m + 1)).filter
            (fun a ↦ ∑ i : Fin r, a i = m),
          (∏ i : Fin r, ((a i).factorial : K)⁻¹) •
            exteriorPower.ιMulti K r (fun i ↦ (N ^ a i) (v i)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro v
    have h0 : (Fintype.piFinset fun _ : Fin r ↦ Finset.range 1).filter
        (fun a ↦ ∑ i : Fin r, a i = 0) = {fun _ ↦ 0} := by
      ext a
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _⟩; funext i; have := h1 i; omega
      · rintro rfl; exact ⟨fun _ ↦ by simp, by simp⟩
    rw [h0, Finset.sum_singleton]
    simp
  | succ m ih =>
    intro v
    have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac : (((m + 1).factorial : K)⁻¹) = ((m + 1 : ℕ) : K)⁻¹ * (m.factorial : K)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    rw [hfac, mul_smul, pow_succ', Module.End.mul_apply, ← map_smul, ih v, map_sum]
    have hterm : ∀ a ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (m + 1)).filter
        (fun a ↦ ∑ i : Fin r, a i = m),
        derivationExt r N ((∏ i : Fin r, ((a i).factorial : K)⁻¹) •
          exteriorPower.ιMulti K r (fun i ↦ (N ^ a i) (v i))) =
        ∑ j : Fin r, (∏ i : Fin r, ((a i).factorial : K)⁻¹) •
          exteriorPower.ιMulti K r (fun i ↦ (N ^ Function.update a j (a j + 1) i) (v i)) := by
      intro a _
      rw [map_smul, derivationExt_ιMulti, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2; funext i
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, pow_succ', Module.End.mul_apply]
      · simp [Function.update_of_ne hij]
    rw [Finset.sum_congr rfl hterm]
    let Sm := (Fintype.piFinset fun _ : Fin r ↦ Finset.range (m + 1)).filter
      (fun a ↦ ∑ i : Fin r, a i = m)
    let Sm1 := (Fintype.piFinset fun _ : Fin r ↦ Finset.range (m + 2)).filter
      (fun b ↦ ∑ i : Fin r, b i = m + 1)
    have hfib : ∑ a ∈ Sm, ∑ j : Fin r, (∏ i : Fin r, ((a i).factorial : K)⁻¹) •
          exteriorPower.ιMulti K r (fun i ↦ (N ^ Function.update a j (a j + 1) i) (v i)) =
        ∑ b ∈ Sm1, ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ 0 < b j),
          (((b j : ℕ) : K) * ∏ i : Fin r, ((b i).factorial : K)⁻¹) •
            exteriorPower.ιMulti K r (fun i ↦ (N ^ b i) (v i)) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨Function.update p.1 p.2 (p.1 p.2 + 1), p.2⟩)
        ?_ ?_ ?_ ?_
      · rintro ⟨a, j⟩ hp
        rw [Finset.mem_sigma] at hp ⊢
        have ha : a ∈ Sm := hp.1
        have ha_sum : ∑ i : Fin r, a i = m := (Finset.mem_filter.mp ha).2
        have ha_lt : ∀ i : Fin r, a i < m + 1 := fun i ↦
          Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) i)
        refine ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_range.mpr ?_, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · by_cases hij : i = j
          · subst hij; simp only [Function.update_self]; have := ha_lt i; omega
          · simp only [Function.update_of_ne hij]; have := ha_lt i; omega
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have ha_split := Finset.add_sum_erase (s := Finset.univ) (f := a) (Finset.mem_univ j)
          simp only [Function.update_self]
          have hrest : ∑ i ∈ Finset.univ.erase j, Function.update a j (a j + 1) i =
              ∑ i ∈ Finset.univ.erase j, a i :=
            Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [hrest]; omega
        · simp
      · rintro ⟨a₁, j₁⟩ _ ⟨a₂, j₂⟩ _ heq
        have hj : j₁ = j₂ := congrArg Sigma.snd heq
        subst hj
        have hu : Function.update a₁ j₁ (a₁ j₁ + 1) = Function.update a₂ j₁ (a₂ j₁ + 1) :=
          congrArg Sigma.fst heq
        have ha : a₁ = a₂ := by
          funext i
          have hi := congrFun hu i
          by_cases hij : i = j₁
          · subst hij
            simp only [Function.update_self, Nat.add_right_cancel_iff] at hi
            exact hi
          · simpa [Function.update_of_ne hij] using hi
        subst ha; rfl
      · rintro ⟨b, j⟩ hp
        rw [Finset.mem_sigma] at hp
        have hb_sum : ∑ i : Fin r, b i = m + 1 := (Finset.mem_filter.mp hp.1).2
        have hbj : 0 < b j := (Finset.mem_filter.mp hp.2).2
        let a := Function.update b j (b j - 1)
        have ha_sum : ∑ i : Fin r, a i = m := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hb_split := Finset.add_sum_erase (s := Finset.univ) (f := b) (Finset.mem_univ j)
          rw [hb_sum] at hb_split
          have haj : a j = b j - 1 := Function.update_self j (b j - 1) b
          have hrest : ∑ i ∈ Finset.univ.erase j, a i =
              ∑ i ∈ Finset.univ.erase j, b i :=
            Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [haj, hrest]; omega
        refine ⟨⟨a, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          fun i ↦ Finset.mem_range.mpr ?_, ha_sum⟩, Finset.mem_univ j⟩, ?_⟩
        · dsimp only
          have hle : a i ≤ ∑ t : Fin r, a t :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [ha_sum] at hle; omega
        · ext1
          · funext i
            by_cases hij : i = j
            · subst hij; simp only [a, Function.update_self]; omega
            · simp [a, Function.update_of_ne hij]
          · rfl
      · rintro ⟨a, j⟩ _
        dsimp only
        congr 1
        set b := Function.update a j (a j + 1)
        have hbj : b j = a j + 1 := Function.update_self j _ a
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ((a i).factorial : K)⁻¹)
              (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ ((b i).factorial : K)⁻¹)
            (Finset.mem_univ j)]
        have hrest : ∏ i ∈ Finset.univ.erase j, ((a i).factorial : K)⁻¹ =
            ∏ i ∈ Finset.univ.erase j, ((b i).factorial : K)⁻¹ :=
          Finset.prod_congr rfl fun i hi ↦ by
            simp [b, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hne_aj : ((a j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (a j))
        rw [hrest, ← mul_assoc, hbj, Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ hne_aj, one_mul]
    change ((m + 1 : ℕ) : K)⁻¹ • ∑ a ∈ Sm, _ = ∑ b ∈ Sm1, _
    rw [hfib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb_sum : ∑ i : Fin r, b i = m + 1 := (Finset.mem_filter.mp hb).2
    have hinner : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ 0 < b j),
        (((b j : ℕ) : K) * ∏ i : Fin r, ((b i).factorial : K)⁻¹) •
          exteriorPower.ιMulti K r (fun i ↦ (N ^ b i) (v i)) =
        (((m + 1 : ℕ) : K) * ∏ i : Fin r, ((b i).factorial : K)⁻¹) •
          exteriorPower.ιMulti K r (fun i ↦ (N ^ b i) (v i)) := by
      rw [← Finset.sum_smul, ← Finset.sum_mul]
      congr 2
      have hall : ∑ j : Fin r, (b j : K) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ 0 < b j), (b j : K) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ 0 < b j)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ ¬ 0 < b j), (b j : K) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2
            have : b j = 0 := by omega
            simp [this]
        rw [h0, add_zero]
      rw [← hall, ← Nat.cast_sum, hb_sum]
    rw [hinner, smul_smul, ← mul_assoc, inv_mul_cancel₀ hm1_ne, one_mul]

/-- Helper: `extMap r (expOp N D) = expOp (derivationExt r N) (r * D + 1)` when `N ^ D = 0`. -/
private lemma extMap_expOp {V : Type*} [AddCommGroup V] [Module K V]
    (r D : ℕ) {N : Module.End K V} (hN : N ^ D = 0) :
    extMap r (expOp N D) = expOp (derivationExt r N) (r * D + 1) := by
  classical
  have hNge : ∀ t, D ≤ t → N ^ t = 0 := fun t ht ↦ by
    rw [show t = (t - D) + D by omega, pow_add, hN, mul_zero]
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, extMap, exteriorPower.map_apply_ιMulti,
    expOp, LinearMap.sum_apply, LinearMap.smul_apply]
  have hlhs : exteriorPower.ιMulti K r
        (fun i : Fin r ↦ ∑ j ∈ Finset.range D, ((j.factorial : K)⁻¹) • (N ^ j) (v i)) =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.range D),
        (∏ i : Fin r, ((a i).factorial : K)⁻¹) •
          exteriorPower.ιMulti K r (fun i ↦ (N ^ a i) (v i)) := by
    change (exteriorPower.ιMulti K r).toMultilinearMap _ = _
    rw [(exteriorPower.ιMulti K r).toMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact (exteriorPower.ιMulti K r).toMultilinearMap.map_smul_univ
      (fun i ↦ ((a i).factorial : K)⁻¹) (fun i ↦ (N ^ a i) (v i))
  have hcomp_v : (⇑(∑ j ∈ Finset.range D, ((j.factorial : K)⁻¹) • N ^ j) ∘ v) =
      fun i : Fin r ↦ ∑ j ∈ Finset.range D, ((j.factorial : K)⁻¹) • (N ^ j) (v i) := by
    funext i
    simp
  rw [hcomp_v, hlhs]
  have hrhs : ∑ m ∈ Finset.range (r * D + 1),
        ((m.factorial : K)⁻¹) • ((derivationExt r N) ^ m) (exteriorPower.ιMulti K r v) =
      ∑ m ∈ Finset.range (r * D + 1),
        ∑ a ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range D).filter
            (fun a ↦ ∑ i : Fin r, a i = m),
          (∏ i : Fin r, ((a i).factorial : K)⁻¹) •
            exteriorPower.ιMulti K r (fun i ↦ (N ^ a i) (v i)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [derivationExt_pow_div_fact r N m v]
    have hlt_sub : ∀ a : Fin r → ℕ, (∀ i : Fin r, a i < D) → (∑ i : Fin r, a i = m) →
        ∀ i : Fin r, a i < m + 1 := fun a _ hsum i ↦ by
      have hle : a i ≤ ∑ t : Fin r, a t :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    refine (Finset.sum_subset ?_ ?_).symm
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hlt_sub a
        (fun t ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp ha.1 t)) ha.2 i), ha.2⟩
    · intro a ha hnot
      rw [Finset.mem_filter] at ha hnot
      push Not at hnot
      have hex : ∃ i : Fin r, D ≤ a i := by
        by_contra hall
        push Not at hall
        exact hnot (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hall i)) ha.2
      obtain ⟨i₀, hi₀⟩ := hex
      have hz : (N ^ a i₀) (v i₀) = 0 := by rw [hNge (a i₀) hi₀]; rfl
      rw [(exteriorPower.ιMulti K r).map_coord_zero i₀ hz, smul_zero]
  rw [hrhs]
  have hmaps : ∀ a ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.range D),
      (∑ i : Fin r, a i) ∈ Finset.range (r * D + 1) := fun a ha ↦ by
    rw [Finset.mem_range]
    have hle : ∑ i : Fin r, a i ≤ ∑ _i : Fin r, D :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt (Finset.mem_range.mp (Fintype.mem_piFinset.mp ha i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm

/-- Helper: `expOp N D` and `1 + N` have identical Jordan types whenever `N ^ D = 0` and `1 ≤ D`. -/
private lemma blockCount_expOp_eq_one_add {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] {N : Module.End L V} {D : ℕ} (hD : 1 ≤ D) (hN : N ^ D = 0) (c : ℕ) :
    blockCount (expOp N D) c = blockCount (1 + N) c := by
  let U : Module.End L V := ∑ j ∈ Finset.range (D - 1), (((j + 1).factorial : L)⁻¹) • N ^ j
  have hfac : expOp N D - 1 = N * U := by
    have hD_eq : D = (D - 1) + 1 := (Nat.sub_add_cancel hD).symm
    change (∑ j ∈ Finset.range D, ((j.factorial : L)⁻¹) • N ^ j) - 1 = N * U
    rw [hD_eq, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.mul_smul_comm, ← pow_succ']
  have hcomm_U : Commute N U :=
    Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right (Commute.refl N) j).smul_right _
  by_cases hD1 : D = 1
  · subst hD1
    have hN0 : N = 0 := by simpa using hN
    simp [expOp, hN0]
  · have hD2 : 2 ≤ D := by omega
    let Q : Module.End L V :=
      ∑ j ∈ Finset.range (D - 2), (((j + 2).factorial : L)⁻¹) • N ^ j
    let R : Module.End L V := -(N * Q)
    have hU_eq : U = 1 - R := by
      have hD1_eq : D - 1 = (D - 2) + 1 := by omega
      have hUs : U = (∑ j ∈ Finset.range (D - 2), (((j + 2).factorial : L)⁻¹) • N ^ (j + 1)) +
          1 := by
        change ∑ j ∈ Finset.range (D - 1), _ = _
        rw [hD1_eq, Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul]
      rw [hUs, show 1 - R = 1 + N * Q by simp [R], add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.mul_smul_comm, ← pow_succ']
    have hcomm_Q : Commute N Q :=
      Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right (Commute.refl N) j).smul_right _
    have hR_nilp : R ^ D = 0 := by
      rw [show R = -(N * Q) from rfl, neg_pow, hcomm_Q.mul_pow, hN, zero_mul, mul_zero]
    let Uinv : Module.End L V := ∑ j ∈ Finset.range D, R ^ j
    have hcomm_RU : Commute Uinv (1 - R) :=
      Commute.sum_left _ _ _ fun j _ ↦ (Commute.one_right _).sub_right
        (Commute.pow_left (Commute.refl R) j)
    have hUUinv : U * Uinv = 1 := by rw [hU_eq, ← hcomm_RU, geom_sum_mul_neg, hR_nilp, sub_zero]
    have hUinvU : Uinv * U = 1 := by rw [hU_eq, geom_sum_mul_neg, hR_nilp, sub_zero]
    have hcomm_Uinv : Commute U Uinv := by rw [Commute, SemiconjBy, hUUinv, hUinvU]
    have hrank_eq : ∀ n : ℕ, rankSeq (expOp N D) n = rankSeq (1 + N) n := fun n ↦ by
      rw [rankSeq, rankSeq, add_sub_cancel_left, hfac, hcomm_U.mul_pow]
      have hsurj : LinearMap.range (U ^ n) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro y
        refine ⟨(Uinv ^ n) y, ?_⟩
        change (U ^ n * Uinv ^ n) y = y
        rw [← hcomm_Uinv.mul_pow, hUUinv, one_pow]; rfl
      change finrank L (LinearMap.range ((N ^ n).comp (U ^ n))) =
        finrank L (LinearMap.range (N ^ n))
      rw [LinearMap.range_comp_of_range_eq_top (N ^ n) hsurj]
    cases c with
    | zero => simp [blockCount]
    | succ c' => simp [blockCount, hrank_eq]

/-- Helper: `jordanBlock L d` is conjugate to `expOp (shift L d) D` for any `d ≤ D`. -/
private lemma exists_conj_jordanBlock_expOp {L : Type*} [Field L] (d D : ℕ) (hdD : d ≤ D) :
    ∃ e : (Fin d → L) ≃ₗ[L] (Fin d → L),
      ∀ v, e (jordanBlock L d v) = expOp (shift L d) D (e v) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨LinearEquiv.refl L _, fun v ↦ Subsingleton.elim _ _⟩
  · have hd1 : 1 ≤ d := by omega
    have hsh_D : shift L d ^ d = 0 := by
      apply LinearMap.ext; intro v; funext i
      rw [shift_pow_apply]
      have hnot : ¬ i.1 + d < d := by omega
      simp [hnot]
    let T : Module.End L (Fin d → L) := expOp (shift L d) D - 1
    have hT_eq : T = shift L d +
        ∑ j ∈ Finset.range (D - 2), (((j + 2).factorial : L)⁻¹) • shift L d ^ (j + 2) := by
      by_cases hD1 : D = 1
      · have hd_eq1 : d = 1 := by omega
        subst hd_eq1; subst hD1
        have hsh0 : shift L 1 = 0 := by simpa using hsh_D
        simp [T, expOp, hsh0]
      · have hD2 : D = (D - 2) + 1 + 1 := by omega
        change (∑ j ∈ Finset.range D, ((j.factorial : L)⁻¹) • shift L d ^ j) - 1 = _
        rw [hD2, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
          pow_zero, pow_one, one_smul, add_sub_cancel_right]
        rw [add_comm]
        congr 1
    have hT_pow_d : T ^ d = 0 := by
      have hT_fac : T = shift L d *
          ∑ j ∈ Finset.range (D - 1), (((j + 1).factorial : L)⁻¹) • shift L d ^ j := by
        have hD1 : D = (D - 1) + 1 := by omega
        change (∑ j ∈ Finset.range D, ((j.factorial : L)⁻¹) • shift L d ^ j) - 1 = _
        rw [hD1, Finset.sum_range_succ']
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
          add_sub_cancel_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.mul_smul_comm, ← pow_succ']
      let U := ∑ j ∈ Finset.range (D - 1), (((j + 1).factorial : L)⁻¹) • shift L d ^ j
      have hcomm : Commute (shift L d) U :=
        Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right (Commute.refl _) j).smul_right _
      rw [hT_fac, hcomm.mul_pow, hsh_D, zero_mul]
    let eLast : Fin d → L := Pi.single ⟨d - 1, by omega⟩ 1
    let Φ : Module.End L (Fin d → L) :=
      { toFun := fun v ↦ ∑ j : Fin d, v j • ((T ^ (d - 1 - j.1)) eLast)
        map_add' := fun v w ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have hT_tri : ∀ (m : ℕ) (hm : m < d),
        ((T ^ m) eLast) ⟨d - 1 - m, by omega⟩ = 1 ∧
        ∀ i : Fin d, d - 1 - m < i.1 → ((T ^ m) eLast) i = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        refine ⟨by simp [eLast], fun i hi ↦ ?_⟩
        omega
      | succ m ih =>
        intro hm
        obtain ⟨hdiag, hzero⟩ := ih (by omega)
        have hhigh : ∀ (i : Fin d), d - 1 - (m + 1) ≤ i.1 →
            (∑ j ∈ Finset.range (D - 2), (((j + 2).factorial : L)⁻¹) • shift L d ^ (j + 2))
              ((T ^ m) eLast) i = 0 := by
          intro i hi
          rw [LinearMap.sum_apply, Finset.sum_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [LinearMap.smul_apply, Pi.smul_apply, shift_pow_apply]
          split_ifs with hlt
          · rw [hzero ⟨i.1 + (j + 2), hlt⟩ (by simp; omega), smul_zero]
          · simp
        refine ⟨?_, fun i hi ↦ ?_⟩
        · rw [pow_succ', Module.End.mul_apply]
          nth_rw 1 [hT_eq]
          rw [LinearMap.add_apply, Pi.add_apply, hhigh ⟨d - 1 - (m + 1), by omega⟩ (le_refl _),
            add_zero]
          have hlt : d - 1 - (m + 1) + 1 < d := by omega
          rw [shift, LinearMap.pi_apply]
          simp only [hlt, ↓reduceDIte, LinearMap.proj_apply]
          convert hdiag using 2; ext; simp; omega
        · rw [pow_succ', Module.End.mul_apply]
          nth_rw 1 [hT_eq]
          rw [LinearMap.add_apply, Pi.add_apply, hhigh i (by omega), add_zero]
          rw [shift, LinearMap.pi_apply]
          split_ifs with hlt
          · exact hzero ⟨i.1 + 1, hlt⟩ (by simp; omega)
          · rfl
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hcoord : ∀ t : ℕ, t < d → v ⟨d - 1 - t, by omega⟩ = 0 := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ t ih =>
          intro ht
          have hev := congrFun hv ⟨d - 1 - t, by omega⟩
          change (∑ j : Fin d, v j • ((T ^ (d - 1 - j.1)) eLast)) ⟨d - 1 - t, by omega⟩ = 0 at hev
          rw [Finset.sum_apply] at hev
          let j₀ : Fin d := ⟨d - 1 - t, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hev
          have hrest : ∑ j ∈ Finset.univ.erase j₀,
              (v j • ((T ^ (d - 1 - j.1)) eLast)) j₀ = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
              rw [Pi.smul_apply, smul_eq_mul]
              by_cases hlt : j.1 < j₀.1
              · have hsub_gt : d - 1 - (d - 1 - j.1) < j₀.1 := by
                  have hj_lt : j.1 < d := j.2
                  simp [j₀] at hlt ⊢; omega
                rw [(hT_tri (d - 1 - j.1) (by omega)).2 j₀ hsub_gt, mul_zero]
              · have hgt : j₀.1 < j.1 := by
                  have : j.1 ≠ j₀.1 := fun h ↦ hne (Fin.ext h)
                  omega
                have hlt_t : d - 1 - j.1 < t := by simp [j₀] at hgt; omega
                have hj_eq : j = ⟨d - 1 - (d - 1 - j.1), by omega⟩ := Fin.ext (by simp; omega)
                rw [hj_eq, ih (d - 1 - j.1) hlt_t (by omega), zero_mul]
          rw [hrest, add_zero, Pi.smul_apply, smul_eq_mul] at hev
          have hdiag := (hT_tri t ht).1
          have hd1_eq : d - 1 - j₀.1 = t := by simp [j₀]; omega
          rw [hd1_eq] at hev
          have hdiag' : ((T ^ t) eLast) j₀ = 1 := hdiag
          rw [hdiag', mul_one] at hev
          exact hev
      funext i
      have hi := hcoord (d - 1 - i.1) (by omega)
      convert hi using 2; ext; simp; omega
    let e : (Fin d → L) ≃ₗ[L] (Fin d → L) := LinearEquiv.ofInjectiveEndo Φ hΦ_inj
    refine ⟨e, fun v ↦ ?_⟩
    have hshift_conj : Φ (shift L d v) = T (Φ v) := by
      change (∑ j : Fin d, (shift L d v j) • ((T ^ (d - 1 - j.1)) eLast)) =
        T (∑ j : Fin d, v j • ((T ^ (d - 1 - j.1)) eLast))
      rw [map_sum]
      have hrhs : ∑ j : Fin d, T (v j • ((T ^ (d - 1 - j.1)) eLast)) =
          ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
            v j • ((T ^ (d - j.1)) eLast) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
        have h0 : T (v ⟨0, by omega⟩ • ((T ^ (d - 1 - 0)) eLast)) = 0 := by
          rw [map_smul, ← Module.End.mul_apply, ← pow_succ', Nat.sub_zero,
            Nat.sub_add_cancel hd1, hT_pow_d, LinearMap.zero_apply, smul_zero]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
        have hjlt : j.1 < d := j.2
        rw [map_smul, ← Module.End.mul_apply, ← pow_succ']
        have hexp : d - 1 - j.1 + 1 = d - j.1 := by omega
        rw [hexp]
      have hlhs : ∑ j : Fin d, (shift L d v j) • ((T ^ (d - 1 - j.1)) eLast) =
          ∑ j ∈ Finset.univ.erase (⟨d - 1, by omega⟩ : Fin d),
            (shift L d v j) • ((T ^ (d - 1 - j.1)) eLast) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d - 1, by omega⟩ : Fin d))]
        have hlast : shift L d v ⟨d - 1, by omega⟩ = 0 := by
          rw [shift, LinearMap.pi_apply]
          have hnot : ¬ d - 1 + 1 < d := by omega
          simp [hnot]
        rw [hlast, zero_smul, zero_add]
      rw [hlhs, hrhs]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1 + 1, by
          have hne : j ≠ ⟨d - 1, by omega⟩ := Finset.ne_of_mem_erase hj
          have : j.1 ≠ d - 1 := fun h ↦ hne (Fin.ext h)
          omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        refine Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this,
          Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h
        have hval : j₁.1 + 1 = j₂.1 + 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        have hj0 : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
        refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩,
          Fin.ext (by simp; omega)⟩
      · intro j hj
        have hne : j ≠ ⟨d - 1, by omega⟩ := Finset.ne_of_mem_erase hj
        have hjlt : j.1 + 1 < d := by have : j.1 ≠ d - 1 := fun h ↦ hne (Fin.ext h); omega
        have hsh : shift L d v j = v ⟨j.1 + 1, hjlt⟩ := by
          rw [shift, LinearMap.pi_apply]
          simp [hjlt]
        rw [hsh]
        have hexp : d - 1 - j.1 = d - (j.1 + 1) := by omega
        rw [hexp]
    have hj_eq : jordanBlock L d v = v + shift L d v := by simp [jordanBlock]
    have hexp_eq : expOp (shift L d) D (Φ v) = Φ v + T (Φ v) := by simp [T]
    change Φ (jordanBlock L d v) = expOp (shift L d) D (Φ v)
    rw [hj_eq, map_add, hshift_conj, hexp_eq]

/-- Helper: `sl_2` lowering operator `F_d` on `Fin d → K`. -/
private noncomputable def sl2Lower (d : ℕ) : Module.End K (Fin d → K) :=
  { toFun := fun v i ↦
      if h : 1 ≤ i.1 then ((i.1 : K) * ((d - i.1 : ℕ) : K)) * v ⟨i.1 - 1, by omega⟩ else 0
    map_add' := fun v w ↦ by
      funext i
      simp only [Pi.add_apply]
      split_ifs <;> ring
    map_smul' := fun r v ↦ by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring }

/-- Helper: `sl_2` Cartan operator `H_d` on `Fin d → K` with eigenvalue `d - 1 - 2j` on `e_j`. -/
private noncomputable def sl2Cartan (d : ℕ) : Module.End K (Fin d → K) :=
  { toFun := fun v i ↦ (((d : ℤ) - 1 - 2 * (i.1 : ℤ) : ℤ) : K) * v i
    map_add' := fun v w ↦ by funext i; simp [mul_add]
    map_smul' := fun r v ↦ by funext i; simp [mul_left_comm] }

/-- Helper: `(shift K d, sl2Lower d, sl2Cartan d)` is an `sl_2`-triple on `Fin d → K`. -/
private lemma sl2_triple_jordanBlock (d : ℕ) :
    shift K d * sl2Lower (K := K) d - sl2Lower (K := K) d * shift K d = sl2Cartan d ∧
    sl2Cartan (K := K) d * shift K d - shift K d * sl2Cartan d = (2 : K) • shift K d ∧
    sl2Cartan (K := K) d * sl2Lower d - sl2Lower d * sl2Cartan d = (-2 : K) • sl2Lower d := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext; intro v; funext i
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, shift, sl2Lower,
      sl2Cartan, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : i.1 + 1 < d
    · by_cases h2 : 1 ≤ i.1
      · have h3 : 1 ≤ i.1 + 1 := by omega
        have h4 : i.1 - 1 + 1 < d := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte, LinearMap.proj_apply]
        have heq1 : (⟨i.1 + 1 - 1, by omega⟩ : Fin d) = i := Fin.ext (by simp)
        have heq2 : (⟨i.1 - 1 + 1, h4⟩ : Fin d) = i := Fin.ext (by simp; omega)
        rw [heq1, heq2, ← sub_mul]
        congr 1
        have hle1 : i.1 + 1 ≤ d := by omega
        have hle2 : i.1 ≤ d := by omega
        have : ((i.1 + 1 : ℕ) : ℤ) * ((d - (i.1 + 1) : ℕ) : ℤ) -
            (i.1 : ℤ) * ((d - i.1 : ℕ) : ℤ) = (d : ℤ) - 1 - 2 * (i.1 : ℤ) := by
          rw [Nat.cast_sub hle1, Nat.cast_sub hle2]; push_cast; ring
        exact_mod_cast this
      · have h0 : i.1 = 0 := by omega
        have h3 : 1 ≤ i.1 + 1 := by omega
        simp only [h1, h2, h3, ↓reduceDIte, LinearMap.proj_apply, sub_zero]
        have heq1 : (⟨i.1 + 1 - 1, by omega⟩ : Fin d) = i := Fin.ext (by simp)
        rw [heq1]
        congr 1
        have hle1 : i.1 + 1 ≤ d := by omega
        have : ((i.1 + 1 : ℕ) : ℤ) * ((d - (i.1 + 1) : ℕ) : ℤ) =
            (d : ℤ) - 1 - 2 * (i.1 : ℤ) := by
          rw [Nat.cast_sub hle1, h0]; push_cast; ring
        exact_mod_cast this
    · by_cases h2 : 1 ≤ i.1
      · have h4 : i.1 - 1 + 1 < d := by omega
        simp only [h1, h2, h4, ↓reduceDIte, LinearMap.proj_apply, LinearMap.zero_apply, zero_sub]
        have heq2 : (⟨i.1 - 1 + 1, h4⟩ : Fin d) = i := Fin.ext (by simp; omega)
        rw [heq2, ← neg_mul]
        congr 1
        have hle2 : i.1 ≤ d := by omega
        have hi_eq : i.1 = d - 1 := by omega
        have : -((i.1 : ℤ) * ((d - i.1 : ℕ) : ℤ)) = (d : ℤ) - 1 - 2 * (i.1 : ℤ) := by
          rw [Nat.cast_sub hle2, hi_eq, Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
        exact_mod_cast this
      · have h0 : i.1 = 0 := by omega
        have hd1 : d = 1 := by omega
        simp [h0, hd1]
  · apply LinearMap.ext; intro v; funext i
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, shift, sl2Cartan, LinearMap.pi_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    split_ifs with h1
    · simp only [LinearMap.proj_apply, ← sub_mul]
      congr 1
      have : ((d : ℤ) - 1 - 2 * (i.1 : ℤ)) - ((d : ℤ) - 1 - 2 * ((i.1 + 1 : ℕ) : ℤ)) = 2 := by
        omega
      exact_mod_cast this
    · simp
  · apply LinearMap.ext; intro v; funext i
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sl2Lower, sl2Cartan, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1
    · have : ((d : ℤ) - 1 - 2 * (i.1 : ℤ)) - ((d : ℤ) - 1 - 2 * ((i.1 - 1 : ℕ) : ℤ)) = -2 := by
        omega
      have hc : ((((d : ℤ) - 1 - 2 * (i.1 : ℤ) : ℤ) : K) -
          (((d : ℤ) - 1 - 2 * ((i.1 - 1 : ℕ) : ℤ) : ℤ) : K)) = -2 := by
        exact_mod_cast this
      linear_combination ((i.1 : K) * ((d - i.1 : ℕ) : K) * v ⟨i.1 - 1, by omega⟩) * hc
    · simp

/-- Helper: induction step of characteristic-0 Weyl `sl_2` block parity (fixed universe for `W`). -/
private lemma sl2_block_parity_charZero_aux :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      finrank K W = n →
      ∀ (E F H : Module.End K W),
        E * F - F * E = H →
        H * E - E * H = (2 : K) • E →
        H * F - F * H = (-2 : K) • F →
        ∀ (S : Finset ℤ) (par : ℤ), (∀ w ∈ S, w % 2 = par) →
        (⨆ w ∈ S, LinearMap.ker (H - (w : K) • (1 : Module.End K W)) = ⊤) →
        ∀ m : ℕ, blockCount (1 + E) m ≠ 0 → (m : ℤ) % 2 = (par + 1) % 2 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ _ hdim E F H hEF hHE hHF S par hpar hspan m hne
    by_cases hn0 : n = 0
    · have : Subsingleton W := Module.finrank_zero_iff.mp (hdim.trans hn0)
      rw [blockCount_of_subsingleton] at hne
      exact absurd rfl hne
    let Vw (z : ℤ) : Submodule K W := LinearMap.ker (H - (z : K) • (1 : Module.End K W))
    have hmem_Vw : ∀ (z : ℤ) (x : W), x ∈ Vw z ↔ H x = (z : K) • x := fun z x ↦ by
      simp [Vw, LinearMap.mem_ker, sub_eq_zero]
    have hE_wt : ∀ (z : ℤ) (x : W), x ∈ Vw z → E x ∈ Vw (z + 2) := fun z x hx ↦ by
      rw [hmem_Vw] at hx ⊢
      have h1 := LinearMap.congr_fun hHE x
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h1
      rw [hx, map_smul] at h1
      have h2 : H (E x) = (z : K) • E x + (2 : K) • E x := eq_add_of_sub_eq' h1
      rw [h2, ← add_smul]; push_cast; rfl
    have hF_wt : ∀ (z : ℤ) (x : W), x ∈ Vw z → F x ∈ Vw (z - 2) := fun z x hx ↦ by
      rw [hmem_Vw] at hx ⊢
      have h1 := LinearMap.congr_fun hHF x
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h1
      rw [hx, map_smul] at h1
      have h2 : H (F x) = (z : K) • F x + (-2 : K) • F x := eq_add_of_sub_eq' h1
      rw [h2, ← add_smul]; push_cast; ring_nf
    have hEF_pow : ∀ (k : ℕ) (z : ℤ) (v : W), v ∈ Vw z → E v = 0 →
        E ((F ^ (k + 1)) v) = (((k + 1 : ℕ) : K) * ((z : K) - (k : K))) • (F ^ k) v := by
      intro k
      induction k with
      | zero =>
        intro z v hv hEv
        have h1 := LinearMap.congr_fun hEF v
        simp only [LinearMap.sub_apply, Module.End.mul_apply] at h1
        rw [hEv, map_zero, sub_zero, (hmem_Vw z v).mp hv] at h1
        simp [h1]
      | succ k ihk =>
        intro z v hv hEv
        have h1 := LinearMap.congr_fun hEF ((F ^ (k + 1)) v)
        simp only [LinearMap.sub_apply, Module.End.mul_apply] at h1
        have hFk_wt : (F ^ (k + 1)) v ∈ Vw (z - 2 * ((k + 1 : ℕ) : ℤ)) := by
          have hwt : ∀ t : ℕ, (F ^ t) v ∈ Vw (z - 2 * (t : ℤ)) := fun t ↦ by
            induction t with
            | zero => simpa using hv
            | succ t iht =>
              rw [pow_succ', Module.End.mul_apply]
              convert hF_wt _ _ iht using 2; push_cast; ring
          exact hwt (k + 1)
        have hHFk : H ((F ^ (k + 1)) v) = ((z - 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : K) • (F ^ (k + 1)) v :=
          (hmem_Vw _ _).mp hFk_wt
        rw [pow_succ', Module.End.mul_apply, eq_add_of_sub_eq h1, hHFk, ihk z v hv hEv,
          map_smul, ← Module.End.mul_apply, ← pow_succ', ← add_smul]
        congr 1; push_cast; ring
    have hFE_pow : ∀ (k : ℕ) (z : ℤ) (u : W), u ∈ Vw z → F u = 0 →
        F ((E ^ (k + 1)) u) = (-(((k + 1 : ℕ) : K) * ((z : K) + (k : K)))) • (E ^ k) u := by
      intro k
      induction k with
      | zero =>
        intro z u hu hFu
        have h1 := LinearMap.congr_fun hEF u
        simp only [LinearMap.sub_apply, Module.End.mul_apply] at h1
        rw [hFu, map_zero, zero_sub, (hmem_Vw z u).mp hu] at h1
        have h2 : F (E u) = -((z : K) • u) := neg_eq_iff_eq_neg.mp h1
        simp [h2]
      | succ k ihk =>
        intro z u hu hFu
        have h1 := LinearMap.congr_fun hEF ((E ^ (k + 1)) u)
        simp only [LinearMap.sub_apply, Module.End.mul_apply] at h1
        have hEk_wt : (E ^ (k + 1)) u ∈ Vw (z + 2 * ((k + 1 : ℕ) : ℤ)) := by
          have hwt : ∀ t : ℕ, (E ^ t) u ∈ Vw (z + 2 * (t : ℤ)) := fun t ↦ by
            induction t with
            | zero => simpa using hu
            | succ t iht =>
              rw [pow_succ', Module.End.mul_apply]
              convert hE_wt _ _ iht using 2; push_cast; ring
          exact hwt (k + 1)
        have hHEk : H ((E ^ (k + 1)) u) = ((z + 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : K) • (E ^ (k + 1)) u :=
          (hmem_Vw _ _).mp hEk_wt
        rw [pow_succ', Module.End.mul_apply]
        have hsub : F (E ((E ^ (k + 1)) u)) = E (F ((E ^ (k + 1)) u)) - H ((E ^ (k + 1)) u) :=
          eq_sub_of_add_eq' (eq_add_of_sub_eq h1).symm
        rw [hsub, hHEk, ihk z u hu hFu, map_smul, ← Module.End.mul_apply, ← pow_succ', ← sub_smul]
        congr 1; push_cast; ring
    let Sact : Finset ℤ := S.filter fun z ↦ Vw z ≠ ⊥
    have hSact_ne : Sact.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have htop_bot : (⊤ : Submodule K W) = ⊥ := by
        rw [← hspan]
        refine iSup_eq_bot.mpr fun z ↦ iSup_eq_bot.mpr fun hz ↦ ?_
        by_contra hnz
        have hmem : z ∈ Sact := Finset.mem_filter.mpr ⟨hz, hnz⟩
        rw [hemp] at hmem; simp at hmem
      have h0 : finrank K W = 0 := by
        have : Subsingleton W := subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ by
          have hx : x ∈ (⊥ : Submodule K W) := by rw [← htop_bot]; trivial
          exact (Submodule.mem_bot K).mp hx
        exact Module.finrank_zero_of_subsingleton
      omega
    have hSact_top : ⨆ z ∈ Sact, Vw z = ⊤ := by
      rw [eq_top_iff, ← hspan]
      refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
      change Vw z ≤ ⨆ w ∈ Sact, Vw w
      by_cases hbot : Vw z = ⊥
      · rw [hbot]; exact bot_le
      · exact le_iSup₂_of_le z (Finset.mem_filter.mpr ⟨hz, hbot⟩) (le_refl _)
    have hindep : iSupIndep (fun z : ℤ ↦ Vw z) := by
      have hfin_zero : ∀ (t : Finset ℤ) (g : ℤ → W),
          (∀ z ∈ t, g z ∈ Vw z) → (∑ z ∈ t, g z = 0) → ∀ z ∈ t, g z = 0 := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _ _ _ z hz; simp at hz
        | insert a s ha ihs =>
          intro g hg hsum
          have hsum' : g a + ∑ z ∈ s, g z = 0 := by rwa [Finset.sum_insert ha] at hsum
          have hscaled : ∑ z ∈ s, ((z - a : ℤ) : K) • g z = 0 := by
            have h0 : (H - (a : K) • (1 : Module.End K W)) (g a + ∑ z ∈ s, g z) = 0 := by
              rw [hsum', map_zero]
            rw [map_add, map_sum] at h0
            have ha0 : (H - (a : K) • (1 : Module.End K W)) (g a) = 0 :=
              LinearMap.mem_ker.mp (hg a (Finset.mem_insert_self a s))
            rw [ha0, zero_add] at h0
            rw [← h0]
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
              (hmem_Vw z (g z)).mp (hg z (Finset.mem_insert_of_mem hz)), ← sub_smul]
            push_cast; rfl
          have hs_zero : ∀ z ∈ s, ((z - a : ℤ) : K) • g z = 0 :=
            ihs (fun z ↦ ((z - a : ℤ) : K) • g z)
              (fun z hz ↦ Submodule.smul_mem _ _ (hg z (Finset.mem_insert_of_mem hz))) hscaled
          have hgz : ∀ z ∈ s, g z = 0 := fun z hz ↦ by
            have hne_z : ((z - a : ℤ) : K) ≠ 0 := by
              intro h0
              have hza : z = a := sub_eq_zero.mp (Int.cast_injective (by simpa using h0))
              exact ha (hza ▸ hz)
            exact (smul_eq_zero.mp (hs_zero z hz)).resolve_left hne_z
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzs
          · have hs0 : ∑ y ∈ s, g y = 0 := Finset.sum_eq_zero hgz
            rwa [hs0, add_zero] at hsum'
          · exact hgz z hzs
      rw [iSupIndep_def]
      intro z
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have hfin_rep : ∀ y ∈ (⨆ (j : ℤ) (_ : j ≠ z), Vw j),
          ∃ (t : Finset ℤ) (g : ℤ → W), z ∉ t ∧ (∀ j ∈ t, g j ∈ Vw j) ∧ y = ∑ j ∈ t, g j := by
        intro y hy
        have hle : (⨆ (j : ℤ) (_ : j ≠ z), Vw j) ≤
            Submodule.span K (⋃ (j : ℤ) (_ : j ≠ z), (Vw j : Set W)) := by
          refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
          intro u hu
          exact Submodule.subset_span (Set.mem_biUnion (s := {j | j ≠ z}) hj hu)
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (hle hy)
        · rintro u hu
          rw [Set.mem_iUnion₂] at hu
          obtain ⟨j, hj, huj⟩ := hu
          exact ⟨{j}, fun i ↦ if i = j then u else 0, by simp [Ne.symm hj],
            fun i hi ↦ by simp only [Finset.mem_singleton] at hi; subst hi; simpa using huj,
            by simp⟩
        · exact ⟨∅, fun _ ↦ 0, by simp, fun _ h ↦ by simp at h, by simp⟩
        · rintro _ _ _ _ ⟨t₁, g₁, h1, hg1, rfl⟩ ⟨t₂, g₂, h2, hg2, rfl⟩
          refine ⟨t₁ ∪ t₂, fun j ↦ (if j ∈ t₁ then g₁ j else 0) + (if j ∈ t₂ then g₂ j else 0),
            by simp [h1, h2], fun j _ ↦ ?_, ?_⟩
          · refine Submodule.add_mem _ ?_ ?_
            · split_ifs with hj1
              · exact hg1 j hj1
              · exact Submodule.zero_mem _
            · split_ifs with hj2
              · exact hg2 j hj2
              · exact Submodule.zero_mem _
          · rw [Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_subset Finset.subset_union_left (fun j _ hj ↦ by simp [hj])]
              exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
            · rw [← Finset.sum_subset Finset.subset_union_right (fun j _ hj ↦ by simp [hj])]
              exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
        · rintro r _ _ ⟨t, g, hzt, hg, rfl⟩
          exact ⟨t, fun j ↦ r • g j, hzt, fun j hj ↦ Submodule.smul_mem _ r (hg j hj),
            by rw [Finset.smul_sum]⟩
      obtain ⟨t, g, hzt, hg, hxeq⟩ := hfin_rep x hx2
      let g' : ℤ → W := fun j ↦ if j = z then -x else g j
      have hg' : ∀ j ∈ insert z t, g' j ∈ Vw j := fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · simp [g', Submodule.neg_mem _ hx1]
        · have hne : j ≠ z := fun h ↦ hzt (h ▸ hjt)
          simp [g', hne, hg j hjt]
      have hsum' : ∑ j ∈ insert z t, g' j = 0 := by
        rw [Finset.sum_insert hzt]
        simp only [g', ↓reduceIte]
        have hrest : ∑ j ∈ t, (if j = z then -x else g j) = ∑ j ∈ t, g j :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hne : j ≠ z := fun h ↦ hzt (h ▸ hj)
            simp [hne]
        rw [hrest, ← hxeq, neg_add_cancel]
      have hz0 := hfin_zero (insert z t) g' hg' hsum' z (Finset.mem_insert_self z t)
      simp only [g', ↓reduceIte, neg_eq_zero] at hz0
      exact hz0
    have hVw_bot_of_notMem : ∀ z : ℤ, z ∉ Sact → Vw z = ⊥ := fun z hz ↦ by
      have hdisj : Disjoint (Vw z) (⨆ w ∈ Sact, Vw w) := by
        refine (hindep z).mono_right ?_
        refine iSup_le fun w ↦ iSup_le fun hw ↦ ?_
        have hne : w ≠ z := fun h ↦ hz (h ▸ hw)
        exact le_iSup₂_of_le w hne (le_refl _)
      rw [hSact_top, disjoint_top] at hdisj
      exact hdisj
    let wMax := Sact.max' hSact_ne
    let wMin := Sact.min' hSact_ne
    have hwMax_mem : wMax ∈ Sact := Finset.max'_mem Sact hSact_ne
    have hwMin_mem : wMin ∈ Sact := Finset.min'_mem Sact hSact_ne
    have hgt_bot : ∀ z : ℤ, wMax < z → Vw z = ⊥ := fun z hz ↦
      hVw_bot_of_notMem z fun hmem ↦ not_lt_of_ge (Finset.le_max' Sact z hmem) hz
    have hlt_bot : ∀ z : ℤ, z < wMin → Vw z = ⊥ := fun z hz ↦
      hVw_bot_of_notMem z fun hmem ↦ not_lt_of_ge (Finset.min'_le Sact z hmem) hz
    have hv_ex : ∃ v : W, v ∈ Vw wMax ∧ v ≠ 0 := by
      have hne_bot : Vw wMax ≠ ⊥ := (Finset.mem_filter.mp hwMax_mem).2
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨v, hv, hv0⟩
    obtain ⟨v, hv_wt, hv_ne⟩ := hv_ex
    have hEv : E v = 0 := by
      have hmem : E v ∈ Vw (wMax + 2) := hE_wt wMax v hv_wt
      rw [hgt_bot (wMax + 2) (by omega)] at hmem
      exact (Submodule.mem_bot K).mp hmem
    have hF_nilp : ∃ k : ℕ, (F ^ (k + 1)) v = 0 := by
      let N := (wMax - wMin).toNat + 1
      refine ⟨N, ?_⟩
      have hwt : (F ^ (N + 1)) v ∈ Vw (wMax - 2 * ((N + 1 : ℕ) : ℤ)) := by
        have haux : ∀ t : ℕ, (F ^ t) v ∈ Vw (wMax - 2 * (t : ℤ)) := fun t ↦ by
          induction t with
          | zero => simpa using hv_wt
          | succ t iht =>
            rw [pow_succ', Module.End.mul_apply]
            convert hF_wt _ _ iht using 2; push_cast; ring
        exact haux (N + 1)
      have hlt : wMax - 2 * ((N + 1 : ℕ) : ℤ) < wMin := by omega
      rw [hlt_bot _ hlt] at hwt
      exact (Submodule.mem_bot K).mp hwt
    let m₀ := Nat.find hF_nilp
    have hm₀_zero : (F ^ (m₀ + 1)) v = 0 := Nat.find_spec hF_nilp
    have hm₀_ne : (F ^ m₀) v ≠ 0 := by
      cases hm : m₀ with
      | zero => simpa using hv_ne
      | succ m' => exact Nat.find_min hF_nilp (by omega)
    have hwMax_eq : wMax = (m₀ : ℤ) := by
      have h0 : E ((F ^ (m₀ + 1)) v) = 0 := by rw [hm₀_zero, map_zero]
      rw [hEF_pow m₀ wMax v hv_wt hEv] at h0
      have hc0 : (((m₀ + 1 : ℕ) : K) * ((wMax : K) - (m₀ : K))) = 0 :=
        (smul_eq_zero.mp h0).resolve_right hm₀_ne
      have hsub0 : (wMax : K) - (m₀ : K) = 0 :=
        (mul_eq_zero.mp hc0).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m₀))
      have heq_K : (wMax : K) = ((m₀ : ℤ) : K) := by simpa using sub_eq_zero.mp hsub0
      exact Int.cast_injective heq_K
    have hwMin_ge : -wMax ≤ wMin := by
      have hu_ex : ∃ u : W, u ∈ Vw wMin ∧ u ≠ 0 := by
        have hne_bot : Vw wMin ≠ ⊥ := (Finset.mem_filter.mp hwMin_mem).2
        obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        exact ⟨u, hu, hu0⟩
      obtain ⟨u, hu_wt, hu_ne⟩ := hu_ex
      have hFu : F u = 0 := by
        have hmem : F u ∈ Vw (wMin - 2) := hF_wt wMin u hu_wt
        rw [hlt_bot (wMin - 2) (by omega)] at hmem
        exact (Submodule.mem_bot K).mp hmem
      have hE_nilp : ∃ k : ℕ, (E ^ (k + 1)) u = 0 := by
        let N := (wMax - wMin).toNat + 1
        refine ⟨N, ?_⟩
        have haux : ∀ t : ℕ, (E ^ t) u ∈ Vw (wMin + 2 * (t : ℤ)) := fun t ↦ by
          induction t with
          | zero => simpa using hu_wt
          | succ t iht =>
            rw [pow_succ', Module.End.mul_apply]
            convert hE_wt _ _ iht using 2; push_cast; ring
        have hwt := haux (N + 1)
        have hgt : wMax < wMin + 2 * ((N + 1 : ℕ) : ℤ) := by omega
        rw [hgt_bot _ hgt] at hwt
        exact (Submodule.mem_bot K).mp hwt
      let n₀ := Nat.find hE_nilp
      have hn₀_zero : (E ^ (n₀ + 1)) u = 0 := Nat.find_spec hE_nilp
      have hn₀_ne : (E ^ n₀) u ≠ 0 := by
        cases hn' : n₀ with
        | zero => simpa using hu_ne
        | succ n' => exact Nat.find_min hE_nilp (by omega)
      have hwMin_eq : wMin = -(n₀ : ℤ) := by
        have h0 : F ((E ^ (n₀ + 1)) u) = 0 := by rw [hn₀_zero, map_zero]
        rw [hFE_pow n₀ wMin u hu_wt hFu] at h0
        have hc0 : -(((n₀ + 1 : ℕ) : K) * ((wMin : K) + (n₀ : K))) = 0 :=
          (smul_eq_zero.mp h0).resolve_right hn₀_ne
        have hadd0 : (wMin : K) + (n₀ : K) = 0 :=
          (mul_eq_zero.mp (neg_eq_zero.mp hc0)).resolve_left
            (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n₀))
        have heq_K : (wMin : K) = ((-(n₀ : ℤ) : ℤ) : K) := by
          push_cast; exact eq_neg_of_add_eq_zero_left hadd0
        exact Int.cast_injective heq_K
      have hEn₀_wt : (E ^ n₀) u ∈ Vw (n₀ : ℤ) := by
        have haux : ∀ t : ℕ, (E ^ t) u ∈ Vw (wMin + 2 * (t : ℤ)) := fun t ↦ by
          induction t with
          | zero => simpa using hu_wt
          | succ t iht =>
            rw [pow_succ', Module.End.mul_apply]
            convert hE_wt _ _ iht using 2; push_cast; ring
        convert haux n₀ using 2; omega
      have hn₀_le : (n₀ : ℤ) ≤ wMax := by
        by_contra hgt
        push Not at hgt
        rw [hgt_bot _ hgt] at hEn₀_wt
        exact hn₀_ne ((Submodule.mem_bot K).mp hEn₀_wt)
      omega
    -- Step 1: linear functional `φ` with `φ v = 1` and `φ = 0` on `Vw z` for `z ≠ wMax`.
    have hφ_ex : ∃ φ : W →ₗ[K] K, φ v = 1 ∧ ∀ z : ℤ, z ≠ wMax → ∀ x ∈ Vw z, φ x = 0 := by
      let Wrest : Submodule K W := ⨆ (z : ℤ) (_ : z ≠ wMax), Vw z
      have hdisj : Disjoint (Vw wMax) Wrest := hindep wMax
      have hv_not : v ∉ Wrest := fun hmem ↦
        hv_ne ((Submodule.mem_bot K).mp (Submodule.disjoint_def.mp hdisj v hv_wt hmem))
      let vbar : W ⧸ Wrest := Wrest.mkQ v
      have hvbar_ne : vbar ≠ 0 := by
        intro h0
        exact hv_not ((Submodule.Quotient.mk_eq_zero Wrest).mp h0)
      let P : Submodule K (W ⧸ Wrest) := Submodule.span K {vbar}
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl P
      let ePC : (P × C) ≃ₗ[K] (W ⧸ Wrest) := Submodule.prodEquivOfIsCompl P C hC
      let e1 : K ≃ₗ[K] P := LinearEquiv.ofBijective
        ({ toFun := fun c ↦ ⟨c • vbar, Submodule.smul_mem P c (Submodule.subset_span rfl)⟩
           map_add' := fun a b ↦ Subtype.ext (add_smul a b vbar)
           map_smul' := fun a b ↦ Subtype.ext (mul_smul a b vbar) } : K →ₗ[K] P)
        ⟨fun a b hab ↦ by
           have h0 : (a - b) • vbar = 0 := by
             rw [sub_smul, sub_eq_zero]
             exact congrArg Subtype.val hab
           exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hvbar_ne),
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
           exact ⟨c, rfl⟩⟩
      let ψ : (W ⧸ Wrest) →ₗ[K] K :=
        (e1.symm.toLinearMap.comp (LinearMap.fst K P C)).comp ePC.symm.toLinearMap
      let φ : W →ₗ[K] K := ψ.comp Wrest.mkQ
      refine ⟨φ, ?_, fun z hz x hx ↦ ?_⟩
      · have hePC_v : ePC (⟨vbar, Submodule.subset_span rfl⟩, 0) = vbar := by
          change (⟨vbar, Submodule.subset_span rfl⟩ : P).1 + (0 : C).1 = vbar
          exact add_zero vbar
        have hsymm_v : ePC.symm vbar = (⟨vbar, Submodule.subset_span rfl⟩, 0) :=
          ePC.injective (by rw [ePC.apply_symm_apply, hePC_v])
        have he1_1 : e1 1 = ⟨vbar, Submodule.subset_span rfl⟩ := Subtype.ext (one_smul K vbar)
        have hsymm_1 : e1.symm ⟨vbar, Submodule.subset_span rfl⟩ = 1 :=
          e1.injective (by rw [e1.apply_symm_apply, he1_1])
        change e1.symm ((ePC.symm vbar).1) = 1
        rw [hsymm_v, hsymm_1]
      · have hx_mem : x ∈ Wrest := Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz hx)
        have hq0 : Wrest.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero Wrest).mpr hx_mem
        simp [φ, hq0]
    obtain ⟨φ, hφv, hφ_off⟩ := hφ_ex
    have hφF : ∀ x : W, φ (F x) = 0 := by
      intro x
      have hx_mem : x ∈ ⨆ z ∈ Sact, Vw z := by rw [hSact_top]; trivial
      have hle : ⨆ z ∈ Sact, Vw z ≤ LinearMap.ker (φ.comp F) := by
        refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
        intro y hy
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        have hz_le : z ≤ wMax := Finset.le_max' Sact z hz
        exact hφ_off (z - 2) (by omega) (F y) (hF_wt z y hy)
      exact LinearMap.mem_ker.mp (hle hx_mem)
    have hφE_gt : ∀ (j : ℕ), m₀ < j → ∀ x : W, φ ((E ^ j) x) = 0 := by
      intro j hj x
      have hx_mem : x ∈ ⨆ z ∈ Sact, Vw z := by rw [hSact_top]; trivial
      have hle : ⨆ z ∈ Sact, Vw z ≤ LinearMap.ker (φ.comp (E ^ j)) := by
        refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
        intro y hy
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        have hz_ge : wMin ≤ z := Finset.min'_le Sact z hz
        have hEj_wt : (E ^ j) y ∈ Vw (z + 2 * (j : ℤ)) := by
          have haux : ∀ t : ℕ, (E ^ t) y ∈ Vw (z + 2 * (t : ℤ)) := fun t ↦ by
            induction t with
            | zero => simpa using hy
            | succ t iht =>
              rw [pow_succ', Module.End.mul_apply]
              convert hE_wt _ _ iht using 2; push_cast; ring
          exact haux j
        exact hφ_off (z + 2 * (j : ℤ)) (by omega) ((E ^ j) y) hEj_wt
      exact LinearMap.mem_ker.mp (hle hx_mem)
    have hHE_eq : H * E = E * (H + (2 : K) • 1) := by
      have h1 : H * E = (2 : K) • E + E * H := eq_add_of_sub_eq hHE
      rw [h1, mul_add, Algebra.mul_smul_comm, mul_one, add_comm]
    have hHE_pow : ∀ t : ℕ, H * E ^ t = E ^ t * (H + ((2 * t : ℕ) : K) • 1) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht =>
        have hstep : E * (H + (2 : K) • 1) + ((2 * t : ℕ) : K) • E =
            E * (H + ((2 * (t + 1) : ℕ) : K) • 1) := by
          rw [mul_add, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_one,
            add_assoc, ← add_smul]
          congr 2; push_cast; ring
        calc H * E ^ (t + 1) = (H * E ^ t) * E := by rw [pow_succ, mul_assoc]
          _ = E ^ t * ((H + ((2 * t : ℕ) : K) • 1) * E) := by rw [iht, mul_assoc]
          _ = E ^ t * (H * E + ((2 * t : ℕ) : K) • E) := by
              rw [add_mul, Algebra.smul_mul_assoc, one_mul]
          _ = E ^ t * (E * (H + ((2 * (t + 1) : ℕ) : K) • 1)) := by rw [hHE_eq, hstep]
          _ = E ^ (t + 1) * (H + ((2 * (t + 1) : ℕ) : K) • 1) := by rw [← mul_assoc, ← pow_succ]
    have hEjF : ∀ j : ℕ, E ^ (j + 1) * F = F * E ^ (j + 1) +
        ((j + 1 : ℕ) : K) • (E ^ j * (H + (j : K) • (1 : Module.End K W))) := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.zero_add, pow_one, Nat.cast_one, one_smul, pow_zero, Nat.cast_zero,
          zero_smul, add_zero, one_mul]
        rw [add_comm]
        exact eq_add_of_sub_eq hEF
      | succ j ihj =>
        have hEF' : E * F = F * E + H := by rw [add_comm]; exact eq_add_of_sub_eq hEF
        calc E ^ (j + 2) * F
            = E * (E ^ (j + 1) * F) := by rw [pow_succ', mul_assoc]
          _ = E * (F * E ^ (j + 1) +
                ((j + 1 : ℕ) : K) • (E ^ j * (H + (j : K) • 1))) := by rw [ihj]
          _ = (E * F) * E ^ (j + 1) +
                ((j + 1 : ℕ) : K) • (E ^ (j + 1) * (H + (j : K) • 1)) := by
              rw [mul_add, ← mul_assoc, Algebra.mul_smul_comm, ← mul_assoc, ← pow_succ']
          _ = F * E ^ (j + 2) + (H * E ^ (j + 1) +
                ((j + 1 : ℕ) : K) • (E ^ (j + 1) * (H + (j : K) • 1))) := by
              rw [hEF', add_mul, mul_assoc, ← pow_succ', add_assoc]
          _ = F * E ^ (j + 2) +
                ((j + 2 : ℕ) : K) • (E ^ (j + 1) * (H + ((j + 1 : ℕ) : K) • 1)) := by
              congr 1
              rw [hHE_pow (j + 1)]
              have hexp1 : E ^ (j + 1) * (H + ((2 * (j + 1) : ℕ) : K) • 1) =
                  E ^ (j + 1) * H + ((2 * (j + 1) : ℕ) : K) • E ^ (j + 1) := by
                rw [mul_add, Algebra.mul_smul_comm, mul_one]
              have hexp2 : ((j + 1 : ℕ) : K) • (E ^ (j + 1) * (H + (j : K) • 1)) =
                  ((j + 1 : ℕ) : K) • (E ^ (j + 1) * H) +
                  (((j + 1 : ℕ) : K) * (j : K)) • E ^ (j + 1) := by
                rw [mul_add, Algebra.mul_smul_comm, mul_one, smul_add, smul_smul]
              have hexp3 : ((j + 2 : ℕ) : K) • (E ^ (j + 1) * (H + ((j + 1 : ℕ) : K) • 1)) =
                  ((j + 2 : ℕ) : K) • (E ^ (j + 1) * H) +
                  (((j + 2 : ℕ) : K) * ((j + 1 : ℕ) : K)) • E ^ (j + 1) := by
                rw [mul_add, Algebra.mul_smul_comm, mul_one, smul_add, smul_smul]
              rw [hexp1, hexp2, hexp3]
              have h1 : E ^ (j + 1) * H + ((j + 1 : ℕ) : K) • (E ^ (j + 1) * H) =
                  ((j + 2 : ℕ) : K) • (E ^ (j + 1) * H) := by
                nth_rw 1 [← one_smul K (E ^ (j + 1) * H)]
                rw [← add_smul]; congr 1; push_cast; ring
              have h2 : ((2 * (j + 1) : ℕ) : K) • E ^ (j + 1) +
                  (((j + 1 : ℕ) : K) * (j : K)) • E ^ (j + 1) =
                  (((j + 2 : ℕ) : K) * ((j + 1 : ℕ) : K)) • E ^ (j + 1) := by
                rw [← add_smul]; congr 1; push_cast; ring
              calc E ^ (j + 1) * H + ((2 * (j + 1) : ℕ) : K) • E ^ (j + 1) +
                    (((j + 1 : ℕ) : K) • (E ^ (j + 1) * H) +
                      (((j + 1 : ℕ) : K) * (j : K)) • E ^ (j + 1))
                  = (E ^ (j + 1) * H + ((j + 1 : ℕ) : K) • (E ^ (j + 1) * H)) +
                    (((2 * (j + 1) : ℕ) : K) • E ^ (j + 1) +
                      (((j + 1 : ℕ) : K) * (j : K)) • E ^ (j + 1)) := by abel
                _ = ((j + 2 : ℕ) : K) • (E ^ (j + 1) * H) +
                    (((j + 2 : ℕ) : K) * ((j + 1 : ℕ) : K)) • E ^ (j + 1) := by rw [h1, h2]
    have hφH : ∀ y : W, φ (H y) = (wMax : K) * φ y := by
      intro y
      have hy_mem : y ∈ ⨆ z ∈ Sact, Vw z := by rw [hSact_top]; trivial
      have hle : ⨆ z ∈ Sact, Vw z ≤ LinearMap.ker (φ.comp H - (wMax : K) • φ) := by
        refine iSup_le fun z ↦ iSup_le fun _ ↦ ?_
        intro u hu
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          (hmem_Vw z u).mp hu, map_smul, smul_eq_mul, smul_eq_mul]
        by_cases hzw : z = wMax
        · subst hzw; ring
        · rw [hφ_off z hzw u hu]; ring
      have h0 := LinearMap.mem_ker.mp (hle hy_mem)
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at h0
      exact sub_eq_zero.mp h0
    have hφEjH : ∀ (j : ℕ) (x : W),
        φ ((E ^ j) (H x)) = ((wMax - 2 * (j : ℤ) : ℤ) : K) * φ ((E ^ j) x) := by
      intro j x
      have h1 := LinearMap.congr_fun (hHE_pow j) x
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_add, map_smul] at h1
      have h2 : (E ^ j) (H x) = H ((E ^ j) x) - ((2 * j : ℕ) : K) • (E ^ j) x :=
        (eq_sub_of_add_eq h1.symm)
      rw [h2, map_sub, map_smul, smul_eq_mul, hφH]
      push_cast; ring
    -- Step 2: Rescaled basis `b_j = (α j)⁻¹ • F^j v` of `W₀`, complement `U = ⋂ ker (φ ∘ E^j)`.
    let α : ℕ → K := fun j ↦
      Nat.rec (1 : K) (fun t acc ↦ acc * (((t + 1 : ℕ) : K) * ((m₀ - t : ℕ) : K))) j
    have hα_ne : ∀ j : ℕ, j ≤ m₀ → α j ≠ 0 := fun j ↦ by
      induction j with
      | zero => intro _; exact one_ne_zero
      | succ j ihj =>
        intro hj
        change α j * (((j + 1 : ℕ) : K) * ((m₀ - j : ℕ) : K)) ≠ 0
        exact mul_ne_zero (ihj (by omega))
          (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
            (Nat.cast_ne_zero.mpr (by omega)))
    let b : Fin (m₀ + 1) → W := fun j ↦ (α j.1)⁻¹ • (F ^ j.1) v
    have hb_wt : ∀ j : Fin (m₀ + 1), b j ∈ Vw (wMax - 2 * (j.1 : ℤ)) := fun j ↦ by
      have haux : ∀ t : ℕ, (F ^ t) v ∈ Vw (wMax - 2 * (t : ℤ)) := fun t ↦ by
        induction t with
        | zero => simpa using hv_wt
        | succ t iht =>
          rw [pow_succ', Module.End.mul_apply]
          convert hF_wt _ _ iht using 2; push_cast; ring
      exact Submodule.smul_mem _ _ (haux j.1)
    have hEb_zero : E (b ⟨0, by omega⟩) = 0 := by simp [b, hEv]
    have hEb_succ : ∀ (j : ℕ) (hj : j + 1 < m₀ + 1),
        E (b ⟨j + 1, hj⟩) = b ⟨j, by omega⟩ := fun j hj ↦ by
      simp only [b, map_smul]
      rw [hEF_pow j wMax v hv_wt hEv, hwMax_eq, smul_smul]
      congr 1
      have hsub_K : ((m₀ : ℤ) : K) - (j : K) = ((m₀ - j : ℕ) : K) := by
        have hle : j ≤ m₀ := by omega
        rw [Nat.cast_sub hle]; simp
      rw [hsub_K]
      have hα_step : α (j + 1) = α j * (((j + 1 : ℕ) : K) * ((m₀ - j : ℕ) : K)) := rfl
      have hj_ne : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hm_ne : ((m₀ - j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hα_j_ne : α j ≠ 0 := hα_ne j (by omega)
      rw [hα_step]
      field_simp [hα_j_ne, hj_ne, hm_ne]
    have hE_pow_b : ∀ (k : ℕ) (j : Fin (m₀ + 1)), k ≤ j.1 →
        (E ^ k) (b j) = b ⟨j.1 - k, by omega⟩ := fun k ↦ by
      induction k with
      | zero => intro j _; simp
      | succ k ihk =>
        intro j hkj
        rw [pow_succ', Module.End.mul_apply, ihk j (by omega)]
        have heq : (⟨j.1 - k, by omega⟩ : Fin (m₀ + 1)) = ⟨(j.1 - (k + 1)) + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, hEb_succ (j.1 - (k + 1)) (by omega)]
    have hφE_b : ∀ (k j : Fin (m₀ + 1)), φ ((E ^ k.1) (b j)) = if k = j then 1 else 0 := by
      intro k j
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, hE_pow_b k.1 k (le_refl _)]
        have h0 : (⟨k.1 - k.1, by omega⟩ : Fin (m₀ + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
        rw [h0]; simp [b, α, hφv]
      · simp only [hkj, ↓reduceIte]
        have hwt : (E ^ k.1) (b j) ∈ Vw (wMax + 2 * ((k.1 : ℤ) - (j.1 : ℤ))) := by
          have haux : ∀ t : ℕ, (E ^ t) (b j) ∈ Vw (wMax - 2 * (j.1 : ℤ) + 2 * (t : ℤ)) := fun t ↦ by
            induction t with
            | zero => simpa using hb_wt j
            | succ t iht =>
              rw [pow_succ', Module.End.mul_apply]
              convert hE_wt _ _ iht using 2; push_cast; ring
          convert haux k.1 using 2; ring
        have hne_z : wMax + 2 * ((k.1 : ℤ) - (j.1 : ℤ)) ≠ wMax := by
          intro heq
          have : k.1 = j.1 := by omega
          exact hkj (Fin.ext this)
        exact hφ_off _ hne_z _ hwt
    let W₀ : Submodule K W := Submodule.span K (Set.range b)
    let U : Submodule K W := ⨅ j : Fin (m₀ + 1), LinearMap.ker (φ.comp (E ^ j.1))
    let ιW₀ : (Fin (m₀ + 1) → K) →ₗ[K] W₀ :=
      { toFun := fun c ↦ ⟨∑ j : Fin (m₀ + 1), c j • b j,
          Submodule.sum_mem W₀ fun j _ ↦ Submodule.smul_mem W₀ (c j)
            (Submodule.subset_span ⟨j, rfl⟩)⟩
        map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
        map_smul' := fun r c ↦ Subtype.ext <| by
          change ∑ j : Fin (m₀ + 1), (r * c j) • b j = r • ∑ j : Fin (m₀ + 1), c j • b j
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul] }
    have hφE_sum : ∀ (c : Fin (m₀ + 1) → K) (k : Fin (m₀ + 1)),
        φ ((E ^ k.1) (∑ j : Fin (m₀ + 1), c j • b j)) = c k := fun c k ↦ by
      rw [map_sum, map_sum, Finset.sum_eq_single k]
      · simp [map_smul, hφE_b k k]
      · intro j _ hjk
        simp [map_smul, hφE_b k j, hjk.symm]
      · intro h; exact (h (Finset.mem_univ k)).elim
    have hιW₀_bij : Function.Bijective ιW₀ := by
      constructor
      · intro c₁ c₂ h
        funext k
        have hv : (∑ j : Fin (m₀ + 1), c₁ j • b j) = ∑ j : Fin (m₀ + 1), c₂ j • b j :=
          congrArg Subtype.val h
        have h1 := hφE_sum c₁ k
        rw [hv, hφE_sum c₂ k] at h1
        exact h1.symm
      · rintro ⟨x, hx⟩
        have hsurj : ∀ y ∈ W₀, ∃ c : Fin (m₀ + 1) → K, ∑ j : Fin (m₀ + 1), c j • b j = y := by
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨j, rfl⟩
            refine ⟨Pi.single j 1, ?_⟩
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne hij]
            · intro h; exact (h (Finset.mem_univ j)).elim
          · exact ⟨0, by simp⟩
          · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
            exact ⟨c₁ + c₂, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
          · rintro r _ _ ⟨c, rfl⟩
            exact ⟨r • c, by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_smul]⟩
        obtain ⟨c, hc⟩ := hsurj x hx
        exact ⟨c, Subtype.ext hc⟩
    let eW₀ : (Fin (m₀ + 1) → K) ≃ₗ[K] W₀ := LinearEquiv.ofBijective ιW₀ hιW₀_bij
    have hW₀_dim : finrank K W₀ = m₀ + 1 := by
      rw [← eW₀.finrank_eq, Module.finrank_fin_fun]
    -- `W₀ ⊓ U = ⊥` and `IsCompl W₀ U`.
    have hdisj_WU : Disjoint W₀ U := by
      rw [Submodule.disjoint_def]
      intro x hxW hxU
      obtain ⟨c, hc⟩ := eW₀.surjective ⟨x, hxW⟩
      have hx_eq : x = ∑ j : Fin (m₀ + 1), c j • b j := (congrArg Subtype.val hc).symm
      have hc0 : c = 0 := by
        funext k
        have hk : x ∈ LinearMap.ker (φ.comp (E ^ k.1)) := (Submodule.mem_iInf _).mp hxU k
        rw [LinearMap.mem_ker, LinearMap.comp_apply, hx_eq, hφE_sum c k] at hk
        exact hk
      rw [hx_eq, hc0]; simp
    have hU_dim_ge : finrank K W ≤ finrank K U + (m₀ + 1) := by
      let π : W →ₗ[K] (Fin (m₀ + 1) → K) := LinearMap.pi fun j : Fin (m₀ + 1) ↦ φ.comp (E ^ j.1)
      have hker_π : LinearMap.ker π = U := by
        ext x
        simp only [LinearMap.mem_ker, U, Submodule.mem_iInf, LinearMap.comp_apply]
        constructor
        · intro h j; exact congrFun h j
        · intro h; funext j; exact h j
      have hrg_le : finrank K (LinearMap.range π) ≤ m₀ + 1 := by
        calc finrank K (LinearMap.range π) ≤ finrank K (Fin (m₀ + 1) → K) := Submodule.finrank_le _
          _ = m₀ + 1 := Module.finrank_fin_fun K
      have hrn := LinearMap.finrank_range_add_finrank_ker π
      rw [hker_π] at hrn
      omega
    have hsup_WU : W₀ ⊔ U = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq W₀ U
      rw [hdisj_WU.eq_bot, finrank_bot, add_zero, hW₀_dim] at hadd
      have hle : finrank K (W₀ ⊔ U : Submodule K W) ≤ finrank K W := Submodule.finrank_le _
      omega
    have hCompl : IsCompl W₀ U := ⟨hdisj_WU, codisjoint_iff.mpr hsup_WU⟩
    -- `(E, F, H)`-invariance of `W₀` and `U`.
    have hW₀_E : ∀ x ∈ W₀, E x ∈ W₀ := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩
        cases hj : j.1 with
        | zero =>
          have : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [this, hEb_zero]; exact W₀.zero_mem
        | succ j' =>
          have : j = ⟨j' + 1, by omega⟩ := Fin.ext hj
          rw [this, hEb_succ j' (by omega)]
          exact Submodule.subset_span ⟨⟨j', by omega⟩, rfl⟩
      · rw [map_zero]; exact W₀.zero_mem
      · intro a b _ _ ha hb; rw [map_add]; exact W₀.add_mem ha hb
      · intro r a _ ha; rw [map_smul]; exact W₀.smul_mem r ha
    have hW₀_H : ∀ x ∈ W₀, H x ∈ W₀ := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩
        rw [(hmem_Vw _ _).mp (hb_wt j)]
        exact Submodule.smul_mem W₀ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [map_zero]; exact W₀.zero_mem
      · intro a b _ _ ha hb; rw [map_add]; exact W₀.add_mem ha hb
      · intro r a _ ha; rw [map_smul]; exact W₀.smul_mem r ha
    have hU_E : ∀ x ∈ U, E x ∈ U := by
      intro x hx
      rw [Submodule.mem_iInf]
      intro j
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← Module.End.mul_apply, ← pow_succ]
      by_cases hjm : j.1 + 1 < m₀ + 1
      · exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx ⟨j.1 + 1, hjm⟩)
      · exact hφE_gt (j.1 + 1) (by omega) x
    have hU_H : ∀ x ∈ U, H x ∈ U := by
      intro x hx
      rw [Submodule.mem_iInf]
      intro j
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hφEjH j.1 x]
      have hj : φ ((E ^ j.1) x) = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx j)
      rw [hj, mul_zero]
    have hU_F : ∀ x ∈ U, F x ∈ U := by
      intro x hx
      rw [Submodule.mem_iInf]
      intro j
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      cases hj : j.1 with
      | zero => simpa using hφF x
      | succ k =>
        have h1 := LinearMap.congr_fun (hEjF k) x
        simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
          Module.End.one_apply] at h1
        rw [h1, map_add, hφF, zero_add, map_smul, map_add, map_smul, map_add, map_smul,
          hφEjH k x]
        have hk : φ ((E ^ k) x) = 0 :=
          LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx ⟨k, by omega⟩)
        rw [hk, mul_zero, smul_zero, add_zero, smul_zero]
    let EU : Module.End K U := E.restrict hU_E
    let FU : Module.End K U := F.restrict hU_F
    let HU : Module.End K U := H.restrict hU_H
    let EW₀ : Module.End K W₀ := E.restrict hW₀_E
    let eWU : (W₀ × U) ≃ₗ[K] W := Submodule.prodEquivOfIsCompl W₀ U hCompl
    have hsplit_1E : ∀ p : W₀ × U,
        eWU (LinearMap.prodMap (1 + EW₀) (1 + EU) p) = (1 + E) (eWU p) := fun p ↦ by
      change (p.1.1 + E p.1.1) + (p.2.1 + E p.2.1) = (p.1.1 + p.2.1) + E (p.1.1 + p.2.1)
      rw [map_add]; abel
    have hbc_split : blockCount (1 + E) m =
        blockCount (1 + EW₀) m + blockCount (1 + EU) m := by
      rw [← OddPBarrier.blockCount_conj' _ _ eWU hsplit_1E m, blockCount_prodMap]
    have heW₀_conj : ∀ c : Fin (m₀ + 1) → K,
        eW₀ (jordanBlock K (m₀ + 1) c) = (1 + EW₀) (eW₀ c) := by
      intro c
      apply Subtype.ext
      change ∑ j : Fin (m₀ + 1), (jordanBlock K (m₀ + 1) c j) • b j =
        (∑ j : Fin (m₀ + 1), c j • b j) + E (∑ j : Fin (m₀ + 1), c j • b j)
      have hj_eq : ∀ j : Fin (m₀ + 1), jordanBlock K (m₀ + 1) c j = c j + shift K (m₀ + 1) c j :=
        fun j ↦ by simp [jordanBlock]
      simp_rw [hj_eq, add_smul, Finset.sum_add_distrib]
      congr 1
      rw [map_sum]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (m₀ + 1)))]
      rw [map_smul, hEb_zero, smul_zero, zero_add]
      conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m₀, by omega⟩ : Fin (m₀ + 1)))]
      have hlast : shift K (m₀ + 1) c ⟨m₀, by omega⟩ = 0 := by
        rw [shift, LinearMap.pi_apply]; simp
      rw [hlast, zero_smul, zero_add]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1 + 1, by
          have hne : j ≠ ⟨m₀, by omega⟩ := Finset.ne_of_mem_erase hj
          have : j.1 ≠ m₀ := fun h ↦ hne (Fin.ext h)
          omega⟩) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this,
          Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
      · intro j hj
        have hj0 : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
        refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩,
          Fin.ext (by simp; omega)⟩
      · intro j hj
        have hne : j ≠ ⟨m₀, by omega⟩ := Finset.ne_of_mem_erase hj
        have hjlt : j.1 + 1 < m₀ + 1 := by have : j.1 ≠ m₀ := fun h ↦ hne (Fin.ext h); omega
        have hsh : shift K (m₀ + 1) c j = c ⟨j.1 + 1, hjlt⟩ := by
          rw [shift, LinearMap.pi_apply]; simp [hjlt]
        rw [hsh, map_smul, hEb_succ j.1 hjlt]
    have hbc_W₀ : blockCount (1 + EW₀) m = blockCount (jordanBlock K (m₀ + 1)) m :=
      (OddPBarrier.blockCount_conj' _ _ eW₀ heW₀_conj m).symm
    rw [hbc_split, hbc_W₀] at hne
    by_cases hm_eq : m = m₀ + 1
    · have hwMax_S : wMax ∈ S := (Finset.mem_filter.mp hwMax_mem).1
      have hwMax_par : wMax % 2 = par := hpar wMax hwMax_S
      omega
    · have hbc_J0 : blockCount (jordanBlock K (m₀ + 1)) m = 0 := by
        simp [blockCount_jordanBlock K (Nat.succ_pos m₀) m, hm_eq]
      rw [hbc_J0, zero_add] at hne
      have hU_lt : finrank K U < n := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq W₀ U
        rw [hsup_WU, hdisj_WU.eq_bot, finrank_top, finrank_bot, add_zero, hW₀_dim] at hadd
        omega
      have hEF_U : EU * FU - FU * EU = HU := by
        apply LinearMap.ext; intro y; apply Subtype.ext
        exact LinearMap.congr_fun hEF y.1
      have hHE_U : HU * EU - EU * HU = (2 : K) • EU := by
        apply LinearMap.ext; intro y; apply Subtype.ext
        exact LinearMap.congr_fun hHE y.1
      have hHF_U : HU * FU - FU * HU = (-2 : K) • FU := by
        apply LinearMap.ext; intro y; apply Subtype.ext
        exact LinearMap.congr_fun hHF y.1
      have hspan_U : ⨆ w ∈ S, LinearMap.ker (HU - (w : K) • (1 : Module.End K U)) = ⊤ := by
        let πU : W →ₗ[K] U := (LinearMap.snd K W₀ U).comp eWU.symm.toLinearMap
        have hπU_H : ∀ x : W, πU (H x) = HU (πU x) := fun x ↦ by
          obtain ⟨⟨a, b⟩, rfl⟩ := eWU.surjective x
          have hHa : H a.1 ∈ W₀ := hW₀_H a.1 a.2
          have hHb : H b.1 ∈ U := hU_H b.1 b.2
          have heq : H (eWU (a, b)) = eWU (⟨H a.1, hHa⟩, ⟨H b.1, hHb⟩) := by
            change H (a.1 + b.1) = H a.1 + H b.1
            exact map_add H a.1 b.1
          change (eWU.symm (H (eWU (a, b)))).2 = HU (eWU.symm (eWU (a, b))).2
          rw [heq, eWU.symm_apply_apply, eWU.symm_apply_apply]; rfl
        rw [eq_top_iff]
        intro y _
        have hy_eq : πU y.1 = y := by
          have heq : y.1 = eWU (0, y) := by
            change y.1 = (0 : W) + y.1
            exact (zero_add y.1).symm
          change (eWU.symm y.1).2 = y
          rw [heq, eWU.symm_apply_apply]
        have hmem_top : y.1 ∈ ⨆ w ∈ S, Vw w := by rw [hspan]; trivial
        have hmap : Submodule.map πU (⨆ w ∈ S, Vw w) ≤
            ⨆ w ∈ S, LinearMap.ker (HU - (w : K) • (1 : Module.End K U)) := by
          rw [Submodule.map_le_iff_le_comap]
          refine iSup_le fun w ↦ iSup_le fun hw ↦ ?_
          intro x hx
          rw [Submodule.mem_comap]
          refine Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw ?_)
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            ← hπU_H x, (hmem_Vw w x).mp hx, map_smul, sub_self]
        exact hmap ⟨y.1, hmem_top, hy_eq⟩
      exact ih (finrank K U) hU_lt rfl EU FU HU hEF_U hHE_U hHF_U S par hpar hspan_U m hne

/-- Helper: characteristic-0 Weyl `sl_2` block parity — if `(E, F, H)` is an `sl_2`-triple on a
finite-dimensional `K`-space `V` whose `H`-eigenspaces span `V` with all integer weights `w ∈ S`
satisfying `w % 2 = par`, then every Jordan block of `1 + E` has size `m` with
`(m : ℤ) % 2 = (par + 1) % 2`. -/
private lemma sl2_block_parity_charZero {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (E F H : Module.End K V)
    (hEF : E * F - F * E = H)
    (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = (-2 : K) • F)
    (S : Finset ℤ) (par : ℤ) (hpar : ∀ w ∈ S, w % 2 = par)
    (hspan : ⨆ w ∈ S, LinearMap.ker (H - (w : K) • (1 : Module.End K V)) = ⊤) :
    ∀ m : ℕ, blockCount (1 + E) m ≠ 0 → (m : ℤ) % 2 = (par + 1) % 2 :=
  sl2_block_parity_charZero_aux (finrank K V) rfl E F H hEF hHE hHF S par hpar hspan

/-- **Solve Theorem 3.1 (Characteristic-0 exterior block parity)**
(`results/half-spin-oddp-solve.md` §3 Theorem 3.1, `f21407e`):
over any field `K` of characteristic `0`, if `L = ⊕_{i : Fin k} J_{d_i}` has every `d_i` even,
then every Jordan block `J_m` of `Λ^r(L)` (`blockCount ≠ 0`) has `m % 2 = (r + 1) % 2`. -/
theorem solve_thm31_charZero_block_parity {k : ℕ} (d : Fin k → ℕ)
    (heven : ∀ i, Even (d i)) (r m : ℕ)
    (hne : blockCount (extMap r (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) m ≠ 0) :
    m % 2 = (r + 1) % 2 := by
  classical
  let L := ∀ i : Fin k, Fin (d i) → K
  let D : ℕ := Finset.univ.sup d + 1
  have hD_pos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hle_D : ∀ i : Fin k, d i ≤ D := fun i ↦
    le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_succ _)
  let E_L : Module.End K L := LinearMap.piMap fun i : Fin k ↦ shift K (d i)
  let F_L : Module.End K L := LinearMap.piMap fun i : Fin k ↦ sl2Lower (K := K) (d i)
  let H_L : Module.End K L := LinearMap.piMap fun i : Fin k ↦ sl2Cartan (K := K) (d i)
  have hEL_D : E_L ^ D = 0 := by
    have hpow : ∀ t : ℕ, E_L ^ t = LinearMap.piMap fun i : Fin k ↦ shift K (d i) ^ t := fun t ↦ by
      induction t with
      | zero => apply LinearMap.ext; intro x; funext i; rfl
      | succ t iht =>
        apply LinearMap.ext; intro x; funext i
        rw [pow_succ', Module.End.mul_apply, iht]
        change shift K (d i) ((shift K (d i) ^ t) (x i)) = _
        rw [← Module.End.mul_apply, ← pow_succ']; rfl
    rw [hpow D]
    apply LinearMap.ext; intro x; funext i
    change (shift K (d i) ^ D) (x i) = 0
    funext t
    rw [shift_pow_apply]
    have hnot : ¬ t.1 + D < d i := by have := hle_D i; omega
    simp [hnot]
  -- Step 1: Conjugate `piMap (jordanBlock ∘ d)` to `expOp E_L D`, so `extMap r` has the same
  -- Jordan type as `1 + derivationExt r E_L`.
  have hconj_pi : ∃ e : L ≃ₗ[K] L,
      ∀ x, e ((LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)) x) = expOp E_L D (e x) := by
    have hchoose := fun i : Fin k ↦ exists_conj_jordanBlock_expOp (L := K) (d i) D (hle_D i)
    choose e_i he_i using hchoose
    refine ⟨LinearEquiv.piCongrRight e_i, fun x ↦ ?_⟩
    funext i
    have hexp_pi : ∀ (y : L), expOp E_L D y i = expOp (shift K (d i)) D (y i) := fun y ↦ by
      have hpow : ∀ t : ℕ, (E_L ^ t) y i = (shift K (d i) ^ t) (y i) := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [pow_succ', Module.End.mul_apply]
          change shift K (d i) ((E_L ^ t) y i) = (shift K (d i) ^ (t + 1)) (y i)
          rw [iht, ← Module.End.mul_apply, ← pow_succ']
      simp only [expOp, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, hpow j]
    change e_i i (jordanBlock K (d i) (x i)) = expOp E_L D (fun j ↦ e_i j (x j)) i
    rw [hexp_pi]
    exact he_i i (x i)
  obtain ⟨eL, heL⟩ := hconj_pi
  have hbc_eq : blockCount (extMap r (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) m =
      blockCount (1 + derivationExt r E_L) m := by
    rw [blockCount_extMap_conj eL heL r m, extMap_expOp r D hEL_D]
    have hder_nilp : derivationExt r E_L ^ (r * D + 1) = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
      have hfac_ne : (((r * D + 1).factorial : K)⁻¹) ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      apply (smul_eq_zero.mp ?_).resolve_left hfac_ne
      rw [derivationExt_pow_div_fact r E_L (r * D + 1) v]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_sum : ∑ i : Fin r, a i = r * D + 1 := (Finset.mem_filter.mp ha).2
      have hex : ∃ i : Fin r, D ≤ a i := by
        by_contra hall; push Not at hall
        have hle : ∑ i : Fin r, a i ≤ ∑ _i : Fin r, D :=
          Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt (hall i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (E_L ^ a i₀) (v i₀) = 0 := by
        rw [show a i₀ = (a i₀ - D) + D by omega, pow_add, hEL_D, mul_zero]; rfl
      rw [(exteriorPower.ιMulti K r).map_coord_zero i₀ h0, smul_zero]
    exact blockCount_expOp_eq_one_add (Nat.succ_le_succ (Nat.zero_le _)) hder_nilp m
  rw [hbc_eq] at hne
  -- Step 2: `(derivationExt r E_L, derivationExt r F_L, derivationExt r H_L)` is an `sl_2`-triple
  -- with all `H_r`-weights congruent to `r mod 2`.
  have hEF_L : E_L * F_L - F_L * E_L = H_L := by
    apply LinearMap.ext; intro x; funext i
    have h := LinearMap.congr_fun (sl2_triple_jordanBlock (K := K) (d i)).1 (x i)
    exact h
  have hHE_L : H_L * E_L - E_L * H_L = (2 : K) • E_L := by
    apply LinearMap.ext; intro x; funext i
    have h := LinearMap.congr_fun (sl2_triple_jordanBlock (K := K) (d i)).2.1 (x i)
    exact h
  have hHF_L : H_L * F_L - F_L * H_L = (-2 : K) • F_L := by
    apply LinearMap.ext; intro x; funext i
    have h := LinearMap.congr_fun (sl2_triple_jordanBlock (K := K) (d i)).2.2 (x i)
    exact h
  have hEF_r : derivationExt r E_L * derivationExt r F_L -
      derivationExt r F_L * derivationExt r E_L = derivationExt r H_L := by
    rw [derivationExt_bracket, hEF_L]
  have hHE_r : derivationExt r H_L * derivationExt r E_L -
      derivationExt r E_L * derivationExt r H_L = (2 : K) • derivationExt r E_L := by
    rw [derivationExt_bracket, hHE_L, derivationExt_smul]
  have hHF_r : derivationExt r H_L * derivationExt r F_L -
      derivationExt r F_L * derivationExt r H_L = (-2 : K) • derivationExt r F_L := by
    rw [derivationExt_bracket, hHF_L, derivationExt_smul]
  -- Basis weights on `⋀^r L` are sums of `r` odd integers, hence `≡ r (mod 2)`.
  let B := Σ i : Fin k, Fin (d i)
  let wt : B → ℤ := fun p ↦ (d p.1 : ℤ) - 1 - 2 * (p.2.1 : ℤ)
  let S : Finset ℤ := Finset.univ.image (fun f : Fin r → B ↦ ∑ t : Fin r, wt (f t))
  have hpar : ∀ w ∈ S, w % 2 = (r : ℤ) % 2 := by
    intro w hw
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
    have hodd : ∀ t : Fin r, wt (f t) % 2 = 1 := fun t ↦ by
      obtain ⟨q, hq⟩ := heven (f t).1
      simp only [wt]; omega
    have hsum_mod : ∀ s : Finset (Fin r), (∑ t ∈ s, wt (f t)) % 2 = (s.card : ℤ) % 2 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ihs =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have := hodd a; omega
    simpa using hsum_mod Finset.univ
  have hspan : ⨆ w ∈ S, LinearMap.ker (derivationExt r H_L - (w : K) • 1) = ⊤ := by
    rw [eq_top_iff, ← exteriorPower.ιMulti_span K r L, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    let eB (p : B) : L := Pi.single p.1 (Pi.single p.2 1)
    have hv_decomp : v = fun t : Fin r ↦ ∑ p : B, (v t p.1 p.2) • eB p := by
      funext t i j
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (⟨i, j⟩ : B)]
      · change v t i j = (v t i j • (Pi.single i (Pi.single j (1 : K)) : L) i) j
        rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro p _ hne
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
        by_cases h1 : p.1 = i
        · cases p with
          | mk pi pj =>
            dsimp only at h1; subst h1
            have h2 : pj ≠ j := fun h ↦ hne (by subst h; rfl)
            simp [eB, Pi.single_eq_of_ne h2.symm]
        · simp [eB, Pi.single_eq_of_ne (Ne.symm h1)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hv_decomp]
    change (exteriorPower.ιMulti K r).toMultilinearMap _ ∈ _
    rw [(exteriorPower.ιMulti K r).toMultilinearMap.map_sum_finset]
    refine Submodule.sum_mem _ fun f _ ↦ ?_
    rw [(exteriorPower.ιMulti K r).toMultilinearMap.map_smul_univ]
    refine Submodule.smul_mem _ _ ?_
    let w : ℤ := ∑ t : Fin r, wt (f t)
    have hwS : w ∈ S := Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩
    refine Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hwS ?_)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero]
    change derivationExt r H_L (exteriorPower.ιMulti K r (fun t ↦ eB (f t))) =
      (w : K) • exteriorPower.ιMulti K r (fun t ↦ eB (f t))
    rw [derivationExt_ιMulti]
    have hH_eB : ∀ p : B, H_L (eB p) = (wt p : K) • eB p := fun p ↦ by
      funext i j
      change sl2Cartan (K := K) (d i) ((Pi.single p.1 (Pi.single p.2 (1 : K)) : L) i) j =
        (wt p : K) * (Pi.single p.1 (Pi.single p.2 (1 : K)) : L) i j
      by_cases h1 : i = p.1
      · subst h1
        simp only [Pi.single_eq_same, sl2Cartan, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h2 : j = p.2
        · subst h2; simp [wt]
        · simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1, sl2Cartan]
    have hterm : ∀ t : Fin r,
        exteriorPower.ιMulti K r (Function.update (fun s ↦ eB (f s)) t (H_L (eB (f t)))) =
        (wt (f t) : K) • exteriorPower.ιMulti K r (fun s ↦ eB (f s)) := fun t ↦ by
      rw [hH_eB (f t), (exteriorPower.ιMulti K r).map_update_smul]
      have hupd : Function.update (fun s ↦ eB (f s)) t (eB (f t)) = fun s ↦ eB (f s) := by
        funext s; by_cases hs : s = t <;> simp [hs]
      rw [hupd]
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_smul]
    simp [w]
  have hres := sl2_block_parity_charZero (derivationExt r E_L) (derivationExt r F_L)
    (derivationExt r H_L) hEF_r hHE_r hHF_r S ((r : ℤ) % 2) hpar hspan m hne
  omega

/-- Helper: finish half-spin separation from `blockCount (extOdd f) 1 = 0`. -/
private lemma charZero_half_spin_sep_aux {L M : Type*} [Field L] [AddCommGroup M] [Module L M]
    [FiniteDimensional L M] {f : Module.End L M} (hf : IsUnipotent f)
    (hpos : 0 < finrank L M) (heven : Even (finrank L M)) (hodd0 : blockCount (extOdd f) 1 = 0) :
    blockCount (extOdd f) 1 = 0 ∧
    2 ≤ blockCount (extEven f) 1 ∧
    ¬ ∃ e : ExtEven L M ≃ₗ[L] ExtOdd L M, ∀ x, e (extEven f x) = extOdd f (e x) := by
  have h2 : 2 ≤ finrank L M := by obtain ⟨t, ht⟩ := heven; omega
  exact ⟨hodd0, n1_extEven_ge_two hf heven h2,
    half_spin_sep_of_n1_extOdd_zero hf heven h2 hodd0⟩

/-- **Solve Theorem 3.1 (Characteristic-0 half-spin separation)**
(`results/half-spin-oddp-solve.md` §3 Theorem 3.1, `f21407e`):
over any field `K` of characteristic `0`, for every very even unipotent `L = ⊕_{i : Fin k} J_{d_i}`
with all `d_i` even and `∃ i, 0 < d i`:
1. `blockCount (extOdd f) 1 = 0`,
2. `2 ≤ blockCount (extEven f) 1`, and
3. `Λ^ev(L)` and `Λ^odd(L)` are not conjugate (`S^+ ≇ S^-`). -/
theorem solve_thm31_charZero_half_spin_sep {k : ℕ} (d : Fin k → ℕ)
    (heven : ∀ i, Even (d i)) (hpos : ∃ i, 0 < d i) :
    let f : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)
    blockCount (extOdd f) 1 = 0 ∧
    2 ≤ blockCount (extEven f) 1 ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K]
            ExtOdd K (∀ i : Fin k, Fin (d i) → K),
        ∀ x, e (extEven f x) = extOdd f (e x) := by
  dsimp only
  have hodd0 : blockCount (extOdd (LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i))) 1 = 0 := by
    rw [extOdd, blockCount_piMap]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_contra hne
    have hpar := solve_thm31_charZero_block_parity d heven r.1.1 1 hne
    obtain ⟨t, ht⟩ := r.2
    omega
  set f : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
    LinearMap.piMap fun i : Fin k ↦ jordanBlock K (d i)
  have hfin_pos : 0 < finrank K (∀ i : Fin k, Fin (d i) → K) := by
    obtain ⟨i₀, hi₀⟩ := hpos
    rw [Module.finrank_pi_fintype]
    have hle : finrank K (Fin (d i₀) → K) ≤ ∑ i : Fin k, finrank K (Fin (d i) → K) :=
      Finset.single_le_sum (f := fun i : Fin k ↦ finrank K (Fin (d i) → K))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    rw [Module.finrank_fin_fun] at hle
    omega
  have hfin_even : Even (finrank K (∀ i : Fin k, Fin (d i) → K)) := by
    rw [Module.finrank_pi_fintype]
    have hsum : ∑ i : Fin k, finrank K (Fin (d i) → K) = ∑ i : Fin k, d i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Module.finrank_fin_fun]
    rw [hsum]
    have hev_sum : ∀ s : Finset (Fin k), Even (∑ i ∈ s, d i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => exact Even.zero
      | insert a t hat ih =>
        rw [Finset.sum_insert hat]
        exact (heven a).add ih
    exact hev_sum Finset.univ
  have hf_unip : IsUnipotent f := by
    let N : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i : Fin k ↦ shift K (d i)
    have hsub : f - 1 = N := by
      apply LinearMap.ext; intro x; funext i
      change jordanBlock K (d i) (x i) - x i = shift K (d i) (x i)
      simp [jordanBlock]
    have hpi_pow : ∀ m : ℕ, N ^ m = LinearMap.piMap fun j : Fin k ↦ shift K (d j) ^ m := by
      intro m
      induction m with
      | zero => apply LinearMap.ext; intro x; funext j; rfl
      | succ m ihm =>
        apply LinearMap.ext; intro x; funext j
        rw [pow_succ', Module.End.mul_apply, ihm]
        change shift K (d j) ((shift K (d j) ^ m) (x j)) = _
        rw [← Module.End.mul_apply, ← pow_succ']
        rfl
    let Mmax := Finset.univ.sup d
    rw [IsUnipotent, hsub]
    refine ⟨Mmax, ?_⟩
    rw [hpi_pow Mmax]
    apply LinearMap.ext; intro x; funext j
    have hle : d j ≤ Mmax := Finset.le_sup (Finset.mem_univ j)
    have hsh : shift K (d j) ^ Mmax = 0 := by
      apply LinearMap.ext; intro v; funext t
      rw [shift_pow_apply]
      have hnot : ¬ t.1 + Mmax < d j := by omega
      simp [hnot]
    change (shift K (d j) ^ Mmax) (x j) = 0
    rw [hsh]; rfl
  exact charZero_half_spin_sep_aux hf_unip hfin_pos hfin_even hodd0

end CharZeroHalfSpin

section ConnectingMapAndExpAction

variable {K : Type*} [Field K]

/-- Helper: if `|S| > finrank K (LinearMap.range E)` then `ιMulti K r` vanishes whenever `S` entries
lie in `LinearMap.range E`. -/
private lemma ιMulti_eq_zero_of_card_gt_finrank_range {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (r : ℕ) {E : Module.End K V} (v : Fin r → V)
    (S : Finset (Fin r)) (hS : finrank K (LinearMap.range E) < S.card) :
    exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) = 0 := by
  classical
  let w : Fin r → V := fun i ↦ if i ∈ S then E (v i) else v i
  let fS : S → LinearMap.range E := fun i ↦ ⟨E (v i.1), ⟨v i.1, rfl⟩⟩
  have hnotlin : ¬ LinearIndependent K fS := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnotlin
  obtain ⟨c, hcsum, ⟨i₀, hi₀⟩⟩ := hnotlin
  have hw_sum : ∑ i : S, c i • w i.1 = 0 := by
    have hval := congrArg Subtype.val hcsum
    simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    convert hval using 2 with i
    simp [w, fS, i.2]
  have hwi₀ : w i₀.1 = ∑ i ∈ Finset.univ.erase i₀, (-(c i₀)⁻¹ * c i) • w i.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hw_sum
    have h1 : c i₀ • w i₀.1 = -(∑ i ∈ Finset.univ.erase i₀, c i • w i.1) :=
      eq_neg_of_add_eq_zero_left hw_sum
    have h2 := congrArg ((c i₀)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hi₀, one_smul, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, neg_mul, neg_smul]
  have hupd : w = Function.update w i₀.1
      (∑ i ∈ Finset.univ.erase i₀, (-(c i₀)⁻¹ * c i) • w i.1) := by
    funext j
    by_cases hji : j = i₀.1
    · subst hji; rw [Function.update_self, hwi₀]
    · rw [Function.update_of_ne hji]
  change exteriorPower.ιMulti K r w = 0
  rw [hupd, (exteriorPower.ιMulti K r).map_update_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [(exteriorPower.ιMulti K r).map_update_smul]
  have hne : i.1 ≠ i₀.1 := fun h ↦ (Finset.ne_of_mem_erase hi) (Subtype.ext h)
  have heq : Function.update w i₀.1 (w i.1) i₀.1 = Function.update w i₀.1 (w i.1) i.1 := by
    rw [Function.update_self, Function.update_of_ne hne]
  rw [(exteriorPower.ιMulti K r).map_eq_zero_of_eq _ heq hne.symm, smul_zero]

/-- Helper: `exteriorPower.map` preserves the exterior wedge product. -/
private lemma exteriorPower_map_wedge {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (r s : ℕ)
    (a : ⋀[K]^r V) (b : ⋀[K]^s V) :
    exteriorPower.wedge K W r s (exteriorPower.map r f a) (exteriorPower.map s f b) =
      exteriorPower.map (r + s) f (exteriorPower.wedge K V r s a b) := by
  let L₁ := LinearMap.mk₂ K
    (fun a b ↦ exteriorPower.wedge K W r s (exteriorPower.map r f a) (exteriorPower.map s f b))
    (fun a₁ a₂ b ↦ by simp [map_add])
    (fun c a b ↦ by simp [map_smul])
    (fun a b₁ b₂ ↦ by simp [map_add])
    (fun c a b ↦ by simp [map_smul])
  let L₂ := LinearMap.mk₂ K
    (fun a b ↦ exteriorPower.map (r + s) f (exteriorPower.wedge K V r s a b))
    (fun a₁ a₂ b ↦ by simp [map_add])
    (fun c a b ↦ by simp [map_smul])
    (fun a b₁ b₂ ↦ by simp [map_add])
    (fun c a b ↦ by simp [map_smul])
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f₁
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f₂
    change exteriorPower.wedge K W r s
        (exteriorPower.map r f (exteriorPower.ιMulti K r f₁))
        (exteriorPower.map s f (exteriorPower.ιMulti K s f₂)) =
      exteriorPower.map (r + s) f
        (exteriorPower.wedge K V r s (exteriorPower.ιMulti K r f₁) (exteriorPower.ιMulti K s f₂))
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
      exteriorPower.wedge_ιMulti, exteriorPower.wedge_ιMulti, exteriorPower.map_apply_ιMulti]
    congr 1; funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  exact LinearMap.congr_fun (LinearMap.congr_fun heq a) b

/-- Helper: moving a single vector `e` past an `r`-form gives sign `(-1)^r`. -/
private lemma exteriorPower_wedge_cons_comm {V : Type*} [AddCommGroup V] [Module K V]
    (e : V) (r s : ℕ) (a : ⋀[K]^r V) (b : ⋀[K]^s V) :
    let eW (k : ℕ) : (⋀[K]^k V) →ₗ[K] (⋀[K]^(k + 1) V) :=
      (LinearEquiv.ofEq _ _ (congrArg (fun m ↦ ⋀[K]^m V) (Nat.add_comm 1 k))).toLinearMap.comp
        ((exteriorPower.wedge K V 1 k) (exteriorPower.ιMulti K 1 fun _ ↦ e))
    exteriorPower.wedge K V r (s + 1) a (eW s b) =
      ((-1 : K) ^ r) •
        (LinearEquiv.ofEq _ _ (congrArg (fun m ↦ ⋀[K]^m V)
          (by omega : (r + s) + 1 = r + (s + 1)))).toLinearMap
          (eW (r + s) (exteriorPower.wedge K V r s a b)) := by
  dsimp only
  let eW (k : ℕ) : (⋀[K]^k V) →ₗ[K] (⋀[K]^(k + 1) V) :=
    (LinearEquiv.ofEq _ _ (congrArg (fun m ↦ ⋀[K]^m V) (Nat.add_comm 1 k))).toLinearMap.comp
      ((exteriorPower.wedge K V 1 k) (exteriorPower.ιMulti K 1 fun _ ↦ e))
  have heW_ι : ∀ (k : ℕ) (f : Fin k → V),
      eW k (exteriorPower.ιMulti K k f) = exteriorPower.ιMulti K (k + 1) (Fin.cons e f) := by
    intro k f
    simp only [eW, LinearMap.comp_apply, exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe]
    rw [exteriorPower_ofEq_ιMulti (Nat.add_comm 1 k)]
    congr 1; funext i
    refine Fin.cases ?_ ?_ i
    · change Fin.append (fun _ : Fin 1 ↦ e) f (Fin.castAdd k 0) = e
      simp [Fin.append_left]
    · intro j
      have hce : Fin.cast (Nat.add_comm 1 k).symm j.succ = Fin.natAdd 1 j := by
        ext; simp; omega
      change Fin.append (fun _ : Fin 1 ↦ e) f (Fin.cast _ j.succ) = f j
      rw [hce, Fin.append_right]
  let L₁ := LinearMap.mk₂ K
    (fun a b ↦ exteriorPower.wedge K V r (s + 1) a (eW s b))
    (fun a₁ a₂ b ↦ by simp [map_add])
    (fun c a b ↦ by simp [map_smul])
    (fun a b₁ b₂ ↦ by simp [map_add])
    (fun c a b ↦ by simp [map_smul])
  let L₂ := LinearMap.mk₂ K
    (fun a b ↦ ((-1 : K) ^ r) •
      (LinearEquiv.ofEq _ _ (congrArg (fun m ↦ ⋀[K]^m V)
        (by omega : (r + s) + 1 = r + (s + 1)))).toLinearMap
        (eW (r + s) (exteriorPower.wedge K V r s a b)))
    (fun a₁ a₂ b ↦ by simp [map_add])
    (fun c a b ↦ by rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_comm])
    (fun a b₁ b₂ ↦ by simp [map_add])
    (fun c a b ↦ by rw [map_smul, map_smul, map_smul, smul_comm])
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f₁
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f₂
    change exteriorPower.wedge K V r (s + 1)
        (exteriorPower.ιMulti K r f₁) (eW s (exteriorPower.ιMulti K s f₂)) =
      ((-1 : K) ^ r) •
        (LinearEquiv.ofEq _ _ (congrArg (fun m ↦ ⋀[K]^m V)
          (by omega : (r + s) + 1 = r + (s + 1)))).toLinearMap
          (eW (r + s) (exteriorPower.wedge K V r s
            (exteriorPower.ιMulti K r f₁) (exteriorPower.ιMulti K s f₂)))
    rw [heW_ι, exteriorPower.wedge_ιMulti, exteriorPower.wedge_ιMulti, heW_ι,
      LinearEquiv.coe_coe, exteriorPower_ofEq_ιMulti (by omega : (r + s) + 1 = r + (s + 1))]
    let σ : Equiv.Perm (Fin (r + (s + 1))) := finShiftCycle 0 r (by omega)
    have hcomp :
        (Fin.cons e (Fin.append f₁ f₂) ∘
          Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm) ∘ σ =
        Fin.append f₁ (Fin.cons e f₂) := by
      funext t
      simp only [Function.comp_apply]
      have hσ := finShiftCycle_apply 0 r (by omega) t
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add] at hσ
      by_cases h1 : t.1 < r
      · have hst : (σ t).1 = t.1 + 1 := by simpa [h1] using hσ
        have hct : Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm (σ t) =
            (⟨t.1, by omega⟩ : Fin (r + s)).succ := Fin.ext (by simp [hst])
        have ht_eq : t = Fin.castAdd (s + 1) ⟨t.1, h1⟩ := Fin.ext rfl
        have hca : (⟨t.1, by omega⟩ : Fin (r + s)) = Fin.castAdd s ⟨t.1, h1⟩ := Fin.ext rfl
        rw [hct, Fin.cons_succ, hca, Fin.append_left]
        conv_rhs => rw [ht_eq]
        rw [Fin.append_left]
      · by_cases h2 : t.1 = r
        · have hst : (σ t).1 = 0 := by simpa [h1, h2] using hσ
          have hct : Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm (σ t) = 0 :=
            Fin.ext (by simp [hst])
          have ht_eq : t = Fin.natAdd r (0 : Fin (s + 1)) := Fin.ext (by simp [h2])
          rw [hct, Fin.cons_zero]
          conv_rhs => rw [ht_eq]
          rw [Fin.append_right, Fin.cons_zero]
        · have hst : (σ t).1 = t.1 := by simpa [h1, h2] using hσ
          have hgt : r < t.1 := by omega
          have hct : Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm (σ t) =
              (⟨t.1 - 1, by omega⟩ : Fin (r + s)).succ := Fin.ext (by simp [hst]; omega)
          have hna : (⟨t.1 - 1, by omega⟩ : Fin (r + s)) =
              Fin.natAdd r ⟨t.1 - r - 1, by omega⟩ := Fin.ext (by simp; omega)
          have ht_eq : t = Fin.natAdd r (⟨t.1 - r - 1, by omega⟩ : Fin s).succ :=
            Fin.ext (by simp; omega)
          rw [hct, Fin.cons_succ, hna, Fin.append_right]
          conv_rhs => rw [ht_eq]
          rw [Fin.append_right, Fin.cons_succ]
    have hperm := (exteriorPower.ιMulti K (r + (s + 1))).map_perm
      (Fin.cons e (Fin.append f₁ f₂) ∘ Fin.cast (by omega : (r + s) + 1 = r + (s + 1)).symm) σ
    rw [hcomp] at hperm
    rw [hperm, Units.smul_def, finShiftCycle_sign 0 r (by omega), ← Int.cast_smul_eq_zsmul K]
    simp
  exact LinearMap.congr_fun (LinearMap.congr_fun heq a) b

/-- Helper: two nilpotent-type operators with identical kernels and ranges of all powers induce
conjugate bottom-layer actions for any commuting operator `x`. -/
private lemma blockCount_bottomLayerMap_of_eq_ker_range {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {D₁ D₂ x : Module.End K M}
    (h1 : Commute D₁ x) (h2 : Commute D₂ x)
    (hker : ∀ n : ℕ, LinearMap.ker (D₁ ^ n) = LinearMap.ker (D₂ ^ n))
    (hrange : ∀ n : ℕ, LinearMap.range (D₁ ^ n) = LinearMap.range (D₂ ^ n)) (c m : ℕ) :
    blockCount (bottomLayerMap D₁ x h1 c) m = blockCount (bottomLayerMap D₂ x h2 c) m := by
  have hker1 : LinearMap.ker D₁ = LinearMap.ker D₂ := by simpa using hker 1
  have htop_eq : layerNum D₁ c = layerNum D₂ c := by
    simp only [layerNum, hker1, hrange]
  let eTop : layerNum D₁ c ≃ₗ[K] layerNum D₂ c := LinearEquiv.ofEq _ _ htop_eq
  let eLayer : BottomLayer D₁ c ≃ₗ[K] BottomLayer D₂ c :=
    LinearEquiv.ofLinearMap
      (Submodule.liftQ _ ((layerDen D₂ c).mkQ.comp eTop.toLinearMap) (by
        intro z hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        simpa [layerDen, eTop, hker1, hrange] using hz))
      (Submodule.liftQ _ ((layerDen D₁ c).mkQ.comp eTop.symm.toLinearMap) (by
        intro z hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        simpa [layerDen, eTop, hker1, hrange] using hz))
      (by
        apply Submodule.linearMap_qext; apply LinearMap.ext; intro z
        change Submodule.Quotient.mk (eTop (eTop.symm z)) = Submodule.Quotient.mk z
        rw [eTop.apply_symm_apply])
      (by
        apply Submodule.linearMap_qext; apply LinearMap.ext; intro z
        change Submodule.Quotient.mk (eTop.symm (eTop z)) = Submodule.Quotient.mk z
        rw [eTop.symm_apply_apply])
  refine OddPBarrier.blockCount_conj' _ _ eLayer (fun z ↦ ?_) m
  induction z using Submodule.Quotient.induction_on with
  | H y => rfl

/-- Helper: `1 ≤ blockCount (extMap r u) 1` from a `u`-invariant `x` pairing nontrivially with a
`u`-invariant complementary form `vtilde` in top degree `r + t = dim V`. -/
private lemma one_le_blockCount_extMap_one_of_wedge_ne {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {u : Module.End K V} (hu : IsUnipotent u) {r t : ℕ}
    (hrt : r + t = finrank K V) (x : ⋀[K]^r V) (vtilde : ⋀[K]^t V)
    (hx : extMap r u x = x) (hvt : extMap t u vtilde = vtilde)
    (hwedge_ne : exteriorPower.wedge K V r t x vtilde ≠ 0) :
    1 ≤ blockCount (extMap r u) 1 := by
  have hdet1 : extMap (r + t) u = 1 := by
    let eEq := LinearEquiv.ofEq (⋀[K]^(finrank K V) V) (⋀[K]^(r + t) V)
      (congrArg (fun k ↦ ⋀[K]^k V) hrt.symm)
    apply LinearMap.ext; intro z
    have hz := extMap_ofEq hrt.symm u (eEq.symm z)
    rw [extMap_finrank_eq_one hu, Module.End.one_apply] at hz
    change extMap (r + t) u (eEq (eEq.symm z)) = eEq (eEq.symm z) at hz
    rwa [eEq.apply_symm_apply] at hz
  have hnot_im : x ∉ LinearMap.range (extMap r u - 1) := by
    rintro ⟨y, hy⟩
    have h0 : exteriorPower.wedge K V r t x vtilde = 0 := by
      rw [← hy, LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply]
      have huw : exteriorPower.wedge K V r t (extMap r u y) (extMap t u vtilde) =
          extMap (r + t) u (exteriorPower.wedge K V r t y vtilde) :=
        exteriorPower_map_wedge u r t y vtilde
      rw [hdet1, Module.End.one_apply, hvt] at huw
      rw [huw, sub_self]
    exact hwedge_ne h0
  have hlt : finrank K (↥(LinearMap.ker (extMap r u - 1) ⊓ LinearMap.range (extMap r u - 1))) <
      finrank K (↥(LinearMap.ker (extMap r u - 1))) := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left ?_)
    intro heq
    have hmem : x ∈ LinearMap.ker (extMap r u - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hx, sub_self]
    rw [← heq] at hmem
    exact hnot_im hmem.2
  have hbc1 : blockCount (extMap r u) 1 =
      finrank K (↥(LinearMap.ker (extMap r u - 1))) -
      finrank K (↥(LinearMap.ker (extMap r u - 1) ⊓ LinearMap.range (extMap r u - 1))) := by
    have h1 := rankSeq_sub_succ_eq_finrank_ker_inf_range (extMap r u) 0
    have h2 := rankSeq_sub_succ_eq_finrank_ker_inf_range (extMap r u) 1
    have hrg0 : LinearMap.range ((extMap r u - 1) ^ 0) = ⊤ :=
      LinearMap.range_eq_top.mpr fun y ↦ ⟨y, rfl⟩
    rw [hrg0, inf_top_eq] at h1
    rw [pow_one] at h2
    rw [blockCount, h1, h2]
  omega

/-- Helper: decomposition of `⋀^(k + 1)(K^d)` into `e_top ∧ ⋀^k(K^(d-1))` and `⋀^(k+1)(K^(d-1))`. -/
private lemma prop81_decomp_ext {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    let topIdx : Fin d := ⟨d - 1, by omega⟩
    let incl : (Fin (d - 1) → K) →ₗ[K] (Fin d → K) :=
      { toFun := fun v i ↦ if h : i.1 < d - 1 then v ⟨i.1, h⟩ else 0
        map_add' := fun v w ↦ by funext i; by_cases h : i.1 < d - 1 <;> simp [h]
        map_smul' := fun c v ↦ by funext i; by_cases h : i.1 < d - 1 <;> simp [h] }
    let eTop : Fin d → K := Pi.single topIdx 1
    let eTopWedge : (⋀[K]^k (Fin (d - 1) → K)) →ₗ[K] (⋀[K]^(k + 1) (Fin d → K)) :=
      ((LinearEquiv.ofEq _ _ (congrArg (fun m ↦ ⋀[K]^m (Fin d → K))
          (Nat.add_comm 1 k))).toLinearMap.comp
        ((exteriorPower.wedge K (Fin d → K) 1 k)
          (exteriorPower.ιMulti K 1 fun _ ↦ eTop))).comp (exteriorPower.map k incl)
    ∀ z : ⋀[K]^(k + 1) (Fin d → K),
      ∃ (v : ⋀[K]^k (Fin (d - 1) → K)) (w : ⋀[K]^(k + 1) (Fin (d - 1) → K)),
        z = eTopWedge v + exteriorPower.map (k + 1) incl w := by
  dsimp only
  let topIdx : Fin d := ⟨d - 1, by omega⟩
  let φ : (Fin d → K) →ₗ[K] K := LinearMap.proj topIdx
  let incl : (Fin (d - 1) → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun v i ↦ if h : i.1 < d - 1 then v ⟨i.1, h⟩ else 0
      map_add' := fun v w ↦ by funext i; by_cases h : i.1 < d - 1 <;> simp [h]
      map_smul' := fun c v ↦ by funext i; by_cases h : i.1 < d - 1 <;> simp [h] }
  let projL' : (Fin d → K) →ₗ[K] (Fin (d - 1) → K) :=
    { toFun := fun v i ↦ v ⟨i.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eTop : Fin d → K := Pi.single topIdx 1
  let eTopWedge : (⋀[K]^k (Fin (d - 1) → K)) →ₗ[K] (⋀[K]^(k + 1) (Fin d → K)) :=
    ((LinearEquiv.ofEq _ _ (congrArg (fun m ↦ ⋀[K]^m (Fin d → K))
        (Nat.add_comm 1 k))).toLinearMap.comp
      ((exteriorPower.wedge K (Fin d → K) 1 k)
        (exteriorPower.ιMulti K 1 fun _ ↦ eTop))).comp (exteriorPower.map k incl)
  have hdecomp_vec : ∀ z : Fin d → K, z = φ z • eTop + incl (projL' z) := fun z ↦ by
    funext i
    by_cases hi : i.1 < d - 1
    · have hne : i ≠ topIdx := fun h ↦ by have := congrArg Fin.val h; simp [topIdx] at this; omega
      simp [eTop, incl, projL', hi, Pi.single_eq_of_ne hne]
    · have heq : i = topIdx := Fin.ext (by simp [topIdx]; omega)
      subst heq
      simp [φ, eTop, incl, hi]
  have heTopWedge_ιMulti : ∀ f : Fin k → Fin (d - 1) → K,
      eTopWedge (exteriorPower.ιMulti K k f) =
        exteriorPower.ιMulti K (k + 1) (Fin.cons eTop (incl ∘ f)) := by
    intro f
    simp only [eTopWedge, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
      exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe]
    rw [exteriorPower_ofEq_ιMulti (Nat.add_comm 1 k)]
    congr 1; funext i
    refine Fin.cases ?_ ?_ i
    · change Fin.append (fun _ : Fin 1 ↦ eTop) (incl ∘ f) (Fin.castAdd k 0) = eTop
      simp [Fin.append_left]
    · intro j
      have hcast_eq : Fin.cast (Nat.add_comm 1 k).symm j.succ = Fin.natAdd 1 j := by
        ext; simp; omega
      change Fin.append (fun _ : Fin 1 ↦ eTop) (incl ∘ f) (Fin.cast _ j.succ) = incl (f j)
      rw [hcast_eq, Fin.append_right]
      rfl
  intro z
  have hspan : ∀ z ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K (k + 1) (M := Fin d → K))),
      ∃ (v : ⋀[K]^k (Fin (d - 1) → K)) (w : ⋀[K]^(k + 1) (Fin (d - 1) → K)),
        z = eTopWedge v + exteriorPower.map (k + 1) incl w := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨f, rfl⟩
      have hf : f = (fun i ↦ φ (f i) • eTop) + (fun i ↦ incl (projL' (f i))) :=
        funext fun i ↦ hdecomp_vec (f i)
      have hexp_add : exteriorPower.ιMulti K (k + 1) f =
          ∑ S : Finset (Fin (k + 1)), exteriorPower.ιMulti K (k + 1)
            (fun i ↦ if i ∈ S then φ (f i) • eTop else incl (projL' (f i))) := by
        conv_lhs => rw [hf]
        have hm := (exteriorPower.ιMulti K (k + 1)).toMultilinearMap.map_add_univ
          (fun i ↦ φ (f i) • eTop) (fun i ↦ incl (projL' (f i)))
        refine hm.trans (Finset.sum_congr rfl fun S _ ↦ ?_)
        congr 1
      rw [hexp_add]
      have hsum_mem : ∀ (T : Finset (Finset (Fin (k + 1)))),
          ∃ (v : ⋀[K]^k (Fin (d - 1) → K)) (w : ⋀[K]^(k + 1) (Fin (d - 1) → K)),
            (∑ S ∈ T, exteriorPower.ιMulti K (k + 1)
              (fun i ↦ if i ∈ S then φ (f i) • eTop else incl (projL' (f i)))) =
            eTopWedge v + exteriorPower.map (k + 1) incl w := by
        intro T
        classical
        induction T using Finset.induction_on with
        | empty => exact ⟨0, 0, by simp⟩
        | insert S T' hST ih =>
          obtain ⟨v', w', hih⟩ := ih
          rw [Finset.sum_insert hST, hih]
          by_cases h0 : S.card = 0
          · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
            subst hSe
            refine ⟨v', w' + exteriorPower.ιMulti K (k + 1) (projL' ∘ f), ?_⟩
            simp only [Finset.notMem_empty, ↓reduceIte, map_add, exteriorPower.map_apply_ιMulti]
            have hfun : (fun i ↦ incl (projL' (f i))) = incl ∘ (projL' ∘ f) := rfl
            rw [hfun]; abel
          · by_cases h1 : S.card = 1
            · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
              have hperm_eq : exteriorPower.ιMulti K (k + 1)
                  (fun i ↦ if i ∈ ({a} : Finset (Fin (k + 1))) then φ (f i) • eTop
                    else incl (projL' (f i))) =
                  ((-1 : K) ^ a.1 * φ (f a)) •
                    eTopWedge (exteriorPower.ιMulti K k (projL' ∘ f ∘ a.succAbove)) := by
                rw [heTopWedge_ιMulti]
                let u0 : Fin (k + 1) → Fin d → K :=
                  fun i ↦ if i = a then eTop else incl (projL' (f i))
                have hupd_a : (fun i ↦ if i ∈ ({a} : Finset (Fin (k + 1))) then φ (f i) • eTop
                      else incl (projL' (f i))) =
                    Function.update u0 a (φ (f a) • eTop) := by
                  funext i
                  by_cases hi : i = a
                  · subst hi; simp [u0]
                  · simp [u0, hi]
                have hu0_upd : Function.update u0 a eTop = u0 := by
                  funext i; by_cases hi : i = a <;> simp [u0, hi]
                rw [hupd_a, (exteriorPower.ιMulti K (k + 1)).map_update_smul, hu0_upd]
                let σ : Equiv.Perm (Fin (k + 1)) := finShiftCycle 0 a.1 (by omega)
                have hcomp_σ : Fin.cons eTop (incl ∘ (projL' ∘ f ∘ a.succAbove)) ∘ σ = u0 := by
                  funext t
                  simp only [Function.comp_apply, u0]
                  have hσ := finShiftCycle_apply 0 a.1 (by omega) t
                  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add] at hσ
                  by_cases ht1 : t.1 < a.1
                  · have hst : σ t = (⟨t.1, by omega⟩ : Fin k).succ :=
                      Fin.ext (by simpa [ht1] using hσ)
                    have hne : t ≠ a := fun h ↦ by subst h; omega
                    have hlt_a : (⟨t.1, by omega⟩ : Fin k).castSucc < a := ht1
                    rw [hst, Fin.cons_succ]
                    simp only [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ hlt_a,
                      hne, ↓reduceIte]
                    rfl
                  · by_cases ht2 : t.1 = a.1
                    · have hta : t = a := Fin.ext ht2
                      have hst : σ t = 0 := Fin.ext (by simpa [ht1, ht2] using hσ)
                      rw [hst, Fin.cons_zero]
                      simp [hta]
                    · have hgt : a.1 < t.1 := by omega
                      have hne : t ≠ a := fun h ↦ ht2 (congrArg Fin.val h)
                      have hst : σ t = (⟨t.1 - 1, by omega⟩ : Fin k).succ :=
                        Fin.ext (by
                          change (finShiftCycle 0 a.1 (by omega) t).1 = t.1 - 1 + 1
                          rw [hσ]; simp only [ht1, ht2, ↓reduceIte]; omega)
                      have hge_a : a ≤ (⟨t.1 - 1, by omega⟩ : Fin k).castSucc := by
                        change a.1 ≤ t.1 - 1; omega
                      have hsucc_eq : (⟨t.1 - 1, by omega⟩ : Fin k).succ = t :=
                        Fin.ext (by simp; omega)
                      rw [hst, Fin.cons_succ]
                      simp only [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ hge_a,
                        hsucc_eq, hne, ↓reduceIte]
                have hperm := (exteriorPower.ιMulti K (k + 1)).map_perm
                  (Fin.cons eTop (incl ∘ (projL' ∘ f ∘ a.succAbove))) σ
                rw [hcomp_σ] at hperm
                rw [hperm, Units.smul_def, finShiftCycle_sign 0 a.1 (by omega),
                  ← Int.cast_smul_eq_zsmul K, smul_smul, mul_comm]
                simp
              refine ⟨v' + ((-1 : K) ^ a.1 * φ (f a)) •
                  exteriorPower.ιMulti K k (projL' ∘ f ∘ a.succAbove), w', ?_⟩
              rw [hperm_eq, map_add, map_smul]; abel
            · have hge2 : 2 ≤ S.card := by omega
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
              have hvec : exteriorPower.ιMulti K (k + 1)
                  (fun i ↦ if i ∈ S then φ (f i) • eTop else incl (projL' (f i))) = 0 := by
                let uvec := fun i : Fin (k + 1) ↦
                  if i ∈ S then φ (f i) • eTop else incl (projL' (f i))
                have hu1 : uvec = Function.update uvec a (φ (f a) • eTop) := by
                  funext i; by_cases hi : i = a <;> simp [uvec, hi, ha]
                have hu2 : Function.update uvec a eTop =
                    Function.update (Function.update uvec a eTop) b (φ (f b) • eTop) := by
                  funext i
                  by_cases h1 : i = b
                  · subst h1; simp [Function.update_of_ne hab.symm, uvec, hb]
                  · simp [Function.update_of_ne h1]
                change exteriorPower.ιMulti K (k + 1) uvec = 0
                rw [hu1, (exteriorPower.ιMulti K (k + 1)).map_update_smul, hu2,
                  (exteriorPower.ιMulti K (k + 1)).map_update_smul]
                have heq : Function.update (Function.update uvec a eTop) b eTop a =
                    Function.update (Function.update uvec a eTop) b eTop b := by
                  rw [Function.update_self, Function.update_of_ne hab, Function.update_self]
                rw [(exteriorPower.ιMulti K (k + 1)).map_eq_zero_of_eq _ heq hab,
                  smul_zero, smul_zero]
              rw [hvec, zero_add]
              exact ⟨v', w', rfl⟩
      exact hsum_mem Finset.univ
    · exact ⟨0, 0, by simp⟩
    · rintro _ _ _ _ ⟨v₁, w₁, rfl⟩ ⟨v₂, w₂, rfl⟩
      exact ⟨v₁ + v₂, w₁ + w₂, by rw [map_add, map_add]; abel⟩
    · rintro c _ _ ⟨v, w, rfl⟩
      exact ⟨c • v, c • w, by rw [map_smul, map_smul, smul_add]⟩
  exact hspan z (by rw [exteriorPower.ιMulti_span]; trivial)

/-- **n1-contra Proposition 8.1 (Connecting-map mechanism for `J_1` in `Λ^odd(J_d)`)**
(`results/half-spin-oddp-n1-contra.md` §8.1 Prop 8.1, `632c10a`):
for `d ≥ 2`, `L = K^d` with `u = jordanBlock K d`, invariant functional `φ = proj (d - 1)`,
hyperplane `L' = ker φ ≃ K^{d - 1}`, `e_top = Pi.single (d - 1) 1`, and `g = (u - 1) e_top ∈ L'`:
1. `(a)` `Λ(L')` is isotropic for the degree-`d` wedge pairing (vanishing of `Λ^d(L')`).
2. `(b)` An invariant `v ∈ ker (extMap s u' - 1)` lifts to `ṽ ∈ ker (extMap (s + 1) u - 1)`
   with `extContract φ s ṽ = ι(v)` iff `g ∧ v ∈ im (extMap (s + 1) u' - 1)`.
3. `(c)–(d)` If such an invariant `v ∈ (Λ^s L')^G` lifts and pairs nontrivially with some
   `x ∈ (Λ^r L')^G` (`r + s = d - 1`, `x ∧ v ≠ 0` in `Λ^{d - 1} L'`), then `x ∧ ṽ ≠ 0` in
   `Λ^d L`, so `1 ≤ blockCount (extMap r u) 1`. -/
theorem n1_contra_prop81_connecting_map {d : ℕ} (hd : 2 ≤ d) (s : ℕ) :
    let u := jordanBlock K d
    let φ : (Fin d → K) →ₗ[K] K := LinearMap.proj (⟨d - 1, by omega⟩ : Fin d)
    let incl : (Fin (d - 1) → K) →ₗ[K] (Fin d → K) :=
      { toFun := fun v i ↦ if h : i.1 < d - 1 then v ⟨i.1, h⟩ else 0
        map_add' := fun v w ↦ by
          funext i; by_cases h : i.1 < d - 1 <;> simp [h]
        map_smul' := fun c v ↦ by
          funext i; by_cases h : i.1 < d - 1 <;> simp [h] }
    let u' := jordanBlock K (d - 1)
    let g : Fin (d - 1) → K := Pi.single ⟨d - 2, by omega⟩ 1
    let gWedge (v : ⋀[K]^s (Fin (d - 1) → K)) : ⋀[K]^(s + 1) (Fin (d - 1) → K) :=
      (LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k (Fin (d - 1) → K))
        (Nat.add_comm 1 s))).toLinearMap
        (exteriorPower.wedge K (Fin (d - 1) → K) 1 s (exteriorPower.ιMulti K 1 fun _ ↦ g) v)
    (∀ x y : ⋀[K]^d (Fin (d - 1) → K), x = y) ∧
    (∀ v : ⋀[K]^s (Fin (d - 1) → K), (extMap s u' - 1) v = 0 →
      ((∃ vtilde : ⋀[K]^(s + 1) (Fin d → K),
          (extMap (s + 1) u - 1) vtilde = 0 ∧
          extContract φ s vtilde = exteriorPower.map s incl v) ↔
        gWedge v ∈ LinearMap.range (extMap (s + 1) u' - 1))) ∧
    (∀ (r : ℕ) (hrs : r + s = d - 1)
      (v : ⋀[K]^s (Fin (d - 1) → K)) (x : ⋀[K]^r (Fin (d - 1) → K)),
      (extMap s u' - 1) v = 0 →
      (extMap r u' - 1) x = 0 →
      gWedge v ∈ LinearMap.range (extMap (s + 1) u' - 1) →
      exteriorPower.wedge K (Fin (d - 1) → K) r s x v ≠ 0 →
      1 ≤ blockCount (extMap r u) 1) := by
  dsimp only
  let u := jordanBlock K d
  let topIdx : Fin d := ⟨d - 1, by omega⟩
  let φ : (Fin d → K) →ₗ[K] K := LinearMap.proj topIdx
  let incl : (Fin (d - 1) → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun v i ↦ if h : i.1 < d - 1 then v ⟨i.1, h⟩ else 0
      map_add' := fun v w ↦ by funext i; by_cases h : i.1 < d - 1 <;> simp [h]
      map_smul' := fun c v ↦ by funext i; by_cases h : i.1 < d - 1 <;> simp [h] }
  let projL' : (Fin d → K) →ₗ[K] (Fin (d - 1) → K) :=
    { toFun := fun v i ↦ v ⟨i.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let u' := jordanBlock K (d - 1)
  let eTop : Fin d → K := Pi.single topIdx 1
  let g : Fin (d - 1) → K := Pi.single ⟨d - 2, by omega⟩ 1
  let gWedge (v : ⋀[K]^s (Fin (d - 1) → K)) : ⋀[K]^(s + 1) (Fin (d - 1) → K) :=
    (LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k (Fin (d - 1) → K))
      (Nat.add_comm 1 s))).toLinearMap
      (exteriorPower.wedge K (Fin (d - 1) → K) 1 s (exteriorPower.ιMulti K 1 fun _ ↦ g) v)
  have hproj_incl : projL'.comp incl = LinearMap.id := by
    apply LinearMap.ext; intro v; funext i; simp [projL', incl, i.2]
  have hext_proj_incl : ∀ k : ℕ,
      (exteriorPower.map k projL').comp (exteriorPower.map k incl) = LinearMap.id := fun k ↦ by
    rw [← exteriorPower.map_comp, hproj_incl, exteriorPower.map_id]
  have hext_incl_inj : ∀ k : ℕ, Function.Injective (exteriorPower.map k incl) := fun k x y hxy ↦ by
    have := congrArg (exteriorPower.map k projL') hxy
    simpa using (LinearMap.congr_fun (hext_proj_incl k) x).symm.trans
      (this.trans (LinearMap.congr_fun (hext_proj_incl k) y))
  have hφ_incl : ∀ w : Fin (d - 1) → K, φ (incl w) = 0 := fun w ↦ by
    simp [φ, topIdx, incl]
  have hφ_top : φ eTop = 1 := by simp [φ, eTop, topIdx]
  have hdecomp_vec : ∀ z : Fin d → K, z = φ z • eTop + incl (projL' z) := fun z ↦ by
    funext i
    by_cases hi : i.1 < d - 1
    · have hne : i ≠ topIdx := fun h ↦ by have := congrArg Fin.val h; simp [topIdx] at this; omega
      simp [eTop, incl, projL', hi, Pi.single_eq_of_ne hne]
    · have heq : i = topIdx := Fin.ext (by simp [topIdx]; omega)
      subst heq
      simp [φ, eTop, incl, hi]
  have hu_incl : ∀ w : Fin (d - 1) → K, u (incl w) = incl (u' w) := fun w ↦ by
    funext i
    simp only [u, u', jordanBlock, LinearMap.add_apply, Module.End.one_apply, shift,
      LinearMap.pi_apply, Pi.add_apply, incl, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : i.1 < d - 1
    · by_cases h2 : i.1 + 1 < d - 1
      · have h3 : i.1 + 1 < d := by omega
        simp [h1, h2, h3]
      · have h3 : i.1 + 1 < d := by omega
        have h4 : ¬ (i.1 + 1) < d - 1 := h2
        simp [h1, h2, h3]
    · have h3 : ¬ i.1 + 1 < d := by omega
      simp [h1, h3]
  have hu_top : u eTop = eTop + incl g := by
    funext i
    simp only [u, jordanBlock, LinearMap.add_apply, Module.End.one_apply, shift,
      LinearMap.pi_apply, Pi.add_apply, eTop, incl, g, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : i.1 + 1 < d
    · have hlt : i.1 < d - 1 := by omega
      simp only [h1, hlt, ↓reduceDIte, LinearMap.proj_apply]
      congr 1
      by_cases h2 : i.1 = d - 2
      · have heq1 : (⟨i.1 + 1, h1⟩ : Fin d) = topIdx := Fin.ext (by simp [topIdx]; omega)
        have heq2 : (⟨i.1, hlt⟩ : Fin (d - 1)) = ⟨d - 2, by omega⟩ := Fin.ext h2
        rw [heq1, heq2, Pi.single_eq_same, Pi.single_eq_same]
      · have hne1 : (⟨i.1 + 1, h1⟩ : Fin d) ≠ topIdx := fun h ↦ by
          have := congrArg Fin.val h; simp [topIdx] at this; omega
        have hne2 : (⟨i.1, hlt⟩ : Fin (d - 1)) ≠ ⟨d - 2, by omega⟩ := fun h ↦
          h2 (congrArg Fin.val h)
        rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · have hlt : ¬ i.1 < d - 1 := by omega
      simp [h1, hlt]
  have hext_u_incl : ∀ (k : ℕ) (w : ⋀[K]^k (Fin (d - 1) → K)),
      extMap k u (exteriorPower.map k incl w) = exteriorPower.map k incl (extMap k u' w) := by
    intro k w
    have hcomp : (extMap k u).comp (exteriorPower.map k incl) =
        (exteriorPower.map k incl).comp (extMap k u') := by
      rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; exact hu_incl
    exact LinearMap.congr_fun hcomp w
  let eTopWedge (k : ℕ) : (⋀[K]^k (Fin (d - 1) → K)) →ₗ[K] (⋀[K]^(k + 1) (Fin d → K)) :=
    ((LinearEquiv.ofEq _ _ (congrArg (fun m ↦ ⋀[K]^m (Fin d → K))
        (Nat.add_comm 1 k))).toLinearMap.comp
      ((exteriorPower.wedge K (Fin d → K) 1 k)
        (exteriorPower.ιMulti K 1 fun _ ↦ eTop))).comp (exteriorPower.map k incl)
  have heTopWedge_ιMulti : ∀ (k : ℕ) (f : Fin k → Fin (d - 1) → K),
      eTopWedge k (exteriorPower.ιMulti K k f) =
        exteriorPower.ιMulti K (k + 1) (Fin.cons eTop (incl ∘ f)) := by
    intro k f
    simp only [eTopWedge, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
      exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe]
    rw [exteriorPower_ofEq_ιMulti (Nat.add_comm 1 k)]
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · change Fin.append (fun _ : Fin 1 ↦ eTop) (incl ∘ f) (Fin.castAdd k 0) = eTop
      simp [Fin.append_left]
    · intro j
      have hcast_eq : Fin.cast (Nat.add_comm 1 k).symm j.succ = Fin.natAdd 1 j := by
        ext; simp; omega
      change Fin.append (fun _ : Fin 1 ↦ eTop) (incl ∘ f) (Fin.cast _ j.succ) = incl (f j)
      rw [hcast_eq, Fin.append_right]
      rfl
  have hcontract_incl : ∀ (k : ℕ) (w : ⋀[K]^(k + 1) (Fin (d - 1) → K)),
      extContract φ k (exteriorPower.map (k + 1) incl w) = 0 := by
    intro k
    have hcomp : (extContract φ k).comp (exteriorPower.map (k + 1) incl) = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        exteriorPower.map_apply_ιMulti, extContract_ιMulti, Function.comp_apply, hφ_incl,
        mul_zero, zero_smul, Finset.sum_const_zero, LinearMap.zero_apply]
    exact LinearMap.congr_fun hcomp
  have hcontract_top : ∀ (k : ℕ) (v : ⋀[K]^k (Fin (d - 1) → K)),
      extContract φ k (eTopWedge k v) = exteriorPower.map k incl v := by
    intro k
    have hcomp : (extContract φ k).comp (eTopWedge k) = exteriorPower.map k incl := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, heTopWedge_ιMulti,
        extContract_ιMulti, exteriorPower.map_apply_ιMulti]
      rw [Fin.sum_univ_succ]
      have hrest : ∑ i : Fin k,
          ((-1 : K) ^ i.succ.1 * φ ((Fin.cons eTop (incl ∘ f) : Fin (k + 1) → Fin d → K) i.succ)) •
            exteriorPower.ιMulti K k (Fin.cons eTop (incl ∘ f) ∘ i.succ.succAbove) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp [hφ_incl]
      rw [hrest, add_zero, Fin.val_zero, pow_zero, Fin.cons_zero, hφ_top, mul_one, one_smul]
      congr 1
    exact LinearMap.congr_fun hcomp
  have hdecomp_ext : ∀ (k : ℕ) (z : ⋀[K]^(k + 1) (Fin d → K)),
      ∃ (v : ⋀[K]^k (Fin (d - 1) → K)) (w : ⋀[K]^(k + 1) (Fin (d - 1) → K)),
        z = eTopWedge k v + exteriorPower.map (k + 1) incl w := fun k z ↦
    prop81_decomp_ext hd k z
  have hu_eTopWedge : ∀ v : ⋀[K]^s (Fin (d - 1) → K), (extMap s u' - 1) v = 0 →
      (extMap (s + 1) u - 1) (eTopWedge s v) = exteriorPower.map (s + 1) incl (gWedge v) := by
    intro v hv
    have huv : extMap s u' v = v := sub_eq_zero.mp hv
    have hstep : ∀ z : ⋀[K]^s (Fin (d - 1) → K),
        extMap (s + 1) u (eTopWedge s z) =
          eTopWedge s (extMap s u' z) +
            exteriorPower.map (s + 1) incl (gWedge (extMap s u' z)) := by
      intro z
      have hlin : (extMap (s + 1) u).comp (eTopWedge s) =
          (eTopWedge s).comp (extMap s u') +
          ((exteriorPower.map (s + 1) incl).comp
            ((LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k (Fin (d - 1) → K))
              (Nat.add_comm 1 s))).toLinearMap.comp
              ((exteriorPower.wedge K (Fin (d - 1) → K) 1 s)
                (exteriorPower.ιMulti K 1 fun _ ↦ g)))).comp (extMap s u') := by
        apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.add_apply,
          heTopWedge_ιMulti, extMap, exteriorPower.map_apply_ιMulti]
        have hcomp_u : u ∘ Fin.cons eTop (incl ∘ f) =
            Fin.cons (eTop + incl g) (incl ∘ (u' ∘ f)) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [hu_top]
          · intro j; simp [hu_incl]
        rw [hcomp_u]
        let baseF : Fin (s + 1) → Fin d → K := Fin.cons eTop (incl ∘ (u' ∘ f))
        have hupd0 : Fin.cons (eTop + incl g) (incl ∘ (u' ∘ f)) =
            Function.update baseF 0 (eTop + incl g) := by
          funext i; refine Fin.cases (by simp [baseF]) (fun j ↦ by simp [baseF]) i
        have hupd1 : baseF = Function.update baseF 0 eTop := by
          funext i; refine Fin.cases (by simp [baseF]) (fun j ↦ by simp [baseF]) i
        have hupd2 : Fin.cons (incl g) (incl ∘ (u' ∘ f)) =
            Function.update baseF 0 (incl g) := by
          funext i; refine Fin.cases (by simp [baseF]) (fun j ↦ by simp [baseF]) i
        rw [hupd0, (exteriorPower.ιMulti K (s + 1)).map_update_add, ← hupd1, ← hupd2]
        congr 1
        have hg_eq : (LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k (Fin (d - 1) → K))
            (Nat.add_comm 1 s))).toLinearMap
            ((exteriorPower.wedge K (Fin (d - 1) → K) 1 s)
              (exteriorPower.ιMulti K 1 fun _ ↦ g) (exteriorPower.ιMulti K s (u' ∘ f))) =
            exteriorPower.ιMulti K (s + 1) (Fin.cons g (u' ∘ f)) := by
          rw [exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe,
            exteriorPower_ofEq_ιMulti (Nat.add_comm 1 s)]
          congr 1; funext i
          refine Fin.cases ?_ ?_ i
          · change Fin.append (fun _ : Fin 1 ↦ g) (u' ∘ f) (Fin.castAdd s 0) = g
            simp [Fin.append_left]
          · intro j
            have hce : Fin.cast (Nat.add_comm 1 s).symm j.succ = Fin.natAdd 1 j := by
              ext; simp; omega
            change Fin.append (fun _ : Fin 1 ↦ g) (u' ∘ f) (Fin.cast _ j.succ) = u' (f j)
            rw [hce, Fin.append_right]
            rfl
        rw [hg_eq, exteriorPower.map_apply_ιMulti]
        congr 1; funext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      exact LinearMap.congr_fun hlin z
    rw [LinearMap.sub_apply, Module.End.one_apply, hstep v, huv, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · have hfin : finrank K (⋀[K]^d (Fin (d - 1) → K)) = 0 := by
      rw [exteriorPower.finrank_eq, Module.finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)]
    have : Subsingleton (⋀[K]^d (Fin (d - 1) → K)) := Module.finrank_zero_iff.mp hfin
    exact fun x y ↦ Subsingleton.elim x y
  · intro v hv
    constructor
    · rintro ⟨vtilde, hvt_inv, hvt_c⟩
      obtain ⟨v₀, w₀, rfl⟩ := hdecomp_ext s vtilde
      rw [map_add, hcontract_top, hcontract_incl, add_zero] at hvt_c
      have hv_eq : v₀ = v := hext_incl_inj s hvt_c
      rw [hv_eq, map_add, hu_eTopWedge v hv] at hvt_inv
      have hw_eq : (extMap (s + 1) u - 1) (exteriorPower.map (s + 1) incl w₀) =
          exteriorPower.map (s + 1) incl ((extMap (s + 1) u' - 1) w₀) := by
        rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
          map_sub, hext_u_incl]
      rw [hw_eq, ← map_add] at hvt_inv
      have hsum0 : gWedge v + (extMap (s + 1) u' - 1) w₀ = 0 :=
        hext_incl_inj (s + 1) (hvt_inv.trans (map_zero _).symm)
      refine ⟨-w₀, ?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hsum0).symm
    · rintro ⟨w, hw⟩
      refine ⟨eTopWedge s v - exteriorPower.map (s + 1) incl w, ?_, ?_⟩
      · rw [map_sub, hu_eTopWedge v hv]
        have hw_eq : (extMap (s + 1) u - 1) (exteriorPower.map (s + 1) incl w) =
            exteriorPower.map (s + 1) incl ((extMap (s + 1) u' - 1) w) := by
          rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
            map_sub, hext_u_incl]
        rw [hw_eq, hw, sub_self]
      · rw [map_sub, hcontract_top, hcontract_incl, sub_zero]
  · intro r hrs v x hv hx ⟨w, hw⟩ hpair_ne
    let vtilde : ⋀[K]^(s + 1) (Fin d → K) := eTopWedge s v - exteriorPower.map (s + 1) incl w
    have hvt_inv : extMap (s + 1) u vtilde = vtilde := by
      apply sub_eq_zero.mp
      change (extMap (s + 1) u - 1) vtilde = 0
      rw [map_sub, hu_eTopWedge v hv]
      have hw_eq : (extMap (s + 1) u - 1) (exteriorPower.map (s + 1) incl w) =
          exteriorPower.map (s + 1) incl ((extMap (s + 1) u' - 1) w) := by
        rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
          map_sub, hext_u_incl]
      rw [hw_eq, hw, sub_self]
    have hx_eq : extMap r u' x = x := by
      rw [LinearMap.sub_apply, Module.End.one_apply] at hx
      exact sub_eq_zero.mp hx
    have hx_inv : extMap r u (exteriorPower.map r incl x) = exteriorPower.map r incl x := by
      rw [hext_u_incl, hx_eq]
    have hwedge_ne : exteriorPower.wedge K (Fin d → K) r (s + 1)
        (exteriorPower.map r incl x) vtilde ≠ 0 := by
      rw [map_sub]
      have hterm2 : exteriorPower.wedge K (Fin d → K) r (s + 1)
          (exteriorPower.map r incl x) (exteriorPower.map (s + 1) incl w) = 0 := by
        rw [exteriorPower_map_wedge incl r (s + 1) x w]
        have hfin0 : finrank K (⋀[K]^(r + (s + 1)) (Fin (d - 1) → K)) = 0 := by
          rw [exteriorPower.finrank_eq, Module.finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)]
        have : Subsingleton (⋀[K]^(r + (s + 1)) (Fin (d - 1) → K)) :=
          Module.finrank_zero_iff.mp hfin0
        rw [Subsingleton.elim (exteriorPower.wedge K (Fin (d - 1) → K) r (s + 1) x w) 0, map_zero]
      rw [hterm2, sub_zero]
      have hcomm := exteriorPower_wedge_cons_comm eTop r s
        (exteriorPower.map r incl x) (exteriorPower.map s incl v)
      have hcomm_eq : exteriorPower.wedge K (Fin d → K) r (s + 1)
          (exteriorPower.map r incl x) (eTopWedge s v) =
          ((-1 : K) ^ r) •
            (LinearEquiv.ofEq _ _ (congrArg (fun m ↦ ⋀[K]^m (Fin d → K))
              (by omega : (r + s) + 1 = r + (s + 1)))).toLinearMap
              (eTopWedge (r + s) (exteriorPower.wedge K (Fin (d - 1) → K) r s x v)) := by
        dsimp only at hcomm
        rw [exteriorPower_map_wedge incl r s x v] at hcomm
        exact hcomm
      rw [hcomm_eq]
      intro h0
      have hne_sign : (-1 : K) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)
      have h1 := (smul_eq_zero.mp h0).resolve_left hne_sign
      have h2 : eTopWedge (r + s) (exteriorPower.wedge K (Fin (d - 1) → K) r s x v) = 0 :=
        (LinearEquiv.ofEq (⋀[K]^((r + s) + 1) (Fin d → K)) (⋀[K]^(r + (s + 1)) (Fin d → K))
          (congrArg (fun m ↦ ⋀[K]^m (Fin d → K))
            (by omega : (r + s) + 1 = r + (s + 1)))).injective
          (h1.trans (map_zero _).symm)
      have h3 := congrArg (extContract φ (r + s)) h2
      rw [hcontract_top, map_zero] at h3
      exact hpair_ne (hext_incl_inj (r + s) (h3.trans (map_zero _).symm))
    exact one_le_blockCount_extMap_one_of_wedge_ne (isUnipotent_jordanBlock K d)
      (by rw [Module.finrank_fin_fun]; omega) (exteriorPower.map r incl x) vtilde
      hx_inv hvt_inv hwedge_ne

/-- **n1-extend-r2 Lemma 3.2 (Exponential `P`-action on `Λ^r(J_{s + b})` for `b < p`)**
(`results/half-spin-oddp-n1-extend-r2.md` §3.2 Lemma 3.2, `6347a20`):
for prime `p`, field `K` of characteristic `p`, `s = p ^ k`, `1 ≤ b < p`, `b ≤ s`,
`u = jordanBlock K (s + b)`, `E = u ^ s - 1`, and `𝓔_r = derivationExt r E`:
1. `E ^ 2 = 0` and `Commute E u`.
2. `𝓔_r ^ (b + 1) = 0` and `Commute 𝓔_r (extMap r u)`.
3. `extMap r (u ^ s) = ∑ j ∈ Finset.range (b + 1), ((j.factorial : K)⁻¹) • 𝓔_r ^ j`.
4. For every `c` and `m`,
   `blockCount (bottomLayerMap (extMap r (u ^ s) - 1) (extMap r u) _ c) m =
    blockCount (bottomLayerMap 𝓔_r (extMap r u) _ c) m`. -/
theorem n1_extend_r2_lemma32_exp_action (p : ℕ) [Fact p.Prime] [CharP K p]
    {k b : ℕ} (hb1 : 1 ≤ b) (hbp : b < p) (hbs : b ≤ p ^ k) (r : ℕ) :
    let s := p ^ k
    let u := jordanBlock K (s + b)
    let E : Module.End K (Fin (s + b) → K) := u ^ s - 1
    let derE : Module.End K (⋀[K]^r (Fin (s + b) → K)) := derivationExt r E
    have hcomm_u : Commute (extMap r (u ^ s) - 1) (extMap r u) := by
      rw [← extMap_pow]
      exact commute_pow_sub_one (extMap r u) s
    have hcomm_der : Commute derE (extMap r u) :=
      commute_derivationExt_extMap r (commute_pow_sub_one u s)
    E ^ 2 = 0 ∧
    Commute E u ∧
    derE ^ (b + 1) = 0 ∧
    extMap r (u ^ s) =
      ∑ j ∈ Finset.range (b + 1), ((j.factorial : K)⁻¹) • derE ^ j ∧
    ∀ c m : ℕ,
      blockCount (bottomLayerMap (extMap r (u ^ s) - 1) (extMap r u) hcomm_u c) m =
        blockCount (bottomLayerMap derE (extMap r u) hcomm_der c) m := by
  dsimp only
  have hp : p.Prime := Fact.out
  let s := p ^ k
  let u := jordanBlock K (s + b)
  let E : Module.End K (Fin (s + b) → K) := u ^ s - 1
  let derE : Module.End K (⋀[K]^r (Fin (s + b) → K)) := derivationExt r E
  have hE_eq : E = shift K (s + b) ^ s := by
    have hpow := sub_one_pow_prime_pow p u k
    rw [jordanBlock_sub_one] at hpow
    exact hpow.symm
  have hE2 : E ^ 2 = 0 := by
    rw [hE_eq, sq, ← pow_add]
    apply LinearMap.ext; intro v; funext i
    rw [shift_pow_apply]
    have hnot : ¬ i.1 + (s + s) < s + b := by omega
    simp [hnot]
  have hE_comm : Commute E u := commute_pow_sub_one u s
  have hrankE : finrank K (LinearMap.range E) ≤ b := by
    let W : Submodule K (Fin (s + b) → K) :=
      { carrier := {v | ∀ i : Fin (s + b), b ≤ i.1 → v i = 0}
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun {x y} hx hy i hi ↦ by simp [hx i hi, hy i hi]
        smul_mem' := fun c {x} hx i hi ↦ by simp [hx i hi] }
    have hle : LinearMap.range E ≤ W := by
      rintro _ ⟨v, rfl⟩ i hi
      rw [hE_eq, shift_pow_apply]
      have hnot : ¬ i.1 + s < s + b := by omega
      simp [hnot]
    have hW_dim : finrank K W = b := by
      let eW : W ≃ₗ[K] (Fin b → K) :=
        { toFun := fun v i ↦ v.1 ⟨i.1, by omega⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun v ↦
            ⟨fun i ↦ if h : i.1 < b then v ⟨i.1, h⟩ else 0,
              fun i hi ↦ by simp [Nat.not_lt.mpr hi]⟩
          left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
            by_cases h : i.1 < b
            · simp [h]
            · simp [h, v.2 i (by omega)]
          right_inv := fun v ↦ funext fun i ↦ by simp [i.2] }
      rw [eW.finrank_eq, Module.finrank_fin_fun]
    calc finrank K (LinearMap.range E) ≤ finrank K W := Submodule.finrank_mono hle
      _ = b := hW_dim
  have hder_pow : derE ^ (b + 1) = 0 := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
    rw [derivationExt_pow_of_sq_zero r hE2 (b + 1) v]
    have hsum0 : ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard (b + 1),
        exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by
        have hSc : S.card = b + 1 := (Finset.mem_powersetCard.mp hS).2
        exact ιMulti_eq_zero_of_card_gt_finrank_range r v S (by omega)
    rw [hsum0, smul_zero]
  have hexp : extMap r (u ^ s) =
      ∑ j ∈ Finset.range (b + 1), ((j.factorial : K)⁻¹) • derE ^ j := by
    classical
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    have hus : u ^ s = 1 + E := by simp [E]
    simp only [LinearMap.compAlternatingMap_apply]
    rw [hus, extMap, exteriorPower.map_apply_ιMulti, LinearMap.sum_apply]
    have hfun : ((1 + E : Module.End K (Fin (s + b) → K)) ∘ v) = (fun i ↦ E (v i)) + v :=
      funext fun i ↦ by simp [add_comm]
    rw [hfun]
    have hadd_u : exteriorPower.ιMulti K r ((fun i ↦ E (v i)) + v) =
        ∑ S : Finset (Fin r),
          exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) := by
      have hm := (exteriorPower.ιMulti K r).toMultilinearMap.map_add_univ (fun i ↦ E (v i)) v
      refine hm.trans (Finset.sum_congr rfl fun S _ ↦ ?_)
      congr 1
    rw [hadd_u]
    have hpart : ∑ S : Finset (Fin r),
        exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) =
        ∑ j ∈ Finset.range (b + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
            exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) := by
      have hsplit : ∑ S : Finset (Fin r),
          exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card ≤ b),
            exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun S : Finset (Fin r) ↦ S.card ≤ b)]
        have hbig : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ ¬ S.card ≤ b),
            exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) = 0 :=
          Finset.sum_eq_zero fun S hS ↦ by
            have hgt : b < S.card := Nat.lt_of_not_le (Finset.mem_filter.mp hS).2
            exact ιMulti_eq_zero_of_card_gt_finrank_range r v S (by omega)
        rw [hbig, add_zero]
      rw [hsplit]
      have hmaps : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card ≤ b),
          S.card ∈ Finset.range (b + 1) := fun S hS ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      constructor
      · rintro ⟨_, hcard⟩; exact hcard
      · intro hcard; exact ⟨by omega, hcard⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < p := by have := Finset.mem_range.mp hj; omega
    have hfac_ne : (j.factorial : K) ≠ 0 := by
      intro h0
      have hdvd : p ∣ j.factorial := (CharP.cast_eq_zero_iff K p j.factorial).mp h0
      have hndvd : ∀ m < p, ¬ p ∣ m.factorial := by
        intro m
        induction m with
        | zero =>
          intro _ h
          rw [Nat.factorial_zero] at h
          have := Nat.le_of_dvd (by decide) h
          have := hp.two_le; omega
        | succ m ihm =>
          intro hm h
          rw [Nat.factorial_succ] at h
          rcases hp.dvd_mul.mp h with h1 | h2
          · have := Nat.le_of_dvd (by omega) h1; omega
          · exact ihm (by omega) h2
      exact hndvd j hj_lt hdvd
    rw [LinearMap.smul_apply, derivationExt_pow_of_sq_zero r hE2 j v, smul_smul,
      inv_mul_cancel₀ hfac_ne, one_smul]
  refine ⟨hE2, hE_comm, hder_pow, hexp, fun c m ↦ ?_⟩
  let U : Module.End K (⋀[K]^r (Fin (s + b) → K)) :=
    ∑ j ∈ Finset.range b, (((j + 1).factorial : K)⁻¹) • derE ^ j
  have hfac_eq : extMap r (u ^ s) - 1 = derE * U := by
    rw [hexp, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.mul_smul_comm, ← pow_succ']
  have hcomm_U : Commute derE U := by
    refine Commute.sum_right _ _ _ fun j _ ↦ ?_
    exact (Commute.pow_right (Commute.refl derE) j).smul_right _
  let R : Module.End K (⋀[K]^r (Fin (s + b) → K)) := -(U - 1)
  have hU_eq : U = 1 - R := by simp [R]
  have hR_eq : R = -(derE * ∑ j ∈ Finset.range (b - 1),
      (((j + 2).factorial : K)⁻¹) • derE ^ j) := by
    have hb_eq : b = (b - 1) + 1 := (Nat.sub_add_cancel hb1).symm
    have hU_split : U = (∑ j ∈ Finset.range (b - 1),
        (((j + 2).factorial : K)⁻¹) • derE ^ (j + 1)) + 1 := by
      change ∑ j ∈ Finset.range b, (((j + 1).factorial : K)⁻¹) • derE ^ j = _
      have hrange : Finset.range b = Finset.range ((b - 1) + 1) :=
        congrArg Finset.range hb_eq
      rw [hrange, Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul]
    simp only [R, hU_split, add_sub_cancel_right, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.mul_smul_comm, ← pow_succ']
  have hR_nilp : R ^ (b + 1) = 0 := by
    let Q := ∑ j ∈ Finset.range (b - 1), (((j + 2).factorial : K)⁻¹) • derE ^ j
    have hcomm_Q : Commute derE Q :=
      Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right (Commute.refl derE) j).smul_right _
    rw [hR_eq, neg_pow, hcomm_Q.mul_pow, hder_pow, zero_mul, mul_zero]
  let Uinv : Module.End K (⋀[K]^r (Fin (s + b) → K)) := ∑ j ∈ Finset.range (b + 1), R ^ j
  have hUUinv : U * Uinv = 1 := by
    have hcomm_RU : Commute Uinv (1 - R) :=
      Commute.sum_left _ _ _ fun j _ ↦ (Commute.one_right _).sub_right
        (Commute.pow_left (Commute.refl R) j)
    rw [hU_eq, ← hcomm_RU, geom_sum_mul_neg, hR_nilp, sub_zero]
  have hUinvU : Uinv * U = 1 := by
    rw [hU_eq, geom_sum_mul_neg, hR_nilp, sub_zero]
  have hcomm_Uinv : Commute U Uinv := by rw [Commute, SemiconjBy, hUUinv, hUinvU]
  have hpow_ker : ∀ n : ℕ, LinearMap.ker ((extMap r (u ^ s) - 1) ^ n) =
      LinearMap.ker (derE ^ n) := fun n ↦ by
    rw [hfac_eq, hcomm_U.mul_pow]
    ext y
    simp only [LinearMap.mem_ker, Module.End.mul_apply]
    have hUinv_n : U ^ n * Uinv ^ n = 1 := by rw [← hcomm_Uinv.mul_pow, hUUinv, one_pow]
    have hUinv_n' : Uinv ^ n * U ^ n = 1 := by rw [← hcomm_Uinv.symm.mul_pow, hUinvU, one_pow]
    constructor
    · intro h0
      have hcomm_dn : Commute (derE ^ n) (Uinv ^ n) := by
        have h1 : Commute derE Uinv :=
          Commute.sum_right _ _ _ fun j _ ↦ by
            have hcomm_R : Commute derE R := by
              rw [show R = 1 - U by simp [R]]
              exact (Commute.one_right _).sub_right hcomm_U
            exact hcomm_R.pow_right j
        exact (h1.pow_left n).pow_right n
      have h2 := congrArg (Uinv ^ n) h0
      rw [map_zero, ← Module.End.mul_apply, ← hcomm_dn, Module.End.mul_apply,
        ← Module.End.mul_apply (Uinv ^ n) (U ^ n), hUinv_n', Module.End.one_apply] at h2
      exact h2
    · intro h0
      have hcomm_dn : Commute (derE ^ n) (U ^ n) := (hcomm_U.pow_left n).pow_right n
      rw [← Module.End.mul_apply, hcomm_dn, Module.End.mul_apply, h0, map_zero]
  have hpow_range : ∀ n : ℕ, LinearMap.range ((extMap r (u ^ s) - 1) ^ n) =
      LinearMap.range (derE ^ n) := fun n ↦ by
    rw [hfac_eq, hcomm_U.mul_pow]
    have hsurj : LinearMap.range (U ^ n) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      refine ⟨(Uinv ^ n) y, ?_⟩
      change (U ^ n * Uinv ^ n) y = y
      rw [← hcomm_Uinv.mul_pow, hUUinv, one_pow]; rfl
    exact LinearMap.range_comp_of_range_eq_top (derE ^ n) hsurj
  exact blockCount_bottomLayerMap_of_eq_ker_range _ _ hpow_ker hpow_range c m

end ConnectingMapAndExpAction

end OddPJordan
