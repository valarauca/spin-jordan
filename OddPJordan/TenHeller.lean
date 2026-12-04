module

public import OddPJordan.BooleanRankAndTenJ2
public import OddPJordan.K1AndTheorem1

set_option linter.style.header false

/-!
# Tensor Induction, Cyclic Orbit Induction, and the Ten–Heller Lemma

Formalizes the tensor-induction infrastructure and the reviewed Ten–Heller lemma of `COD-338`:

1. **Single-block and cyclic-induction lemmas** (`results/half-spin-oddp-solve.md` Lemma 5.1 &
   Prop. 7.1, `f21407e`):
   * `blockCount_eq_single_block`: single-block criterion from `(u - 1)^N = 0` and
     `(u - 1)^(N - 1) ≠ 0`.
   * `cyclicIndOp`, `blockCount_cyclicIndOp_jordanBlock`, `blockCount_cyclicIndOp`,
     `inIp_of_cyclic_pieces`: cyclic induction `Ind_{C_h}^{C_{ph}}(J_d) ≅ J_{p d}`, hence every
     cyclic orbit sum lies in `I_p`.
   * `blockCount_restrict_jordanBlock`: any `jordanBlock K L`-invariant subspace of dimension `d`
     is conjugate to `jordanBlock K d`.

2. **Concrete model `tenOp` of tensor induction `Ten_H^G(V)`** (`solve.md` §7, `f21407e`;
   `results/half-spin-oddp-tx-proof.md` §2, `2d094b2`):
   * `coordAct`, `cycShiftTuple`, `tenOp`, `tenOp_pow_p`.
   * `tenOp_inflation` (**Inflation Lemma**, `results/half-spin-oddp-adams-contra.md` §5.1,
     `3bb4c16`, verified in `results/half-spin-oddp-adams-factcheck-contra.md` row 11).
   * `tenOp_conj`: conjugacy invariance of `tenOp`.
   * `tenOp_jordanBlock_two_conj_tenJ2Op` & `tenOp_jordanBlock_two_sameModIp`: exact conjugacy
     with `tenJ2Op K p` and transfer of Theorem 2.

3. **Ten–Heller Lemma for `J_{q - 1}`** (`results/half-spin-oddp-adams-contra.md` §5.2, `3bb4c16`,
   verified in `results/half-spin-oddp-adams-factcheck-contra.md` row 12):
   * `tenOp_jordanBlock_prime_pow_free`: for `q = p ^ i` (`i ≥ 1`), `Ten(J_q)` is free over
     `K[C_{pq}]`.
   * `tenHeller_J_sub_one_blockCount` / `tenHeller_J_sub_one`: for odd `p` and `q = p ^ i`
     (`i ≥ 1`), `Ten_{C_q}^{C_{pq}}(J_{q - 1}) ≅ J_{pq - 1} ⊕ (free)` over `C_{pq}`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section CyclicInduction

variable {K : Type*} [Field K]

/-- Single-block criterion: if `dim V = N ≥ 1`, `(u - 1) ^ N = 0`, and `(u - 1) ^ (N - 1) ≠ 0`,
then `u` consists of a single Jordan block `J_N`. -/
theorem blockCount_eq_single_block {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {u : Module.End K V} {N : ℕ}
    (hdim : finrank K V = N) (hN : 1 ≤ N) (hzero : (u - 1) ^ N = 0)
    (hne : (u - 1) ^ (N - 1) ≠ 0) (c : ℕ) :
    blockCount u c = if c = N then 1 else 0 := by
  have hsum : ∑ k ∈ Finset.Icc 1 N, k * blockCount u k = N := by
    have h0 := rankSeq_eq_sum_blockCount_of_pow_eq_zero hzero 0 (Nat.zero_le N)
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top, hdim] at h0
    simpa only [Nat.sub_zero, zero_add] using h0.symm
  have hrk_pos : 1 ≤ blockCount u N := by
    have h1 := rankSeq_eq_sum_blockCount_of_pow_eq_zero hzero (N - 1) (Nat.sub_le N 1)
    rw [Nat.sub_add_cancel hN, Finset.Icc_self, Finset.sum_singleton] at h1
    have hsub : N - (N - 1) = 1 := by omega
    rw [hsub, one_mul] at h1
    have hr_pos : 0 < rankSeq u (N - 1) := by
      by_contra h0
      have h0' : finrank K (LinearMap.range ((u - 1) ^ (N - 1))) = 0 := by
        change rankSeq u (N - 1) = 0; omega
      have hbot : LinearMap.range ((u - 1) ^ (N - 1)) = ⊥ :=
        Submodule.finrank_eq_zero.mp h0'
      exact hne (LinearMap.range_eq_bot.mp hbot)
    omega
  have hN_mem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hle : N * blockCount u N ≤ N := by
    conv_rhs => rw [← hsum]
    exact Finset.single_le_sum (f := fun k ↦ k * blockCount u k)
      (fun _ _ ↦ Nat.zero_le _) hN_mem
  have hbcN : blockCount u N = 1 := by nlinarith
  by_cases hcN : c = N
  · subst hcN; simp [hbcN]
  · simp only [hcN, ↓reduceIte]
    by_cases hc0 : c = 0
    · subst hc0; simp [blockCount]
    · by_cases hc_gt : N < c
      · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hzero hc_gt
      · have hc_mem : c ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hpair : ({c, N} : Finset ℕ) ⊆ Finset.Icc 1 N := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hc_mem
          · exact hN_mem
        have hsum2 : c * blockCount u c + N * blockCount u N ≤ N := by
          conv_rhs => rw [← hsum]
          rw [← Finset.sum_pair (f := fun k ↦ k * blockCount u k) hcN]
          exact Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ ↦ Nat.zero_le _)
        rw [hbcN, mul_one] at hsum2
        have : c * blockCount u c = 0 := by omega
        exact (mul_eq_zero.mp this).resolve_left hc0

/-- Cyclic induction operator `Ind_{C_h}^{C_{ph}}(W, f)` on `Fin p → W`:
`(cyclicIndOp K p f w) 0 = f (w (p - 1))`, and `(cyclicIndOp K p f w) i = w (i - 1)` for `i > 0`.
Its `p`-th power acts diagonally as `f` on every coordinate. -/
def cyclicIndOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module K W] (f : Module.End K W) :
    Module.End K (Fin p → W) where
  toFun w i :=
    if h : i.1 = 0 then f (w ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩)
    else w ⟨i.1 - 1, by omega⟩
  map_add' x y := funext fun i ↦ by
    by_cases h : i.1 = 0 <;> simp only [h, ↓reduceDIte, Pi.add_apply, map_add]
  map_smul' c x := funext fun i ↦ by
    by_cases h : i.1 = 0 <;> simp only [h, ↓reduceDIte, Pi.smul_apply, map_smul, RingHom.id_apply]

theorem cyclicIndOp_pow_le (p : ℕ) [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module K W]
    (f : Module.End K W) : ∀ k ≤ p, ∀ (w : Fin p → W) (i : Fin p),
    (cyclicIndOp K p f ^ k) w i =
      if h : i.1 < k then f (w ⟨i.1 + p - k, by omega⟩) else w ⟨i.1 - k, by omega⟩ := by
  have hp : p.Prime := Fact.out
  intro k
  induction k with
  | zero =>
    intro _ w i
    simp only [pow_zero, Module.End.one_apply, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  | succ k ih =>
    intro hk w i
    rw [pow_succ', Module.End.mul_apply]
    change (if h : i.1 = 0 then f ((cyclicIndOp K p f ^ k) w ⟨p - 1, _⟩)
      else (cyclicIndOp K p f ^ k) w ⟨i.1 - 1, _⟩) = _
    by_cases hi0 : i.1 = 0
    · have hnot : ¬ (p - 1 < k) := by omega
      simp only [hi0, ↓reduceDIte, ih (by omega), hnot, Nat.succ_pos]
      congr 2; exact Fin.ext (by dsimp; omega)
    · simp only [hi0, ↓reduceDIte, ih (by omega)]
      by_cases hlt : i.1 < k + 1
      · have hlt1 : i.1 - 1 < k := by omega
        simp only [hlt, hlt1, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
      · have hlt1 : ¬ (i.1 - 1 < k) := by omega
        simp only [hlt, hlt1, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)

theorem cyclicIndOp_pow_p (p : ℕ) [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module K W]
    (f : Module.End K W) (w : Fin p → W) (i : Fin p) :
    (cyclicIndOp K p f ^ p) w i = f (w i) := by
  rw [cyclicIndOp_pow_le p f p le_rfl w i]
  simp only [i.2, ↓reduceDIte]
  congr 2; exact Fin.ext (by dsimp; omega)

theorem cyclicIndOp_sub_one_pow_p (p : ℕ) [Fact p.Prime] [CharP K p] {W : Type*}
    [AddCommGroup W] [Module K W] (f : Module.End K W) (w : Fin p → W) (i : Fin p) :
    ((cyclicIndOp K p f - 1) ^ p) w i = (f - 1) (w i) := by
  have h1 := sub_one_pow_prime_pow (K := K) p (cyclicIndOp K p f) 1
  rw [pow_one] at h1
  rw [h1]
  change (cyclicIndOp K p f ^ p) w i - w i = f (w i) - w i
  rw [cyclicIndOp_pow_p]

/-- **Induced Block Lemma** (`results/half-spin-oddp-solve.md` Lemma 5.1, `f21407e`):
over a field of characteristic `p`, `cyclicIndOp K p (jordanBlock K d)` is a single Jordan block
of size `p * d`. -/
theorem blockCount_cyclicIndOp_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    (hd : 1 ≤ d) (c : ℕ) :
    blockCount (cyclicIndOp K p (jordanBlock K d)) c = if c = p * d then 1 else 0 := by
  have hp : p.Prime := Fact.out
  let u := cyclicIndOp K p (jordanBlock K d)
  have hdim : finrank K (Fin p → Fin d → K) = p * d := by
    rw [Module.finrank_pi_fintype]
    simp
  have hpow_mul : ∀ (k : ℕ) (w : Fin p → Fin d → K) (i : Fin p),
      ((u - 1) ^ (p * k)) w i = ((jordanBlock K d - 1) ^ k) (w i) := by
    intro k; induction k with
    | zero => intro w i; simp
    | succ k ih =>
      intro w i
      rw [Nat.mul_succ, pow_add, Module.End.mul_apply, ih, cyclicIndOp_sub_one_pow_p,
        pow_succ, Module.End.mul_apply]
  have hzero : (u - 1) ^ (p * d) = 0 := by
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    rw [hpow_mul d w i, jordanBlock_sub_one, shift_pow_self]
    rfl
  have hne : (u - 1) ^ (p * d - 1) ≠ 0 := by
    intro h0
    let v₀ : Fin p → Fin d → K :=
      Pi.single ⟨0, hp.pos⟩ (Pi.single ⟨d - 1, by omega⟩ (1 : K))
    have hstep1 : ((u - 1) ^ (p * (d - 1))) v₀ =
        Pi.single ⟨0, hp.pos⟩ (Pi.single ⟨0, hd⟩ (1 : K)) := by
      funext i
      rw [hpow_mul (d - 1) v₀ i, jordanBlock_sub_one]
      by_cases hi : i = ⟨0, hp.pos⟩
      · subst hi
        simp only [v₀, Pi.single_eq_same]
        funext j
        rw [shift_pow_apply]
        by_cases hj : j.1 = 0
        · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj
          subst hj0
          have hlt : (0 : ℕ) + (d - 1) < d := by omega
          have hfin : (⟨0 + (d - 1), hlt⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp only [hlt, ↓reduceDIte, hfin, Pi.single_eq_same]
        · have hnot : ¬ (j.1 + (d - 1) < d) := by omega
          have hjne : j ≠ ⟨0, hd⟩ := fun h ↦ hj (congrArg Fin.val h)
          simp only [hnot, ↓reduceDIte, Pi.single_eq_of_ne hjne]
      · dsimp only [v₀]
        rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]
    let w₀ : Fin p → Fin d → K := Pi.single ⟨0, hp.pos⟩ (Pi.single ⟨0, hd⟩ (1 : K))
    have hu_w0 : ∀ k, (hk : k < p) →
        (u ^ k) w₀ = Pi.single ⟨k, hk⟩ (Pi.single ⟨0, hd⟩ (1 : K)) := by
      intro k hk
      funext i
      rw [cyclicIndOp_pow_le p (jordanBlock K d) k hk.le w₀ i]
      by_cases hi : i.1 < k
      · have hne0 : (⟨i.1 + p - k, by omega⟩ : Fin p) ≠ ⟨0, hp.pos⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne_k : i ≠ ⟨k, hk⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hi, ↓reduceDIte, w₀]
        rw [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne_k, map_zero]
      · simp only [hi, ↓reduceDIte, w₀]
        by_cases hik : i = ⟨k, hk⟩
        · subst hik
          have h0 : (⟨k - k, by omega⟩ : Fin p) = ⟨0, hp.pos⟩ := Fin.ext (Nat.sub_self k)
          rw [h0, Pi.single_eq_same, Pi.single_eq_same]
        · have hne0 : (⟨i.1 - k, by omega⟩ : Fin p) ≠ ⟨0, hp.pos⟩ := by
            intro h; apply hik; apply Fin.ext
            have := congrArg Fin.val h; dsimp at this ⊢; omega
          rw [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hik]
    have hsum := sum_pow_eq_sub_one_pow_pred (K := K) p 1 u
    rw [pow_one] at hsum
    have hval : (((u - 1) ^ (p - 1)) w₀) ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ ⟨0, hd⟩ = 1 := by
      rw [← hsum]
      simp only [LinearMap.coe_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩]
      · rw [hu_w0 (p - 1) (Nat.sub_lt hp.pos Nat.one_pos)]
        simp
      · intro t _ ht
        rw [hu_w0 t.1 t.2]
        have hne_t : (⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ : Fin p) ≠ ⟨t.1, t.2⟩ :=
          fun h ↦ ht (Fin.ext (congrArg Fin.val h).symm)
        simp [Pi.single_eq_of_ne hne_t]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hexp : p * d - 1 = (p - 1) + p * (d - 1) := by
      have : p * (d - 1) + p = p * d := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hd]
      have hp1 : 1 ≤ p := hp.one_le
      omega
    have hzero_val := congrFun (congrFun (LinearMap.congr_fun h0 v₀)
      ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩) ⟨0, hd⟩
    rw [hexp, pow_add, Module.End.mul_apply, hstep1, hval] at hzero_val
    exact one_ne_zero hzero_val
  exact blockCount_eq_single_block hdim (Nat.mul_pos hp.pos hd) hzero hne c

/-- Any cyclic shift induction `cyclicIndOp K p f` of a unipotent operator `f` has exact block
count `blockCount (cyclicIndOp K p f) (p * d) = blockCount f d`, and vanishes on all block sizes
not divisible by `p` (hence `InIp p (cyclicIndOp K p f)`). -/
theorem blockCount_cyclicIndOp (p : ℕ) [Fact p.Prime] [CharP K p] {W : Type*}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {f : Module.End K W}
    (hf : IsUnipotent f) :
    (∀ c, ¬ p ∣ c → blockCount (cyclicIndOp K p f) c = 0) ∧
    (∀ d, 1 ≤ d → blockCount (cyclicIndOp K p f) (p * d) = blockCount f d) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨r, d, eW, hpos, heW, _⟩ := exists_piMap_jordanBlock hf
  let eAll : (Fin p → W) ≃ₗ[K] (∀ j : Fin r, Fin p → Fin (d j) → K) :=
    { toFun := fun w j i ↦ eW (w i) j
      invFun := fun v i ↦ eW.symm (fun j ↦ v j i)
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [map_smul]
      left_inv := fun w ↦ funext fun i ↦ eW.symm_apply_apply (w i)
      right_inv := fun v ↦ funext fun j ↦ funext fun i ↦
        congrFun (eW.apply_symm_apply (fun l ↦ v l i)) j }
  have hconj : ∀ w, eAll (cyclicIndOp K p f w) =
      LinearMap.piMap (fun j ↦ cyclicIndOp K p (jordanBlock K (d j))) (eAll w) := fun w ↦ by
    funext j i
    change eW (if h : i.1 = 0 then f (w ⟨p - 1, _⟩) else w ⟨i.1 - 1, _⟩) j =
      if h : i.1 = 0 then jordanBlock K (d j) (eW (w ⟨p - 1, _⟩) j) else eW (w ⟨i.1 - 1, _⟩) j
    by_cases h : i.1 = 0
    · simp only [h, ↓reduceDIte, heW]; rfl
    · simp only [h, ↓reduceDIte]
  constructor
  · intro c hc
    rw [blockCount_conj' _ _ eAll hconj c, blockCount_piMap]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [blockCount_cyclicIndOp_jordanBlock p (hpos j) c]
    have hne : c ≠ p * d j := fun h ↦ hc (h ▸ dvd_mul_right p (d j))
    simp [hne]
  · intro m hm
    rw [blockCount_conj' _ _ eAll hconj (p * m), blockCount_piMap,
      blockCount_conj' f _ eW heW m, blockCount_piMap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockCount_cyclicIndOp_jordanBlock p (hpos j) (p * m),
      blockCount_jordanBlock K (hpos j) m]
    have hiff : p * m = p * d j ↔ m = d j := mul_right_inj' hp.ne_zero
    by_cases h : m = d j
    · simp [h]
    · simp [h, mt hiff.mp h]

/-- If `V` decomposes into `p` pieces `(Fin p → W₀)` cycled by `u` with return map `h` (unipotent),
then `InIp p u`. -/
theorem inIp_of_cyclic_pieces (p : ℕ) [Fact p.Prime] [CharP K p] {V W₀ : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W₀] [Module K W₀] [FiniteDimensional K W₀]
    {u : Module.End K V} {h : Module.End K W₀} (hh : IsUnipotent h)
    (e : V ≃ₗ[K] (Fin p → W₀))
    (he : ∀ v, e (u v) = cyclicIndOp K p h (e v)) :
    InIp p u := by
  intro c hc
  rw [blockCount_conj' u (cyclicIndOp K p h) e he c]
  exact (blockCount_cyclicIndOp p hh).1 c hc

/-- Any `jordanBlock K L`-invariant subspace of `Fin L → K` of dimension `d` is conjugate to
`jordanBlock K d`. -/
theorem blockCount_restrict_jordanBlock {L : ℕ} (N : Submodule K (Fin L → K))
    (hN : ∀ v ∈ N, jordanBlock K L v ∈ N) :
    ∀ c, blockCount (LinearMap.restrict (jordanBlock K L) hN) c =
      blockCount (jordanBlock K (finrank K N)) c := by
  classical
  let d := finrank K N
  have hle : d ≤ L := by
    calc d = finrank K N := rfl
      _ ≤ finrank K (Fin L → K) := Submodule.finrank_le N
      _ = L := Module.finrank_fin_fun K
  let Sd : Submodule K (Fin L → K) :=
    { carrier := {v | ∀ i : Fin L, d ≤ i.1 → v i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi] }
  have hshift_N : ∀ v ∈ N, shift K L v ∈ N := fun v hv ↦ by
    have h1 := Submodule.sub_mem N (hN v hv) hv
    have h2 : jordanBlock K L v - v = shift K L v := by
      rw [jordanBlock, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_left]
    rwa [h2] at h1
  have hshift_pow_N : ∀ (k : ℕ) (v : Fin L → K), v ∈ N → (shift K L ^ k) v ∈ N := by
    intro k; induction k with
    | zero => intro v hv; simpa using hv
    | succ k ih =>
      intro v hv
      rw [pow_succ', Module.End.mul_apply]
      exact hshift_N _ (ih v hv)
  have hN_le_Sd : N ≤ Sd := by
    intro v hv i hi
    by_contra hne
    let supp : Finset (Fin L) := Finset.univ.filter fun j ↦ v j ≠ 0
    have hsupp_ne : supp.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
    let j₀ : Fin L := supp.max' hsupp_ne
    have hj₀_mem : j₀ ∈ supp := Finset.max'_mem supp hsupp_ne
    have hj₀_ne : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_ge : d ≤ j₀.1 :=
      le_trans hi (Finset.le_max' supp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    have hj₀_max : ∀ j : Fin L, j₀.1 < j.1 → v j = 0 := fun j hj ↦ by
      by_contra hvn
      have hle_j : j ≤ j₀ := Finset.le_max' supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvn⟩)
      exact absurd hj (not_lt.mpr hle_j)
    let f : Fin (j₀.1 + 1) → N := fun k ↦ ⟨(shift K L ^ k.1) v, hshift_pow_N k.1 v hv⟩
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hdesc : ∀ m, m ≤ j₀.1 → ∀ k : Fin (j₀.1 + 1), k.1 = m → g k = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro hm k hk
          have hval := congrFun (congrArg Subtype.val hg) ⟨j₀.1 - m, by omega⟩
          simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
            Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hval
          rw [Finset.sum_eq_single k] at hval
          · dsimp only [f] at hval
            rw [shift_pow_apply] at hval
            have hlt : j₀.1 - m + k.1 < L := by omega
            have hfin : (⟨j₀.1 - m + k.1, hlt⟩ : Fin L) = j₀ := Fin.ext (by dsimp; omega)
            simp only [hlt, ↓reduceDIte, hfin] at hval
            exact (mul_eq_zero.mp hval).resolve_right hj₀_ne
          · intro l _ hlk
            by_cases hlt_l : l.1 < m
            · rw [ih l.1 hlt_l (by omega) l rfl, zero_mul]
            · dsimp only [f]
              rw [shift_pow_apply]
              have hgt_l : m < l.1 := by
                by_contra hle_l; exact hlk (Fin.ext (by omega))
              split_ifs with hlt
              · rw [hj₀_max ⟨j₀.1 - m + l.1, hlt⟩ (by dsimp; omega), mul_zero]
              · rw [mul_zero]
          · intro h; exact absurd (Finset.mem_univ k) h
      exact fun k ↦ hdesc k.1 (Nat.lt_succ_iff.mp k.2) k rfl
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    rw [Fintype.card_fin] at hcard
    omega
  let eSd : Sd ≃ₗ[K] (Fin d → K) :=
    { toFun := fun v j ↦ v.1 ⟨j.1, by omega⟩
      invFun := fun w ↦
        ⟨fun i ↦ if h : i.1 < d then w ⟨i.1, h⟩ else 0,
         fun i hi ↦ by simp [not_lt.mpr hi]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by
        by_cases h : i.1 < d
        · simp [h]
        · simp [h, v.2 i (not_lt.mp h)])
      right_inv := fun w ↦ funext fun j ↦ by simp [j.2] }
  have hdim_Sd : finrank K Sd = d := by rw [eSd.finrank_eq, Module.finrank_fin_fun]
  have hN_eq : N = Sd := Submodule.eq_of_le_of_finrank_eq hN_le_Sd hdim_Sd.symm
  let eN : N ≃ₗ[K] (Fin d → K) := (LinearEquiv.ofEq N Sd hN_eq).trans eSd
  have hconj : ∀ v : N,
      eN (LinearMap.restrict (jordanBlock K L) hN v) = jordanBlock K d (eN v) := by
    intro v
    funext j
    have hsh : ∀ (m : ℕ) (w : Fin m → K) (k : Fin m),
        shift K m w k = if h : k.1 + 1 < m then w ⟨k.1 + 1, h⟩ else 0 := fun m w k ↦ by
      simpa using shift_pow_apply K m 1 w k
    change (jordanBlock K L v.1) ⟨j.1, by omega⟩ =
      (jordanBlock K d (fun k : Fin d ↦ v.1 ⟨k.1, by omega⟩)) j
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, hsh]
    congr 1
    by_cases hd1 : j.1 + 1 < d
    · have hL1 : j.1 + 1 < L := by omega
      simp only [hd1, hL1, ↓reduceDIte]
    · simp only [hd1, ↓reduceDIte]
      split_ifs with hL1
      · exact hN_le_Sd v.2 ⟨j.1 + 1, hL1⟩ (by dsimp; omega)
      · rfl
  exact blockCount_conj' _ _ eN hconj

/-- Twisted cyclic shift operator on `Fin p → W`: applies `A t` after shifting `t - 1 ↦ t`. -/
def twistedCyclicOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module K W] (A : Fin p → Module.End K W) :
    Module.End K (Fin p → W) where
  toFun w i :=
    if h : i.1 = 0 then
      A i (w ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩)
    else
      A i (w ⟨i.1 - 1, by omega⟩)
  map_add' x y := funext fun i ↦ by
    by_cases h : i.1 = 0 <;> simp only [h, ↓reduceDIte, Pi.add_apply, map_add]
  map_smul' c x := funext fun i ↦ by
    by_cases h : i.1 = 0 <;> simp only [h, ↓reduceDIte, Pi.smul_apply, map_smul, RingHom.id_apply]

/-- Prefix product `A k * A (k - 1) * ... * A 1` (with `k = 0` giving `1`). -/
def prefixProd {K : Type*} [Field K] {p : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
    (A : Fin p → Module.End K W) : ∀ k, k < p → Module.End K W
  | 0, _ => 1
  | k + 1, hk => A ⟨k + 1, hk⟩ * prefixProd A k (by omega)

/-- Inverse prefix product `Ainv 1 * ... * Ainv k` (with `k = 0` giving `1`). -/
private def prefixProdInv {K : Type*} [Field K] {p : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
    (Ainv : Fin p → Module.End K W) : ∀ k, k < p → Module.End K W
  | 0, _ => 1
  | k + 1, hk => prefixProdInv Ainv k (by omega) * Ainv ⟨k + 1, hk⟩

private theorem prefixProd_mul_inv {K : Type*} [Field K] {p : ℕ} {W : Type*}
    [AddCommGroup W] [Module K W] {A Ainv : Fin p → Module.End K W}
    (hAI : ∀ i, A i * Ainv i = 1) :
    ∀ k (hk : k < p), prefixProd A k hk * prefixProdInv Ainv k hk = 1 := by
  intro k; induction k with
  | zero => intro _; simp [prefixProd, prefixProdInv]
  | succ k ih =>
    intro hk
    simp only [prefixProd, prefixProdInv]
    rw [mul_assoc, ← mul_assoc (prefixProd A k (by omega)), ih (by omega), one_mul, hAI]

private theorem prefixProdInv_mul {K : Type*} [Field K] {p : ℕ} {W : Type*}
    [AddCommGroup W] [Module K W] {A Ainv : Fin p → Module.End K W}
    (hIA : ∀ i, Ainv i * A i = 1) :
    ∀ k (hk : k < p), prefixProdInv Ainv k hk * prefixProd A k hk = 1 := by
  intro k; induction k with
  | zero => intro _; simp [prefixProd, prefixProdInv]
  | succ k ih =>
    intro hk
    simp only [prefixProd, prefixProdInv]
    rw [mul_assoc, ← mul_assoc (Ainv ⟨k + 1, hk⟩), hIA, one_mul, ih (by omega)]

/-- Diagonal conjugacy reducing `twistedCyclicOp K p A` (for invertible `A t`) to
`cyclicIndOp K p (A 0 * prefixProd A (p - 1))`. -/
theorem twistedCyclicOp_conj_cyclicIndOp (p : ℕ) [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module K W] (A Ainv : Fin p → Module.End K W)
    (hAI : ∀ i, A i * Ainv i = 1) (hIA : ∀ i, Ainv i * A i = 1) :
    ∃ e : (Fin p → W) ≃ₗ[K] (Fin p → W),
      ∀ w, e (twistedCyclicOp K p A w) =
        cyclicIndOp K p
          (A ⟨0, (Fact.out : p.Prime).pos⟩ *
            prefixProd A (p - 1) (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)) (e w) := by
  have hp : p.Prime := Fact.out
  let e : (Fin p → W) ≃ₗ[K] (Fin p → W) :=
    { toFun := fun w i ↦ prefixProdInv Ainv i.1 i.2 (w i)
      invFun := fun w i ↦ prefixProd A i.1 i.2 (w i)
      map_add' := fun x y ↦ funext fun i ↦ map_add _ _ _
      map_smul' := fun c x ↦ funext fun i ↦ map_smul _ _ _
      left_inv := fun w ↦ funext fun i ↦ by
        change (prefixProd A i.1 i.2 * prefixProdInv Ainv i.1 i.2) (w i) = w i
        rw [prefixProd_mul_inv hAI]; rfl
      right_inv := fun w ↦ funext fun i ↦ by
        change (prefixProdInv Ainv i.1 i.2 * prefixProd A i.1 i.2) (w i) = w i
        rw [prefixProdInv_mul hIA]; rfl }
  refine ⟨e, fun w ↦ funext fun i ↦ ?_⟩
  rcases i with ⟨n, hn⟩
  cases n with
  | zero =>
    change prefixProdInv Ainv 0 hn (A ⟨0, hn⟩ (w ⟨p - 1, _⟩)) =
      (A ⟨0, hp.pos⟩ * prefixProd A (p - 1) _)
        (prefixProdInv Ainv (p - 1) _ (w ⟨p - 1, _⟩))
    simp only [prefixProdInv, Module.End.one_apply, Module.End.mul_apply]
    rw [← Module.End.mul_apply (prefixProd A (p - 1) _), prefixProd_mul_inv hAI,
      Module.End.one_apply]
  | succ k =>
    change prefixProdInv Ainv (k + 1) hn (A ⟨k + 1, hn⟩ (w ⟨k, by omega⟩)) =
      prefixProdInv Ainv k (by omega) (w ⟨k, by omega⟩)
    simp only [prefixProdInv, Module.End.mul_apply]
    rw [← Module.End.mul_apply (Ainv ⟨k + 1, hn⟩), hIA, Module.End.one_apply]

/-- When `A : Fin p → End K W` pairwise commute, `A 0 * prefixProd A (p - 1)` equals the
unordered product `Finset.univ.noncommProd A`. -/
theorem prefixProd_eq_noncommProd {p : ℕ} [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module K W] (A : Fin p → Module.End K W)
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    A ⟨0, (Fact.out : p.Prime).pos⟩ *
        prefixProd A (p - 1) (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos) =
      Finset.univ.noncommProd A (fun i _ j _ _ ↦ hcomm i j) := by
  have hp : p.Prime := Fact.out
  have hpw : ∀ (S : Finset (Fin p)), (S : Set (Fin p)).Pairwise (Function.onFun Commute A) :=
    fun _ i _ j _ _ ↦ hcomm i j
  have hprefix : ∀ k (hk : k < p),
      prefixProd A k hk =
        (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ k).noncommProd A (hpw _) := by
    intro k; induction k with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ 0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp, Finset.noncommProd_empty]; rfl
    | succ k ih =>
      intro hk
      have hnot : (⟨k + 1, hk⟩ : Fin p) ∉
          Finset.univ.filter (fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ k) := by
        simp
      have hset : (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ k + 1) =
          Finset.cons ⟨k + 1, hk⟩ (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ k) hnot := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_cons]
        constructor
        · intro ⟨h1, h2⟩
          by_cases heq : j.1 = k + 1
          · left; exact Fin.ext heq
          · right; omega
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.succ_pos k, le_rfl⟩
          · omega
      rw [hset, Finset.noncommProd_cons, ← ih (by omega)]
      rfl
  rw [hprefix (p - 1) (Nat.sub_lt hp.pos Nat.one_pos)]
  have hnot0 : (⟨0, hp.pos⟩ : Fin p) ∉
      Finset.univ.filter (fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ p - 1) := by
    simp
  have huniv : Finset.univ =
      Finset.cons ⟨0, hp.pos⟩ (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ p - 1) hnot0 := by
    ext j; simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_filter, true_and, true_iff]
    by_cases hj0 : j.1 = 0
    · left; exact Fin.ext hj0
    · right; omega
  have hgoal : Finset.univ.noncommProd A (hpw _) =
      (Finset.cons ⟨0, hp.pos⟩ (Finset.univ.filter fun j : Fin p ↦ 1 ≤ j.1 ∧ j.1 ≤ p - 1)
        hnot0).noncommProd A (hpw _) := Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) _
  rw [show Finset.univ.noncommProd A (fun i _ j _ _ ↦ hcomm i j) =
      Finset.univ.noncommProd A (hpw _) from rfl, hgoal, Finset.noncommProd_cons]

end CyclicInduction

/-! ### 2. Concrete tensor-induction model `tenOp` -/

section TensorInduction

variable {K : Type*} [Field K]

/-- Coordinatewise action `coordAct j f` applying `f : End K (I → K)` in factor `j : Fin p` of
`((Fin p → I) → K) ≃ (I → K)^{⊗p}`. -/
def coordAct {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (j : Fin p) (f : Module.End K (I → K)) :
    Module.End K ((Fin p → I) → K) where
  toFun v α := ∑ x : I, f (Pi.single x 1) (α j) * v (Function.update α j x)
  map_add' v w := funext fun α ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun α ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring

theorem coordAct_single {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (j : Fin p) (f : Module.End K (I → K)) (β α : Fin p → I) :
    coordAct j f (Pi.single β (1 : K)) α =
      if ∀ i, i ≠ j → α i = β i then f (Pi.single (β j) 1) (α j) else 0 := by
  dsimp only [coordAct, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : ∀ i, i ≠ j → α i = β i
  · simp only [eq_true h, ↓reduceIte]
    rw [Finset.sum_eq_single (β j)]
    · have hupd : Function.update α j (β j) = β := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij, h i hij]
      rw [hupd, Pi.single_eq_same, mul_one]
    · intro x _ hne
      have hupd : Function.update α j x ≠ β := fun heq ↦
        hne (by have := congrFun heq j; simpa using this)
      rw [Pi.single_eq_of_ne hupd, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [eq_false h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hupd : Function.update α j x ≠ β := by
      intro heq
      apply h
      intro i hij
      have := congrFun heq i
      rwa [Function.update_of_ne hij] at this
    rw [Pi.single_eq_of_ne hupd, mul_zero]

theorem coordAct_one {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (j : Fin p) :
    coordAct (K := K) (I := I) j 1 = 1 := by
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  dsimp only [coordAct, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
  rw [Finset.sum_eq_single (α j)]
  · simp
  · intro x _ hne
    rw [Pi.single_eq_of_ne (Ne.symm hne), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem coordAct_zero {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (j : Fin p) :
    coordAct (K := K) (I := I) j 0 = 0 := by
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  simp [coordAct]

theorem coordAct_add {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (j : Fin p) (f g : Module.End K (I → K)) :
    coordAct j (f + g) = coordAct j f + coordAct j g := by
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  simp [coordAct, add_mul, Finset.sum_add_distrib]

theorem coordAct_sub {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (j : Fin p) (f g : Module.End K (I → K)) :
    coordAct j (f - g) = coordAct j f - coordAct j g := by
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  simp [coordAct, sub_mul, Finset.sum_sub_distrib]

theorem coordAct_mul {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (j : Fin p) (f g : Module.End K (I → K)) :
    coordAct j (f * g) = coordAct j f * coordAct j g := by
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  dsimp only [coordAct, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hexp : g (Pi.single x (1 : K)) = ∑ y : I, g (Pi.single x 1) y • Pi.single y 1 := by
    funext z; simp [Finset.sum_apply, Pi.single_apply]
  have hf_exp : f (g (Pi.single x 1)) (α j) =
      ∑ y : I, g (Pi.single x 1) y * f (Pi.single y 1) (α j) := by
    conv_lhs => rw [hexp, map_sum]
    simp [Finset.sum_apply]
  rw [hf_exp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Function.update_idem, Function.update_self]; ring

theorem coordAct_pow {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (j : Fin p) (f : Module.End K (I → K)) (n : ℕ) :
    coordAct j (f ^ n) = coordAct j f ^ n := by
  induction n with
  | zero => simp [coordAct_one]
  | succ n ih => rw [pow_succ, pow_succ, coordAct_mul, ih]

theorem coordAct_comm {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {j₁ j₂ : Fin p} (hne : j₁ ≠ j₂) (f g : Module.End K (I → K)) :
    Commute (coordAct j₁ f) (coordAct j₂ g) := by
  rw [Commute, SemiconjBy]
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  dsimp only [coordAct, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Function.update_of_ne hne, Function.update_of_ne hne.symm, Function.update_comm hne]
  ring

/-- Cyclic coordinate shift `σ` on `(Fin p → I) → K`, sending `e_{β 0} ⊗ ... ⊗ e_{β (p-1)}` to
`e_{β (p-1)} ⊗ e_{β 0} ⊗ ... ⊗ e_{β (p-2)}`. -/
def cycShiftTuple (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (I : Type*) :
    Module.End K ((Fin p → I) → K) where
  toFun v α := v (α ∘ cycPerm p (Fact.out : p.Prime).pos)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cycShiftTuple_pow (p : ℕ) [Fact p.Prime] (I : Type*) (k : ℕ)
    (v : (Fin p → I) → K) (α : Fin p → I) :
    (cycShiftTuple K p I ^ k) v α = v (α ∘ ⇑(cycPerm p (Fact.out : p.Prime).pos ^ k)) := by
  induction k generalizing v α with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (cycShiftTuple K p I ^ k) v (α ∘ cycPerm p (Fact.out : p.Prime).pos) = _
    rw [ih]
    congr 1; funext j
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]

theorem cycShiftTuple_pow_p (p : ℕ) [Fact p.Prime] (I : Type*) :
    cycShiftTuple K p I ^ p = 1 := by
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  rw [cycShiftTuple_pow, cycPerm_pow_self]
  rfl

theorem cycShiftTuple_comm_coordAct (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (j : Fin p) (f : Module.End K (I → K)) :
    cycShiftTuple K p I * coordAct j f =
      coordAct (cycPerm p (Fact.out : p.Prime).pos j) f * cycShiftTuple K p I := by
  let σ := cycPerm p (Fact.out : p.Prime).pos
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  dsimp only [cycShiftTuple, coordAct, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 2
  funext i
  by_cases h : i = j
  · subst h; simp
  · have hσ : σ i ≠ σ j := fun h' ↦ h (σ.injective h')
    change Function.update (α ∘ σ) j x i = Function.update α (σ j) x (σ i)
    rw [Function.update_of_ne h, Function.update_of_ne hσ]; rfl

/-- Concrete model of tensor induction `Ten_H^G(h)` on `(Fin p → I) → K`:
`u(v_0 ⊗ ... ⊗ v_{p-1}) = h(v_{p-1}) ⊗ v_0 ⊗ ... ⊗ v_{p-2}`. -/
def tenOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) : Module.End K ((Fin p → I) → K) :=
  coordAct ⟨0, (Fact.out : p.Prime).pos⟩ h * cycShiftTuple K p I

lemma coordAct_pairwise {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) (S : Finset (Fin p)) :
    (S : Set (Fin p)).Pairwise (Function.onFun Commute fun j ↦ coordAct j h) :=
  fun _ _ _ _ hne ↦ coordAct_comm hne h h

theorem tenOp_pow_le (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) : ∀ k ≤ p,
    tenOp K p h ^ k =
      ((Finset.univ.filter fun j : Fin p ↦ j.1 < k).noncommProd
        (fun j ↦ coordAct j h) (coordAct_pairwise h _)) * cycShiftTuple K p I ^ k := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  intro k
  induction k with
  | zero =>
    intro _
    have hemp : (Finset.univ.filter fun j : Fin p ↦ j.1 < 0) = ∅ := by
      ext j; simp
    rw [hemp, Finset.noncommProd_empty]; simp
  | succ k ih =>
    intro hk
    rw [pow_succ', ih (by omega), tenOp, mul_assoc]
    have hshift_prod : ∀ (S : Finset (Fin p)),
        cycShiftTuple K p I * S.noncommProd (fun j ↦ coordAct j h) (coordAct_pairwise h S) =
          (S.map σ.toEmbedding).noncommProd (fun j ↦ coordAct j h) (coordAct_pairwise h _) *
            cycShiftTuple K p I := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [Finset.noncommProd_empty]
      | cons a s ha ihs =>
        rw [Finset.noncommProd_cons, Finset.map_cons, Finset.noncommProd_cons, ← mul_assoc,
          cycShiftTuple_comm_coordAct, mul_assoc, ihs, mul_assoc]
        rfl
    rw [← mul_assoc (cycShiftTuple K p I), hshift_prod]
    let S := Finset.univ.filter fun j : Fin p ↦ j.1 < k
    have hnot0 : (⟨0, hp.pos⟩ : Fin p) ∉ S.map σ.toEmbedding := by
      intro hm
      obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp hm
      have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
      have h0 : (j.1 + 1) % p = 0 := congrArg Fin.val hEq
      have hlt : j.1 + 1 < p := by omega
      rw [Nat.mod_eq_of_lt hlt] at h0
      omega
    have hS1 : (Finset.univ.filter fun j : Fin p ↦ j.1 < k + 1) =
        Finset.cons ⟨0, hp.pos⟩ (S.map σ.toEmbedding) hnot0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_cons, Finset.mem_map,
        Equiv.coe_toEmbedding, S]
      constructor
      · intro hj
        by_cases hj0 : j.1 = 0
        · left; exact Fin.ext hj0
        · right
          refine ⟨⟨j.1 - 1, by omega⟩, by dsimp; omega, Fin.ext ?_⟩
          change (j.1 - 1 + 1) % p = j.1
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.2]
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · dsimp; omega
        · change (i.1 + 1) % p < k + 1
          rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hcongr : (Finset.univ.filter fun j : Fin p ↦ j.1 < k + 1).noncommProd
          (fun j ↦ coordAct j h) (coordAct_pairwise h _) =
        (Finset.cons ⟨0, hp.pos⟩ (S.map σ.toEmbedding) hnot0).noncommProd
          (fun j ↦ coordAct j h) (coordAct_pairwise h _) :=
      Finset.noncommProd_congr hS1 (fun _ _ ↦ rfl) _
    rw [hcongr, Finset.noncommProd_cons, ← mul_assoc, ← mul_assoc,
      mul_assoc _ (cycShiftTuple K p I), ← pow_succ']

/-- `(tenOp K p h) ^ p` acts diagonally as `h ⊗ h ⊗ ... ⊗ h`. -/
theorem tenOp_pow_p (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) :
    tenOp K p h ^ p =
      Finset.univ.noncommProd (fun j : Fin p ↦ coordAct j h)
        (fun _ _ _ _ hne ↦ coordAct_comm hne h h) := by
  have h1 := tenOp_pow_le (K := K) p h p le_rfl
  rw [cycShiftTuple_pow_p, mul_one] at h1
  have huniv : (Finset.univ.filter fun j : Fin p ↦ j.1 < p) = Finset.univ := by
    ext j; simp
  simpa only [huniv] using h1

/-- Power of a commuting `Finset.noncommProd` distributes over the factors. -/
theorem noncommProd_pow {α R : Type*} [Monoid R] (S : Finset α) (f : α → R)
    (hcomm : (S : Set α).Pairwise (Function.onFun Commute f)) (m : ℕ) :
    S.noncommProd f hcomm ^ m =
      S.noncommProd (fun a ↦ f a ^ m)
        (fun _ ha _ hb hne ↦ (hcomm ha hb hne).pow_left m |>.pow_right m) := by
  induction S using Finset.cons_induction with
  | empty =>
    have h1 : (∅ : Finset α).noncommProd f hcomm = 1 := Finset.noncommProd_empty _ _
    have h2 : (∅ : Finset α).noncommProd (fun a ↦ f a ^ m)
        (fun _ ha _ hb hne ↦ (hcomm ha hb hne).pow_left m |>.pow_right m) = 1 :=
      Finset.noncommProd_empty _ _
    rw [h1, h2, one_pow]
  | cons a S ha ih =>
    have hcommS : (S : Set α).Pairwise (Function.onFun Commute f) :=
      fun x hx y hy hne ↦ hcomm (Finset.mem_cons_of_mem hx) (Finset.mem_cons_of_mem hy) hne
    have hca : Commute (f a) (S.noncommProd f hcommS) :=
      Finset.noncommProd_commute _ _ _ _ fun b hb ↦
        hcomm (Finset.mem_cons_self a S) (Finset.mem_cons_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have h1 : (Finset.cons a S ha).noncommProd f hcomm = f a * S.noncommProd f hcommS :=
      Finset.noncommProd_cons _ _ _ _ _
    have h2 : (Finset.cons a S ha).noncommProd (fun b ↦ f b ^ m)
          (fun _ hx _ hy hne ↦ (hcomm hx hy hne).pow_left m |>.pow_right m) =
        f a ^ m * S.noncommProd (fun b ↦ f b ^ m)
          (fun _ hx _ hy hne ↦ (hcommS hx hy hne).pow_left m |>.pow_right m) :=
      Finset.noncommProd_cons _ _ _ _ _
    rw [h1, h2, hca.mul_pow, ih hcommS]

/-- A `Finset.noncommProd` whose factors are all `1` equals `1`. -/
theorem noncommProd_eq_one {α R : Type*} [Monoid R] (S : Finset α) (f : α → R)
    (hcomm : (S : Set α).Pairwise (Function.onFun Commute f)) (h1 : ∀ a ∈ S, f a = 1) :
    S.noncommProd f hcomm = 1 :=
  Finset.noncommProd_induction (p := fun x ↦ x = 1) _ _ _
    (fun _ _ hx hy ↦ by rw [hx, hy, mul_one]) rfl h1

theorem noncommProd_coordAct_pow {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset (Fin p)) (h : Module.End K (I → K)) (n : ℕ) :
    (S.noncommProd (fun j ↦ coordAct j h) (fun _ _ _ _ hne ↦ coordAct_comm hne h h)) ^ n =
      S.noncommProd (fun j ↦ coordAct j (h ^ n))
        (fun _ _ _ _ hne ↦ coordAct_comm hne (h ^ n) (h ^ n)) := by
  change (S.noncommProd (fun j ↦ coordAct j h) (coordAct_pairwise h S)) ^ n =
    S.noncommProd (fun j ↦ coordAct j (h ^ n)) (coordAct_pairwise (h ^ n) S)
  rw [noncommProd_pow]
  exact Finset.noncommProd_congr rfl (fun j _ ↦ (coordAct_pow j h n).symm) _

/-- **Inflation Lemma** (`results/half-spin-oddp-adams-contra.md` §5.1, `3bb4c16`, verified in
`results/half-spin-oddp-adams-factcheck-contra.md` row 11):
if `h ^ s = 1`, then `(tenOp K p h) ^ (p * s) = 1`; in characteristic `p`, if `(h - 1) ^ (p^k) = 0`,
then `(tenOp K p h - 1) ^ (p ^ (k + 1)) = 0`. -/
theorem tenOp_pow_mul_eq_one (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    {h : Module.End K (I → K)} {s : ℕ} (hs : h ^ s = 1) :
    tenOp K p h ^ (p * s) = 1 := by
  rw [pow_mul, tenOp_pow_p, noncommProd_coordAct_pow, hs]
  exact noncommProd_eq_one _ _ _ fun j _ ↦ coordAct_one j

theorem tenOp_inflation (p : ℕ) [Fact p.Prime] [CharP K p] {I : Type*} [Fintype I] [DecidableEq I]
    {h : Module.End K (I → K)} {k : ℕ} (hk : (h - 1) ^ (p ^ k) = 0) :
    (tenOp K p h - 1) ^ (p ^ (k + 1)) = 0 := by
  have hh : h ^ (p ^ k) = 1 := by
    have h1 := sub_one_pow_prime_pow (K := K) p h k
    rw [hk] at h1
    exact sub_eq_zero.mp h1.symm
  have hten := tenOp_pow_mul_eq_one p hh
  have h2 := sub_one_pow_prime_pow (K := K) p (tenOp K p h) (k + 1)
  rw [pow_succ', hten, sub_self] at h2
  rw [pow_succ']
  exact h2

/-- Conjugacy invariance of `tenOp`: an equivalence `e : (I → K) ≃ₗ[K] (J → K)` intertwining `h₁`
and `h₂` induces a tensor-power equivalence `((Fin p → I) → K) ≃ₗ[K] ((Fin p → J) → K)`
intertwining `tenOp K p h₁` and `tenOp K p h₂`. -/
noncomputable def tenOpConjEquiv (p : ℕ) {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : (I → K) ≃ₗ[K] (J → K)) :
    ((Fin p → I) → K) ≃ₗ[K] ((Fin p → J) → K) := by
  let toF : ((Fin p → I) → K) →ₗ[K] ((Fin p → J) → K) :=
    { toFun := fun v β ↦ ∑ α : Fin p → I, (∏ j : Fin p, e (Pi.single (α j) 1) (β j)) * v α
      map_add' := fun x y ↦ funext fun β ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ funext fun β ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring }
  let invF : ((Fin p → J) → K) →ₗ[K] ((Fin p → I) → K) :=
    { toFun := fun w α ↦ ∑ β : Fin p → J, (∏ j : Fin p, e.symm (Pi.single (β j) 1) (α j)) * w β
      map_add' := fun x y ↦ funext fun α ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ funext fun α ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ by ring }
  have hmat_inv : ∀ (x y : J),
      ∑ z : I, e (Pi.single z 1) y * e.symm (Pi.single x 1) z = if y = x then 1 else 0 := by
    intro x y
    have hexp : e.symm (Pi.single x 1) = ∑ z : I, e.symm (Pi.single x 1) z • Pi.single z 1 := by
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : (e (e.symm (Pi.single x 1))) y =
        ∑ z : I, e (Pi.single z 1) y * e.symm (Pi.single x 1) z := by
      conv_lhs => rw [hexp, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
    rw [← h1, e.apply_symm_apply, Pi.single_apply]
  have hmat_inv' : ∀ (x y : I),
      ∑ z : J, e.symm (Pi.single z 1) y * e (Pi.single x 1) z = if y = x then 1 else 0 := by
    intro x y
    have hexp : e (Pi.single x 1) = ∑ z : J, e (Pi.single x 1) z • Pi.single z 1 := by
      funext a; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : (e.symm (e (Pi.single x 1))) y =
        ∑ z : J, e.symm (Pi.single z 1) y * e (Pi.single x 1) z := by
      conv_lhs => rw [hexp, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
    rw [← h1, e.symm_apply_apply, Pi.single_apply]
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · refine LinearMap.ext fun w ↦ funext fun β ↦ ?_
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
      AddHom.coe_mk]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single β]
    · have hprod : ∑ α : Fin p → I,
          (∏ j : Fin p, e (Pi.single (α j) 1) (β j)) *
            ((∏ j : Fin p, e.symm (Pi.single (β j) 1) (α j)) * w β) =
          (∏ j : Fin p,
            ∑ z : I, e (Pi.single z 1) (β j) * e.symm (Pi.single (β j) 1) z) * w β := by
        rw [Finset.prod_univ_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
      rw [hprod]
      have h1 : ∀ j : Fin p, ∑ z : I, e (Pi.single z 1) (β j) * e.symm (Pi.single (β j) 1) z = 1 :=
        fun j ↦ by rw [hmat_inv]; simp
      simp [h1]
    · intro γ _ hγ
      have hprod : ∑ α : Fin p → I,
          (∏ j : Fin p, e (Pi.single (α j) 1) (β j)) *
            ((∏ j : Fin p, e.symm (Pi.single (γ j) 1) (α j)) * w γ) =
          (∏ j : Fin p,
            ∑ z : I, e (Pi.single z 1) (β j) * e.symm (Pi.single (γ j) 1) z) * w γ := by
        rw [Finset.prod_univ_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
      rw [hprod]
      have hex : ∃ j : Fin p, β j ≠ γ j := by
        by_contra hall; push Not at hall; exact hγ (funext hall).symm
      obtain ⟨j₀, hj₀⟩ := hex
      have h0 : ∏ j : Fin p, ∑ z : I, e (Pi.single z 1) (β j) * e.symm (Pi.single (γ j) 1) z = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hmat_inv]; simp [hj₀])
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ β) h
  · refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
      AddHom.coe_mk]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single α]
    · have hprod : ∑ β : Fin p → J,
          (∏ j : Fin p, e.symm (Pi.single (β j) 1) (α j)) *
            ((∏ j : Fin p, e (Pi.single (α j) 1) (β j)) * v α) =
          (∏ j : Fin p,
            ∑ z : J, e.symm (Pi.single z 1) (α j) * e (Pi.single (α j) 1) z) * v α := by
        rw [Finset.prod_univ_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
      rw [hprod]
      have h1 : ∀ j : Fin p, ∑ z : J, e.symm (Pi.single z 1) (α j) * e (Pi.single (α j) 1) z = 1 :=
        fun j ↦ by rw [hmat_inv']; simp
      simp [h1]
    · intro γ _ hγ
      have hprod : ∑ β : Fin p → J,
          (∏ j : Fin p, e.symm (Pi.single (β j) 1) (α j)) *
            ((∏ j : Fin p, e (Pi.single (γ j) 1) (β j)) * v γ) =
          (∏ j : Fin p,
            ∑ z : J, e.symm (Pi.single z 1) (α j) * e (Pi.single (γ j) 1) z) * v γ := by
        rw [Finset.prod_univ_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
      rw [hprod]
      have hex : ∃ j : Fin p, α j ≠ γ j := by
        by_contra hall; push Not at hall; exact hγ (funext hall).symm
      obtain ⟨j₀, hj₀⟩ := hex
      have h0 : ∏ j : Fin p, ∑ z : J, e.symm (Pi.single z 1) (α j) * e (Pi.single (γ j) 1) z = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hmat_inv']; simp [hj₀])
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ α) h

theorem tenOpConjEquiv_map (p : ℕ) [Fact p.Prime] {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {h₁ : Module.End K (I → K)} {h₂ : Module.End K (J → K)}
    (e : (I → K) ≃ₗ[K] (J → K)) (he : ∀ x, e (h₁ x) = h₂ (e x))
    (v : (Fin p → I) → K) :
    tenOpConjEquiv p e (tenOp K p h₁ v) = tenOp K p h₂ (tenOpConjEquiv p e v) := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  have hsingle : ∀ α : Fin p → I,
      tenOpConjEquiv p e (tenOp K p h₁ (Pi.single α 1)) =
        tenOp K p h₂ (tenOpConjEquiv p e (Pi.single α 1)) := fun α ↦ by
    funext β
    have hlhs : tenOpConjEquiv p e (tenOp K p h₁ (Pi.single α 1)) β =
        e (h₁ (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1)) (β ⟨0, hp.pos⟩) *
          ∏ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, e (Pi.single (α (σ.symm j)) 1) (β j) := by
      have hten_single : tenOp K p h₁ (Pi.single α 1) =
          coordAct ⟨0, hp.pos⟩ h₁ (Pi.single (α ∘ σ.symm) 1) := by
        dsimp only [tenOp, Module.End.mul_apply]
        congr 1
        funext γ
        change (Pi.single α (1 : K) : (Fin p → I) → K) (γ ∘ σ) =
          (Pi.single (α ∘ σ.symm) (1 : K) : (Fin p → I) → K) γ
        have hiff : γ ∘ σ = α ↔ γ = α ∘ σ.symm := by
          constructor
          · intro h; funext j; rw [← h]; simp
          · intro h; funext j; rw [h]; simp
        simp [Pi.single_apply, hiff]
      rw [hten_single]
      dsimp only [tenOpConjEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hterm : ∀ γ : Fin p → I,
          (∏ j : Fin p, e (Pi.single (γ j) 1) (β j)) *
              coordAct ⟨0, hp.pos⟩ h₁ (Pi.single (α ∘ σ.symm) 1) γ =
            if ∀ i, i ≠ ⟨0, hp.pos⟩ → γ i = α (σ.symm i) then
              (∏ j : Fin p, e (Pi.single (γ j) 1) (β j)) *
                h₁ (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) (γ ⟨0, hp.pos⟩)
            else 0 := fun γ ↦ by
        rw [coordAct_single]
        change (∏ j : Fin p, e (Pi.single (γ j) 1) (β j)) *
            (if ∀ i, i ≠ ⟨0, hp.pos⟩ → γ i = α (σ.symm i) then
              h₁ (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) (γ ⟨0, hp.pos⟩)
            else 0) = _
        by_cases h : ∀ i, i ≠ ⟨0, hp.pos⟩ → γ i = α (σ.symm i)
        · simp only [eq_true h, ↓reduceIte]
        · simp only [eq_false h, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl fun γ _ ↦ hterm γ, ← Finset.sum_filter]
      have hbij : ∑ γ ∈ Finset.univ.filter (fun γ : Fin p → I ↦
              ∀ i, i ≠ ⟨0, hp.pos⟩ → γ i = α (σ.symm i)),
            (∏ j : Fin p, e (Pi.single (γ j) 1) (β j)) *
              h₁ (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) (γ ⟨0, hp.pos⟩) =
          ∑ x : I, (e (Pi.single x 1) (β ⟨0, hp.pos⟩) *
              ∏ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, e (Pi.single (α (σ.symm j)) 1) (β j)) *
            h₁ (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) x := by
        symm
        refine Finset.sum_bij (fun x _ ↦ Function.update (α ∘ σ.symm) ⟨0, hp.pos⟩ x) ?_ ?_ ?_ ?_
        · intro x _
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, fun i hi ↦ by rw [Function.update_of_ne hi]; rfl⟩
        · intro x₁ _ x₂ _ hEq
          have := congrFun hEq ⟨0, hp.pos⟩; simpa using this
        · intro γ hγ
          have hcond := (Finset.mem_filter.mp hγ).2
          refine ⟨γ ⟨0, hp.pos⟩, Finset.mem_univ _, ?_⟩
          funext i
          by_cases hi : i = ⟨0, hp.pos⟩
          · subst hi; simp
          · rw [Function.update_of_ne hi]; exact (hcond i hi).symm
        · intro x _
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hp.pos⟩),
            Function.update_self]
          congr 2
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; rfl
      rw [hbij]
      have hexp : h₁ (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) =
          ∑ x : I, h₁ (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) x • Pi.single x 1 := by
        funext z; simp [Finset.sum_apply, Pi.single_apply]
      have heval : e (h₁ (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1)) (β ⟨0, hp.pos⟩) =
          ∑ x : I, e (Pi.single x 1) (β ⟨0, hp.pos⟩) *
            h₁ (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) x := by
        conv_lhs => rw [hexp, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [heval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hrhs : tenOp K p h₂ (tenOpConjEquiv p e (Pi.single α 1)) β =
        h₂ (e (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1)) (β ⟨0, hp.pos⟩) *
          ∏ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, e (Pi.single (α (σ.symm j)) 1) (β j) := by
      have hconj_s : ∀ γ : Fin p → J,
          tenOpConjEquiv p e (Pi.single α 1) γ = ∏ j : Fin p, e (Pi.single (α j) 1) (γ j) := by
        intro γ
        dsimp only [tenOpConjEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single α]
        · simp
        · intro α' _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ α) h
      dsimp only [tenOp, Module.End.mul_apply, coordAct, cycShiftTuple, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hterm : ∀ y : J,
          h₂ (Pi.single y 1) (β ⟨0, hp.pos⟩) *
              tenOpConjEquiv p e (Pi.single α 1) (Function.update β ⟨0, hp.pos⟩ y ∘ σ) =
            (h₂ (Pi.single y 1) (β ⟨0, hp.pos⟩) *
              e (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) y) *
            ∏ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, e (Pi.single (α (σ.symm j)) 1) (β j) := by
        intro y
        rw [hconj_s, mul_assoc]
        congr 1
        have hreindex : ∏ j : Fin p, e (Pi.single (α j) 1)
              ((Function.update β ⟨0, hp.pos⟩ y ∘ σ) j) =
            ∏ j : Fin p, e (Pi.single (α (σ.symm j)) 1)
              (Function.update β ⟨0, hp.pos⟩ y j) := by
          refine Fintype.prod_equiv σ _ _ fun j ↦ by simp
        rw [hreindex, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hp.pos⟩),
          Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_mul]
      congr 1
      have hexp : e (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) =
          ∑ y : J, e (Pi.single (α (σ.symm ⟨0, hp.pos⟩)) 1) y • Pi.single y 1 := by
        funext z; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hexp, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    rw [hlhs, hrhs, he]
  have hv : v = ∑ α : Fin p → I, v α • Pi.single α (1 : K) := by
    funext γ; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum, map_sum]
  conv_rhs => rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, hsingle α]

theorem blockCount_tenOp_conj (p : ℕ) [Fact p.Prime] {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {h₁ : Module.End K (I → K)} {h₂ : Module.End K (J → K)}
    (e : (I → K) ≃ₗ[K] (J → K)) (he : ∀ x, e (h₁ x) = h₂ (e x)) (c : ℕ) :
    blockCount (tenOp K p h₁) c = blockCount (tenOp K p h₂) c :=
  blockCount_conj' _ _ (tenOpConjEquiv p e) (tenOpConjEquiv_map p e he) c

/-- Explicit equivalence `((Fin p → Fin 2) → K) ≃ₗ[K] BoolAlg K p` sending `α ↦ {j | α j = 0}`,
intertwining `tenOp K p (jordanBlock K 2)` with `tenJ2Op K p`. -/
def tenOpJ2EquivBoolAlg (K : Type*) [Field K] (p : ℕ) :
    ((Fin p → Fin 2) → K) ≃ₗ[K] BoolAlg K p where
  toFun v S := v fun j ↦ if j ∈ S then 0 else 1
  invFun f α := f (Finset.univ.filter fun j ↦ α j = 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun α ↦ congrArg v (funext fun j ↦ by
    rcases Fin.eq_zero_or_eq_succ (α j) with h | ⟨i, h⟩
    · simp [h]
    · fin_cases i; simp [h])
  right_inv f := funext fun S ↦ congrArg f (by ext j; by_cases hj : j ∈ S <;> simp [hj])

theorem tenOp_jordanBlock_two_conj_tenJ2Op (p : ℕ) [Fact p.Prime]
    (v : (Fin p → Fin 2) → K) :
    tenOpJ2EquivBoolAlg K p (tenOp K p (jordanBlock K 2) v) =
      tenJ2Op K p (tenOpJ2EquivBoolAlg K p v) := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  funext S
  change ∑ x : Fin 2, jordanBlock K 2 (Pi.single x 1) (if (⟨0, hp.pos⟩ : Fin p) ∈ S then 0 else 1) *
      v (Function.update (fun j ↦ if j ∈ S then 0 else 1) ⟨0, hp.pos⟩ x ∘ σ) =
    boolMul (boolOne K p + boolMon K {⟨0, hp.pos⟩})
      (boolShift K p (tenOpJ2EquivBoolAlg K p v)) S
  rw [add_boolMul, Pi.add_apply, one_boolMul]
  have hy0 : boolMul (boolMon K ({⟨0, hp.pos⟩} : Finset (Fin p)))
      (boolShift K p (tenOpJ2EquivBoolAlg K p v)) S =
      if (⟨0, hp.pos⟩ : Fin p) ∈ S then
        boolShift K p (tenOpJ2EquivBoolAlg K p v) (S.erase ⟨0, hp.pos⟩)
      else 0 := by
    simp only [boolMul, boolMon]
    by_cases h0 : (⟨0, hp.pos⟩ : Fin p) ∈ S
    · simp only [h0, ↓reduceIte]
      rw [Finset.sum_eq_single ({⟨0, hp.pos⟩} : Finset (Fin p))]
      · rw [Pi.single_eq_same, one_mul, Finset.sdiff_singleton_eq_erase]
      · intro T _ hT; rw [Pi.single_eq_of_ne hT, zero_mul]
      · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr h0)) h
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hne : T ≠ {⟨0, hp.pos⟩} := fun heq ↦
        h0 (Finset.singleton_subset_iff.mp (heq ▸ Finset.mem_powerset.mp hT))
      rw [Pi.single_eq_of_ne hne, zero_mul]
  rw [hy0, Fin.sum_univ_two]
  have hjb : ∀ x y : Fin 2, jordanBlock K 2 (Pi.single x (1 : K)) y =
      if y = x ∨ (y = 0 ∧ x = 1) then 1 else 0 := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [jordanBlock, shift]
  have hshift_eq : ∀ T : Finset (Fin p),
      boolShift K p (tenOpJ2EquivBoolAlg K p v) T =
        v (fun j ↦ if σ j ∈ T then 0 else 1) := fun T ↦ by
    change v (fun j ↦ if j ∈ T.map σ.symm.toEmbedding then 0 else 1) = _
    congr 1; funext j
    have hiff : j ∈ T.map σ.symm.toEmbedding ↔ σ j ∈ T := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨a, ha, hEq⟩ ↦ by rw [← hEq, Equiv.apply_symm_apply]; exact ha,
        fun h ↦ ⟨σ j, h, Equiv.symm_apply_apply σ j⟩⟩
    simp only [hiff]
  by_cases h0 : (⟨0, hp.pos⟩ : Fin p) ∈ S
  · simp only [h0, ↓reduceIte, hjb, true_or, and_self, or_true, one_mul, hshift_eq]
    congr 1
    · congr 1; funext j
      change Function.update (fun j ↦ if j ∈ S then 0 else 1) ⟨0, hp.pos⟩ 0 (σ j) =
        if σ j ∈ S then 0 else 1
      by_cases hj : σ j = ⟨0, hp.pos⟩
      · rw [hj, Function.update_self]; simp only [h0, ↓reduceIte]
      · rw [Function.update_of_ne hj]
    · congr 1; funext j
      change Function.update (fun j ↦ if j ∈ S then 0 else 1) ⟨0, hp.pos⟩ 1 (σ j) =
        if σ j ∈ S.erase ⟨0, hp.pos⟩ then 0 else 1
      by_cases hj : σ j = ⟨0, hp.pos⟩
      · rw [hj, Function.update_self]; simp only [Finset.notMem_erase, ↓reduceIte]
      · rw [Function.update_of_ne hj]
        have hmem : σ j ∈ S.erase ⟨0, hp.pos⟩ ↔ σ j ∈ S := by
          simp only [Finset.mem_erase, ne_eq, hj, not_false_eq_true, true_and]
        simp only [hmem]
  · simp only [h0, ↓reduceIte, hjb, hshift_eq]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, false_and, or_false, ↓reduceIte, zero_mul, one_mul, zero_add, add_zero]
    congr 1; funext j
    change Function.update (fun j ↦ if j ∈ S then 0 else 1) ⟨0, hp.pos⟩ 1 (σ j) =
      if σ j ∈ S then 0 else 1
    by_cases hj : σ j = ⟨0, hp.pos⟩
    · rw [hj, Function.update_self]; simp only [h0, ↓reduceIte]
    · rw [Function.update_of_ne hj]

/-- **Theorem 2 in `tenOp` form**: `tenOp K p (jordanBlock K 2) ≡ J_{p² - p + 2} (mod I_p)`. -/
theorem tenOp_jordanBlock_two_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    SameModIp p (tenOp K p (jordanBlock K 2)) (jordanBlock K (p ^ 2 - p + 2)) := by
  intro c hc
  rw [blockCount_conj' _ _ (tenOpJ2EquivBoolAlg K p) (tenOp_jordanBlock_two_conj_tenJ2Op p) c]
  exact theorem2_ten_J2 p hp_odd c hc

/-- Product-space tensor operator on `(A × B) → K` induced by `f : End K (A → K)` and
`g : End K (B → K)`. -/
def prodFunOp {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (f : Module.End K (A → K)) (g : Module.End K (B → K)) :
    Module.End K ((A × B) → K) where
  toFun v ab := ∑ x : A, ∑ y : B, f (Pi.single x 1) ab.1 * g (Pi.single y 1) ab.2 * v (x, y)
  map_add' v w := funext fun ab ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun ab ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Explicit equivalence `((A × B) → K) ≃ₗ[K] ((A → K) ⊗[K] (B → K))` intertwining `prodFunOp f g`
with `TensorProduct.map f g`. -/
noncomputable def prodFunEquivTensor (K : Type*) [Field K] (A B : Type*)
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    ((A × B) → K) ≃ₗ[K] ((A → K) ⊗[K] (B → K)) := by
  let toF : ((A × B) → K) →ₗ[K] ((A → K) ⊗[K] (B → K)) :=
    { toFun := fun v ↦
        ∑ a : A, ∑ b : B, v (a, b) • (Pi.single a (1 : K) ⊗ₜ[K] Pi.single b (1 : K))
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let invF : ((A → K) ⊗[K] (B → K)) →ₗ[K] ((A × B) → K) :=
    TensorProduct.lift
      { toFun := fun f ↦
          { toFun := fun g ab ↦ f ab.1 * g ab.2
            map_add' := fun g₁ g₂ ↦ funext fun ab ↦ by simp [mul_add]
            map_smul' := fun c g ↦ funext fun ab ↦ by simp [mul_left_comm] }
        map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ funext fun ab ↦ by simp [add_mul]
        map_smul' := fun c f ↦ LinearMap.ext fun g ↦ funext fun ab ↦ by simp [mul_assoc] }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply TensorProduct.ext'
    intro f g
    change toF (fun ab ↦ f ab.1 * g ab.2) = f ⊗ₜ[K] g
    dsimp only [toF, LinearMap.coe_mk, AddHom.coe_mk]
    have hf : f = ∑ a : A, f a • Pi.single a (1 : K) := by
      funext x; simp [Finset.sum_apply, Pi.single_apply]
    have hg : g = ∑ b : B, g b • Pi.single b (1 : K) := by
      funext y; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hf, hg, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_smul, mul_comm]
  · refine LinearMap.ext fun v ↦ funext fun ab ↦ ?_
    change invF (∑ a : A, ∑ b : B, v (a, b) • (Pi.single a (1 : K) ⊗ₜ[K] Pi.single b (1 : K))) ab =
      v ab
    rw [map_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single ab.1]
    · rw [map_sum]; simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single ab.2]
      · rw [map_smul]; simp [invF]
      · intro b _ hb
        rw [map_smul]; simp [invF, Pi.single_eq_of_ne (Ne.symm hb)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      rw [map_sum]; simp only [Finset.sum_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [map_smul]; simp [invF, Pi.single_eq_of_ne (Ne.symm ha)]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem prodFunEquivTensor_map {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (f : Module.End K (A → K)) (g : Module.End K (B → K))
    (v : (A × B) → K) :
    prodFunEquivTensor K A B (prodFunOp f g v) =
      TensorProduct.map f g (prodFunEquivTensor K A B v) := by
  apply (prodFunEquivTensor K A B).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext ab
  change prodFunOp f g v ab =
    (prodFunEquivTensor K A B).symm
      (TensorProduct.map f g
        (∑ x : A, ∑ y : B, v (x, y) • (Pi.single x (1 : K) ⊗ₜ[K] Pi.single y (1 : K)))) ab
  rw [map_sum, map_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_sum, map_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, map_smul, TensorProduct.map_tmul]
  change f (Pi.single x 1) ab.1 * g (Pi.single y 1) ab.2 * v (x, y) =
    v (x, y) * (f (Pi.single x 1) ab.1 * g (Pi.single y 1) ab.2)
  ring

/-- Dependent coordinatewise operator on `(∀ j : ι, Fin (d j)) → K`. -/
def dCoordAct {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι)
    (f : Module.End K (Fin (d j) → K)) :
    Module.End K ((∀ i : ι, Fin (d i)) → K) where
  toFun v α := ∑ x : Fin (d j), f (Pi.single x 1) (α j) * v (Function.update α j x)
  map_add' v w := funext fun α ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun α ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring

theorem dCoordAct_one {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι) :
    dCoordAct (K := K) d j 1 = 1 := by
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  dsimp only [dCoordAct, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
  rw [Finset.sum_eq_single (α j)]
  · simp
  · intro x _ hne; rw [Pi.single_eq_of_ne (Ne.symm hne), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dCoordAct_mul {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι)
    (f g : Module.End K (Fin (d j) → K)) :
    dCoordAct d j (f * g) = dCoordAct d j f * dCoordAct d j g := by
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  dsimp only [dCoordAct, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hexp : g (Pi.single x (1 : K)) = ∑ y : Fin (d j), g (Pi.single x 1) y • Pi.single y 1 := by
    funext z; simp [Finset.sum_apply, Pi.single_apply]
  have hf_exp : f (g (Pi.single x 1)) (α j) =
      ∑ y : Fin (d j), g (Pi.single x 1) y * f (Pi.single y 1) (α j) := by
    conv_lhs => rw [hexp, map_sum]
    simp [Finset.sum_apply]
  rw [hf_exp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Function.update_idem, Function.update_self]; ring

theorem dCoordAct_pow {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (j : ι)
    (f : Module.End K (Fin (d j) → K)) (n : ℕ) :
    dCoordAct d j (f ^ n) = dCoordAct d j f ^ n := by
  induction n with
  | zero => simp [dCoordAct_one]
  | succ n ih => rw [pow_succ, pow_succ, dCoordAct_mul, ih]

theorem dCoordAct_comm {ι : Type*} [DecidableEq ι] (d : ι → ℕ)
    {j₁ j₂ : ι} (hne : j₁ ≠ j₂)
    (f : Module.End K (Fin (d j₁) → K)) (g : Module.End K (Fin (d j₂) → K)) :
    Commute (dCoordAct d j₁ f) (dCoordAct d j₂ g) := by
  rw [Commute, SemiconjBy]
  refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
  dsimp only [dCoordAct, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Function.update_of_ne hne, Function.update_of_ne hne.symm, Function.update_comm hne]
  ring

theorem dCoordAct_pairwise {ι : Type*} [DecidableEq ι] (d : ι → ℕ)
    (f : ∀ j : ι, Module.End K (Fin (d j) → K)) (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute fun j ↦ dCoordAct d j (f j)) :=
  fun _ _ _ _ hne ↦ dCoordAct_comm d hne _ _

/-- Tensor product of coordinate operators `∏_j dCoordAct d j (f j)` is free over `C_{p^k}`
whenever every factor satisfies `(f j) ^ (p^k) = 1` and at least one factor `j₀` is free. -/
theorem blockCount_dCoordAct_prod_free (p : ℕ) [Fact p.Prime] [CharP K p] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (f : ∀ j : ι, Module.End K (Fin (d j) → K))
    (k : ℕ) (hpow : ∀ j, (f j) ^ (p ^ k) = 1)
    (j₀ : ι) (hfree0 : ∀ c, c ≠ p ^ k → blockCount (f j₀) c = 0)
    (hzero0 : (f j₀ - 1) ^ (p ^ k) = 0) (c : ℕ) (hc : c ≠ p ^ k) :
    blockCount (Finset.univ.noncommProd (fun j ↦ dCoordAct d j (f j))
      (fun _ _ _ _ hne ↦ dCoordAct_comm d hne _ _)) c = 0 := by
  let Rest := {j : ι // j ≠ j₀}
  let dR : Rest → ℕ := fun j ↦ d j.1
  let splitEquiv : (∀ j : ι, Fin (d j)) ≃ ((∀ j : Rest, Fin (dR j)) × Fin (d j₀)) :=
    { toFun := fun α ↦ (fun j ↦ α j.1, α j₀)
      invFun := fun p j ↦ if h : j = j₀ then h ▸ p.2 else p.1 ⟨j, h⟩
      left_inv := fun α ↦ funext fun j ↦ by
        by_cases h : j = j₀
        · subst h; simp
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨r, x⟩ ↦ Prod.ext (funext fun ⟨j, hj⟩ ↦ by simp [hj]) (by simp) }
  let eSplit : ((∀ j : ι, Fin (d j)) → K) ≃ₗ[K] (((∀ j : Rest, Fin (dR j)) × Fin (d j₀)) → K) :=
    { toFun := fun v p ↦ v (splitEquiv.symm p)
      invFun := fun w α ↦ w (splitEquiv α)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ by simp
      right_inv := fun w ↦ funext fun p ↦ by simp }
  let fR : ∀ j : Rest, Module.End K (Fin (dR j) → K) := fun j ↦ f j.1
  let Hrest : Module.End K ((∀ j : Rest, Fin (dR j)) → K) :=
    Finset.univ.noncommProd (fun j : Rest ↦ dCoordAct dR j (fR j)) (dCoordAct_pairwise dR fR _)
  have hHrest_pow : Hrest ^ (p ^ k) = 1 := by
    have hpow_S : ∀ (S : Finset Rest),
        (S.noncommProd (fun j : Rest ↦ dCoordAct dR j (fR j))
          (dCoordAct_pairwise dR fR S)) ^ (p ^ k) = 1 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [Finset.noncommProd_empty]
      | cons a s ha ih =>
        rw [Finset.noncommProd_cons]
        have hcomm : Commute (dCoordAct dR a (fR a))
            (s.noncommProd (fun j : Rest ↦ dCoordAct dR j (fR j))
              (dCoordAct_pairwise dR fR s)) := by
          refine Finset.noncommProd_induction (p := fun x ↦ Commute (dCoordAct dR a (fR a)) x)
            _ _ _ (fun _ _ hx hy ↦ hx.mul_right hy) (Commute.one_right _) fun j hj ↦ ?_
          exact dCoordAct_comm dR (j₁ := a) (j₂ := j) (fun heq ↦ ha (heq ▸ hj)) (fR a) (fR j)
        rw [hcomm.mul_pow, ← dCoordAct_pow, hpow a.1, dCoordAct_one, ih, one_mul]
    exact hpow_S Finset.univ
  have heSplit_rest : ∀ (j : Rest) (v : (∀ i : ι, Fin (d i)) → K),
      eSplit (dCoordAct d j.1 (f j.1) v) = prodFunOp (dCoordAct dR j (fR j)) 1 (eSplit v) := by
    intro j v
    funext ⟨r, z⟩
    change ∑ x : Fin (d j.1), f j.1 (Pi.single x 1) (splitEquiv.symm (r, z) j.1) *
        v (Function.update (splitEquiv.symm (r, z)) j.1 x) =
      ∑ x : (∀ i : Rest, Fin (dR i)), ∑ y : Fin (d j₀),
        dCoordAct dR j (fR j) (Pi.single x 1) r *
          (1 : Module.End K (Fin (d j₀) → K)) (Pi.single y 1) z *
          v (splitEquiv.symm (x, y))
    have hinner : ∀ x : (∀ i : Rest, Fin (dR i)),
        (∑ y : Fin (d j₀), dCoordAct dR j (fR j) (Pi.single x 1) r *
            (1 : Module.End K (Fin (d j₀) → K)) (Pi.single y 1) z *
            v (splitEquiv.symm (x, y))) =
          dCoordAct dR j (fR j) (Pi.single x 1) r * v (splitEquiv.symm (x, z)) := fun x ↦ by
      rw [Finset.sum_eq_single z]
      · simp
      · intro y _ hy; simp [Pi.single_eq_of_ne (Ne.symm hy)]
      · intro h; exact absurd (Finset.mem_univ z) h
    conv_rhs => rw [Finset.sum_congr rfl fun x _ ↦ hinner x]
    have hcoeff : ∀ x : (∀ i : Rest, Fin (dR i)),
        dCoordAct dR j (fR j) (Pi.single x 1) r =
          if ∀ i : Rest, i ≠ j → r i = x i then f j.1 (Pi.single (x j) 1) (r j) else 0 := by
      intro x
      dsimp only [dCoordAct, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : ∀ i : Rest, i ≠ j → r i = x i
      · simp only [eq_true h, ↓reduceIte]
        rw [Finset.sum_eq_single (x j)]
        · have hupd : Function.update r j (x j) = x := by
            funext i; by_cases hij : i = j
            · subst hij; simp
            · rw [Function.update_of_ne hij, h i hij]
          rw [hupd, Pi.single_eq_same, mul_one]
        · intro y _ hy
          have hupd : Function.update r j y ≠ x := fun heq ↦
            hy (by have := congrFun heq j; simpa using this)
          rw [Pi.single_eq_of_ne hupd, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [eq_false h, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hupd : Function.update r j y ≠ x := fun heq ↦ h fun i hi ↦ by
          have := congrFun heq i; rwa [Function.update_of_ne hi] at this
        rw [Pi.single_eq_of_ne hupd, mul_zero]
    conv_rhs => rw [Finset.sum_congr rfl fun x _ ↦ by rw [hcoeff x]]
    have hsplit_ite : ∀ x : (∀ i : Rest, Fin (dR i)),
        (if ∀ i : Rest, i ≠ j → r i = x i then f j.1 (Pi.single (x j) 1) (r j) else 0) *
            v (splitEquiv.symm (x, z)) =
          if ∀ i : Rest, i ≠ j → r i = x i then
            f j.1 (Pi.single (x j) 1) (r j) * v (splitEquiv.symm (x, z))
          else 0 := fun x ↦ by split_ifs <;> simp
    conv_rhs => rw [Finset.sum_congr rfl fun x _ ↦ hsplit_ite x, ← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ ↦ Function.update r j x) ?_ ?_ ?_ ?_
    · intro x _; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun i hi ↦ by rw [Function.update_of_ne hi]⟩
    · intro x₁ _ x₂ _ hEq; have := congrFun hEq j; simpa using this
    · intro x hx
      refine ⟨x j, Finset.mem_univ _, funext fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij]; exact (Finset.mem_filter.mp hx).2 i hij
    · intro x _
      simp only [Function.update_self]
      congr 2
      · simp only [splitEquiv, Equiv.coe_fn_symm_mk, j.2, ↓reduceDIte]
        have hr_eta : ∀ (a : Rest) (h : a.1 ≠ j₀), r ⟨a.1, h⟩ = r a := fun ⟨_, _⟩ _ ↦ rfl
        rw [hr_eta]
      · funext i
        by_cases hi0 : i = j₀
        · subst hi0; simp [Function.update_of_ne (Ne.symm j.2), splitEquiv]
        · by_cases hij : i = j.1
          · subst hij
            simp only [splitEquiv, Equiv.coe_fn_symm_mk, hi0, ↓reduceDIte, Function.update_self]
            have hupd_eta : ∀ (a : Rest) (v : Fin (dR a)) (h : a.1 ≠ j₀),
                Function.update r a v ⟨a.1, h⟩ = v := fun ⟨_, _⟩ _ _ ↦ Function.update_self _ _ _
            exact (hupd_eta j x hi0).symm
          · have hne : (⟨i, hi0⟩ : Rest) ≠ j := fun h ↦ hij (congrArg Subtype.val h)
            simp [splitEquiv, hi0, Function.update_of_ne hij, Function.update_of_ne hne]
  have heSplit_j0 : ∀ v : (∀ i : ι, Fin (d i)) → K,
      eSplit (dCoordAct d j₀ (f j₀) v) = prodFunOp 1 (f j₀) (eSplit v) := by
    intro v
    funext ⟨r, z⟩
    dsimp only [eSplit, prodFunOp, dCoordAct, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Module.End.one_apply, Pi.single_eq_same, one_mul]
      congr 2
      · simp [splitEquiv]
      · funext i
        by_cases hi0 : i = j₀
        · subst hi0; simp [splitEquiv]
        · simp [splitEquiv, hi0]
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [Pi.single_eq_of_ne (Ne.symm hx)]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hprodFunOp_mul : ∀ (A₁ A₂ : Module.End K ((∀ j : Rest, Fin (dR j)) → K))
      (B₁ B₂ : Module.End K (Fin (d j₀) → K)),
      prodFunOp A₁ B₁ * prodFunOp A₂ B₂ = prodFunOp (A₁ * A₂) (B₁ * B₂) := by
    intro A₁ A₂ B₁ B₂
    refine LinearMap.ext fun v ↦ ?_
    apply (prodFunEquivTensor K _ _).injective
    rw [Module.End.mul_apply, prodFunEquivTensor_map, prodFunEquivTensor_map,
      prodFunEquivTensor_map, ← Module.End.mul_apply, ← TensorProduct.map_mul]
  have hconj_all : ∀ v, eSplit (Finset.univ.noncommProd (fun j ↦ dCoordAct d j (f j))
        (dCoordAct_pairwise d f _) v) =
      prodFunOp Hrest (f j₀) (eSplit v) := by
    let emb : Rest ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    have hnot0 : j₀ ∉ Finset.univ.map emb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      exact fun x ↦ x.2
    have huniv : Finset.univ = Finset.cons j₀ (Finset.univ.map emb) hnot0 := by
      ext j; simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, true_and, true_iff]
      by_cases hj : j = j₀
      · left; exact hj
      · right; exact ⟨⟨j, hj⟩, rfl⟩
    have hrest_eq : ∀ (S : Finset Rest) (v : (∀ i : ι, Fin (d i)) → K),
        eSplit ((S.map emb).noncommProd (fun j ↦ dCoordAct d j (f j))
          (dCoordAct_pairwise d f _) v) =
        prodFunOp (S.noncommProd (fun j : Rest ↦ dCoordAct dR j (fR j))
          (dCoordAct_pairwise dR fR S)) 1 (eSplit v) := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        intro v
        have h1 : prodFunOp (K := K) (A := ∀ j : Rest, Fin (dR j)) (B := Fin (d j₀)) 1 1 = 1 := by
          refine LinearMap.ext fun w ↦ ?_
          apply (prodFunEquivTensor K _ _).injective
          rw [prodFunEquivTensor_map]
          simp
        simp [Finset.noncommProd_empty, h1]
      | cons a s ha ih =>
        intro v
        have hmap_cons : ((Finset.cons a s ha).map emb).noncommProd
              (fun j ↦ dCoordAct d j (f j)) (dCoordAct_pairwise d f _) =
            dCoordAct d a.1 (f a.1) *
              (s.map emb).noncommProd (fun j ↦ dCoordAct d j (f j)) (dCoordAct_pairwise d f _) := by
          have h1 := Finset.noncommProd_cons (s := s.map emb) (a := emb a)
            (f := fun j ↦ dCoordAct d j (f j))
            (ha := by simp [ha]) (comm := dCoordAct_pairwise d f _)
          have h2 : ((Finset.cons a s ha).map emb).noncommProd
                (fun j ↦ dCoordAct d j (f j)) (dCoordAct_pairwise d f _) =
              (Finset.cons (emb a) (s.map emb) (by simp [ha])).noncommProd
                (fun j ↦ dCoordAct d j (f j)) (dCoordAct_pairwise d f _) :=
            Finset.noncommProd_congr (Finset.map_cons emb a s ha) (fun _ _ ↦ rfl) _
          rw [h2, h1]; rfl
        rw [hmap_cons, Finset.noncommProd_cons, Module.End.mul_apply, heSplit_rest a, ih,
          ← Module.End.mul_apply, hprodFunOp_mul, one_mul]
    intro v
    have hcongr : Finset.univ.noncommProd (fun j ↦ dCoordAct d j (f j)) (dCoordAct_pairwise d f _) =
        (Finset.cons j₀ (Finset.univ.map emb) hnot0).noncommProd
          (fun j ↦ dCoordAct d j (f j)) (dCoordAct_pairwise d f _) :=
      Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) _
    rw [hcongr, Finset.noncommProd_cons, Module.End.mul_apply, heSplit_j0, hrest_eq Finset.univ,
      ← Module.End.mul_apply, hprodFunOp_mul, one_mul, mul_one]
  let eAll := eSplit.trans (prodFunEquivTensor K _ _)
  have hconj_ten : ∀ v, eAll (Finset.univ.noncommProd (fun j ↦ dCoordAct d j (f j))
        (fun _ _ _ _ hne ↦ dCoordAct_comm d hne _ _) v) =
      TensorProduct.map Hrest (f j₀) (eAll v) := fun v ↦ by
    change prodFunEquivTensor K _ _ (eSplit (Finset.univ.noncommProd
      (fun j ↦ dCoordAct d j (f j)) (dCoordAct_pairwise d f _) v)) = _
    rw [hconj_all, prodFunEquivTensor_map]
    rfl
  rw [blockCount_conj' _ _ eAll hconj_ten c,
    blockCount_tensor_of_free_right p k Hrest hHrest_pow (f j₀) hzero0 hfree0 c]
  simp [hc]

end TensorInduction

/-! ### 3. Ten–Heller Lemma (`results/half-spin-oddp-adams-contra.md` §5.2, `3bb4c16`) -/

section TenHeller

variable {K : Type*} [Field K]

/-- For `q = p ^ i` (`i ≥ 1`), `tenOp K p (jordanBlock K q)` is free over `K[C_{pq}]`
(every Jordan block has size `p * q`). Generalizes the exact `p = 3` data `Ten(J_3) ≡ 0`,
`Ten(J_9) ≡ 0 (mod I_3)` of `results/half-spin-oddp-solve.md` §7 (`f21407e`) to all primes `p`
and all `i ≥ 1` (see also `tenOp_cyclicIndOp_inIp`, `solve.md` Lemma 7.2(c)). -/
theorem tenOp_jordanBlock_prime_pow_free (p : ℕ) [Fact p.Prime] [CharP K p] {i : ℕ}
    (hi : 1 ≤ i) (c : ℕ) (hc : c ≠ p * p ^ i) :
    blockCount (tenOp K p (jordanBlock K (p ^ i))) c = 0 := by
  have hp : p.Prime := Fact.out
  let q := p ^ i
  have : NeZero q := ⟨(pow_pos hp.pos i).ne'⟩
  -- Conjugate `jordanBlock K q` to `cycOp K q` via `cycOpEquiv`.
  have hcyc_conj : ∀ d, blockCount (tenOp K p (jordanBlock K q)) d =
      blockCount (tenOp K p (cycOp K q)) d := fun d ↦
    blockCount_tenOp_conj p (cycOpEquiv K p i) (cycOpEquiv_map p i) d
  rw [hcyc_conj c]
  -- `tenOp K p (cycOp K q)` is the pure permutation operator `permOp K τ` on `Fin p → ZMod q`!
  let σ := cycPerm p hp.pos
  let τ : Equiv.Perm (Fin p → ZMod q) :=
    { toFun := fun α j ↦ if j.1 = 0 then α (σ.symm ⟨0, hp.pos⟩) + 1 else α (σ.symm j)
      invFun := fun α j ↦ if σ j = ⟨0, hp.pos⟩ then α ⟨0, hp.pos⟩ - 1 else α (σ j)
      left_inv := fun α ↦ funext fun j ↦ by
        by_cases h : σ j = ⟨0, hp.pos⟩
        · simp only [h, ↓reduceIte, add_sub_cancel_right]
          have hsymm : σ.symm ⟨0, hp.pos⟩ = j := by rw [← h]; simp
          rw [hsymm]
        · have hne : (σ j).1 ≠ 0 := fun h0 ↦ h (Fin.ext h0)
          simp only [h, hne, ↓reduceIte, Equiv.symm_apply_apply]
      right_inv := fun α ↦ funext fun j ↦ by
        by_cases h : j.1 = 0
        · have hj : j = ⟨0, hp.pos⟩ := Fin.ext h
          subst hj
          simp only [↓reduceIte, Equiv.apply_symm_apply, sub_add_cancel]
        · have hjne : j ≠ ⟨0, hp.pos⟩ := fun h0 ↦ h (congrArg Fin.val h0)
          simp only [h, ↓reduceIte, Equiv.apply_symm_apply, hjne] }
  have hten_eq : tenOp K p (cycOp K q) = permOp K τ := by
    refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
    dsimp only [tenOp, Module.End.mul_apply, coordAct, cycShiftTuple, permOp, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [Finset.sum_eq_single (α ⟨0, hp.pos⟩ - 1)]
    · rw [cycOp_single, sub_add_cancel, Pi.single_eq_same, one_mul]
      congr 1; funext j
      change Function.update α ⟨0, hp.pos⟩ (α ⟨0, hp.pos⟩ - 1) (σ j) =
        if σ j = ⟨0, hp.pos⟩ then α ⟨0, hp.pos⟩ - 1 else α (σ j)
      by_cases h : σ j = ⟨0, hp.pos⟩
      · rw [h, Function.update_self]; simp only [↓reduceIte]
      · rw [Function.update_of_ne h]; simp only [h, ↓reduceIte]
    · intro x _ hne
      rw [cycOp_single]
      have hne' : α ⟨0, hp.pos⟩ ≠ x + 1 := fun h ↦ hne (eq_sub_of_add_eq h.symm)
      rw [Pi.single_eq_of_ne hne', zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Compute `τ ^ p α j = α j + 1` and coordinate sum `∑ j, (τ α) j = (∑ j, α j) + 1`.
  have hτ_sum : ∀ α : Fin p → ZMod q, ∑ j : Fin p, τ α j = (∑ j : Fin p, α j) + 1 := fun α ↦ by
    have hsplit : ∀ j : Fin p, τ α j = α (σ.symm j) + if j = ⟨0, hp.pos⟩ then 1 else 0 := by
      intro j; by_cases hj : j = ⟨0, hp.pos⟩
      · subst hj; simp [τ]
      · have hne : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        change (if j.1 = 0 then _ else _) = _
        simp only [hne, hj, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
  have hτ_pow_sum : ∀ (t : ℕ) (α : Fin p → ZMod q),
      ∑ j : Fin p, (τ ^ t) α j = (∑ j : Fin p, α j) + (t : ZMod q) := by
    intro t; induction t with
    | zero => intro α; simp
    | succ t ih =>
      intro α
      rw [pow_succ', Equiv.Perm.mul_apply, hτ_sum, ih, Nat.cast_succ, add_assoc]
  have hτ_pow_le : ∀ k ≤ p, ∀ (α : Fin p → ZMod q) (j : Fin p),
      (τ ^ k) α j = α ((σ ^ k).symm j) + if j.1 < k then 1 else 0 := by
    intro k; induction k with
    | zero => intro _ α j; simp; rfl
    | succ k ih =>
      intro hk α j
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases hj0 : j.1 = 0
      · have hj : j = ⟨0, hp.pos⟩ := Fin.ext hj0
        subst hj
        change (τ ^ k) α (σ.symm ⟨0, hp.pos⟩) + 1 = _
        rw [ih (by omega)]
        have hnot : ¬ (σ.symm ⟨0, hp.pos⟩).1 < k := by
          change ¬ (0 + p - 1) % p < k
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hlt : (0 : ℕ) < k + 1 := Nat.succ_pos k
        simp only [hnot, ↓reduceIte, add_zero, hlt]
        congr 2
      · have hτ_step : τ ((τ ^ k) α) j = (τ ^ k) α (σ.symm j) := by
          change (if j.1 = 0 then _ else _) = _; simp only [hj0, ↓reduceIte]
        rw [hτ_step, ih (by omega)]
        have hval : (σ.symm j).1 = j.1 - 1 := by
          change (j.1 + p - 1) % p = j.1 - 1
          rw [show j.1 + p - 1 = (j.1 - 1) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hiff : (σ.symm j).1 < k ↔ j.1 < k + 1 := by rw [hval]; omega
        simp only [hiff]
        congr 2
  have hτ_pow_p : ∀ (α : Fin p → ZMod q) (j : Fin p), (τ ^ p) α j = α j + 1 := fun α j ↦ by
    rw [hτ_pow_le p le_rfl α j, cycPerm_pow_self]
    simp [j.2]; rfl
  have hτ_pow_pmul : ∀ (k : ℕ) (α : Fin p → ZMod q) (j : Fin p),
      (τ ^ (p * k)) α j = α j + (k : ZMod q) := by
    intro k; induction k with
    | zero => intro α j; simp
    | succ k ih =>
      intro α j
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, ih, hτ_pow_p, Nat.cast_succ]
      ring
  have hτ_ord : τ ^ (p ^ (i + 1)) = 1 := by
    refine Equiv.ext fun α ↦ funext fun j ↦ ?_
    rw [pow_succ', hτ_pow_pmul, ZMod.natCast_self, add_zero]; rfl
  have hfree : ∀ (α : Fin p → ZMod q) (t : Fin (p ^ (i + 1))), 0 < t.1 → (τ ^ t.1) α ≠ α := by
    intro α t ht hfix
    have hsum_eq := congrArg (fun f : Fin p → ZMod q ↦ ∑ j : Fin p, f j) hfix
    rw [hτ_pow_sum] at hsum_eq
    have ht0 : (t.1 : ZMod q) = 0 := by
      have hsub := sub_eq_zero.mpr hsum_eq
      rwa [add_sub_cancel_left] at hsub
    have hq_dvd : q ∣ t.1 := (ZMod.natCast_eq_zero_iff t.1 q).mp ht0
    have hp_dvd : p ∣ t.1 := dvd_trans (dvd_pow_self p (by omega)) hq_dvd
    obtain ⟨k, hk⟩ := hp_dvd
    have hfix' := congrFun hfix ⟨0, hp.pos⟩
    rw [hk, hτ_pow_pmul] at hfix'
    have hk0 : (k : ZMod q) = 0 := by
      have hsub := sub_eq_zero.mpr hfix'
      rwa [add_sub_cancel_left] at hsub
    have hq_k : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp hk0
    have hlt : t.1 < p * q := by simpa [pow_succ'] using t.2
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    have hle_k : q ≤ k := Nat.le_of_dvd hk_pos hq_k
    have : p * q ≤ p * k := Nat.mul_le_mul_left p hle_k
    omega
  have hM_pow : permOp K τ ^ (p ^ (i + 1)) = 1 := by
    have hpow : ∀ n (v : (Fin p → ZMod q) → K) α, (permOp K τ ^ n) v α = v ((τ ^ n)⁻¹ α) := by
      intro n; induction n with
      | zero => intro v α; simp [Equiv.Perm.one_apply]
      | succ n ih =>
        intro v α
        rw [pow_succ', Module.End.mul_apply]
        change (permOp K τ ^ n) v (τ⁻¹ α) = _
        rw [ih, pow_succ', mul_inv_rev, Equiv.Perm.mul_apply]
    refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
    rw [hpow, hτ_ord, inv_one, Equiv.Perm.one_apply, Module.End.one_apply]
  have hM_single : ∀ α : Fin p → ZMod q,
      permOp K τ (Pi.single α (1 : K)) = (1 : K) • Pi.single (τ α) (1 : K) := by
    intro α
    rw [one_smul]
    funext β
    dsimp only [permOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : β = τ α
    · subst h; simp
    · have hne : τ.symm β ≠ α := fun h' ↦ h (by rw [← h', Equiv.apply_symm_apply])
      simp [h, hne]
  have hno_fix : ∀ α : Fin p → ZMod q, τ α ≠ α := fun α h ↦ by
    have hgt1 : 1 < p ^ (i + 1) := by
      have : 2 ≤ p ^ (i + 1) := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      omega
    exact hfree α ⟨1, hgt1⟩ Nat.one_pos (by simpa using h)
  rw [hten_eq]
  have hbc := blockCount_monomial_perm (K := K) p (i + 1) τ hτ_ord (permOp K τ) hM_pow
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero) hM_single (fun _ _ ↦ rfl)
    (fun α ↦ Or.inl (hfree α)) c
  by_cases hc1 : c = 1
  · subst hc1
    have hgt1 : 1 < p ^ (i + 1) := by
      have : 2 ≤ p ^ (i + 1) := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      omega
    rw [hbc.2 hgt1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro α _; exact hno_fix α
  · exact hbc.1 hc1 (by simpa [pow_succ'] using hc)

private lemma jordanBlock_top_zero {q : ℕ} (hq2 : 2 ≤ q) (y z : Fin q)
    (hy : y.1 < q - 1) (hz : z.1 = q - 1) :
    jordanBlock K q (Pi.single y (1 : K)) z = 0 := by
  dsimp only [jordanBlock, shift, LinearMap.add_apply, LinearMap.id_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply]
  have hne : z ≠ y := fun h ↦ by have := congrArg Fin.val h; omega
  have hnot : ¬ (z.1 + 1 < q) := by omega
  simp [hne, hnot]

private lemma jordanBlock_sub_eq {q : ℕ} (hq2 : 2 ≤ q) (y z : Fin (q - 1)) :
    jordanBlock K q (Pi.single (⟨y.1, by omega⟩ : Fin q) (1 : K)) ⟨z.1, by omega⟩ =
      jordanBlock K (q - 1) (Pi.single y (1 : K)) z := by
  dsimp only [jordanBlock, shift, LinearMap.add_apply, Module.End.one_apply, LinearMap.pi_apply,
    Pi.add_apply]
  congr 1
  · have hiff : (⟨z.1, by omega⟩ : Fin q) = ⟨y.1, by omega⟩ ↔ z = y := by
      simp only [Fin.ext_iff]
    rw [Pi.single_apply, Pi.single_apply]
    simp only [hiff]
  · by_cases hlt : z.1 + 1 < q - 1
    · have hltq : z.1 + 1 < q := by omega
      simp only [hlt, hltq, ↓reduceDIte, LinearMap.proj_apply]
      have hiff : (⟨z.1 + 1, hltq⟩ : Fin q) = ⟨y.1, by omega⟩ ↔
          (⟨z.1 + 1, hlt⟩ : Fin (q - 1)) = y := by
        simp only [Fin.ext_iff]
      rw [Pi.single_apply, Pi.single_apply]
      simp only [hiff]
    · simp only [hlt, ↓reduceDIte, LinearMap.zero_apply]
      split_ifs with hltq
      · simp only [LinearMap.proj_apply]
        have hne : (⟨z.1 + 1, hltq⟩ : Fin q) ≠ ⟨y.1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne]
      · rfl

private abbrev koszulIdx (p q r : ℕ) :=
  {pS : Finset (Fin p) × (Fin p → Fin q) // pS.1.card = r ∧ ∀ j ∈ pS.1, (pS.2 j).1 < q - 1}

/-- Koszul-twisted cyclic tensor-induction operator `u_r` on degree `r` of the `p`-fold Koszul
complex of `0 → J_{q-1} → J_q → K → 0`. -/
private def koszulOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (q r : ℕ) :
    Module.End K (koszulIdx p q r → K) where
  toFun v x :=
    let σ := cycPerm p (Fact.out : p.Prime).pos
    let sgn : K := if (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p) ∈ x.1.1 then
      (-1 : K) ^ (r - 1) else 1
    sgn * ∑ y : Fin q,
      jordanBlock K q (Pi.single y 1) (x.1.2 ⟨0, (Fact.out : p.Prime).pos⟩) *
        if hy : (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p) ∈ x.1.1 → y.1 < q - 1 then
          v ⟨(x.1.1.map σ.symm.toEmbedding,
              Function.update x.1.2 ⟨0, (Fact.out : p.Prime).pos⟩ y ∘ σ),
            by
              refine ⟨by simp [x.2.1], fun j hj ↦ ?_⟩
              have hσj : σ j ∈ x.1.1 := by
                obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp hj
                have hEq' : σ.symm a = j := hEq
                rwa [← hEq', Equiv.apply_symm_apply]
              by_cases h0 : σ j = ⟨0, (Fact.out : p.Prime).pos⟩
              · simp only [Function.comp_apply, h0, Function.update_self]
                exact hy (h0 ▸ hσj)
              · simp only [Function.comp_apply, Function.update_of_ne h0]
                exact x.2.2 (σ j) hσj⟩
        else 0
  map_add' v w := funext fun x ↦ by
    dsimp only [Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  map_smul' c v := funext fun x ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring

/-- Koszul differential `∂_{r+1} : C_{r+1} → C_r`. -/
private def koszulDiff (K : Type*) [Field K] (p q r : ℕ) :
    (koszulIdx p q (r + 1) → K) →ₗ[K] (koszulIdx p q r → K) where
  toFun v x :=
    ∑ j : Fin p,
      if h : j ∉ x.1.1 ∧ (x.1.2 j).1 < q - 1 then
        ((-1 : K) ^ (x.1.1.filter (· < j)).card) *
          v ⟨(insert j x.1.1, x.1.2), by
            refine ⟨by rw [Finset.card_insert_of_notMem h.1, x.2.1], fun i hi ↦ ?_⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact h.2
            · exact x.2.2 i hi'⟩
      else 0
  map_add' v w := funext fun x ↦ by
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  map_smul' c v := funext fun x ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring

/-- Augmentation `ε : C_0 → K` projecting onto `(∅, const (q - 1))`. -/
private def koszulAug (K : Type*) [Field K] (p q : ℕ) (hq : 0 < q) :
    (koszulIdx p q 0 → K) →ₗ[K] K where
  toFun v := v ⟨(∅, fun _ ↦ ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩), by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Orbit-sum freeness for intermediate Koszul terms (`1 ≤ r < p`): `koszulOp K p (p^i) r`
satisfies `(u - 1)^(p * p^i) = 0` and has `blockCount u c = 0` for all `c ≠ p * p^i`. -/
private theorem koszulOp_free_of_lt (p : ℕ) [Fact p.Prime] [CharP K p] {i r : ℕ}
    (hi : 1 ≤ i) (hr1 : 1 ≤ r) (hrp : r < p) :
    ((koszulOp K p (p ^ i) r - 1) ^ (p * p ^ i) = 0) ∧
    (∀ c, c ≠ p * p ^ i → blockCount (koszulOp K p (p ^ i) r) c = 0) := by
  classical
  have hp : p.Prime := Fact.out
  let q := p ^ i
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  let σ := cycPerm p hp.pos
  -- Partition `koszulIdx p q r` by `cycPerm`-orbits on `r`-subsets `SubR`.
  let SubR := {S : Finset (Fin p) // S.card = r}
  let τ : Equiv.Perm SubR :=
    { toFun := fun S ↦ ⟨S.1.map σ.toEmbedding, by simp [S.2]⟩
      invFun := fun S ↦ ⟨S.1.map σ.symm.toEmbedding, by simp [S.2]⟩
      left_inv := fun S ↦ Subtype.ext (by ext x; simp)
      right_inv := fun S ↦ Subtype.ext (by ext x; simp) }
  have hτ_pow : ∀ (k : ℕ) (S : SubR), ((τ ^ k) S).1 = S.1.map (σ ^ k).toEmbedding := by
    intro k; induction k with
    | zero =>
      intro S; ext x
      simp only [pow_zero, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply,
        exists_eq_right]
    | succ k ih =>
      intro S
      rw [pow_succ', Equiv.Perm.mul_apply]
      change ((τ ^ k) S).1.map σ.toEmbedding = _
      rw [ih S]; ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, pow_succ', Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨(σ ^ k) y, ⟨y, hy, rfl⟩, rfl⟩
  have hτp : τ ^ p = 1 := by
    refine Equiv.ext fun S ↦ Subtype.ext ?_
    rw [hτ_pow, cycPerm_pow_self]; ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]
  have hfree_sub : ∀ (S : SubR) (t : Fin p), 0 < t.1 → (τ ^ t.1) S ≠ S := by
    intro S t ht hfix
    have hcop : Nat.Coprime t.1 p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht t.2)).symm
    have hbez : ∃ a : ℕ, (a * t.1) % p = 1 := by
      have hg := Nat.gcd_eq_gcd_ab t.1 p
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      let a_int : ℤ := Nat.gcdA t.1 p
      have hp_int : (p : ℤ) > 0 := by exact_mod_cast hp.pos
      let a : ℕ := (a_int % (p : ℤ)).toNat
      refine ⟨a, ?_⟩
      have ha_cast : (a : ℤ) = a_int % (p : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg a_int hp_int.ne')
      have hmod : ((a * t.1 : ℕ) : ℤ) % (p : ℤ) = 1 := by
        rw [Nat.cast_mul, ha_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have h2 : a_int * (t.1 : ℤ) = 1 - (p : ℤ) * Nat.gcdB t.1 p := by linarith
        rw [h2, sub_eq_add_neg,
          show -(↑p * Nat.gcdB t.1 p) = (p : ℤ) * (-Nat.gcdB t.1 p) by ring,
          Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.one_lt)]
      exact_mod_cast hmod
    obtain ⟨a, ha⟩ := hbez
    have hstab : ∀ k : ℕ, (τ ^ (k * t.1)) S = S := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hfix, ih]
    have hfix1 : τ S = S := by
      have h1 := hstab a
      have hmod : τ ^ (a * t.1) = τ ^ ((a * t.1) % p) := by
        conv_lhs => rw [← Nat.div_add_mod (a * t.1) p]
        rw [pow_add, pow_mul, hτp, one_pow, one_mul]
      rwa [hmod, ha, pow_one] at h1
    obtain ⟨a₀, ha₀⟩ : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2]; omega)
    have hall : S.1 = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true]
      have hiter : ∀ k : ℕ, (σ ^ k) a₀ ∈ S.1 := fun k ↦ by
        have hSk : (τ ^ k) S = S := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix1]
        rw [← congrArg Subtype.val hSk, hτ_pow]
        exact Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩
      let dist := (x.1 + p - a₀.1) % p
      have hreach : (σ ^ dist) a₀ = x := by
        apply Fin.ext; rw [cycPerm_pow]; dsimp [dist]
        rw [Nat.add_mod_mod, show a₀.1 + (x.1 + p - a₀.1) = x.1 + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
      rw [← hreach]; exact hiter dist
    have : r = p := by rw [← S.2, hall]; simp
    omega
  let rel : Setoid SubR :=
    { r := fun S₁ S₂ ↦ ∃ k : Fin p, (τ ^ k.1) S₁ = S₂
      iseqv :=
        { refl := fun S ↦ ⟨⟨0, hp.pos⟩, by simp⟩
          symm := fun {S₁ S₂} ⟨k, hk⟩ ↦
            ⟨⟨(p - k.1) % p, Nat.mod_lt _ hp.pos⟩, by
              rw [← hk, ← Equiv.Perm.mul_apply, ← pow_add]
              have hmod : ((p - k.1) % p + k.1) % p = 0 := by
                by_cases hk0 : k.1 = 0
                · simp [hk0]
                · rw [Nat.mod_eq_of_lt (show p - k.1 < p by omega), Nat.sub_add_cancel k.2.le,
                    Nat.mod_self]
              conv_lhs => rw [← Nat.div_add_mod ((p - k.1) % p + k.1) p]
              rw [hmod, add_zero, pow_mul, hτp, one_pow]; rfl⟩
          trans := fun {S₁ S₂ S₃} ⟨k₁, h1⟩ ⟨k₂, h2⟩ ↦
            ⟨⟨(k₂.1 + k₁.1) % p, Nat.mod_lt _ hp.pos⟩, by
              rw [← h2, ← h1, ← Equiv.Perm.mul_apply, ← pow_add]
              conv_rhs => rw [← Nat.div_add_mod (k₂.1 + k₁.1) p]
              rw [pow_add, pow_mul, hτp, one_pow, one_mul]⟩ } }
  let Orb := Quotient rel
  let dimOf (S : SubR) (j : Fin p) : ℕ := if j ∈ S.1 then q - 1 else q
  let DPi (S : SubR) := (∀ j : Fin p, Fin (dimOf S j)) → K
  -- Uniqueness of the orbit-shift exponent `t : Fin p` with `(τ ^ t) o.out = S`.
  have huniq : ∀ (S : SubR) (t₁ t₂ : Fin p), (τ ^ t₁.1) S = (τ ^ t₂.1) S → t₁ = t₂ := by
    intro S t₁ t₂ hEq
    by_contra hne
    let d : Fin p := ⟨(t₁.1 + p - t₂.1) % p, Nat.mod_lt _ hp.pos⟩
    have hd_pos : 0 < d.1 := by
      dsimp only [d]
      by_cases hlt : t₂.1 < t₁.1
      · rw [show t₁.1 + p - t₂.1 = (t₁.1 - t₂.1) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt' : t₁.1 < t₂.1 := by
          have : t₁.1 ≠ t₂.1 := fun h ↦ hne (Fin.ext h)
          omega
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hfix : (τ ^ d.1) S = S := by
      have h1 : (τ ^ d.1) ((τ ^ t₂.1) S) = (τ ^ t₁.1) S := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        have hmod : (d.1 + t₂.1) % p = t₁.1 := by
          dsimp only [d]
          rw [Nat.mod_add_mod, show t₁.1 + p - t₂.1 + t₂.1 = t₁.1 + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt t₁.2]
        conv_lhs => rw [← Nat.div_add_mod (d.1 + t₂.1) p]
        rw [hmod, pow_add, pow_mul, hτp, one_pow, one_mul]
      rw [← hEq] at h1
      exact (τ ^ t₁.1).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply]
        exact h1)
    exact hfree_sub S d hd_pos hfix
  have horb_ex : ∀ S : SubR, ∃ t : Fin p, (τ ^ t.1) (Quotient.mk rel S).out = S := fun S ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk rel S))
  -- Bijection `koszulIdx p q r ≃ Σ (o : Orb), Fin p × (∀ j, Fin (dimOf o.out j))`.
  let idxToSigma (x : koszulIdx p q r) :
      Σ o : Orb, Fin p × (∀ j : Fin p, Fin (dimOf o.out j)) :=
    let S : SubR := ⟨x.1.1, x.2.1⟩
    let o : Orb := Quotient.mk rel S
    let t : Fin p := Classical.choose (horb_ex S)
    have ht : (τ ^ t.1) o.out = S := Classical.choose_spec (horb_ex S)
    ⟨o, t, fun j ↦
      if hj : j ∈ o.out.1 then
        ⟨(x.1.2 ((σ ^ t.1) j)).1, by
          simp only [dimOf, hj, ↓reduceIte]
          apply x.2.2
          have hmem : (σ ^ t.1) j ∈ ((τ ^ t.1) o.out).1 := by
            rw [hτ_pow]; exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
          rwa [ht] at hmem⟩
      else
        ⟨(x.1.2 ((σ ^ t.1) j)).1, by simp only [dimOf, hj, ↓reduceIte]; exact (x.1.2 _).2⟩⟩
  let sigmaToIdx (s : Σ o : Orb, Fin p × (∀ j : Fin p, Fin (dimOf o.out j))) : koszulIdx p q r :=
    ⟨(((τ ^ s.2.1.1) s.1.out).1,
      fun i ↦ ⟨(s.2.2 ((σ ^ s.2.1.1).symm i)).1, by
        have hlt := (s.2.2 ((σ ^ s.2.1.1).symm i)).2
        dsimp only [dimOf] at hlt
        split_ifs at hlt <;> omega⟩),
      ⟨((τ ^ s.2.1.1) s.1.out).2, fun i hi ↦ by
        rw [hτ_pow] at hi
        obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp hi
        have hsymm : (σ ^ s.2.1.1).symm i = a := by rw [← hEq]; simp
        have hlt := (s.2.2 ((σ ^ s.2.1.1).symm i)).2
        simp only [dimOf, hsymm, ha, ↓reduceIte] at hlt
        exact hlt⟩⟩
  have hleft : Function.LeftInverse sigmaToIdx idxToSigma := fun x ↦ by
    apply Subtype.ext
    let S : SubR := ⟨x.1.1, x.2.1⟩
    let o : Orb := Quotient.mk rel S
    let t : Fin p := Classical.choose (horb_ex S)
    have ht : (τ ^ t.1) o.out = S := Classical.choose_spec (horb_ex S)
    apply Prod.ext
    · exact congrArg Subtype.val ht
    · funext i
      apply Fin.ext
      dsimp only [sigmaToIdx, idxToSigma]
      split_ifs <;> simp
  have hright : Function.RightInverse sigmaToIdx idxToSigma := by
    rintro ⟨o, t, β⟩
    let S : SubR := (τ ^ t.1) o.out
    have ho_eq : Quotient.mk rel S = o := by
      have hrel : rel.r o.out S := ⟨t, rfl⟩
      have h1 : Quotient.mk rel o.out = Quotient.mk rel S := Quotient.sound hrel
      rw [← h1, Quotient.out_eq]
    have hEq_o : (idxToSigma (sigmaToIdx ⟨o, t, β⟩)).1 = o := ho_eq
    refine Sigma.ext hEq_o ?_
    have hpair : ∀ (o' : Orb) (ho' : o' = o) (t' : Fin p)
        (ht' : (τ ^ t'.1) o'.out = (τ ^ t.1) o.out),
        HEq (α := Fin p × (∀ j : Fin p, Fin (dimOf o'.out j)))
          (t', fun j ↦
            if hj : j ∈ o'.out.1 then
              ⟨(β ((σ ^ t.1).symm ((σ ^ t'.1) j))).1, by
                have hlt := (β ((σ ^ t.1).symm ((σ ^ t'.1) j))).2
                dsimp only [dimOf] at hlt ⊢
                simp only [hj, ↓reduceIte]
                have hmem : (σ ^ t'.1) j ∈ ((τ ^ t'.1) o'.out).1 := by
                  rw [hτ_pow]; exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
                rw [ht', hτ_pow] at hmem
                obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp hmem
                have hsymm : (σ ^ t.1).symm ((σ ^ t'.1) j) = a := by rw [← hEq]; simp
                simp only [hsymm, ha, ↓reduceIte] at hlt
                exact hlt⟩
            else
              ⟨(β ((σ ^ t.1).symm ((σ ^ t'.1) j))).1, by
                have hlt := (β ((σ ^ t.1).symm ((σ ^ t'.1) j))).2
                dsimp only [dimOf] at hlt ⊢
                simp only [hj, ↓reduceIte]
                split_ifs at hlt <;> omega⟩) (t, β) := by
      intro o' ho' t' ht'
      subst ho'
      have htEq : t' = t := huniq o'.out t' t ht'
      subst htEq
      rw [heq_eq_eq]
      refine Prod.ext rfl (funext fun j ↦ Fin.ext ?_)
      by_cases hj : j ∈ o'.out.1 <;> simp only [hj, ↓reduceDIte]
      all_goals exact congrArg (fun a ↦ (β a).1) (Equiv.symm_apply_apply (σ ^ t'.1) j)
    exact hpair (Quotient.mk rel S) ho_eq (Classical.choose (horb_ex S))
      (Classical.choose_spec (horb_ex S))
  -- Linear equivalence `eOrb : (koszulIdx p q r → K) ≃ₗ[K] (∀ o : Orb, Fin p → DPi o.out)`.
  let eOrb : (koszulIdx p q r → K) ≃ₗ[K] (∀ o : Orb, Fin p → DPi o.out) :=
    { toFun := fun v o t β ↦ v (sigmaToIdx ⟨o, t, β⟩)
      invFun := fun w x ↦
        let s := idxToSigma x
        w s.1 s.2.1 s.2.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun x ↦ by dsimp; rw [hleft]
      right_inv := fun w ↦ funext fun o ↦ funext fun t ↦ funext fun β ↦ by
        dsimp
        have hr := hright ⟨o, t, β⟩
        rcases h : idxToSigma (sigmaToIdx ⟨o, t, β⟩) with ⟨o', t', β'⟩
        rw [h] at hr
        cases hr; rfl }
  -- On each orbit `o`, define the twisted cyclic operator `A_o t`.
  let jOf (t : Fin p) : Fin p := (σ ^ t.1).symm ⟨0, hp.pos⟩
  let sgnOf (S₀ : SubR) (t : Fin p) : K := if jOf t ∈ S₀.1 then (-1 : K) ^ (r - 1) else 1
  let Aop (S₀ : SubR) (t : Fin p) : Module.End K (DPi S₀) :=
    sgnOf S₀ t • dCoordAct (dimOf S₀) (jOf t) (jordanBlock K (dimOf S₀ (jOf t)))
  -- Key shift relation: `eOrb (koszulOp v) o = twistedCyclicOp K p (Aop o.out) (eOrb v o)`.
  have heOrb_map : ∀ v, eOrb (koszulOp K p q r v) =
      LinearMap.piMap (fun o : Orb ↦ twistedCyclicOp K p (Aop o.out)) (eOrb v) := fun v ↦ by
    funext o t β
    let S₀ := o.out
    let tPrev : Fin p := if h : t.1 = 0 then ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
      else ⟨t.1 - 1, by omega⟩
    have hσ_prev : σ * (σ ^ tPrev.1) = σ ^ t.1 := by
      rw [← pow_succ']
      by_cases ht0 : t.1 = 0
      · simp only [tPrev, ht0, ↓reduceDIte]
        rw [Nat.sub_add_cancel hp.one_le, cycPerm_pow_self, pow_zero]
      · simp only [tPrev, ht0, ↓reduceDIte]
        rw [Nat.sub_add_cancel (by omega)]
    have hσ_symm_step : ∀ i : Fin p, (σ ^ t.1).symm (σ i) = (σ ^ tPrev.1).symm i := fun i ↦ by
      apply (σ ^ t.1).injective
      rw [Equiv.apply_symm_apply, ← hσ_prev, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    have hτ_prev : ((τ ^ t.1) S₀).1.map σ.symm.toEmbedding = ((τ ^ tPrev.1) S₀).1 := by
      rw [hτ_pow, hτ_pow]
      ext i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨a, ha, ?_⟩
        apply σ.injective
        rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, hσ_prev]
      · rintro ⟨a, ha, rfl⟩
        refine ⟨(σ ^ t.1) a, ⟨a, ha, rfl⟩, ?_⟩
        apply σ.injective
        rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, hσ_prev]
    have h0_mem : (⟨0, hp.pos⟩ : Fin p) ∈ (sigmaToIdx ⟨o, t, β⟩).1.1 ↔ jOf t ∈ S₀.1 := by
      change (⟨0, hp.pos⟩ : Fin p) ∈ ((τ ^ t.1) S₀).1 ↔ jOf t ∈ S₀.1
      rw [hτ_pow]
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, jOf]
      constructor
      · rintro ⟨a, ha, hEq⟩
        have : (σ ^ t.1).symm ⟨0, hp.pos⟩ = a := by rw [← hEq]; simp
        rwa [this]
      · intro h
        exact ⟨(σ ^ t.1).symm ⟨0, hp.pos⟩, h, Equiv.apply_symm_apply _ _⟩
    change koszulOp K p q r v (sigmaToIdx ⟨o, t, β⟩) =
      twistedCyclicOp K p (Aop S₀) (eOrb v o) t β
    have hrhs_eq :
        twistedCyclicOp K p (Aop S₀) (eOrb v o) t β =
          Aop S₀ t (eOrb v o tPrev) β := by
      dsimp only [twistedCyclicOp, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ht0 : t.1 = 0 <;> simp only [tPrev, ht0, ↓reduceDIte]
    rw [hrhs_eq]
    dsimp only [koszulOp, Aop, sgnOf, dCoordAct, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    simp only [h0_mem]
    congr 1
    have hjb_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (a b : Fin n₁),
        jordanBlock K n₁ (Pi.single a 1) b =
          jordanBlock K n₂ (Pi.single ⟨a.1, h ▸ a.2⟩ 1) ⟨b.1, h ▸ b.2⟩ := by
      rintro n₁ _ rfl a b; rfl
    by_cases hj : jOf t ∈ S₀.1
    · -- Coordinate `jOf t` has size `q - 1`; sum over `y : Fin q` collapses to `y.1 < q - 1`.
      have hdim_j : dimOf S₀ (jOf t) = q - 1 := by simp [dimOf, hj]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : Fin q ↦ y.1 < q - 1))]
      · symm
        refine Finset.sum_bij (fun x _ ↦ (⟨x.1, by have := x.2; omega⟩ : Fin q)) ?_ ?_ ?_ ?_
        · intro x _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by have := x.2; dsimp; omega⟩
        · intro x₁ _ x₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) hEq)
        · intro y hy
          have hylt : y.1 < q - 1 := (Finset.mem_filter.mp hy).2
          exact ⟨⟨y.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro x _
          have hylt : x.1 < q - 1 := by have := x.2; omega
          have hy : jOf t ∈ S₀.1 → x.1 < q - 1 := fun _ ↦ hylt
          simp only [eq_true hy, ↓reduceDIte]
          congr 1
          · rw [hjb_cast hdim_j x (β (jOf t))]
            have hsub := jordanBlock_sub_eq (K := K) hq2
              ⟨x.1, hdim_j ▸ x.2⟩ ⟨(β (jOf t)).1, hdim_j ▸ (β (jOf t)).2⟩
            rw [← hsub]
          · dsimp only [eOrb]
            refine congrArg v (Subtype.ext (Prod.ext hτ_prev.symm (funext fun i ↦ Fin.ext ?_)))
            by_cases hσ0 : cycPerm p hp.pos i = ⟨0, hp.pos⟩
            · simp only [Function.comp_apply, hσ0, Function.update_self]
              have hprev_eq : (σ ^ tPrev.1).symm i = jOf t := by
                rw [← hσ_symm_step]; exact congrArg (σ ^ t.1).symm hσ0
              dsimp only [sigmaToIdx]; rw [hprev_eq, Function.update_self]
            · simp only [Function.comp_apply, Function.update_of_ne hσ0]
              have hprev_ne : (σ ^ tPrev.1).symm i ≠ jOf t := by
                rw [← hσ_symm_step]
                exact fun h ↦ hσ0 ((σ ^ t.1).symm.injective h)
              dsimp only [sigmaToIdx]; rw [Function.update_of_ne hprev_ne, hσ_symm_step]
      · intro y _ hy
        have hnot : ¬ y.1 < q - 1 := fun hlt ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩)
        have hny : ¬ (jOf t ∈ S₀.1 → y.1 < q - 1) := fun h ↦ hnot (h hj)
        simp only [eq_false hny, ↓reduceDIte, mul_zero]
    · -- Coordinate `jOf t` has size `q`; all `y : Fin q` are valid.
      have hdim_j : dimOf S₀ (jOf t) = q := by simp [dimOf, hj]
      symm
      refine Finset.sum_bij (fun x _ ↦ (⟨x.1, by have := x.2; omega⟩ : Fin q)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) hEq)
      · intro y _; exact ⟨⟨y.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro x _
        simp only [hj, false_implies, ↓reduceDIte]
        congr 1
        · rw [hjb_cast hdim_j x (β (jOf t))]
        · dsimp only [eOrb]
          refine congrArg v (Subtype.ext (Prod.ext hτ_prev.symm (funext fun i ↦ Fin.ext ?_)))
          by_cases hσ0 : cycPerm p hp.pos i = ⟨0, hp.pos⟩
          · simp only [Function.comp_apply, hσ0, Function.update_self]
            have hprev_eq : (σ ^ tPrev.1).symm i = jOf t := by
              rw [← hσ_symm_step]; exact congrArg (σ ^ t.1).symm hσ0
            dsimp only [sigmaToIdx]; rw [hprev_eq, Function.update_self]
          · simp only [Function.comp_apply, Function.update_of_ne hσ0]
            have hprev_ne : (σ ^ tPrev.1).symm i ≠ jOf t := by
              rw [← hσ_symm_step]
              exact fun h ↦ hσ0 ((σ ^ t.1).symm.injective h)
            dsimp only [sigmaToIdx]; rw [Function.update_of_ne hprev_ne, hσ_symm_step]
  -- Analyze each orbit `o`: conjugate `twistedCyclicOp K p (Aop o.out)` to `cyclicIndOp K p H_o`.
  have hjOf_bij : Function.Bijective jOf := by
    have hj_val : ∀ t : Fin p, (jOf t).1 = (p - t.1) % p := fun t ↦ by
      have h1 : (σ ^ t.1) ⟨(p - t.1) % p, Nat.mod_lt _ hp.pos⟩ = ⟨0, hp.pos⟩ := by
        apply Fin.ext; rw [cycPerm_pow]
        dsimp only
        rw [Nat.mod_add_mod, Nat.sub_add_cancel t.2.le, Nat.mod_self]
      have h2 : jOf t = ⟨(p - t.1) % p, Nat.mod_lt _ hp.pos⟩ := by
        apply (σ ^ t.1).injective
        rw [Equiv.apply_symm_apply, h1]
      exact congrArg Fin.val h2
    have hinv : Function.Involutive jOf := fun t ↦ by
      apply Fin.ext; rw [hj_val, hj_val]
      by_cases ht0 : t.1 = 0
      · simp [ht0]
      · rw [Nat.mod_eq_of_lt (show p - t.1 < p by omega),
          show p - (p - t.1) = t.1 by omega, Nat.mod_eq_of_lt t.2]
    exact hinv.bijective
  have horb_prop : ∀ S₀ : SubR,
      let H := Finset.univ.noncommProd
        (fun j : Fin p ↦ dCoordAct (dimOf S₀) j (jordanBlock K (dimOf S₀ j)))
        (fun j₁ _ j₂ _ hne ↦ dCoordAct_comm (dimOf S₀) hne _ _)
      ∃ eS : (Fin p → DPi S₀) ≃ₗ[K] (Fin p → DPi S₀),
        (∀ w, eS (twistedCyclicOp K p (Aop S₀) w) = cyclicIndOp K p H (eS w)) ∧
        ((H - 1) ^ q = 0) ∧
        (∀ d, d ≠ q → blockCount H d = 0) := by
    intro S₀ H
    have hjb_pow : ∀ j : Fin p, jordanBlock K (dimOf S₀ j) ^ q = 1 := fun j ↦ by
      have hle : dimOf S₀ j ≤ q := by dsimp [dimOf]; split_ifs <;> omega
      have hzero : (jordanBlock K (dimOf S₀ j) - 1) ^ q = 0 := by
        rw [jordanBlock_sub_one]
        have : q = dimOf S₀ j + (q - dimOf S₀ j) := (Nat.add_sub_of_le hle).symm
        rw [this, pow_add, shift_pow_self, zero_mul]
      have h1 := sub_one_pow_prime_pow (K := K) p (jordanBlock K (dimOf S₀ j)) i
      rw [hzero] at h1
      exact sub_eq_zero.mp h1.symm
    have hA_pow : ∀ t : Fin p,
        dCoordAct (dimOf S₀) (jOf t) (jordanBlock K (dimOf S₀ (jOf t))) ^ q = 1 := fun t ↦ by
      rw [← dCoordAct_pow, hjb_pow, dCoordAct_one]
    have hsgn_sq : ∀ t : Fin p, sgnOf S₀ t * sgnOf S₀ t = 1 := fun t ↦ by
      dsimp only [sgnOf]
      split_ifs
      · rw [← pow_add, ← two_mul, pow_mul]; norm_num
      · ring
    let Ainv (t : Fin p) : Module.End K (DPi S₀) :=
      sgnOf S₀ t • dCoordAct (dimOf S₀) (jOf t) (jordanBlock K (dimOf S₀ (jOf t))) ^ (q - 1)
    have hAI : ∀ t : Fin p, Aop S₀ t * Ainv t = 1 := fun t ↦ by
      dsimp only [Aop, Ainv]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsgn_sq, one_smul,
        ← pow_succ', Nat.sub_add_cancel (by omega), hA_pow]
    have hIA : ∀ t : Fin p, Ainv t * Aop S₀ t = 1 := fun t ↦ by
      dsimp only [Aop, Ainv]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsgn_sq, one_smul,
        ← pow_succ, Nat.sub_add_cancel (by omega), hA_pow]
    obtain ⟨eS, heS⟩ := twistedCyclicOp_conj_cyclicIndOp p (Aop S₀) Ainv hAI hIA
    have hcommA : ∀ t₁ t₂ : Fin p, Commute (Aop S₀ t₁) (Aop S₀ t₂) := fun t₁ t₂ ↦ by
      by_cases h : t₁ = t₂
      · subst h; exact Commute.refl _
      · have hne : jOf t₁ ≠ jOf t₂ := fun h' ↦ h (hjOf_bij.1 h')
        exact ((dCoordAct_comm (dimOf S₀) hne _ _).smul_left _).smul_right _
    have hprod_eq : Aop S₀ ⟨0, hp.pos⟩ *
        prefixProd (Aop S₀) (p - 1) (Nat.sub_lt hp.pos Nat.one_pos) = H := by
      rw [prefixProd_eq_noncommProd (Aop S₀) hcommA]
      let Bop (t : Fin p) : Module.End K (DPi S₀) :=
        dCoordAct (dimOf S₀) (jOf t) (jordanBlock K (dimOf S₀ (jOf t)))
      have hpwA : ∀ (T : Finset (Fin p)),
          (T : Set (Fin p)).Pairwise (Function.onFun Commute (Aop S₀)) :=
        fun _ a _ b _ _ ↦ hcommA a b
      have hpwB : ∀ (T : Finset (Fin p)),
          (T : Set (Fin p)).Pairwise (Function.onFun Commute Bop) :=
        fun _ a _ b _ hne ↦ dCoordAct_comm (dimOf S₀) (fun h ↦ hne (hjOf_bij.1 h)) _ _
      have hfactor : ∀ (T : Finset (Fin p)),
          T.noncommProd (Aop S₀) (hpwA T) =
            (∏ t ∈ T, sgnOf S₀ t) • T.noncommProd Bop (hpwB T) := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp [Finset.noncommProd_empty]
        | cons a s ha ih =>
          rw [Finset.noncommProd_cons, Finset.noncommProd_cons, Finset.prod_cons, ih]
          change (sgnOf S₀ a • Bop a) * ((∏ t ∈ s, sgnOf S₀ t) • s.noncommProd Bop (hpwB s)) = _
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      change Finset.univ.noncommProd (Aop S₀) (hpwA Finset.univ) = H
      rw [hfactor Finset.univ]
      have hsgn_prod : (∏ t : Fin p, sgnOf S₀ t) = 1 := by
        let jEquiv : Fin p ≃ Fin p := Equiv.ofBijective jOf hjOf_bij
        have hreindex : (∏ t : Fin p, sgnOf S₀ t) =
            ∏ j : Fin p, (if j ∈ S₀.1 then (-1 : K) ^ (r - 1) else 1) :=
          Fintype.prod_equiv jEquiv _ _ fun t ↦ rfl
        rw [hreindex, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Finset.filter_mem_eq_inter, Finset.univ_inter, S₀.2, ← pow_mul]
        have heven : Even ((r - 1) * r) := by
          rcases Nat.even_or_odd r with hr_ev | hr_odd
          · exact hr_ev.mul_left _
          · rcases hr_odd with ⟨m, rfl⟩
            exact ⟨m * (2 * m + 1), by simp only [Nat.add_sub_cancel]; ring⟩
        obtain ⟨k, hk⟩ := heven
        rw [hk, ← two_mul, pow_mul]; norm_num
      rw [hsgn_prod, one_smul]
      let jEquiv : Fin p ≃ Fin p := Equiv.ofBijective jOf hjOf_bij
      have hmap : Finset.univ.map jEquiv.toEmbedding = Finset.univ := by
        ext j; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and,
          iff_true]
        exact ⟨jEquiv.symm j, jEquiv.apply_symm_apply j⟩
      let fJ (j : Fin p) : Module.End K (DPi S₀) :=
        dCoordAct (dimOf S₀) j (jordanBlock K (dimOf S₀ j))
      have hpwJ : ∀ (T : Finset (Fin p)),
          (T : Set (Fin p)).Pairwise (Function.onFun Commute fJ) :=
        fun _ _ _ _ _ hne ↦ dCoordAct_comm (dimOf S₀) hne _ _
      have hreindex_T : ∀ (T : Finset (Fin p)),
          T.noncommProd Bop (hpwB T) =
            (T.map jEquiv.toEmbedding).noncommProd fJ (hpwJ _) := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp [Finset.noncommProd_empty]
        | cons a s ha ih =>
          have hcons : ((Finset.cons a s ha).map jEquiv.toEmbedding).noncommProd fJ (hpwJ _) =
              fJ (jEquiv a) * (s.map jEquiv.toEmbedding).noncommProd fJ (hpwJ _) := by
            have h1 := Finset.noncommProd_cons (s := s.map jEquiv.toEmbedding)
              (a := jEquiv.toEmbedding a) (f := fJ) (ha := by simp [ha]) (comm := hpwJ _)
            have h2 : ((Finset.cons a s ha).map jEquiv.toEmbedding).noncommProd fJ (hpwJ _) =
                (Finset.cons (jEquiv.toEmbedding a) (s.map jEquiv.toEmbedding)
                  (by simp [ha])).noncommProd fJ (hpwJ _) :=
              Finset.noncommProd_congr (Finset.map_cons jEquiv.toEmbedding a s ha) (fun _ _ ↦ rfl) _
            rw [h2, h1]; rfl
          rw [Finset.noncommProd_cons, hcons, ih]; rfl
      rw [hreindex_T Finset.univ]
      exact Finset.noncommProd_congr hmap (fun _ _ ↦ rfl) _
    have hH_pow : H ^ q = 1 := by
      let fJ (j : Fin p) : Module.End K (DPi S₀) :=
        dCoordAct (dimOf S₀) j (jordanBlock K (dimOf S₀ j))
      have hpwJ : ∀ (T : Finset (Fin p)),
          (T : Set (Fin p)).Pairwise (Function.onFun Commute fJ) :=
        fun _ _ _ _ _ hne ↦ dCoordAct_comm (dimOf S₀) hne _ _
      have hpow_S : ∀ (T : Finset (Fin p)), (T.noncommProd fJ (hpwJ T)) ^ q = 1 := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp [Finset.noncommProd_empty]
        | cons a s ha ih =>
          rw [Finset.noncommProd_cons]
          have hcomm : Commute (fJ a) (s.noncommProd fJ (hpwJ s)) := by
            refine Finset.noncommProd_induction (p := fun x ↦ Commute (fJ a) x) _ _ _
              (fun _ _ hx hy ↦ hx.mul_right hy) (Commute.one_right _) fun j hj ↦ ?_
            exact dCoordAct_comm (dimOf S₀) (j₁ := a) (j₂ := j) (fun h ↦ ha (h ▸ hj)) _ _
          rw [hcomm.mul_pow, ← dCoordAct_pow, hjb_pow a, dCoordAct_one, ih, one_mul]
      exact hpow_S Finset.univ
    have hH_zero : (H - 1) ^ q = 0 := by
      have h1 := sub_one_pow_prime_pow (K := K) p H i
      rw [hH_pow, sub_self] at h1
      exact h1
    -- Pick `j₀ ∉ S₀.1` (since `S₀.1.card = r < p`), so factor `j₀` is `jordanBlock K q` (free!).
    have hex_j0 : ∃ j₀ : Fin p, j₀ ∉ S₀.1 := by
      by_contra hall
      push Not at hall
      have huniv : S₀.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have : r = p := by rw [← S₀.2, huniv]; simp
      omega
    obtain ⟨j₀, hj₀⟩ := hex_j0
    have hdim0 : dimOf S₀ j₀ = q := by simp [dimOf, hj₀]
    have hfree0 : ∀ d, d ≠ q → blockCount (jordanBlock K (dimOf S₀ j₀)) d = 0 := fun d hd ↦ by
      rw [hdim0, blockCount_jordanBlock K (by omega) d]; simp [hd]
    have hzero0 : (jordanBlock K (dimOf S₀ j₀) - 1) ^ q = 0 := by
      rw [hdim0, jordanBlock_sub_one, shift_pow_self]
    refine ⟨eS, fun w ↦ by rw [heS, hprod_eq], hH_zero, fun d hd ↦ ?_⟩
    exact blockCount_dCoordAct_prod_free p (dimOf S₀) (fun j ↦ jordanBlock K (dimOf S₀ j))
      i hjb_pow j₀ hfree0 hzero0 d hd
  -- Combine all orbits!
  constructor
  · -- `(koszulOp K p q r - 1) ^ (p * q) = 0`
    refine LinearMap.ext fun v ↦ eOrb.injective ?_
    have hpow_conj : ∀ (k : ℕ) (w : koszulIdx p q r → K),
        eOrb (((koszulOp K p q r - 1) ^ k) w) =
          ((LinearMap.piMap (fun o : Orb ↦ twistedCyclicOp K p (Aop o.out)) - 1) ^ k) (eOrb w) := by
      intro k; induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          LinearMap.sub_apply, LinearMap.sub_apply, map_sub, heOrb_map,
          Module.End.one_apply, Module.End.one_apply, ih]
    rw [hpow_conj, LinearMap.zero_apply, map_zero]
    funext o
    obtain ⟨eS, heS, hH_zero, _⟩ := horb_prop o.out
    let H := Finset.univ.noncommProd
      (fun j : Fin p ↦ dCoordAct (dimOf o.out) j (jordanBlock K (dimOf o.out j)))
      (fun j₁ _ j₂ _ hne ↦ dCoordAct_comm (dimOf o.out) hne _ _)
    have hpi_pow : ∀ (k : ℕ) (F : ∀ o' : Orb, Fin p → DPi o'.out),
        (((LinearMap.piMap (fun o' : Orb ↦ twistedCyclicOp K p (Aop o'.out)) - 1) ^ k) F) o =
          ((twistedCyclicOp K p (Aop o.out) - 1) ^ k) (F o) := by
      intro k; induction k with
      | zero => intro F; simp
      | succ k ih =>
        intro F
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change (twistedCyclicOp K p (Aop o.out) - 1)
          ((((LinearMap.piMap (fun o' : Orb ↦ twistedCyclicOp K p (Aop o'.out)) - 1) ^ k) F) o) = _
        rw [ih]
    rw [hpi_pow]
    apply eS.injective
    have heS_pow : ∀ (k : ℕ) (w : Fin p → DPi o.out),
        eS (((twistedCyclicOp K p (Aop o.out) - 1) ^ k) w) =
          ((cyclicIndOp K p H - 1) ^ k) (eS w) := by
      intro k; induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          LinearMap.sub_apply, LinearMap.sub_apply, map_sub, heS,
          Module.End.one_apply, Module.End.one_apply, ih]
    rw [heS_pow, Pi.zero_apply, map_zero]
    have hcyc_pow : ∀ (k : ℕ) (w : Fin p → DPi o.out) (j : Fin p),
        (((cyclicIndOp K p H - 1) ^ (p * k)) w) j = ((H - 1) ^ k) (w j) := by
      intro k; induction k with
      | zero => intro w j; simp
      | succ k ih =>
        intro w j
        rw [Nat.mul_succ, pow_add, Module.End.mul_apply, ih, cyclicIndOp_sub_one_pow_p,
          pow_succ, Module.End.mul_apply]
    funext j
    rw [hcyc_pow q (eS (eOrb v o)) j, hH_zero]; rfl
  · -- `∀ c ≠ p * q, blockCount (koszulOp K p q r) c = 0`
    intro c hc
    rw [blockCount_conj' _ _ eOrb heOrb_map c, blockCount_piMap]
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    obtain ⟨eS, heS, hH_zero, hH_free⟩ := horb_prop o.out
    let H := Finset.univ.noncommProd
      (fun j : Fin p ↦ dCoordAct (dimOf o.out) j (jordanBlock K (dimOf o.out j)))
      (fun j₁ _ j₂ _ hne ↦ dCoordAct_comm (dimOf o.out) hne _ _)
    rw [blockCount_conj' _ _ eS heS c]
    have hH_unip : IsUnipotent H := ⟨q, hH_zero⟩
    have hbc := blockCount_cyclicIndOp p hH_unip
    by_cases hdvd : p ∣ c
    · obtain ⟨d, rfl⟩ := hdvd
      by_cases hd0 : d = 0
      · subst hd0; simp [blockCount]
      · rw [hbc.2 d (by omega)]
        exact hH_free d (fun h ↦ hc (by rw [h]))
    · exact hbc.1 c hdvd

/-- Equivariance of the Koszul differential: `∂_{r+1} ∘ u_{r+1} = u_r ∘ ∂_{r+1}`. -/
private theorem koszulDiff_comm (p : ℕ) [Fact p.Prime] {q : ℕ} (hq2 : 2 ≤ q) (r : ℕ)
    (v : koszulIdx p q (r + 1) → K) :
    koszulDiff K p q r (koszulOp K p q (r + 1) v) =
      koszulOp K p q r (koszulDiff K p q r v) := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  funext ⟨⟨T, α⟩, hT_card, hT_lt⟩
  have hmem_map : ∀ (S : Finset (Fin p)) (a : Fin p),
      a ∈ S.map σ.symm.toEmbedding ↔ σ a ∈ S := fun S a ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨b, hb, hEq⟩ ↦ by rw [← hEq, Equiv.apply_symm_apply]; exact hb,
      fun h ↦ ⟨σ a, h, Equiv.symm_apply_apply σ a⟩⟩
  have hmap_insert : ∀ (j : Fin p) (S : Finset (Fin p)),
      (insert j S).map σ.symm.toEmbedding = insert (σ.symm j) (S.map σ.symm.toEmbedding) := by
    intro j S; ext a; simp
  -- Helper: comparing prefix counts `pos(T, j)` and `pos(σ⁻¹ T, σ⁻¹ j)` for `j ≠ 0`.
  have hpos_shift : ∀ (j : Fin p), j ≠ ⟨0, hp.pos⟩ →
      (T.filter (· < j)).card =
        ((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card +
          if (⟨0, hp.pos⟩ : Fin p) ∈ T then 1 else 0 := by
    intro j hj0
    have hj_pos : 0 < j.1 := by
      by_contra h0; exact hj0 (Fin.ext (by dsimp; omega))
    have hσj_val : (σ.symm j).1 = j.1 - 1 := by
      change (j.1 + p - 1) % p = j.1 - 1
      rw [show j.1 + p - 1 = (j.1 - 1) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hbij : ((T.erase ⟨0, hp.pos⟩).filter (· < j)).card =
        ((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card := by
      refine Finset.card_bij (fun a _ ↦ σ.symm a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_erase] at ha
        rw [Finset.mem_filter, hmem_map, Equiv.apply_symm_apply]
        refine ⟨ha.1.2, ?_⟩
        have ha_pos : 0 < a.1 := by by_contra h0; exact ha.1.1 (Fin.ext (by dsimp; omega))
        have hσa_val : (σ.symm a).1 = a.1 - 1 := by
          change (a.1 + p - 1) % p = a.1 - 1
          rw [show a.1 + p - 1 = (a.1 - 1) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        change (σ.symm a).1 < (σ.symm j).1
        rw [hσa_val, hσj_val]; have : a.1 < j.1 := ha.2; omega
      · intro a₁ _ a₂ _ hEq; exact σ.symm.injective hEq
      · intro b hb
        rw [Finset.mem_filter, hmem_map] at hb
        have hσb_ne : σ b ≠ ⟨0, hp.pos⟩ := fun h0 ↦ by
          have hb_eq : b = σ.symm ⟨0, hp.pos⟩ := by rw [← h0]; simp
          have hb_val : b.1 = p - 1 := by
            rw [hb_eq]; change (0 + p - 1) % p = p - 1
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          have : b.1 < (σ.symm j).1 := hb.2
          rw [hb_val, hσj_val] at this; omega
        refine ⟨σ b, ?_, Equiv.symm_apply_apply σ b⟩
        rw [Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨hσb_ne, hb.1⟩, ?_⟩
        have hb_lt : b.1 < j.1 - 1 := by rw [← hσj_val]; exact hb.2
        change (b.1 + 1) % p < j.1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    by_cases h0T : (⟨0, hp.pos⟩ : Fin p) ∈ T
    · simp only [h0T, ↓reduceIte]
      have h0_lt : (⟨0, hp.pos⟩ : Fin p) < j := hj_pos
      have hfil : T.filter (· < j) =
          insert ⟨0, hp.pos⟩ ((T.erase ⟨0, hp.pos⟩).filter (· < j)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro ⟨haT, haj⟩
          by_cases ha0 : a = ⟨0, hp.pos⟩
          · left; exact ha0
          · right; exact ⟨⟨ha0, haT⟩, haj⟩
        · rintro (rfl | ⟨⟨_, haT⟩, haj⟩)
          · exact ⟨h0T, h0_lt⟩
          · exact ⟨haT, haj⟩
      rw [hfil, Finset.card_insert_of_notMem (by simp), hbij]
    · simp only [h0T, ↓reduceIte, add_zero]
      rw [Finset.erase_eq_of_notMem h0T] at hbij
      exact hbij
  -- Expand both sides and swap sums on RHS, matching `j` with `k = σ⁻¹ j`.
  dsimp only [koszulDiff, koszulOp, LinearMap.coe_mk, AddHom.coe_mk]
  -- Move outer factor and sum over `y` inside on RHS, then reindex `k ↦ σ k` (`j = σ k`).
  rw [Finset.mul_sum]
  have hrhs_swap :
      (∑ y : Fin q,
        (if (⟨0, hp.pos⟩ : Fin p) ∈ T then (-1 : K) ^ (r - 1) else 1) *
          (jordanBlock K q (Pi.single y 1) (α ⟨0, hp.pos⟩) *
            if hy : (⟨0, hp.pos⟩ : Fin p) ∈ T → y.1 < q - 1 then
              ∑ k : Fin p,
                if hk : k ∉ T.map σ.symm.toEmbedding ∧
                    ((Function.update α ⟨0, hp.pos⟩ y ∘ σ) k).1 < q - 1 then
                  (-1 : K) ^ ((T.map σ.symm.toEmbedding).filter (· < k)).card *
                    v ⟨(insert k (T.map σ.symm.toEmbedding),
                        Function.update α ⟨0, hp.pos⟩ y ∘ σ),
                      by
                        refine ⟨by rw [Finset.card_insert_of_notMem hk.1]; simp [hT_card],
                          fun i hi ↦ ?_⟩
                        rcases Finset.mem_insert.mp hi with rfl | hi'
                        · exact hk.2
                        · rw [hmem_map] at hi'
                          by_cases h0 : σ i = ⟨0, hp.pos⟩
                          · simp only [Function.comp_apply, h0, Function.update_self]
                            exact hy (h0 ▸ hi')
                          · simp only [Function.comp_apply, Function.update_of_ne h0]
                            exact hT_lt (σ i) hi'⟩
                else 0
            else 0)) =
      ∑ j : Fin p, ∑ y : Fin q,
        (if (⟨0, hp.pos⟩ : Fin p) ∈ T then (-1 : K) ^ (r - 1) else 1) *
          (jordanBlock K q (Pi.single y 1) (α ⟨0, hp.pos⟩) *
            if hy : (⟨0, hp.pos⟩ : Fin p) ∈ T → y.1 < q - 1 then
              if hk : σ.symm j ∉ T.map σ.symm.toEmbedding ∧
                  ((Function.update α ⟨0, hp.pos⟩ y ∘ σ) (σ.symm j)).1 < q - 1 then
                (-1 : K) ^ ((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card *
                  v ⟨(insert (σ.symm j) (T.map σ.symm.toEmbedding),
                      Function.update α ⟨0, hp.pos⟩ y ∘ σ),
                    by
                      refine ⟨by rw [Finset.card_insert_of_notMem hk.1]; simp [hT_card],
                        fun i hi ↦ ?_⟩
                      rcases Finset.mem_insert.mp hi with rfl | hi'
                      · exact hk.2
                      · rw [hmem_map] at hi'
                        by_cases h0 : σ i = ⟨0, hp.pos⟩
                        · simp only [Function.comp_apply, h0, Function.update_self]
                          exact hy (h0 ▸ hi')
                        · simp only [Function.comp_apply, Function.update_of_ne h0]
                          exact hT_lt (σ i) hi'⟩
              else 0
            else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : (⟨0, hp.pos⟩ : Fin p) ∈ T → y.1 < q - 1
    · simp only [eq_true hy, ↓reduceDIte, Finset.mul_sum]
      exact (Fintype.sum_equiv σ.symm _ _ fun j ↦ rfl).symm
    · simp only [eq_false hy, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
  rw [hrhs_swap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj0 : j = ⟨0, hp.pos⟩
  · -- Case `j = 0`: compare LHS (`0 ∉ T ∧ α 0 < q - 1`) with RHS (`k = σ⁻¹ 0`).
    subst hj0
    have h0_filter : (T.filter (· < ⟨0, hp.pos⟩)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _; exact not_lt_of_ge (Nat.zero_le a.1)
    by_cases h0T : (⟨0, hp.pos⟩ : Fin p) ∈ T
    · have hnotL : ¬ ((⟨0, hp.pos⟩ : Fin p) ∉ T ∧ (α ⟨0, hp.pos⟩).1 < q - 1) := fun h ↦ h.1 h0T
      have hnotR : σ.symm ⟨0, hp.pos⟩ ∈ T.map σ.symm.toEmbedding := by
        rw [hmem_map, Equiv.apply_symm_apply]; exact h0T
      simp only [eq_false hnotL, ↓reduceDIte]
      symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with hy hk
      · exact absurd hnotR hk.1
      · ring
      · ring
    · -- `0 ∉ T`: `σ⁻¹ 0 ∉ σ⁻¹ T` and every element of `σ⁻¹ T` is `< σ⁻¹ 0 = p - 1`!
      have hnotR : σ.symm ⟨0, hp.pos⟩ ∉ T.map σ.symm.toEmbedding := by
        rw [hmem_map, Equiv.apply_symm_apply]; exact h0T
      have hpos_last : ((T.map σ.symm.toEmbedding).filter (· < σ.symm ⟨0, hp.pos⟩)).card = r := by
        have hsub : (T.map σ.symm.toEmbedding).filter (· < σ.symm ⟨0, hp.pos⟩) =
            T.map σ.symm.toEmbedding := by
          ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro ha
          have hne : a ≠ σ.symm ⟨0, hp.pos⟩ := fun h ↦ hnotR (h ▸ ha)
          have hval : (σ.symm ⟨0, hp.pos⟩).1 = p - 1 := by
            change (0 + p - 1) % p = p - 1
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          change a.1 < (σ.symm ⟨0, hp.pos⟩).1
          rw [hval]
          have : a.1 ≠ p - 1 := fun h ↦ hne (Fin.ext (by omega))
          omega
        rw [hsub]; simp [hT_card]
      by_cases hα0 : (α ⟨0, hp.pos⟩).1 < q - 1
      · have hcondL : (⟨0, hp.pos⟩ : Fin p) ∉ T ∧ (α ⟨0, hp.pos⟩).1 < q - 1 := ⟨h0T, hα0⟩
        have hv_mul : ∀ (c₁ c₂ : K) {S₁ S₂ : Finset (Fin p)} {β : Fin p → Fin q} {h₁ h₂},
            c₁ = c₂ → S₁ = S₂ → c₁ * v ⟨(S₁, β), h₁⟩ = c₂ * v ⟨(S₂, β), h₂⟩ := by
          rintro c₁ _ S₁ _ β h₁ h₂ rfl rfl; rfl
        simp only [eq_true hcondL, ↓reduceDIte]
        simp only [h0_filter, pow_zero, one_mul, Finset.mem_insert_self, ↓reduceIte,
          Nat.add_sub_cancel, h0T, hpos_last, Function.comp_apply, Equiv.apply_symm_apply,
          Function.update_self, Finset.mul_sum, true_implies, false_implies, ↓reduceDIte]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hylt : y.1 < q - 1
        · simp only [hylt, hnotR, not_false_eq_true, and_self, ↓reduceDIte, ← mul_assoc]
          exact hv_mul _ _ (by ring) (hmap_insert ⟨0, hp.pos⟩ T)
        · simp only [hylt, and_false, ↓reduceDIte, mul_zero]
      · -- `α 0 = q - 1`: LHS is `0`; on RHS, every `y < q - 1` has `M(q - 1, y) = 0`!
        have hnotL : ¬ ((⟨0, hp.pos⟩ : Fin p) ∉ T ∧ (α ⟨0, hp.pos⟩).1 < q - 1) := fun h ↦ hα0 h.2
        have hα_top : (α ⟨0, hp.pos⟩).1 = q - 1 := by omega
        simp only [eq_false hnotL, ↓reduceDIte]
        simp only [h0T, ↓reduceIte, one_mul, false_implies, ↓reduceDIte, Function.comp_apply,
          Equiv.apply_symm_apply, Function.update_self]
        symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hylt : y.1 < q - 1
        · rw [jordanBlock_top_zero hq2 y (α ⟨0, hp.pos⟩) hylt hα_top, zero_mul]
        · have hkR : ¬ (σ.symm ⟨0, hp.pos⟩ ∉ T.map σ.symm.toEmbedding ∧ y.1 < q - 1) :=
            fun h ↦ hylt h.2
          simp only [eq_false hkR, ↓reduceDIte, mul_zero]
  · -- Case `j ≠ 0`: match `j` on LHS with `σ⁻¹ j` on RHS.
    have h0_ins : (⟨0, hp.pos⟩ : Fin p) ∈ insert j T ↔ (⟨0, hp.pos⟩ : Fin p) ∈ T := by
      simp only [Finset.mem_insert, Ne.symm hj0, false_or]
    have hmem_j : σ.symm j ∉ T.map σ.symm.toEmbedding ↔ j ∉ T := by
      rw [hmem_map, Equiv.apply_symm_apply]
    have hv_mul : ∀ (c₁ c₂ : K) {S₁ S₂ : Finset (Fin p)} {β : Fin p → Fin q} {h₁ h₂},
        c₁ = c₂ → S₁ = S₂ → c₁ * v ⟨(S₁, β), h₁⟩ = c₂ * v ⟨(S₂, β), h₂⟩ := by
      rintro c₁ _ S₁ _ β h₁ h₂ rfl rfl; rfl
    by_cases hcond : j ∉ T ∧ (α j).1 < q - 1
    · simp only [eq_true hcond, ↓reduceDIte, h0_ins, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : (⟨0, hp.pos⟩ : Fin p) ∈ T → y.1 < q - 1
      · have hkR : σ.symm j ∉ T.map σ.symm.toEmbedding ∧
            ((Function.update α ⟨0, hp.pos⟩ y ∘ σ) (σ.symm j)).1 < q - 1 := by
          rw [hmem_j, Function.comp_apply, Equiv.apply_symm_apply, Function.update_of_ne hj0]
          exact hcond
        simp only [eq_true hy, eq_true hkR, ↓reduceDIte]
        rw [hpos_shift j hj0]
        by_cases h0T : (⟨0, hp.pos⟩ : Fin p) ∈ T
        · have hr1 : 1 ≤ r := by
            rw [← hT_card]; exact Finset.card_pos.mpr ⟨⟨0, hp.pos⟩, h0T⟩
          simp only [h0T, ↓reduceIte, Nat.add_sub_cancel, ← mul_assoc]
          have hsign : (-1 : K) ^ (((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card + 1) *
              (-1 : K) ^ r =
              (-1 : K) ^ (r - 1) *
              (-1 : K) ^ ((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card := by
            rw [← pow_add, ← pow_add]
            have hexp : ((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card + 1 + r =
                (r - 1) + ((T.map σ.symm.toEmbedding).filter (· < σ.symm j)).card + 2 := by omega
            rw [hexp, pow_add]; norm_num
          exact hv_mul _ _ (by rw [hsign]; ring) (hmap_insert j T)
        · simp only [h0T, ↓reduceIte, add_zero, ← mul_assoc]
          exact hv_mul _ _ (by ring) (hmap_insert j T)
      · simp only [eq_false hy, ↓reduceDIte]; ring
    · simp only [eq_false hcond, ↓reduceDIte]
      symm; refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hnotR : ¬ (σ.symm j ∉ T.map σ.symm.toEmbedding ∧
          ((Function.update α ⟨0, hp.pos⟩ y ∘ σ) (σ.symm j)).1 < q - 1) := by
        rw [hmem_j, Function.comp_apply, Equiv.apply_symm_apply, Function.update_of_ne hj0]
        exact hcond
      simp only [eq_false hnotR, ↓reduceDIte]
      split_ifs <;> ring

/-- Equivariance of the augmentation `ε : C_0 → K`. -/
private theorem koszulAug_comm (p : ℕ) [Fact p.Prime] {q : ℕ} (hq2 : 2 ≤ q)
    (v : koszulIdx p q 0 → K) :
    koszulAug K p q (by omega) (koszulOp K p q 0 v) = koszulAug K p q (by omega) v := by
  have hp : p.Prime := Fact.out
  dsimp only [koszulAug, koszulOp, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.notMem_empty, ↓reduceIte, one_mul, IsEmpty.forall_iff, ↓reduceDIte]
  rw [Finset.sum_eq_single ⟨q - 1, by omega⟩]
  · have hjb1 : jordanBlock K q (Pi.single (⟨q - 1, by omega⟩ : Fin q) (1 : K)) ⟨q - 1, by omega⟩ =
        1 := by
      dsimp only [jordanBlock, shift, LinearMap.add_apply, LinearMap.id_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.add_apply]
      have hnot : ¬ (q - 1 + 1 < q) := by omega
      simp [hnot]
    rw [hjb1, one_mul]
    congr 1; apply Subtype.ext; apply Prod.ext
    · simp
    · funext i
      dsimp only
      by_cases h : cycPerm p hp.pos i = ⟨0, hp.pos⟩
      · rw [Function.comp_apply, h, Function.update_self]
      · rw [Function.comp_apply, Function.update_of_ne h]
  · intro y _ hy
    have hylt : y.1 < q - 1 := by
      have : y.1 ≠ q - 1 := fun h ↦ hy (Fin.ext h)
      omega
    rw [jordanBlock_top_zero hq2 y ⟨q - 1, by omega⟩ hylt rfl, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `koszulAug` is surjective. -/
private theorem koszulAug_surj (p : ℕ) {q : ℕ} (hq : 0 < q) :
    Function.Surjective (koszulAug K p q hq) := fun c ↦
  ⟨Pi.single ⟨(∅, fun _ ↦ ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩), by simp⟩ c, by
    simp [koszulAug]⟩

/-- Exactness at degree `0`: `range (∂_1) = ker ε`. -/
private theorem koszul_exact_zero (p : ℕ) {q : ℕ} (hq2 : 2 ≤ q) :
    LinearMap.range (koszulDiff K p q 0) = LinearMap.ker (koszulAug K p q (by omega)) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    dsimp only [koszulAug, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    -- Define preimage `w : C_1` placing `v (∅, α)` at `({min T(α)}, α)`.
    let Tset (α : Fin p → Fin q) : Finset (Fin p) :=
      Finset.univ.filter fun j ↦ (α j).1 < q - 1
    let w : koszulIdx p q 1 → K := fun y ↦
      if hne : (Tset y.1.2).Nonempty then
        if y.1.1 = {(Tset y.1.2).min' hne} then v ⟨(∅, y.1.2), by simp⟩ else 0
      else 0
    refine ⟨w, funext fun x ↦ ?_⟩
    have hx_empty : x.1.1 = ∅ := Finset.card_eq_zero.mp x.2.1
    dsimp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hne : (Tset x.1.2).Nonempty
    · let j₀ := (Tset x.1.2).min' hne
      have hj₀_lt : (x.1.2 j₀).1 < q - 1 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      rw [Finset.sum_eq_single j₀]
      · have hcond : j₀ ∉ x.1.1 ∧ (x.1.2 j₀).1 < q - 1 := ⟨by simp [hx_empty], hj₀_lt⟩
        simp only [eq_true hcond, ↓reduceDIte]
        have hcard0 : (x.1.1.filter (· < j₀)).card = 0 := by simp [hx_empty]
        rw [hcard0, pow_zero, one_mul]
        dsimp only [w]
        have hins : insert j₀ x.1.1 = {j₀} := by rw [hx_empty]; rfl
        simp only [hne, ↓reduceDIte, hins]
        have hself : ({j₀} : Finset (Fin p)) = {(Tset x.1.2).min' hne} := rfl
        simp only [hself, ↓reduceIte]
        congr 1; exact Subtype.ext (Prod.ext hx_empty.symm rfl)
      · intro j _ hj
        split_ifs with hcond
        · dsimp only [w]
          have hins : insert j x.1.1 = {j} := by rw [hx_empty]; rfl
          have hne_set : ({j} : Finset (Fin p)) ≠ {(Tset x.1.2).min' hne} := fun h ↦
            hj (Finset.singleton_injective h)
          simp only [hne, ↓reduceDIte, hins, hne_set, ↓reduceIte, mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- `Tset x.1.2 = ∅`, so `x.1.2 = const (q - 1)` and `v x = 0` by `hv`.
      have hα_const : x.1.2 = fun _ ↦ ⟨q - 1, by omega⟩ := by
        funext j; apply Fin.ext
        have hnot : ¬ (x.1.2 j).1 < q - 1 := fun hlt ↦
          hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩
        have := (x.1.2 j).2; dsimp; omega
      trans (0 : K)
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (j ∉ x.1.1 ∧ (x.1.2 j).1 < q - 1) := fun h ↦
          hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.2⟩⟩
        simp only [eq_false hnot, ↓reduceDIte]
      · have hx_eq : x = ⟨(∅, fun _ ↦ ⟨q - 1, by omega⟩), by simp⟩ :=
          Subtype.ext (Prod.ext hx_empty hα_const)
        rw [hx_eq]; exact hv.symm

/-- Exactness at intermediate degrees `r + 1` (`0 ≤ r`): `range (∂_{r+2}) = ker (∂_{r+1})`. -/
private theorem koszul_exact_succ (p : ℕ) {q : ℕ} (r : ℕ) :
    LinearMap.range (koszulDiff K p q (r + 1)) = LinearMap.ker (koszulDiff K p q r) := by
  have hpos_ins : ∀ (S : Finset (Fin p)) (a b : Fin p), a < b → a ∉ S →
      ((insert a S).filter (· < b)).card = (S.filter (· < b)).card + 1 := by
    intro S a b hab haS
    have hfil : (insert a S).filter (· < b) = insert a (S.filter (· < b)) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hcS, hcb⟩
        · left; rfl
        · right; exact ⟨hcS, hcb⟩
      · rintro (rfl | ⟨hcS, hcb⟩)
        · exact ⟨Or.inl rfl, hab⟩
        · exact ⟨Or.inr hcS, hcb⟩
    rw [hfil, Finset.card_insert_of_notMem (by simp [haS])]
  have hpos_ins_gt : ∀ (S : Finset (Fin p)) (a b : Fin p), b < a →
      ((insert a S).filter (· < b)).card = (S.filter (· < b)).card := by
    intro S a b hba
    congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hcS, hcb⟩
      · exact absurd (lt_trans hba hcb) (lt_irrefl b)
      · exact ⟨hcS, hcb⟩
    · intro ⟨hcS, hcb⟩; exact ⟨Or.inr hcS, hcb⟩
  apply le_antisymm
  · -- `∂_{r+1} ∘ ∂_{r+2} = 0` by pairing `(j₁, j₂)` with `(j₂, j₁)`.
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    funext x
    dsimp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    let term (j₁ j₂ : Fin p) : K :=
      if h1 : j₁ ∉ x.1.1 ∧ (x.1.2 j₁).1 < q - 1 then
        if h2 : j₂ ∉ insert j₁ x.1.1 ∧ (x.1.2 j₂).1 < q - 1 then
          (-1 : K) ^ (x.1.1.filter (· < j₁)).card *
            ((-1 : K) ^ ((insert j₁ x.1.1).filter (· < j₂)).card *
              v ⟨(insert j₂ (insert j₁ x.1.1), x.1.2), by
                refine ⟨by rw [Finset.card_insert_of_notMem h2.1,
                  Finset.card_insert_of_notMem h1.1, x.2.1], fun i hi ↦ ?_⟩
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · exact h2.2
                · rcases Finset.mem_insert.mp hi' with rfl | hi''
                  · exact h1.2
                  · exact x.2.2 i hi''⟩)
        else 0
      else 0
    have hlhs : (∑ j₁ : Fin p, if h1 : j₁ ∉ x.1.1 ∧ (x.1.2 j₁).1 < q - 1 then
          (-1 : K) ^ (x.1.1.filter (· < j₁)).card *
            ∑ j₂ : Fin p, if h2 : j₂ ∉ insert j₁ x.1.1 ∧ (x.1.2 j₂).1 < q - 1 then
              (-1 : K) ^ ((insert j₁ x.1.1).filter (· < j₂)).card *
                v ⟨(insert j₂ (insert j₁ x.1.1), x.1.2), by
                  refine ⟨by rw [Finset.card_insert_of_notMem h2.1,
                    Finset.card_insert_of_notMem h1.1, x.2.1], fun i hi ↦ ?_⟩
                  rcases Finset.mem_insert.mp hi with rfl | hi'
                  · exact h2.2
                  · rcases Finset.mem_insert.mp hi' with rfl | hi''
                    · exact h1.2
                    · exact x.2.2 i hi''⟩
            else 0
        else 0) = ∑ j₁ : Fin p, ∑ j₂ : Fin p, term j₁ j₂ := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      by_cases h1 : j₁ ∉ x.1.1 ∧ (x.1.2 j₁).1 < q - 1
      · simp only [eq_true h1, ↓reduceDIte, Finset.mul_sum, term]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        split_ifs <;> ring
      · simp only [eq_false h1, ↓reduceDIte, term, Finset.sum_const_zero]
    rw [hlhs]
    have hanti : ∀ j₁ j₂ : Fin p, term j₁ j₂ + term j₂ j₁ = 0 := fun j₁ j₂ ↦ by
      by_cases heq : j₁ = j₂
      · subst heq; simp [term]
      · by_cases h1 : j₁ ∉ x.1.1 ∧ (x.1.2 j₁).1 < q - 1
        · by_cases h2 : j₂ ∉ x.1.1 ∧ (x.1.2 j₂).1 < q - 1
          · have h12 : j₂ ∉ insert j₁ x.1.1 ∧ (x.1.2 j₂).1 < q - 1 :=
              ⟨by simp [Finset.mem_insert, Ne.symm heq, h2.1], h2.2⟩
            have h21 : j₁ ∉ insert j₂ x.1.1 ∧ (x.1.2 j₁).1 < q - 1 :=
              ⟨by simp [Finset.mem_insert, heq, h1.1], h1.2⟩
            simp only [term, eq_true h1, eq_true h2, eq_true h12, eq_true h21, ↓reduceDIte,
              ← mul_assoc]
            have hv_add : ∀ (c₁ c₂ : K) {S₁ S₂ : Finset (Fin p)} {β : Fin p → Fin q} {h₁ h₂},
                c₁ + c₂ = 0 → S₁ = S₂ → c₁ * v ⟨(S₁, β), h₁⟩ + c₂ * v ⟨(S₂, β), h₂⟩ = 0 := by
              rintro c₁ c₂ S₁ _ β h₁ h₂ hc rfl
              rw [← add_mul, hc, zero_mul]
            refine hv_add _ _ ?_ (Finset.insert_comm j₂ j₁ x.1.1)
            rcases lt_or_gt_of_ne heq with hlt | hgt
            · rw [hpos_ins x.1.1 j₁ j₂ hlt h1.1, hpos_ins_gt x.1.1 j₂ j₁ hlt, pow_succ]
              ring
            · rw [hpos_ins_gt x.1.1 j₁ j₂ hgt, hpos_ins x.1.1 j₂ j₁ hgt h2.1, pow_succ]
              ring
          · have hnot12 : ¬ (j₂ ∉ insert j₁ x.1.1 ∧ (x.1.2 j₂).1 < q - 1) := fun h ↦
              h2 ⟨fun hm ↦ h.1 (Finset.mem_insert_of_mem hm), h.2⟩
            simp only [term, eq_true h1, eq_false h2, eq_false hnot12, ↓reduceDIte, add_zero]
        · have hnot21 : ¬ (j₁ ∉ insert j₂ x.1.1 ∧ (x.1.2 j₁).1 < q - 1) := fun h ↦
            h1 ⟨fun hm ↦ h.1 (Finset.mem_insert_of_mem hm), h.2⟩
          simp only [term, eq_false h1, eq_false hnot21, ↓reduceDIte, zero_add]
          split_ifs <;> rfl
    have hsplit : (∑ j₁ : Fin p, ∑ j₂ : Fin p, term j₁ j₂) =
        ∑ j₁ ∈ Finset.univ, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), (term j₁ j₂ + term j₂ j₁) := by
      have hdiag : ∀ j : Fin p, term j j = 0 := fun j ↦ by simp [term]
      have hdecomp : ∀ j₁ : Fin p,
          (∑ j₂ : Fin p, term j₁ j₂) =
            (∑ j₂ ∈ Finset.univ.filter (j₁ < ·), term j₁ j₂) +
            (∑ j₂ ∈ Finset.univ.filter (· < j₁), term j₁ j₂) := fun j₁ ↦ by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun a _ h1 h2 ↦
          not_lt.mpr h1.le h2)]
        have hsub : (Finset.univ.filter (j₁ < ·) ∪ Finset.univ.filter (· < j₁)) =
            Finset.univ.erase j₁ := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, and_true]
          exact ⟨fun h ↦ h.elim (fun h ↦ h.ne') (fun h ↦ h.ne),
            fun h ↦ (lt_or_gt_of_ne h).symm⟩
        rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hdiag, zero_add]
      simp_rw [hdecomp, Finset.sum_add_distrib]
      have hswap : (∑ j₁ : Fin p, ∑ j₂ ∈ Finset.univ.filter (· < j₁), term j₁ j₂) =
          ∑ j₁ : Fin p, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), term j₂ j₁ := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
      rw [hswap, ← Finset.sum_add_distrib]
    rw [hsplit]
    exact Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ hanti j₁ j₂
  · -- Contracting homotopy via `j₀ = min {j | (α j).1 < q - 1}`.
    intro v hv
    rw [LinearMap.mem_ker] at hv
    let Tset (α : Fin p → Fin q) : Finset (Fin p) :=
      Finset.univ.filter fun j ↦ (α j).1 < q - 1
    let w : koszulIdx p q (r + 2) → K := fun y ↦
      if hne : (Tset y.1.2).Nonempty then
        let j₀ := (Tset y.1.2).min' hne
        if hj₀ : j₀ ∈ y.1.1 then
          v ⟨(y.1.1.erase j₀, y.1.2), by
            refine ⟨by rw [Finset.card_erase_of_mem hj₀, y.2.1]; rfl,
              fun i hi ↦ y.2.2 i (Finset.mem_of_mem_erase hi)⟩⟩
        else 0
      else 0
    refine ⟨w, funext fun x ↦ ?_⟩
    have hS_ne : x.1.1.Nonempty := Finset.card_pos.mp (by rw [x.2.1]; omega)
    obtain ⟨a₀, ha₀⟩ := hS_ne
    have hT_ne : (Tset x.1.2).Nonempty :=
      ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, x.2.2 a₀ ha₀⟩⟩
    let j₀ := (Tset x.1.2).min' hT_ne
    have hj₀_lt : (x.1.2 j₀).1 < q - 1 := (Finset.mem_filter.mp (Finset.min'_mem _ hT_ne)).2
    have hj₀_min : ∀ j : Fin p, (x.1.2 j).1 < q - 1 → j₀ ≤ j := fun j hj ↦
      Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hfil_j0 : ∀ S : Finset (Fin p), (∀ i ∈ S, (x.1.2 i).1 < q - 1) →
        (S.filter (· < j₀)).card = 0 := fun S hS ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi; exact not_lt.mpr (hj₀_min i (hS i hi))
    dsimp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj₀S : j₀ ∈ x.1.1
    · -- Case `j₀ ∈ S`: use `0 = (∂_{r+1} v) (S.erase j₀, α)`.
      let x' : koszulIdx p q r := ⟨(x.1.1.erase j₀, x.1.2), by
        refine ⟨by rw [Finset.card_erase_of_mem hj₀S, x.2.1]; rfl,
          fun i hi ↦ x.2.2 i (Finset.mem_of_mem_erase hi)⟩⟩
      have hv0 := congrFun hv x'
      dsimp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hv0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hv0
      have hcond0 : j₀ ∉ x'.1.1 ∧ (x'.1.2 j₀).1 < q - 1 := ⟨by simp [x'], hj₀_lt⟩
      simp only [eq_true hcond0, ↓reduceDIte, hfil_j0 x'.1.1 x'.2.2, pow_zero, one_mul] at hv0
      have hv_x : ∀ h, v ⟨(insert j₀ x'.1.1, x'.1.2), h⟩ = v x := fun _ ↦
        congrArg v (Subtype.ext (Prod.ext (Finset.insert_erase hj₀S) rfl))
      rw [hv_x] at hv0
      rw [eq_neg_of_add_eq_zero_left hv0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.sum_neg_distrib]
      have hnot0 : ¬ (j₀ ∉ x.1.1 ∧ (x.1.2 j₀).1 < q - 1) := fun h ↦ h.1 hj₀S
      simp only [eq_false hnot0, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hiff : (j ∉ x.1.1 ∧ (x.1.2 j).1 < q - 1) ↔ (j ∉ x'.1.1 ∧ (x'.1.2 j).1 < q - 1) := by
        simp [x', Finset.mem_erase, hj_ne]
      by_cases hcond : j ∉ x.1.1 ∧ (x.1.2 j).1 < q - 1
      · have hcond' : j ∉ x'.1.1 ∧ (x'.1.2 j).1 < q - 1 := hiff.mp hcond
        have hlt : j₀ < j := lt_of_le_of_ne (hj₀_min j hcond.2) hj_ne.symm
        have hj₀_ins : (Tset x.1.2).min' hT_ne ∈ insert j x.1.1 := Finset.mem_insert_of_mem hj₀S
        simp only [eq_true hcond, eq_true hcond', ↓reduceDIte]
        dsimp only [w]
        simp only [hT_ne, ↓reduceDIte, hj₀_ins]
        have hpos_eq : (x.1.1.filter (· < j)).card = (x'.1.1.filter (· < j)).card + 1 := by
          have h1 := hpos_ins x'.1.1 j₀ j hlt (by simp [x'])
          have h2 : insert j₀ x'.1.1 = x.1.1 := Finset.insert_erase hj₀S
          rwa [h2] at h1
        have hv_eq : ∀ {h₁ h₂},
            v ⟨((insert j x.1.1).erase j₀, x.1.2), h₁⟩ = v ⟨(insert j x'.1.1, x'.1.2), h₂⟩ :=
          fun {_ _} ↦
            congrArg v (Subtype.ext (Prod.ext (Finset.erase_insert_of_ne hj_ne) rfl))
        rw [hpos_eq, pow_succ]
        have hneg : ∀ (a b : K), a = b →
            (-1 : K) ^ (x'.1.1.filter (· < j)).card * (-1) * a =
              -((-1 : K) ^ (x'.1.1.filter (· < j)).card * b) := fun a _ h ↦ by subst h; ring
        exact hneg _ _ hv_eq
      · have hcond' : ¬ (j ∉ x'.1.1 ∧ (x'.1.2 j).1 < q - 1) := mt hiff.mpr hcond
        simp only [eq_false hcond, eq_false hcond', ↓reduceDIte, neg_zero]
    · -- Case `j₀ ∉ S`: only `j = j₀` contributes, giving `v x`.
      rw [Finset.sum_eq_single j₀]
      · have hcond : j₀ ∉ x.1.1 ∧ (x.1.2 j₀).1 < q - 1 := ⟨hj₀S, hj₀_lt⟩
        have hj₀_ins : (Tset x.1.2).min' hT_ne ∈ insert j₀ x.1.1 := Finset.mem_insert_self _ _
        simp only [eq_true hcond, ↓reduceDIte]
        rw [hfil_j0 x.1.1 x.2.2, pow_zero, one_mul]
        dsimp only [w]
        simp only [hT_ne, ↓reduceDIte, hj₀_ins]
        congr 1; exact Subtype.ext (Prod.ext (Finset.erase_insert hj₀S) rfl)
      · intro j _ hj
        split_ifs with hcond
        · have hj₀_not : (Tset x.1.2).min' hT_ne ∉ insert j x.1.1 := by
            change j₀ ∉ insert j x.1.1
            simp [Finset.mem_insert, Ne.symm hj, hj₀S]
          dsimp only [w]
          simp only [hT_ne, ↓reduceDIte, hj₀_not, mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Injectivity of the top Koszul differential `∂_p : C_p → C_{p-1}`. -/
private theorem koszulDiff_top_injective (p : ℕ) [Fact p.Prime] {q : ℕ} :
    Function.Injective (koszulDiff K p q (p - 1)) := by
  have hp : p.Prime := Fact.out
  intro v₁ v₂ hEq
  funext x
  have hx_univ : x.1.1 = Finset.univ := Finset.eq_univ_of_card x.1.1 (by
    rw [x.2.1, Nat.sub_add_cancel hp.one_le, Fintype.card_fin])
  let x0 : koszulIdx p q (p - 1) :=
    ⟨(Finset.univ.erase ⟨0, hp.pos⟩, x.1.2), by
      refine ⟨by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin], fun i _ ↦ x.2.2 i (hx_univ.symm ▸ Finset.mem_univ i)⟩⟩
  have hval := congrFun hEq x0
  dsimp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk] at hval
  have heval : ∀ (v : koszulIdx p q ((p - 1) + 1) → K),
      (∑ j : Fin p, if h : j ∉ x0.1.1 ∧ (x0.1.2 j).1 < q - 1 then
        (-1 : K) ^ (x0.1.1.filter (· < j)).card *
          v ⟨(insert j x0.1.1, x0.1.2), by
            refine ⟨by rw [Finset.card_insert_of_notMem h.1, x0.2.1], fun i hi ↦ ?_⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact h.2
            · exact x0.2.2 i hi'⟩ else 0) = v x := fun v ↦ by
    rw [Finset.sum_eq_single ⟨0, hp.pos⟩]
    · have hcond : (⟨0, hp.pos⟩ : Fin p) ∉ x0.1.1 ∧ (x0.1.2 ⟨0, hp.pos⟩).1 < q - 1 :=
        ⟨by simp [x0], x.2.2 ⟨0, hp.pos⟩ (hx_univ.symm ▸ Finset.mem_univ _)⟩
      have hfil0 : (x0.1.1.filter (· < ⟨0, hp.pos⟩)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _; exact not_lt_of_ge (Nat.zero_le a.1)
      simp only [eq_true hcond, ↓reduceDIte, hfil0, pow_zero, one_mul]
      congr 1; exact Subtype.ext (Prod.ext (by simp [x0, hx_univ]) rfl)
    · intro j _ hj
      have hmem : j ∈ x0.1.1 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hnot : ¬ (j ∉ x0.1.1 ∧ (x0.1.2 j).1 < q - 1) := fun h ↦ h.1 hmem
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heval v₁, heval v₂] at hval
  exact hval

/-- **Ten–Heller Lemma** (`results/half-spin-oddp-adams-contra.md` §5.2, `3bb4c16`, verified in
`results/half-spin-oddp-adams-factcheck-contra.md` row 12): for odd prime `p`, `char K = p`, and
`q = p ^ i` (`i ≥ 1`), `tenOp K p (jordanBlock K (q - 1))` has exactly one Jordan block of size
`p * q - 1` and all other Jordan blocks of size `p * q` (free). -/
theorem tenHeller_J_sub_one_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) (c : ℕ) (hc : c ≠ p * p ^ i) :
    blockCount (tenOp K p (jordanBlock K (p ^ i - 1))) c = if c = p * p ^ i - 1 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨k, rfl⟩ := hp_odd; have := hp.two_le; omega
  let q := p ^ i
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hq_pos : 0 < q := by omega
  let m := p - 1
  have hm_succ : m + 1 = p := Nat.sub_add_cancel hp.one_le
  -- 1. Identify `C_0` with `tenOp K p (jordanBlock K q)`.
  let e0 : (koszulIdx p q 0 → K) ≃ₗ[K] ((Fin p → Fin q) → K) :=
    { toFun := fun v α ↦ v ⟨(∅, α), by simp⟩
      invFun := fun w x ↦ w x.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun x ↦ by
        dsimp only
        congr 1; exact Subtype.ext (Prod.ext (Finset.card_eq_zero.mp x.2.1).symm rfl)
      right_inv := fun _ ↦ rfl }
  have he0_map : ∀ v, e0 (koszulOp K p q 0 v) = tenOp K p (jordanBlock K q) (e0 v) := fun v ↦ by
    funext α
    dsimp only [e0, koszulOp, tenOp, Module.End.mul_apply, coordAct, cycShiftTuple,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finset.notMem_empty, ↓reduceIte, one_mul, IsEmpty.forall_iff, ↓reduceDIte]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 2
  have hC0_zero : (koszulOp K p q 0 - 1) ^ (p * q) = 0 := by
    have hten0 : (tenOp K p (jordanBlock K q) - 1) ^ (p * q) = 0 := by
      have h1 := tenOp_inflation (K := K) p (k := i) (h := jordanBlock K q)
        (by rw [jordanBlock_sub_one, shift_pow_self])
      simpa [pow_succ'] using h1
    refine LinearMap.ext fun v ↦ e0.injective ?_
    have hpow : ∀ (k : ℕ) (w : koszulIdx p q 0 → K),
        e0 (((koszulOp K p q 0 - 1) ^ k) w) = ((tenOp K p (jordanBlock K q) - 1) ^ k) (e0 w) := by
      intro k; induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          LinearMap.sub_apply, LinearMap.sub_apply, map_sub, he0_map,
          Module.End.one_apply, Module.End.one_apply, ih]
    rw [hpow, hten0, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  have hC0_free : ∀ d, d ≠ p * q → blockCount (koszulOp K p q 0) d = 0 := fun d hd ↦ by
    rw [blockCount_conj' _ _ e0 he0_map d]
    exact tenOp_jordanBlock_prime_pow_free p hi d hd
  -- 2. Identify `C_p = C_{m + 1}` with `tenOp K p (jordanBlock K (q - 1))`.
  let eP : (koszulIdx p q (m + 1) → K) ≃ₗ[K] ((Fin p → Fin (q - 1)) → K) :=
    { toFun := fun v α ↦ v ⟨(Finset.univ, fun j ↦ ⟨(α j).1, by have := (α j).2; omega⟩), by
        refine ⟨by rw [Finset.card_univ, Fintype.card_fin, hm_succ], fun j _ ↦ (α j).2⟩⟩
      invFun := fun w x ↦
        have huniv : x.1.1 = Finset.univ := Finset.eq_univ_of_card x.1.1 (by
          rw [x.2.1, hm_succ, Fintype.card_fin])
        w fun j ↦ ⟨(x.1.2 j).1, x.2.2 j (huniv.symm ▸ Finset.mem_univ j)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun x ↦ by
        dsimp only
        have huniv : x.1.1 = Finset.univ := Finset.eq_univ_of_card x.1.1 (by
          rw [x.2.1, hm_succ, Fintype.card_fin])
        congr 1; exact Subtype.ext (Prod.ext huniv.symm (funext fun j ↦ Fin.ext rfl))
      right_inv := fun w ↦ funext fun α ↦ congrArg w (funext fun j ↦ Fin.ext rfl) }
  have hm_even : Even m := by
    obtain ⟨k, hk⟩ := hp_odd; exact ⟨k, by omega⟩
  have hsgn_p : (-1 : K) ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm_even; rw [hk, ← two_mul, pow_mul]; norm_num
  have heP_map : ∀ v, eP (koszulOp K p q (m + 1) v) =
      tenOp K p (jordanBlock K (q - 1)) (eP v) := fun v ↦ by
    funext α
    dsimp only [eP, koszulOp, tenOp, Module.End.mul_apply, coordAct, cycShiftTuple,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finset.mem_univ, ↓reduceIte, Nat.add_sub_cancel, hsgn_p, one_mul, true_implies]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : Fin q ↦ x.1 < q - 1))]
    · symm
      refine Finset.sum_bij (fun x _ ↦ (⟨x.1, by have := x.2; omega⟩ : Fin q)) ?_ ?_ ?_ ?_
      · intro x _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, x.2⟩
      · intro x₁ _ x₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) hEq)
      · intro y hy; exact ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro x _
        simp only [x.2, ↓reduceDIte]
        rw [jordanBlock_sub_eq hq2 x (α ⟨0, hp.pos⟩)]
        congr 2
        refine Subtype.ext (Prod.ext ?_ ?_)
        · ext a
          simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
          exact ⟨cycPerm p hp.pos a, Equiv.symm_apply_apply _ _⟩
        · funext j; apply Fin.ext
          by_cases h0 : cycPerm p hp.pos j = ⟨0, hp.pos⟩
          · simp only [Function.comp_apply, h0, Function.update_self]
          · simp only [Function.comp_apply, Function.update_of_ne h0]
    · intro x _ hx
      have hnot : ¬ x.1 < q - 1 := fun hlt ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
      simp only [hnot, ↓reduceDIte, mul_zero]
  -- 3. Define syzygies `Z r ⊆ C r` (`0 ≤ r < p`) and prove their block counts by induction on `r`.
  let Z : ∀ r : ℕ, Submodule K (koszulIdx p q r → K)
    | 0 => LinearMap.ker (koszulAug K p q hq_pos)
    | r + 1 => LinearMap.ker (koszulDiff K p q r)
  have hZ_inv : ∀ r (v : koszulIdx p q r → K), v ∈ Z r → koszulOp K p q r v ∈ Z r := by
    intro r v hv
    cases r with
    | zero =>
      rw [LinearMap.mem_ker] at hv ⊢
      rw [koszulAug_comm p hq2, hv]
    | succ r =>
      rw [LinearMap.mem_ker] at hv ⊢
      rw [koszulDiff_comm p hq2 r, hv, map_zero]
  let uZ (r : ℕ) : Module.End K (Z r) := LinearMap.restrict (koszulOp K p q r) (hZ_inv r)
  have hrange_Z : ∀ r : ℕ, LinearMap.range (koszulDiff K p q r) = Z r := fun r ↦ by
    cases r with
    | zero => exact koszul_exact_zero p hq2
    | succ r => exact koszul_exact_succ p r
  have hZ_bc : ∀ r < p, ∀ j, 1 ≤ j → j < p * q →
      blockCount (uZ r) j =
        if Even r then (if j = p * q - 1 then 1 else 0) else (if j = 1 then 1 else 0) := by
    intro r
    induction r with
    | zero =>
      intro _ j hj1 hjlt
      have h1_bc : ∀ d, blockCount (1 : Module.End K K) d = if d = 1 then 1 else 0 := by
        intro d
        let e1 : K ≃ₗ[K] (Fin 1 → K) :=
          { toFun := fun c _ ↦ c
            invFun := fun f ↦ f ⟨0, Nat.one_pos⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ funext fun a ↦ by fin_cases a; rfl }
        have he1 : ∀ c : K, e1 ((1 : Module.End K K) c) = jordanBlock K 1 (e1 c) := fun c ↦ by
          funext a; fin_cases a; simp [e1, jordanBlock, shift]
        rw [blockCount_conj' _ _ e1 he1 d, blockCount_jordanBlock K Nat.one_pos d]
      have hs := heller_shift_blockCount (fA := uZ 0) (fF := koszulOp K p q 0)
        (fB := (1 : Module.End K K)) (Submodule.subtype (Z 0)) (koszulAug K p q hq_pos)
        (Submodule.subtype_injective _) (koszulAug_surj p hq_pos)
        (Submodule.range_subtype _) (fun _ ↦ rfl) (koszulAug_comm p hq2) hC0_zero hC0_free
      rw [hs.1 j hj1 hjlt, h1_bc (p * q - j)]
      simp only [Even.zero, ↓reduceIte]
      have hiff : p * q - j = 1 ↔ j = p * q - 1 := by omega
      simp [hiff]
    | succ r ih =>
      intro hrp j hj1 hjlt
      let π : (koszulIdx p q (r + 1) → K) →ₗ[K] Z r :=
        (koszulDiff K p q r).codRestrict (Z r) (fun v ↦ hrange_Z r ▸ ⟨v, rfl⟩)
      have hπ_surj : Function.Surjective π := fun ⟨y, hy⟩ ↦ by
        rw [← hrange_Z r] at hy
        obtain ⟨v, hv⟩ := hy
        exact ⟨v, Subtype.ext hv⟩
      have hker_π : LinearMap.ker π = Z (r + 1) := by
        ext v; simp [π, LinearMap.mem_ker, Z]
      have hπ_map : ∀ v, π (koszulOp K p q (r + 1) v) = uZ r (π v) := fun v ↦
        Subtype.ext (koszulDiff_comm p hq2 r v)
      obtain ⟨hCr_zero, hCr_free⟩ := koszulOp_free_of_lt (K := K) p hi (Nat.succ_pos r) hrp
      have hs := heller_shift_blockCount (fA := uZ (r + 1)) (fF := koszulOp K p q (r + 1))
        (fB := uZ r) (Submodule.subtype (Z (r + 1))) π
        (Submodule.subtype_injective _) hπ_surj
        (by rw [Submodule.range_subtype, hker_π]) (fun _ ↦ rfl) hπ_map hCr_zero hCr_free
      rw [hs.1 j hj1 hjlt, ih (by omega) (p * q - j) (by omega) (by omega)]
      have hiff1 : p * q - j = 1 ↔ j = p * q - 1 := by omega
      have hiff2 : p * q - j = p * q - 1 ↔ j = 1 := by omega
      by_cases hev : Even r
      · have hnot : ¬ Even (r + 1) := Nat.not_even_iff_odd.mpr hev.add_one
        simp [hev, hnot, hiff2]
      · have hev1 : Even (r + 1) := (Nat.not_even_iff_odd.mp hev).add_one
        simp [hev, hev1, hiff1]
  -- 4. Isomorphism `C_{m+1} ≃ₗ[K] Z m` via `koszulDiff K p q m` (`m = p - 1`).
  let φ : (koszulIdx p q (m + 1) → K) →ₗ[K] Z m :=
    (koszulDiff K p q m).codRestrict (Z m) (fun v ↦ hrange_Z m ▸ ⟨v, rfl⟩)
  have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦
    koszulDiff_top_injective p (congrArg Subtype.val h)
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    rw [← hrange_Z m] at hy
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, Subtype.ext hv⟩
  let eTop : (koszulIdx p q (m + 1) → K) ≃ₗ[K] Z m := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have heTop_map : ∀ v, eTop (koszulOp K p q (m + 1) v) = uZ m (eTop v) := fun v ↦
    Subtype.ext (koszulDiff_comm p hq2 m v)
  -- 5. Conclude for all `c ≠ p * q`.
  change blockCount (tenOp K p (jordanBlock K (q - 1))) c = if c = p * q - 1 then 1 else 0
  have hc' : c ≠ p * q := hc
  by_cases hc0 : c = 0
  · subst hc0
    have hne : (0 : ℕ) ≠ p * q - 1 := by
      have : 2 ≤ p * q := le_trans hp.two_le (Nat.le_mul_of_pos_right p hq_pos)
      omega
    simp [blockCount, hne]
  · by_cases hclt : c < p * q
    · rw [← blockCount_conj' _ _ eP heP_map c, blockCount_conj' _ _ eTop heTop_map c,
        hZ_bc m (by omega) c (by omega) hclt]
      simp [hm_even]
    · have hcgt : p * q < c := by omega
      have hne : c ≠ p * q - 1 := by omega
      simp only [hne, ↓reduceIte]
      have hzero : (tenOp K p (jordanBlock K (q - 1)) - 1) ^ (p * q) = 0 := by
        have h1 := tenOp_inflation (K := K) p (k := i) (h := jordanBlock K (q - 1)) (by
          rw [jordanBlock_sub_one, show p ^ i = (q - 1) + 1 by omega, pow_succ, shift_pow_self,
            zero_mul])
        simpa [pow_succ'] using h1
      exact blockCount_eq_zero_of_sub_one_pow_eq_zero hzero hcgt

/-- **Ten–Heller Lemma mod `I_p`**: for odd prime `p`, `char K = p`, and `q = p ^ i` (`i ≥ 1`),
`tenOp K p (jordanBlock K (q - 1)) ≡ J_{p * q - 1} (mod I_p)`. -/
theorem tenHeller_J_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i : ℕ} (hi : 1 ≤ i) :
    SameModIp p (tenOp K p (jordanBlock K (p ^ i - 1))) (jordanBlock K (p * p ^ i - 1)) := by
  have hp : p.Prime := Fact.out
  have hq_pos : 0 < p ^ i := pow_pos hp.pos i
  have hpq2 : 2 ≤ p * p ^ i := le_trans hp.two_le (Nat.le_mul_of_pos_right p hq_pos)
  intro c hc
  have hne : c ≠ p * p ^ i := fun h ↦ hc (h ▸ dvd_mul_right p (p ^ i))
  rw [tenHeller_J_sub_one_blockCount p hp_odd hi c hne,
    blockCount_jordanBlock K (by omega) c]

end TenHeller

end OddPJordan
