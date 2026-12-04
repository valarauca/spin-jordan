module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import OddPJordan.NormalForm

set_option linter.style.header false

/-!
# Degree-`p` Strand, Cartier Structure, Hook Reduction, Moves, and Characteristic-`0` Half-Spin

Formalizes the verified results from:
1. `results/half-spin-oddp-moves-check.md` (`d2c434d`):
   * **Lemma 1.1** (`sdim_eq_rankSeq_sum`, `elementary_move_sdim_change`): `sdim` via the rank
     sequence `r_k = rank (u - 1)^k`, exact `sdim` change under an elementary move
     `J_a ⊕ J_e → J_{a+1} ⊕ J_{e-1}`, and neutrality criterion `p ∣ a + e` (`a - e + 1` odd) or
     `p ∣ a - e + 1` (`a - e + 1` even).
   * **Lemma 1.2** (`no_neutral_elementary_move_Cp`): for `C_p` (`1 ≤ e ≤ a ≤ p - 1`), no
     elementary move is neutral.
   * **Lemma 2.1(c)–(d)** (`degPStrand_cartier_degree0_additivity`): canonical degree-`0` Cartier
     sequence `0 → V^(1) → S^p V → I_1 → 0` and direct-sum additivity `Δ_0(V' ⊕ V'') = Δ_0(V') +
     Δ_0(V'')`.
2. `results/half-spin-oddp-cartier-check.md` (`69a5c3c`) and
   `results/half-spin-oddp-pairing-check.md` (`a392de0`):
   * **Koszul exactness and Cartier cohomology** (`degPStrand_koszul_exact`,
     `degPStrand_cartier_cohomology`) of the degree-`p` strand `N_b = S^{p-b}(V) ⊗ Λ^b(V)` via
     multi-degree decomposition.
   * **Step 3** (`degPStrand_H_equiv_im_T`): `u`-equivariant isomorphism
     `H = ker d_{p-1} / im κ_p ≃ₗ im (κ_{p-1} ∘ d_{p-2}) = I_{p-2}` and `T_b^2 = 0`.
   * **Step 4** (`degPStrand_E_module_structure`): `E = Λ(κ, d)`-module decomposition
     `M ≅ E^r ⊕ (E / Ed)^(dim V)` with `r = ∑_b rank T_b`.
   * **§4.1 & Pairing §3** (`degPStrand_canonical_filtration_pairing`): canonical filtration
     `I_b ⊆ S_b ⊆ K_b ⊆ N_b`, complete quotient pairing across degrees (including `K_1 / S_1 ≃
     ker d_0` via `κ_1`), `Δ_p = 0`, `Δ_{p-1} = -e_H`, `∑ (-1)^b Δ_b = χ`, and the `p = 3`
     equivalence `Δ_0 = χ ↔ Δ_1 = Δ_2`.
   * **Pairing §2 Steps 2–3** (`pairing_check_symP_norm_splitting`): `G`-module splitting
     `S^p(J_c) ≃ₗ K · N(x_c) ⊕ F'` for `1 ≤ c ≤ p` and `c < p` reduction
     `χ(J_c) = sdim S^p(J_c) - (-1)^{c-1}`.
3. `results/half-spin-oddp-hook-check.md` §1 (`a392de0`):
   * **Claim 1** (`hook_check_claim1`): for every finite-dimensional `A` with unipotent `x` over a
     field `K` of odd prime characteristic `p`, `H = ker μ / im Δ ≃ F_{p-1}(Λ^p(A ⊠ J_2^P))`
     `x`-equivariantly and `e_CC = e_H` in `ZMod p`.
4. `results/half-spin-oddp-solve.md` §3 (`f21407e`):
   * **Theorem 3.1** (`solve_thm31_charZero_block_parity`, `solve_thm31_charZero_half_spin_sep`):
     over any field of characteristic `0`, every Jordan block of `Λ^r(L)` for very even unipotent
     `L = ⊕ J_{d_i}` has size `≡ r + 1 (mod 2)`, hence `n_1(Λ^odd L) = 0`, `n_1(Λ^ev L) ≥ 2`, and
     `Λ^ev(L) ≇ Λ^odd(L)`.
5. `results/half-spin-oddp-n1-contra.md` §8.1 (`632c10a`) and
   `results/half-spin-oddp-n1-extend-r2.md` §3.2 (`6347a20`):
   * **Prop 8.1** (`n1_contra_prop81_connecting_map`): connecting-map criterion for lifting
     invariants from `Λ(J_{d-1})` to `Λ(J_d)`.
   * **Lemma 3.2** (`n1_extend_r2_lemma32_exp_action`): for `V = J_{s+b}` (`s = p^k`, `1 ≤ b < p`,
     `b ≤ s`), `Λ^r(u^s) = exp(𝓔_r)` and `F_c(Λ^r V)` agrees with the `c`-th layer of `𝓔_r`.
     (Note: `n1-extend-r2.md` Prop 3.1 is already formalized as `layer_parity_criterion` in
     `OddPJordan/LayerFunctors.lean`.)
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier MvPolynomial
open scoped TensorProduct

section ExtContraction

variable {K M W : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]

/-- Cycle permutation on `Fin r` shifting `a, a+1, …, a+m-1` up by 1 and sending `a+m ↦ a`. -/
private def finShiftCycle {r : ℕ} (a : ℕ) : ∀ (m : ℕ), a + m < r → Equiv.Perm (Fin r)
  | 0, _ => 1
  | m + 1, hm =>
      Equiv.swap (⟨a, by omega⟩ : Fin r) (⟨a + m + 1, hm⟩ : Fin r) *
        finShiftCycle a m (by omega)

private lemma finShiftCycle_sign {r : ℕ} (a : ℕ) :
    ∀ (m : ℕ) (hm : a + m < r), (Equiv.Perm.sign (finShiftCycle a m hm) : ℤ) = (-1 : ℤ) ^ m
  | 0, _ => by simp [finShiftCycle]
  | m + 1, hm => by
      rw [finShiftCycle, map_mul, Units.val_mul, finShiftCycle_sign a m (by omega)]
      have hne : (⟨a, by omega⟩ : Fin r) ≠ ⟨a + m + 1, hm⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [Equiv.Perm.sign_swap hne]
      simp [pow_succ']

private lemma finShiftCycle_apply {r : ℕ} (a : ℕ) :
    ∀ (m : ℕ) (hm : a + m < r) (t : Fin r),
      (finShiftCycle a m hm t).1 =
        if t.1 < a then t.1
        else if t.1 < a + m then t.1 + 1
        else if t.1 = a + m then a
        else t.1
  | 0, _, t => by
      simp only [finShiftCycle, Equiv.Perm.coe_one, id_eq, Nat.add_zero]
      by_cases h1 : t.1 < a
      · simp [h1]
      · have h2 : ¬ t.1 < a := h1
        by_cases h3 : t.1 = a <;> simp [h1, h3]
  | m + 1, hm, t => by
      rw [finShiftCycle, Equiv.Perm.mul_apply]
      have hih := finShiftCycle_apply a m (by omega) t
      set y := finShiftCycle a m (by omega) t
      by_cases h1 : t.1 < a
      · have hy : y.1 = t.1 := by simpa [h1] using hih
        have hne1 : y ≠ ⟨a, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hne2 : y ≠ ⟨a + m + 1, hm⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [h1, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hy]
      · by_cases h2 : t.1 < a + m
        · have hy : y.1 = t.1 + 1 := by simpa [h1, h2] using hih
          have h2' : t.1 < a + (m + 1) := by omega
          have hne1 : y ≠ ⟨a, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne2 : y ≠ ⟨a + m + 1, hm⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [h1, h2', Equiv.swap_apply_of_ne_of_ne hne1 hne2, hy]
        · by_cases h3 : t.1 = a + m
          · have hy : y = ⟨a, by omega⟩ := Fin.ext (by simpa [h1, h2, h3] using hih)
            have h2' : t.1 < a + (m + 1) := by omega
            rw [hy, Equiv.swap_apply_left]
            simp only [h1, h2', ↓reduceIte]
            omega
          · by_cases h4 : t.1 = a + (m + 1)
            · have hy : y = ⟨a + m + 1, hm⟩ := Fin.ext (by
                change (finShiftCycle a m (by omega) t).1 = a + m + 1
                rw [hih]; simp only [h1, h2, h3, ↓reduceIte]; omega)
              have h2' : ¬ t.1 < a + (m + 1) := by omega
              rw [hy, Equiv.swap_apply_right]
              simp [h4]
            · have hy : y.1 = t.1 := by simpa [h1, h2, h3] using hih
              have h2' : ¬ t.1 < a + (m + 1) := by omega
              have hne1 : y ≠ ⟨a, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; simp at this; omega
              have hne2 : y ≠ ⟨a + m + 1, hm⟩ := fun h ↦ by
                have := congrArg Fin.val h; simp at this; omega
              simp [h1, h2', h4, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hy]

/-- Universal alternating contraction `Λ^(r + 1) M → Λ^r M ⊗ W` induced by a linear map
`B : M →ₗ[K] W`, sending `v_0 ∧ ⋯ ∧ v_r ↦ ∑ i, (-1)^i • (v_0 ∧ ⋯ v̂_i ⋯ ∧ v_r) ⊗ B (v_i)`. -/
noncomputable def extContractTensor (B : M →ₗ[K] W) (r : ℕ) :
    (⋀[K]^(r + 1) M) →ₗ[K] ((⋀[K]^r M) ⊗[K] W) :=
  let ml : MultilinearMap K (fun _ : Fin (r + 1) ↦ M) ((⋀[K]^r M) ⊗[K] W) :=
    { toFun := fun v ↦ ∑ i : Fin (r + 1),
        ((-1 : K) ^ i.1) • (exteriorPower.ιMulti K r (v ∘ i.succAbove) ⊗ₜ[K] B (v i))
      map_update_add' := fun v k x y ↦ by
        classical
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          have hcomp : Function.update v i (x + y) ∘ i.succAbove = v ∘ i.succAbove := by
            funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
          have hcomp1 : Function.update v i x ∘ i.succAbove = v ∘ i.succAbove := by
            funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
          have hcomp2 : Function.update v i y ∘ i.succAbove = v ∘ i.succAbove := by
            funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
          rw [hcomp, hcomp1, hcomp2, Function.update_self, Function.update_self,
            Function.update_self, map_add, TensorProduct.tmul_add, smul_add]
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
          have hupd : ∀ z : M, Function.update v k z ∘ i.succAbove =
              Function.update (v ∘ i.succAbove) j z := fun z ↦ by
            funext t
            by_cases htj : t = j
            · subst htj; simp [hj]
            · have hne : i.succAbove t ≠ k := by
                rw [← hj]; exact fun h ↦ htj (Fin.succAbove_right_injective h)
              simp [Function.update_of_ne hne, Function.update_of_ne htj]
          rw [hupd (x + y), hupd x, hupd y, Function.update_of_ne hik, Function.update_of_ne hik,
            Function.update_of_ne hik, (exteriorPower.ιMulti K r).map_update_add,
            TensorProduct.add_tmul, smul_add]
      map_update_smul' := fun v k c x ↦ by
        classical
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          have hcomp : Function.update v i (c • x) ∘ i.succAbove = v ∘ i.succAbove := by
            funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
          have hcomp1 : Function.update v i x ∘ i.succAbove = v ∘ i.succAbove := by
            funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
          rw [hcomp, hcomp1, Function.update_self, Function.update_self, map_smul,
            TensorProduct.tmul_smul, smul_comm]
        · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
          have hupd : ∀ z : M, Function.update v k z ∘ i.succAbove =
              Function.update (v ∘ i.succAbove) j z := fun z ↦ by
            funext t
            by_cases htj : t = j
            · subst htj; simp [hj]
            · have hne : i.succAbove t ≠ k := by
                rw [← hj]; exact fun h ↦ htj (Fin.succAbove_right_injective h)
              simp [Function.update_of_ne hne, Function.update_of_ne htj]
          rw [hupd (c • x), hupd x, Function.update_of_ne hik, Function.update_of_ne hik,
            (exteriorPower.ιMulti K r).map_update_smul, ← TensorProduct.smul_tmul', smul_smul,
            smul_smul, mul_comm] }
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.mk ml fun v i j hv hij ↦ by
      classical
      have hother : ∀ k : Fin (r + 1), k ≠ i → k ≠ j →
          exteriorPower.ιMulti K r (v ∘ k.succAbove) = 0 := by
        intro k hki hkj
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hki.symm
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hkj.symm
        have hab : a ≠ b := fun h ↦ hij (by rw [← ha, ← hb, h])
        exact (exteriorPower.ιMulti K r).map_eq_zero_of_eq (v ∘ k.succAbove)
          (by simpa [ha, hb] using hv) hab
      have hpair : ∀ (a b : Fin (r + 1)), a < b → v a = v b →
          ((-1 : K) ^ a.1) • (exteriorPower.ιMulti K r (v ∘ a.succAbove) ⊗ₜ[K] B (v a)) +
          ((-1 : K) ^ b.1) • (exteriorPower.ιMulti K r (v ∘ b.succAbove) ⊗ₜ[K] B (v b)) = 0 := by
        intro a b hab hvab
        have hab_lt : a.1 < b.1 := hab
        have hbm : a.1 + (b.1 - a.1 - 1) < r := by omega
        let σ : Equiv.Perm (Fin r) := finShiftCycle a.1 (b.1 - a.1 - 1) hbm
        have hcomp : (v ∘ b.succAbove) ∘ σ = v ∘ a.succAbove := by
          funext t
          simp only [Function.comp_apply]
          have hσ := finShiftCycle_apply a.1 (b.1 - a.1 - 1) hbm t
          have hba_eq : a.1 + (b.1 - a.1 - 1) = b.1 - 1 := by omega
          rw [hba_eq] at hσ
          by_cases h1 : t.1 < a.1
          · have hst : σ t = t := Fin.ext (by simpa [h1] using hσ)
            have ha_lt : t.castSucc < a := h1
            have hb_lt : t.castSucc < b := lt_trans ha_lt hab
            rw [hst, Fin.succAbove_of_castSucc_lt _ _ hb_lt, Fin.succAbove_of_castSucc_lt _ _ ha_lt]
          · by_cases h2 : t.1 < b.1 - 1
            · have hst : (σ t).1 = t.1 + 1 := by simpa [h1, h2] using hσ
              have ha_ge : a ≤ t.castSucc := Nat.le_of_not_lt h1
              have hb_lt : (σ t).castSucc < b := by change (σ t).1 < b.1; omega
              rw [Fin.succAbove_of_castSucc_lt _ _ hb_lt, Fin.succAbove_of_le_castSucc _ _ ha_ge]
              congr 1; exact Fin.ext hst
            · by_cases h3 : t.1 = b.1 - 1
              · have hba_not : ¬ b.1 - 1 < a.1 := by omega
                have hst : (σ t).1 = a.1 := by simpa [h1, h2, h3, hba_not] using hσ
                have ha_ge : a ≤ t.castSucc := Nat.le_of_not_lt h1
                have hb_lt : (σ t).castSucc < b := by change (σ t).1 < b.1; omega
                rw [Fin.succAbove_of_castSucc_lt _ _ hb_lt, Fin.succAbove_of_le_castSucc _ _ ha_ge]
                have h1eq : (σ t).castSucc = a := Fin.ext hst
                have h2eq : t.succ = b := Fin.ext (by change t.1 + 1 = b.1; omega)
                rw [h1eq, h2eq, hvab]
              · have hst : σ t = t := Fin.ext (by simpa [h1, h2, h3] using hσ)
                have ha_ge : a ≤ t.castSucc := Nat.le_of_not_lt h1
                have hb_ge : b ≤ t.castSucc := by change b.1 ≤ t.1; omega
                rw [hst, Fin.succAbove_of_le_castSucc _ _ hb_ge,
                  Fin.succAbove_of_le_castSucc _ _ ha_ge]
        have hperm := (exteriorPower.ιMulti K r).map_perm (v ∘ b.succAbove) σ
        rw [hcomp] at hperm
        have hι : exteriorPower.ιMulti K r (v ∘ a.succAbove) =
            ((-1 : K) ^ (b.1 - a.1 - 1)) • exteriorPower.ιMulti K r (v ∘ b.succAbove) := by
          rw [hperm, Units.smul_def, finShiftCycle_sign a.1 (b.1 - a.1 - 1) hbm,
            ← Int.cast_smul_eq_zsmul K]
          simp
        rw [hι, hvab, ← TensorProduct.smul_tmul', smul_smul, ← pow_add]
        have hexp : a.1 + (b.1 - a.1 - 1) + 1 = b.1 := by omega
        have hneg_aux : ∀ m : ℕ, (-1 : K) ^ m + (-1 : K) ^ (m + 1) = 0 := fun m ↦ by
          rw [pow_succ]; ring
        have hneg : (-1 : K) ^ (a.1 + (b.1 - a.1 - 1)) + (-1 : K) ^ b.1 = 0 := by
          have := hneg_aux (a.1 + (b.1 - a.1 - 1))
          rwa [hexp] at this
        rw [← add_smul, hneg, zero_smul]
      change ∑ k : Fin (r + 1),
        ((-1 : K) ^ k.1) • (exteriorPower.ιMulti K r (v ∘ k.succAbove) ⊗ₜ[K] B (v k)) = 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          ((-1 : K) ^ k.1) • (exteriorPower.ιMulti K r (v ∘ k.succAbove) ⊗ₜ[K] B (v k)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [hother k hki hkj, TensorProduct.zero_tmul, smul_zero]
      rw [hrest, add_zero]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpair i j hlt hv
      · rw [add_comm]
        exact hpair j i hgt hv.symm)

@[simp]
lemma extContractTensor_ιMulti (B : M →ₗ[K] W) (r : ℕ) (v : Fin (r + 1) → M) :
    extContractTensor B r (exteriorPower.ιMulti K (r + 1) v) =
      ∑ i : Fin (r + 1),
        ((-1 : K) ^ i.1) • (exteriorPower.ιMulti K r (v ∘ i.succAbove) ⊗ₜ[K] B (v i)) := by
  simp [extContractTensor]

/-- Interior product `ι_φ : Λ^(r + 1) M → Λ^r M` induced by a linear functional `φ : M →ₗ[K] K`. -/
noncomputable def extContract (φ : M →ₗ[K] K) (r : ℕ) :
    (⋀[K]^(r + 1) M) →ₗ[K] (⋀[K]^r M) :=
  (TensorProduct.rid K (⋀[K]^r M)).toLinearMap.comp (extContractTensor φ r)

@[simp]
lemma extContract_ιMulti (φ : M →ₗ[K] K) (r : ℕ) (v : Fin (r + 1) → M) :
    extContract φ r (exteriorPower.ιMulti K (r + 1) v) =
      ∑ i : Fin (r + 1),
        ((-1 : K) ^ i.1 * φ (v i)) • exteriorPower.ιMulti K r (v ∘ i.succAbove) := by
  simp only [extContract, LinearMap.comp_apply, LinearEquiv.coe_coe, extContractTensor_ιMulti,
    map_sum, map_smul, TensorProduct.rid_tmul, smul_smul]

lemma derivationExt_add (r : ℕ) (A B : Module.End K M) :
    derivationExt r (A + B) = derivationExt r A + derivationExt r B := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, derivationExt_ιMulti,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(exteriorPower.ιMulti K r).map_update_add]

lemma derivationExt_smul (r : ℕ) (c : K) (A : Module.End K M) :
    derivationExt r (c • A) = c • derivationExt r A := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, derivationExt_ιMulti,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(exteriorPower.ιMulti K r).map_update_smul]

lemma derivationExt_sub (r : ℕ) (A B : Module.End K M) :
    derivationExt r (A - B) = derivationExt r A - derivationExt r B := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul K B, derivationExt_add, derivationExt_smul,
    neg_one_smul]

/-- `derivationExt r` is a Lie algebra homomorphism `End_K(M) → End_K(⋀^r M)`. -/
lemma derivationExt_bracket (r : ℕ) (A B : Module.End K M) :
    derivationExt r A * derivationExt r B - derivationExt r B * derivationExt r A =
      derivationExt r (A * B - B * A) := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, Module.End.mul_apply,
    derivationExt_ιMulti, map_sum]
  have hcomp : ∀ (P Q : Module.End K M),
      ∑ i : Fin r, ∑ j : Fin r,
        exteriorPower.ιMulti K r (Function.update (Function.update v i (Q (v i))) j
          (P (Function.update v i (Q (v i)) j))) =
      (∑ i : Fin r, exteriorPower.ιMulti K r (Function.update v i (P (Q (v i))))) +
      ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
        exteriorPower.ιMulti K r (Function.update (Function.update v i (Q (v i))) j (P (v j))) := by
    intro P Q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · congr 1; simp
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hji]
  rw [hcomp A B, hcomp B A]
  have hcross : ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
        exteriorPower.ιMulti K r (Function.update (Function.update v i (B (v i))) j (A (v j))) =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
        exteriorPower.ιMulti K r (Function.update (Function.update v i (A (v i))) j (B (v j))) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_sigma] at hp ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hp.2).symm,
        Finset.mem_univ _⟩⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      have h1 : j₁ = j₂ := congrArg Sigma.fst h
      have h2 : i₁ = i₂ := by simpa [h1] using congrArg Sigma.snd h
      subst h1; subst h2; rfl
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_sigma] at hp
      exact ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hp.2).symm, Finset.mem_univ _⟩⟩, rfl⟩
    · rintro ⟨i, j⟩ hp
      have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_sigma.mp hp).2
      congr 1
      exact Function.update_comm hji.symm (B (v i)) (A (v j)) v
  rw [hcross, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (exteriorPower.ιMulti K r).map_update_sub]

/-- Helper: `derivationExt r E` commutes with `extMap r u` whenever `Commute E u`. -/
lemma commute_derivationExt_extMap {V : Type*} [AddCommGroup V] [Module K V]
    (r : ℕ) {E u : Module.End K V} (hcomm : Commute E u) :
    Commute (derivationExt r E) (extMap r u) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change derivationExt r E (extMap r u (exteriorPower.ιMulti K r v)) =
    extMap r u (derivationExt r E (exteriorPower.ιMulti K r v))
  rw [extMap, exteriorPower.map_apply_ιMulti, derivationExt_ιMulti, derivationExt_ιMulti, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Function.comp_apply]
    exact LinearMap.congr_fun hcomm (v j)
  · simp [Function.update_of_ne hji]

/-- Helper: if `E ^ 2 = 0`, `(derivationExt r E) ^ j` on `ιMulti r v` equals `j!` times the sum
over `j`-element subsets `S ⊆ Fin r` applying `E` on `S`. -/
private lemma derivationExt_pow_of_sq_zero {V : Type*} [AddCommGroup V] [Module K V]
    (r : ℕ) {E : Module.End K V} (hE2 : E ^ 2 = 0) :
    ∀ (j : ℕ) (v : Fin r → V),
      ((derivationExt r E) ^ j) (exteriorPower.ιMulti K r v) =
        (j.factorial : K) • ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) := by
  classical
  intro j
  induction j with
  | zero =>
    intro v
    simp [Finset.powersetCard_zero]
  | succ j ih =>
    intro v
    rw [pow_succ', Module.End.mul_apply, ih v, map_smul, map_sum]
    have hE0 : ∀ x : V, E (E x) = 0 := fun x ↦ by
      have := LinearMap.congr_fun hE2 x
      simpa [sq, Module.End.mul_apply] using this
    have hstep : ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
        derivationExt r E (exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i)) =
        ((j + 1 : ℕ) : K) • ∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard (j + 1),
          exteriorPower.ιMulti K r (fun i ↦ if i ∈ T then E (v i) else v i) := by
      have hterm : ∀ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          derivationExt r E (exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k ∉ S),
            exteriorPower.ιMulti K r (fun i ↦ if i ∈ insert k S then E (v i) else v i) := by
        intro S _
        rw [derivationExt_ιMulti, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ S)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬ k ∉ S),
            exteriorPower.ιMulti K r (Function.update (fun i ↦ if i ∈ S then E (v i) else v i) k
              (E (if k ∈ S then E (v k) else v k))) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkS : k ∈ S := by simpa using (Finset.mem_filter.mp hk).2
          have hkv : Function.update (fun i ↦ if i ∈ S then E (v i) else v i) k
              (E (if k ∈ S then E (v k) else v k)) k = 0 := by
            simp only [Function.update_self, hkS, ↓reduceIte, hE0]
          exact (exteriorPower.ιMulti K r).map_coord_zero k hkv
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkS : k ∉ S := (Finset.mem_filter.mp hk).2
        congr 1; funext i
        by_cases hik : i = k
        · subst hik; simp [hkS]
        · simp [hik]
      rw [Finset.sum_congr rfl hterm]
      have hfib : ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
          ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k ∉ S),
            exteriorPower.ιMulti K r (fun i ↦ if i ∈ insert k S then E (v i) else v i) =
          ∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard (j + 1),
            ∑ _k ∈ T, exteriorPower.ιMulti K r (fun i ↦ if i ∈ T then E (v i) else v i) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨S, k⟩ hp
          rw [Finset.mem_sigma] at hp ⊢
          have hS : S.card = j := (Finset.mem_powersetCard.mp hp.1).2
          have hk : k ∉ S := (Finset.mem_filter.mp hp.2).2
          refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.mem_insert_self k S⟩
          rw [Finset.card_insert_of_notMem hk, hS]
        · rintro ⟨S₁, k₁⟩ hp₁ ⟨S₂, k₂⟩ hp₂ heq
          have hk1 : k₁ ∉ S₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
          have hk2 : k₂ ∉ S₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
          have h2 : k₁ = k₂ := by
            have := congrArg Sigma.snd heq; simpa using this
          subst h2
          have h1 : insert k₁ S₁ = insert k₁ S₂ := by
            have := congrArg Sigma.fst heq; simpa using this
          have hS : S₁ = S₂ := by
            have := congrArg (fun s ↦ s.erase k₁) h1
            simpa [Finset.erase_insert hk1, Finset.erase_insert hk2] using this
          subst hS; rfl
        · rintro ⟨T, k⟩ hT
          rw [Finset.mem_sigma] at hT
          have hTc : T.card = j + 1 := (Finset.mem_powersetCard.mp hT.1).2
          have hkT : k ∈ T := hT.2
          refine ⟨⟨T.erase k, k⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma]
            refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase k T⟩⟩
            rw [Finset.card_erase_of_mem hkT, hTc]; omega
          · ext1
            · exact Finset.insert_erase hkT
            · simp
        · rintro ⟨S, k⟩ _; rfl
      rw [hfib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTc : T.card = j + 1 := (Finset.mem_powersetCard.mp hT).2
      rw [Finset.sum_const, hTc]
      exact (Nat.cast_smul_eq_nsmul K (j + 1) _).symm
    rw [hstep, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- Helper: transport `exteriorPower.ιMulti` along a degree equality `a = b`. -/
private lemma exteriorPower_ofEq_ιMulti {V : Type*} [AddCommGroup V] [Module K V]
    {a b : ℕ} (h : a = b) (w : Fin a → V) :
    LinearEquiv.ofEq (⋀[K]^a V) (⋀[K]^b V) (congrArg (fun m ↦ ⋀[K]^m V) h)
      (exteriorPower.ιMulti K a w) =
      exteriorPower.ιMulti K b (w ∘ Fin.cast h.symm) := by
  subst h; rfl

end ExtContraction

section ElementaryMoves

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **Moves-check Lemma 1.1(a)** (`results/half-spin-oddp-moves-check.md` §1.1, `d2c434d`):
for every prime `p`, finite-dimensional `M`, and unipotent operator `u : End_K(M)`,
`sdim p u = r_0 + 4 ∑_{k=1}^{dim M} (-1)^k k r_k` in `ZMod p`, where `r_k = rankSeq u k`. -/
theorem sdim_eq_rankSeq_sum [FiniteDimensional K M] (p : ℕ) {u : Module.End K M}
    (hu : IsUnipotent u) :
    sdim p u =
      (rankSeq u 0 : ZMod p) +
        4 * ∑ k ∈ Finset.Icc 1 (finrank K M),
          ((-1 : ZMod p) ^ k * (k : ZMod p)) * (rankSeq u k : ZMod p) := by
  let n := finrank K M
  have hzero : ∀ k, n ≤ k → rankSeq u k = 0 := fun k hk ↦ by
    have hpow : (u - 1) ^ n = 0 := sub_one_pow_finrank_of_isUnipotent hu
    have hkpow : (u - 1) ^ k = 0 := by
      have hsplit : k = (k - n) + n := (Nat.sub_add_cancel hk).symm
      rw [hsplit, pow_add, hpow, mul_zero]
    simp [rankSeq, hkpow]
  have hbc_int : ∀ c ∈ Finset.Icc 1 n,
      (blockCount u c : ℤ) =
        (rankSeq u (c - 1) : ℤ) - 2 * (rankSeq u c : ℤ) + (rankSeq u (c + 1) : ℤ) := by
    intro c hc
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hanti : rankSeq u c ≤ rankSeq u (c - 1) :=
      rankSeq_antitone u (Nat.sub_le c 1)
    have hanti2 : rankSeq u (c + 1) ≤ rankSeq u c :=
      rankSeq_antitone u (Nat.le_succ c)
    have hconv : rankSeq u c - rankSeq u (c + 1) ≤ rankSeq u (c - 1) - rankSeq u c := by
      have h2 := rankSeq_convex u hc1
      omega
    have hdef : blockCount u c =
        (rankSeq u (c - 1) - rankSeq u c) - (rankSeq u c - rankSeq u (c + 1)) := by
      cases c with
      | zero => omega
      | succ c' => simp [blockCount]
    rw [hdef]
    omega
  have hint : ∑ c ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) * (blockCount u c : ℤ) =
      (rankSeq u 0 : ℤ) +
        4 * ∑ k ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ k * (k : ℤ)) * (rankSeq u k : ℤ) := by
    have hstep : ∀ m : ℕ,
        ∑ c ∈ Finset.Icc 1 m, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) *
            ((rankSeq u (c - 1) : ℤ) - 2 * (rankSeq u c : ℤ) + (rankSeq u (c + 1) : ℤ)) =
        (rankSeq u 0 : ℤ) +
          4 * (∑ k ∈ Finset.Icc 1 m, ((-1 : ℤ) ^ k * (k : ℤ)) * (rankSeq u k : ℤ)) -
          ((-1 : ℤ) ^ m * ((m + 1 : ℕ) : ℤ)) * (rankSeq u m : ℤ) +
          ((-1 : ℤ) ^ (m + 1) * (m : ℤ)) * (rankSeq u (m + 1) : ℤ) := by
      intro m
      induction m with
      | zero =>
        simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]
        simp only [Nat.add_sub_cancel]
        push_cast
        have hp1 : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
        have hp2 : (-1 : ℤ) ^ (m + 1 + 1) = (-1 : ℤ) ^ m := by rw [pow_succ, hp1]; ring
        rw [hp2, hp1]
        ring
    have hm := hstep n
    have hsum_eq : ∑ c ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) * (blockCount u c : ℤ) =
        ∑ c ∈ Finset.Icc 1 n, ((-1 : ℤ) ^ (c + 1) * (c : ℤ)) *
          ((rankSeq u (c - 1) : ℤ) - 2 * (rankSeq u c : ℤ) + (rankSeq u (c + 1) : ℤ)) :=
      Finset.sum_congr rfl fun c hc ↦ by rw [hbc_int c hc]
    rw [hsum_eq, hm, hzero n (le_refl n), hzero (n + 1) (Nat.le_succ n)]
    simp
  have hcast := congrArg (Int.cast (R := ZMod p)) hint
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_add, Int.cast_ofNat] at hcast
  rw [sdim]
  change ∑ c ∈ Finset.Icc 1 n, (blockCount u c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * c) = _
  have hrange_eq : ∑ c ∈ Finset.Icc 1 n, (blockCount u c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * c) =
      ∑ c ∈ Finset.Icc 1 n, ((-1 : ZMod p) ^ (c + 1) * c) * (blockCount u c : ZMod p) :=
    Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [hrange_eq, hcast]

/-- The change in `sdim` (in `ZMod p`) produced by an elementary degeneration move
`J_a ⊕ J_e → J_{a+1} ⊕ J_{e-1}` (`1 ≤ e ≤ a`). -/
def moveSdimChange (p a e : ℕ) : ZMod p :=
  sdimNat p (a + 1) + sdimNat p (e - 1) - sdimNat p a - sdimNat p e

/-- **Moves-check Lemma 1.1(b)** (`results/half-spin-oddp-moves-check.md` §1.1, `d2c434d`):
for `1 ≤ e ≤ a` and `L = a - e + 1`:
1. `moveSdimChange p a e = 4 * ∑ k ∈ Finset.Icc e a, (-1)^k * k` in `ZMod p`.
2. If `Odd (a - e + 1)`, `moveSdimChange p a e = 2 * (-1)^e * (a + e)`, so for odd prime `p`,
   the move is neutral iff `p ∣ a + e`.
3. If `Even (a - e + 1)`, `moveSdimChange p a e = 2 * (-1)^a * (a - e + 1)`, so for odd prime `p`,
   the move is neutral iff `p ∣ a - e + 1`. -/
theorem elementary_move_sdim_change (p : ℕ) {a e : ℕ} (he : 1 ≤ e) (hea : e ≤ a) :
    moveSdimChange p a e =
      4 * ∑ k ∈ Finset.Icc e a, ((-1 : ZMod p) ^ k * (k : ZMod p)) ∧
    (Odd (a - e + 1) →
      moveSdimChange p a e = 2 * (-1 : ZMod p) ^ e * ((a + e : ℕ) : ZMod p) ∧
      (p.Prime → Odd p → (moveSdimChange p a e = 0 ↔ p ∣ a + e))) ∧
    (Even (a - e + 1) →
      moveSdimChange p a e = 2 * (-1 : ZMod p) ^ a * ((a - e + 1 : ℕ) : ZMod p) ∧
      (p.Prime → Odd p → (moveSdimChange p a e = 0 ↔ p ∣ a - e + 1))) := by
  have hsum_int : ∀ t : ℕ,
      4 * ∑ k ∈ Finset.Icc e (e + t), ((-1 : ℤ) ^ k * (k : ℤ)) =
        (-1 : ℤ) ^ (e + t + 2) * ((e + t + 1 : ℕ) : ℤ) +
        (-1 : ℤ) ^ e * ((e - 1 : ℕ) : ℤ) -
        (-1 : ℤ) ^ (e + t + 1) * ((e + t : ℕ) : ℤ) -
        (-1 : ℤ) ^ (e + 1) * (e : ℤ) := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      cases e with
      | zero => omega
      | succ e' =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    | succ t ih =>
      have hIcc : Finset.Icc e (e + (t + 1)) = insert (e + (t + 1)) (Finset.Icc e (e + t)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : e + (t + 1) ∉ Finset.Icc e (e + t) := by simp
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
      push_cast
      ring
  have hpart1 : moveSdimChange p a e =
      4 * ∑ k ∈ Finset.Icc e a, ((-1 : ZMod p) ^ k * (k : ZMod p)) := by
    have hcast := congrArg (Int.cast (R := ZMod p)) (hsum_int (a - e))
    have hae : e + (a - e) = a := Nat.add_sub_of_le hea
    have he1 : e - 1 + 1 = e := Nat.sub_add_cancel he
    rw [hae] at hcast
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, Int.cast_add, Int.cast_sub] at hcast
    rw [moveSdimChange, sdimNat, sdimNat, sdimNat, sdimNat, he1]
    exact hcast.symm
  have hclosed_odd : ∀ m : ℕ,
      4 * ∑ k ∈ Finset.Icc e (e + 2 * m), ((-1 : ℤ) ^ k * (k : ℤ)) =
        2 * (-1 : ℤ) ^ e * ((e + 2 * m + e : ℕ) : ℤ) := by
    intro m
    rw [hsum_int (2 * m)]
    cases e with
    | zero => omega
    | succ e' =>
      simp only [Nat.add_sub_cancel]
      have hp2 : (-1 : ℤ) ^ (e' + 1 + 2 * m + 1) = -((-1 : ℤ) ^ (e' + 1)) := by
        rw [show e' + 1 + 2 * m + 1 = (e' + 1) + 2 * m + 1 by omega, pow_succ, pow_add, pow_mul]
        norm_num
      have hpe : (-1 : ℤ) ^ (e' + 1 + 2 * m + 2) = (-1 : ℤ) ^ (e' + 1) := by
        rw [show e' + 1 + 2 * m + 2 = (e' + 1) + 2 * (m + 1) by omega, pow_add, pow_mul]
        norm_num
      rw [hpe, hp2]
      push_cast
      ring
  have hclosed_even : ∀ m : ℕ,
      4 * ∑ k ∈ Finset.Icc e (e + (2 * m + 1)), ((-1 : ℤ) ^ k * (k : ℤ)) =
        2 * (-1 : ℤ) ^ (e + (2 * m + 1)) * ((2 * m + 2 : ℕ) : ℤ) := by
    intro m
    rw [hsum_int (2 * m + 1)]
    cases e with
    | zero => omega
    | succ e' =>
      simp only [Nat.add_sub_cancel]
      have hpe1 : (-1 : ℤ) ^ (e' + 1 + (2 * m + 1) + 2) = -((-1 : ℤ) ^ (e' + 1)) := by
        rw [show e' + 1 + (2 * m + 1) + 2 = (e' + 1) + 2 * (m + 1) + 1 by omega, pow_succ,
          pow_add, pow_mul]
        norm_num
      have hpe2 : (-1 : ℤ) ^ (e' + 1 + (2 * m + 1) + 1) = (-1 : ℤ) ^ (e' + 1) := by
        rw [show e' + 1 + (2 * m + 1) + 1 = (e' + 1) + 2 * (m + 1) by omega, pow_add, pow_mul]
        norm_num
      have hpe3 : (-1 : ℤ) ^ (e' + 1 + (2 * m + 1)) = -((-1 : ℤ) ^ (e' + 1)) := by
        rw [show e' + 1 + (2 * m + 1) = (e' + 1) + 2 * m + 1 by omega, pow_succ, pow_add, pow_mul]
        norm_num
      rw [hpe1, hpe2, hpe3]
      push_cast
      ring
  have hunit_two : ∀ (hp : p.Prime), Odd p → IsUnit (2 : ZMod p) := by
    intro hp hp_odd
    have : Fact p.Prime := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      obtain ⟨t, ht⟩ := hp_odd
      have hge2 := hp.two_le
      omega
    exact isUnit_iff_ne_zero.mpr h2ne
  refine ⟨hpart1, fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hodd
    have ha_eq : a = e + 2 * m := by omega
    have hform : moveSdimChange p a e = 2 * (-1 : ZMod p) ^ e * ((a + e : ℕ) : ZMod p) := by
      have hcast := congrArg (Int.cast (R := ZMod p)) (hclosed_odd m)
      rw [← ha_eq] at hcast
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast] at hcast
      rw [hpart1, hcast]
    refine ⟨hform, fun hp hp_odd ↦ ?_⟩
    rw [hform]
    have : Fact p.Prime := ⟨hp⟩
    have hu : IsUnit (2 * (-1 : ZMod p) ^ e) :=
      (hunit_two hp hp_odd).mul (isUnit_one.neg.pow e)
    constructor
    · intro h0
      have hnat : ((a + e : ℕ) : ZMod p) = 0 := hu.mul_right_eq_zero.mp h0
      exact (ZMod.natCast_eq_zero_iff (a + e) p).mp hnat
    · intro hdvd
      rw [(ZMod.natCast_eq_zero_iff (a + e) p).mpr hdvd, mul_zero]
  · obtain ⟨m, hm⟩ := heven
    have hm1 : 1 ≤ m := by omega
    have ha_eq : a = e + (2 * (m - 1) + 1) := by omega
    have hL_eq : a - e + 1 = 2 * (m - 1) + 2 := by omega
    have hform : moveSdimChange p a e = 2 * (-1 : ZMod p) ^ a * ((a - e + 1 : ℕ) : ZMod p) := by
      have hcast := congrArg (Int.cast (R := ZMod p)) (hclosed_even (m - 1))
      rw [← ha_eq, ← hL_eq] at hcast
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast] at hcast
      rw [hpart1, hcast]
    refine ⟨hform, fun hp hp_odd ↦ ?_⟩
    rw [hform]
    have : Fact p.Prime := ⟨hp⟩
    have hu : IsUnit (2 * (-1 : ZMod p) ^ a) :=
      (hunit_two hp hp_odd).mul (isUnit_one.neg.pow a)
    constructor
    · intro h0
      have hnat : ((a - e + 1 : ℕ) : ZMod p) = 0 := hu.mul_right_eq_zero.mp h0
      exact (ZMod.natCast_eq_zero_iff (a - e + 1) p).mp hnat
    · intro hdvd
      rw [(ZMod.natCast_eq_zero_iff (a - e + 1) p).mpr hdvd, mul_zero]

/-- **Moves-check Lemma 1.2** (`results/half-spin-oddp-moves-check.md` §1.1, `d2c434d`):
over `C_p` (`p` odd prime), no elementary move `J_a ⊕ J_e → J_{a+1} ⊕ J_{e-1}` with
`1 ≤ e ≤ a ≤ p - 1` is neutral (`moveSdimChange p a e ≠ 0`). -/
theorem no_neutral_elementary_move_Cp (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    {a e : ℕ} (he : 1 ≤ e) (hea : e ≤ a) (hap : a ≤ p - 1) :
    moveSdimChange p a e ≠ 0 := by
  have h1 := elementary_move_sdim_change p he hea
  rcases Nat.even_or_odd (a - e + 1) with hev | hodd
  · intro h0
    have hdvd : p ∣ a - e + 1 := ((h1.2.2 hev).2 hp hp_odd).mp h0
    have hle : p ≤ a - e + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  · intro h0
    have hdvd : p ∣ a + e := ((h1.2.1 hodd).2 hp hp_odd).mp h0
    obtain ⟨k, hk⟩ := hdvd
    have hk_eq : k = 1 := by
      have hge1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; omega
      have hlt2 : k < 2 := by
        by_contra hge2
        have : 2 * p ≤ p * k := by nlinarith
        omega
      omega
    subst hk_eq
    have hae_eq : a + e = p := by omega
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨t, ht⟩ := hp_odd
    omega

end ElementaryMoves

section DegreePStrandCartier

variable (K : Type*) [Field K]

/-- Homogeneous polynomials of degree `n` in `d` variables, modeling `S^n(K^d)`. -/
abbrev PolyDeg (d n : ℕ) : Type _ :=
  MvPolynomial.homogeneousSubmodule (Fin d) K n

/-- Explicit coordinate linear equivalence
`PolyDeg K d n ≃ₗ[K] ({α : Fin d → Fin (n + 1) // ∑ i, (α i).1 = n} → K)`. -/
noncomputable def polyDegEquivFun (d n : ℕ) :
    PolyDeg K d n ≃ₗ[K] ({α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n} → K) :=
  LinearEquiv.ofLinearMap
    { toFun := fun f α ↦ f.1.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1)
      map_add' := fun f g ↦ by ext α; simp [AddMonoidAlgebra.coeff_add]
      map_smul' := fun r f ↦ by ext α; exact MvPolynomial.coeff_smul _ r f.1 }
    { toFun := fun v ↦
        ⟨∑ α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n},
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) (v α),
          MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦
            MvPolynomial.isHomogeneous_monomial (R := K) _ (by
              rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
                (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
              simpa using α.2)⟩
      map_add' := fun v w ↦ Subtype.ext <| by
        simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul] }
    (by
      apply LinearMap.ext; intro v; ext β
      change (∑ α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n},
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) (v α)).coeff
        (Finsupp.equivFunOnFinite.symm fun i ↦ (β.1 i).1) = v β
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β]
      · simp
      · intro α _ hne
        rw [MvPolynomial.coeff_monomial]
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) ≠
            (Finsupp.equivFunOnFinite.symm fun i ↦ (β.1 i).1) := fun h ↦ by
          apply hne; apply Subtype.ext; funext i; apply Fin.ext
          have hi := congrArg (fun f : Fin d →₀ ℕ ↦ f i) h
          simpa using hi
        simp [hne']
      · intro h; exact (h (Finset.mem_univ β)).elim)
    (by
      apply LinearMap.ext; intro f; apply Subtype.ext
      apply MvPolynomial.ext; intro m
      change (∑ α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n},
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1)
            (f.1.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1))).coeff m = f.1.coeff m
      rw [MvPolynomial.coeff_sum]
      by_cases hsum : ∑ i : Fin d, m i = n
      · have hlt : ∀ i : Fin d, m i < n + 1 := fun i ↦ by
          have hle : m i ≤ ∑ j : Fin d, m j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        let β : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n} :=
          ⟨fun i ↦ ⟨m i, hlt i⟩, hsum⟩
        have hmβ : (Finsupp.equivFunOnFinite.symm fun i ↦ (β.1 i).1) = m := by ext i; rfl
        rw [Finset.sum_eq_single β]
        · rw [hmβ, MvPolynomial.coeff_monomial]; simp
        · intro α _ hne
          rw [MvPolynomial.coeff_monomial]
          have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) ≠ m := fun h ↦ by
            apply hne; apply Subtype.ext; funext i; apply Fin.ext
            have hi := congrArg (fun g : Fin d →₀ ℕ ↦ g i) h
            simpa [β] using hi
          simp [hne']
        · intro h; exact (h (Finset.mem_univ β)).elim
      · have hf0 : f.1.coeff m = 0 := by
          by_contra hne
          have hwt : Finsupp.weight 1 m = n := f.2 hne
          have heq : ∑ i : Fin d, m i = n := by
            rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
            simp
          exact hsum heq
        rw [hf0]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [MvPolynomial.coeff_monomial]
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) ≠ m := fun h ↦ by
          apply hsum
          rw [← h]
          simpa using α.2
        simp [hne'])

/-- `PolyDeg K d n` is finite-dimensional over `K`. -/
noncomputable instance instFiniteDimensionalPolyDeg (d n : ℕ) :
    FiniteDimensional K (PolyDeg K d n) :=
  Module.Finite.equiv (polyDegEquivFun K d n).symm

/-- Degree-`b` component `N_b = S^(p - b)(K^d) ⊗ Λ^b(K^d)` of the degree-`p` Koszul–de Rham
strand. -/
abbrev DegPStrand (p d b : ℕ) : Type _ :=
  PolyDeg K d (p - b) ⊗[K] (⋀[K]^b (Fin d → K))

/-- Helper linear equivalence `DegPStrand K p d b₁ ≃ₗ[K] DegPStrand K p d b₂` across `b₁ = b₂`. -/
noncomputable def degPStrandCongr {p d b₁ b₂ : ℕ} (h : b₁ = b₂) :
    DegPStrand K p d b₁ ≃ₗ[K] DegPStrand K p d b₂ := by
  subst h; exact LinearEquiv.refl K _

/-- Linear algebra endomorphism of `K[x_0, …, x_{d-1}]` induced by `u : End_K(K^d)`. -/
noncomputable def polyAct {d : ℕ} (u : Module.End K (Fin d → K)) :
    MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K :=
  MvPolynomial.aeval fun i : Fin d ↦
    ∑ j : Fin d, u (Pi.single i 1) j • MvPolynomial.X j

/-- Restriction of `polyAct K u` to homogeneous polynomials of degree `n`. -/
noncomputable def polyDegAct {d : ℕ} (u : Module.End K (Fin d → K)) (n : ℕ) :
    Module.End K (PolyDeg K d n) :=
  (polyAct K u).toLinearMap.restrict fun f hf ↦ by
    have hlin : ∀ i : Fin d,
        (∑ j : Fin d, u (Pi.single i 1) j •
          (MvPolynomial.X j : MvPolynomial (Fin d) K)).IsHomogeneous 1 := fun i ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
        rw [← MvPolynomial.C_mul']
        simpa using (MvPolynomial.isHomogeneous_C (Fin d) (u (Pi.single i 1) j)).mul
          (MvPolynomial.isHomogeneous_X K j)
    change (polyAct K u f).IsHomogeneous n
    rw [f.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hdeg : Finsupp.weight 1 m = n := hf (MvPolynomial.mem_support_iff.mp hm)
    have hmon : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.C (f.coeff m) * ∏ i : Fin d, MvPolynomial.X i ^ m i := by
      have hprod : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) K) ^ m i) =
          MvPolynomial.monomial m 1 := by
        have haux : ∀ s : Finset (Fin d),
            (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin d) K) ^ m i) =
              MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (m i)) 1 := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert i t hit ih =>
            rw [Finset.prod_insert hit, Finset.sum_insert hit, ih, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul]
        rw [haux Finset.univ]
        congr 1
        ext i; simp
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, map_mul, map_prod]
    have hC : polyAct K u (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) := by
      simp [polyAct, MvPolynomial.algebraMap_eq]
    rw [hC]
    have hsum_deg : ∑ i : Fin d, m i = n := by
      rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp
    have hprod_hom : (∏ x : Fin d, polyAct K u (MvPolynomial.X x ^ m x)).IsHomogeneous n := by
      rw [← hsum_deg]
      refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
      rw [map_pow]
      simpa [polyAct, one_mul] using (hlin i).pow (m i)
    simpa using (MvPolynomial.isHomogeneous_C (Fin d) (f.coeff m)).mul hprod_hom

/-- Action of `u : End_K(K^d)` on `N_b = S^(p - b)(K^d) ⊗ Λ^b(K^d)`. -/
noncomputable def strandAct {p d : ℕ} (u : Module.End K (Fin d → K)) (b : ℕ) :
    Module.End K (DegPStrand K p d b) :=
  TensorProduct.map (polyDegAct K u (p - b)) (extMap b u)

/-- Linear form embedding `K^d → PolyDeg K d 1` sending `v ↦ ∑ i, v i • X_i`. -/
noncomputable def linForm (d : ℕ) : (Fin d → K) →ₗ[K] PolyDeg K d 1 :=
  { toFun := fun v ↦
      ⟨∑ i : Fin d, v i • MvPolynomial.X i,
        MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
          rw [← MvPolynomial.C_mul']
          simpa using (MvPolynomial.isHomogeneous_C (Fin d) (v i)).mul
            (MvPolynomial.isHomogeneous_X K i)⟩
    map_add' := fun v w ↦ Subtype.ext <| by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
    map_smul' := fun r v ↦ Subtype.ext <| by
      change (∑ i : Fin d, (r * v i) • (MvPolynomial.X i : MvPolynomial (Fin d) K)) =
        r • ∑ i : Fin d, v i • MvPolynomial.X i
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul] }

/-- Multiplication map `PolyDeg K d m →ₗ PolyDeg K d n →ₗ PolyDeg K d (m + n)`. -/
noncomputable def polyDegMul (d m n : ℕ) :
    PolyDeg K d m →ₗ[K] PolyDeg K d n →ₗ[K] PolyDeg K d (m + n) :=
  LinearMap.mk₂ K
    (fun f g ↦ ⟨f.1 * g.1, f.2.mul g.2⟩)
    (fun f₁ f₂ g ↦ Subtype.ext (add_mul f₁.1 f₂.1 g.1))
    (fun c f g ↦ Subtype.ext (smul_mul_assoc c f.1 g.1))
    (fun f g₁ g₂ ↦ Subtype.ext (mul_add f.1 g₁.1 g₂.1))
    (fun c f g ↦ Subtype.ext (mul_smul_comm c f.1 g.1))

/-- Koszul differential `κ_b : N_b → N_{b - 1}` for `1 ≤ b ≤ p`. -/
noncomputable def strandKappa (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) :
    DegPStrand K p d b →ₗ[K] DegPStrand K p d (b - 1) :=
  let hdeg : (p - b) + 1 = p - (b - 1) := by omega
  let hbm : (b - 1) + 1 = b := Nat.sub_add_cancel hb
  let eExt : (⋀[K]^b (Fin d → K)) ≃ₗ[K] (⋀[K]^((b - 1) + 1) (Fin d → K)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k (Fin d → K)) hbm.symm)
  let ePoly : PolyDeg K d ((p - b) + 1) ≃ₗ[K] PolyDeg K d (p - (b - 1)) :=
    LinearEquiv.ofEq (MvPolynomial.homogeneousSubmodule (Fin d) K ((p - b) + 1))
      (MvPolynomial.homogeneousSubmodule (Fin d) K (p - (b - 1)))
      (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K) hdeg)
  TensorProduct.lift <|
    { toFun := fun f ↦
        ((TensorProduct.map ePoly.toLinearMap LinearMap.id).comp
          ((TensorProduct.comm K _ _).toLinearMap.comp
            (TensorProduct.map LinearMap.id (polyDegMul K d (p - b) 1 f)))).comp
          ((extContractTensor (linForm K d) (b - 1)).comp eExt.toLinearMap)
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro ω
        change ((TensorProduct.map ePoly.toLinearMap LinearMap.id)
          ((TensorProduct.comm K _ _)
            ((TensorProduct.map LinearMap.id (polyDegMul K d (p - b) 1 (f₁ + f₂))) _))) = _
        have hsum : polyDegMul K d (p - b) 1 (f₁ + f₂) =
            polyDegMul K d (p - b) 1 f₁ + polyDegMul K d (p - b) 1 f₂ := map_add _ f₁ f₂
        rw [hsum, TensorProduct.map_add_right, LinearMap.add_apply, map_add, map_add]
        rfl
      map_smul' := fun c f ↦ by
        apply LinearMap.ext; intro ω
        change ((TensorProduct.map ePoly.toLinearMap LinearMap.id)
          ((TensorProduct.comm K _ _)
            ((TensorProduct.map LinearMap.id (polyDegMul K d (p - b) 1 (c • f))) _))) = _
        have hsm : polyDegMul K d (p - b) 1 (c • f) = c • polyDegMul K d (p - b) 1 f :=
          map_smul _ c f
        rw [hsm, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, map_smul]
        rfl }

/-- Partial derivative `∂_j : PolyDeg K d (p - b) → PolyDeg K d (p - (b + 1))`. -/
noncomputable def strandPderiv (p d b : ℕ) (j : Fin d) :
    PolyDeg K d (p - b) →ₗ[K] PolyDeg K d (p - (b + 1)) :=
  ((MvPolynomial.pderiv j).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin d) K (p - b)).subtype).codRestrict
    (MvPolynomial.homogeneousSubmodule (Fin d) K (p - (b + 1))) fun f ↦ by
    have hf := f.2
    change (MvPolynomial.pderiv j f.1).IsHomogeneous (p - (b + 1))
    rw [f.1.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    rw [MvPolynomial.pderiv_monomial]
    by_cases hmj : m j = 0
    · simp [hmj, MvPolynomial.isHomogeneous_zero]
    · refine MvPolynomial.isHomogeneous_monomial (R := K) _ ?_
      have hwt : Finsupp.weight 1 m = p - b := hf (MvPolynomial.mem_support_iff.mp hm)
      have hsum : ∑ i : Fin d, m i = p - b := by
        rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      have hsub : ∑ i : Fin d, (m i - if j = i then 1 else 0) = (∑ i : Fin d, m i) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase (s := Finset.univ) (f := m) (Finset.mem_univ j)]
        simp only [↓reduceIte]
        have hrest : ∑ i ∈ Finset.univ.erase j, (m i - if j = i then 1 else 0) =
            ∑ i ∈ Finset.univ.erase j, m i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : j ≠ i := (Finset.ne_of_mem_erase hi).symm
            simp [hne]
        rw [hrest]; omega
      rw [hsub, hsum]; omega

/-- Left exterior multiplication `e_j ∧ · : Λ^b(K^d) → Λ^(b + 1)(K^d)`. -/
noncomputable def strandWedgeE (d b : ℕ) (j : Fin d) :
    (⋀[K]^b (Fin d → K)) →ₗ[K] (⋀[K]^(b + 1) (Fin d → K)) :=
  (LinearEquiv.ofEq _ _
    (congrArg (fun k ↦ ⋀[K]^k (Fin d → K)) (Nat.add_comm 1 b))).toLinearMap.comp
    ((exteriorPower.wedge K (Fin d → K) 1 b) (exteriorPower.ιMulti K 1 fun _ ↦ Pi.single j 1))

/-- de Rham differential `d_b : N_b → N_{b + 1}` for `b < p`, sending
`f ⊗ ω ↦ ∑ j, (∂_j f) ⊗ (e_j ∧ ω)`. -/
noncomputable def strandDiff (p d b : ℕ) (_hbp : b < p) :
    DegPStrand K p d b →ₗ[K] DegPStrand K p d (b + 1) :=
  ∑ j : Fin d, TensorProduct.map (strandPderiv K p d b j) (strandWedgeE K d b j)

/-- The composite `T_b = κ_{b+1} ∘ d_b` on `N_b` (for `b < p`). -/
noncomputable def strandT (p d b : ℕ) (hbp : b < p) :
    Module.End K (DegPStrand K p d b) :=
  (degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
    ((strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbp).comp
      (strandDiff K p d b hbp))

private lemma strandWedgeE_ιMulti (d b : ℕ) (j : Fin d) (v : Fin b → (Fin d → K)) :
    strandWedgeE K d b j (exteriorPower.ιMulti K b v) =
      exteriorPower.ιMulti K (b + 1) (Fin.cons (Pi.single j 1) v) := by
  simp only [strandWedgeE, LinearMap.comp_apply, LinearEquiv.coe_coe,
    exteriorPower.wedge_ιMulti]
  rw [exteriorPower_ofEq_ιMulti (Nat.add_comm 1 b)]
  congr 1; funext t
  refine Fin.cases ?_ ?_ t
  · simp [Fin.append, Fin.addCases]
  · intro i
    change Fin.append (fun _ : Fin 1 ↦ Pi.single j 1) v ⟨i.1 + 1, by omega⟩ = v i
    have hlt : ¬ (i.1 + 1 < 1) := by omega
    simp [Fin.append, Fin.addCases, hlt]

private lemma strandWedgeE_anticomm (d b : ℕ) (i j : Fin d) (ω : ⋀[K]^b (Fin d → K)) :
    strandWedgeE K d (b + 1) i (strandWedgeE K d b j ω) =
      -strandWedgeE K d (b + 1) j (strandWedgeE K d b i ω) := by
  have hlin : (strandWedgeE K d (b + 1) i).comp (strandWedgeE K d b j) =
      -((strandWedgeE K d (b + 1) j).comp (strandWedgeE K d b i)) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      strandWedgeE_ιMulti]
    let τ : Equiv.Perm (Fin (b + 2)) := Equiv.swap 0 1
    have hperm : Fin.cons (Pi.single i (1 : K)) (Fin.cons (Pi.single j 1) v) =
        (Fin.cons (Pi.single j 1) (Fin.cons (Pi.single i 1) v)) ∘ τ := by
      funext t
      refine Fin.cases (by simp [τ]) (fun s ↦ Fin.cases (by simp [τ]) (fun r ↦ ?_) s) t
      have h0 : r.succ.succ ≠ (0 : Fin (b + 2)) := Fin.succ_ne_zero _
      have h1 : r.succ.succ ≠ (1 : Fin (b + 2)) := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [τ, Equiv.swap_apply_of_ne_of_ne h0 h1]
    rw [hperm, (exteriorPower.ιMulti K (b + 2)).map_perm,
      Equiv.Perm.sign_swap (Fin.zero_ne_one (n := b))]
    simp
  exact LinearMap.congr_fun hlin ω

private lemma polyAct_linForm {d : ℕ} (u : Module.End K (Fin d → K)) (v : Fin d → K) :
    polyAct K u (linForm K d v).1 = (linForm K d (u v)).1 := by
  have hv : v = ∑ i : Fin d, v i • Pi.single i 1 := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have huv : u v = ∑ i : Fin d, v i • u (Pi.single i 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul u (v i) (Pi.single i 1)
  simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, polyAct,
    MvPolynomial.aeval_X, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [huv, Finset.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

private lemma pderiv_polyAct {d : ℕ} (u : Module.End K (Fin d → K)) (j : Fin d)
    (f : MvPolynomial (Fin d) K) :
    MvPolynomial.pderiv j (polyAct K u f) =
      ∑ k : Fin d, u (Pi.single k 1) j • polyAct K u (MvPolynomial.pderiv k f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hC : polyAct K u (MvPolynomial.C a) = MvPolynomial.C a := by
      simp [polyAct, MvPolynomial.algebraMap_eq]
    rw [hC, MvPolynomial.pderiv_C]
    simp only [MvPolynomial.pderiv_C, map_zero, smul_zero, Finset.sum_const_zero]
  | add f g ihf ihg =>
    rw [map_add, map_add, ihf, ihg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_add, map_add, smul_add]
  | mul_X f m ih =>
    rw [map_mul, MvPolynomial.pderiv_mul, ih, Finset.sum_mul]
    have hXm : MvPolynomial.pderiv j (polyAct K u (MvPolynomial.X m)) =
        MvPolynomial.C (u (Pi.single m 1) j) := by
      simp only [polyAct, MvPolynomial.aeval_X, map_sum]
      rw [Finset.sum_eq_single j]
      · simp [MvPolynomial.C_eq_smul_one]
      · intro l _ hlj; simp [hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hXm]
    have hrhs : ∀ k : Fin d, polyAct K u (MvPolynomial.pderiv k (f * MvPolynomial.X m)) =
        polyAct K u (MvPolynomial.pderiv k f) * polyAct K u (MvPolynomial.X m) +
          (if k = m then polyAct K u f else 0) := fun k ↦ by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    simp_rw [hrhs, smul_add, Finset.sum_add_distrib, smul_mul_assoc]
    congr 1
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]; rw [mul_comm, MvPolynomial.C_mul']
    · intro k _ hkm; simp [hkm]
    · intro h; exact (h (Finset.mem_univ m)).elim

private lemma strandKappa_tmul_ιMulti_succ (p d b : ℕ) (hbp : b < p)
    (f : PolyDeg K d (p - (b + 1))) (v : Fin (b + 1) → (Fin d → K)) :
    degPStrandCongr K (Nat.add_sub_cancel b 1)
      (strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbp
        (f ⊗ₜ[K] exteriorPower.ιMulti K (b + 1) v)) =
      ∑ i : Fin (b + 1), ((-1 : K) ^ i.1) •
        ((⟨f.1 * (linForm K d (v i)).1, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
            have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
            rwa [show p - (b + 1) + 1 = p - b by omega] at h⟩ : PolyDeg K d (p - b)) ⊗ₜ[K]
          exteriorPower.ιMulti K b (v ∘ i.succAbove)) := by
  simp only [strandKappa, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [exteriorPower_ofEq_ιMulti (Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le b))).symm,
    extContractTensor_ιMulti]
  let L : ((⋀[K]^(b + 1 - 1) (Fin d → K)) ⊗[K] PolyDeg K d 1) →ₗ[K] DegPStrand K p d b :=
    (degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
      ((TensorProduct.map
        (LinearEquiv.ofEq (MvPolynomial.homogeneousSubmodule (Fin d) K (p - (b + 1) + 1))
          (MvPolynomial.homogeneousSubmodule (Fin d) K (p - (b + 1 - 1)))
          (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K) (by omega))).toLinearMap
        LinearMap.id).comp
      ((TensorProduct.comm K _ _).toLinearMap.comp
        (TensorProduct.map LinearMap.id (polyDegMul K d (p - (b + 1)) 1 f))))
  change L _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  congr 1

/-- Equivariance of the Koszul differential `κ_b` on the degree-`p` strand. -/
theorem strandKappa_equivariant (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p)
    (u : Module.End K (Fin d → K)) (x : DegPStrand K p d b) :
    strandKappa K p d b hb hbp (strandAct K u b x) =
      strandAct K u (b - 1) (strandKappa K p d b hb hbp x) := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  suffices h : degPStrandCongr K (Nat.add_sub_cancel r 1)
      (strandKappa K p d (r + 1) hb hbp (strandAct K u (r + 1) x)) =
      degPStrandCongr K (Nat.add_sub_cancel r 1)
        (strandAct K u (r + 1 - 1) (strandKappa K p d (r + 1) hb hbp x)) from
    (degPStrandCongr K (Nat.add_sub_cancel r 1)).injective h
  have hlin : ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
      ((strandKappa K p d (r + 1) hb hbp).comp (strandAct K u (r + 1)))) =
      ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
        ((strandAct K u (r + 1 - 1)).comp (strandKappa K p d (r + 1) hb hbp))) := by
    apply TensorProduct.ext'
    intro f ω
    let L₁ : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] DegPStrand K p d r :=
      ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
        ((strandKappa K p d (r + 1) hb hbp).comp (strandAct K u (r + 1)))).comp
        (TensorProduct.mk K _ _ f)
    let L₂ : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] DegPStrand K p d r :=
      ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
        ((strandAct K u (r + 1 - 1)).comp (strandKappa K p d (r + 1) hb hbp))).comp
        (TensorProduct.mk K _ _ f)
    have hL : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      have hcomm : ∀ z : DegPStrand K p d (r + 1 - 1),
          degPStrandCongr K (Nat.add_sub_cancel r 1) (strandAct K u (r + 1 - 1) z) =
            strandAct K u r (degPStrandCongr K (Nat.add_sub_cancel r 1) z) := by
        intro z; rfl
      simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, LinearEquiv.coe_coe, hcomm]
      change degPStrandCongr K (Nat.add_sub_cancel r 1)
          (strandKappa K p d (r + 1) hb hbp
            (polyDegAct K u (p - (r + 1)) f ⊗ₜ[K]
              extMap (r + 1) u (exteriorPower.ιMulti K (r + 1) v))) =
        strandAct K u r (degPStrandCongr K (Nat.add_sub_cancel r 1)
          (strandKappa K p d (r + 1) hb hbp (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v)))
      rw [extMap, exteriorPower.map_apply_ιMulti, strandKappa_tmul_ιMulti_succ K p d r hbp,
        strandKappa_tmul_ιMulti_succ K p d r hbp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]; congr 1
      simp only [strandAct, TensorProduct.map_tmul, extMap, exteriorPower.map_apply_ιMulti,
        Function.comp_apply]
      congr 1
      apply Subtype.ext
      change (polyAct K u f.1) * (linForm K d (u (v i))).1 =
        polyAct K u (f.1 * (linForm K d (v i)).1)
      rw [map_mul, polyAct_linForm]
    exact LinearMap.congr_fun hL ω
  exact LinearMap.congr_fun hlin x

/-- Equivariance of the de Rham differential `d_b` on the degree-`p` strand. -/
theorem strandDiff_equivariant (p d b : ℕ) (hbp : b < p)
    (u : Module.End K (Fin d → K)) (x : DegPStrand K p d b) :
    strandDiff K p d b hbp (strandAct K u b x) =
      strandAct K u (b + 1) (strandDiff K p d b hbp x) := by
  have hlin : (strandDiff K p d b hbp).comp (strandAct K u b) =
      (strandAct K u (b + 1)).comp (strandDiff K p d b hbp) := by
    apply TensorProduct.ext'
    intro f ω
    let L₁ : (⋀[K]^b (Fin d → K)) →ₗ[K] DegPStrand K p d (b + 1) :=
      ((strandDiff K p d b hbp).comp (strandAct K u b)).comp (TensorProduct.mk K _ _ f)
    let L₂ : (⋀[K]^b (Fin d → K)) →ₗ[K] DegPStrand K p d (b + 1) :=
      ((strandAct K u (b + 1)).comp (strandDiff K p d b hbp)).comp (TensorProduct.mk K _ _ f)
    have hL : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, strandAct, strandDiff, LinearMap.coe_sum, Finset.sum_apply,
        TensorProduct.map_tmul, map_sum, extMap, exteriorPower.map_apply_ιMulti,
        strandWedgeE_ιMulti]
      have hpd : ∀ j : Fin d, strandPderiv K p d b j (polyDegAct K u (p - b) f) =
          ∑ k : Fin d, u (Pi.single k 1) j •
            polyDegAct K u (p - (b + 1)) (strandPderiv K p d b k f) := fun j ↦ Subtype.ext <| by
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        exact pderiv_polyAct K u j f.1
      simp_rw [hpd, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← TensorProduct.tmul_sum]
      congr 1
      have hcons : Fin.cons (α := fun _ ↦ Fin d → K) (u (Pi.single k 1)) (u ∘ v) =
          Function.update (Fin.cons (α := fun _ ↦ Fin d → K) (u (Pi.single k 1)) (u ∘ v)) 0
            (∑ j : Fin d, u (Pi.single k 1) j • Pi.single j 1) := by
        funext t
        refine Fin.cases ?_ (fun i ↦ by simp) t
        simp only [Fin.cons_zero, Function.update_self]
        funext l; simp [Finset.sum_apply, Pi.single_apply]
      rw [show (u ∘ Fin.cons (Pi.single k 1) v) = Fin.cons (u (Pi.single k 1)) (u ∘ v) from
        funext fun t ↦ Fin.cases rfl (fun _ ↦ rfl) t, hcons,
        (exteriorPower.ιMulti K (b + 1)).map_update_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(exteriorPower.ιMulti K (b + 1)).map_update_smul]
      congr 2; funext t; refine Fin.cases (by simp) (fun i ↦ by simp) t
    exact LinearMap.congr_fun hL ω
  exact LinearMap.congr_fun hlin x

/-- Equivariance of `T_b = κ_{b+1} ∘ d_b` on the degree-`p` strand. -/
theorem strandT_equivariant (p d b : ℕ) (hbp : b < p) (u : Module.End K (Fin d → K))
    (x : DegPStrand K p d b) :
    strandT K p d b hbp (strandAct K u b x) = strandAct K u b (strandT K p d b hbp x) := by
  simp only [strandT, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [strandDiff_equivariant K p d b hbp u x,
    strandKappa_equivariant K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbp u]
  rfl

/-- `κ_b ∘ κ_{b + 1} = 0` on the degree-`p` strand. -/
theorem strandKappa_sq (p d b : ℕ) (hb : 1 ≤ b) (hbp : b < p) :
    (strandKappa K p d b hb (le_of_lt hbp)).comp
      ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
        (strandKappa K p d (b + 1) (by omega) hbp)) = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  suffices h : (degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
      ((strandKappa K p d (r + 1) hb (le_of_lt hbp)).comp
        ((degPStrandCongr K (Nat.add_sub_cancel (r + 1) 1)).toLinearMap.comp
          (strandKappa K p d (r + 2) (by omega) hbp))) = 0 by
    apply LinearMap.ext; intro x
    exact (degPStrandCongr K (Nat.add_sub_cancel r 1)).injective
      (by simpa [LinearMap.comp_apply] using LinearMap.congr_fun h x)
  apply TensorProduct.ext'
  intro f ω
  let L : (⋀[K]^(r + 2) (Fin d → K)) →ₗ[K] DegPStrand K p d r :=
    ((degPStrandCongr K (Nat.add_sub_cancel r 1)).toLinearMap.comp
      ((strandKappa K p d (r + 1) hb (le_of_lt hbp)).comp
        ((degPStrandCongr K (Nat.add_sub_cancel (r + 1) 1)).toLinearMap.comp
          (strandKappa K p d (r + 2) (by omega) hbp)))).comp (TensorProduct.mk K _ _ f)
  have hL : L = 0 := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [L, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.mk_apply, LinearMap.zero_apply]
    rw [strandKappa_tmul_ιMulti_succ K p d (r + 1) hbp, map_sum, map_sum]
    simp_rw [map_smul, strandKappa_tmul_ιMulti_succ K p d r (by omega), Finset.smul_sum, smul_smul,
      ← pow_add]
    let term : Fin (r + 2) → Fin (r + 1) → DegPStrand K p d r := fun i j ↦
      ((-1 : K) ^ (i.1 + j.1)) •
        ((⟨f.1 * (linForm K d (v i)).1 * (linForm K d (v (i.succAbove j))).1, by
            have h := (f.2.mul (linForm K d (v i)).2).mul (linForm K d (v (i.succAbove j))).2
            rwa [show p - (r + 2) + 1 + 1 = p - r by omega] at h⟩ : PolyDeg K d (p - r)) ⊗ₜ[K]
          exteriorPower.ιMulti K r ((v ∘ i.succAbove) ∘ j.succAbove))
    change ∑ i : Fin (r + 2), ∑ j : Fin (r + 1), term i j = 0
    have hsplit : (∑ i : Fin (r + 2), ∑ j : Fin (r + 1), term i j) =
        (∑ q : Fin (r + 2) × Fin (r + 1) with q.1.1 ≤ q.2.1, term q.1 q.2) +
        (∑ q : Fin (r + 2) × Fin (r + 1) with q.2.1 < q.1.1, term q.1 q.2) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : Fin (r + 2) × Fin (r + 1) ↦ q.1.1 ≤ q.2.1)]
      congr 1; refine Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl
    rw [hsplit]
    have hbij : (∑ q : Fin (r + 2) × Fin (r + 1) with q.2.1 < q.1.1, term q.1 q.2) =
        -(∑ q : Fin (r + 2) × Fin (r + 1) with q.1.1 ≤ q.2.1, term q.1 q.2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun q _ ↦ (⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; omega
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        have h1 := congrArg (fun z : Fin (r + 2) × Fin (r + 1) ↦ z.1.1) heq
        have h2 := congrArg (fun z : Fin (r + 2) × Fin (r + 1) ↦ z.2.1) heq
        dsimp only at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro q' hq'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
        refine ⟨(⟨q'.2.1 + 1, by omega⟩, ⟨q'.1.1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))⟩
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        let i' : Fin (r + 2) := ⟨q.2.1, by omega⟩
        let j' : Fin (r + 1) := ⟨q.1.1 - 1, by omega⟩
        have hs1 : q.1.succAbove q.2 = i' := by
          apply Fin.ext
          rw [Fin.succAbove_of_castSucc_lt _ _ (by change q.2.1 < q.1.1; exact hq)]
          rfl
        have hs2 : i'.succAbove j' = q.1 := by
          apply Fin.ext
          rw [Fin.succAbove_of_le_castSucc _ _ (by change q.2.1 ≤ q.1.1 - 1; omega)]
          dsimp [j']; omega
        have hcomp : q.1.succAbove ∘ q.2.succAbove = i'.succAbove ∘ j'.succAbove := by
          funext s; apply Fin.ext
          by_cases hs : s.1 < q.2.1
          · have h1 : q.2.succAbove s = s.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.2.1; exact hs)
            have h2 : j'.succAbove s = s.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.1.1 - 1; omega)
            rw [Function.comp_apply, Function.comp_apply, h1, h2,
              Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.1.1; omega),
              Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.2.1; omega)]
          · have h1 : q.2.succAbove s = s.succ :=
              Fin.succAbove_of_le_castSucc _ _ (by change q.2.1 ≤ s.1; omega)
            by_cases hs' : s.1 + 1 < q.1.1
            · have h2 : j'.succAbove s = s.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < q.1.1 - 1; omega)
              rw [Function.comp_apply, Function.comp_apply, h1, h2,
                Fin.succAbove_of_castSucc_lt _ _ (by change s.1 + 1 < q.1.1; omega),
                Fin.succAbove_of_le_castSucc _ _ (by change q.2.1 ≤ s.1; omega)]
              rfl
            · have h2 : j'.succAbove s = s.succ :=
                Fin.succAbove_of_le_castSucc _ _ (by change q.1.1 - 1 ≤ s.1; omega)
              rw [Function.comp_apply, Function.comp_apply, h1, h2,
                Fin.succAbove_of_le_castSucc _ _ (by change q.1.1 ≤ s.1 + 1; omega),
                Fin.succAbove_of_le_castSucc _ _ (by change q.2.1 ≤ s.1 + 1; omega)]
        dsimp only [term]
        rw [← neg_smul]
        have hsign : (-1 : K) ^ (q.1.1 + q.2.1) = -((-1 : K) ^ (i'.1 + j'.1)) := by
          have hexp : q.1.1 + q.2.1 = (i'.1 + j'.1) + 1 := by dsimp [i', j']; omega
          rw [hexp, pow_succ]; ring
        have hpoly : (⟨f.1 * (linForm K d (v q.1)).1 * (linForm K d (v (q.1.succAbove q.2))).1,
            by have h := (f.2.mul (linForm K d (v q.1)).2).mul
                  (linForm K d (v (q.1.succAbove q.2))).2
               rwa [show p - (r + 2) + 1 + 1 = p - r by omega] at h⟩ : PolyDeg K d (p - r)) =
            ⟨f.1 * (linForm K d (v i')).1 * (linForm K d (v (i'.succAbove j'))).1,
            by have h := (f.2.mul (linForm K d (v i')).2).mul
                  (linForm K d (v (i'.succAbove j'))).2
               rwa [show p - (r + 2) + 1 + 1 = p - r by omega] at h⟩ := by
          apply Subtype.ext; rw [hs1, hs2]; ring
        have hext : (v ∘ q.1.succAbove) ∘ q.2.succAbove = (v ∘ i'.succAbove) ∘ j'.succAbove := by
          rw [Function.comp_assoc, Function.comp_assoc, hcomp]
        rw [hsign, hpoly, hext]
    rw [hbij, add_neg_cancel]
  exact LinearMap.congr_fun hL ω

/-- `d_{b + 1} ∘ d_b = 0` on the degree-`p` strand. -/
theorem strandDiff_sq (p d b : ℕ) (hbp : b + 1 < p) :
    (strandDiff K p d (b + 1) hbp).comp (strandDiff K p d b (by omega)) = 0 := by
  apply TensorProduct.ext'; intro f ω
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, strandDiff, LinearMap.coe_sum,
    Finset.sum_apply, TensorProduct.map_tmul, map_sum]
  have hcomm : ∀ i j : Fin d,
      strandPderiv K p d (b + 1) i (strandPderiv K p d b j f) =
        strandPderiv K p d (b + 1) j (strandPderiv K p d b i f) := fun i j ↦ Subtype.ext <| by
    change MvPolynomial.pderiv i (MvPolynomial.pderiv j f.1) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f.1)
    exact MvPolynomial.pderiv_comm i j f.1
  let term (i j : Fin d) : DegPStrand K p d (b + 2) :=
    strandPderiv K p d (b + 1) i (strandPderiv K p d b j f) ⊗ₜ[K]
      strandWedgeE K d (b + 1) i (strandWedgeE K d b j ω)
  change ∑ j : Fin d, ∑ i : Fin d, term i j = 0
  have hanti : ∀ i j : Fin d, term i j = -term j i := fun i j ↦ by
    dsimp [term]
    rw [hcomm i j, strandWedgeE_anticomm K d b i j ω, TensorProduct.tmul_neg]
  have hdiag : ∀ i : Fin d, term i i = 0 := fun i ↦ by
    dsimp [term]
    have h0 : strandWedgeE K d (b + 1) i (strandWedgeE K d b i ω) = 0 := by
      have hlin : (strandWedgeE K d (b + 1) i).comp (strandWedgeE K d b i) = 0 := by
        apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.zero_apply,
          strandWedgeE_ιMulti]
        exact (exteriorPower.ιMulti K (b + 2)).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl
          (Fin.zero_ne_one (n := b))
      exact LinearMap.congr_fun hlin ω
    rw [h0, TensorProduct.tmul_zero]
  rw [← Fintype.sum_prod_type']
  have hsplit : (∑ q : Fin d × Fin d, term q.2 q.1) =
      (∑ q : Fin d × Fin d with q.1 < q.2, term q.2 q.1) +
      (∑ q : Fin d × Fin d with q.2 < q.1, term q.2 q.1) +
      (∑ q : Fin d × Fin d with q.1 = q.2, term q.2 q.1) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin d × Fin d ↦ q.1 < q.2) (fun q ↦ term q.2 q.1)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun q : Fin d × Fin d ↦ ¬ q.1 < q.2)
      (fun q : Fin d × Fin d ↦ q.2 < q.1) (fun q ↦ term q.2 q.1)).symm
    rw [h1, h2, Finset.filter_filter, Finset.filter_filter, ← add_assoc]
    congr 1
    · congr 1; refine Finset.sum_congr (by ext q; simp; omega) fun _ _ ↦ rfl
    · refine Finset.sum_congr (by ext q; simp [Fin.ext_iff]; omega) fun _ _ ↦ rfl
  rw [hsplit]
  have h3 : (∑ q : Fin d × Fin d with q.1 = q.2, term q.2 q.1) = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      have heq : q.1 = q.2 := (Finset.mem_filter.mp hq).2
      rw [heq, hdiag]
  have hswap : (∑ q : Fin d × Fin d with q.2 < q.1, term q.2 q.1) =
      -(∑ q : Fin d × Fin d with q.1 < q.2, term q.2 q.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q _ ↦ (q.2, q.1))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun q₁ _ q₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      (fun q _ ↦ hanti q.2 q.1)
  rw [h3, add_zero, hswap, add_neg_cancel]

private lemma euler_pderiv_sum (d n : ℕ) (f : PolyDeg K d n) :
    ∑ j : Fin d, MvPolynomial.pderiv j f.1 * MvPolynomial.X j = (n : K) • f.1 := by
  have hf := f.2
  conv_lhs => rw [f.1.as_sum]
  conv_rhs => rw [f.1.as_sum]
  rw [Finset.smul_sum]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hwt : Finsupp.weight 1 m = n := hf (MvPolynomial.mem_support_iff.mp hm)
  have hsum : ∑ j : Fin d, m j = n := by
    rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
  have hterm : ∀ j : Fin d,
      MvPolynomial.pderiv j (MvPolynomial.monomial m (f.1.coeff m)) * MvPolynomial.X j =
        (m j : K) • MvPolynomial.monomial m (f.1.coeff m) := fun j ↦ by
    rw [MvPolynomial.pderiv_monomial]
    by_cases hmj : m j = 0
    · simp [hmj]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_comm (f.1.coeff m)]
      have hexp : m - Finsupp.single j 1 + Finsupp.single j 1 = m := by
        ext i
        by_cases hij : j = i
        · subst hij
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
      rw [hexp]
  simp_rw [hterm, ← Finset.sum_smul, ← Nat.cast_sum, hsum]

private lemma strandKappa_tmul_wedgeE_zero (p d : ℕ) (hp : 1 ≤ p) (j : Fin d)
    (f : PolyDeg K d (p - 1)) (ω : ⋀[K]^0 (Fin d → K)) :
    strandKappa K p d 1 le_rfl hp (f ⊗ₜ[K] strandWedgeE K d 0 j ω) =
      (⟨f.1 * MvPolynomial.X j, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
          have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
            (MvPolynomial.isHomogeneous_X K j)
          rwa [Nat.sub_add_cancel hp] at h⟩ : PolyDeg K d p) ⊗ₜ[K] ω := by
  let L₁ : (⋀[K]^0 (Fin d → K)) →ₗ[K] DegPStrand K p d 0 :=
    (strandKappa K p d 1 le_rfl hp).comp
      ((TensorProduct.mk K _ _ f).comp (strandWedgeE K d 0 j))
  let L₂ : (⋀[K]^0 (Fin d → K)) →ₗ[K] DegPStrand K p d 0 :=
    TensorProduct.mk K _ _ ⟨f.1 * MvPolynomial.X j,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
        have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
          (MvPolynomial.isHomogeneous_X K j)
        rwa [Nat.sub_add_cancel hp] at h⟩
  have hL : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply, strandWedgeE_ιMulti]
    have hcon := strandKappa_tmul_ιMulti_succ K p d 0 hp f (Fin.cons (Pi.single j 1) v)
    change strandKappa K p d 1 le_rfl hp _ = _
    have hid : degPStrandCongr K (p := p) (d := d) (Nat.add_sub_cancel 0 1) =
        LinearEquiv.refl K _ := rfl
    rw [hid, LinearEquiv.refl_apply] at hcon
    rw [hcon, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
    have hlinX : (linForm K d (Pi.single j 1)).1 = MvPolynomial.X j := by
      simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    congr 1
    · apply Subtype.ext; exact congrArg (f.1 * ·) hlinX
  exact LinearMap.congr_fun hL ω

private lemma ιMulti_cons_succAbove {M : Type*} [AddCommGroup M] [Module K M] {r : ℕ}
    (v : Fin (r + 1) → M) (i : Fin (r + 1)) :
    exteriorPower.ιMulti K (r + 1) (Fin.cons (v i) (v ∘ i.succAbove)) =
      ((-1 : K) ^ i.1) • exteriorPower.ιMulti K (r + 1) v := by
  have hi : 0 + i.1 < r + 1 := by omega
  let σ : Equiv.Perm (Fin (r + 1)) := (finShiftCycle 0 i.1 hi)⁻¹
  have hperm : Fin.cons (v i) (v ∘ i.succAbove) = v ∘ σ := by
    funext t
    refine Fin.cases ?_ ?_ t
    · simp only [Fin.cons_zero, Function.comp_apply]
      congr 1; apply (finShiftCycle 0 i.1 hi).injective
      change finShiftCycle 0 i.1 hi i = finShiftCycle 0 i.1 hi ((finShiftCycle 0 i.1 hi).symm 0)
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have ha := finShiftCycle_apply 0 i.1 hi i
      simpa using ha
    · intro s
      simp only [Fin.cons_succ, Function.comp_apply]
      congr 1; apply (finShiftCycle 0 i.1 hi).injective
      change finShiftCycle 0 i.1 hi (i.succAbove s) =
        finShiftCycle 0 i.1 hi ((finShiftCycle 0 i.1 hi).symm s.succ)
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have ha := finShiftCycle_apply 0 i.1 hi (i.succAbove s)
      by_cases hsi : s.1 < i.1
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < i.1; exact hsi)] at ha ⊢
        simpa [hsi] using ha
      · rw [Fin.succAbove_of_le_castSucc _ _ (by change i.1 ≤ s.1; omega)] at ha ⊢
        have h1 : ¬ s.1 + 1 < i.1 := by omega
        have h2 : s.1 + 1 ≠ i.1 := by omega
        simpa [h1, h2] using ha
  rw [hperm, (exteriorPower.ιMulti K (r + 1)).map_perm, map_inv, Int.units_inv_eq_self,
    Units.smul_def, finShiftCycle_sign, ← Int.cast_smul_eq_zsmul K]
  simp

/-- Cartan / Euler anticommutator `d_{b - 1} ∘ κ_b + κ_{b + 1} ∘ d_b = 0` in char `p`
for `1 ≤ b < p`, plus boundary cases `κ_1 ∘ d_0 = 0` and `d_{p - 1} ∘ κ_p = 0`. -/
theorem strandDiff_comp_strandKappa_add_eq_zero (p d : ℕ) [Fact p.Prime] [CharP K p] :
    (strandKappa K p d 1 le_rfl (Fact.out : p.Prime).pos).comp
      (strandDiff K p d 0 (Fact.out : p.Prime).pos) = 0 ∧
    (∀ b (hb : 1 ≤ b) (hbp : b < p),
      ((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
          ((strandDiff K p d (b - 1) (by omega)).comp
            (strandKappa K p d b hb (le_of_lt hbp)))) +
        strandT K p d b hbp = 0) ∧
    (strandDiff K p d (p - 1) (by have := (Fact.out : p.Prime).pos; omega)).comp
      (strandKappa K p d p (Fact.out : p.Prime).pos le_rfl) = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, ?_⟩
  · apply TensorProduct.ext'; intro f ω
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, strandDiff, LinearMap.coe_sum,
      Finset.sum_apply, map_sum, TensorProduct.map_tmul]
    simp_rw [strandKappa_tmul_wedgeE_zero K p d hp_pos]
    rw [← TensorProduct.sum_tmul]
    have h0 : (∑ j : Fin d, (⟨(strandPderiv K p d 0 j f).1 * MvPolynomial.X j, by
        have h := (strandPderiv K p d 0 j f).2.mul (MvPolynomial.isHomogeneous_X K j)
        rwa [Nat.sub_add_cancel hp_pos] at h⟩ : PolyDeg K d p)) = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      change ∑ j : Fin d, MvPolynomial.pderiv j f.1 * MvPolynomial.X j = 0
      rw [euler_pderiv_sum K d p f, CharP.cast_eq_zero K p, zero_smul]
    rw [h0, TensorProduct.zero_tmul]
  · intro b hb hbp
    obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    apply TensorProduct.ext'; intro f ω
    let L : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] DegPStrand K p d (r + 1) :=
      (((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
          ((strandDiff K p d (r + 1 - 1) (by omega)).comp
            (strandKappa K p d (r + 1) hb (le_of_lt hbp)))) +
        strandT K p d (r + 1) hbp).comp (TensorProduct.mk K _ _ f)
    have hL : L = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [L, LinearMap.compAlternatingMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.mk_apply, LinearMap.zero_apply, strandT]
      have hd_comm : degPStrandCongr K (Nat.sub_add_cancel hb)
          (strandDiff K p d (r + 1 - 1) (by omega)
            (strandKappa K p d (r + 1) hb (le_of_lt hbp)
              (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v))) =
          strandDiff K p d r (by omega)
            (degPStrandCongr K (Nat.add_sub_cancel r 1)
              (strandKappa K p d (r + 1) hb (le_of_lt hbp)
                (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v))) := rfl
      rw [hd_comm, strandKappa_tmul_ιMulti_succ K p d r (le_of_lt hbp), map_sum]
      simp_rw [map_smul, strandDiff, LinearMap.coe_sum, Finset.sum_apply,
        TensorProduct.map_tmul, map_sum, strandWedgeE_ιMulti,
        strandKappa_tmul_ιMulti_succ K p d (r + 1) hbp]
      have hterm1 : ∀ i : Fin (r + 1), ∀ j : Fin d,
          strandPderiv K p d r j ⟨f.1 * (linForm K d (v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
                rwa [show p - (r + 1) + 1 = p - r by omega] at h⟩ =
            ⟨(strandPderiv K p d (r + 1) j f).1 * (linForm K d (v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
                  (strandPderiv K p d (r + 1) j f).2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
                rwa [show p - (r + 2) + 1 = p - (r + 1) by omega] at h⟩ +
            v i j • f := fun i j ↦ Subtype.ext <| by
        change MvPolynomial.pderiv j (f.1 * (linForm K d (v i)).1) =
          MvPolynomial.pderiv j f.1 * (linForm K d (v i)).1 + v i j • f.1
        rw [MvPolynomial.pderiv_mul]
        congr 1
        have hpdlin : MvPolynomial.pderiv j (linForm K d (v i)).1 = MvPolynomial.C (v i j) := by
          simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
          rw [Finset.sum_eq_single j]
          · simp [MvPolynomial.C_eq_smul_one]
          · intro l _ hlj; simp [hlj]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hpdlin, mul_comm, MvPolynomial.C_mul']
      simp_rw [hterm1, TensorProduct.add_tmul, Finset.sum_add_distrib, smul_add,
        Finset.smul_sum, Finset.sum_add_distrib]
      have hT_expand : ∑ j : Fin d, ∑ i : Fin (r + 2), ((-1 : K) ^ i.1) •
          ((⟨(strandPderiv K p d (r + 1) j f).1 *
              (linForm K d (Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1) v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
                  (strandPderiv K p d (r + 1) j f).2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
                    (linForm K d (Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1) v i)).2)
                rwa [show p - (r + 2) + 1 = p - (r + 1) by omega] at h⟩ :
              PolyDeg K d (p - (r + 1))) ⊗ₜ[K]
            exteriorPower.ιMulti K (r + 1)
              (Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1) v ∘ i.succAbove)) =
          ((p - (r + 1) : ℕ) : K) • (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v) -
          ∑ i : Fin (r + 1), ∑ j : Fin d, ((-1 : K) ^ i.1) •
            ((⟨(strandPderiv K p d (r + 1) j f).1 * (linForm K d (v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
                  (strandPderiv K p d (r + 1) j f).2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
                rwa [show p - (r + 2) + 1 = p - (r + 1) by omega] at h⟩ :
              PolyDeg K d (p - (r + 1))) ⊗ₜ[K]
              exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) := by
        conv_lhs =>
          arg 2
          ext j
          rw [Fin.sum_univ_succ]
        rw [Finset.sum_add_distrib]
        rw [sub_eq_add_neg]; congr 1
        · simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
          have hcons0 : ∀ j : Fin d,
              Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v ∘
                (0 : Fin (r + 2)).succAbove = v := fun j ↦ funext fun s ↦ rfl
          simp_rw [hcons0, ← TensorProduct.sum_tmul, TensorProduct.smul_tmul']
          congr 1; apply Subtype.ext
          rw [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
          have hlinX : ∀ j : Fin d, (linForm K d (Pi.single j 1)).1 = MvPolynomial.X j := fun j ↦ by
            simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          change ∑ j : Fin d, MvPolynomial.pderiv j f.1 * (linForm K d (Pi.single j 1)).1 = _
          simp_rw [hlinX]
          exact euler_pderiv_sum K d (p - (r + 1)) f
        · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Fin.cons_succ]
          congr 2; congr 1
          refine congrArg (exteriorPower.ιMulti K (r + 1)) (funext fun t ↦ ?_)
          refine Fin.cases rfl (fun s ↦ by simp [Fin.succ_succAbove_succ]) t
      have hterm2 : ∑ i : Fin (r + 1), ∑ j : Fin d, ((-1 : K) ^ i.1) •
          ((v i j • f) ⊗ₜ[K] exteriorPower.ιMulti K (r + 1)
            (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) =
          ((r + 1 : ℕ) : K) • (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v) := by
        have hinner : ∀ i : Fin (r + 1),
            ∑ j : Fin d, ((-1 : K) ^ i.1) • ((v i j • f) ⊗ₜ[K]
              exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) =
              f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v := fun i ↦ by
          simp_rw [TensorProduct.smul_tmul, ← Finset.smul_sum, ← TensorProduct.tmul_sum]
          have hsum_e : ∑ j : Fin d, v i j • exteriorPower.ιMulti K (r + 1)
              (Fin.cons (Pi.single j 1) (v ∘ i.succAbove)) =
              exteriorPower.ιMulti K (r + 1) (Fin.cons (v i) (v ∘ i.succAbove)) := by
            have hv : v i = ∑ j : Fin d, v i j • Pi.single j 1 := by
              funext l; simp [Finset.sum_apply, Pi.single_apply]
            have hupd : Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove) =
                Function.update (Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove)) 0
                  (∑ j : Fin d, v i j • Pi.single j 1) := by
              funext t
              refine Fin.cases (by rw [Fin.cons_zero, Function.update_self, ← hv])
                (fun s ↦ by simp) t
            rw [hupd, (exteriorPower.ιMulti K (r + 1)).map_update_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(exteriorPower.ιMulti K (r + 1)).map_update_smul]
            congr 2; funext t; refine Fin.cases (by simp) (fun s ↦ by simp) t
          rw [hsum_e, ιMulti_cons_succAbove K v i, TensorProduct.tmul_smul, smul_smul, ← pow_add,
            ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul K]
      rw [hT_expand, hterm2]
      have hp_zero : ((r + 1 : ℕ) : K) + ((p - (r + 1) : ℕ) : K) = 0 := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hbp), CharP.cast_eq_zero K p]
      have hcancel : ∀ x y z : DegPStrand K p d (r + 1),
          x + y + (z - x) = y + z := fun x y z ↦ by abel
      rw [hcancel, ← add_smul, hp_zero, zero_smul]
    exact LinearMap.congr_fun hL ω
  · obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp_pos).symm⟩
    apply TensorProduct.ext'; intro f ω
    let L : (⋀[K]^p (Fin d → K)) →ₗ[K] DegPStrand K p d (p - 1 + 1) :=
      ((strandDiff K p d (p - 1) (by omega)).comp
        (strandKappa K p d p hp_pos le_rfl)).comp (TensorProduct.mk K _ _ f)
    have hL : L = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [L, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        TensorProduct.mk_apply, LinearMap.zero_apply]
      have hcon : degPStrandCongr K (Nat.sub_add_cancel hp_pos)
          (strandDiff K p d (p - 1) (by omega)
            (strandKappa K p d p hp_pos le_rfl (f ⊗ₜ[K] exteriorPower.ιMulti K p v))) = 0 := by
        subst hr
        change strandDiff K (r + 1) d r (Nat.lt_succ_self r)
          (degPStrandCongr K (Nat.add_sub_cancel r 1)
            (strandKappa K (r + 1) d (r + 1) (by omega) le_rfl
              (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v))) = 0
        rw [strandKappa_tmul_ιMulti_succ K (r + 1) d r (Nat.lt_succ_self r), map_sum]
        simp_rw [map_smul, strandDiff, LinearMap.coe_sum, Finset.sum_apply,
          TensorProduct.map_tmul, strandWedgeE_ιMulti, Finset.smul_sum]
        have hf_const : ∀ j : Fin d, MvPolynomial.pderiv j f.1 = 0 := fun j ↦ by
          have h0 : ∃ y, MvPolynomial.C y = f.1 := by simpa using f.2
          obtain ⟨y, hy⟩ := h0
          rw [← hy, MvPolynomial.pderiv_C]
        have hpd : ∀ (i : Fin (r + 1)) (j : Fin d),
            strandPderiv K (r + 1) d r j ⟨f.1 * (linForm K d (v i)).1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp (linForm K d (v i)).2)
                simpa using h⟩ = v i j • f := fun i j ↦ Subtype.ext <| by
          change MvPolynomial.pderiv j (f.1 * (linForm K d (v i)).1) = v i j • f.1
          rw [MvPolynomial.pderiv_mul, hf_const j, zero_mul, zero_add]
          have hpdlin : MvPolynomial.pderiv j (linForm K d (v i)).1 = MvPolynomial.C (v i j) := by
            simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
            rw [Finset.sum_eq_single j]
            · simp [MvPolynomial.C_eq_smul_one]
            · intro l _ hlj; simp [hlj]
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [hpdlin, mul_comm, MvPolynomial.C_mul']
        simp_rw [hpd]
        have hinner : ∀ i : Fin (r + 1),
            ∑ j : Fin d, ((-1 : K) ^ i.1) • ((v i j • f) ⊗ₜ[K]
              exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) =
              f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v := fun i ↦ by
          simp_rw [TensorProduct.smul_tmul, ← Finset.smul_sum, ← TensorProduct.tmul_sum]
          have hsum_e : ∑ j : Fin d, v i j • exteriorPower.ιMulti K (r + 1)
              (Fin.cons (Pi.single j 1) (v ∘ i.succAbove)) =
              exteriorPower.ιMulti K (r + 1) (Fin.cons (v i) (v ∘ i.succAbove)) := by
            have hv : v i = ∑ j : Fin d, v i j • Pi.single j 1 := by
              funext l; simp [Finset.sum_apply, Pi.single_apply]
            have hupd : Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove) =
                Function.update (Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove)) 0
                  (∑ j : Fin d, v i j • Pi.single j 1) := by
              funext t
              refine Fin.cases (by rw [Fin.cons_zero, Function.update_self, ← hv])
                (fun s ↦ by simp) t
            rw [hupd, (exteriorPower.ιMulti K (r + 1)).map_update_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(exteriorPower.ιMulti K (r + 1)).map_update_smul]
            congr 2; funext t; refine Fin.cases (by simp) (fun s ↦ by simp) t
          rw [hsum_e, ιMulti_cons_succAbove K v i, TensorProduct.tmul_smul, smul_smul, ← pow_add,
            ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K (r + 1), zero_smul]
      exact (degPStrandCongr K (Nat.sub_add_cancel hp_pos)).injective (by rw [map_zero]; exact hcon)
    exact LinearMap.congr_fun hL ω

/-- `T_b^2 = 0` on every degree `b < p` of the degree-`p` strand. -/
theorem strandT_sq (p d b : ℕ) [Fact p.Prime] [CharP K p] (hbp : b < p) :
    strandT K p d b hbp ∘ₗ strandT K p d b hbp = 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    have h0 : strandT K p d 0 hbp = 0 := by
      have h := (strandDiff_comp_strandKappa_add_eq_zero K p d).1
      apply LinearMap.ext; intro x
      simpa [strandT] using LinearMap.congr_fun h x
    rw [h0, LinearMap.zero_comp]
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hanticomm := (strandDiff_comp_strandKappa_add_eq_zero K p d).2.1 b hb1 hbp
    have hT_eq : strandT K p d b hbp =
        -((degPStrandCongr K (Nat.sub_add_cancel hb1)).toLinearMap.comp
          ((strandDiff K p d (b - 1) (by omega)).comp
            (strandKappa K p d b hb1 (le_of_lt hbp)))) := eq_neg_of_add_eq_zero_right hanticomm
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have h1 : strandT K p d b hbp (strandT K p d b hbp x) =
        -((degPStrandCongr K (Nat.sub_add_cancel hb1)).toLinearMap
          ((strandDiff K p d (b - 1) (by omega))
            (strandKappa K p d b hb1 (le_of_lt hbp) (strandT K p d b hbp x)))) := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hT_eq (strandT K p d b hbp x)
    rw [h1]
    simp only [strandT, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hkk := LinearMap.congr_fun (strandKappa_sq K p d b hb1 hbp) (strandDiff K p d b hbp x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply] at hkk
    rw [hkk, map_zero, map_zero, neg_zero]

/-- Monomial basis of `PolyDeg K d n`. -/
private noncomputable def polyDegBasis (d n : ℕ) :
    Basis {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n} K (PolyDeg K d n) :=
  (Pi.basisFun K _).map (polyDegEquivFun K d n).symm

private lemma polyDegBasis_val (d n : ℕ)
    (α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n}) :
    (polyDegBasis K d n α).1 =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) (1 : K) := by
  rw [polyDegBasis, Basis.map_apply, Pi.basisFun_apply]
  change (∑ β : {β : Fin d → Fin (n + 1) // ∑ i : Fin d, (β i).1 = n},
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (β.1 i).1)
        (Pi.single α (1 : K) β)) = _
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ α)).elim

/-- Tensor-product monomial-exterior basis of `DegPStrand K p d b`. -/
private noncomputable def strandBasis (p d b : ℕ) :
    Basis ({α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b} ×
      Set.powersetCard (Fin d) b) K (DegPStrand K p d b) :=
  (polyDegBasis K d (p - b)).tensorProduct ((Pi.basisFun K (Fin d)).exteriorPower b)

private lemma strandBasis_apply (p d b : ℕ)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) :
    strandBasis K p d b (α, S) =
      polyDegBasis K d (p - b) α ⊗ₜ[K] (Pi.basisFun K (Fin d)).exteriorPower b S :=
  Basis.tensorProduct_apply _ _ α S

/-- Total multi-degree `μ(α, S) i = α i + [i ∈ S]` of a basis element of `DegPStrand K p d b`. -/
private def strandMultiDeg {p d b : ℕ}
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) (i : Fin d) : ℕ :=
  (α.1 i).1 + if i ∈ S.1 then 1 else 0

private lemma sum_strandMultiDeg {p d b : ℕ} (hbp : b ≤ p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) :
    ∑ i : Fin d, strandMultiDeg α S i = p := by
  simp only [strandMultiDeg, Finset.sum_add_distrib, α.2, Finset.sum_boole, Nat.cast_id]
  have hcard : (Finset.univ.filter fun i : Fin d ↦ i ∈ S.1).card = b := by
    rw [show Finset.univ.filter (fun i : Fin d ↦ i ∈ S.1) = S.1 from by ext i; simp]
    exact S.2
  rw [hcard]; omega

private lemma strandMultiDeg_supp_nonempty {p d b : ℕ} (hp : 1 ≤ p) (hbp : b ≤ p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) :
    (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ i : Fin d, strandMultiDeg α S i = 0 := fun i ↦ by
    have hi : i ∉ Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i := by
      rw [h]; exact Finset.notMem_empty i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
    exact hi
  have hsum := sum_strandMultiDeg hbp α S
  simp [h0] at hsum; omega

private lemma powersetCard_card {d k : ℕ} (S : Set.powersetCard (Fin d) k) : S.1.card = k := S.2

private lemma orderEmb_mem {d k : ℕ} (S : Set.powersetCard (Fin d) k) (t : Fin k) :
    Set.powersetCard.ofFinEmbEquiv.symm S t ∈ S.1 := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact Finset.orderEmbOfFin_mem S.1 (powersetCard_card S) t

private lemma exists_orderEmbOfFin_eq {d k : ℕ} (S : Set.powersetCard (Fin d) k) {x : Fin d}
    (hx : x ∈ S.1) : ∃ t : Fin k, Set.powersetCard.ofFinEmbEquiv.symm S t = x :=
  (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr hx

private def powersetErase {d b : ℕ} (S : Set.powersetCard (Fin d) (b + 1)) {x : Fin d}
    (hx : x ∈ S.1) : Set.powersetCard (Fin d) b :=
  ⟨S.1.erase x, show (S.1.erase x).card = b by
    rw [Finset.card_erase_of_mem hx, powersetCard_card S]; omega⟩

private def powersetInsert {d b : ℕ} (S : Set.powersetCard (Fin d) b) {x : Fin d}
    (hx : x ∉ S.1) : Set.powersetCard (Fin d) (b + 1) :=
  ⟨insert x S.1, show (insert x S.1).card = b + 1 by
    rw [Finset.card_insert_of_notMem hx, powersetCard_card S]⟩

private def strandAddOne {p d b : ℕ} (hbp : b < p)
    (α : {α : Fin d → Fin (p - (b + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (b + 1)})
    (j : Fin d) : {β : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (β i).1 = p - b} :=
  ⟨fun i ↦ ⟨(α.1 i).1 + if i = j then 1 else 0, by
      have hle : (α.1 i).1 ≤ ∑ l : Fin d, (α.1 l).1 :=
        Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      rw [α.2] at hle; split_ifs <;> omega⟩, by
    simp only [Finset.sum_add_distrib, α.2, Finset.sum_boole, Finset.filter_eq',
      Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
    omega⟩

private def strandSubOne {p d b : ℕ} (hbp : b < p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (j : Fin d) (hj : 0 < (α.1 j).1) :
    {β : Fin d → Fin (p - (b + 1) + 1) // ∑ i : Fin d, (β i).1 = p - (b + 1)} :=
  ⟨fun i ↦ ⟨(α.1 i).1 - if i = j then 1 else 0, by
      by_cases hi : i = j
      · subst hi; simp only [↓reduceIte]
        have h1 : (α.1 i).1 ≤ ∑ l : Fin d, (α.1 l).1 :=
          Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        rw [α.2] at h1; omega
      · simp only [hi, ↓reduceIte, Nat.sub_zero]
        have h1 : (α.1 i).1 + (α.1 j).1 ≤ ∑ l : Fin d, (α.1 l).1 := by
          rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ (α.1 l).1) _ (Finset.mem_univ j),
            add_comm]
          have h2 : (α.1 i).1 ≤ ∑ l ∈ Finset.univ.erase j, (α.1 l).1 :=
            Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          omega
        rw [α.2] at h1; omega⟩, by
    rw [← Finset.add_sum_erase (f := fun i : Fin d ↦ (α.1 i).1 - if i = j then 1 else 0)
      _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase j, ((α.1 i).1 - if i = j then 1 else 0) =
        ∑ i ∈ Finset.univ.erase j, (α.1 i).1 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hrest]
    have htot := α.2
    rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin d ↦ (α.1 i).1)
      (Finset.mem_univ j)] at htot
    omega⟩

private lemma strandMultiDeg_addOne_erase {p d b : ℕ} (hbp : b < p)
    (α : {α : Fin d → Fin (p - (b + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (b + 1)})
    (S : Set.powersetCard (Fin d) (b + 1)) {x : Fin d} (hx : x ∈ S.1) (i : Fin d) :
    strandMultiDeg (strandAddOne hbp α x) (powersetErase S hx) i = strandMultiDeg α S i := by
  simp only [strandMultiDeg, strandAddOne, powersetErase, Finset.mem_erase]
  by_cases hi : i = x
  · subst hi; simp [hx]
  · simp [hi]

private lemma extBasis_erase_eq {d b : ℕ} (S : Set.powersetCard (Fin d) (b + 1))
    (t : Fin (b + 1)) :
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    have hmem : eS t ∈ S.1 := orderEmb_mem S t
    exteriorPower.ιMulti K b (fun s ↦ Pi.single (eS (t.succAbove s)) (1 : K)) =
      (Pi.basisFun K (Fin d)).exteriorPower b (powersetErase S hmem) := by
  intro eS hmem
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; funext s
  simp only [Function.comp_apply, Pi.basisFun_apply]
  congr 1
  have hcard : (S.1.erase (eS t)).card = b := by
    rw [Finset.card_erase_of_mem hmem, powersetCard_card S]; omega
  have hmem' : ∀ r : Fin b, eS (t.succAbove r) ∈ S.1.erase (eS t) := fun r ↦
    Finset.mem_erase.mpr ⟨fun h ↦ t.succAbove_ne r (eS.injective h), orderEmb_mem S (t.succAbove r)⟩
  have hmono : StrictMono (fun r : Fin b ↦ eS (t.succAbove r)) :=
    eS.strictMono.comp (Fin.strictMono_succAbove t)
  have hord := Finset.orderEmbOfFin_unique (s := S.1.erase (eS t)) hcard hmem' hmono
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact congrFun hord s

private lemma strandWedgeE_extBasis_of_lt {d b : ℕ} (S : Set.powersetCard (Fin d) b)
    (i₀ : Fin d) (hlt : ∀ x ∈ S.1, i₀ < x) :
    have hnot : i₀ ∉ S.1 := fun h ↦ lt_irrefl i₀ (hlt i₀ h)
    strandWedgeE K d b i₀ ((Pi.basisFun K (Fin d)).exteriorPower b S) =
      (Pi.basisFun K (Fin d)).exteriorPower (b + 1) (powersetInsert S hnot) := by
  intro hnot
  let eS := Set.powersetCard.ofFinEmbEquiv.symm S
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1; funext t
  have hcard : (insert i₀ S.1).card = b + 1 := by
    rw [Finset.card_insert_of_notMem hnot, powersetCard_card S]
  have hmem' : ∀ r : Fin (b + 1), Fin.cons (α := fun _ ↦ Fin d) i₀ eS r ∈ insert i₀ S.1 := fun r ↦
    Fin.cases (Finset.mem_insert_self i₀ S.1)
      (fun s ↦ Finset.mem_insert_of_mem (orderEmb_mem S s)) r
  have hmono : StrictMono (Fin.cons (α := fun _ ↦ Fin d) i₀ eS) := by
    intro a c
    refine Fin.cases ?_ (fun a' ↦ ?_) a
    · refine Fin.cases (fun hac ↦ (lt_irrefl _ hac).elim) (fun c' _ ↦ ?_) c
      exact hlt (eS c') (orderEmb_mem S c')
    · refine Fin.cases (fun hac ↦ absurd hac (by simp)) (fun c' hac ↦ ?_) c
      exact eS.strictMono (Fin.succ_lt_succ_iff.mp hac)
  have hord := Finset.orderEmbOfFin_unique (s := insert i₀ S.1) hcard hmem' hmono
  have ht : Fin.cons (α := fun _ ↦ Fin d) i₀ eS t =
      Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) t := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact congrFun hord t
  change Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single i₀ (1 : K))
      (Pi.basisFun K (Fin d) ∘ eS) t =
    Pi.basisFun K (Fin d) (Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) t)
  rw [← ht]
  refine Fin.cases (by simp [Pi.basisFun_apply]) (fun s ↦ by simp [Pi.basisFun_apply]) t

private lemma strandKappa_basis_succ (p d b : ℕ) (hbp : b < p)
    (α : {α : Fin d → Fin (p - (b + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (b + 1)})
    (S : Set.powersetCard (Fin d) (b + 1)) :
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    degPStrandCongr K (Nat.add_sub_cancel b 1)
      (strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hbp
        (strandBasis K p d (b + 1) (α, S))) =
      ∑ t : Fin (b + 1), ((-1 : K) ^ t.1) •
        strandBasis K p d b
          (strandAddOne hbp α (eS t), powersetErase S (orderEmb_mem S t)) := by
  intro eS
  rw [strandBasis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    strandKappa_tmul_ιMulti_succ K p d b hbp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  rw [strandBasis_apply]
  have hext : exteriorPower.ιMulti K b ((Pi.basisFun K (Fin d) ∘ eS) ∘ t.succAbove) =
      (Pi.basisFun K (Fin d)).exteriorPower b (powersetErase S (orderEmb_mem S t)) := by
    dsimp only [eS]
    simpa [Function.comp_def, Pi.basisFun_apply] using extBasis_erase_eq (K := K) S t
  rw [hext]
  refine congrArg (· ⊗ₜ[K] _) ?_
  apply Subtype.ext
  change (polyDegBasis K d (p - (b + 1)) α).1 * (linForm K d (Pi.basisFun K (Fin d) (eS t))).1 =
    (polyDegBasis K d (p - b) (strandAddOne hbp α (eS t))).1
  rw [polyDegBasis_val, polyDegBasis_val]
  have hlinX : (linForm K d (Pi.basisFun K (Fin d) (eS t))).1 = MvPolynomial.X (eS t) := by
    simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply]
    rw [Finset.sum_eq_single (eS t)]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlinX, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hexp :
      (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) + Finsupp.single (eS t) 1 =
        Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ ((strandAddOne hbp α (eS t)).1 i).1 := by
    ext i; simp [strandAddOne, Finsupp.single_apply, eq_comm]
  rw [hexp]

private lemma strandMultiDeg_min_alpha_pos {p d b : ℕ} (hp : 1 ≤ p) (hbp : b ≤ p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b)
    (hnot : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp hbp α S) ∉ S.1) :
    0 < (α.1 ((Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp hbp α S))).1 := by
  set i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
    (strandMultiDeg_supp_nonempty hp hbp α S)
  have hm := Finset.min'_mem _ (strandMultiDeg_supp_nonempty hp hbp α S)
  rw [Finset.mem_filter] at hm
  have hpos : 0 < (α.1 i₀).1 + if i₀ ∈ S.1 then 1 else 0 := hm.2
  simp only [hnot, ↓reduceIte, add_zero] at hpos
  exact hpos

/-- Koszul contracting homotopy `h_κ : N_b →ₗ N_{b + 1}` (`b < p`, `1 ≤ p`), characteristic-free. -/
private noncomputable def strandKappaHomotopy (p d b : ℕ) (hp : 1 ≤ p) (hbp : b < p) :
    DegPStrand K p d b →ₗ[K] DegPStrand K p d (b + 1) :=
  (strandBasis K p d b).constr K fun ⟨α, S⟩ ↦
    let i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S)
    if hmem : i₀ ∈ S.1 then 0
    else
      strandBasis K p d (b + 1)
        (strandSubOne hbp α i₀ (strandMultiDeg_min_alpha_pos hp (le_of_lt hbp) α S hmem),
         powersetInsert S hmem)

private lemma strandKappaHomotopy_basis (p d b : ℕ) (hp : 1 ≤ p) (hbp : b < p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) :
    let i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S)
    strandKappaHomotopy K p d b hp hbp (strandBasis K p d b (α, S)) =
      if hmem : i₀ ∈ S.1 then 0
      else
        strandBasis K p d (b + 1)
          (strandSubOne hbp α i₀ (strandMultiDeg_min_alpha_pos hp (le_of_lt hbp) α S hmem),
           powersetInsert S hmem) := by
  intro i₀
  rw [strandKappaHomotopy, Basis.constr_basis]

private lemma strandKappaHomotopy_basis_of_mem {p d b : ℕ} (hp : 1 ≤ p) (hbp : b < p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) {i₀ : Fin d}
    (hi₀ : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S) = i₀)
    (hmem : i₀ ∈ S.1) :
    strandKappaHomotopy K p d b hp hbp (strandBasis K p d b (α, S)) = 0 := by
  rw [strandKappaHomotopy_basis]
  have hmem' : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S) ∈ S.1 := hi₀ ▸ hmem
  simp only [hmem', ↓reduceDIte]

private lemma strandKappaHomotopy_basis_of_notMem {p d b : ℕ} (hp : 1 ≤ p) (hbp : b < p)
    (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
    (S : Set.powersetCard (Fin d) b) {i₀ : Fin d}
    (hi₀ : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S) = i₀)
    (hnot : i₀ ∉ S.1) (hpos : 0 < (α.1 i₀).1) :
    strandKappaHomotopy K p d b hp hbp (strandBasis K p d b (α, S)) =
      strandBasis K p d (b + 1) (strandSubOne hbp α i₀ hpos, powersetInsert S hnot) := by
  rw [strandKappaHomotopy_basis]
  have hnot' : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
      (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S) ∉ S.1 := hi₀ ▸ hnot
  simp only [hnot', ↓reduceDIte]
  congr 1; apply Prod.ext
  · apply Subtype.ext; funext i; apply Fin.ext; simp [strandSubOne, hi₀]
  · apply Subtype.ext; simp [powersetInsert, hi₀]

private lemma strandMultiDeg_min_congr {p d b₁ b₂ : ℕ} (hp : 1 ≤ p)
    (hb₁ : b₁ ≤ p) (hb₂ : b₂ ≤ p)
    (α₁ : {α : Fin d → Fin (p - b₁ + 1) // ∑ i : Fin d, (α i).1 = p - b₁})
    (S₁ : Set.powersetCard (Fin d) b₁)
    (α₂ : {α : Fin d → Fin (p - b₂ + 1) // ∑ i : Fin d, (α i).1 = p - b₂})
    (S₂ : Set.powersetCard (Fin d) b₂)
    (heq : ∀ i, strandMultiDeg α₁ S₁ i = strandMultiDeg α₂ S₂ i) :
    (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α₁ S₁ i).min'
        (strandMultiDeg_supp_nonempty hp hb₁ α₁ S₁) =
      (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α₂ S₂ i).min'
        (strandMultiDeg_supp_nonempty hp hb₂ α₂ S₂) := by
  congr 1; ext i; simp [heq i]

private lemma strandKappa_homotopy_zero (p d : ℕ) (hp : 1 ≤ p) :
    (strandKappa K p d 1 le_rfl hp).comp (strandKappaHomotopy K p d 0 hp hp) = LinearMap.id := by
  apply (strandBasis K p d 0).ext; rintro ⟨α, S⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  have hS_empty : S.1 = ∅ := Finset.card_eq_zero.mp (powersetCard_card S)
  set i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
    (strandMultiDeg_supp_nonempty hp (Nat.zero_le p) α S)
  have hnot : i₀ ∉ S.1 := by rw [hS_empty]; exact Finset.notMem_empty i₀
  have hpos : 0 < (α.1 i₀).1 := strandMultiDeg_min_alpha_pos hp (Nat.zero_le p) α S hnot
  rw [strandKappaHomotopy_basis_of_notMem K hp hp α S (rfl : _ = i₀) hnot hpos]
  have hid : degPStrandCongr K (p := p) (d := d) (Nat.add_sub_cancel 0 1) =
      LinearEquiv.refl K _ := rfl
  have hkap := strandKappa_basis_succ K p d 0 hp
    (strandSubOne hp α i₀ hpos) (powersetInsert S hnot)
  rw [hid, LinearEquiv.refl_apply] at hkap
  rw [hkap, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  have he0 : Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) (0 : Fin 1) = i₀ := by
    have hm : Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) (0 : Fin 1) ∈
        insert i₀ S.1 := orderEmb_mem (powersetInsert S hnot) (0 : Fin 1)
    simpa [hS_empty] using hm
  congr 1; apply Prod.ext
  · apply Subtype.ext; funext i; apply Fin.ext
    simp only [strandAddOne, strandSubOne, he0]
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte]; omega
    · simp [hi]
  · apply Subtype.ext
    change (insert i₀ S.1).erase
      (Set.powersetCard.ofFinEmbEquiv.symm (powersetInsert S hnot) (0 : Fin 1)) = S.1
    rw [he0, hS_empty]; simp

private lemma strandKappa_homotopy_mid (p d b : ℕ) (hp : 1 ≤ p) (hb : 1 ≤ b) (hbp : b < p) :
    ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
        ((strandKappa K p d (b + 1) (by omega) hbp).comp (strandKappaHomotopy K p d b hp hbp))) +
      ((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
        ((strandKappaHomotopy K p d (b - 1) hp (by omega)).comp
          (strandKappa K p d b hb (le_of_lt hbp)))) = LinearMap.id := by
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  apply (strandBasis K p d (r + 1)).ext; rintro ⟨α, S⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  set i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
    (strandMultiDeg_supp_nonempty hp (le_of_lt hbp) α S)
  have hle_S : ∀ x ∈ S.1, i₀ ≤ x := fun x hx ↦
    Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
      simp only [strandMultiDeg, hx, ↓reduceIte]; omega⟩)
  let eS := Set.powersetCard.ofFinEmbEquiv.symm S
  have hkap_term : degPStrandCongr K (Nat.sub_add_cancel hb)
      (strandKappaHomotopy K p d (r + 1 - 1) hp (by omega)
        (strandKappa K p d (r + 1) hb (le_of_lt hbp) (strandBasis K p d (r + 1) (α, S)))) =
      strandKappaHomotopy K p d r hp (by omega)
        (degPStrandCongr K (Nat.add_sub_cancel r 1)
          (strandKappa K p d (r + 1) hb (le_of_lt hbp) (strandBasis K p d (r + 1) (α, S)))) :=
    rfl
  rw [hkap_term, strandKappa_basis_succ K p d r (le_of_lt hbp) α S, map_sum]
  by_cases hmem : i₀ ∈ S.1
  · rw [strandKappaHomotopy_basis_of_mem K hp hbp α S rfl hmem, map_zero, map_zero, zero_add]
    have he0 : Set.powersetCard.ofFinEmbEquiv.symm S 0 = i₀ := by
      have hle0 : i₀ ≤ eS 0 := hle_S (eS 0) (orderEmb_mem S 0)
      obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hmem
      exact le_antisymm (ht₀ ▸ eS.monotone (Fin.zero_le t₀)) hle0
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [Fin.val_zero, pow_zero, one_smul]
      have hmin0 : (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg (strandAddOne (le_of_lt hbp) α (eS 0))
              (powersetErase S (orderEmb_mem S 0)) i).min'
          (strandMultiDeg_supp_nonempty hp (by omega) _ _) = i₀ :=
        strandMultiDeg_min_congr hp (by omega) (le_of_lt hbp) _ _ α S
          (strandMultiDeg_addOne_erase (le_of_lt hbp) α S (orderEmb_mem S 0))
      have hnot0 : i₀ ∉ (powersetErase S (orderEmb_mem S 0)).1 := by
        simp only [powersetErase, he0]; exact Finset.notMem_erase i₀ S.1
      have hpos0 : 0 < ((strandAddOne (le_of_lt hbp) α (eS 0)).1 i₀).1 := by
        simp only [strandAddOne, eS, he0, ↓reduceIte]; omega
      rw [strandKappaHomotopy_basis_of_notMem K hp (by omega) _ _ hmin0 hnot0 hpos0]
      congr 1; apply Prod.ext
      · apply Subtype.ext; funext i; apply Fin.ext
        simp only [strandSubOne, strandAddOne, eS, he0]
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; omega
        · simp [hi]
      · apply Subtype.ext; simp only [powersetInsert, powersetErase, he0, Finset.insert_erase hmem]
    · intro t _ ht0
      have hmint := strandMultiDeg_min_congr hp (by omega) (le_of_lt hbp) _ _ α S
        (strandMultiDeg_addOne_erase (le_of_lt hbp) α S (orderEmb_mem S t))
      have hmemt : i₀ ∈ (powersetErase S (orderEmb_mem S t)).1 :=
        Finset.mem_erase.mpr ⟨fun h ↦ ht0 (eS.injective (h.symm.trans he0.symm)), hmem⟩
      rw [map_smul, strandKappaHomotopy_basis_of_mem K hp (by omega) _ _ hmint hmemt, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hpos : 0 < (α.1 i₀).1 := strandMultiDeg_min_alpha_pos hp (le_of_lt hbp) α S hmem
    rw [strandKappaHomotopy_basis_of_notMem K hp hbp α S (rfl : _ = i₀) hmem hpos]
    rw [strandKappa_basis_succ K p d (r + 1) hbp]
    have hlt_S : ∀ x ∈ S.1, i₀ < x := fun x hx ↦
      lt_of_le_of_ne (hle_S x hx) (fun h ↦ hmem (h ▸ hx))
    let S' : Set.powersetCard (Fin d) (r + 2) := powersetInsert S hmem
    have heS' : ∀ t : Fin (r + 2),
        Set.powersetCard.ofFinEmbEquiv.symm S' t = Fin.cons (α := fun _ ↦ Fin d) i₀ eS t :=
      fun t ↦ by
        have hcard : (insert i₀ S.1).card = r + 2 := by
          rw [Finset.card_insert_of_notMem hmem, powersetCard_card S]
        have hmem' : ∀ u : Fin (r + 2), Fin.cons (α := fun _ ↦ Fin d) i₀ eS u ∈ insert i₀ S.1 :=
          fun u ↦ Fin.cases (Finset.mem_insert_self i₀ S.1)
            (fun s ↦ Finset.mem_insert_of_mem (orderEmb_mem S s)) u
        have hmono : StrictMono (Fin.cons (α := fun _ ↦ Fin d) i₀ eS) := by
          intro a c
          refine Fin.cases ?_ (fun a' ↦ ?_) a
          · refine Fin.cases (fun hac ↦ (lt_irrefl _ hac).elim) (fun c' _ ↦ ?_) c
            exact hlt_S (eS c') (orderEmb_mem S c')
          · refine Fin.cases (fun hac ↦ absurd hac (by simp)) (fun c' hac ↦ ?_) c
            exact eS.strictMono (Fin.succ_lt_succ_iff.mp hac)
        rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
        exact (congrFun (Finset.orderEmbOfFin_unique (s := insert i₀ S.1)
          hcard hmem' hmono) t).symm
    rw [Fin.sum_univ_succ]
    have hterm0 : ((-1 : K) ^ (0 : Fin (r + 2)).1) •
        strandBasis K p d (r + 1)
          (strandAddOne hbp (strandSubOne hbp α i₀ hpos)
            (Set.powersetCard.ofFinEmbEquiv.symm S' 0),
           powersetErase S' (orderEmb_mem S' 0)) =
        strandBasis K p d (r + 1) (α, S) := by
      simp only [Fin.val_zero, pow_zero, one_smul]
      congr 1; apply Prod.ext
      · apply Subtype.ext; funext i; apply Fin.ext
        simp only [strandAddOne, strandSubOne, heS' 0, Fin.cons_zero]
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; omega
        · simp [hi]
      · apply Subtype.ext
        change S'.1.erase (Set.powersetCard.ofFinEmbEquiv.symm S' 0) = S.1
        rw [heS' 0, Fin.cons_zero]
        exact Finset.erase_insert hmem
    rw [hterm0, add_assoc]
    suffices hcancel : (∑ t : Fin (r + 1), ((-1 : K) ^ t.succ.1) •
          strandBasis K p d (r + 1)
            (strandAddOne hbp (strandSubOne hbp α i₀ hpos)
              (Set.powersetCard.ofFinEmbEquiv.symm S' t.succ),
             powersetErase S' (orderEmb_mem S' t.succ))) +
        (∑ t : Fin (r + 1), strandKappaHomotopy K p d r hp (by omega)
          (((-1 : K) ^ t.1) • strandBasis K p d r
            (strandAddOne (le_of_lt hbp) α (eS t),
             powersetErase S (orderEmb_mem S t)))) = 0 by
      rw [hcancel, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hmint : (Finset.univ.filter fun i : Fin d ↦
          0 < strandMultiDeg (strandAddOne (le_of_lt hbp) α (eS t))
            (powersetErase S (orderEmb_mem S t)) i).min'
        (strandMultiDeg_supp_nonempty hp (by omega) _ _) = i₀ :=
      strandMultiDeg_min_congr hp (by omega) (le_of_lt hbp) _ _ α S
        (strandMultiDeg_addOne_erase (le_of_lt hbp) α S (orderEmb_mem S t))
    have hne_t : eS t ≠ i₀ := ne_of_gt (hlt_S (eS t) (orderEmb_mem S t))
    have hnot_t : i₀ ∉ (powersetErase S (orderEmb_mem S t)).1 :=
      fun h ↦ hmem (Finset.mem_of_mem_erase h)
    have hpos_t : 0 < ((strandAddOne (le_of_lt hbp) α (eS t)).1 i₀).1 := by
      simp only [strandAddOne]; omega
    rw [map_smul, strandKappaHomotopy_basis_of_notMem K hp (by omega) _ _ hmint hnot_t hpos_t]
    have hbase_eq :
        strandBasis K p d (r + 1)
          (strandAddOne hbp (strandSubOne hbp α i₀ hpos)
            (Set.powersetCard.ofFinEmbEquiv.symm S' t.succ),
           powersetErase S' (orderEmb_mem S' t.succ)) =
        strandBasis K p d (r + 1)
          (strandSubOne (by omega) (strandAddOne (le_of_lt hbp) α (eS t)) i₀ hpos_t,
           powersetInsert (powersetErase S (orderEmb_mem S t)) hnot_t) := by
      congr 1; apply Prod.ext
      · apply Subtype.ext; funext i; apply Fin.ext
        simp only [strandAddOne, strandSubOne, heS' t.succ, Fin.cons_succ]
        by_cases hi1 : i = i₀
        · subst hi1; simp only [↓reduceIte, hne_t.symm]; omega
        · by_cases hi2 : i = eS t
          · subst hi2; simp [hi1]
          · simp [hi1, hi2]
      · apply Subtype.ext
        change S'.1.erase (Set.powersetCard.ofFinEmbEquiv.symm S' t.succ) =
          insert i₀ (S.1.erase (eS t))
        rw [heS' t.succ, Fin.cons_succ]
        exact Finset.erase_insert_of_ne hne_t.symm
    rw [hbase_eq, ← add_smul, Fin.val_succ, pow_succ]
    have h0 : (-1 : K) ^ t.1 * -1 + (-1 : K) ^ t.1 = 0 := by ring
    rw [h0, zero_smul]

private lemma strandKappa_homotopy_top (p d : ℕ) (hp : 1 ≤ p) :
    (degPStrandCongr K (Nat.sub_add_cancel hp)).toLinearMap.comp
        ((strandKappaHomotopy K p d (p - 1) hp (by omega)).comp
          (strandKappa K p d p hp le_rfl)) = LinearMap.id := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  apply (strandBasis K (r + 1) d (r + 1)).ext; rintro ⟨α, S⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  set i₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i).min'
    (strandMultiDeg_supp_nonempty hp le_rfl α S)
  have hα0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ by
    have hle : (α.1 i).1 ≤ ∑ j : Fin d, (α.1 j).1 :=
      Finset.single_le_sum (f := fun j : Fin d ↦ (α.1 j).1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    have hs := α.2; simp at hs; omega
  have hmem : i₀ ∈ S.1 := by
    have hm := Finset.min'_mem _ (strandMultiDeg_supp_nonempty hp le_rfl α S)
    rw [Finset.mem_filter] at hm
    have hpos : 0 < (α.1 i₀).1 + if i₀ ∈ S.1 then 1 else 0 := hm.2
    rw [hα0 i₀, zero_add] at hpos
    by_contra hnot; simp [hnot] at hpos
  have hle_S : ∀ x ∈ S.1, i₀ ≤ x := fun x hx ↦
    Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
      simp only [strandMultiDeg, hx, ↓reduceIte]; omega⟩)
  let eS := Set.powersetCard.ofFinEmbEquiv.symm S
  have he0 : Set.powersetCard.ofFinEmbEquiv.symm S 0 = i₀ := by
    have hle0 : i₀ ≤ eS 0 := hle_S (eS 0) (orderEmb_mem S 0)
    obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hmem
    exact le_antisymm (ht₀ ▸ eS.monotone (Fin.zero_le t₀)) hle0
  change strandKappaHomotopy K (r + 1) d r hp (Nat.lt_succ_self r)
    (degPStrandCongr K (Nat.add_sub_cancel r 1)
      (strandKappa K (r + 1) d (r + 1) hp le_rfl (strandBasis K (r + 1) d (r + 1) (α, S)))) = _
  rw [strandKappa_basis_succ K (r + 1) d r (Nat.lt_succ_self r) α S, map_sum]
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp only [Fin.val_zero, pow_zero, one_smul]
    have hmin0 : (Finset.univ.filter fun i : Fin d ↦
          0 < strandMultiDeg (strandAddOne (Nat.lt_succ_self r) α (eS 0))
            (powersetErase S (orderEmb_mem S 0)) i).min'
        (strandMultiDeg_supp_nonempty hp (by omega) _ _) = i₀ :=
      strandMultiDeg_min_congr hp (by omega) le_rfl _ _ α S
        (strandMultiDeg_addOne_erase (Nat.lt_succ_self r) α S (orderEmb_mem S 0))
    have hnot0 : i₀ ∉ (powersetErase S (orderEmb_mem S 0)).1 := by
      simp only [powersetErase, he0]; exact Finset.notMem_erase i₀ S.1
    have hpos0 : 0 < ((strandAddOne (Nat.lt_succ_self r) α (eS 0)).1 i₀).1 := by
      simp only [strandAddOne, eS, he0, ↓reduceIte]; omega
    rw [strandKappaHomotopy_basis_of_notMem K hp (Nat.lt_succ_self r) _ _ hmin0 hnot0 hpos0]
    congr 1; apply Prod.ext
    · apply Subtype.ext; funext i; apply Fin.ext
      simp only [strandSubOne, strandAddOne, eS, he0]
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte]; omega
      · simp [hi]
    · apply Subtype.ext; simp only [powersetInsert, powersetErase, he0, Finset.insert_erase hmem]
  · intro t _ ht0
    have hmint := strandMultiDeg_min_congr hp (by omega) le_rfl _ _ α S
      (strandMultiDeg_addOne_erase (Nat.lt_succ_self r) α S (orderEmb_mem S t))
    have hmemt : i₀ ∈ (powersetErase S (orderEmb_mem S t)).1 :=
      Finset.mem_erase.mpr ⟨fun h ↦ ht0 (eS.injective (h.symm.trans he0.symm)), hmem⟩
    rw [map_smul, strandKappaHomotopy_basis_of_mem K hp (Nat.lt_succ_self r) _ _ hmint hmemt,
      smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma strandKappa_homotopy_eq_id (p d : ℕ) (hp : 1 ≤ p) :
    ((strandKappa K p d 1 le_rfl hp).comp (strandKappaHomotopy K p d 0 hp hp) = LinearMap.id) ∧
    (∀ b (hb : 1 ≤ b) (hbp : b < p),
      ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
          ((strandKappa K p d (b + 1) (by omega) hbp).comp (strandKappaHomotopy K p d b hp hbp))) +
        ((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
          ((strandKappaHomotopy K p d (b - 1) hp (by omega)).comp
            (strandKappa K p d b hb (le_of_lt hbp)))) = LinearMap.id) ∧
    ((degPStrandCongr K (Nat.sub_add_cancel hp)).toLinearMap.comp
        ((strandKappaHomotopy K p d (p - 1) hp (by omega)).comp
          (strandKappa K p d p hp le_rfl)) = LinearMap.id) :=
  ⟨strandKappa_homotopy_zero K p d hp,
   fun b hb hbp ↦ strandKappa_homotopy_mid K p d b hp hb hbp,
   strandKappa_homotopy_top K p d hp⟩

private lemma extContract_strandWedgeE_zero (d : ℕ) (j₀ j : Fin d) (ω : ⋀[K]^0 (Fin d → K)) :
    extContract (LinearMap.proj j₀) 0 (strandWedgeE K d 0 j ω) =
      if j = j₀ then ω else 0 := by
  let L₁ : (⋀[K]^0 (Fin d → K)) →ₗ[K] (⋀[K]^0 (Fin d → K)) :=
    (extContract (LinearMap.proj j₀) 0).comp (strandWedgeE K d 0 j)
  let L₂ : (⋀[K]^0 (Fin d → K)) →ₗ[K] (⋀[K]^0 (Fin d → K)) :=
    if j = j₀ then LinearMap.id else 0
  have hL : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      strandWedgeE_ιMulti, extContract_ιMulti, LinearMap.proj_apply]
    change ∑ i : Fin 1, ((-1 : K) ^ i.1 *
        Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v i j₀) •
        exteriorPower.ιMulti K 0
          (Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v ∘ i.succAbove) = _
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero]
    have hv : Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v ∘
        (0 : Fin 1).succAbove = v := funext fun t ↦ t.elim0
    rw [hv]
    by_cases h : j = j₀
    · subst h; simp
    · simp [h]
  have := LinearMap.congr_fun hL ω
  by_cases h : j = j₀ <;> simpa [L₁, L₂, h] using this

private lemma extContract_strandWedgeE_succ (d r : ℕ) (j₀ j : Fin d)
    (ω : ⋀[K]^(r + 1) (Fin d → K)) :
    extContract (LinearMap.proj j₀) (r + 1) (strandWedgeE K d (r + 1) j ω) =
      (if j = j₀ then ω else 0) -
        strandWedgeE K d r j (extContract (LinearMap.proj j₀) r ω) := by
  let L₁ : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] (⋀[K]^(r + 1) (Fin d → K)) :=
    (extContract (LinearMap.proj j₀) (r + 1)).comp (strandWedgeE K d (r + 1) j)
  let L₂ : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] (⋀[K]^(r + 1) (Fin d → K)) :=
    (if j = j₀ then LinearMap.id else 0) -
      (strandWedgeE K d r j).comp (extContract (LinearMap.proj j₀) r)
  have hL : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, strandWedgeE_ιMulti, extContract_ιMulti, LinearMap.proj_apply]
    rw [Fin.sum_univ_succ, map_sum]
    simp_rw [map_smul, strandWedgeE_ιMulti]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
    have h0 : ((Pi.single j (1 : K) : Fin d → K) j₀) •
        exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) v ∘ (0 : Fin (r + 2)).succAbove) =
        (if j = j₀ then LinearMap.id else (0 : Module.End K _))
          (exteriorPower.ιMulti K (r + 1) v) := by
      have hv0 : Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K)) v ∘
          (0 : Fin (r + 2)).succAbove = v := funext fun _ ↦ rfl
      rw [hv0]
      by_cases h : j = j₀
      · subst h; simp
      · simp [h]
    rw [h0, sub_eq_add_neg]; congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [pow_succ, show (-1 : K) ^ t.1 * -1 * v t j₀ = -((-1 : K) ^ t.1 * v t j₀) by ring,
      neg_smul]
    congr 2; congr 1; funext s
    refine Fin.cases rfl (fun s' ↦ by simp [Fin.succ_succAbove_succ]) s
  have := LinearMap.congr_fun hL ω
  by_cases h : j = j₀ <;> simpa [L₁, L₂, h] using this

private lemma strandWedgeE_extContract_extBasis {d r : ℕ} (j₀ : Fin d)
    (S : Set.powersetCard (Fin d) (r + 1)) :
    strandWedgeE K d r j₀ (extContract (LinearMap.proj j₀) r
        ((Pi.basisFun K (Fin d)).exteriorPower (r + 1) S)) =
      if j₀ ∈ S.1 then (Pi.basisFun K (Fin d)).exteriorPower (r + 1) S else 0 := by
  let eS := Set.powersetCard.ofFinEmbEquiv.symm S
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, extContract_ιMulti, map_sum]
  by_cases hmem : j₀ ∈ S.1
  · simp only [hmem, ↓reduceIte]
    obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hmem
    rw [Finset.sum_eq_single t₀]
    · simp only [Function.comp_apply, Pi.basisFun_apply, LinearMap.proj_apply, ht₀,
        Pi.single_eq_same, mul_one, map_smul, strandWedgeE_ιMulti]
      have hcons : Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j₀ (1 : K))
          ((Pi.basisFun K (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm S) ∘ t₀.succAbove) =
          Fin.cons (α := fun _ ↦ Fin d → K)
            ((Pi.basisFun K (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm S) t₀)
            ((Pi.basisFun K (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm S) ∘ t₀.succAbove) := by
        funext u; refine Fin.cases (by simp [ht₀, Pi.basisFun_apply]) (fun _ ↦ rfl) u
      rw [hcons, ιMulti_cons_succAbove K (Pi.basisFun K (Fin d) ∘ eS) t₀, smul_smul, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    · intro t _ hne
      have hne' : Set.powersetCard.ofFinEmbEquiv.symm S t ≠ j₀ :=
        fun h ↦ hne ((Set.powersetCard.ofFinEmbEquiv.symm S).injective (h.trans ht₀.symm))
      simp [Pi.basisFun_apply, Pi.single_eq_of_ne hne'.symm]
    · intro h; exact (h (Finset.mem_univ t₀)).elim
  · simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hne : Set.powersetCard.ofFinEmbEquiv.symm S t ≠ j₀ :=
      fun h ↦ hmem (h ▸ orderEmb_mem S t)
    simp [Pi.basisFun_apply, Pi.single_eq_of_ne hne.symm]

/-- Global de Rham contraction step `H_{j₀} : N_{r + 1} →ₗ N_r`, sending
`f ⊗ ω ↦ (X_{j₀} * f) ⊗ ι_{e_{j₀}^*}(ω)`. -/
private noncomputable def strandDiffContractStep (p d r : ℕ) (hrp : r < p) (j₀ : Fin d) :
    DegPStrand K p d (r + 1) →ₗ[K] DegPStrand K p d r :=
  let mulX : PolyDeg K d (p - (r + 1)) →ₗ[K] PolyDeg K d (p - r) :=
    (LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
      (show p - (r + 1) + 1 = p - r by omega))).toLinearMap.comp
      ((polyDegMul K d (p - (r + 1)) 1).flip
        ⟨MvPolynomial.X j₀,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K j₀)⟩)
  TensorProduct.map mulX (extContract (LinearMap.proj j₀) r)

private lemma strandDiff_anticomm_contractStep (p d : ℕ) (j₀ : Fin d) :
    (∀ (hp : 0 < p) (α : {α : Fin d → Fin (p + 1) // ∑ i : Fin d, (α i).1 = p})
      (S : Set.powersetCard (Fin d) 0),
      strandDiffContractStep K p d 0 hp j₀
        (strandDiff K p d 0 hp (strandBasis K p d 0 (α, S))) =
      ((strandMultiDeg α S j₀ : ℕ) : K) • strandBasis K p d 0 (α, S)) ∧
    (∀ (r : ℕ) (hrp : r + 1 < p)
      (α : {α : Fin d → Fin (p - (r + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (r + 1)})
      (S : Set.powersetCard (Fin d) (r + 1)),
      strandDiff K p d r (by omega)
        (strandDiffContractStep K p d r (by omega) j₀ (strandBasis K p d (r + 1) (α, S))) +
      strandDiffContractStep K p d (r + 1) hrp j₀
        (strandDiff K p d (r + 1) hrp (strandBasis K p d (r + 1) (α, S))) =
      ((strandMultiDeg α S j₀ : ℕ) : K) • strandBasis K p d (r + 1) (α, S)) ∧
    (∀ (hp : 1 ≤ p)
      (α : {α : Fin d → Fin (p - p + 1) // ∑ i : Fin d, (α i).1 = p - p})
      (S : Set.powersetCard (Fin d) p),
      degPStrandCongr K (Nat.sub_add_cancel hp)
        (strandDiff K p d (p - 1) (by omega)
          (strandDiffContractStep K p d (p - 1) (by omega) j₀
            ((degPStrandCongr K (Nat.sub_add_cancel hp).symm) (strandBasis K p d p (α, S))))) =
      ((strandMultiDeg α S j₀ : ℕ) : K) • strandBasis K p d p (α, S)) := by
  have hpderiv_mon : ∀ (n : ℕ) (α : {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n})
      (j : Fin d),
      MvPolynomial.pderiv j (polyDegBasis K d n α).1 * MvPolynomial.X j =
        ((α.1 j).1 : K) • (polyDegBasis K d n α).1 := fun n α j ↦ by
    rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]
    by_cases h0 : (α.1 j).1 = 0
    · simp [h0]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hexp :
          (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) -
              Finsupp.single j 1 + Finsupp.single j 1 =
            Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1 := by
        ext i
        by_cases hij : j = i
        · subst hij
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          change (α.1 j).1 - 1 + 1 = (α.1 j).1
          omega
        · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
      rw [hexp]; simp
  have hleibniz_X : ∀ (f : MvPolynomial (Fin d) K) (j : Fin d),
      MvPolynomial.pderiv j (f * MvPolynomial.X j₀) =
        MvPolynomial.pderiv j f * MvPolynomial.X j₀ + (if j = j₀ then f else 0) := fun f j ↦ by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    by_cases h : j = j₀
    · subst h; simp
    · simp [h]
  refine ⟨?_, ?_, ?_⟩
  · intro hp α S
    have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp (powersetCard_card S)
    rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    simp only [TensorProduct.map_tmul, strandDiffContractStep, extContract_strandWedgeE_zero]
    rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply]
      rw [TensorProduct.smul_tmul']
      congr 1; apply Subtype.ext
      rw [SetLike.val_smul]
      have h0 : strandMultiDeg α S j₀ = (α.1 j₀).1 := by simp [strandMultiDeg, hS0]
      rw [h0]
      exact hpderiv_mon p α j₀
    · intro j _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  · intro r hrp α S
    rw [strandBasis_apply]
    simp only [strandDiff, strandDiffContractStep, LinearMap.coe_sum, Finset.sum_apply,
      TensorProduct.map_tmul, LinearMap.comp_apply, map_sum, extContract_strandWedgeE_succ,
      TensorProduct.tmul_sub, Finset.sum_sub_distrib]
    have hfirst : ∀ j : Fin d,
        strandPderiv K p d r j
          ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
            (show p - (r + 1) + 1 = p - r by omega))).toLinearMap
            ((polyDegMul K d (p - (r + 1)) 1).flip
              ⟨MvPolynomial.X j₀, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_X K j₀)⟩
              (polyDegBasis K d (p - (r + 1)) α))) =
        ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
          (show p - (r + 2) + 1 = p - (r + 1) by omega))).toLinearMap
          ((polyDegMul K d (p - (r + 2)) 1).flip
            ⟨MvPolynomial.X j₀, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X K j₀)⟩
            (strandPderiv K p d (r + 1) j (polyDegBasis K d (p - (r + 1)) α)))) +
        (if j = j₀ then polyDegBasis K d (p - (r + 1)) α else 0) := fun j ↦ Subtype.ext <| by
      rw [Submodule.coe_add]
      change MvPolynomial.pderiv j ((polyDegBasis K d (p - (r + 1)) α).1 * MvPolynomial.X j₀) =
        MvPolynomial.pderiv j (polyDegBasis K d (p - (r + 1)) α).1 * MvPolynomial.X j₀ +
        (if j = j₀ then polyDegBasis K d (p - (r + 1)) α else 0 : PolyDeg K d (p - (r + 1))).1
      rw [hleibniz_X]
      congr 1; split_ifs <;> rfl
    simp_rw [hfirst, TensorProduct.add_tmul, Finset.sum_add_distrib]
    have hdiag1 : (∑ j : Fin d, (if j = j₀ then polyDegBasis K d (p - (r + 1)) α else 0) ⊗ₜ[K]
        strandWedgeE K d r j (extContract (LinearMap.proj j₀) r
          ((Pi.basisFun K (Fin d)).exteriorPower (r + 1) S))) =
        (if j₀ ∈ S.1 then (1 : K) else 0) • strandBasis K p d (r + 1) (α, S) := by
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, strandWedgeE_extContract_extBasis, strandBasis_apply]
        split_ifs <;> simp
      · intro j _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    have hdiag2 : (∑ j : Fin d,
        ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
          (show p - (r + 2) + 1 = p - (r + 1) by omega))).toLinearMap
          ((polyDegMul K d (p - (r + 2)) 1).flip
            ⟨MvPolynomial.X j₀, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X K j₀)⟩
            (strandPderiv K p d (r + 1) j (polyDegBasis K d (p - (r + 1)) α)))) ⊗ₜ[K]
          (if j = j₀ then (Pi.basisFun K (Fin d)).exteriorPower (r + 1) S else 0)) =
        ((α.1 j₀).1 : K) • strandBasis K p d (r + 1) (α, S) := by
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, strandBasis_apply, TensorProduct.smul_tmul']
        congr 1; apply Subtype.ext; rw [SetLike.val_smul]
        exact hpderiv_mon (p - (r + 1)) α j₀
      · intro j _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    rw [hdiag1, hdiag2]
    have hcancel : ∀ a b c : DegPStrand K p d (r + 1), (a + b) + (c - a) = c + b :=
      fun a b c ↦ by abel
    rw [hcancel, ← add_smul, strandBasis_apply]
    congr 1
    simp only [strandMultiDeg, Nat.cast_add]
    split_ifs <;> simp
  · intro hp α S
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
    have hα0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ by
      have hle : (α.1 i).1 ≤ ∑ j : Fin d, (α.1 j).1 :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (α.1 j).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      have hs := α.2; simp at hs; omega
    have hα_val : (polyDegBasis K d (r + 1 - (r + 1)) α).1 = 1 := by
      rw [polyDegBasis_val]
      have h0 : (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) = 0 := by
        ext i; simp [hα0 i]
      rw [h0]; rfl
    change strandDiff K (r + 1) d r (Nat.lt_succ_self r)
      (strandDiffContractStep K (r + 1) d r (Nat.lt_succ_self r) j₀
        (strandBasis K (r + 1) d (r + 1) (α, S))) = _
    rw [strandBasis_apply, strandDiff, strandDiffContractStep, LinearMap.coe_sum, Finset.sum_apply,
      TensorProduct.map_tmul]
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply]
    have hpd : ∀ j : Fin d,
        strandPderiv K (r + 1) d r j
          ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
            (show r + 1 - (r + 1) + 1 = r + 1 - r by omega))).toLinearMap
            ((polyDegMul K d (r + 1 - (r + 1)) 1).flip
              ⟨MvPolynomial.X j₀, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_X K j₀)⟩
              (polyDegBasis K d (r + 1 - (r + 1)) α))) =
        if j = j₀ then polyDegBasis K d (r + 1 - (r + 1)) α else 0 := fun j ↦ Subtype.ext <| by
      change MvPolynomial.pderiv j ((polyDegBasis K d (r + 1 - (r + 1)) α).1 * MvPolynomial.X j₀) =
        (if j = j₀ then polyDegBasis K d (r + 1 - (r + 1)) α else 0 :
          PolyDeg K d (r + 1 - (r + 1))).1
      rw [hα_val, one_mul, MvPolynomial.pderiv_X]
      by_cases h : j = j₀
      · subst h; simp [hα_val]
      · simp [h]
    simp_rw [hpd]
    rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, strandWedgeE_extContract_extBasis, strandMultiDeg, hα0, zero_add]
      split_ifs <;> simp
    · intro j _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ j₀)).elim

/-- Cartier / de Rham contracting homotopy `h_d : N_b →ₗ N_{b - 1}` (`1 ≤ b ≤ p`) in char `p`,
vanishing on pure `p`-th power multi-degrees `μ = p • δ_i` and inverting `d` on all others. -/
private noncomputable def strandDiffHomotopy (p d r : ℕ) [Fact p.Prime] [CharP K p] (hrp : r < p) :
    DegPStrand K p d (r + 1) →ₗ[K] DegPStrand K p d r :=
  (strandBasis K p d (r + 1)).constr K fun ⟨α, S⟩ ↦
    let A := Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p
    if hA : A.Nonempty then
      let j₀ := A.min' hA
      ((strandMultiDeg α S j₀ : K)⁻¹) •
        strandDiffContractStep K p d r hrp j₀ (strandBasis K p d (r + 1) (α, S))
    else 0

private lemma strandDiff_preserves_multiDeg_homotopy (p d : ℕ) [Fact p.Prime] [CharP K p] :
    (∀ (α : {α : Fin d → Fin (p + 1) // ∑ i : Fin d, (α i).1 = p})
      (S : Set.powersetCard (Fin d) 0),
      (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty →
      strandDiffHomotopy K p d 0 (Fact.out : p.Prime).pos
        (strandDiff K p d 0 (Fact.out : p.Prime).pos (strandBasis K p d 0 (α, S))) =
      strandBasis K p d 0 (α, S)) ∧
    (∀ (r : ℕ) (hrp : r + 1 < p)
      (α : {α : Fin d → Fin (p - (r + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (r + 1)})
      (S : Set.powersetCard (Fin d) (r + 1)),
      (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty →
      strandDiff K p d r (by omega)
        (strandDiffHomotopy K p d r (by omega) (strandBasis K p d (r + 1) (α, S))) +
      strandDiffHomotopy K p d (r + 1) hrp
        (strandDiff K p d (r + 1) hrp (strandBasis K p d (r + 1) (α, S))) =
      strandBasis K p d (r + 1) (α, S)) ∧
    (∀ (hp2 : 2 ≤ p)
      (α : {α : Fin d → Fin (p - p + 1) // ∑ i : Fin d, (α i).1 = p - p})
      (S : Set.powersetCard (Fin d) p),
      degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p))
        (strandDiff K p d (p - 1) (by omega)
          (strandDiffHomotopy K p d (p - 1) (by omega)
            ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm)
              (strandBasis K p d p (α, S))))) =
      strandBasis K p d p (α, S)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hcast_ne : ∀ m : ℕ, 0 < m → m < p → (m : K) ≠ 0 := fun m hm1 hm2 h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff K p m).mp h0
    have := Nat.le_of_dvd hm1 hdvd; omega
  have hdiff_on_basis : ∀ (b : ℕ) (hbp : b < p)
      (α : {α : Fin d → Fin (p - b + 1) // ∑ i : Fin d, (α i).1 = p - b})
      (S : Set.powersetCard (Fin d) b)
      (hA : (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty),
      let j₀ := (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).min' hA
      strandDiffHomotopy K p d b hbp (strandDiff K p d b hbp (strandBasis K p d b (α, S))) =
        ((strandMultiDeg α S j₀ : K)⁻¹) •
          strandDiffContractStep K p d b hbp j₀
            (strandDiff K p d b hbp (strandBasis K p d b (α, S))) := by
    intro b hbp α S hA j₀
    rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply, map_sum, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [TensorProduct.map_tmul]
    by_cases hαj : (α.1 j).1 = 0
    · have hpd0 : strandPderiv K p d b j (polyDegBasis K d (p - b) α) = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv j (polyDegBasis K d (p - b) α).1 = 0
        rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]; simp [hαj]
      rw [hpd0, TensorProduct.zero_tmul, map_zero, map_zero, smul_zero]
    · by_cases hjS : j ∈ S.1
      · have hw0 : strandWedgeE K d b j ((Pi.basisFun K (Fin d)).exteriorPower b S) = 0 := by
          let eS := Set.powersetCard.ofFinEmbEquiv.symm S
          obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S hjS
          rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti]
          exact (exteriorPower.ιMulti K (b + 1)).map_eq_zero_of_eq _ (i := 0) (j := t₀.succ)
            (by simp [Pi.basisFun_apply, ht₀]) (Fin.succ_ne_zero t₀).symm
        rw [hw0, TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
      · have hposj : 0 < (α.1 j).1 := Nat.pos_of_ne_zero hαj
        let α' := strandSubOne hbp α j hposj
        have hpd_eq : strandPderiv K p d b j (polyDegBasis K d (p - b) α) =
            ((α.1 j).1 : K) • polyDegBasis K d (p - (b + 1)) α' := Subtype.ext <| by
          change MvPolynomial.pderiv j (polyDegBasis K d (p - b) α).1 =
            ((α.1 j).1 : K) • (polyDegBasis K d (p - (b + 1)) α').1
          rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.pderiv_monomial,
            MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_one]
          have hexp :
              (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) - Finsupp.single j 1 =
                Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α'.1 i).1 := by
            ext i; simp [Finsupp.single_apply, eq_comm, α', strandSubOne]
          rw [hexp]
          change MvPolynomial.monomial _ ((α.1 j).1 : K) = _
          rfl
        let S' : Set.powersetCard (Fin d) (b + 1) := powersetInsert S hjS
        let eS' := Set.powersetCard.ofFinEmbEquiv.symm S'
        obtain ⟨t₀, ht₀⟩ := exists_orderEmbOfFin_eq S' (Finset.mem_insert_self j S.1)
        have hw_eq : strandWedgeE K d b j ((Pi.basisFun K (Fin d)).exteriorPower b S) =
            ((-1 : K) ^ t₀.1) • (Pi.basisFun K (Fin d)).exteriorPower (b + 1) S' := by
          have herase : S'.1.erase (eS' t₀) = S.1 := by
            dsimp only [eS']; rw [ht₀]
            dsimp only [S', powersetInsert]; exact Finset.erase_insert hjS
          have heq_b : exteriorPower.ιMulti K b (fun s ↦ Pi.single (eS' (t₀.succAbove s)) (1 : K)) =
              (Pi.basisFun K (Fin d)).exteriorPower b S := by
            have h1 := extBasis_erase_eq (K := K) S' t₀
            have hS_sub : powersetErase S' (orderEmb_mem S' t₀) = S := Subtype.ext herase
            dsimp only [eS']
            simpa [hS_sub] using h1
          rw [← heq_b, strandWedgeE_ιMulti, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
          have hcons : Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j (1 : K))
              (fun s ↦ Pi.single (eS' (t₀.succAbove s)) 1) =
              Fin.cons (α := fun _ ↦ Fin d → K) ((Pi.basisFun K (Fin d) ∘ eS') t₀)
                ((Pi.basisFun K (Fin d) ∘ eS') ∘ t₀.succAbove) := by
            funext u; refine Fin.cases (by simp [eS', ht₀, Pi.basisFun_apply]) (fun s ↦ by
              simp [Pi.basisFun_apply]) u
          rw [hcons, ιMulti_cons_succAbove K (Pi.basisFun K (Fin d) ∘ eS') t₀]
        rw [hpd_eq, hw_eq, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
          map_smul, map_smul, ← strandBasis_apply K p d (b + 1) α' S']
        have hμ_same : ∀ i : Fin d, strandMultiDeg α' S' i = strandMultiDeg α S i := fun i ↦ by
          simp only [strandMultiDeg, α', strandSubOne, S', powersetInsert, Finset.mem_insert]
          by_cases hij : i = j
          · subst hij; simp [hjS]; omega
          · simp [hij]
        have hA_eq : (Finset.univ.filter fun i : Fin d ↦
              0 < strandMultiDeg α' S' i ∧ strandMultiDeg α' S' i < p) =
            (Finset.univ.filter fun i : Fin d ↦
              0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p) := by
          ext i; simp [hμ_same i]
        have hA' : (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg α' S' i ∧ strandMultiDeg α' S' i < p).Nonempty := by
          rwa [hA_eq]
        rw [strandDiffHomotopy, Basis.constr_basis]
        simp only [hA', ↓reduceDIte]
        have hj0_eq : (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg α' S' i ∧ strandMultiDeg α' S' i < p).min' hA' = j₀ := by
          congr 1
        rw [hj0_eq, hμ_same j₀, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro α S hA
    let j₀ := (Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).min' hA
    have hj₀_mem := Finset.min'_mem _ hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
    rw [hdiff_on_basis 0 hp_pos α S hA,
      (strandDiff_anticomm_contractStep K p d j₀).1 hp_pos α S, smul_smul,
      inv_mul_cancel₀ (hcast_ne _ hj₀_mem.1 hj₀_mem.2), one_smul]
  · intro r hrp α S hA
    let j₀ := (Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).min' hA
    have hj₀_mem := Finset.min'_mem _ hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
    rw [hdiff_on_basis (r + 1) hrp α S hA]
    have hfirst : strandDiffHomotopy K p d r (by omega) (strandBasis K p d (r + 1) (α, S)) =
        ((strandMultiDeg α S j₀ : K)⁻¹) •
          strandDiffContractStep K p d r (by omega) j₀ (strandBasis K p d (r + 1) (α, S)) := by
      rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hA, ↓reduceDIte, j₀]
    rw [hfirst, map_smul, ← smul_add,
      (strandDiff_anticomm_contractStep K p d j₀).2.1 r hrp α S, smul_smul,
      inv_mul_cancel₀ (hcast_ne _ hj₀_mem.1 hj₀_mem.2), one_smul]
  · intro hp2 α S
    have hα0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ by
      have hle : (α.1 i).1 ≤ ∑ j : Fin d, (α.1 j).1 :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (α.1 j).1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      have hs := α.2; simp at hs; omega
    have hA : (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty := by
      have hS_ne : S.1.Nonempty := Finset.card_pos.mp (by rw [powersetCard_card S]; omega)
      obtain ⟨i, hi⟩ := hS_ne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
        simp only [strandMultiDeg, hα0 i, zero_add, hi, ↓reduceIte]; omega⟩⟩
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp_pos).symm⟩
    let j₀ := (Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < m + 1).min' hA
    have hj₀_mem := Finset.min'_mem _ hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀_mem
    change strandDiff K (m + 1) d m (Nat.lt_succ_self m)
      (strandDiffHomotopy K (m + 1) d m (Nat.lt_succ_self m)
        (strandBasis K (m + 1) d (m + 1) (α, S))) = _
    have hfirst : strandDiffHomotopy K (m + 1) d m (Nat.lt_succ_self m)
        (strandBasis K (m + 1) d (m + 1) (α, S)) =
        ((strandMultiDeg α S j₀ : K)⁻¹) •
          strandDiffContractStep K (m + 1) d m (Nat.lt_succ_self m) j₀
            (strandBasis K (m + 1) d (m + 1) (α, S)) := by
      rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hA, ↓reduceDIte, j₀]
    rw [hfirst, map_smul]
    have hstep := (strandDiff_anticomm_contractStep K (m + 1) d j₀).2.2 hp_pos α S
    change strandDiff K (m + 1) d m (Nat.lt_succ_self m)
      (strandDiffContractStep K (m + 1) d m (Nat.lt_succ_self m) j₀
        (strandBasis K (m + 1) d (m + 1) (α, S))) = _ at hstep
    rw [hstep, smul_smul, inv_mul_cancel₀ (hcast_ne _ hj₀_mem.1 hj₀_mem.2), one_smul]

/-- **Koszul exactness, Cartier cohomology, and bicomplex identities on `N_b`**
(`results/half-spin-oddp-cartier-check.md` §§2.1–2.2, `69a5c3c`):
in prime characteristic `p`, on the degree-`p` strand `N_b = S^{p-b}(K^d) ⊗ Λ^b(K^d)`:
1. `κ_b` and `d_b` are `u`-equivariant for every `u : End_K(K^d)`.
2. `κ² = 0`, `d² = 0`, and `dκ + κd = 0` in every degree `b`.
3. Koszul exactness: `ker κ_b = im κ_{b+1}` for `1 ≤ b < p`, `κ_p` is injective, `κ_1` is
   surjective.
4. Cartier cohomology: `ker d_0 = span{X_i^p}` (dimension `d`), `dim (ker d_1 / im d_0) = d`, and
   `ker d_b = im d_{b-1}` for `2 ≤ b < p`, `im d_{p-1} = ⊤`. -/
theorem degPStrand_koszul_and_cartier (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    (∀ b (hb : 1 ≤ b) (hbp : b ≤ p) x,
      strandKappa K p d b hb hbp (strandAct K u b x) =
        strandAct K u (b - 1) (strandKappa K p d b hb hbp x)) ∧
    (∀ b (hbp : b < p) x,
      strandDiff K p d b hbp (strandAct K u b x) =
        strandAct K u (b + 1) (strandDiff K p d b hbp x)) ∧
    (∀ b (hb : 1 ≤ b) (hbp : b < p),
      LinearMap.ker (strandKappa K p d b hb (le_of_lt hbp)) =
        LinearMap.range ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
          (strandKappa K p d (b + 1) (by omega) hbp))) ∧
    (LinearMap.ker (strandKappa K p d p (by have := (Fact.out : p.Prime).pos; omega) (le_refl p)) =
      ⊥) ∧
    (LinearMap.range (strandKappa K p d 1 (le_refl 1) (Fact.out : p.Prime).pos) = ⊤) ∧
    (finrank K (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos)) = d) ∧
    (∀ b (hb : 2 ≤ b) (hbp : b < p),
      LinearMap.ker (strandDiff K p d b hbp) =
        LinearMap.range ((degPStrandCongr K
          (Nat.sub_add_cancel (by omega : 1 ≤ b))).toLinearMap.comp
          (strandDiff K p d (b - 1) (by omega)))) ∧
    (LinearMap.range ((degPStrandCongr K
        (Nat.sub_add_cancel (Fact.out : p.Prime).pos)).toLinearMap.comp
      (strandDiff K p d (p - 1) (by have := (Fact.out : p.Prime).pos; omega))) = ⊤) ∧
    (∀ b (hbp : b < p), strandT K p d b hbp ∘ₗ strandT K p d b hbp = 0) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hkap_hom := strandKappa_homotopy_eq_id K p d hp_pos
  have hdiff_hom := strandDiff_preserves_multiDeg_homotopy K p d
  refine ⟨fun b hb hbp x ↦ strandKappa_equivariant K p d b hb hbp u x,
    fun b hbp x ↦ strandDiff_equivariant K p d b hbp u x, ?_, ?_, ?_, ?_, ?_, ?_,
    fun b hbp ↦ strandT_sq K p d b hbp⟩
  · intro b hb hbp
    apply le_antisymm
    · intro x hx
      have h1 := LinearMap.congr_fun (hkap_hom.2.1 b hb hbp) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.id_apply, LinearMap.mem_ker.mp hx, map_zero, add_zero] at h1
      exact ⟨strandKappaHomotopy K p d b hp_pos hbp x, h1⟩
    · rintro _ ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (strandKappa_sq K p d b hb hbp) y)
  · rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 := LinearMap.congr_fun hkap_hom.2.2 x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hx, map_zero] at h1
    exact h1.symm
  · rw [LinearMap.range_eq_top]
    intro y
    exact ⟨strandKappaHomotopy K p d 0 hp_pos hp_pos y, LinearMap.congr_fun hkap_hom.1 y⟩
  · -- `ker d_0` is spanned by the `d` pure `p`-th power basis vectors `X_j^p ⊗ 1`.
    let S0 : Set.powersetCard (Fin d) 0 := ⟨∅, Finset.card_empty⟩
    let αPure (j : Fin d) : {α : Fin d → Fin (p - 0 + 1) // ∑ i : Fin d, (α i).1 = p - 0} :=
      ⟨fun i ↦ ⟨if i = j then p else 0, by split_ifs <;> omega⟩, by
        simp [Finset.sum_ite_eq']⟩
    let pureVec (j : Fin d) : DegPStrand K p d 0 := strandBasis K p d 0 (αPure j, S0)
    have hpure_mem : ∀ j : Fin d,
        pureVec j ∈ LinearMap.ker (strandDiff K p d 0 hp_pos) := fun j ↦ by
      rw [LinearMap.mem_ker]; dsimp only [pureVec]
      rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp only [TensorProduct.map_tmul]
      have hpd0 : strandPderiv K p d 0 l (polyDegBasis K d (p - 0) (αPure j)) = 0 :=
          Subtype.ext <| by
        change MvPolynomial.pderiv l (polyDegBasis K d (p - 0) (αPure j)).1 = 0
        rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]
        by_cases hlj : l = j
        · subst hlj; simp [αPure]
        · simp [αPure, hlj]
      rw [hpd0, TensorProduct.zero_tmul]
    have hker_eq : LinearMap.ker (strandDiff K p d 0 hp_pos) =
        Submodule.span K (Set.range pureVec) := by
      apply le_antisymm
      · intro x hx
        have hrepr := ((strandBasis K p d 0).sum_repr x).symm
        have hhd : strandDiffHomotopy K p d 0 hp_pos (strandDiff K p d 0 hp_pos x) = 0 := by
          rw [LinearMap.mem_ker.mp hx, map_zero]
        have hdiff_zero :
            ∀ (α : {α : Fin d → Fin (p - 0 + 1) // ∑ i : Fin d, (α i).1 = p - 0})
              (S : Set.powersetCard (Fin d) 0),
            (¬ (Finset.univ.filter fun i : Fin d ↦
              0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty) →
            ∃ j : Fin d, (α, S) = (αPure j, S0) := fun α S hnot ↦ by
          have hS_eq : S = S0 := Subtype.ext (Finset.card_eq_zero.mp (powersetCard_card S))
          have h0p : ∀ i : Fin d, (α.1 i).1 = 0 ∨ (α.1 i).1 = p := fun i ↦ by
            have hle : (α.1 i).1 ≤ p := by
              have h1 : (α.1 i).1 ≤ ∑ l : Fin d, (α.1 l).1 :=
                Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              rw [α.2] at h1; exact h1
            by_contra hne; push Not at hne
            apply hnot
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
            have hμ : strandMultiDeg α S i = (α.1 i).1 := by
              simp [strandMultiDeg, hS_eq, S0]
            rw [hμ]; omega
          have hex : ∃ j : Fin d, (α.1 j).1 = p := by
            by_contra hall; push Not at hall
            have h0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ (h0p i).resolve_right (hall i)
            have hsum := α.2; simp [h0] at hsum; omega
          obtain ⟨j, hj⟩ := hex
          refine ⟨j, Prod.ext (Subtype.ext (funext fun i ↦ Fin.ext ?_)) hS_eq⟩
          by_cases hij : i = j
          · subst hij; simp [αPure, hj]
          · simp only [αPure, hij, ↓reduceIte]
            rcases h0p i with h0 | hp_i
            · exact h0
            · exfalso
              have hsum := α.2
              rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ (α.1 l).1) _
                (Finset.mem_univ j), hj] at hsum
              have hle : (α.1 i).1 ≤ ∑ l ∈ Finset.univ.erase j, (α.1 l).1 :=
                Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
              omega
        let isGood := fun idx : {α : Fin d → Fin (p - 0 + 1) // ∑ i : Fin d, (α i).1 = p - 0} ×
            Set.powersetCard (Fin d) 0 ↦
          (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg idx.1 idx.2 i ∧ strandMultiDeg idx.1 idx.2 i < p).Nonempty
        have hhd_eval : strandDiffHomotopy K p d 0 hp_pos (strandDiff K p d 0 hp_pos x) =
            ∑ idx ∈ Finset.univ.filter isGood,
              ((strandBasis K p d 0).repr x idx) • strandBasis K p d 0 idx := by
          conv_lhs => rw [hrepr]
          rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ isGood]
          have hpart1 : ∑ idx ∈ Finset.univ.filter isGood,
              strandDiffHomotopy K p d 0 hp_pos (strandDiff K p d 0 hp_pos
                (((strandBasis K p d 0).repr x idx) • strandBasis K p d 0 idx)) =
              ∑ idx ∈ Finset.univ.filter isGood,
                ((strandBasis K p d 0).repr x idx) • strandBasis K p d 0 idx :=
            Finset.sum_congr rfl fun idx hidx ↦ by
              rw [map_smul, map_smul, hdiff_hom.1 idx.1 idx.2 (Finset.mem_filter.mp hidx).2]
          have hpart2 : ∑ idx ∈ Finset.univ.filter (fun idx ↦ ¬ isGood idx),
              strandDiffHomotopy K p d 0 hp_pos (strandDiff K p d 0 hp_pos
                (((strandBasis K p d 0).repr x idx) • strandBasis K p d 0 idx)) = 0 :=
            Finset.sum_eq_zero fun idx hidx ↦ by
              obtain ⟨j, hj⟩ := hdiff_zero idx.1 idx.2 (Finset.mem_filter.mp hidx).2
              rw [map_smul, map_smul, show strandBasis K p d 0 idx = pureVec j from
                congrArg (strandBasis K p d 0) hj, LinearMap.mem_ker.mp (hpure_mem j),
                map_zero, smul_zero]
          rw [hpart1, hpart2, add_zero]
        rw [hhd_eval] at hhd
        have hzero_coeff : ∀ idx, isGood idx → (strandBasis K p d 0).repr x idx = 0 :=
          fun idx hA ↦ by
            have hlin := Fintype.linearIndependent_iff.mp (strandBasis K p d 0).linearIndependent
            have hsum0 : ∑ q, (if isGood q then (strandBasis K p d 0).repr x q else 0) •
                strandBasis K p d 0 q = 0 := by
              rw [← hhd, Finset.sum_filter]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              split_ifs <;> simp
            simpa [hA] using hlin _ hsum0 idx
        rw [hrepr]
        refine Submodule.sum_mem _ fun idx _ ↦ ?_
        by_cases hA : isGood idx
        · rw [hzero_coeff idx hA, zero_smul]; exact zero_mem _
        · obtain ⟨j, hj⟩ := hdiff_zero idx.1 idx.2 hA
          rw [show strandBasis K p d 0 idx = pureVec j from congrArg (strandBasis K p d 0) hj]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hpure_mem j
    have hpure_li : LinearIndependent K pureVec := by
      have hinj : Function.Injective (fun j : Fin d ↦ (αPure j, S0)) := fun j₁ j₂ h ↦ by
        have hα := congrArg (fun q : _ × _ ↦ (q.1.1 j₁).1) h
        dsimp [αPure] at hα
        by_contra hne; simp [hne] at hα; omega
      exact (strandBasis K p d 0).linearIndependent.comp _ hinj
    rw [hker_eq, finrank_span_eq_card hpure_li, Fintype.card_fin]
  · intro b hb hbp
    obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    apply le_antisymm
    · intro x hx
      have hA_all :
          ∀ (α : {α : Fin d → Fin (p - (r + 1) + 1) // ∑ i : Fin d, (α i).1 = p - (r + 1)})
            (S : Set.powersetCard (Fin d) (r + 1)),
          (Finset.univ.filter fun i : Fin d ↦
            0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty := fun α S ↦ by
        have hS2 : 2 ≤ S.1.card := by rw [powersetCard_card S]; omega
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.1.card)
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩⟩
        · simp only [strandMultiDeg, hi, ↓reduceIte]; omega
        · have hsum := sum_strandMultiDeg (le_of_lt hbp) α S
          have hpos_j : 1 ≤ strandMultiDeg α S j := by
            simp only [strandMultiDeg, hj, ↓reduceIte]; omega
          have hle : strandMultiDeg α S i + strandMultiDeg α S j ≤
              ∑ l : Fin d, strandMultiDeg α S l := by
            rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ strandMultiDeg α S l) _
              (Finset.mem_univ i)]
            have h2 : strandMultiDeg α S j ≤ ∑ l ∈ Finset.univ.erase i, strandMultiDeg α S l :=
              Finset.single_le_sum (f := fun l : Fin d ↦ strandMultiDeg α S l)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
            omega
          omega
      have hhom : (strandDiff K p d r (by omega)).comp (strandDiffHomotopy K p d r (by omega)) +
          (strandDiffHomotopy K p d (r + 1) hbp).comp (strandDiff K p d (r + 1) hbp) =
          LinearMap.id := by
        apply (strandBasis K p d (r + 1)).ext; rintro ⟨α, S⟩
        exact hdiff_hom.2.1 r hbp α S (hA_all α S)
      have hx' := LinearMap.congr_fun hhom x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mem_ker.mp hx, map_zero, add_zero] at hx'
      exact ⟨strandDiffHomotopy K p d r (by omega) x, hx'⟩
    · rintro _ ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (strandDiff_sq K p d r hbp) y)
  · rw [LinearMap.range_eq_top]
    intro y
    refine ⟨strandDiffHomotopy K p d (p - 1) (by omega)
      ((degPStrandCongr K (Nat.sub_add_cancel hp_pos).symm) y), ?_⟩
    have hlin : ((degPStrandCongr K (Nat.sub_add_cancel hp_pos)).toLinearMap.comp
        ((strandDiff K p d (p - 1) (by omega)).comp
          ((strandDiffHomotopy K p d (p - 1) (by omega)).comp
            (degPStrandCongr K (Nat.sub_add_cancel hp_pos).symm).toLinearMap))) = LinearMap.id := by
      apply (strandBasis K p d p).ext; rintro ⟨α, S⟩
      exact hdiff_hom.2.2 hp2 α S
    exact LinearMap.congr_fun hlin y

/-- **Cartier `H^1_dR` dimension**: `dim (ker d_1 / im d_0) = d` in prime characteristic `p`
(`results/half-spin-oddp-cartier-check.md` §2.1, `69a5c3c`). -/
theorem degPStrand_cartier_H1_finrank (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    finrank K (LinearMap.ker (strandDiff K p d 1 hp1) ⧸
      (LinearMap.range (strandDiff K p d 0 hp0)).comap
        (LinearMap.ker (strandDiff K p d 1 hp1)).subtype) = d := by
  intro hp1 hp0
  have hdiff_hom := strandDiff_preserves_multiDeg_homotopy K p d
  let S1 (j : Fin d) : Set.powersetCard (Fin d) 1 := ⟨{j}, Finset.card_singleton j⟩
  let α1 (j : Fin d) : {α : Fin d → Fin (p - 1 + 1) // ∑ i : Fin d, (α i).1 = p - 1} :=
    ⟨fun i ↦ ⟨if i = j then p - 1 else 0, by split_ifs <;> omega⟩, by simp [Finset.sum_ite_eq']⟩
  let cart1 (j : Fin d) : DegPStrand K p d 1 := strandBasis K p d 1 (α1 j, S1 j)
  have hcart1_ker : ∀ j : Fin d, cart1 j ∈ LinearMap.ker (strandDiff K p d 1 hp1) := fun j ↦ by
    rw [LinearMap.mem_ker]; dsimp only [cart1]
    rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [TensorProduct.map_tmul]
    by_cases hlj : l = j
    · subst hlj
      have hw0 : strandWedgeE K d 1 l ((Pi.basisFun K (Fin d)).exteriorPower 1 (S1 l)) = 0 := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti]
        have he0 : Set.powersetCard.ofFinEmbEquiv.symm (S1 l) (0 : Fin 1) = l := by
          have hm := orderEmb_mem (S1 l) (0 : Fin 1)
          simpa [S1] using hm
        exact (exteriorPower.ιMulti K 2).map_eq_zero_of_eq _ (i := 0) (j := 1)
          (by simp [Pi.basisFun_apply, he0]) (Fin.zero_ne_one (n := 0))
      rw [hw0, TensorProduct.tmul_zero]
    · have hpd0 : strandPderiv K p d 1 l (polyDegBasis K d (p - 1) (α1 j)) = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv l (polyDegBasis K d (p - 1) (α1 j)).1 = 0
        rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]; simp [α1, hlj]
      rw [hpd0, TensorProduct.zero_tmul]
  have hnotA_iff : ∀ (α : {α : Fin d → Fin (p - 1 + 1) // ∑ i : Fin d, (α i).1 = p - 1})
      (S : Set.powersetCard (Fin d) 1),
      (¬ (Finset.univ.filter fun i : Fin d ↦
        0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty) ↔
      ∃ j : Fin d, (α, S) = (α1 j, S1 j) := fun α S ↦ by
    constructor
    · intro hnot
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (powersetCard_card S)
      have h0p : ∀ i : Fin d, strandMultiDeg α S i = 0 ∨ strandMultiDeg α S i = p := fun i ↦ by
        have hle : strandMultiDeg α S i ≤ p := by
          have h1 : strandMultiDeg α S i ≤ ∑ l : Fin d, strandMultiDeg α S l :=
            Finset.single_le_sum (f := fun l : Fin d ↦ strandMultiDeg α S l)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          rw [sum_strandMultiDeg (le_of_lt hp1) α S] at h1; exact h1
        by_contra hne; push Not at hne
        exact hnot ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
      have hμj : strandMultiDeg α S j = p :=
        (h0p j).resolve_left (by
          simp only [strandMultiDeg, hj, Finset.mem_singleton, ↓reduceIte]; omega)
      refine ⟨j, Prod.ext (Subtype.ext (funext fun i ↦ Fin.ext ?_)) (Subtype.ext hj)⟩
      by_cases hij : i = j
      · subst hij
        simp only [strandMultiDeg, hj, Finset.mem_singleton, ↓reduceIte] at hμj
        simp only [α1, ↓reduceIte]; omega
      · simp only [α1, hij, ↓reduceIte]
        have hμi : strandMultiDeg α S i = 0 := by
          rcases h0p i with h0 | hpi
          · exact h0
          · exfalso
            have hsum := sum_strandMultiDeg (le_of_lt hp1) α S
            rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ strandMultiDeg α S l) _
              (Finset.mem_univ j), hμj] at hsum
            have hle : strandMultiDeg α S i ≤ ∑ l ∈ Finset.univ.erase j, strandMultiDeg α S l :=
              Finset.single_le_sum (f := fun l : Fin d ↦ strandMultiDeg α S l)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
            omega
        simp only [strandMultiDeg, hj, Finset.mem_singleton, hij, ↓reduceIte, add_zero] at hμi
        exact hμi
    · rintro ⟨j, hEq⟩ ⟨i, hi⟩
      have hα := congrArg Prod.fst hEq
      have hS := congrArg Prod.snd hEq
      subst hα; subst hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, strandMultiDeg, α1, S1,
        Finset.mem_singleton] at hi
      by_cases hij : i = j
      · subst hij; simp at hi; omega
      · simp [hij] at hi
  let isGood1 := fun idx : {α : Fin d → Fin (p - 1 + 1) // ∑ i : Fin d, (α i).1 = p - 1} ×
      Set.powersetCard (Fin d) 1 ↦
    (Finset.univ.filter fun i : Fin d ↦
      0 < strandMultiDeg idx.1 idx.2 i ∧ strandMultiDeg idx.1 idx.2 i < p).Nonempty
  let goodSpan : Submodule K (DegPStrand K p d 1) :=
    Submodule.span K ((strandBasis K p d 1) '' {idx | isGood1 idx})
  have him_le_good : LinearMap.range (strandDiff K p d 0 hp0) ≤ goodSpan := by
    rintro _ ⟨x, rfl⟩
    rw [← (strandBasis K p d 0).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun ⟨α, S⟩ _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [strandBasis_apply, strandDiff, LinearMap.coe_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    simp only [TensorProduct.map_tmul]
    by_cases hαj : (α.1 j).1 = 0 ∨ (α.1 j).1 = p
    · have hpd0 : strandPderiv K p d 0 j (polyDegBasis K d (p - 0) α) = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv j (polyDegBasis K d (p - 0) α).1 = 0
        rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]
        rcases hαj with h0 | hpj
        · simp [h0]
        · simp [hpj]
      rw [hpd0, TensorProduct.zero_tmul]; exact zero_mem _
    · push Not at hαj
      have hposj : 0 < (α.1 j).1 := Nat.pos_of_ne_zero hαj.1
      have hle_j : (α.1 j).1 ≤ p := by
        have h1 : (α.1 j).1 ≤ ∑ l : Fin d, (α.1 l).1 :=
          Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)
        rw [α.2] at h1; exact h1
      have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp (powersetCard_card S)
      let α' := strandSubOne hp0 α j hposj
      have hpd_eq : strandPderiv K p d 0 j (polyDegBasis K d (p - 0) α) =
          ((α.1 j).1 : K) • polyDegBasis K d (p - 1) α' := Subtype.ext <| by
        change MvPolynomial.pderiv j (polyDegBasis K d (p - 0) α).1 =
          ((α.1 j).1 : K) • (polyDegBasis K d (p - 1) α').1
        rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.pderiv_monomial,
          MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_one]
        have hexp :
            (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) - Finsupp.single j 1 =
              Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α'.1 i).1 := by
          ext i; simp [Finsupp.single_apply, eq_comm, α', strandSubOne]
        rw [hexp]
        change MvPolynomial.monomial _ ((α.1 j).1 : K) = _
        rfl
      have hw_eq : strandWedgeE K d 0 j ((Pi.basisFun K (Fin d)).exteriorPower 0 S) =
          (Pi.basisFun K (Fin d)).exteriorPower 1 (S1 j) := by
        have h1 := strandWedgeE_extBasis_of_lt (K := K) S j (by simp [hS0])
        have hS1 : powersetInsert S (by simp [hS0] : j ∉ S.1) = S1 j := by
          apply Subtype.ext; simp [powersetInsert, S1, hS0]
        simpa [hS1] using h1
      rw [hpd_eq, hw_eq, ← TensorProduct.smul_tmul', ← strandBasis_apply K p d 1 α' (S1 j)]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α', S1 j), ?_, rfl⟩)
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
      simp only [strandMultiDeg, α', strandSubOne, S1, Finset.mem_singleton, ↓reduceIte]; omega
  let toKer : (Fin d → K) →ₗ[K] LinearMap.ker (strandDiff K p d 1 hp1) :=
    { toFun := fun c ↦ ⟨∑ j : Fin d, c j • cart1 j,
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcart1_ker j)⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
      map_smul' := fun r c ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul,
          Finset.smul_sum, mul_smul] }
  let φ : (Fin d → K) →ₗ[K] (LinearMap.ker (strandDiff K p d 1 hp1) ⧸
      (LinearMap.range (strandDiff K p d 0 hp0)).comap
        (LinearMap.ker (strandDiff K p d 1 hp1)).subtype) :=
    ((LinearMap.range (strandDiff K p d 0 hp0)).comap
      (LinearMap.ker (strandDiff K p d 1 hp1)).subtype).mkQ.comp toKer
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      have hmem : ∑ j : Fin d, c j • cart1 j ∈ LinearMap.range (strandDiff K p d 0 hp0) := by
        have hq : Submodule.Quotient.mk (p := (LinearMap.range (strandDiff K p d 0 hp0)).comap
            (LinearMap.ker (strandDiff K p d 1 hp1)).subtype) (toKer c) = 0 := hc
        exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range (strandDiff K p d 0 hp0)).comap
            (LinearMap.ker (strandDiff K p d 1 hp1)).subtype)).mp hq
      have hgood : ∑ j : Fin d, c j • cart1 j ∈ goodSpan := him_le_good hmem
      have hdisj : Disjoint (Submodule.span K (Set.range cart1)) goodSpan := by
        have hcart_eq : Set.range cart1 = (strandBasis K p d 1) '' {idx | ¬ isGood1 idx} := by
          ext v; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨j, rfl⟩; exact ⟨(α1 j, S1 j), fun h ↦ ((hnotA_iff _ _).mpr ⟨j, rfl⟩) h, rfl⟩
          · rintro ⟨⟨α, S⟩, hnot, rfl⟩
            obtain ⟨j, hj⟩ := (hnotA_iff α S).mp hnot
            exact ⟨j, congrArg (strandBasis K p d 1) hj.symm⟩
        rw [hcart_eq]
        exact (strandBasis K p d 1).linearIndependent.disjoint_span_image
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2)
      have h0 : ∑ j : Fin d, c j • cart1 j = 0 :=
        Submodule.disjoint_def.mp hdisj _
          (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
          hgood
      have hli : LinearIndependent K cart1 := by
        have hinj : Function.Injective (fun j : Fin d ↦ (α1 j, S1 j)) := fun j₁ j₂ h ↦ by
          have hS := congrArg (fun q : _ × _ ↦ q.2.1) h
          dsimp [S1] at hS
          exact Finset.singleton_injective hS
        exact (strandBasis K p d 1).linearIndependent.comp _ hinj
      funext j
      exact Fintype.linearIndependent_iff.mp hli c h0 j
    · intro q
      rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
      refine ⟨fun j ↦ (strandBasis K p d 1).repr x (α1 j, S1 j), ?_⟩
      rw [show φ (fun j ↦ (strandBasis K p d 1).repr x (α1 j, S1 j)) =
        Submodule.Quotient.mk ⟨∑ j : Fin d, (strandBasis K p d 1).repr x (α1 j, S1 j) • cart1 j, _⟩
        from rfl, Submodule.Quotient.eq]
      change (∑ j : Fin d, (strandBasis K p d 1).repr x (α1 j, S1 j) • cart1 j) - x ∈
        LinearMap.range (strandDiff K p d 0 hp0)
      have hsub : x - ∑ j : Fin d, (strandBasis K p d 1).repr x (α1 j, S1 j) • cart1 j =
          strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0 x) := by
        have hrepr := ((strandBasis K p d 1).sum_repr x).symm
        have hhd : strandDiffHomotopy K p d 1 hp1 (strandDiff K p d 1 hp1 x) = 0 := by
          rw [LinearMap.mem_ker.mp hx, map_zero]
        have hcalc : strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0 x) =
            ∑ idx ∈ Finset.univ.filter isGood1,
              ((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx := by
          have hadd0 : strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0 x) =
              strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0 x) +
              strandDiffHomotopy K p d 1 hp1 (strandDiff K p d 1 hp1 x) := by rw [hhd, add_zero]
          rw [hadd0]
          conv_lhs => rw [hrepr]
          rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ isGood1]
          have h1 : ∑ idx ∈ Finset.univ.filter isGood1,
              (strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0
                (((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx)) +
               strandDiffHomotopy K p d 1 hp1 (strandDiff K p d 1 hp1
                (((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx))) =
              ∑ idx ∈ Finset.univ.filter isGood1,
                ((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx :=
            Finset.sum_congr rfl fun idx hidx ↦ by
              rw [map_smul, map_smul, map_smul, map_smul, ← smul_add,
                hdiff_hom.2.1 0 hp1 idx.1 idx.2 (Finset.mem_filter.mp hidx).2]
          have h2 : ∑ idx ∈ Finset.univ.filter (fun idx ↦ ¬ isGood1 idx),
              (strandDiff K p d 0 hp0 (strandDiffHomotopy K p d 0 hp0
                (((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx)) +
               strandDiffHomotopy K p d 1 hp1 (strandDiff K p d 1 hp1
                (((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx))) = 0 :=
            Finset.sum_eq_zero fun idx hidx ↦ by
              have hnot := (Finset.mem_filter.mp hidx).2
              obtain ⟨j, hj⟩ := (hnotA_iff idx.1 idx.2).mp hnot
              have hdh : strandDiffHomotopy K p d 0 hp0 (strandBasis K p d 1 idx) = 0 := by
                have hnot' : ¬ (Finset.univ.filter fun i : Fin d ↦
                    0 < strandMultiDeg idx.1 idx.2 i ∧
                      strandMultiDeg idx.1 idx.2 i < p).Nonempty := hnot
                rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hnot', ↓reduceDIte]
              have hcart_eq : strandBasis K p d 1 idx = cart1 j :=
                congrArg (strandBasis K p d 1) hj
              rw [map_smul, map_smul, map_smul, map_smul, hdh, map_zero, smul_zero, hcart_eq,
                LinearMap.mem_ker.mp (hcart1_ker j), map_zero, smul_zero, add_zero]
          rw [h1, h2, add_zero]
        rw [hcalc]
        have hbad : ∑ idx ∈ Finset.univ.filter (fun idx ↦ ¬ isGood1 idx),
            ((strandBasis K p d 1).repr x idx) • strandBasis K p d 1 idx =
            ∑ j : Fin d, ((strandBasis K p d 1).repr x (α1 j, S1 j)) • cart1 j := by
          refine Finset.sum_bij (fun idx hidx ↦ Classical.choose
              ((hnotA_iff idx.1 idx.2).mp (Finset.mem_filter.mp hidx).2))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun idx₁ h₁ idx₂ h₂ heq ↦ by
              have h1 := Classical.choose_spec
                ((hnotA_iff idx₁.1 idx₁.2).mp (Finset.mem_filter.mp h₁).2)
              have h2 := Classical.choose_spec
                ((hnotA_iff idx₂.1 idx₂.2).mp (Finset.mem_filter.mp h₂).2)
              rw [heq] at h1; exact h1.trans h2.symm)
            (fun j _ ↦ by
              have hnot : ¬ isGood1 (α1 j, S1 j) := (hnotA_iff (α1 j) (S1 j)).mpr ⟨j, rfl⟩
              refine ⟨(α1 j, S1 j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, ?_⟩
              have hspec := Classical.choose_spec ((hnotA_iff (α1 j) (S1 j)).mp hnot)
              have hS := congrArg (fun q : _ × _ ↦ q.2.1) hspec
              dsimp [S1] at hS
              exact (Finset.singleton_injective hS).symm)
            (fun idx hidx ↦ by
              have hspec := Classical.choose_spec
                ((hnotA_iff idx.1 idx.2).mp (Finset.mem_filter.mp hidx).2)
              conv_lhs => rw [show idx = (α1 _, S1 _) from hspec])
        conv_lhs => arg 1; rw [hrepr]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isGood1, hbad, add_sub_cancel_right]
      exact ⟨-strandDiffHomotopy K p d 0 hp0 x, by rw [map_neg, ← hsub, neg_sub]⟩
  rw [← (LinearEquiv.ofBijective φ hφ_bij).finrank_eq, finrank_fin_fun]

private lemma strandT_eq_congr_kappa_diff (p d m b : ℕ) (hm : m < p) (hmb : m + 1 = b)
    (hb : 1 ≤ b) (hbp : b ≤ p) (y : DegPStrand K p d m) :
    degPStrandCongr K (by omega : b - 1 = m)
      (strandKappa K p d b hb hbp (degPStrandCongr K hmb (strandDiff K p d m hm y))) =
    strandT K p d m hm y := by
  subst hmb; rfl

private lemma degPStrandCongr_strandAct {p d b₁ b₂ : ℕ} (h : b₁ = b₂)
    (u : Module.End K (Fin d → K)) (x : DegPStrand K p d b₁) :
    degPStrandCongr K h (strandAct K u b₁ x) = strandAct K u b₂ (degPStrandCongr K h x) := by
  subst h; rfl

private lemma strandKappa_range_congr (p d m b : ℕ) (hm : m < p) (hmb : m + 1 = b)
    (hb : 1 ≤ b) (hbp : b ≤ p) :
    LinearMap.range ((degPStrandCongr K (Nat.add_sub_cancel m 1)).toLinearMap.comp
      (strandKappa K p d (m + 1) (by omega) hm)) =
    LinearMap.range ((degPStrandCongr K (by omega : b - 1 = m)).toLinearMap.comp
      (strandKappa K p d b hb hbp)) := by
  subst hmb; rfl

private lemma strandDiff_range_congr (p d m b : ℕ) (hb : 1 ≤ b) (hmb : m = b - 1)
    (hm : m < p) :
    LinearMap.range ((degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
      (strandDiff K p d (b - 1) (by omega))) =
    LinearMap.range ((degPStrandCongr K (by omega : m + 1 = b)).toLinearMap.comp
      (strandDiff K p d m hm)) := by
  subst hmb; rfl

private lemma degPStrand_H_equiv_im_T_abstract {N0 N1 N2 N2' : Type*}
    [AddCommGroup N0] [Module K N0] [AddCommGroup N1] [Module K N1]
    [AddCommGroup N2] [Module K N2] [AddCommGroup N2'] [Module K N2']
    (d0 : N0 →ₗ[K] N1) (d1 : N1 →ₗ[K] N2')
    (κ1 : N1 →ₗ[K] N0) (κ2 : N2 →ₗ[K] N1)
    (T0 : Module.End K N0) (hT0 : T0 = κ1.comp d0)
    (u0 : Module.End K N0) (u1 : Module.End K N1) (u2 : Module.End K N2)
    (hker_d1 : LinearMap.ker d1 = LinearMap.range d0)
    (hker_κ1 : LinearMap.ker κ1 = LinearMap.range κ2)
    (hκ1_eq : ∀ x, κ1 (u1 x) = u0 (κ1 x))
    (hκ2_eq : ∀ x, κ2 (u2 x) = u1 (κ2 x))
    (hker_inv : ∀ x ∈ LinearMap.ker d1, u1 x ∈ LinearMap.ker d1)
    (him_inv : ∀ x ∈ LinearMap.range T0, u0 x ∈ LinearMap.range T0) :
    ∃ e : (LinearMap.ker d1 ⧸ (LinearMap.range κ2).comap (LinearMap.ker d1).subtype) ≃ₗ[K]
        LinearMap.range T0,
      ∀ x, e (Submodule.mapQ _ _ (u1.restrict hker_inv) (by
          rintro ⟨z, hz⟩ ⟨y, hy⟩
          exact ⟨u2 y, by
            change κ2 (u2 y) = u1 z
            rw [hκ2_eq, hy]; rfl⟩) x) =
        (u0.restrict him_inv) (e x) := by
  let kapToIm : LinearMap.ker d1 →ₗ[K] LinearMap.range T0 :=
    (κ1.comp (LinearMap.ker d1).subtype).codRestrict (LinearMap.range T0) fun ⟨x, hx⟩ ↦ by
      have hx' : x ∈ LinearMap.range d0 := hker_d1 ▸ hx
      rcases hx' with ⟨y, rfl⟩
      exact ⟨y, by rw [hT0]; rfl⟩
  have hker_kap : LinearMap.ker kapToIm =
      (LinearMap.range κ2).comap (LinearMap.ker d1).subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change (⟨κ1 x, _⟩ : LinearMap.range T0) = 0 ↔ x ∈ LinearMap.range κ2
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero, ← LinearMap.mem_ker, hker_κ1]
  have hsurj_kap : Function.Surjective kapToIm := by
    rintro ⟨z, ⟨y, rfl⟩⟩
    refine ⟨⟨d0 y, by rw [hker_d1]; exact ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
    change κ1 (d0 y) = T0 y
    rw [hT0]; rfl
  let e := Submodule.liftQ _ kapToIm (le_of_eq hker_kap.symm)
  have he_bij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero, ← hker_kap]
      exact LinearMap.mem_ker.mpr hq
    · intro z
      rcases hsurj_kap z with ⟨v, rfl⟩
      exact ⟨Submodule.Quotient.mk v, rfl⟩
  refine ⟨LinearEquiv.ofBijective e he_bij, fun q ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
  apply Subtype.ext
  exact hκ1_eq x

/-- **Cartier-check Step 3** (`results/half-spin-oddp-cartier-check.md` §2.2, `69a5c3c`):
for every odd prime `p`, `d`, and `u : End_K(K^d)`, the homology `H = ker d_{p-1} / im κ_p` is
`u`-equivariantly isomorphic to `I_{p-2} = im (κ_{p-1} ∘ d_{p-2})`. -/
theorem degPStrand_H_equiv_im_T (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    have hp3 : 3 ≤ p := by
      have hp := (Fact.out : p.Prime).two_le
      obtain ⟨t, ht⟩ := hp_odd; omega
    have hker_inv : ∀ x ∈ LinearMap.ker (strandDiff K p d (p - 1) (by omega)),
        strandAct K u (p - 1) x ∈ LinearMap.ker (strandDiff K p d (p - 1) (by omega)) :=
      fun x hx ↦ by
        rw [LinearMap.mem_ker, strandDiff_equivariant, LinearMap.mem_ker.mp hx, map_zero]
    have him_inv : ∀ x ∈ LinearMap.range (strandT K p d (p - 2) (by omega)),
        strandAct K u (p - 2) x ∈ LinearMap.range (strandT K p d (p - 2) (by omega)) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨strandAct K u (p - 2) y, strandT_equivariant K p d (p - 2) (by omega) u y⟩
    ∃ e : (LinearMap.ker (strandDiff K p d (p - 1) (by omega)) ⧸
            (LinearMap.range (strandKappa K p d p (by omega) (le_refl p))).comap
              (LinearMap.ker (strandDiff K p d (p - 1) (by omega))).subtype) ≃ₗ[K]
          LinearMap.range (strandT K p d (p - 2) (by omega)),
      ∀ x, e (Submodule.mapQ _ _ ((strandAct K u (p - 1)).restrict hker_inv) (by
          rintro ⟨z, hz⟩ ⟨y, hy⟩
          exact ⟨strandAct K u p y, by
            change strandKappa K p d p _ _ (strandAct K u p y) = strandAct K u (p - 1) z
            rw [strandKappa_equivariant, hy]; rfl⟩) x) =
        ((strandAct K u (p - 2)).restrict him_inv) (e x) := by
  intro hp3 hker_inv him_inv
  have hkc := degPStrand_koszul_and_cartier K p d u
  let d0 : DegPStrand K p d (p - 2) →ₗ[K] DegPStrand K p d (p - 1) :=
    (degPStrandCongr K (by omega : p - 2 + 1 = p - 1)).toLinearMap.comp
      (strandDiff K p d (p - 2) (by omega))
  let d1 : DegPStrand K p d (p - 1) →ₗ[K] DegPStrand K p d (p - 1 + 1) :=
    strandDiff K p d (p - 1) (by omega)
  let κ1 : DegPStrand K p d (p - 1) →ₗ[K] DegPStrand K p d (p - 2) :=
    (degPStrandCongr K (by omega : p - 1 - 1 = p - 2)).toLinearMap.comp
      (strandKappa K p d (p - 1) (by omega) (by omega))
  let κ2 : DegPStrand K p d p →ₗ[K] DegPStrand K p d (p - 1) :=
    strandKappa K p d p (by omega) (le_refl p)
  exact degPStrand_H_equiv_im_T_abstract (K := K) d0 d1 κ1 κ2
    (strandT K p d (p - 2) (by omega))
    (LinearMap.ext fun y ↦ (strandT_eq_congr_kappa_diff K p d (p - 2) (p - 1)
      (by omega) (by omega) (by omega) (by omega) y).symm)
    (strandAct K u (p - 2)) (strandAct K u (p - 1)) (strandAct K u p)
    (by
      rw [hkc.2.2.2.2.2.2.1 (p - 1) (by omega) (by omega)]
      exact strandDiff_range_congr K p d (p - 2) (p - 1) (by omega) (by omega) (by omega))
    (by
      have hkeq := hkc.2.2.1 (p - 1) (by omega) (by omega)
      have hker : LinearMap.ker κ1 =
          LinearMap.ker (strandKappa K p d (p - 1) (by omega) (by omega)) := by
        ext x; simp [κ1]
      rw [hker, hkeq, strandKappa_range_congr K p d (p - 1) p (by omega) (by omega)
        (by omega) (le_refl p)]
      rfl)
    (fun x ↦ by
      change degPStrandCongr K (by omega : p - 1 - 1 = p - 2)
          (strandKappa K p d (p - 1) (by omega) (by omega) (strandAct K u (p - 1) x)) = _
      rw [strandKappa_equivariant, degPStrandCongr_strandAct]; rfl)
    (fun x ↦ strandKappa_equivariant K p d p (by omega) (le_refl p) u x)
    hker_inv him_inv

/-- **Cartier-check §4.1 & Pairing-check §3.3 (Defects, Telescoping, and `p = 3` Equivalence)**
(`results/half-spin-oddp-cartier-check.md` §4.1 `69a5c3c`;
`results/half-spin-oddp-pairing-check.md` §3.1, §3.3 `a392de0`):
given the strand `sdim` values `n_b = sdim(N_b)` and `a_b = sdim(I_b)` (`a_0 = a_p = 0`,
`a_{p-1} = n_p`, `a_{p-2} = sdim H`), define
`Δ_b = n_b - 2 a_b - a_{b+1} - a_{b-1} - [b ≤ 1] sdim V` and `χ = ∑_{b=0}^p (-1)^b n_b`.
Then:
1. `Δ_p = 0`.
2. `Δ_{p-1} = -(sdim H - n_{p-1} + 2 n_p) = -e_H`.
3. `∑_{b=0}^p (-1)^b Δ_b = χ`.
4. `Δ_0 = χ ↔ ∑_{b=1}^p (-1)^b Δ_b = 0`; in particular at `p = 3`, `Δ_0 = χ ↔ Δ_1 = Δ_2`. -/
theorem degPStrand_defect_telescoping (p : ℕ) (hp_odd : Odd p) (hp3 : 3 ≤ p)
    (n a : ℕ → ZMod p) (sV sH : ZMod p)
    (ha0 : a 0 = 0) (hap : a p = 0) (hap1 : a (p - 1) = n p) (hap2 : a (p - 2) = sH) :
    let Δ : ℕ → ZMod p := fun b ↦
      n b - 2 * a b - (if b < p then a (b + 1) else 0) -
        (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)
    let χ : ZMod p := ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * n b
    Δ p = 0 ∧
    Δ (p - 1) = -(sH - n (p - 1) + 2 * n p) ∧
    (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * Δ b) = χ ∧
    (Δ 0 = χ ↔ ∑ b ∈ Finset.Icc 1 p, (-1 : ZMod p) ^ b * Δ b = 0) ∧
    (p = 3 → (Δ 0 = χ ↔ Δ 1 = Δ 2)) := by
  dsimp only
  have hp_neg1 : (-1 : ZMod p) ^ p = -1 := by
    obtain ⟨t, ht⟩ := hp_odd
    rw [ht, pow_succ, pow_mul]; norm_num
  have hΔp : n p - 2 * a p - (if p < p then a (p + 1) else 0) -
      (if 1 ≤ p then a (p - 1) else 0) - (if p ≤ 1 then sV else 0) = 0 := by
    have h1 : ¬ p < p := lt_irrefl p
    have h2 : 1 ≤ p := by omega
    have h3 : ¬ p ≤ 1 := by omega
    simp [h2, h3, hap, hap1]
  have hΔp1 : n (p - 1) - 2 * a (p - 1) - (if p - 1 < p then a (p - 1 + 1) else 0) -
      (if 1 ≤ p - 1 then a (p - 1 - 1) else 0) - (if p - 1 ≤ 1 then sV else 0) =
      -(sH - n (p - 1) + 2 * n p) := by
    have h1 : p - 1 < p := by omega
    have h2 : 1 ≤ p - 1 := by omega
    have h3 : ¬ p - 1 ≤ 1 := by omega
    have h4 : p - 1 + 1 = p := by omega
    have h5 : p - 1 - 1 = p - 2 := by omega
    simp only [h1, h2, h3, ↓reduceIte, h4, h5, hap, hap1, hap2]
    ring
  have htele : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b *
      (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
        (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) =
      ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * n b := by
    have hsplit : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b *
        (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
          (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) =
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * n b) -
        2 * (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * a b) -
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b < p then a (b + 1) else 0)) -
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if 1 ≤ b then a (b - 1) else 0)) -
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b ≤ 1 then sV else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsplit]
    have hV : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b ≤ 1 then sV else 0) = 0 := by
      have hsub : Finset.range (p + 1) = Finset.range (2 + (p - 1)) := by congr 1; omega
      rw [hsub, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
      have hrest : ∑ x ∈ Finset.range (p - 1),
          (-1 : ZMod p) ^ (2 + x) * (if 2 + x ≤ 1 then sV else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hx : ¬ 2 + x ≤ 1 := by omega
          simp [hx]
      rw [hrest, add_zero]
      simp
    have hup : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b < p then a (b + 1) else 0) =
        -(∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * a b) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, pow_zero, ha0]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbp : b < p := Finset.mem_range.mp hb
      simp only [hbp, ↓reduceIte, pow_succ]
      ring
    have hdn : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if 1 ≤ b then a (b - 1) else 0) =
        -(∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * a b) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have h0 : ¬ 1 ≤ 0 := by decide
      simp only [h0, ↓reduceIte, mul_zero, add_zero, hap]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb1 : 1 ≤ b + 1 := Nat.succ_le_succ (Nat.zero_le b)
      simp only [hb1, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
      ring
    rw [hV, hup, hdn]
    ring
  have hsplit0 : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b *
      (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
        (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) =
      (n 0 - 2 * a 0 - (if 0 < p then a (0 + 1) else 0) -
        (if 1 ≤ 0 then a (0 - 1) else 0) - (if 0 ≤ 1 then sV else 0)) +
      ∑ b ∈ Finset.Icc 1 p, (-1 : ZMod p) ^ b *
        (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
          (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) := by
    have hset : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
      ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp
  have hiff : (n 0 - 2 * a 0 - (if 0 < p then a (0 + 1) else 0) -
        (if 1 ≤ 0 then a (0 - 1) else 0) - (if 0 ≤ 1 then sV else 0) =
        ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * n b) ↔
      ∑ b ∈ Finset.Icc 1 p, (-1 : ZMod p) ^ b *
        (n b - 2 * a b - (if b < p then a (b + 1) else 0) -
          (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)) = 0 := by
    rw [← htele, hsplit0]
    constructor
    · intro h; exact eq_of_sub_eq_zero (by linear_combination -h)
    · intro h; rw [h, add_zero]
  refine ⟨hΔp, hΔp1, htele, hiff, fun hp_eq ↦ ?_⟩
  rw [hiff]
  subst hp_eq
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hΔp, mul_zero, add_zero]
  have h1 : (-1 : ZMod 3) ^ 1 = -1 := by decide
  have h2 : (-1 : ZMod 3) ^ 2 = 1 := by decide
  rw [h1, h2]
  constructor
  · intro h; exact eq_of_sub_eq_zero (by linear_combination -h)
  · intro h; rw [h]; ring

section GradedCartierAbstract

private structure GradedCartierOps {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    (p c : ℕ) where
  d : ∀ b, N b →ₗ[K] N (b + 1)
  κ : ∀ b, N (b + 1) →ₗ[K] N b
  u : ∀ b, Module.End K (N b)
  subsingleton_gt : ∀ b, p < b → Subsingleton (N b)
  κ_sq : ∀ b, (κ b).comp (κ (b + 1)) = 0
  d_sq : ∀ b, (d (b + 1)).comp (d b) = 0
  anticomm : ∀ b, (d b).comp (κ b) + (κ (b + 1)).comp (d (b + 1)) = 0
  T0_zero : (κ 0).comp (d 0) = 0
  κ0_surj : Function.Surjective (κ 0)
  κ_exact : ∀ b, LinearMap.ker (κ b) = LinearMap.range (κ (b + 1))
  d_H0 : finrank K (LinearMap.ker (d 0)) = c
  d_exact_ge2 : ∀ b, 1 ≤ b → LinearMap.ker (d (b + 1)) = LinearMap.range (d b)
  d_equiv : ∀ b x, d b (u b x) = u (b + 1) (d b x)
  κ_equiv : ∀ b x, κ b (u (b + 1) x) = u b (κ b x)

private def GradedCartierOps.T {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) : Module.End K (N b) :=
  (G.κ b).comp (G.d b)

private def GradedCartierOps.I {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) : Submodule K (N b) :=
  LinearMap.range (G.T b)

private def GradedCartierOps.Ksub {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) : Submodule K (N b) :=
  LinearMap.ker (G.T b)

private def GradedCartierOps.Ssub {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) : ∀ b : ℕ, Submodule K (N b)
  | 0 => LinearMap.range (G.κ 0)
  | b + 1 => LinearMap.range (G.κ (b + 1)) ⊔ LinearMap.range (G.d b)

private def GradedCartierOps.EW {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (W : ∀ b, Submodule K (N b)) :
    ∀ b : ℕ, Submodule K (N b)
  | 0 => (W 1).map (G.κ 0)
  | b + 1 => W (b + 1) ⊔ (W (b + 2)).map (G.κ (b + 1)) ⊔
      (W b).map (G.d b) ⊔ (W (b + 1)).map (G.T (b + 1))

private lemma GradedCartierOps.T_equiv {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N b) :
    G.T b (G.u b x) = G.u b (G.T b x) := by
  simp only [GradedCartierOps.T, LinearMap.comp_apply, G.d_equiv, G.κ_equiv]

private lemma GradedCartierOps.d_comp_κ_eq_neg_T {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N (b + 1)) :
    G.d b (G.κ b x) = -G.T (b + 1) x := by
  have h := LinearMap.congr_fun (G.anticomm b) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma GradedCartierOps.T_sq {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N b) :
    G.T b (G.T b x) = 0 := by
  simp only [GradedCartierOps.T, LinearMap.comp_apply]
  have h1 : G.d b (G.κ b (G.d b x)) = -G.T (b + 1) (G.d b x) := G.d_comp_κ_eq_neg_T b (G.d b x)
  have h2 : G.d (b + 1) (G.d b x) = 0 := LinearMap.congr_fun (G.d_sq b) x
  rw [h1, GradedCartierOps.T, LinearMap.comp_apply, h2, map_zero, neg_zero, map_zero]

private lemma GradedCartierOps.T_comp_κ {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N (b + 1)) :
    G.T b (G.κ b x) = 0 := by
  rw [GradedCartierOps.T, LinearMap.comp_apply, G.d_comp_κ_eq_neg_T, map_neg,
    GradedCartierOps.T, LinearMap.comp_apply]
  have h0 : G.κ b (G.κ (b + 1) (G.d (b + 1) x)) = 0 :=
    LinearMap.congr_fun (G.κ_sq b) (G.d (b + 1) x)
  rw [h0, neg_zero]

private lemma GradedCartierOps.T_comp_d {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N b) :
    G.T (b + 1) (G.d b x) = 0 := by
  have hd2 : G.d (b + 1) (G.d b x) = 0 := LinearMap.congr_fun (G.d_sq b) x
  rw [GradedCartierOps.T, LinearMap.comp_apply, hd2, map_zero]

private lemma GradedCartierOps.d_comp_T {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N b) :
    G.d b (G.T b x) = 0 := by
  rw [GradedCartierOps.T, LinearMap.comp_apply, G.d_comp_κ_eq_neg_T, G.T_comp_d, neg_zero]

private lemma GradedCartierOps.κ_comp_T {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) (b : ℕ) (x : N (b + 1)) :
    G.κ b (G.T (b + 1) x) = 0 :=
  LinearMap.congr_fun (G.κ_sq b) (G.d (b + 1) x)

private lemma GradedCartierOps.EW_directSum_inj {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c)
    (W : ∀ b, Submodule K (N b)) (hW : ∀ b, IsCompl (W b) (G.Ksub b)) (b : ℕ)
    {w0 wt : N (b + 1)} {wp : N (b + 2)} {wm : N b}
    (h0 : w0 ∈ W (b + 1)) (hp : wp ∈ W (b + 2)) (hm : wm ∈ W b) (ht : wt ∈ W (b + 1))
    (hsum : w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt = 0) :
    w0 = 0 ∧ wp = 0 ∧ wm = 0 ∧ wt = 0 := by
  have hT_inj : ∀ k (z : N k), z ∈ W k → G.T k z = 0 → z = 0 := fun k z hz hTz ↦
    Submodule.disjoint_def.mp (hW k).disjoint z hz (LinearMap.mem_ker.mpr hTz)
  have hw0 : w0 = 0 := by
    have h1 := congrArg (G.T (b + 1)) hsum
    simp only [map_add, map_zero, G.T_comp_κ, G.T_comp_d, G.T_sq, add_zero] at h1
    exact hT_inj (b + 1) w0 h0 h1
  subst hw0; rw [zero_add] at hsum
  have hwp : wp = 0 := by
    have h1 := congrArg (G.d (b + 1)) hsum
    have hd_sq : G.d (b + 1) (G.d b wm) = 0 := LinearMap.congr_fun (G.d_sq b) wm
    simp only [map_add, map_zero, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, add_zero, neg_eq_zero]
      at h1
    exact hT_inj (b + 2) wp hp h1
  subst hwp; rw [map_zero, zero_add] at hsum
  have hwm : wm = 0 := by
    have h1 := congrArg (G.κ b) hsum
    simp only [map_add, map_zero, G.κ_comp_T, add_zero] at h1
    exact hT_inj b wm hm h1
  subst hwm; rw [map_zero, zero_add] at hsum
  exact ⟨rfl, rfl, rfl, hT_inj (b + 1) wt ht hsum⟩

private lemma GradedCartierOps.E_module_decomp {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) :
    ∃ (W M'' : ∀ b, Submodule K (N b)),
      (∀ b, IsCompl (W b) (G.Ksub b)) ∧
      (∀ b, IsCompl (G.EW W b) (M'' b)) ∧
      (finrank K (G.EW W 0) = finrank K (G.I 1)) ∧
      (∀ b, finrank K (G.EW W (b + 1)) =
        2 * finrank K (G.I (b + 1)) + finrank K (G.I (b + 2)) + finrank K (G.I b)) ∧
      (∀ b, ∀ x ∈ G.EW W b, G.d b x ∈ G.EW W (b + 1)) ∧
      (∀ b, ∀ x ∈ G.EW W (b + 1), G.κ b x ∈ G.EW W b) ∧
      (∀ b, 2 ≤ b → M'' b = ⊥) ∧
      M'' 0 = LinearMap.ker (G.d 0) ∧
      (∀ b, ∀ x ∈ M'' b, G.d b x = 0) ∧
      (∀ x ∈ M'' 1, G.κ 0 x ∈ M'' 0) ∧
      (∃ e : M'' 1 ≃ₗ[K] M'' 0, ∀ x, (e x).1 = G.κ 0 x.1) ∧
      LinearMap.range (G.d 0) = G.I 1 := by
  choose W hW' using fun b ↦ Submodule.exists_isCompl (G.Ksub b)
  have hW : ∀ b, IsCompl (W b) (G.Ksub b) := fun b ↦ (hW' b).symm
  have hT_inj : ∀ k (z : N k), z ∈ W k → G.T k z = 0 → z = 0 := fun k z hz hTz ↦
    Submodule.disjoint_def.mp (hW k).disjoint z hz (LinearMap.mem_ker.mpr hTz)
  have hW0_bot : W 0 = ⊥ := by
    have hK0 : G.Ksub 0 = ⊤ := by
      rw [GradedCartierOps.Ksub, GradedCartierOps.T, G.T0_zero]; exact LinearMap.ker_zero
    have hc := hW 0; rw [hK0] at hc
    have h1 := hc.inf_eq_bot; rw [inf_top_eq] at h1; exact h1
  have hW_finrank : ∀ b, finrank K (W b) = finrank K (G.I b) := fun b ↦ by
    let f : W b →ₗ[K] G.I b := ((G.T b).comp (W b).subtype).codRestrict (G.I b) fun x ↦ ⟨x.1, rfl⟩
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      exact Subtype.ext (hT_inj b x hx (congrArg Subtype.val h0))
    have hsurj : Function.Surjective f := by
      rintro ⟨_, ⟨z, rfl⟩⟩
      have hz : z ∈ W b ⊔ G.Ksub b := by rw [(hW b).sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hz with ⟨w, hw, k, hk, rfl⟩
      refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      change G.T b w = G.T b (w + k)
      rw [map_add, LinearMap.mem_ker.mp hk, add_zero]
    exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq
  have hEW_mem : ∀ b x, x ∈ G.EW W (b + 1) ↔
      ∃ w0 ∈ W (b + 1), ∃ wp ∈ W (b + 2), ∃ wm ∈ W b, ∃ wt ∈ W (b + 1),
        x = w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt := fun b x ↦ by
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a1, ha1, t, ht, rfl⟩
      rcases Submodule.mem_sup.mp ha1 with ⟨a2, ha2, m, hm, rfl⟩
      rcases Submodule.mem_sup.mp ha2 with ⟨w0, hw0, q, hq, rfl⟩
      rcases hq with ⟨wp, hwp, rfl⟩
      rcases hm with ⟨wm, hwm, rfl⟩
      rcases ht with ⟨wt, hwt, rfl⟩
      exact ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
    · rintro ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
      exact Submodule.add_mem_sup
        (Submodule.add_mem_sup (Submodule.add_mem_sup hw0 ⟨wp, hwp, rfl⟩) ⟨wm, hwm, rfl⟩)
        ⟨wt, hwt, rfl⟩
  have hEW0_finrank : finrank K (G.EW W 0) = finrank K (G.I 1) := by
    let f0 : W 1 →ₗ[K] G.EW W 0 :=
      ((G.κ 0).comp (W 1).subtype).codRestrict (G.EW W 0) fun x ↦ ⟨x.1, x.2, rfl⟩
    have hinj : Function.Injective f0 := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨w, hw⟩ h0
      have hκ0 : G.κ 0 w = 0 := congrArg Subtype.val h0
      have hT1 : G.T 1 w = 0 := by
        have := congrArg (G.d 0) hκ0
        rw [G.d_comp_κ_eq_neg_T, map_zero, neg_eq_zero] at this
        exact this
      exact Subtype.ext (hT_inj 1 w hw hT1)
    have hsurj : Function.Surjective f0 := by
      rintro ⟨_, ⟨w, hw, rfl⟩⟩; exact ⟨⟨w, hw⟩, rfl⟩
    rw [← (LinearEquiv.ofBijective f0 ⟨hinj, hsurj⟩).finrank_eq, hW_finrank 1]
  have hEW_succ_finrank : ∀ b, finrank K (G.EW W (b + 1)) =
      2 * finrank K (G.I (b + 1)) + finrank K (G.I (b + 2)) + finrank K (G.I b) := fun b ↦ by
    let φ : (W (b + 1) × W (b + 2) × W b × W (b + 1)) →ₗ[K] G.EW W (b + 1) :=
      { toFun := fun q ↦
          ⟨q.1.1 + G.κ (b + 1) q.2.1.1 + G.d b q.2.2.1.1 + G.T (b + 1) q.2.2.2.1,
            (hEW_mem b _).mpr ⟨q.1.1, q.1.2, q.2.1.1, q.2.1.2, q.2.2.1.1, q.2.2.1.2,
              q.2.2.2.1, q.2.2.2.2, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
          abel)
        map_smul' := fun r x ↦ Subtype.ext <| by simp only [Prod.smul_fst, Prod.smul_snd,
          SetLike.val_smul, map_smul, RingHom.id_apply, smul_add] }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨w0, h0⟩, ⟨wp, hp⟩, ⟨wm, hm⟩, ⟨wt, ht⟩⟩ hq
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        G.EW_directSum_inj W hW b h0 hp hm ht (congrArg Subtype.val hq)
      rfl
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem b x).mp hx
      exact ⟨(⟨w0, h0⟩, ⟨wp, hp⟩, ⟨wm, hm⟩, ⟨wt, ht⟩), rfl⟩
    rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      hW_finrank (b + 1), hW_finrank (b + 2), hW_finrank b]
    ring
  have hEW_d : ∀ b, ∀ x ∈ G.EW W b, G.d b x ∈ G.EW W (b + 1) := fun b x hx ↦ by
    cases b with
    | zero =>
      rcases hx with ⟨w, hw, rfl⟩
      rw [G.d_comp_κ_eq_neg_T]
      exact (hEW_mem 0 _).mpr ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, -w, neg_mem hw,
        by simp⟩
    | succ m =>
      obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem m x).mp hx
      have hd_sq : G.d (m + 1) (G.d m wm) = 0 := LinearMap.congr_fun (G.d_sq m) wm
      rw [map_add, map_add, map_add, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, add_zero]
      exact (hEW_mem (m + 1) _).mpr ⟨0, zero_mem _, 0, zero_mem _, w0, h0, -wp, neg_mem hp,
        by simp⟩
  have hEW_κ : ∀ b, ∀ x ∈ G.EW W (b + 1), G.κ b x ∈ G.EW W b := fun b x hx ↦ by
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem b x).mp hx
    have hκ_sq : G.κ b (G.κ (b + 1) wp) = 0 := LinearMap.congr_fun (G.κ_sq b) wp
    rw [map_add, map_add, map_add, hκ_sq, add_zero, G.κ_comp_T, add_zero]
    cases b with
    | zero =>
      rw [hW0_bot, Submodule.mem_bot] at hm; subst hm
      rw [map_zero, map_zero, add_zero]
      exact ⟨w0, h0, rfl⟩
    | succ m =>
      exact (hEW_mem m _).mpr ⟨0, zero_mem _, w0, h0, 0, zero_mem _, wm, hm,
        by simp only [zero_add, map_zero, add_zero]; rfl⟩
  have hEW_d_exact : ∀ b, ∀ x ∈ G.EW W (b + 1), G.d (b + 1) x = 0 →
      ∃ y ∈ G.EW W b, G.d b y = x := fun b x hx hdx ↦ by
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem b x).mp hx
    have hd_sq : G.d (b + 1) (G.d b wm) = 0 := LinearMap.congr_fun (G.d_sq b) wm
    rw [map_add, map_add, map_add, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, add_zero] at hdx
    have hsum0 : (0 : N (b + 2)) + G.κ (b + 2) 0 + G.d (b + 1) w0 + G.T (b + 2) (-wp) = 0 := by
      simpa [sub_eq_add_neg] using hdx
    obtain ⟨_, _, hw0, hwp⟩ := G.EW_directSum_inj W hW (b + 1) (zero_mem _) (zero_mem _) h0
      (neg_mem hp) hsum0
    have hwp0 : wp = 0 := neg_eq_zero.mp hwp
    subst hw0; subst hwp0
    refine ⟨wm - G.κ b wt, ?_, ?_⟩
    · cases b with
      | zero =>
        rw [hW0_bot, Submodule.mem_bot] at hm; subst hm
        rw [zero_sub]
        exact neg_mem ⟨wt, ht, rfl⟩
      | succ m =>
        exact (hEW_mem m _).mpr ⟨wm, hm, -wt, neg_mem ht, 0, zero_mem _, 0, zero_mem _,
          by simp [sub_eq_add_neg]⟩
    · rw [map_sub, G.d_comp_κ_eq_neg_T, sub_neg_eq_add]; simp
  have hEW_top_ge2 : ∀ b, 2 ≤ b → G.EW W b = ⊤ := by
    have hdown : ∀ k b, b = p + 1 - k → 2 ≤ b → G.EW W b = ⊤ := fun k ↦ by
      induction k with
      | zero =>
        intro b hb _
        have := G.subsingleton_gt b (by omega)
        ext x; simp [Subsingleton.elim x 0]
      | succ k ih =>
        intro b hb hb2
        by_cases hgt : p < b
        · have := G.subsingleton_gt b hgt
          ext x; simp [Subsingleton.elim x 0]
        · have hnext : G.EW W (b + 1) = ⊤ := ih (b + 1) (by omega) (by omega)
          ext x; simp only [Submodule.mem_top, iff_true]
          have hdx_mem : G.d b x ∈ G.EW W (b + 1) := by rw [hnext]; trivial
          have hddx : G.d (b + 1) (G.d b x) = 0 := LinearMap.congr_fun (G.d_sq b) x
          obtain ⟨e, he, hde⟩ := hEW_d_exact b (G.d b x) hdx_mem hddx
          have hdy : G.d b (x - e) = 0 := by rw [map_sub, hde, sub_self]
          obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel (by omega)).symm⟩
          have hy_range : x - e ∈ LinearMap.range (G.d m) := by
            rw [← G.d_exact_ge2 m (by omega)]; exact LinearMap.mem_ker.mpr hdy
          rcases hy_range with ⟨z, hz⟩
          have hz_split : z ∈ W m ⊔ G.Ksub m := by rw [(hW m).sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hz_split with ⟨w, hw, k₀, hk₀, rfl⟩
          have hker_κ : (x - e - G.d m w) ∈ LinearMap.ker (G.κ m) := by
            rw [LinearMap.mem_ker, ← hz, map_add, add_sub_cancel_left]
            exact LinearMap.mem_ker.mp hk₀
          rw [G.κ_exact m] at hker_κ
          rcases hker_κ with ⟨v, hv⟩
          have hv_mem : v ∈ G.EW W (m + 1 + 1) := by rw [hnext]; trivial
          have hκv : G.κ (m + 1) v ∈ G.EW W (m + 1) := hEW_κ (m + 1) v hv_mem
          have hdw : G.d m w ∈ G.EW W (m + 1) :=
            (hEW_mem m _).mpr ⟨0, zero_mem _, 0, zero_mem _, w, hw, 0, zero_mem _, by simp⟩
          have hxeq : x = e + G.d m w + G.κ (m + 1) v := by rw [hv]; abel
          rw [hxeq]
          exact add_mem (add_mem he hdw) hκv
    intro b hb2
    by_cases hle : b ≤ p + 1
    · exact hdown (p + 1 - b) b (by omega) hb2
    · have := G.subsingleton_gt b (by omega)
      ext x; simp [Subsingleton.elim x 0]
  have hrange_d0 : LinearMap.range (G.d 0) = G.I 1 := by
    ext y; constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := G.κ0_surj x
      exact ⟨-z, by rw [map_neg, ← G.d_comp_κ_eq_neg_T]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨-G.κ 0 z, by rw [map_neg, G.d_comp_κ_eq_neg_T, neg_neg]⟩
  have hcompl0 : IsCompl (G.EW W 0) (LinearMap.ker (G.d 0)) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro _ ⟨w, hw, rfl⟩ hker
      have hT1 : G.T 1 w = 0 := by
        have := LinearMap.mem_ker.mp hker
        rw [G.d_comp_κ_eq_neg_T, neg_eq_zero] at this; exact this
      rw [hT_inj 1 w hw hT1, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdx : G.d 0 x ∈ G.I 1 := hrange_d0 ▸ ⟨x, rfl⟩
      rcases hdx with ⟨z, hz⟩
      have hz_split : z ∈ W 1 ⊔ G.Ksub 1 := by rw [(hW 1).sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hz_split with ⟨w, hw, k₀, hk₀, rfl⟩
      have hdx_eq : G.d 0 x = G.d 0 (-G.κ 0 w) := by
        rw [map_neg, G.d_comp_κ_eq_neg_T, neg_neg, ← hz, map_add, LinearMap.mem_ker.mp hk₀,
          add_zero]
      have hmem0 : -G.κ 0 w ∈ G.EW W 0 := neg_mem ⟨w, hw, rfl⟩
      have hmemk : x - (-G.κ 0 w) ∈ LinearMap.ker (G.d 0) := by
        rw [LinearMap.mem_ker, map_sub, hdx_eq, sub_self]
      rw [show x = (-G.κ 0 w) + (x - (-G.κ 0 w)) by abel]
      exact Submodule.add_mem_sup hmem0 hmemk
  have hsup1 : G.EW W 1 ⊔ LinearMap.ker (G.d 1) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hdx_mem : G.d 1 x ∈ G.EW W 2 := by rw [hEW_top_ge2 2 le_rfl]; trivial
    have hddx : G.d 2 (G.d 1 x) = 0 := LinearMap.congr_fun (G.d_sq 1) x
    obtain ⟨e, he, hde⟩ := hEW_d_exact 1 (G.d 1 x) hdx_mem hddx
    have hker : x - e ∈ LinearMap.ker (G.d 1) := by rw [LinearMap.mem_ker, map_sub, hde, sub_self]
    rw [show x = e + (x - e) by abel]
    exact Submodule.add_mem_sup he hker
  obtain ⟨M1_sub, hM1_compl⟩ :=
    Submodule.exists_isCompl ((G.EW W 1).comap (LinearMap.ker (G.d 1)).subtype)
  let M1 : Submodule K (N 1) := M1_sub.map (LinearMap.ker (G.d 1)).subtype
  have hM1_le_ker : M1 ≤ LinearMap.ker (G.d 1) := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hcompl1 : IsCompl (G.EW W 1) M1 := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x hxE ⟨⟨y, hyk⟩, hyM, rfl⟩
      have hmem : (⟨y, hyk⟩ : LinearMap.ker (G.d 1)) ∈
          (G.EW W 1).comap (LinearMap.ker (G.d 1)).subtype := hxE
      have h0 := Submodule.disjoint_def.mp hM1_compl.disjoint ⟨y, hyk⟩ hmem hyM
      exact congrArg Subtype.val h0
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x ∈ G.EW W 1 ⊔ LinearMap.ker (G.d 1) := by rw [hsup1]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨e, he, k, hk, rfl⟩
      have hk_split : (⟨k, hk⟩ : LinearMap.ker (G.d 1)) ∈
          (G.EW W 1).comap (LinearMap.ker (G.d 1)).subtype ⊔ M1_sub := by
        rw [hM1_compl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hk_split with ⟨⟨a, hak⟩, haE, ⟨m, hmk⟩, hmM, hkm⟩
      have hkeq : k = a + m := (congrArg Subtype.val hkm).symm
      rw [hkeq, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem he haE) ⟨⟨m, hmk⟩, hmM, rfl⟩
  let M'' : ∀ b, Submodule K (N b)
    | 0 => LinearMap.ker (G.d 0)
    | 1 => M1
    | _ + 2 => ⊥
  have hM1_κ : ∀ x ∈ M'' 1, G.κ 0 x ∈ M'' 0 := fun x hx ↦ by
    rw [LinearMap.mem_ker, G.d_comp_κ_eq_neg_T, neg_eq_zero, GradedCartierOps.T,
      LinearMap.comp_apply, LinearMap.mem_ker.mp (hM1_le_ker hx), map_zero]
  let κM : M'' 1 →ₗ[K] M'' 0 :=
    ((G.κ 0).comp (M'' 1).subtype).codRestrict (M'' 0) fun ⟨x, hx⟩ ↦ hM1_κ x hx
  have hκM_bij : Function.Bijective κM := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      have hker : x ∈ LinearMap.ker (G.κ 0) := LinearMap.mem_ker.mpr (congrArg Subtype.val h0)
      rw [G.κ_exact 0] at hker
      rcases hker with ⟨v, rfl⟩
      have hv_mem : v ∈ G.EW W 2 := by rw [hEW_top_ge2 2 le_rfl]; trivial
      exact Subtype.ext (Submodule.disjoint_def.mp hcompl1.disjoint _ (hEW_κ 1 v hv_mem) hx)
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := G.κ0_surj y
      have hz : z ∈ G.EW W 1 ⊔ M'' 1 := by rw [hcompl1.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hz with ⟨e, he, m, hm, rfl⟩
      have hmem_add : G.κ 0 e + G.κ 0 m ∈ M'' 0 := by rwa [← map_add]
      have hκe_mem0 : G.κ 0 e ∈ M'' 0 := by
        have := sub_mem hmem_add (hM1_κ m hm); simpa using this
      have hκe_0 : G.κ 0 e = 0 :=
        Submodule.disjoint_def.mp hcompl0.disjoint _ (hEW_κ 0 e he) hκe_mem0
      exact ⟨⟨m, hm⟩, Subtype.ext (by
        change G.κ 0 m = G.κ 0 (e + m)
        rw [map_add, hκe_0]
        exact (zero_add _).symm)⟩
  refine ⟨W, M'', hW, ?_, hEW0_finrank, hEW_succ_finrank, hEW_d, hEW_κ, ?_, rfl, ?_, hM1_κ,
    ⟨LinearEquiv.ofBijective κM hκM_bij, fun _ ↦ rfl⟩, hrange_d0⟩
  · intro b; rcases b with _ | _ | b
    · exact hcompl0
    · exact hcompl1
    · rw [hEW_top_ge2 (b + 2) (by omega)]; exact isCompl_top_bot
  · intro b hb; rcases b with _ | _ | b <;> [omega; omega; rfl]
  · intro b x hx; rcases b with _ | _ | b
    · exact LinearMap.mem_ker.mp hx
    · exact LinearMap.mem_ker.mp (hM1_le_ker hx)
    · rw [(Submodule.mem_bot K).mp hx, map_zero]

private lemma GradedCartierOps.canonical_filtration_props {K : Type*} [Field K] {N : ℕ → Type*}
    [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)] [∀ b, FiniteDimensional K (N b)]
    {p c : ℕ} (G : GradedCartierOps (K := K) (N := N) p c) :
    (∀ b, G.I (b + 1) ≤ G.Ssub (b + 1) ∧ G.Ssub (b + 1) ≤ G.Ksub (b + 1)) ∧
    (∀ b, LinearMap.range (G.κ (b + 1)) ⊓ LinearMap.range (G.d b) = G.I (b + 1)) ∧
    (∀ b, (G.I (b + 1)).comap (G.κ (b + 1)) = G.Ksub (b + 2)) ∧
    (∀ b, (G.I (b + 2)).comap (G.d (b + 1)) = G.Ksub (b + 1)) ∧
    (∀ b, 2 ≤ b → G.Ksub b = G.Ssub b) ∧
    LinearMap.range (G.d 0) = G.I 1 ∧
    (∀ x ∈ G.Ssub 1, G.κ 0 x = 0) ∧
    (∀ x ∈ G.Ksub 1, G.κ 0 x ∈ LinearMap.ker (G.d 0)) ∧
    (LinearMap.ker ((G.κ 0).comp (G.Ksub 1).subtype) =
      (G.Ssub 1).comap (G.Ksub 1).subtype) ∧
    (∀ y ∈ LinearMap.ker (G.d 0), ∃ x ∈ G.Ksub 1, G.κ 0 x = y) := by
  obtain ⟨W, M'', hW, hEW_compl, _, _, _, _, hM_ge2, hM0, hMd, hM1_κ, ⟨eM, heM⟩, hrange_d0⟩ :=
    G.E_module_decomp
  have hEW_mem : ∀ b x, x ∈ G.EW W (b + 1) ↔
      ∃ w0 ∈ W (b + 1), ∃ wp ∈ W (b + 2), ∃ wm ∈ W b, ∃ wt ∈ W (b + 1),
        x = w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt := fun b x ↦ by
    constructor
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a1, ha1, t, ht, rfl⟩
      rcases Submodule.mem_sup.mp ha1 with ⟨a2, ha2, m, hm, rfl⟩
      rcases Submodule.mem_sup.mp ha2 with ⟨w0, hw0, q, hq, rfl⟩
      rcases hq with ⟨wp, hwp, rfl⟩
      rcases hm with ⟨wm, hwm, rfl⟩
      rcases ht with ⟨wt, hwt, rfl⟩
      exact ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
    · rintro ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
      exact Submodule.add_mem_sup
        (Submodule.add_mem_sup (Submodule.add_mem_sup hw0 ⟨wp, hwp, rfl⟩) ⟨wm, hwm, rfl⟩)
        ⟨wt, hwt, rfl⟩
  have hEW_top : ∀ b, 2 ≤ b → G.EW W b = ⊤ := fun b hb ↦ by
    have hc := hEW_compl b; rw [hM_ge2 b hb] at hc
    have h1 := hc.sup_eq_top; rwa [sup_bot_eq] at h1
  have hT_eq_W : ∀ b (y : N b), y ∈ G.I b ↔ ∃ w ∈ W b, G.T b w = y := fun b y ↦ by
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x ∈ W b ⊔ G.Ksub b := by rw [(hW b).sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨w, hw, k, hk, rfl⟩
      exact ⟨w, hw, by rw [map_add, LinearMap.mem_ker.mp hk, add_zero]⟩
    · rintro ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  have hκ_mem : ∀ b x, x ∈ LinearMap.range (G.κ (b + 1)) ↔
      ∃ wp ∈ W (b + 2), ∃ wt ∈ W (b + 1), x = G.κ (b + 1) wp + G.T (b + 1) wt := fun b x ↦ by
    constructor
    · rintro ⟨y, rfl⟩
      have hy : y ∈ G.EW W (b + 2) := by rw [hEW_top (b + 2) (by omega)]; trivial
      obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem (b + 1) y).mp hy
      have hκ_sq : G.κ (b + 1) (G.κ (b + 2) wp) = 0 := LinearMap.congr_fun (G.κ_sq (b + 1)) wp
      rw [map_add, map_add, map_add, hκ_sq, add_zero, G.κ_comp_T, add_zero]
      exact ⟨w0, h0, wm, hm, rfl⟩
    · rintro ⟨wp, _, wt, _, rfl⟩
      exact ⟨wp + G.d (b + 1) wt, by rw [map_add]; rfl⟩
  have hd_mem : ∀ b x, x ∈ LinearMap.range (G.d b) ↔
      ∃ wm ∈ W b, ∃ wt ∈ W (b + 1), x = G.d b wm + G.T (b + 1) wt := fun b x ↦ by
    constructor
    · rintro ⟨y, rfl⟩
      cases b with
      | zero =>
        have hI1 : G.d 0 y ∈ G.I 1 := hrange_d0 ▸ ⟨y, rfl⟩
        obtain ⟨wt, ht, hwt⟩ := (hT_eq_W 1 _).mp hI1
        exact ⟨0, zero_mem _, wt, ht, by rw [map_zero]; exact hwt.symm.trans (zero_add _).symm⟩
      | succ m =>
        have hy : y ∈ G.EW W (m + 1) ⊔ M'' (m + 1) := by
          rw [(hEW_compl (m + 1)).sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy with ⟨e, he, q, hq, rfl⟩
        rw [map_add, hMd (m + 1) q hq, add_zero]
        obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem m e).mp he
        have hd_sq : G.d (m + 1) (G.d m wm) = 0 := LinearMap.congr_fun (G.d_sq m) wm
        rw [map_add, map_add, map_add, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, add_zero]
        exact ⟨w0, h0, -wp, neg_mem hp, by simp⟩
    · rintro ⟨wm, _, wt, _, rfl⟩
      exact ⟨wm - G.κ b wt, by rw [map_sub, G.d_comp_κ_eq_neg_T, sub_neg_eq_add]⟩
  have hI_le_S : ∀ b, G.I (b + 1) ≤ G.Ssub (b + 1) := fun b _ hx ↦ by
    rcases hx with ⟨y, rfl⟩
    exact Submodule.mem_sup_left ⟨G.d (b + 1) y, rfl⟩
  have hS_le_K : ∀ b, G.Ssub (b + 1) ≤ G.Ksub (b + 1) := fun b x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, q, hq, rfl⟩
    rw [GradedCartierOps.Ksub, LinearMap.mem_ker, map_add]
    rcases ha with ⟨y, rfl⟩
    rcases hq with ⟨z, rfl⟩
    rw [G.T_comp_κ, G.T_comp_d, add_zero]
  have hinf : ∀ b, LinearMap.range (G.κ (b + 1)) ⊓ LinearMap.range (G.d b) = G.I (b + 1) := by
    intro b; ext x; constructor
    · rintro ⟨hκx, hdx⟩
      obtain ⟨wp, hp, wt1, ht1, hx1⟩ := (hκ_mem b x).mp hκx
      obtain ⟨wm, hm, wt2, ht2, hx2⟩ := (hd_mem b x).mp hdx
      have hsum0 : (0 : N (b + 1)) + G.κ (b + 1) wp + G.d b (-wm) +
          G.T (b + 1) (wt1 - wt2) = 0 := by
        simp only [zero_add, map_neg, map_sub]
        have := hx1.symm.trans hx2
        rw [← sub_eq_zero] at this
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨_, hwp, _, _⟩ := G.EW_directSum_inj W hW b (zero_mem _) hp (neg_mem hm)
        (sub_mem ht1 ht2) hsum0
      subst hwp; rw [hx1, map_zero, zero_add]; exact ⟨wt1, rfl⟩
    · intro hx
      obtain ⟨w, hw, rfl⟩ := (hT_eq_W (b + 1) x).mp hx
      exact ⟨(hκ_mem b _).mpr ⟨0, zero_mem _, w, hw, by simp⟩,
        (hd_mem b _).mpr ⟨0, zero_mem _, w, hw, by simp⟩⟩
  have hκ_comap : ∀ b, (G.I (b + 1)).comap (G.κ (b + 1)) = G.Ksub (b + 2) := fun b ↦ by
    ext x; rw [Submodule.mem_comap, GradedCartierOps.Ksub, LinearMap.mem_ker]
    have hx : x ∈ G.EW W (b + 2) := by rw [hEW_top (b + 2) (by omega)]; trivial
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem (b + 1) x).mp hx
    have hTx : G.T (b + 2) (w0 + G.κ (b + 2) wp + G.d (b + 1) wm + G.T (b + 2) wt) =
        G.T (b + 2) w0 := by
      simp only [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq, add_zero]
    have hκx : G.κ (b + 1) (w0 + G.κ (b + 2) wp + G.d (b + 1) wm + G.T (b + 2) wt) =
        G.κ (b + 1) w0 + G.T (b + 1) wm := by
      have hκ_sq : G.κ (b + 1) (G.κ (b + 2) wp) = 0 := LinearMap.congr_fun (G.κ_sq (b + 1)) wp
      simp only [map_add, hκ_sq, G.κ_comp_T, add_zero]; rfl
    rw [hTx, hκx]
    constructor
    · intro hmem
      obtain ⟨w', hw', hw'eq⟩ := (hT_eq_W (b + 1) _).mp hmem
      have hsum0 : (0 : N (b + 1)) + G.κ (b + 1) w0 + G.d b 0 + G.T (b + 1) (wm - w') = 0 := by
        simp only [zero_add, map_zero, map_sub]
        have := hw'eq.symm
        rw [← sub_eq_zero] at this
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨_, hw0, _, _⟩ := G.EW_directSum_inj W hW b (zero_mem _) h0 (zero_mem _)
        (sub_mem hm hw') hsum0
      rw [hw0, map_zero]
    · intro hTw0
      have hw0 : w0 = 0 :=
        Submodule.disjoint_def.mp (hW (b + 2)).disjoint w0 h0 (LinearMap.mem_ker.mpr hTw0)
      rw [hw0, map_zero, zero_add]; exact ⟨wm, rfl⟩
  have hd_comap : ∀ b, (G.I (b + 2)).comap (G.d (b + 1)) = G.Ksub (b + 1) := fun b ↦ by
    ext x; rw [Submodule.mem_comap, GradedCartierOps.Ksub, LinearMap.mem_ker]
    have hx : x ∈ G.EW W (b + 1) ⊔ M'' (b + 1) := by rw [(hEW_compl (b + 1)).sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨e, he, q, hq, rfl⟩
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem b e).mp he
    have hTq : G.T (b + 1) q = 0 := by
      rw [GradedCartierOps.T, LinearMap.comp_apply, hMd (b + 1) q hq, map_zero]
    have hTx : G.T (b + 1) (w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt + q) =
        G.T (b + 1) w0 := by
      simp only [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq, hTq, add_zero]
    have hdx : G.d (b + 1) (w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt + q) =
        G.d (b + 1) w0 - G.T (b + 2) wp := by
      have hd_sq : G.d (b + 1) (G.d b wm) = 0 := LinearMap.congr_fun (G.d_sq b) wm
      simp only [map_add, G.d_comp_κ_eq_neg_T, hd_sq, G.d_comp_T, hMd (b + 1) q hq, add_zero,
        sub_eq_add_neg]
    rw [hTx, hdx]
    constructor
    · intro hmem
      obtain ⟨w', hw', hw'eq⟩ := (hT_eq_W (b + 2) _).mp hmem
      have hsum0 : (0 : N (b + 2)) + G.κ (b + 2) 0 + G.d (b + 1) w0 +
          G.T (b + 2) (-wp - w') = 0 := by
        simp only [zero_add, map_zero, map_sub, map_neg]
        have := hw'eq.symm
        rw [← sub_eq_zero] at this
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨_, _, hw0, _⟩ := G.EW_directSum_inj W hW (b + 1) (zero_mem _) (zero_mem _) h0
        (sub_mem (neg_mem hp) hw') hsum0
      rw [hw0, map_zero]
    · intro hTw0
      have hw0 : w0 = 0 :=
        Submodule.disjoint_def.mp (hW (b + 1)).disjoint w0 h0 (LinearMap.mem_ker.mpr hTw0)
      rw [hw0, map_zero, zero_sub]; exact ⟨-wp, by rw [map_neg]⟩
  have hKS_ge2 : ∀ b, 2 ≤ b → G.Ksub b = G.Ssub b := fun b hb2 ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    apply le_antisymm _ (hS_le_K m)
    intro x hx
    have hxEW : x ∈ G.EW W (m + 1) := by rw [hEW_top (m + 1) hb2]; trivial
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (hEW_mem m x).mp hxEW
    have hTw0 : G.T (m + 1) w0 = 0 := by
      have := LinearMap.mem_ker.mp hx
      simp only [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq, add_zero] at this
      exact this
    have hw0 : w0 = 0 :=
      Submodule.disjoint_def.mp (hW (m + 1)).disjoint w0 h0 (LinearMap.mem_ker.mpr hTw0)
    subst hw0; rw [zero_add, add_assoc]
    exact Submodule.add_mem_sup ⟨wp, rfl⟩ ((hd_mem m _).mpr ⟨wm, hm, wt, ht, rfl⟩)
  have hκS1 : ∀ x ∈ G.Ssub 1, G.κ 0 x = 0 := fun x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, q, hq, rfl⟩
    rw [map_add]
    rcases ha with ⟨y, rfl⟩
    rcases hq with ⟨z, rfl⟩
    have h1 : G.κ 0 (G.κ 1 y) = 0 := LinearMap.congr_fun (G.κ_sq 0) y
    have h2 : G.κ 0 (G.d 0 z) = 0 := LinearMap.congr_fun G.T0_zero z
    rw [h1, h2, add_zero]
  have hκK1 : ∀ x ∈ G.Ksub 1, G.κ 0 x ∈ LinearMap.ker (G.d 0) := fun x hx ↦ by
    rw [LinearMap.mem_ker, G.d_comp_κ_eq_neg_T, LinearMap.mem_ker.mp hx, neg_zero]
  have hκK1_ker : LinearMap.ker ((G.κ 0).comp (G.Ksub 1).subtype) =
      (G.Ssub 1).comap (G.Ksub 1).subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mem_comap]
    constructor
    · intro h0
      have hxκ : x ∈ LinearMap.ker (G.κ 0) := LinearMap.mem_ker.mpr h0
      rw [G.κ_exact 0] at hxκ
      exact Submodule.mem_sup_left hxκ
    · intro hxS; exact hκS1 x hxS
  have hκK1_surj : ∀ y ∈ LinearMap.ker (G.d 0), ∃ x ∈ G.Ksub 1, G.κ 0 x = y := fun y hy ↦ by
    have hyM : y ∈ M'' 0 := hM0 ▸ hy
    let z := eM.symm ⟨y, hyM⟩
    refine ⟨z.1, ?_, ?_⟩
    · rw [GradedCartierOps.Ksub, LinearMap.mem_ker, GradedCartierOps.T, LinearMap.comp_apply,
        hMd 1 z.1 z.2, map_zero]
    · rw [← heM z, LinearEquiv.apply_symm_apply]
  exact ⟨fun b ↦ ⟨hI_le_S b, hS_le_K b⟩, hinf, hκ_comap, hd_comap, hKS_ge2, hrange_d0,
    hκS1, hκK1, hκK1_ker, hκK1_surj⟩

private noncomputable def quotProdEquivProdQuot {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : Submodule K M) (Q : Submodule K N) :
    ((M × N) ⧸ P.prod Q) ≃ₗ[K] (M ⧸ P) × (N ⧸ Q) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (P.prod Q) (LinearMap.prodMap P.mkQ Q.mkQ) fun ⟨a, b⟩ hab ↦ by
      rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero]
      exact ⟨(Submodule.Quotient.mk_eq_zero P).mpr hab.1,
        (Submodule.Quotient.mk_eq_zero Q).mpr hab.2⟩) <| by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨a, b⟩, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_prod]
      have h1 : P.mkQ a = 0 := congrArg Prod.fst hq
      have h2 : Q.mkQ b = 0 := congrArg Prod.snd hq
      exact ⟨(Submodule.Quotient.mk_eq_zero P).mp h1, (Submodule.Quotient.mk_eq_zero Q).mp h2⟩
    · rintro ⟨q₁, q₂⟩
      rcases Submodule.Quotient.mk_surjective _ q₁ with ⟨a, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ q₂ with ⟨b, rfl⟩
      exact ⟨Submodule.Quotient.mk (a, b), rfl⟩

private lemma GradedCartierOps.equivariant_first_isom {K : Type*} [Field K]
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (uA : Module.End K A) (uB : Module.End K B)
    (hf : ∀ x, f (uA x) = uB (f x))
    (Ksub : Submodule K A) (Isub : Submodule K B)
    (hK_inv : ∀ x ∈ Ksub, uA x ∈ Ksub) (hI_inv : ∀ y ∈ Isub, uB y ∈ Isub)
    (hK : Ksub = LinearMap.ker f) (hI : Isub = LinearMap.range f) :
    ∃ e : (A ⧸ Ksub) ≃ₗ[K] Isub,
      ∀ q, e (Submodule.mapQ Ksub Ksub uA hK_inv q) = (uB.restrict hI_inv) (e q) := by
  subst hK; subst hI
  let g : A →ₗ[K] LinearMap.range f := f.rangeRestrict
  have hker_g : LinearMap.ker g = LinearMap.ker f := by ext x; simp [g]
  have hsurj_g : Function.Surjective g := by rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨x, rfl⟩
  let e0 := Submodule.liftQ (LinearMap.ker f) g (le_of_eq hker_g.symm)
  refine ⟨LinearEquiv.ofBijective e0 ⟨?_, ?_⟩, fun q ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero, ← hker_g]; exact LinearMap.mem_ker.mpr hq
  · intro z; rcases hsurj_g z with ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩
  · rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    apply Subtype.ext; exact hf x

private lemma GradedCartierOps.equivariant_sup_quotient_of_eq {K : Type*} [Field K]
    {A : Type*} [AddCommGroup A] [Module K A]
    (u : Module.End K A) (S P Q R : Submodule K A)
    (hS : S = P ⊔ Q) (hinf : P ⊓ Q = R)
    (hS_inv : ∀ x ∈ S, u x ∈ S)
    (hP_inv : ∀ x ∈ P, u x ∈ P) (hQ_inv : ∀ x ∈ Q, u x ∈ Q) (hR_inv : ∀ x ∈ R, u x ∈ R) :
    ∃ e : (S ⧸ R.comap S.subtype) ≃ₗ[K]
        (P ⧸ R.comap P.subtype) × (Q ⧸ R.comap Q.subtype),
      ∀ q, e (Submodule.mapQ (R.comap S.subtype) (R.comap S.subtype)
          (u.restrict hS_inv) (fun ⟨x, _⟩ hx ↦ hR_inv x hx) q) =
        (LinearMap.prodMap
          (Submodule.mapQ (R.comap P.subtype) (R.comap P.subtype) (u.restrict hP_inv)
            (fun ⟨x, _⟩ hx ↦ hR_inv x hx))
          (Submodule.mapQ (R.comap Q.subtype) (R.comap Q.subtype) (u.restrict hQ_inv)
            (fun ⟨x, _⟩ hx ↦ hR_inv x hx))) (e q) := by
  subst hS
  have hRQ : R ≤ Q := hinf ▸ inf_le_right
  let addMap : (P × Q) →ₗ[K] (P ⊔ Q : Submodule K A) :=
    { toFun := fun pq ↦ ⟨pq.1.1 + pq.2.1, Submodule.add_mem_sup pq.1.2 pq.2.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun r _ ↦ Subtype.ext (by simp [smul_add]) }
  let φ : (P × Q) →ₗ[K] ((P ⊔ Q : Submodule K A) ⧸ R.comap (P ⊔ Q).subtype) :=
    (R.comap (P ⊔ Q).subtype).mkQ.comp addMap
  have hker_φ : LinearMap.ker φ = (R.comap P.subtype).prod (R.comap Q.subtype) := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [LinearMap.mem_ker, Submodule.mem_prod, Submodule.mem_comap, Submodule.mem_comap]
    change (R.comap (P ⊔ Q).subtype).mkQ ⟨a + b, _⟩ = 0 ↔ a ∈ R ∧ b ∈ R
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change a + b ∈ R ↔ a ∈ R ∧ b ∈ R
    constructor
    · intro hab
      have haR : a ∈ R := by
        have h1 : a = (a + b) - b := by abel
        have haQ : a ∈ Q := by rw [h1]; exact Q.sub_mem (hRQ hab) hb
        rw [← hinf]; exact ⟨ha, haQ⟩
      have hbR : b ∈ R := by
        have h1 : b = (a + b) - a := by abel
        rw [h1]; exact R.sub_mem hab haR
      exact ⟨haR, hbR⟩
    · rintro ⟨haR, hbR⟩; exact R.add_mem haR hbR
  have hsurj_φ : Function.Surjective φ := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  let ePQ : ((P × Q) ⧸ (R.comap P.subtype).prod (R.comap Q.subtype)) ≃ₗ[K]
      ((P ⊔ Q : Submodule K A) ⧸ R.comap (P ⊔ Q).subtype) :=
    LinearEquiv.ofBijective (Submodule.liftQ _ φ (le_of_eq hker_φ.symm)) <| by
      refine ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_zero]; intro q hq
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        rw [Submodule.Quotient.mk_eq_zero, ← hker_φ]; exact LinearMap.mem_ker.mpr hq
      · intro z; rcases hsurj_φ z with ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩
  let eSplit := quotProdEquivProdQuot K (R.comap P.subtype) (R.comap Q.subtype)
  refine ⟨ePQ.symm.trans eSplit, fun q ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  have h1 : (Submodule.Quotient.mk ⟨a + b, Submodule.add_mem_sup ha hb⟩ :
      (P ⊔ Q : Submodule K A) ⧸ R.comap (P ⊔ Q).subtype) =
      ePQ (Submodule.Quotient.mk (⟨a, ha⟩, ⟨b, hb⟩)) := rfl
  have h2 : Submodule.mapQ (R.comap (P ⊔ Q).subtype) (R.comap (P ⊔ Q).subtype)
      (u.restrict hS_inv) (fun ⟨x, _⟩ hx ↦ hR_inv x hx)
      (Submodule.Quotient.mk ⟨a + b, Submodule.add_mem_sup ha hb⟩) =
      ePQ (Submodule.Quotient.mk (⟨u a, hP_inv a ha⟩, ⟨u b, hQ_inv b hb⟩)) := by
    change Submodule.Quotient.mk (p := R.comap (P ⊔ Q).subtype) ⟨u (a + b), _⟩ =
      Submodule.Quotient.mk (p := R.comap (P ⊔ Q).subtype) ⟨u a + u b, _⟩
    congr 1; apply Subtype.ext; exact map_add u a b
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h2, ePQ.symm_apply_apply,
    h1, ePQ.symm_apply_apply]
  rfl

private lemma GradedCartierOps.equivariant_sub_quotient_isom {K : Type*} [Field K]
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (uA : Module.End K A) (uB : Module.End K B)
    (hf : ∀ x, f (uA x) = uB (f x))
    (K1 S1 : Submodule K A) (K0 : Submodule K B)
    (hK1_inv : ∀ x ∈ K1, uA x ∈ K1) (hS1_inv : ∀ x ∈ S1, uA x ∈ S1)
    (hK0_inv : ∀ y ∈ K0, uB y ∈ K0)
    (hmap : ∀ x ∈ K1, f x ∈ K0)
    (hker : ∀ x ∈ K1, f x = 0 ↔ x ∈ S1)
    (hsurj : ∀ y ∈ K0, ∃ x ∈ K1, f x = y) :
    ∃ e : (K1 ⧸ S1.comap K1.subtype) ≃ₗ[K] K0,
      ∀ q, e (Submodule.mapQ (S1.comap K1.subtype) (S1.comap K1.subtype)
          (uA.restrict hK1_inv) (fun ⟨x, _⟩ hx ↦ hS1_inv x hx) q) =
        (uB.restrict hK0_inv) (e q) := by
  let φ : K1 →ₗ[K] K0 := (f.comp K1.subtype).codRestrict K0 fun ⟨x, hx⟩ ↦ hmap x hx
  have hker_φ : LinearMap.ker φ = S1.comap K1.subtype := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    change (⟨f x, _⟩ : K0) = 0 ↔ x ∈ S1
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact hker x hx
  have hsurj_φ : Function.Surjective φ := by
    rintro ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := hsurj y hy; exact ⟨⟨x, hx⟩, rfl⟩
  let e0 := Submodule.liftQ (S1.comap K1.subtype) φ (le_of_eq hker_φ.symm)
  refine ⟨LinearEquiv.ofBijective e0 ⟨?_, ?_⟩, fun q ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero, ← hker_φ]; exact LinearMap.mem_ker.mpr hq
  · intro z; rcases hsurj_φ z with ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩
  · rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
    apply Subtype.ext; exact hf x

private lemma GradedCartierOps.equivariant_quotient_isom {K : Type*} [Field K]
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (uA : Module.End K A) (uB : Module.End K B)
    (hf : ∀ x, f (uA x) = uB (f x))
    (P : Submodule K A) (Q : Submodule K B)
    (hP_inv : ∀ x ∈ P, uA x ∈ P) (hQ_inv : ∀ y ∈ Q, uB y ∈ Q)
    (hcomap : Q.comap f = P) :
    have hrange_inv : ∀ y ∈ LinearMap.range f, uB y ∈ LinearMap.range f := by
      rintro _ ⟨x, rfl⟩; exact ⟨uA x, hf x⟩
    ∃ e : (A ⧸ P) ≃ₗ[K] (LinearMap.range f ⧸ Q.comap (LinearMap.range f).subtype),
      ∀ q, e (Submodule.mapQ P P uA hP_inv q) =
        Submodule.mapQ (Q.comap (LinearMap.range f).subtype)
          (Q.comap (LinearMap.range f).subtype) (uB.restrict hrange_inv)
          (fun ⟨y, _⟩ hy ↦ hQ_inv y hy) (e q) := by
  intro hrange_inv
  let g : A →ₗ[K] (LinearMap.range f ⧸ Q.comap (LinearMap.range f).subtype) :=
    (Q.comap (LinearMap.range f).subtype).mkQ.comp (f.rangeRestrict)
  have hker : LinearMap.ker g = P := by
    ext x
    rw [LinearMap.mem_ker, ← hcomap, Submodule.mem_comap]
    change (Q.comap (LinearMap.range f).subtype).mkQ ⟨f x, ⟨x, rfl⟩⟩ = 0 ↔ f x ∈ Q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    rfl
  have hsurj : Function.Surjective g := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
    exact ⟨x, rfl⟩
  let e0 := Submodule.liftQ P g (le_of_eq hker.symm)
  have hbij : Function.Bijective e0 := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero, ← hker]
      exact LinearMap.mem_ker.mpr hq
    · intro z
      rcases hsurj z with ⟨x, rfl⟩
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  refine ⟨LinearEquiv.ofBijective e0 hbij, fun q ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
  change Submodule.Quotient.mk (p := Q.comap (LinearMap.range f).subtype) ⟨f (uA x), _⟩ =
    Submodule.Quotient.mk (p := Q.comap (LinearMap.range f).subtype) ⟨uB (f x), _⟩
  congr 1; apply Subtype.ext; exact hf x

end GradedCartierAbstract

private lemma isCompl_map_linearEquiv {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) {A B : Submodule K M} (h : IsCompl A B) :
    IsCompl (A.map e.toLinearMap) (B.map e.toLinearMap) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro y hyA hyB
    rcases hyA with ⟨a, ha, rfl⟩
    rcases hyB with ⟨b, hb, hab⟩
    have hEq : b = a := e.injective hab
    subst hEq
    rw [Submodule.disjoint_def.mp h.disjoint b ha hb, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    have hmem : e.symm y ∈ A ⊔ B := by rw [h.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hy : y = e a + e b := by
      have := congrArg e hab
      rw [LinearEquiv.apply_symm_apply, map_add] at this
      exact this.symm
    rw [hy]
    exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

private noncomputable def quotEquivOfMap {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : Submodule K M) (Q : Submodule K N)
    (e : M ≃ₗ[K] N) (hmap : P.map e.toLinearMap = Q) :
    (M ⧸ P) ≃ₗ[K] (N ⧸ Q) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ P (Q.mkQ.comp e.toLinearMap) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, ← hmap]
      exact ⟨x, hx, rfl⟩) <| by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero]
      have hxQ : e x ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp hq
      rw [← hmap] at hxQ
      rcases hxQ with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · intro q
      rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk (e.symm y), by
        change Submodule.Quotient.mk (e (e.symm y)) = Submodule.Quotient.mk y
        rw [LinearEquiv.apply_symm_apply]⟩

private def DegPStrandExt (p d b : ℕ) : Type _ :=
  ↥(if b ≤ p then (⊤ : Submodule K (DegPStrand K p d b)) else ⊥)

private noncomputable instance degPStrandExtAddCommGroup (p d b : ℕ) :
    AddCommGroup (DegPStrandExt K p d b) := by
  unfold DegPStrandExt; infer_instance

private noncomputable instance degPStrandExtModule (p d b : ℕ) :
    Module K (DegPStrandExt K p d b) := by
  unfold DegPStrandExt; infer_instance

private noncomputable instance degPStrandExtFiniteDimensional (p d b : ℕ) :
    FiniteDimensional K (DegPStrandExt K p d b) := by
  unfold DegPStrandExt; infer_instance

private noncomputable def degPStrandExtEquiv {p d b : ℕ} (hb : b ≤ p) :
    DegPStrandExt K p d b ≃ₗ[K] DegPStrand K p d b :=
  (LinearEquiv.ofEq _ _ (show (if b ≤ p then (⊤ : Submodule K (DegPStrand K p d b)) else ⊥) = ⊤
    by simp only [hb, ↓reduceIte])).trans Submodule.topEquiv

private lemma finrank_ker_conj {A B C D : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (e₁ : A ≃ₗ[K] B) (e₂ : C ≃ₗ[K] D) (f : B →ₗ[K] C) :
    finrank K (LinearMap.ker (e₂.toLinearMap.comp (f.comp e₁.toLinearMap))) =
      finrank K (LinearMap.ker f) := by
  let eKer : LinearMap.ker (e₂.toLinearMap.comp (f.comp e₁.toLinearMap)) ≃ₗ[K] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨e₁ x.1, by
        have hx := LinearMap.mem_ker.mp x.2
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
        exact LinearMap.mem_ker.mpr (e₂.injective (by simpa using hx))⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      invFun := fun y ↦ ⟨e₁.symm y.1, by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero]⟩
      left_inv := fun _ ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ _) }
  exact eKer.finrank_eq

private lemma degPStrandExt_subsingleton (p : ℕ) [Fact p.Prime] [CharP K p] (d b : ℕ)
    (hb : p < b) : Subsingleton (DegPStrandExt K p d b) :=
  ⟨fun x y ↦ Subtype.ext <| by
    have hx := x.2
    have hy := y.2
    simp only [show ¬ b ≤ p by omega, ↓reduceIte, Submodule.mem_bot] at hx hy
    rw [hx, hy]⟩

private lemma degPStrandExt_κ_exact (p : ℕ) [Fact p.Prime] [CharP K p] (d b : ℕ) :
    let κ_ext (m : ℕ) : DegPStrandExt K p d (m + 1) →ₗ[K] DegPStrandExt K p d m :=
      if h : m < p then
        (degPStrandExtEquiv K (le_of_lt h)).symm.toLinearMap.comp
          ((degPStrandCongr K (Nat.add_sub_cancel m 1)).toLinearMap.comp
            ((strandKappa K p d (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) h).comp
              (degPStrandExtEquiv K (by omega : m + 1 ≤ p)).toLinearMap))
      else 0
    LinearMap.ker (κ_ext b) = LinearMap.range (κ_ext (b + 1)) := by
  intro κ_ext
  have hkc := degPStrand_koszul_and_cartier K p d (1 : Module.End K (Fin d → K))
  by_cases h1 : b + 1 < p
  · have h0 : b < p := by omega
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, κ_ext, h0, h1, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hker_eq := hkc.2.2.1 (b + 1) (by omega) h1
    have hiff : degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
        LinearMap.ker (strandKappa K p d (b + 1) (by omega) h0) ↔
        degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
        LinearMap.range ((degPStrandCongr K (Nat.add_sub_cancel (b + 1) 1)).toLinearMap.comp
          (strandKappa K p d (b + 2) (by omega) h1)) := by rw [hker_eq]
    constructor
    · intro hx0
      have hx_ker : degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
          LinearMap.ker (strandKappa K p d (b + 1) (by omega) h0) := by
        rw [LinearMap.mem_ker]
        exact (degPStrandCongr K (Nat.add_sub_cancel b 1)).injective
          ((degPStrandExtEquiv K (le_of_lt h0)).symm.injective (by simpa using hx0))
      rcases hiff.mp hx_ker with ⟨z, hz⟩
      refine ⟨(degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p)).symm z, ?_⟩
      rw [LinearEquiv.apply_symm_apply]
      apply (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact hz
    · rintro ⟨z, rfl⟩
      rw [LinearEquiv.apply_symm_apply]
      have hz_mem : degPStrandCongr K (Nat.add_sub_cancel (b + 1) 1)
          (strandKappa K p d (b + 2) (by omega) h1
            (degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p) z)) ∈
          LinearMap.ker (strandKappa K p d (b + 1) (by omega) h0) := by
        rw [hker_eq]; exact ⟨degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p) z, rfl⟩
      rw [LinearMap.mem_ker.mp hz_mem, map_zero, map_zero]
  · by_cases h0 : b < p
    · have hbp : b + 1 = p := by omega
      ext x
      simp only [LinearMap.mem_ker, LinearMap.mem_range, κ_ext, h0, h1, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
      constructor
      · intro hx0
        have hx_kap : strandKappa K p d (b + 1) (by omega) h0
            (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x) = 0 :=
          (degPStrandCongr K (Nat.add_sub_cancel b 1)).injective
            ((degPStrandExtEquiv K (le_of_lt h0)).symm.injective (by simpa using hx0))
        have hinj_p : ∀ (m : ℕ) (hm : m + 1 = p) (hm_lt : m < p)
            (y : DegPStrand K p d (m + 1)),
            strandKappa K p d (m + 1) (by omega) hm_lt y = 0 → y = 0 := by
          intro m hm hm_lt y hy; subst hm
          have hmem : y ∈ LinearMap.ker (strandKappa K (m + 1) d (m + 1) (by omega) le_rfl) :=
            LinearMap.mem_ker.mpr hy
          rw [hkc.2.2.2.1, Submodule.mem_bot] at hmem; exact hmem
        have hxeq : x = 0 := (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).injective
          (by rw [map_zero]; exact hinj_p b hbp h0 _ hx_kap)
        exact ⟨0, hxeq.symm⟩
      · rintro ⟨_, rfl⟩
        rw [map_zero, map_zero, map_zero, map_zero]
    · have := degPStrandExt_subsingleton (K := K) p d (b + 1) (by omega)
      ext x
      rw [Subsingleton.elim x 0]
      simp only [LinearMap.mem_ker, LinearMap.mem_range, map_zero]
      exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ trivial⟩

private lemma degPStrandExt_d_exact_ge2 (p : ℕ) [Fact p.Prime] [CharP K p] (d b : ℕ)
    (hb1 : 1 ≤ b) :
    let d_ext (m : ℕ) : DegPStrandExt K p d m →ₗ[K] DegPStrandExt K p d (m + 1) :=
      if h : m < p then
        (degPStrandExtEquiv K (by omega : m + 1 ≤ p)).symm.toLinearMap.comp
          ((strandDiff K p d m h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap)
      else 0
    LinearMap.ker (d_ext (b + 1)) = LinearMap.range (d_ext b) := by
  intro d_ext
  have hkc := degPStrand_koszul_and_cartier K p d (1 : Module.End K (Fin d → K))
  by_cases h1 : b + 1 < p
  · have h0 : b < p := by omega
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, d_ext, h0, h1, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hker_eq := hkc.2.2.2.2.2.2.1 (b + 1) (by omega) h1
    have hiff : degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
        LinearMap.ker (strandDiff K p d (b + 1) h1) ↔
        degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
        LinearMap.range
          ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ b + 1))).toLinearMap.comp
            (strandDiff K p d (b + 1 - 1) (by omega))) := by rw [hker_eq]
    constructor
    · intro hx0
      have hx_ker : degPStrandExtEquiv K (by omega : b + 1 ≤ p) x ∈
          LinearMap.ker (strandDiff K p d (b + 1) h1) :=
        LinearMap.mem_ker.mpr ((degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p)).symm.injective
          (by simpa using hx0))
      rcases hiff.mp hx_ker with ⟨z, hz⟩
      refine ⟨(degPStrandExtEquiv K (le_of_lt h0)).symm z, ?_⟩
      rw [LinearEquiv.apply_symm_apply]
      apply (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact hz
    · rintro ⟨z, rfl⟩
      rw [LinearEquiv.apply_symm_apply]
      have hz_mem : strandDiff K p d b h0 (degPStrandExtEquiv K (le_of_lt h0) z) ∈
          LinearMap.ker (strandDiff K p d (b + 1) h1) := by
        rw [hker_eq]; exact ⟨degPStrandExtEquiv K (le_of_lt h0) z, rfl⟩
      rw [LinearMap.mem_ker.mp hz_mem, map_zero]
  · by_cases h0 : b < p
    · have hbp : b + 1 = p := by omega
      ext x
      simp only [LinearMap.mem_ker, LinearMap.mem_range, d_ext, h0, h1, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply, true_iff]
      have hsurj_p : ∀ (m : ℕ) (hm : m + 1 = p) (hm_lt : m < p)
          (y : DegPStrand K p d (m + 1)), ∃ z : DegPStrand K p d m,
            strandDiff K p d m hm_lt z = y := by
        intro m hm hm_lt y
        subst hm
        have hmem : y ∈ LinearMap.range
            ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ m + 1))).toLinearMap.comp
              (strandDiff K (m + 1) d (m + 1 - 1) (by omega))) := by
          rw [hkc.2.2.2.2.2.2.2.1]; trivial
        rcases hmem with ⟨z, hz⟩
        exact ⟨z, hz⟩
      obtain ⟨z, hz⟩ := hsurj_p b hbp h0 (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x)
      refine ⟨(degPStrandExtEquiv K (le_of_lt h0)).symm z, ?_⟩
      rw [LinearEquiv.apply_symm_apply, hz, LinearEquiv.symm_apply_apply]
    · have := degPStrandExt_subsingleton (K := K) p d (b + 1) (by omega)
      ext x
      rw [Subsingleton.elim x 0]
      simp only [LinearMap.mem_ker, LinearMap.mem_range, map_zero]
      exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ trivial⟩

private noncomputable def degPStrandCartierOps (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    GradedCartierOps (K := K) (N := DegPStrandExt K p d) p d :=
  { d := fun b ↦
      if h : b < p then
        (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).symm.toLinearMap.comp
          ((strandDiff K p d b h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap)
      else 0
    κ := fun b ↦
      if h : b < p then
        (degPStrandExtEquiv K (le_of_lt h)).symm.toLinearMap.comp
          ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
            ((strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h).comp
              (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).toLinearMap))
      else 0
    u := fun b ↦
      if h : b ≤ p then
        (degPStrandExtEquiv K h).symm.toLinearMap.comp
          ((strandAct K u b).comp (degPStrandExtEquiv K h).toLinearMap)
      else 0
    subsingleton_gt := fun b hb ↦ degPStrandExt_subsingleton (K := K) p d b hb
    κ_sq := fun b ↦ by
      ext x
      by_cases h1 : b + 1 < p
      · have h0 : b < p := by omega
        simp only [h0, h1, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, LinearMap.zero_apply]
        have hsq : strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h0
            (degPStrandCongr K (Nat.add_sub_cancel (b + 1) 1)
              (strandKappa K p d (b + 1 + 1) (Nat.succ_le_succ (Nat.zero_le (b + 1))) h1
                (degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p) x))) = 0 :=
          LinearMap.congr_fun
            (strandKappa_sq K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h1)
            (degPStrandExtEquiv K (by omega : b + 1 + 1 ≤ p) x)
        rw [hsq, map_zero, map_zero]
      · simp [h1]
    d_sq := fun b ↦ by
      ext x
      by_cases h1 : b + 1 < p
      · have h0 : b < p := by omega
        simp only [h0, h1, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, LinearMap.zero_apply]
        have hsq := LinearMap.congr_fun (strandDiff_sq K p d b h1)
          (degPStrandExtEquiv K (le_of_lt h0) x)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hsq
        rw [hsq, map_zero]
      · simp [h1]
    anticomm := fun b ↦ by
      have hac := strandDiff_comp_strandKappa_add_eq_zero K p d
      ext x
      by_cases h1 : b + 1 < p
      · have h0 : b < p := by omega
        simp only [h0, h1, ↓reduceDIte, LinearMap.add_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.zero_apply]
        rw [← map_add]
        have hsum := LinearMap.congr_fun (hac.2.1 (b + 1) (by omega) h1)
          (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.zero_apply, strandT] at hsum
        have hfirst : strandDiff K p d b h0
            (degPStrandCongr K (Nat.add_sub_cancel b 1)
              (strandKappa K p d (b + 1) (by omega) h0
                (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x))) =
            degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ b + 1))
              (strandDiff K p d (b + 1 - 1) (by omega)
                (strandKappa K p d (b + 1) (by omega) h0
                  (degPStrandExtEquiv K (by omega : b + 1 ≤ p) x))) := rfl
        rw [hfirst, hsum, map_zero]
      · by_cases h0 : b < p
        · have hbp : b + 1 = p := by omega
          simp only [h0, h1, ↓reduceDIte, LinearMap.add_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.zero_apply, add_zero]
          have htop : ∀ (m : ℕ) (hm : m + 1 = p) (hm_lt : m < p) (y : DegPStrand K p d (m + 1)),
              strandDiff K p d m hm_lt
                (degPStrandCongr K (Nat.add_sub_cancel m 1)
                  (strandKappa K p d (m + 1) (by omega) hm_lt y)) = 0 := by
            intro m hm hm_lt y
            subst hm
            exact LinearMap.congr_fun hac.2.2 y
          rw [htop b hbp h0, map_zero]
        · simp [h0, h1]
    T0_zero := by
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      ext x
      simp only [hp0, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.zero_apply]
      have h0 := LinearMap.congr_fun (strandDiff_comp_strandKappa_add_eq_zero K p d).1
        (degPStrandExtEquiv K (Nat.zero_le p) x)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      have hid : degPStrandCongr K (p := p) (d := d) (Nat.add_sub_cancel 0 1) =
          LinearEquiv.refl K _ := rfl
      rw [hid, LinearEquiv.refl_apply, h0, map_zero]
    κ0_surj := fun y ↦ by
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      have hkc := degPStrand_koszul_and_cartier K p d u
      have hmem : degPStrandExtEquiv K (Nat.zero_le p) y ∈
          LinearMap.range (strandKappa K p d 1 le_rfl hp0) := by
        rw [hkc.2.2.2.2.1]; trivial
      obtain ⟨z, hz⟩ := hmem
      refine ⟨(degPStrandExtEquiv K (by omega : 1 ≤ p)).symm z, ?_⟩
      simp only [hp0, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      have hid : degPStrandCongr K (p := p) (d := d) (Nat.add_sub_cancel 0 1) =
          LinearEquiv.refl K _ := rfl
      rw [hid, LinearEquiv.refl_apply, hz, LinearEquiv.symm_apply_apply]
    κ_exact := fun b ↦ degPStrandExt_κ_exact (K := K) p d b
    d_H0 := by
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      have hkc := degPStrand_koszul_and_cartier K p d u
      have hEq : (if h : 0 < p then
            (degPStrandExtEquiv K (by omega : 0 + 1 ≤ p)).symm.toLinearMap.comp
              ((strandDiff K p d 0 h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap)
          else 0) =
          (degPStrandExtEquiv K (by omega : 0 + 1 ≤ p)).symm.toLinearMap.comp
            ((strandDiff K p d 0 hp0).comp (degPStrandExtEquiv K (le_of_lt hp0)).toLinearMap) := by
        simp only [hp0, ↓reduceDIte]
      rw [hEq]
      rw [finrank_ker_conj K (degPStrandExtEquiv K (Nat.zero_le p))
        (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm (strandDiff K p d 0 hp0)]
      exact hkc.2.2.2.2.2.1
    d_exact_ge2 := fun b hb1 ↦ degPStrandExt_d_exact_ge2 (K := K) p d b hb1
    d_equiv := fun b x ↦ by
      by_cases h : b < p
      · have hb : b ≤ p := le_of_lt h
        have hb1 : b + 1 ≤ p := by omega
        simp only [h, hb, hb1, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, strandDiff_equivariant]
      · simp [h]
    κ_equiv := fun b x ↦ by
      by_cases h : b < p
      · have hb : b ≤ p := le_of_lt h
        have hb1 : b + 1 ≤ p := by omega
        simp only [h, hb, hb1, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, strandKappa_equivariant, degPStrandCongr_strandAct]
      · simp [h] }

/-- **Cartier-check §2.3 Step 4 (`E = Λ(κ, d)`-module structure of the degree-`p` strand)**
(`results/half-spin-oddp-cartier-check.md` §2.3, `69a5c3c`):
for every prime `p` and `d : ℕ`, the degree-`p` strand `M = ⨁_{b=0}^p N_b` decomposes as a graded
`E = Λ(κ, d)`-module into `M = EW ⊕ M''`, where:
1. `W_b` complements `ker T_b` (`W_0 = W_p = 0`), generating the free `E`-summand `EW` of degree-`b`
   dimension `2 rank T_b + rank T_{b+1} + rank T_{b-1}` (`rank T_0 = rank T_p = 0`), with total
   dimension `4 ∑_b rank T_b`.
2. `M''` is concentrated in degrees `0` and `1` (`M''_b = 0` for `b ≥ 2`), `d = 0` on `M''`,
   `M''_0 = ker d_0` has dimension `d`, and `κ_1` restricts to a bijection `M''_1 ≃ₗ M''_0`. -/
theorem degPStrand_E_module_structure (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    let hp : 1 ≤ p := (Fact.out : p.Prime).one_le
    let hp0 : 0 < p := (Fact.out : p.Prime).pos
    let T_fn (b : ℕ) (h : b < p) : Module.End K (DegPStrand K p d b) := strandT K p d b h
    let κ_fn (b : ℕ) (h : b < p) : DegPStrand K p d (b + 1) →ₗ[K] DegPStrand K p d b :=
      (degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
        (strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h)
    let rT (b : ℕ) : ℕ :=
      if h : b < p then finrank K (LinearMap.range (T_fn b h)) else 0
    ∃ (W M'' : ∀ b : Fin (p + 1), Submodule K (DegPStrand K p d b.1)),
      let EW (b : Fin (p + 1)) : Submodule K (DegPStrand K p d b.1) :=
        W b ⊔
        (if h : b.1 < p then (W ⟨b.1 + 1, by omega⟩).map (κ_fn b.1 h) else ⊥) ⊔
        (if h : 1 ≤ b.1 then
          ((W ⟨b.1 - 1, by omega⟩).map (strandDiff K p d (b.1 - 1) (by omega))).map
            (degPStrandCongr K (Nat.sub_add_cancel h)).toLinearMap
        else ⊥) ⊔
        (if h : b.1 < p then (W b).map (T_fn b.1 h) else ⊥)
      (∀ b : Fin (p + 1), ∀ h : b.1 < p, IsCompl (W b) (LinearMap.ker (T_fn b.1 h))) ∧
      W ⟨0, by omega⟩ = ⊥ ∧
      W ⟨p, Nat.lt_succ_self p⟩ = ⊥ ∧
      (∀ b : Fin (p + 1), IsCompl (EW b) (M'' b)) ∧
      (∀ b : Fin (p + 1), finrank K (EW b) =
        2 * rT b.1 + rT (b.1 + 1) + (if 1 ≤ b.1 then rT (b.1 - 1) else 0)) ∧
      (∀ (b : ℕ) (h : b < p), ∀ x : DegPStrand K p d b, x ∈ EW ⟨b, by omega⟩ →
        strandDiff K p d b h x ∈ EW ⟨b + 1, by omega⟩) ∧
      (∀ (b : ℕ) (h : b < p), ∀ x : DegPStrand K p d (b + 1), x ∈ EW ⟨b + 1, by omega⟩ →
        κ_fn b h x ∈ EW ⟨b, by omega⟩) ∧
      (∀ b : Fin (p + 1), 2 ≤ b.1 → M'' b = ⊥) ∧
      M'' ⟨0, by omega⟩ = LinearMap.ker (strandDiff K p d 0 hp0) ∧
      finrank K (M'' ⟨0, by omega⟩) = d ∧
      finrank K (M'' ⟨1, by omega⟩) = d ∧
      (∀ (b : ℕ) (h : b < p), ∀ x : DegPStrand K p d b, x ∈ M'' ⟨b, by omega⟩ →
        strandDiff K p d b h x = 0) ∧
      (∃ e : M'' ⟨1, by omega⟩ ≃ₗ[K] M'' ⟨0, by omega⟩,
        ∀ x, (e x).1 = κ_fn 0 hp0 x.1) ∧
      LinearMap.range (strandDiff K p d 0 hp0) =
        LinearMap.range (T_fn 1 (Fact.out : p.Prime).one_lt) := by
  intro hp hp0 T_fn κ_fn rT
  let G := degPStrandCartierOps K p d (1 : Module.End K (Fin d → K))
  obtain ⟨W₀, M₀, hW₀, hEW₀_compl, hEW₀_0, hEW₀_succ, hEW₀_d, hEW₀_κ,
    hM₀_ge2, hM₀_0, hM₀_d, hM₀_κ, ⟨eM₀, heM₀⟩, hrange_d0⟩ := G.E_module_decomp
  let W : ∀ b : Fin (p + 1), Submodule K (DegPStrand K p d b.1) := fun b ↦
    (W₀ b.1).map (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).toLinearMap
  let M'' : ∀ b : Fin (p + 1), Submodule K (DegPStrand K p d b.1) := fun b ↦
    (M₀ b.1).map (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).toLinearMap
  have hT_conj : ∀ (b : ℕ) (h : b < p),
      G.T b = (degPStrandExtEquiv K (le_of_lt h)).symm.toLinearMap.comp
        ((T_fn b h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap) := fun b h ↦ by
    ext x
    simp only [GradedCartierOps.T, G, degPStrandCartierOps, h, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  have hW0_bot : W₀ 0 = ⊥ := by
    have hK0 : G.Ksub 0 = ⊤ := by
      rw [GradedCartierOps.Ksub, GradedCartierOps.T, G.T0_zero]; exact LinearMap.ker_zero
    have hc := hW₀ 0; rw [hK0] at hc
    have h1 := hc.inf_eq_bot; rw [inf_top_eq] at h1; exact h1
  have hWp_bot : W₀ p = ⊥ := by
    have hKp : G.Ksub p = ⊤ := by
      ext x; simp only [GradedCartierOps.Ksub, LinearMap.mem_ker, Submodule.mem_top, iff_true,
        GradedCartierOps.T, LinearMap.comp_apply, G, degPStrandCartierOps, lt_irrefl, ↓reduceDIte]
      rfl
    have hc := hW₀ p; rw [hKp] at hc
    have h1 := hc.inf_eq_bot; rw [inf_top_eq] at h1; exact h1
  have hEW_eq : ∀ b : Fin (p + 1),
      (W b ⊔
        (if h : b.1 < p then (W ⟨b.1 + 1, by omega⟩).map (κ_fn b.1 h) else ⊥) ⊔
        (if h : 1 ≤ b.1 then
          ((W ⟨b.1 - 1, by omega⟩).map (strandDiff K p d (b.1 - 1) (by omega))).map
            (degPStrandCongr K (Nat.sub_add_cancel h)).toLinearMap
        else ⊥) ⊔
        (if h : b.1 < p then (W b).map (T_fn b.1 h) else ⊥)) =
      (G.EW W₀ b.1).map (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).toLinearMap := by
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      have h0 : W ⟨0, hk⟩ = ⊥ := by change (W₀ 0).map _ = ⊥; rw [hW0_bot, Submodule.map_bot]
      have hnot1 : ¬ 1 ≤ (0 : ℕ) := by decide
      simp only [h0, hp0, hnot1, ↓reduceDIte, Submodule.map_bot, bot_sup_eq, sup_bot_eq]
      change ((W₀ 1).map (degPStrandExtEquiv K (by omega : 1 ≤ p)).toLinearMap).map (κ_fn 0 hp0) =
        ((W₀ 1).map (G.κ 0)).map (degPStrandExtEquiv K (Nat.zero_le p)).toLinearMap
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      congr 1; ext x
      simp only [G, degPStrandCartierOps, hp0, ↓reduceDIte, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, κ_fn]
    | succ m =>
      have hm_lt : m < p := by omega
      have hge1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have hmap_d : ((W ⟨m + 1 - 1, by omega⟩).map (strandDiff K p d (m + 1 - 1) (by omega))).map
          (degPStrandCongr K (Nat.sub_add_cancel hge1)).toLinearMap =
          ((W₀ m).map (G.d m)).map
            (degPStrandExtEquiv K (Nat.le_of_lt_succ hk)).toLinearMap := by
        change (((W₀ m).map (degPStrandExtEquiv K (le_of_lt hm_lt)).toLinearMap).map
          (strandDiff K p d m hm_lt)).map (LinearEquiv.refl K _).toLinearMap = _
        rw [← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp]
        congr 1; ext x
        simp only [G, degPStrandCartierOps, hm_lt, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply]
      have hmap_κ : (if h : m + 1 < p then (W ⟨m + 1 + 1, by omega⟩).map (κ_fn (m + 1) h) else ⊥) =
          ((W₀ (m + 2)).map (G.κ (m + 1))).map
            (degPStrandExtEquiv K (Nat.le_of_lt_succ hk)).toLinearMap := by
        by_cases h : m + 1 < p
        · simp only [h, ↓reduceDIte]
          change ((W₀ (m + 2)).map (degPStrandExtEquiv K (by omega : m + 2 ≤ p)).toLinearMap).map
            (κ_fn (m + 1) h) = _
          rw [← Submodule.map_comp, ← Submodule.map_comp]
          congr 1; ext x
          simp only [G, degPStrandCartierOps, h, ↓reduceDIte, LinearMap.comp_apply,
            LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, κ_fn]
        · simp only [h, ↓reduceDIte, G, degPStrandCartierOps, Submodule.map_zero, Submodule.map_bot]
      have hmap_T : (if h : m + 1 < p then (W ⟨m + 1, hk⟩).map (T_fn (m + 1) h) else ⊥) =
          ((W₀ (m + 1)).map (G.T (m + 1))).map
            (degPStrandExtEquiv K (Nat.le_of_lt_succ hk)).toLinearMap := by
        by_cases h : m + 1 < p
        · simp only [h, ↓reduceDIte]
          change ((W₀ (m + 1)).map (degPStrandExtEquiv K (le_of_lt h)).toLinearMap).map
            (T_fn (m + 1) h) = _
          rw [← Submodule.map_comp, ← Submodule.map_comp]
          congr 1; ext x
          simp only [hT_conj (m + 1) h, LinearMap.comp_apply, LinearEquiv.coe_coe,
            LinearEquiv.apply_symm_apply]
        · simp only [h, ↓reduceDIte]
          have hT0 : G.T (m + 1) = 0 := by
            ext x; simp [GradedCartierOps.T, G, degPStrandCartierOps, h]
          rw [hT0, Submodule.map_zero, Submodule.map_bot]
      simp only [GradedCartierOps.EW, Submodule.map_sup, hge1, ↓reduceDIte, hmap_d, hmap_κ, hmap_T]
      rfl
  have hrT_eq : ∀ b : ℕ, rT b = finrank K (G.I b) := fun b ↦ by
    dsimp only [rT]
    by_cases h : b < p
    · simp only [h, ↓reduceDIte]
      have hI : LinearMap.range (T_fn b h) =
          (G.I b).map (degPStrandExtEquiv K (le_of_lt h)).toLinearMap := by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_map, GradedCartierOps.I, hT_conj b h,
          LinearMap.comp_apply, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨(degPStrandExtEquiv K (le_of_lt h)).symm (T_fn b h x),
            ⟨(degPStrandExtEquiv K (le_of_lt h)).symm x, by simp⟩, by simp⟩
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨degPStrandExtEquiv K (le_of_lt h) z, by simp⟩
      rw [hI, ((degPStrandExtEquiv K (le_of_lt h)).submoduleMap (G.I b)).finrank_eq.symm]
    · simp only [h, ↓reduceDIte]
      have hI0 : G.I b = ⊥ := by
        have hT0 : G.T b = 0 := by ext x; simp [GradedCartierOps.T, G, degPStrandCartierOps, h]
        rw [GradedCartierOps.I, hT0, LinearMap.range_zero]
      rw [hI0, finrank_bot]
  refine ⟨W, M'', ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b h
    have hK : LinearMap.ker (T_fn b.1 h) =
        (G.Ksub b.1).map (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).toLinearMap := by
      ext y; simp only [Submodule.mem_map, GradedCartierOps.Ksub, LinearMap.mem_ker, hT_conj b.1 h,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · intro hy
        refine ⟨(degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).symm y, ?_,
          LinearEquiv.apply_symm_apply _ _⟩
        rw [LinearEquiv.apply_symm_apply, hy, map_zero]
      · rintro ⟨x, hx, rfl⟩
        exact (degPStrandExtEquiv K (le_of_lt h)).symm.injective (by simpa using hx)
    rw [hK]
    exact isCompl_map_linearEquiv K (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)) (hW₀ b.1)
  · change (W₀ 0).map _ = ⊥; rw [hW0_bot, Submodule.map_bot]
  · change (W₀ p).map _ = ⊥; rw [hWp_bot, Submodule.map_bot]
  · intro b
    rw [hEW_eq b]
    exact isCompl_map_linearEquiv K (degPStrandExtEquiv K (Nat.le_of_lt_succ b.2))
      (hEW₀_compl b.1)
  · intro b
    have hfeq := congrArg (fun S : Submodule K (DegPStrand K p d b.1) ↦ finrank K S) (hEW_eq b)
    rw [hfeq, ← ((degPStrandExtEquiv K (Nat.le_of_lt_succ b.2)).submoduleMap _).finrank_eq]
    rcases b with ⟨k, hk⟩
    cases k with
    | zero =>
      have h0 : rT 0 = 0 := by
        rw [hrT_eq 0, GradedCartierOps.I, GradedCartierOps.T, G.T0_zero, LinearMap.range_zero,
          finrank_bot]
      simp [h0, hEW₀_0, hrT_eq 1]
    | succ m =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, hrT_eq]
      exact hEW₀_succ m
  · intro b h x hx
    rw [hEW_eq ⟨b, by omega⟩] at hx
    rw [hEW_eq ⟨b + 1, by omega⟩]
    rcases hx with ⟨y, hy, rfl⟩
    refine ⟨G.d b y, hEW₀_d b y hy, ?_⟩
    simp [G, degPStrandCartierOps, h]
  · intro b h x hx
    rw [hEW_eq ⟨b + 1, by omega⟩] at hx
    rw [hEW_eq ⟨b, by omega⟩]
    rcases hx with ⟨y, hy, rfl⟩
    refine ⟨G.κ b y, hEW₀_κ b y hy, ?_⟩
    simp [G, degPStrandCartierOps, h, κ_fn]
  · intro b hb
    simp [M'', hM₀_ge2 b.1 hb]
  · ext y
    simp only [M'', hM₀_0, Submodule.mem_map, LinearMap.mem_ker, G, degPStrandCartierOps, hp0,
      ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm.injective (by simpa using hx)
    · intro hy
      refine ⟨(degPStrandExtEquiv K (Nat.zero_le p)).symm y, ?_, LinearEquiv.apply_symm_apply _ _⟩
      rw [LinearEquiv.apply_symm_apply, hy, map_zero]
  · rw [show finrank K (M'' ⟨0, by omega⟩) = finrank K (M₀ 0) from
      ((degPStrandExtEquiv K (Nat.zero_le p)).submoduleMap _).finrank_eq.symm, hM₀_0, G.d_H0]
  · rw [show finrank K (M'' ⟨1, by omega⟩) = finrank K (M₀ 1) from
      ((degPStrandExtEquiv K (by omega : 1 ≤ p)).submoduleMap _).finrank_eq.symm,
      eM₀.finrank_eq, hM₀_0, G.d_H0]
  · intro b h x hx
    rcases hx with ⟨y, hy, rfl⟩
    have h0 := hM₀_d b y hy
    simp only [G, degPStrandCartierOps, h, ↓reduceDIte, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at h0
    exact (degPStrandExtEquiv K (by omega : b + 1 ≤ p)).symm.injective (by simpa using h0)
  · let e1 : M'' ⟨1, by omega⟩ ≃ₗ[K] M₀ 1 :=
      (LinearEquiv.submoduleMap (degPStrandExtEquiv K (by omega : 1 ≤ p)) (M₀ 1)).symm
    let e0 : M₀ 0 ≃ₗ[K] M'' ⟨0, by omega⟩ :=
      LinearEquiv.submoduleMap (degPStrandExtEquiv K (Nat.zero_le p)) (M₀ 0)
    refine ⟨e1.trans (eM₀.trans e0), fun ⟨x, hx⟩ ↦ ?_⟩
    rcases hx with ⟨y, hy, rfl⟩
    have h1 : e1 ⟨degPStrandExtEquiv K (by omega : 1 ≤ p) y, ⟨y, hy, rfl⟩⟩ = ⟨y, hy⟩ := by
      apply e1.symm.injective; rfl
    change (e0 (eM₀ (e1 ⟨degPStrandExtEquiv K (by omega : 1 ≤ p) y, ⟨y, hy, rfl⟩⟩))).1 = _
    rw [h1]
    have h2 : (e0 (eM₀ ⟨y, hy⟩)).1 = degPStrandExtEquiv K (Nat.zero_le p) (eM₀ ⟨y, hy⟩).1 := rfl
    rw [h2, heM₀ ⟨y, hy⟩]
    simp [G, degPStrandCartierOps, hp0, κ_fn]
  · ext y
    have h1 : y ∈ LinearMap.range (strandDiff K p d 0 hp0) ↔
        (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm y ∈ LinearMap.range (G.d 0) := by
      simp only [LinearMap.mem_range, G, degPStrandCartierOps, hp0, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(degPStrandExtEquiv K (Nat.zero_le p)).symm x, by simp⟩
      · rintro ⟨x, hx⟩
        exact ⟨degPStrandExtEquiv K (Nat.zero_le p) x,
          (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm.injective hx⟩
    have h2 : y ∈ LinearMap.range (T_fn 1 (Fact.out : p.Prime).one_lt) ↔
        (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm y ∈ G.I 1 := by
      rw [GradedCartierOps.I, hT_conj 1 (Fact.out : p.Prime).one_lt]
      simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(degPStrandExtEquiv K (by omega : 1 ≤ p)).symm x, by simp⟩
      · rintro ⟨x, hx⟩
        exact ⟨degPStrandExtEquiv K (by omega : 1 ≤ p) x,
          (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm.injective hx⟩
    rw [h1, h2, hrange_d0]

/-- Degree-shifted Koszul map `κ_{b+1} : N_{b+1} →ₗ N_b` (`b < p`). -/
noncomputable def strandKappaShift (p d b : ℕ) (h : b < p) :
    DegPStrand K p d (b + 1) →ₗ[K] DegPStrand K p d b :=
  (degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
    (strandKappa K p d (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) h)

/-- Degree-shifted de Rham map `d_{b-1} : N_{b-1} →ₗ N_b` (`1 ≤ b ≤ p`). -/
noncomputable def strandDiffPrev (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) :
    DegPStrand K p d (b - 1) →ₗ[K] DegPStrand K p d b :=
  (degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
    (strandDiff K p d (b - 1) (by omega))

/-- Canonical filtration bottom piece `I_b = im T_b` (`b < p`) and `0` (`b ≥ p`). -/
noncomputable def strandI (p d b : ℕ) : Submodule K (DegPStrand K p d b) :=
  if h : b < p then LinearMap.range (strandT K p d b h) else ⊥

/-- Canonical filtration top piece `K_b = ker T_b` (`b < p`) and `N_b` (`b ≥ p`). -/
noncomputable def strandK (p d b : ℕ) : Submodule K (DegPStrand K p d b) :=
  if h : b < p then LinearMap.ker (strandT K p d b h) else ⊤

/-- Canonical filtration middle piece `S_b = κ(N_{b+1}) + d(N_{b-1})` (`1 ≤ b ≤ p`). -/
noncomputable def strandS (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) :
    Submodule K (DegPStrand K p d b) :=
  (if h : b < p then LinearMap.range (strandKappaShift K p d b h) else ⊥) ⊔
    LinearMap.range (strandDiffPrev K p d b hb hbp)

lemma strandI_inv (p d b : ℕ) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ strandI K p d b, strandAct K u b x ∈ strandI K p d b := fun x hx ↦ by
  dsimp only [strandI] at hx ⊢
  split_ifs at hx ⊢ with h
  · rcases hx with ⟨y, rfl⟩
    exact ⟨strandAct K u b y, strandT_equivariant K p d b h u y⟩
  · rw [(Submodule.mem_bot K).mp hx, map_zero]; exact zero_mem _

lemma strandK_inv (p d b : ℕ) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ strandK K p d b, strandAct K u b x ∈ strandK K p d b := fun x hx ↦ by
  dsimp only [strandK] at hx ⊢
  split_ifs at hx ⊢ with h
  · rw [LinearMap.mem_ker, strandT_equivariant, LinearMap.mem_ker.mp hx, map_zero]
  · trivial

lemma strandKappaShift_range_inv (p d b : ℕ) (h : b < p) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ LinearMap.range (strandKappaShift K p d b h),
      strandAct K u b x ∈ LinearMap.range (strandKappaShift K p d b h) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨strandAct K u (b + 1) y, ?_⟩
  simp only [strandKappaShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    strandKappa_equivariant, degPStrandCongr_strandAct]

lemma strandDiffPrev_range_inv (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p)
    (u : Module.End K (Fin d → K)) :
    ∀ x ∈ LinearMap.range (strandDiffPrev K p d b hb hbp),
      strandAct K u b x ∈ LinearMap.range (strandDiffPrev K p d b hb hbp) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨strandAct K u (b - 1) y, ?_⟩
  simp only [strandDiffPrev, LinearMap.comp_apply, LinearEquiv.coe_coe,
    strandDiff_equivariant, degPStrandCongr_strandAct]

lemma strandS_inv (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ strandS K p d b hb hbp, strandAct K u b x ∈ strandS K p d b hb hbp := fun x hx ↦ by
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, c, hc, rfl⟩
  rw [map_add]
  refine Submodule.add_mem_sup ?_ (strandDiffPrev_range_inv K p d b hb hbp u c hc)
  split_ifs at ha ⊢ with h
  · exact strandKappaShift_range_inv K p d b h u a ha
  · rw [(Submodule.mem_bot K).mp ha, map_zero]; exact zero_mem _

lemma strandKerDiff0_inv (p d : ℕ) (hp0 : 0 < p) (u : Module.End K (Fin d → K)) :
    ∀ x ∈ LinearMap.ker (strandDiff K p d 0 hp0),
      strandAct K u 0 x ∈ LinearMap.ker (strandDiff K p d 0 hp0) := fun x hx ↦ by
  rw [LinearMap.mem_ker, strandDiff_equivariant, LinearMap.mem_ker.mp hx, map_zero]

private lemma degPStrand_canonical_bridges (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p),
      strandI K p d b ≤ strandS K p d b hb hbp ∧ strandS K p d b hb hbp ≤ strandK K p d b) ∧
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b < p),
      LinearMap.range (strandKappaShift K p d b hbp) ⊓
        LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp)) = strandI K p d b) ∧
    (∀ (b : ℕ) (_ : 1 ≤ b) (hbp : b < p),
      (strandI K p d b).comap (strandKappaShift K p d b hbp) = strandK K p d (b + 1)) ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p),
      (strandI K p d b).comap (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp) =
        strandK K p d (b - 1)) ∧
    LinearMap.range (strandDiff K p d 0 hp0) = strandI K p d 1 ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p),
      strandK K p d b = strandS K p d b (Nat.le_of_succ_le hb2) hbp) ∧
    (∀ x ∈ strandK K p d 1,
      strandKappaShift K p d 0 hp0 x ∈ LinearMap.ker (strandDiff K p d 0 hp0)) ∧
    (∀ x ∈ strandK K p d 1,
      (strandKappaShift K p d 0 hp0 x = 0 ↔ x ∈ strandS K p d 1 le_rfl (le_of_lt hp1))) ∧
    (∀ z ∈ LinearMap.ker (strandDiff K p d 0 hp0),
      ∃ x ∈ strandK K p d 1, strandKappaShift K p d 0 hp0 x = z) := by
  intro hp0 hp1
  let G := degPStrandCartierOps K p d (1 : Module.End K (Fin d → K))
  obtain ⟨hISK, hinf, hκ_comap, hd_comap, hKS_ge2, hd0_range, _, hκK1, hκK1_ker, hκK1_surj⟩ :=
    G.canonical_filtration_props
  have hT_conj : ∀ (b : ℕ) (h : b < p),
      G.T b = (degPStrandExtEquiv K (le_of_lt h)).symm.toLinearMap.comp
        ((strandT K p d b h).comp (degPStrandExtEquiv K (le_of_lt h)).toLinearMap) := fun b h ↦ by
    ext x
    simp only [GradedCartierOps.T, G, degPStrandCartierOps, h, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  have hbridge_I : ∀ (b : ℕ) (hbp : b ≤ p),
      strandI K p d b = (G.I b).map (degPStrandExtEquiv K hbp).toLinearMap := fun b hbp ↦ by
    by_cases h : b < p
    · ext y
      simp only [strandI, h, ↓reduceDIte, LinearMap.mem_range, Submodule.mem_map,
        GradedCartierOps.I, hT_conj b h, LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(degPStrandExtEquiv K hbp).symm (strandT K p d b h x),
          ⟨(degPStrandExtEquiv K hbp).symm x, by simp⟩, by simp⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨degPStrandExtEquiv K hbp z, by simp⟩
    · have hI0 : G.I b = ⊥ := by
        have hT0 : G.T b = 0 := by ext x; simp [GradedCartierOps.T, G, degPStrandCartierOps, h]
        rw [GradedCartierOps.I, hT0, LinearMap.range_zero]
      simp [strandI, h, hI0]
  have hbridge_K : ∀ (b : ℕ) (hbp : b ≤ p),
      strandK K p d b = (G.Ksub b).map (degPStrandExtEquiv K hbp).toLinearMap := fun b hbp ↦ by
    by_cases h : b < p
    · ext y
      simp only [strandK, h, ↓reduceDIte, LinearMap.mem_ker, Submodule.mem_map,
        GradedCartierOps.Ksub, hT_conj b h, LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · intro hy
        refine ⟨(degPStrandExtEquiv K hbp).symm y, ?_, LinearEquiv.apply_symm_apply _ _⟩
        rw [LinearEquiv.apply_symm_apply, hy, map_zero]
      · rintro ⟨x, hx, rfl⟩
        exact (degPStrandExtEquiv K hbp).symm.injective (by simpa using hx)
    · have hK0 : G.Ksub b = ⊤ := by
        have hT0 : G.T b = 0 := by ext x; simp [GradedCartierOps.T, G, degPStrandCartierOps, h]
        rw [GradedCartierOps.Ksub, hT0, LinearMap.ker_zero]
      simp [strandK, h, hK0]
  have hbridge_κ_range : ∀ (b : ℕ) (h : b < p),
      LinearMap.range (strandKappaShift K p d b h) =
        (LinearMap.range (G.κ b)).map (degPStrandExtEquiv K (le_of_lt h)).toLinearMap :=
    fun b h ↦ by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, G, degPStrandCartierOps, h, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(degPStrandExtEquiv K (le_of_lt h)).symm (strandKappaShift K p d b h x),
          ⟨(degPStrandExtEquiv K (by omega : b + 1 ≤ p)).symm x, by
            simp [strandKappaShift]⟩, by simp⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨degPStrandExtEquiv K (by omega : b + 1 ≤ p) z, by simp [strandKappaShift]⟩
  have hbridge_d_range : ∀ (m : ℕ) (hm : m < p),
      LinearMap.range (strandDiffPrev K p d (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hm) =
        (LinearMap.range (G.d m)).map (degPStrandExtEquiv K hm).toLinearMap := by
    intro m hm
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, G, degPStrandCartierOps, hm, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(degPStrandExtEquiv K hm).symm
          (strandDiffPrev K p d (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hm x),
        ⟨(degPStrandExtEquiv K (le_of_lt hm)).symm x, by
          simp only [LinearEquiv.apply_symm_apply]; rfl⟩, by simp⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨degPStrandExtEquiv K (le_of_lt hm) z, by
        simp only [LinearEquiv.apply_symm_apply]; rfl⟩
  have hbridge_S : ∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p),
      strandS K p d b hb hbp = (G.Ssub b).map (degPStrandExtEquiv K hbp).toLinearMap := by
    intro b hb hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    simp only [strandS, GradedCartierOps.Ssub, Submodule.map_sup]
    rw [hbridge_d_range m hbp]
    congr 1
    by_cases h : m + 1 < p
    · simp only [h, ↓reduceDIte]; exact hbridge_κ_range (m + 1) h
    · simp only [h, ↓reduceDIte, G, degPStrandCartierOps, LinearMap.range_zero, Submodule.map_bot]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    rw [hbridge_I (m + 1) hbp, hbridge_S (m + 1) hb hbp, hbridge_K (m + 1) hbp]
    exact ⟨Submodule.map_mono (hISK m).1, Submodule.map_mono (hISK m).2⟩
  · intro b hb hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    rw [hbridge_κ_range (m + 1) hbp, hbridge_d_range m (le_of_lt hbp),
      hbridge_I (m + 1) (le_of_lt hbp),
      ← Submodule.map_inf _ (degPStrandExtEquiv K (le_of_lt hbp)).injective, hinf m]
  · intro b hb hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    ext x
    rw [Submodule.mem_comap, hbridge_I (m + 1) (le_of_lt hbp), hbridge_K (m + 2) (by omega)]
    have hiff : (degPStrandExtEquiv K (by omega : m + 2 ≤ p)).symm x ∈
        (G.I (m + 1)).comap (G.κ (m + 1)) ↔
        (degPStrandExtEquiv K (by omega : m + 2 ≤ p)).symm x ∈ G.Ksub (m + 2) := by
      rw [hκ_comap m]
    simp only [Submodule.mem_comap, Submodule.mem_map] at hiff ⊢
    constructor
    · rintro ⟨y, hyI, hyx⟩
      have hκ_eq : G.κ (m + 1) ((degPStrandExtEquiv K (by omega : m + 2 ≤ p)).symm x) = y := by
        apply (degPStrandExtEquiv K (le_of_lt hbp)).injective
        simp only [G, degPStrandCartierOps, hbp, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact hyx.symm
      exact ⟨(degPStrandExtEquiv K (by omega : m + 2 ≤ p)).symm x, hiff.mp (hκ_eq.symm ▸ hyI),
        LinearEquiv.apply_symm_apply _ _⟩
    · rintro ⟨z, hzK, rfl⟩
      have hzI : G.κ (m + 1) z ∈ G.I (m + 1) := by
        have := hiff.mpr (by rwa [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
        simpa using this
      exact ⟨G.κ (m + 1) z, hzI, by
        simp [G, degPStrandCartierOps, hbp, strandKappaShift]⟩
  · intro b hb2 hbp
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, (Nat.sub_add_cancel hb2).symm⟩
    have hm1 : m + 1 < p := by omega
    ext x
    rw [Submodule.mem_comap, hbridge_I (m + 2) hbp, hbridge_K (m + 2 - 1) (by omega)]
    have hiff : (degPStrandExtEquiv K (le_of_lt hm1)).symm x ∈ (G.I (m + 2)).comap (G.d (m + 1)) ↔
        (degPStrandExtEquiv K (le_of_lt hm1)).symm x ∈ G.Ksub (m + 1) := by rw [hd_comap m]
    simp only [Submodule.mem_comap, Submodule.mem_map] at hiff ⊢
    constructor
    · rintro ⟨y, hyI, hyx⟩
      have hd_eq : G.d (m + 1) ((degPStrandExtEquiv K (le_of_lt hm1)).symm x) = y := by
        apply (degPStrandExtEquiv K hbp).injective
        simp only [G, degPStrandCartierOps, hm1, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact hyx.symm
      exact ⟨(degPStrandExtEquiv K (le_of_lt hm1)).symm x, hiff.mp (hd_eq.symm ▸ hyI),
        LinearEquiv.apply_symm_apply _ _⟩
    · rintro ⟨z, hzK, rfl⟩
      have hzI : G.d (m + 1) z ∈ G.I (m + 2) := by
        have := hiff.mpr (by rwa [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
        simpa using this
      exact ⟨G.d (m + 1) z, hzI, by
        simp only [G, degPStrandCartierOps, hm1, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; rfl⟩
  · have h1 := hbridge_d_range 0 hp0
    rw [hbridge_I 1 (le_of_lt hp1), ← hd0_range]
    simpa [strandDiffPrev, degPStrandCongr] using h1
  · intro b hb2 hbp
    rw [hbridge_K b hbp, hbridge_S b (Nat.le_of_succ_le hb2) hbp, hKS_ge2 b hb2]
  · intro x hx
    rw [hbridge_K 1 (le_of_lt hp1)] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have h0 := hκK1 y hy
    simp only [LinearMap.mem_ker, G, degPStrandCartierOps, hp0, ↓reduceDIte,
      LinearMap.comp_apply, LinearEquiv.coe_coe] at h0 ⊢
    exact (degPStrandExtEquiv K (by omega : 1 ≤ p)).symm.injective
      (by simpa [strandKappaShift] using h0)
  · intro x hx
    rw [hbridge_K 1 (le_of_lt hp1)] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [hbridge_S 1 le_rfl (le_of_lt hp1)]
    have hiff : ⟨y, hy⟩ ∈ LinearMap.ker ((G.κ 0).comp (G.Ksub 1).subtype) ↔
        ⟨y, hy⟩ ∈ (G.Ssub 1).comap (G.Ksub 1).subtype := by rw [hκK1_ker]
    simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mem_map] at hiff ⊢
    constructor
    · intro h0
      have hy0 : G.κ 0 y = 0 := by
        simp only [G, degPStrandCartierOps, hp0, ↓reduceDIte, LinearMap.comp_apply,
          LinearEquiv.coe_coe]
        change (degPStrandExtEquiv K (Nat.zero_le p)).symm
          (strandKappaShift K p d 0 hp0 (degPStrandExtEquiv K (le_of_lt hp1) y)) = 0
        rw [LinearEquiv.coe_coe] at h0
        rw [h0, map_zero]
      exact ⟨y, hiff.mp hy0, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      have hz_eq : z = y := (degPStrandExtEquiv K (le_of_lt hp1)).injective hzy
      subst hz_eq
      have hy0 : G.κ 0 z = 0 := hiff.mpr hz
      simp only [G, degPStrandCartierOps, hp0, ↓reduceDIte, LinearMap.comp_apply,
        LinearEquiv.coe_coe] at hy0
      exact (degPStrandExtEquiv K (Nat.zero_le p)).symm.injective
        (by simpa [strandKappaShift] using hy0)
  · intro z hz
    have hz' : (degPStrandExtEquiv K (Nat.zero_le p)).symm z ∈ LinearMap.ker (G.d 0) := by
      simp only [LinearMap.mem_ker, G, degPStrandCartierOps, hp0, ↓reduceDIte,
        LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp hz, map_zero]
    obtain ⟨y, hyK, hyκ⟩ := hκK1_surj _ hz'
    refine ⟨degPStrandExtEquiv K (le_of_lt hp1) y, ?_, ?_⟩
    · rw [hbridge_K 1 (le_of_lt hp1)]; exact ⟨y, hyK, rfl⟩
    · simp only [G, degPStrandCartierOps, hp0, ↓reduceDIte, LinearMap.comp_apply,
        LinearEquiv.coe_coe] at hyκ
      exact (degPStrandExtEquiv K (Nat.zero_le p)).symm.injective
        (by simpa [strandKappaShift] using hyκ)

private lemma degPStrand_top_kappa_isom (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) :
    LinearMap.range (strandKappaShift K p d (p - 1)
        (Nat.sub_lt (Fact.out : p.Prime).pos Nat.zero_lt_one)) = strandI K p d (p - 1) ∧
    ∃ e : DegPStrand K p d p ≃ₗ[K] strandI K p d (p - 1),
      ∀ x, e (strandAct K u p x) =
        ((strandAct K u (p - 1)).restrict (strandI_inv K p d (p - 1) u)) (e x) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hkc := degPStrand_koszul_and_cartier K p d u
  have hpm1 : p - 1 < p := Nat.sub_lt hp0 Nat.zero_lt_one
  have hrange_eq : LinearMap.range (strandKappaShift K p d (p - 1) hpm1) =
      strandI K p d (p - 1) := by
    have hsurj_d : LinearMap.range
        ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p))).toLinearMap.comp
          (strandDiff K p d (p - 1) hpm1)) = ⊤ := hkc.2.2.2.2.2.2.2.1
    ext y
    simp only [strandI, hpm1, ↓reduceDIte, LinearMap.mem_range, strandKappaShift, strandT,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)) x ∈
          LinearMap.range
            ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p))).toLinearMap.comp
              (strandDiff K p d (p - 1) hpm1)) := by rw [hsurj_d]; trivial
      rcases hx with ⟨z, hz⟩
      have hz' : strandDiff K p d (p - 1) hpm1 z = x :=
        (degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p))).injective hz
      exact ⟨z, by rw [hz']⟩
    · rintro ⟨z, rfl⟩
      exact ⟨strandDiff K p d (p - 1) hpm1 z, rfl⟩
  refine ⟨hrange_eq, ?_⟩
  have hcon_p : ∀ x : DegPStrand K p d p,
      strandKappaShift K p d (p - 1) hpm1
        (degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm x) =
      strandKappa K p d p (by omega) le_rfl x := fun x ↦ by
    have heq : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
    have h1 : ∀ (m : ℕ) (hm : m + 1 = p) (hm_lt : m < p) (y : DegPStrand K p d p),
        degPStrandCongr K (by omega : m = p - 1)
          (strandKappaShift K p d m hm_lt (degPStrandCongr K hm.symm y)) =
        strandKappa K p d p (by omega) le_rfl y := by
      intro m hm hm_lt y; subst hm; rfl
    exact h1 (p - 1) heq hpm1 x
  let φ : DegPStrand K p d p →ₗ[K] strandI K p d (p - 1) :=
    (strandKappa K p d p (by omega) le_rfl).codRestrict (strandI K p d (p - 1)) fun x ↦ by
      rw [← hrange_eq, ← hcon_p x]; exact ⟨_, rfl⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hmem : x ∈ LinearMap.ker (strandKappa K p d p (by omega) le_rfl) :=
        LinearMap.mem_ker.mpr (congrArg Subtype.val hx)
      rw [hkc.2.2.2.1, Submodule.mem_bot] at hmem
      exact hmem
    · rintro ⟨y, hy⟩
      rw [← hrange_eq] at hy
      rcases hy with ⟨z, rfl⟩
      refine ⟨degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)) z, Subtype.ext ?_⟩
      change strandKappa K p d p (by omega) le_rfl
        (degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ p)) z) = _
      have hcancel : ∀ (m : ℕ) (h : m = p) (w : DegPStrand K p d m),
          degPStrandCongr K h.symm (degPStrandCongr K h w) = w := by
        rintro _ rfl w; rfl
      rw [← hcon_p, hcancel]
  refine ⟨LinearEquiv.ofBijective φ hbij, fun x ↦ Subtype.ext ?_⟩
  exact strandKappa_equivariant K p d p (by omega) le_rfl u x

/-- Equivariant linear isomorphism of two `K`-modules with endomorphisms. -/
def EquivEnd {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : Module.End K M) (g : Module.End K N) : Prop :=
  ∃ e : M ≃ₗ[K] N, ∀ x, e (f x) = g (e x)

/-- Induced endomorphism on a quotient `M ⧸ P` for an `f`-invariant submodule `P`. -/
noncomputable def strandQuotAct {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (P : Submodule K M) (hP : ∀ x ∈ P, f x ∈ P) :
    Module.End K (M ⧸ P) :=
  Submodule.mapQ P P f hP

/-- Induced endomorphism on a subquotient `P ⧸ (Q.comap P.subtype)` for `f`-invariant `P, Q`. -/
noncomputable def strandSubQuotAct {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (P Q : Submodule K M)
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    Module.End K (P ⧸ Q.comap P.subtype) :=
  Submodule.mapQ (Q.comap P.subtype) (Q.comap P.subtype) (f.restrict hP)
    (fun ⟨x, _⟩ hx ↦ hQ x hx)

private lemma degPStrand_pair_T (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) (b : ℕ) (hbp : b < p) :
    EquivEnd K
      (strandQuotAct K (strandAct K u b) (strandK K p d b) (strandK_inv K p d b u))
      ((strandAct K u b).restrict (strandI_inv K p d b u)) :=
  GradedCartierOps.equivariant_first_isom (strandT K p d b hbp)
    (strandAct K u b) (strandAct K u b) (strandT_equivariant K p d b hbp u)
    (strandK K p d b) (strandI K p d b) (strandK_inv K p d b u) (strandI_inv K p d b u)
    (by simp [strandK, hbp]) (by simp [strandI, hbp])

private lemma degPStrand_pair_d0 (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K))
    (hd0 : LinearMap.range (strandDiff K p d 0 (Fact.out : p.Prime).pos) = strandI K p d 1) :
    EquivEnd K
      (strandQuotAct K (strandAct K u 0)
        (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
        (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u))
      ((strandAct K u 1).restrict (strandI_inv K p d 1 u)) :=
  GradedCartierOps.equivariant_first_isom (strandDiff K p d 0 (Fact.out : p.Prime).pos)
    (strandAct K u 0) (strandAct K u 1)
    (strandDiff_equivariant K p d 0 (Fact.out : p.Prime).pos u)
    (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos)) (strandI K p d 1)
    (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u) (strandI_inv K p d 1 u) rfl hd0.symm

private lemma degPStrand_pair_S (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) (b : ℕ) (hb : 1 ≤ b) (hbp : b < p)
    (hinf : LinearMap.range (strandKappaShift K p d b hbp) ⊓
      LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp)) = strandI K p d b) :
    EquivEnd K
      (strandSubQuotAct K (strandAct K u b)
        (strandS K p d b hb (le_of_lt hbp)) (strandI K p d b)
        (strandS_inv K p d b hb (le_of_lt hbp) u) (strandI_inv K p d b u))
      (LinearMap.prodMap
        (strandSubQuotAct K (strandAct K u b)
          (LinearMap.range (strandKappaShift K p d b hbp)) (strandI K p d b)
          (strandKappaShift_range_inv K p d b hbp u) (strandI_inv K p d b u))
        (strandSubQuotAct K (strandAct K u b)
          (LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp))) (strandI K p d b)
          (strandDiffPrev_range_inv K p d b hb (le_of_lt hbp) u)
          (strandI_inv K p d b u))) :=
  GradedCartierOps.equivariant_sup_quotient_of_eq (strandAct K u b)
    (strandS K p d b hb (le_of_lt hbp))
    (LinearMap.range (strandKappaShift K p d b hbp))
    (LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp)))
    (strandI K p d b) (by simp [strandS, hbp]) hinf
    (strandS_inv K p d b hb (le_of_lt hbp) u) (strandKappaShift_range_inv K p d b hbp u)
    (strandDiffPrev_range_inv K p d b hb (le_of_lt hbp) u) (strandI_inv K p d b u)

private lemma degPStrand_pair_kappa (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) (b : ℕ) (hbp : b < p)
    (hκ_comap : (strandI K p d b).comap (strandKappaShift K p d b hbp) =
      strandK K p d (b + 1)) :
    EquivEnd K
      (strandQuotAct K (strandAct K u (b + 1)) (strandK K p d (b + 1))
        (strandK_inv K p d (b + 1) u))
      (strandSubQuotAct K (strandAct K u b)
        (LinearMap.range (strandKappaShift K p d b hbp)) (strandI K p d b)
        (strandKappaShift_range_inv K p d b hbp u) (strandI_inv K p d b u)) :=
  GradedCartierOps.equivariant_quotient_isom (strandKappaShift K p d b hbp)
    (strandAct K u (b + 1)) (strandAct K u b)
    (fun x ↦ by
      simp only [strandKappaShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
        strandKappa_equivariant, degPStrandCongr_strandAct])
    (strandK K p d (b + 1)) (strandI K p d b)
    (strandK_inv K p d (b + 1) u) (strandI_inv K p d b u) hκ_comap

private lemma degPStrand_pair_d (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p)
    (hd_comap : (strandI K p d b).comap
        (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp) = strandK K p d (b - 1)) :
    EquivEnd K
      (strandQuotAct K (strandAct K u (b - 1)) (strandK K p d (b - 1))
        (strandK_inv K p d (b - 1) u))
      (strandSubQuotAct K (strandAct K u b)
        (LinearMap.range (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp))
        (strandI K p d b)
        (strandDiffPrev_range_inv K p d b (Nat.le_of_succ_le hb2) hbp u)
        (strandI_inv K p d b u)) :=
  GradedCartierOps.equivariant_quotient_isom
    (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp)
    (strandAct K u (b - 1)) (strandAct K u b)
    (fun x ↦ by
      simp only [strandDiffPrev, LinearMap.comp_apply, LinearEquiv.coe_coe,
        strandDiff_equivariant, degPStrandCongr_strandAct])
    (strandK K p d (b - 1)) (strandI K p d b)
    (strandK_inv K p d (b - 1) u) (strandI_inv K p d b u) hd_comap

private lemma degPStrand_pair_K1 (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K))
    (hκK1 : ∀ x ∈ strandK K p d 1,
      strandKappaShift K p d 0 (Fact.out : p.Prime).pos x ∈
        LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
    (hκK1_ker : ∀ x ∈ strandK K p d 1,
      (strandKappaShift K p d 0 (Fact.out : p.Prime).pos x = 0 ↔
        x ∈ strandS K p d 1 le_rfl (Fact.out : p.Prime).one_le))
    (hκK1_surj : ∀ z ∈ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos),
      ∃ x ∈ strandK K p d 1,
        strandKappaShift K p d 0 (Fact.out : p.Prime).pos x = z) :
    EquivEnd K
      (strandSubQuotAct K (strandAct K u 1)
        (strandK K p d 1) (strandS K p d 1 le_rfl (Fact.out : p.Prime).one_le)
        (strandK_inv K p d 1 u)
        (strandS_inv K p d 1 le_rfl (Fact.out : p.Prime).one_le u))
      ((strandAct K u 0).restrict
        (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u)) :=
  GradedCartierOps.equivariant_sub_quotient_isom
    (strandKappaShift K p d 0 (Fact.out : p.Prime).pos)
    (strandAct K u 1) (strandAct K u 0)
    (fun x ↦ by
      simp only [strandKappaShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
        strandKappa_equivariant, degPStrandCongr_strandAct])
    (strandK K p d 1) (strandS K p d 1 le_rfl (Fact.out : p.Prime).one_le)
    (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
    (strandK_inv K p d 1 u) (strandS_inv K p d 1 le_rfl (Fact.out : p.Prime).one_le u)
    (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u) hκK1 hκK1_ker hκK1_surj

/-- **Cartier-check §4.1 & Pairing-check §3.1 (Canonical filtration & quotient pairing)**
(`results/half-spin-oddp-cartier-check.md` §4.1, `69a5c3c`;
`results/half-spin-oddp-pairing-check.md` §3.1, `a392de0`):
for every prime `p`, `d : ℕ`, and `u : End_K(K^d)`, the canonical filtration
`I_b ⊆ S_b ⊆ K_b ⊆ N_b` (`1 ≤ b ≤ p`) is `u`-stable and every filtration quotient pairs
`u`-equivariantly across degrees:
1. `N_b / K_b ≃ₗ I_b` via `T_b` (`1 ≤ b < p`).
2. `S_b / I_b ≃ₗ (κN_{b+1} / I_b) × (dN_{b-1} / I_b)` (`1 ≤ b < p`),
   via `κN_{b+1} ∩ dN_{b-1} = I_b`.
3. `N_{b+1} / K_{b+1} ≃ₗ κN_{b+1} / I_b` via `κ_{b+1}` (`1 ≤ b ≤ p - 2`), and `κN_p = I_{p-1}`
   with `N_p ≃ₗ I_{p-1}` via `κ_p`.
4. `N_{b-1} / K_{b-1} ≃ₗ dN_{b-1} / I_b` via `d_{b-1}` (`2 ≤ b ≤ p`), and `dN_0 = I_1` with
   `N_0 / ker d_0 ≃ₗ I_1` via `d_0`.
5. `K_b = S_b` for `2 ≤ b ≤ p`, and `K_1 / S_1 ≃ₗ ker d_0` via `κ_1`. -/
theorem degPStrand_canonical_filtration_pairing (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p),
      strandI K p d b ≤ strandS K p d b hb hbp ∧ strandS K p d b hb hbp ≤ strandK K p d b) ∧
    (∀ (b : ℕ) (_ : 1 ≤ b) (_ : b < p),
      EquivEnd K
        (strandQuotAct K (strandAct K u b) (strandK K p d b) (strandK_inv K p d b u))
        ((strandAct K u b).restrict (strandI_inv K p d b u))) ∧
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b < p),
      LinearMap.range (strandKappaShift K p d b hbp) ⊓
        LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp)) = strandI K p d b ∧
      EquivEnd K
        (strandSubQuotAct K (strandAct K u b)
          (strandS K p d b hb (le_of_lt hbp)) (strandI K p d b)
          (strandS_inv K p d b hb (le_of_lt hbp) u) (strandI_inv K p d b u))
        (LinearMap.prodMap
          (strandSubQuotAct K (strandAct K u b)
            (LinearMap.range (strandKappaShift K p d b hbp)) (strandI K p d b)
            (strandKappaShift_range_inv K p d b hbp u) (strandI_inv K p d b u))
          (strandSubQuotAct K (strandAct K u b)
            (LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp))) (strandI K p d b)
            (strandDiffPrev_range_inv K p d b hb (le_of_lt hbp) u)
            (strandI_inv K p d b u)))) ∧
    (∀ (b : ℕ) (_ : 1 ≤ b) (hbp : b < p),
      EquivEnd K
        (strandQuotAct K (strandAct K u (b + 1)) (strandK K p d (b + 1))
          (strandK_inv K p d (b + 1) u))
        (strandSubQuotAct K (strandAct K u b)
          (LinearMap.range (strandKappaShift K p d b hbp)) (strandI K p d b)
          (strandKappaShift_range_inv K p d b hbp u) (strandI_inv K p d b u))) ∧
    (LinearMap.range (strandKappaShift K p d (p - 1)
        (Nat.sub_lt (Fact.out : p.Prime).pos Nat.zero_lt_one)) = strandI K p d (p - 1) ∧
      EquivEnd K (strandAct (p := p) K u p)
        ((strandAct K u (p - 1)).restrict (strandI_inv K p d (p - 1) u))) ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p),
      EquivEnd K
        (strandQuotAct K (strandAct K u (b - 1)) (strandK K p d (b - 1))
          (strandK_inv K p d (b - 1) u))
        (strandSubQuotAct K (strandAct K u b)
          (LinearMap.range (strandDiffPrev K p d b (Nat.le_of_succ_le hb2) hbp))
          (strandI K p d b)
          (strandDiffPrev_range_inv K p d b (Nat.le_of_succ_le hb2) hbp u)
          (strandI_inv K p d b u))) ∧
    (LinearMap.range (strandDiff K p d 0 (Fact.out : p.Prime).pos) = strandI K p d 1 ∧
      EquivEnd K
        (strandQuotAct K (strandAct K u 0)
          (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
          (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u))
        ((strandAct K u 1).restrict (strandI_inv K p d 1 u))) ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p),
      strandK K p d b = strandS K p d b (Nat.le_of_succ_le hb2) hbp) ∧
    EquivEnd K
      (strandSubQuotAct K (strandAct K u 1)
        (strandK K p d 1) (strandS K p d 1 le_rfl (Fact.out : p.Prime).one_le)
        (strandK_inv K p d 1 u)
        (strandS_inv K p d 1 le_rfl (Fact.out : p.Prime).one_le u))
      ((strandAct K u 0).restrict
        (strandKerDiff0_inv K p d (Fact.out : p.Prime).pos u)) := by
  obtain ⟨hISK, hinf, hκ_comap, hd_comap, hd0, hKS_ge2, hκK1, hκK1_ker, hκK1_surj⟩ :=
    degPStrand_canonical_bridges (K := K) p d
  exact ⟨hISK,
    fun b _ hbp ↦ degPStrand_pair_T (K := K) p d u b hbp,
    fun b hb hbp ↦ ⟨hinf b hb hbp, degPStrand_pair_S (K := K) p d u b hb hbp (hinf b hb hbp)⟩,
    fun b hb hbp ↦ degPStrand_pair_kappa (K := K) p d u b hbp (hκ_comap b hb hbp),
    degPStrand_top_kappa_isom (K := K) p d u,
    fun b hb2 hbp ↦ degPStrand_pair_d (K := K) p d u b hb2 hbp (hd_comap b hb2 hbp),
    ⟨hd0, degPStrand_pair_d0 (K := K) p d u hd0⟩,
    hKS_ge2,
    degPStrand_pair_K1 (K := K) p d u hκK1 hκK1_ker hκK1_surj⟩

/-- **Pairing-check §2 Step 2 (`c < p` reduction of `sdim X(J_c)` to `sdim S^p(J_c) - ε`)**
(`results/half-spin-oddp-pairing-check.md` §2 Step 2, `a392de0`):
for odd prime `p`, `1 ≤ c < p`, and `ε = (-1)^(c - 1) ∈ ZMod p`, given `s_r = ε^r C(c + r - 1, r)`
and `l_r = ε^r C(c, r)` for `1 ≤ r < p` (`l_0 = 1`, `l_p = 0`), we have
`∑_{b=0}^p (-1)^b s_{p - b} l_b = s_p - ε` in `ZMod p`. -/
theorem pairing_check_c_lt_p_reduction (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) (s l : ℕ → ZMod p)
    (hl0 : l 0 = 1) (hlp : l p = 0)
    (hs : ∀ r, 1 ≤ r → r < p →
      s r = ((-1 : ZMod p) ^ (c - 1)) ^ r * (Nat.choose (c + r - 1) r : ZMod p))
    (hl : ∀ r, 1 ≤ r → r < p →
      l r = ((-1 : ZMod p) ^ (c - 1)) ^ r * (Nat.choose c r : ZMod p)) :
    ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * s (p - b) * l b =
      s p - (-1 : ZMod p) ^ (c - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  set ε : ZMod p := (-1 : ZMod p) ^ (c - 1)
  have hε_p : ε ^ p = ε := by
    obtain ⟨t, ht⟩ := hp_odd
    have hsq : ε ^ 2 = 1 := by
      dsimp only [ε]; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc ε ^ p = ε ^ (2 * t + 1) := congrArg (ε ^ ·) ht
      _ = (ε ^ 2) ^ t * ε := by rw [pow_succ, pow_mul]
      _ = ε := by rw [hsq, one_pow, one_mul]
  have hint_id : ∀ (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : k ≤ p),
      (∑ b ∈ Finset.range (k + 1), (-1 : ℤ) ^ b *
        (Nat.choose (m + (k - b) - 1) (k - b) : ℤ) * (Nat.choose m b : ℤ)) =
      if k = 0 then 1 else 0 := by
    intro m hm
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    induction r with
    | zero =>
      intro k hk
      cases k with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range n, (-1 : ℤ) ^ (x + 1 + 1) *
            (Nat.choose (1 + (n + 1 - (x + 1 + 1)) - 1) (n + 1 - (x + 1 + 1)) : ℤ) *
            (Nat.choose 1 (x + 1 + 1) : ℤ) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            rw [Nat.choose_eq_zero_of_lt (show 1 < x + 1 + 1 by omega)]; simp
        rw [hrest]; simp
    | succ r ih =>
      let S (a : ℕ) : Polynomial ℤ :=
        ∑ j ∈ Finset.range (p + 1),
          Polynomial.C (Nat.choose (a + j - 1) j : ℤ) * Polynomial.X ^ j
      have hpoly_coeff : ∀ (a : ℕ) (ha : 1 ≤ a) (k : ℕ) (hk : k ≤ p),
          (S a * (1 - Polynomial.X) ^ a).coeff k =
            ∑ b ∈ Finset.range (k + 1), (-1 : ℤ) ^ b *
              (Nat.choose (a + (k - b) - 1) (k - b) : ℤ) * (Nat.choose a b : ℤ) := by
        intro a _ k hk
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have h1mX : ∀ b : ℕ, ((1 - Polynomial.X : Polynomial ℤ) ^ a).coeff b =
            (-1 : ℤ) ^ b * (Nat.choose a b : ℤ) := fun b ↦ by
          rw [sub_eq_add_neg, add_comm, add_pow, Polynomial.finsetSum_coeff]
          have hterm : ∀ j : ℕ,
              ((-Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (a - j) *
                  (Nat.choose a j : Polynomial ℤ)).coeff b =
                if b = j then (-1 : ℤ) ^ j * (Nat.choose a j : ℤ) else 0 := fun j ↦ by
            have heq : (-Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (a - j) *
                (Nat.choose a j : Polynomial ℤ) =
                Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose a j : ℤ)) * Polynomial.X ^ j := by
              rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul,
                Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_eq_natCast]
              ring
            rw [heq, Polynomial.coeff_C_mul_X_pow]
          simp_rw [hterm]
          by_cases hba : b ≤ a
          · rw [Finset.sum_eq_single b]
            · simp
            · intro j _ hjb; simp [Ne.symm hjb]
            · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjb : b ≠ j := by have := Finset.mem_range.mp hj; omega
            simp [hjb]
        have hS_coeff : ∀ j : ℕ, j ≤ p →
            (S a).coeff j = (Nat.choose (a + j - 1) j : ℤ) := fun j hj ↦ by
          dsimp only [S]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [Ne.symm hlj]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hbk : b ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
        simp only [Nat.succ_sub_one, Nat.sub_sub_self hbk]
        rw [hS_coeff (k - b) (by omega), h1mX b]
        ring
      have hstep : ∀ j ≤ p, (S (r + 1 + 1) * (1 - Polynomial.X)).coeff j = (S (r + 1)).coeff j := by
        intro j hj
        have hS_coeff : ∀ (a l : ℕ), l ≤ p →
            (S a).coeff l = (Nat.choose (a + l - 1) l : ℤ) := fun a l hl ↦ by
          dsimp only [S]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
          · simp
          · intro t _ htl; simp [Ne.symm htl]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        rw [mul_sub, mul_one, Polynomial.coeff_sub, hS_coeff (r + 1 + 1) j hj,
          hS_coeff (r + 1) j hj]
        cases j with
        | zero => simp
        | succ t =>
          rw [Polynomial.coeff_mul_X, hS_coeff (r + 1 + 1) t (by omega)]
          have hpas : Nat.choose (r + 1 + 1 + (t + 1) - 1) (t + 1) =
              Nat.choose (r + 1 + (t + 1) - 1) (t + 1) +
              Nat.choose (r + 1 + 1 + t - 1) t := by
            have h1 : r + 1 + 1 + (t + 1) - 1 = (r + t + 1) + 1 := by omega
            have h2 : r + 1 + (t + 1) - 1 = r + t + 1 := by omega
            have h3 : r + 1 + 1 + t - 1 = r + t + 1 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]
          rw [hpas, Nat.cast_add]; ring
      intro k hk
      rw [← hpoly_coeff (r + 1 + 1) (by omega) k hk, pow_succ', ← mul_assoc]
      have hmul_eq : (S (r + 1 + 1) * (1 - Polynomial.X) * (1 - Polynomial.X) ^ (r + 1)).coeff k =
          (S (r + 1) * (1 - Polynomial.X) ^ (r + 1)).coeff k := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hx : xy.1 ≤ k := by have := Finset.mem_antidiagonal.mp hxy; omega
        rw [hstep xy.1 (by omega)]
      rw [hmul_eq, hpoly_coeff (r + 1) (by omega) k hk]
      exact ih (by omega) k hk
  have hcast : (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b *
      (Nat.choose (c + (p - b) - 1) (p - b) : ZMod p) * (Nat.choose c b : ZMod p)) = 0 := by
    have h0 := congrArg (Int.cast (R := ZMod p)) (hint_id c hc1 p le_rfl)
    simp only [Nat.ne_of_gt hp_pos, ↓reduceIte, Int.cast_zero, Int.cast_sum, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at h0
    exact h0
  have hlucas : (Nat.choose (c + p - 1) p : ZMod p) = 1 := by
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := c + p - 1) (k := p)
      (p := p)
    have h1 : (c + p - 1) % p = c - 1 := by
      rw [show c + p - 1 = (c - 1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (c + p - 1) / p = 1 := by
      rw [show c + p - 1 = (c - 1) + 1 * p by omega, Nat.add_mul_div_right _ _ hp_pos,
        Nat.div_eq_of_lt (by omega), zero_add]
    rw [h1, h2, Nat.mod_self, Nat.div_self hp_pos, Nat.choose_zero_right, Nat.choose_one_right,
      mul_one] at hmod
    have hZ := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
    simpa using hZ
  have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
    ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ insert p (Finset.Icc 1 (p - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hpnot : p ∉ Finset.Icc 1 (p - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_insert hpnot] at hcast ⊢
  simp only [pow_zero, one_mul, Nat.sub_zero, hl0, mul_one, hlp, mul_zero, zero_add,
    Nat.choose_zero_right, Nat.cast_one, Nat.choose_eq_zero_of_lt hcp, Nat.cast_zero,
    hlucas] at hcast ⊢
  have hmid : ∑ b ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ b * s (p - b) * l b =
      ε * ∑ b ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ b *
        (Nat.choose (c + (p - b) - 1) (p - b) : ZMod p) * (Nat.choose c b : ZMod p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbp : b < p := by have := (Finset.mem_Icc.mp hb).2; omega
    rw [hs (p - b) (by omega) (by omega), hl b hb1 hbp]
    have hpow : ε ^ (p - b) * ε ^ b = ε := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hbp), hε_p]
    calc (-1 : ZMod p) ^ b * (ε ^ (p - b) * ↑(Nat.choose (c + (p - b) - 1) (p - b))) *
          (ε ^ b * ↑(Nat.choose c b))
        = (ε ^ (p - b) * ε ^ b) *
            ((-1 : ZMod p) ^ b * ↑(Nat.choose (c + (p - b) - 1) (p - b)) * ↑(Nat.choose c b)) := by
          ring
      _ = ε * ((-1 : ZMod p) ^ b * ↑(Nat.choose (c + (p - b) - 1) (p - b)) *
            ↑(Nat.choose c b)) := by rw [hpow]
  rw [hmid]
  have hsum_mid : ∑ b ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ b *
      (Nat.choose (c + (p - b) - 1) (p - b) : ZMod p) * (Nat.choose c b : ZMod p) = -1 :=
    eq_neg_of_add_eq_zero_right hcast
  rw [hsum_mid]
  ring

private lemma polyAct_mul {d : ℕ} (v w : Module.End K (Fin d → K)) (g : MvPolynomial (Fin d) K) :
    polyAct K (v * w) g = polyAct K v (polyAct K w g) := by
  have hcomp : polyAct K (v * w) = (polyAct K v).comp (polyAct K w) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [polyAct, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_smul,
      Module.End.mul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hvec : w (Pi.single i 1) = ∑ j : Fin d, w (Pi.single i 1) j • Pi.single j 1 := by
      funext t; simp [Finset.sum_apply, Pi.single_apply]
    have hv_apply : v (w (Pi.single i 1)) l =
        ∑ j : Fin d, w (Pi.single i 1) j * v (Pi.single j 1) l := by
      conv_lhs => rw [hvec]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
    rw [hv_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  exact AlgHom.congr_fun hcomp g

private lemma polyAct_one {d : ℕ} (g : MvPolynomial (Fin d) K) :
    polyAct K (1 : Module.End K (Fin d → K)) g = g := by
  have hid : polyAct K (1 : Module.End K (Fin d → K)) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [polyAct, MvPolynomial.aeval_X, AlgHom.id_apply, Module.End.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  exact AlgHom.congr_fun hid g

private lemma polyDegAct_pow {d : ℕ} (u : Module.End K (Fin d → K)) (n k : ℕ) :
    (polyDegAct K u n) ^ k = polyDegAct K (u ^ k) n := by
  induction k with
  | zero =>
    apply LinearMap.ext; intro f; apply Subtype.ext
    change f.1 = polyAct K (1 : Module.End K (Fin d → K)) f.1
    exact (polyAct_one K f.1).symm
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    apply LinearMap.ext; intro f; apply Subtype.ext
    change polyAct K u (polyAct K (u ^ k) f.1) = polyAct K (u * u ^ k) f.1
    exact (polyAct_mul K u (u ^ k) f.1).symm

private lemma isUnipotent_polyDegAct (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    {u : Module.End K (Fin d → K)} (hu : IsUnipotent u) (n : ℕ) :
    IsUnipotent (polyDegAct K u n) := by
  obtain ⟨e, he⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p u).mp hu
  rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
  refine ⟨e, ?_⟩
  rw [polyDegAct_pow, he]
  apply LinearMap.ext; intro f; apply Subtype.ext
  exact polyAct_one K f.1

private lemma strandUnip_restrict {M : Type*} [AddCommGroup M] [Module K M]
    {f : Module.End K M} (hf : IsUnipotent f) {P : Submodule K M}
    (hP : ∀ x ∈ P, f x ∈ P) : IsUnipotent (f.restrict hP) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k, ?_⟩
  have hpow : ∀ (m : ℕ) (x : P), (((f.restrict hP - 1) ^ m) x).1 = ((f - 1) ^ m) x.1 := fun m ↦ by
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change (f - 1) (((f.restrict hP - 1) ^ m) x).1 = _
      rw [ih x]
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [hpow k x, hk]; rfl

private lemma strandUnip_mapQ {M : Type*} [AddCommGroup M] [Module K M]
    {f : Module.End K M} (hf : IsUnipotent f) {P : Submodule K M}
    (hP : ∀ x ∈ P, f x ∈ P) : IsUnipotent (Submodule.mapQ P P f hP) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k, ?_⟩
  have hpow : ∀ (m : ℕ) (x : M),
      ((Submodule.mapQ P P f hP - 1) ^ m) (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (((f - 1) ^ m) x) := fun m ↦ by
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih x]
      rfl
  apply LinearMap.ext; intro q
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
  rw [hpow k x, hk]; rfl

private lemma strandUnip_prodMap {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g) : IsUnipotent (LinearMap.prodMap f g) := by
  obtain ⟨kf, hkf⟩ := hf
  obtain ⟨kg, hkg⟩ := hg
  refine ⟨max kf kg, ?_⟩
  have hpow : ∀ (m : ℕ) (x : M × N),
      ((LinearMap.prodMap f g - 1) ^ m) x = (((f - 1) ^ m) x.1, ((g - 1) ^ m) x.2) := fun m ↦ by
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        Module.End.mul_apply, ih x]
      rfl
  apply LinearMap.ext; intro x
  rw [hpow (max kf kg) x]
  have hf0 : ((f - 1) ^ max kf kg) x.1 = 0 := by
    rw [show max kf kg = (max kf kg - kf) + kf by omega, pow_add, Module.End.mul_apply, hkf]
    simp
  have hg0 : ((g - 1) ^ max kf kg) x.2 = 0 := by
    rw [show max kf kg = (max kf kg - kg) + kg by omega, pow_add, Module.End.mul_apply, hkg]
    simp
  rw [hf0, hg0]; rfl

private lemma strandUnip_piMap {n : ℕ} {M : Fin n → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {f : ∀ i, Module.End K (M i)} (hf : ∀ i, IsUnipotent (f i)) :
    IsUnipotent (LinearMap.piMap f) := by
  choose k hk using hf
  let Kmax : ℕ := Finset.univ.sup k
  refine ⟨Kmax, ?_⟩
  apply LinearMap.ext; intro v; funext i
  have hpow : ∀ (m : ℕ) (v : ∀ j, M j),
      (((LinearMap.piMap f - 1) ^ m) v) i = ((f i - 1) ^ m) (v i) := fun m ↦ by
    induction m with
    | zero => intro v; rfl
    | succ m ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change (f i - 1) ((((LinearMap.piMap f - 1) ^ m) v) i) = _
      rw [ih v]
  rw [hpow Kmax v]
  have hle : k i ≤ Kmax := Finset.le_sup (f := k) (Finset.mem_univ i)
  rw [show Kmax = (Kmax - k i) + k i by omega, pow_add, Module.End.mul_apply, hk i]
  simp

/-- **Pairing-check §2 Step 3 (Norm splitting of `S^p(J_c)`)**
(`results/half-spin-oddp-pairing-check.md` §2 Step 3, `a392de0`):
for prime `p`, field `K` of characteristic `p`, and `1 ≤ c ≤ p`, the norm element
`N(x_{c-1}) = ∏_{i=0}^{p-1} u^i(X_{c-1})` spans a `u`-invariant line in `S^p(J_c) = PolyDeg K c p`
complemented `u`-equivariantly by `F' = {f ∈ S^p(J_c) | deg_{X_{c-1}}(f) < p}`.
Consequently `S^p(J_c) ≃ₗ K · N(x_{c-1}) × F'` `u`-equivariantly and
`sdim p (polyDegAct K (jordanBlock K c) p) = 1 + sdim p (polyDegAct|_{F'})`. -/
theorem pairing_check_symP_norm_splitting (p : ℕ) [Fact p.Prime] [CharP K p]
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) :
    let u := jordanBlock K c
    let F' : Submodule K (PolyDeg K c p) :=
      { carrier := {f | ∀ m ∈ f.1.support, m ⟨c - 1, by omega⟩ < p}
        zero_mem' := fun m hm ↦ by simp at hm
        add_mem' := fun {f g} hf hg m hm ↦ by
          rw [MvPolynomial.mem_support_iff, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply] at hm
          by_cases h1 : f.1.coeff m ≠ 0
          · exact hf m (MvPolynomial.mem_support_iff.mpr h1)
          · push Not at h1; rw [h1, zero_add] at hm
            exact hg m (MvPolynomial.mem_support_iff.mpr hm)
        smul_mem' := fun r {f} hf m hm ↦ by
          rw [MvPolynomial.mem_support_iff, Submodule.coe_smul, MvPolynomial.coeff_smul,
            smul_eq_mul] at hm
          exact hf m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)) }
    ∃ (hF'_inv : ∀ f ∈ F', polyDegAct K u p f ∈ F')
      (N : PolyDeg K c p),
      polyDegAct K u p N = N ∧
      N.1.coeff (Finsupp.single ⟨c - 1, by omega⟩ p) = 1 ∧
      IsCompl (Submodule.span K {N}) F' ∧
      sdim p (polyDegAct K u p) = 1 + sdim p ((polyDegAct K u p).restrict hF'_inv) := by
  intro u F'
  let eLast : Fin c := ⟨c - 1, by omega⟩
  let pt : Fin c → K := Pi.single eLast 1
  have hu_last : ∀ v : Fin c → K, u v eLast = v eLast := fun v ↦ by
    change (v + shift K c v) eLast = v eLast
    have h0 : shift K c v eLast = 0 := by
      have hlt : ¬ eLast.1 + 1 < c := by dsimp only [eLast]; omega
      simp [shift, hlt]
    simp [h0]
  have heval_polyAct : ∀ g : MvPolynomial (Fin c) K,
      MvPolynomial.aeval pt (polyAct K u g) = MvPolynomial.aeval pt g := fun g ↦ by
    have hcomp : (MvPolynomial.aeval pt).comp (polyAct K u) = MvPolynomial.aeval pt := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, polyAct, MvPolynomial.aeval_X, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single eLast]
      · rw [hu_last]; by_cases h : i = eLast <;> simp [pt, h, eq_comm]
      · intro j _ hje; simp [pt, Pi.single_eq_of_ne hje]
      · intro h; exact (h (Finset.mem_univ eLast)).elim
    exact AlgHom.congr_fun hcomp g
  have hmon_zero : ∀ (f : PolyDeg K c p) (m : Fin c →₀ ℕ),
      m ∈ f.1.support → m ≠ Finsupp.single eLast p →
      MvPolynomial.aeval pt (MvPolynomial.monomial m (f.1.coeff m)) = 0 := fun f m hm hne ↦ by
    have hf : f.1.IsHomogeneous p := (MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    have hwt : Finsupp.weight 1 m = p := hf (MvPolynomial.mem_support_iff.mp hm)
    have hsum : ∑ i : Fin c, m i = p := by
      rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
    have hex : ∃ j : Fin c, j ≠ eLast ∧ m j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne; ext j
      by_cases hj : j = eLast
      · subst hj
        rw [Finsupp.single_eq_same, ← hsum, Finset.sum_eq_single eLast]
        · intro i _ hie; exact hall i hie
        · intro h; exact (h (Finset.mem_univ eLast)).elim
      · rw [Finsupp.single_eq_of_ne hj]; exact hall j hj
    obtain ⟨j, hje, hmj⟩ := hex
    have hprod0 : m.prod (fun i k ↦ pt i ^ k) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmj) ?_
      dsimp only [pt]
      rw [Pi.single_eq_of_ne hje, zero_pow hmj]
    rw [hprod0, mul_zero]
  have heval_hom : ∀ f : PolyDeg K c p,
      MvPolynomial.aeval pt f.1 = f.1.coeff (Finsupp.single eLast p) := fun f ↦ by
    conv_lhs => rw [f.1.as_sum]
    rw [map_sum]
    by_cases hmem : Finsupp.single eLast p ∈ f.1.support
    · rw [Finset.sum_eq_single (Finsupp.single eLast p)]
      · rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
          Finsupp.prod_single_index (by simp)]
        simp [pt]
      · intro m hm hne; exact hmon_zero f m hm hne
      · intro h; exact absurd hmem h
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun m hm ↦ hmon_zero f m hm (fun h ↦ hmem (h ▸ hm))
  have hmem_F'_iff : ∀ f : PolyDeg K c p, f ∈ F' ↔ MvPolynomial.aeval pt f.1 = 0 := fun f ↦ by
    rw [heval_hom f]
    constructor
    · intro hf
      by_contra hne
      have hlt := hf (Finsupp.single eLast p) (MvPolynomial.mem_support_iff.mpr hne)
      simp [eLast] at hlt
    · intro h0 m hm
      have hf : f.1.IsHomogeneous p := (MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2
      have hwt : Finsupp.weight 1 m = p := hf (MvPolynomial.mem_support_iff.mp hm)
      have hsum : ∑ i : Fin c, m i = p := by
        rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
      have hle : m eLast ≤ p := by
        rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ eLast)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hm_eq : m = Finsupp.single eLast p := by
        ext j
        by_cases hj : j = eLast
        · subst hj; simpa using heq
        · rw [Finsupp.single_eq_of_ne hj]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eLast), heq] at hsum
          have h0rest : ∑ i ∈ Finset.univ.erase eLast, m i = 0 := by omega
          exact (Finset.sum_eq_zero_iff.mp h0rest) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      rw [hm_eq] at hm
      exact MvPolynomial.mem_support_iff.mp hm h0
  have hF'_inv : ∀ f ∈ F', polyDegAct K u p f ∈ F' := fun f hf ↦ by
    rw [hmem_F'_iff] at hf ⊢
    exact (heval_polyAct f.1).trans hf
  let Npoly : MvPolynomial (Fin c) K :=
    ∏ i : Fin p, polyAct K (u ^ i.1) (MvPolynomial.X eLast)
  have hN_hom : Npoly.IsHomogeneous p := by
    have hcard : ∑ _ : Fin p, 1 = p := by simp
    rw [← hcard]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
    have hX : (MvPolynomial.X eLast : MvPolynomial (Fin c) K) ∈
        MvPolynomial.homogeneousSubmodule (Fin c) K 1 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K eLast)
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp
      (polyDegAct K (u ^ i.1) 1 ⟨MvPolynomial.X eLast, hX⟩).2
  let N : PolyDeg K c p := ⟨Npoly, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hN_hom⟩
  have hup : u ^ p = 1 := by
    simpa only [pow_one] using jordanBlock_pow_prime_pow (K := K) p (d := c) (e := 1) (by simpa)
  have hN_inv : polyDegAct K u p N = N := Subtype.ext <| by
    change polyAct K u (∏ i : Fin p, polyAct K (u ^ i.1) (MvPolynomial.X eLast)) =
      ∏ i : Fin p, polyAct K (u ^ i.1) (MvPolynomial.X eLast)
    rw [map_prod]
    let eShift : Fin p ≃ Fin p :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
        invFun := fun i ↦ ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
        left_inv := fun i ↦ Fin.ext <| by
          have hp_pos : 0 < p := (Fact.out : p.Prime).pos
          dsimp only
          rw [Nat.mod_add_mod, show i.1 + 1 + (p - 1) = i.1 + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2]
        right_inv := fun i ↦ Fin.ext <| by
          have hp_pos : 0 < p := (Fact.out : p.Prime).pos
          dsimp only
          rw [Nat.mod_add_mod, show i.1 + (p - 1) + 1 = i.1 + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2] }
    refine Fintype.prod_equiv eShift _ _ fun i ↦ ?_
    rw [← polyAct_mul, ← pow_succ']
    by_cases hlast : i.1 + 1 < p
    · have hmod : (eShift i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlast
      rw [hmod]
    · have heq : i.1 + 1 = p := by omega
      have hmod : (eShift i).1 = 0 := by simp [eShift, heq]
      rw [heq, hmod, pow_zero, hup]
  have hN_coeff : N.1.coeff (Finsupp.single eLast p) = 1 := by
    rw [← heval_hom N]
    change MvPolynomial.aeval pt (∏ i : Fin p, polyAct K (u ^ i.1) (MvPolynomial.X eLast)) = 1
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hev_pow : ∀ k : ℕ,
        MvPolynomial.aeval pt (polyAct K (u ^ k) (MvPolynomial.X eLast)) = 1 := by
      intro k
      induction k with
      | zero => rw [pow_zero, polyAct_one, MvPolynomial.aeval_X]; simp [pt]
      | succ k ih => rw [pow_succ', polyAct_mul, heval_polyAct, ih]
    exact hev_pow i.1
  have hcompl : IsCompl (Submodule.span K {N}) F' := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rcases Submodule.mem_span_singleton.mp hx1 with ⟨r, rfl⟩
      rw [hmem_F'_iff, Submodule.coe_smul, map_smul, heval_hom N, hN_coeff, smul_eq_mul,
        mul_one] at hx2
      rw [hx2, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro f _
      set r : K := MvPolynomial.aeval pt f.1
      have h1 : r • N ∈ Submodule.span K {N} :=
        Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton N))
      have h2 : f - r • N ∈ F' := by
        rw [hmem_F'_iff, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
          heval_hom N, hN_coeff, smul_eq_mul, mul_one, sub_self]
      rw [show f = r • N + (f - r • N) by abel]
      exact Submodule.add_mem_sup h1 h2
  have hspan_inv : ∀ x ∈ Submodule.span K {N}, polyDegAct K u p x ∈ Submodule.span K {N} := by
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [map_smul, hN_inv]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton N))
  have hspan_eq_one : (polyDegAct K u p).restrict hspan_inv = 1 := by
    apply LinearMap.ext; rintro ⟨x, hx⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    apply Subtype.ext
    change polyDegAct K u p (r • N) = r • N
    rw [map_smul, hN_inv]
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    have := hN_coeff; rw [h0] at this; simp at this
  have hspan_dim : finrank K (Submodule.span K {N}) = 1 :=
    finrank_span_singleton hN_ne
  let eSplit : (Submodule.span K {N} × F') ≃ₗ[K] PolyDeg K c p :=
    Submodule.prodEquivOfIsCompl (Submodule.span K {N}) F' hcompl
  have hu_unip : IsUnipotent u := isUnipotent_jordanBlock K c
  have hp_unip : IsUnipotent (polyDegAct K u p) := isUnipotent_polyDegAct K p hu_unip p
  have hsdim_eq : sdim p (polyDegAct K u p) =
      1 + sdim p ((polyDegAct K u p).restrict hF'_inv) := by
    have hconj := sdim_conj p
      (LinearMap.prodMap ((polyDegAct K u p).restrict hspan_inv)
        ((polyDegAct K u p).restrict hF'_inv))
      (polyDegAct K u p) eSplit fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        change polyDegAct K u p a + polyDegAct K u p b = polyDegAct K u p (a + b)
        exact (map_add _ a b).symm
    rw [← hconj, sdim_prodMap p (strandUnip_restrict K hp_unip hspan_inv)
      (strandUnip_restrict K hp_unip hF'_inv), hspan_eq_one, sdim_one, hspan_dim, Nat.cast_one]
  exact ⟨hF'_inv, N, hN_inv, hN_coeff, hcompl, hsdim_eq⟩

private noncomputable def purePSubmodule (p d : ℕ) : Submodule K (PolyDeg K d p) :=
  Submodule.span K (Set.range fun j : Fin d ↦
    (⟨MvPolynomial.X j ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (by simpa using (MvPolynomial.isHomogeneous_X K j).pow p)⟩ : PolyDeg K d p))

private lemma degPStrand0_equiv_polyDeg (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) :
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    ∃ e : DegPStrand K p d 0 ≃ₗ[K] PolyDeg K d p,
      (∀ x, e (strandAct K u 0 x) = polyDegAct K u p (e x)) ∧
      (LinearMap.ker (strandDiff K p d 0 hp0)).map e.toLinearMap = purePSubmodule K p d := by
  intro hp0
  let S0 : Set.powersetCard (Fin d) 0 := ⟨∅, Finset.card_empty⟩
  have huniq : ∀ S : Set.powersetCard (Fin d) 0, S = S0 := fun S ↦
    Subtype.ext (Finset.card_eq_zero.mp (powersetCard_card S))
  let eExt0 : (⋀[K]^0 (Fin d → K)) ≃ₗ[K] K :=
    ((Pi.basisFun K (Fin d)).exteriorPower 0).equivFun.trans
      { toFun := fun f ↦ f S0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun r _ ↦ r
        left_inv := fun f ↦ funext fun S ↦ by rw [huniq S]
        right_inv := fun _ ↦ rfl }
  have hext0_id : extMap 0 u = LinearMap.id := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [extMap, LinearMap.compAlternatingMap_apply, LinearMap.id_apply,
      exteriorPower.map_apply_ιMulti]
    congr 1; funext i; exact i.elim0
  let e : DegPStrand K p d 0 ≃ₗ[K] PolyDeg K d p :=
    (TensorProduct.congr (LinearEquiv.refl K (PolyDeg K d p)) eExt0).trans
      (TensorProduct.rid K (PolyDeg K d p))
  have he_equiv : ∀ x, e (strandAct K u 0 x) = polyDegAct K u p (e x) := fun x ↦ by
    refine TensorProduct.inductionOn x (fun f ω ↦ ?_) (fun x y hx hy ↦ by
      rw [map_add, map_add, map_add, map_add, hx, hy])
    change e (polyDegAct K u p f ⊗ₜ[K] extMap 0 u ω) = _
    rw [hext0_id, LinearMap.id_apply]
    simp [e, TensorProduct.congr_tmul, map_smul]
  have hpure_le : purePSubmodule K p d ≤
      (LinearMap.ker (strandDiff K p d 0 hp0)).map e.toLinearMap := by
    rw [purePSubmodule, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    let xp : PolyDeg K d p :=
      ⟨MvPolynomial.X j ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (by simpa using (MvPolynomial.isHomogeneous_X K j).pow p)⟩
    refine ⟨xp ⊗ₜ[K] eExt0.symm 1, ?_, ?_⟩
    · change xp ⊗ₜ[K] eExt0.symm 1 ∈ LinearMap.ker (strandDiff K p d 0 hp0)
      rw [LinearMap.mem_ker, strandDiff, LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp only [TensorProduct.map_tmul]
      have hpd0 : strandPderiv K p d 0 l xp = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv l (MvPolynomial.X j ^ p) = 0
        rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]
      rw [hpd0, TensorProduct.zero_tmul]
    · simp [e, TensorProduct.congr_tmul, xp]
  have hpure_finrank : finrank K (purePSubmodule K p d) = d := by
    let v : Fin d → PolyDeg K d p := fun j ↦
      ⟨MvPolynomial.X j ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (by simpa using (MvPolynomial.isHomogeneous_X K j).pow p)⟩
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hcoeff := congrArg (fun f : PolyDeg K d p ↦ f.1.coeff (Finsupp.single j p)) hc
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, MvPolynomial.coeff_sum] at hcoeff
      have h0 : (0 : MvPolynomial (Fin d) K).coeff (Finsupp.single j p) = 0 := rfl
      rw [h0] at hcoeff
      rw [Finset.sum_eq_single j] at hcoeff
      · simp only [SetLike.val_smul, MvPolynomial.coeff_smul, smul_eq_mul, v,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ↓reduceIte, mul_one]
          at hcoeff
        exact hcoeff
      · intro l _ hlj
        have hne : Finsupp.single l p ≠ Finsupp.single j p := fun h ↦ by
          have := congrArg (fun m : Fin d →₀ ℕ ↦ m l) h
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hlj] at this
          exact (Nat.ne_of_gt hp0) this
        simp [v, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [purePSubmodule, finrank_span_eq_card hli, Fintype.card_fin]
  have hker_finrank :
      finrank K ((LinearMap.ker (strandDiff K p d 0 hp0)).map e.toLinearMap) = d := by
    rw [← (e.submoduleMap _).finrank_eq]
    exact (degPStrand_koszul_and_cartier K p d u).2.2.2.2.2.1
  exact ⟨e, he_equiv, (Submodule.eq_of_le_of_finrank_eq hpure_le
    (hpure_finrank.trans hker_finrank.symm)).symm⟩

private lemma mvPoly_isHomogeneous_rename {σ τ : Type*} (f : σ → τ) {n : ℕ}
    {q : MvPolynomial σ K} (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename f q).IsHomogeneous n := by
  rw [← MvPolynomial.mem_homogeneousSubmodule, q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [MvPolynomial.rename_monomial, MvPolynomial.mem_homogeneousSubmodule]
  refine MvPolynomial.isHomogeneous_monomial (d := Finsupp.mapDomain f s) (r := q.coeff s) ?_
  have hdeg : Finsupp.degree s = n := by
    have h := hq (Finsupp.mem_support_iff.mp hs)
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at h
    exact h
  simpa using hdeg

private lemma mapDomain_inj_apply {α β : Type*} (g : α → β) (hg : Function.Injective g)
    (f : α →₀ ℕ) (i : α) : Finsupp.mapDomain g f (g i) = f i := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro a _ hai; exact Finsupp.single_eq_of_ne (fun h ↦ hai (hg h.symm))
  · intro _; simp

private lemma mapDomain_castAdd_apply (d₁ d₂ : ℕ) (f : Fin d₁ →₀ ℕ) (i : Fin d₁) :
    Finsupp.mapDomain (Fin.castAdd d₂) f (Fin.castAdd d₂ i) = f i :=
  mapDomain_inj_apply (Fin.castAdd d₂)
    (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)) f i

private lemma mapDomain_natAdd_apply (d₁ d₂ : ℕ) (f : Fin d₂ →₀ ℕ) (j : Fin d₂) :
    Finsupp.mapDomain (Fin.natAdd d₁) f (Fin.natAdd d₁ j) = f j :=
  mapDomain_inj_apply (Fin.natAdd d₁)
    (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)) f j

private noncomputable def polyDegIn1 (K : Type*) [Field K] (d₁ d₂ n : ℕ) :
    PolyDeg K d₁ n →ₗ[K] PolyDeg K (d₁ + d₂) n :=
  { toFun := fun f ↦ ⟨MvPolynomial.rename (Fin.castAdd d₂) f.1,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (mvPoly_isHomogeneous_rename K (Fin.castAdd d₂)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2))⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

private noncomputable def polyDegIn2 (K : Type*) [Field K] (d₁ d₂ n : ℕ) :
    PolyDeg K d₂ n →ₗ[K] PolyDeg K (d₁ + d₂) n :=
  { toFun := fun g ↦ ⟨MvPolynomial.rename (Fin.natAdd d₁) g.1,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (mvPoly_isHomogeneous_rename K (Fin.natAdd d₁)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.2))⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }

private noncomputable def polyDegMulMid (K : Type*) [Field K] (p d₁ d₂ : ℕ) (i : Fin (p - 1)) :
    (PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))) →ₗ[K] PolyDeg K (d₁ + d₂) p :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun g ↦
            ⟨MvPolynomial.rename (Fin.castAdd d₂) f.1 * MvPolynomial.rename (Fin.natAdd d₁) g.1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr <| by
                have h1 := mvPoly_isHomogeneous_rename K (Fin.castAdd d₂)
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2)
                have h2 := mvPoly_isHomogeneous_rename K (Fin.natAdd d₁)
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.2)
                have h := h1.mul h2
                rwa [Nat.add_sub_of_le (by omega : i.1 + 1 ≤ p)] at h⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by simp) }

private noncomputable def polyDegSplitInv (K : Type*) [Field K] (p d₁ d₂ : ℕ) :
    ((PolyDeg K d₁ p × PolyDeg K d₂ p) ×
      (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1)))) →ₗ[K]
      PolyDeg K (d₁ + d₂) p :=
  { toFun := fun z ↦
      polyDegIn1 K d₁ d₂ p z.1.1 + polyDegIn2 K d₁ d₂ p z.1.2 +
        ∑ i : Fin (p - 1), polyDegMulMid K p d₁ d₂ i (z.2 i)
    map_add' := fun x y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
      abel
    map_smul' := fun r x ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        smul_add, Finset.smul_sum] }

private noncomputable def polyDegSplitFwd (K : Type*) [Field K] (p d₁ d₂ : ℕ) :
    PolyDeg K (d₁ + d₂) p →ₗ[K]
      ((PolyDeg K d₁ p × PolyDeg K d₂ p) ×
        (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1)))) :=
  (polyDegBasis K (d₁ + d₂) p).constr K fun α ↦
    let k₁ : ℕ := ∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1
    let k₂ : ℕ := ∑ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1
    have hksum : k₁ + k₂ = p := by
      have h := α.2; rw [Fin.sum_univ_add] at h; exact h
    have hle₁ : ∀ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1 ≤ k₁ := fun i ↦
      Finset.single_le_sum (f := fun i : Fin d₁ ↦ (α.1 (Fin.castAdd d₂ i)).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hle₂ : ∀ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1 ≤ k₂ := fun j ↦
      Finset.single_le_sum (f := fun j : Fin d₂ ↦ (α.1 (Fin.natAdd d₁ j)).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    if hk1_p : k₁ = p then
      ((polyDegBasis K d₁ p ⟨fun i ↦ ⟨(α.1 (Fin.castAdd d₂ i)).1, by have := hle₁ i; omega⟩,
        hk1_p⟩, 0), 0)
    else if hk1_0 : k₁ = 0 then
      ((0, polyDegBasis K d₂ p ⟨fun j ↦ ⟨(α.1 (Fin.natAdd d₁ j)).1, by have := hle₂ j; omega⟩,
        by change k₂ = p; omega⟩), 0)
    else
      ((0, 0), Pi.single (⟨k₁ - 1, by omega⟩ : Fin (p - 1))
        (polyDegBasis K d₁ (k₁ - 1 + 1)
            ⟨fun i ↦ ⟨(α.1 (Fin.castAdd d₂ i)).1, by have := hle₁ i; omega⟩,
              by change k₁ = k₁ - 1 + 1; omega⟩ ⊗ₜ[K]
          polyDegBasis K d₂ (p - (k₁ - 1 + 1))
            ⟨fun j ↦ ⟨(α.1 (Fin.natAdd d₁ j)).1, by have := hle₂ j; omega⟩,
              by change k₂ = p - (k₁ - 1 + 1); omega⟩))

private lemma polyDegSplit_ren_mul (d₁ d₂ n₁ n₂ : ℕ)
    (α₁ : {α : Fin d₁ → Fin (n₁ + 1) // ∑ i : Fin d₁, (α i).1 = n₁})
    (α₂ : {α : Fin d₂ → Fin (n₂ + 1) // ∑ j : Fin d₂, (α j).1 = n₂}) :
    MvPolynomial.rename (Fin.castAdd d₂) (polyDegBasis K d₁ n₁ α₁).1 *
      MvPolynomial.rename (Fin.natAdd d₁) (polyDegBasis K d₂ n₂ α₂).1 =
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦
        Fin.addCases (fun i ↦ (α₁.1 i).1) (fun j ↦ (α₂.1 j).1) t) (1 : K) := by
  rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial,
    MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have hexp :
      (Finsupp.mapDomain (Fin.castAdd d₂)
          (Finsupp.equivFunOnFinite.symm fun i : Fin d₁ ↦ (α₁.1 i).1)) +
      (Finsupp.mapDomain (Fin.natAdd d₁)
          (Finsupp.equivFunOnFinite.symm fun j : Fin d₂ ↦ (α₂.1 j).1)) =
      Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦
        Fin.addCases (fun i ↦ (α₁.1 i).1) (fun j ↦ (α₂.1 j).1) t := by
    ext t
    refine Fin.addCases ?_ ?_ t
    · intro i
      have hnot2 : Fin.castAdd d₂ i ∉ Set.range (Fin.natAdd d₁) := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      rw [Finsupp.coe_add, Pi.add_apply,
        mapDomain_castAdd_apply d₁ d₂,
        Finsupp.mapDomain_of_notMem_range _ _ hnot2, add_zero,
        Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        Fin.addCases_left]
    · intro j
      have hnot1 : Fin.natAdd d₁ j ∉ Set.range (Fin.castAdd d₂) := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
      rw [Finsupp.coe_add, Pi.add_apply,
        Finsupp.mapDomain_of_notMem_range _ _ hnot1,
        mapDomain_natAdd_apply d₁ d₂, zero_add,
        Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        Fin.addCases_right]
  rw [hexp]

private lemma polyDegIn1_val (d₁ d₂ n : ℕ) (f : PolyDeg K d₁ n) :
    (polyDegIn1 K d₁ d₂ n f).1 = MvPolynomial.rename (Fin.castAdd d₂) f.1 := rfl

private lemma polyDegIn2_val (d₁ d₂ n : ℕ) (g : PolyDeg K d₂ n) :
    (polyDegIn2 K d₁ d₂ n g).1 = MvPolynomial.rename (Fin.natAdd d₁) g.1 := rfl

private lemma polyDegSplitInv_apply (p d₁ d₂ : ℕ)
    (z : (PolyDeg K d₁ p × PolyDeg K d₂ p) ×
      (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1)))) :
    polyDegSplitInv K p d₁ d₂ z =
      polyDegIn1 K d₁ d₂ p z.1.1 + polyDegIn2 K d₁ d₂ p z.1.2 +
        ∑ i : Fin (p - 1), polyDegMulMid K p d₁ d₂ i (z.2 i) := rfl

private lemma polyDegSplit_inv_comp_fwd (p d₁ d₂ : ℕ) :
    (polyDegSplitInv K p d₁ d₂).comp (polyDegSplitFwd K p d₁ d₂) = LinearMap.id := by
  apply (polyDegBasis K (d₁ + d₂) p).ext; intro α
  simp only [LinearMap.comp_apply, LinearMap.id_apply, polyDegSplitFwd, Basis.constr_basis]
  set k₁ : ℕ := ∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1
  set k₂ : ℕ := ∑ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1
  have hksum : k₁ + k₂ = p := by have h := α.2; rw [Fin.sum_univ_add] at h; exact h
  split_ifs with hk1_p hk1_0
  · apply Subtype.ext
    rw [polyDegSplitInv_apply]
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
    rw [polyDegIn1_val, polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]
    have hk2_0 : ∀ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1 = 0 := fun j ↦ by
      have hle := Finset.single_le_sum (f := fun j : Fin d₂ ↦ (α.1 (Fin.natAdd d₁ j)).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hexp : Finsupp.mapDomain (Fin.castAdd d₂)
          (Finsupp.equivFunOnFinite.symm fun i : Fin d₁ ↦ (α.1 (Fin.castAdd d₂ i)).1) =
        Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
      ext t; refine Fin.addCases ?_ ?_ t
      · intro i
        rw [mapDomain_castAdd_apply d₁ d₂,
          Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      · intro j
        have hnot1 : Fin.natAdd d₁ j ∉ Set.range (Fin.castAdd d₂) := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot1,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        exact (hk2_0 j).symm
    rw [hexp]
  · apply Subtype.ext
    rw [polyDegSplitInv_apply]
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add, add_zero]
    rw [polyDegIn2_val, polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]
    have hk1_all : ∀ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1 = 0 := fun i ↦ by
      have hle := Finset.single_le_sum (f := fun i : Fin d₁ ↦ (α.1 (Fin.castAdd d₂ i)).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hexp : Finsupp.mapDomain (Fin.natAdd d₁)
          (Finsupp.equivFunOnFinite.symm fun j : Fin d₂ ↦ (α.1 (Fin.natAdd d₁ j)).1) =
        Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
      ext t; refine Fin.addCases ?_ ?_ t
      · intro i
        have hnot2 : Fin.castAdd d₂ i ∉ Set.range (Fin.natAdd d₁) := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot2,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        exact (hk1_all i).symm
      · intro j
        rw [mapDomain_natAdd_apply d₁ d₂,
          Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [hexp]
  · apply Subtype.ext
    rw [polyDegSplitInv_apply]
    rw [map_zero, map_zero, zero_add, zero_add]
    rw [Finset.sum_eq_single (⟨k₁ - 1, by omega⟩ : Fin (p - 1))]
    · dsimp only
      rw [Pi.single_eq_same]
      change MvPolynomial.rename (Fin.castAdd d₂) (polyDegBasis K d₁ (k₁ - 1 + 1) _).1 *
          MvPolynomial.rename (Fin.natAdd d₁) (polyDegBasis K d₂ (p - (k₁ - 1 + 1)) _).1 =
        (polyDegBasis K (d₁ + d₂) p α).1
      rw [polyDegSplit_ren_mul (K := K) d₁ d₂, polyDegBasis_val]
      have hexp :
          (Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦
            Fin.addCases (fun i ↦ (α.1 (Fin.castAdd d₂ i)).1)
              (fun j ↦ (α.1 (Fin.natAdd d₁ j)).1) t) =
          Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
        ext t; refine Fin.addCases ?_ ?_ t <;> intro l <;>
          simp [Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [hexp]
    · intro i _ hne
      dsimp only
      rw [Pi.single_eq_of_ne hne, map_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma polyDegSplit_fwd_comp_inv (p : ℕ) [Fact p.Prime] (d₁ d₂ : ℕ) :
    (polyDegSplitFwd K p d₁ d₂).comp (polyDegSplitInv K p d₁ d₂) = LinearMap.id := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∀ f : PolyDeg K d₁ p,
      polyDegSplitFwd K p d₁ d₂ (polyDegIn1 K d₁ d₂ p f) = ((f, 0), 0) := by
    have hlin : (polyDegSplitFwd K p d₁ d₂).comp (polyDegIn1 K d₁ d₂ p) =
        (LinearMap.inl K (PolyDeg K d₁ p × PolyDeg K d₂ p) _).comp
          (LinearMap.inl K (PolyDeg K d₁ p) (PolyDeg K d₂ p)) := by
      apply (polyDegBasis K d₁ p).ext; intro α₁
      simp only [LinearMap.comp_apply, LinearMap.inl_apply]
      let α : {α : Fin (d₁ + d₂) → Fin (p + 1) // ∑ t : Fin (d₁ + d₂), (α t).1 = p} :=
        ⟨fun t ↦ Fin.addCases (motive := fun _ ↦ Fin (p + 1))
            (fun i ↦ α₁.1 i) (fun _ ↦ ⟨0, by omega⟩) t, by
          rw [Fin.sum_univ_add]; simp [α₁.2]⟩
      have hin : polyDegIn1 K d₁ d₂ p (polyDegBasis K d₁ p α₁) = polyDegBasis K (d₁ + d₂) p α := by
        apply Subtype.ext
        change MvPolynomial.rename (Fin.castAdd d₂) (polyDegBasis K d₁ p α₁).1 = _
        rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]
        have hexp : Finsupp.mapDomain (Fin.castAdd d₂)
              (Finsupp.equivFunOnFinite.symm fun i : Fin d₁ ↦ (α₁.1 i).1) =
            Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
          ext t; refine Fin.addCases ?_ ?_ t
          · intro i
            rw [mapDomain_castAdd_apply d₁ d₂,
              Finsupp.equivFunOnFinite_symm_apply_apply,
              Finsupp.equivFunOnFinite_symm_apply_apply]
            simp [α]
          · intro j
            have hnot1 : Fin.natAdd d₁ j ∉ Set.range (Fin.castAdd d₂) := by
              rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
            rw [Finsupp.mapDomain_of_notMem_range _ _ hnot1,
              Finsupp.equivFunOnFinite_symm_apply_apply]
            simp [α]
        rw [hexp]
      rw [hin]; simp only [polyDegSplitFwd, Basis.constr_basis]
      have hk1 : ∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1 = p := by simp [α, α₁.2]
      simp only [hk1, ↓reduceDIte]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      dsimp only
      congr 1; apply Subtype.ext; funext i; apply Fin.ext; simp [α]
    exact fun f ↦ LinearMap.congr_fun hlin f
  have h2 : ∀ g : PolyDeg K d₂ p,
      polyDegSplitFwd K p d₁ d₂ (polyDegIn2 K d₁ d₂ p g) = ((0, g), 0) := by
    have hlin : (polyDegSplitFwd K p d₁ d₂).comp (polyDegIn2 K d₁ d₂ p) =
        (LinearMap.inl K (PolyDeg K d₁ p × PolyDeg K d₂ p) _).comp
          (LinearMap.inr K (PolyDeg K d₁ p) (PolyDeg K d₂ p)) := by
      apply (polyDegBasis K d₂ p).ext; intro α₂
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
      let α : {α : Fin (d₁ + d₂) → Fin (p + 1) // ∑ t : Fin (d₁ + d₂), (α t).1 = p} :=
        ⟨fun t ↦ Fin.addCases (motive := fun _ ↦ Fin (p + 1))
            (fun _ ↦ ⟨0, by omega⟩) (fun j ↦ α₂.1 j) t, by
          rw [Fin.sum_univ_add]; simp [α₂.2]⟩
      have hin : polyDegIn2 K d₁ d₂ p (polyDegBasis K d₂ p α₂) = polyDegBasis K (d₁ + d₂) p α := by
        apply Subtype.ext
        change MvPolynomial.rename (Fin.natAdd d₁) (polyDegBasis K d₂ p α₂).1 = _
        rw [polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]
        have hexp : Finsupp.mapDomain (Fin.natAdd d₁)
              (Finsupp.equivFunOnFinite.symm fun j : Fin d₂ ↦ (α₂.1 j).1) =
            Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
          ext t; refine Fin.addCases ?_ ?_ t
          · intro i
            have hnot2 : Fin.castAdd d₂ i ∉ Set.range (Fin.natAdd d₁) := by
              rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
            rw [Finsupp.mapDomain_of_notMem_range _ _ hnot2,
              Finsupp.equivFunOnFinite_symm_apply_apply]
            simp [α]
          · intro j
            rw [mapDomain_natAdd_apply d₁ d₂,
              Finsupp.equivFunOnFinite_symm_apply_apply,
              Finsupp.equivFunOnFinite_symm_apply_apply]
            simp [α]
        rw [hexp]
      rw [hin]; simp only [polyDegSplitFwd, Basis.constr_basis]
      have hk1 : ∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1 = 0 := by simp [α]
      have hne : (0 : ℕ) ≠ p := Nat.ne_of_lt hp_pos
      simp only [hk1, hne, ↓reduceDIte]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      dsimp only
      congr 1; apply Subtype.ext; funext j; apply Fin.ext; simp [α]
    exact fun g ↦ LinearMap.congr_fun hlin g
  have h3 : ∀ (i : Fin (p - 1))
      (z : PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))),
      polyDegSplitFwd K p d₁ d₂ (polyDegMulMid K p d₁ d₂ i z) = ((0, 0), Pi.single i z) := by
    intro i
    have hlin : (polyDegSplitFwd K p d₁ d₂).comp (polyDegMulMid K p d₁ d₂ i) =
        (LinearMap.inr K (PolyDeg K d₁ p × PolyDeg K d₂ p) _).comp
          (LinearMap.single K
            (fun j : Fin (p - 1) ↦
              PolyDeg K d₁ (j.1 + 1) ⊗[K] PolyDeg K d₂ (p - (j.1 + 1))) i) := by
      apply ((polyDegBasis K d₁ (i.1 + 1)).tensorProduct
        (polyDegBasis K d₂ (p - (i.1 + 1)))).ext
      rintro ⟨α₁, α₂⟩
      simp only [LinearMap.comp_apply, Basis.tensorProduct_apply, LinearMap.inr_apply,
        LinearMap.single_apply]
      let α : {α : Fin (d₁ + d₂) → Fin (p + 1) // ∑ t : Fin (d₁ + d₂), (α t).1 = p} :=
        ⟨fun t ↦ Fin.addCases (motive := fun _ ↦ Fin (p + 1))
            (fun a ↦ ⟨(α₁.1 a).1, by have := (α₁.1 a).2; omega⟩)
            (fun b ↦ ⟨(α₂.1 b).1, by have := (α₂.1 b).2; omega⟩) t, by
          rw [Fin.sum_univ_add]
          have h1s : (∑ a : Fin d₁, (Fin.addCases (motive := fun _ ↦ Fin (p + 1))
              (fun a ↦ ⟨(α₁.1 a).1, by have := (α₁.1 a).2; omega⟩)
              (fun b ↦ ⟨(α₂.1 b).1, by have := (α₂.1 b).2; omega⟩)
              (Fin.castAdd d₂ a)).1) = i.1 + 1 := by simp [α₁.2]
          have h2s : (∑ b : Fin d₂, (Fin.addCases (motive := fun _ ↦ Fin (p + 1))
              (fun a ↦ ⟨(α₁.1 a).1, by have := (α₁.1 a).2; omega⟩)
              (fun b ↦ ⟨(α₂.1 b).1, by have := (α₂.1 b).2; omega⟩)
              (Fin.natAdd d₁ b)).1) = p - (i.1 + 1) := by simp [α₂.2]
          rw [h1s, h2s]; omega⟩
      have hmul : polyDegMulMid K p d₁ d₂ i (polyDegBasis K d₁ (i.1 + 1) α₁ ⊗ₜ[K]
          polyDegBasis K d₂ (p - (i.1 + 1)) α₂) = polyDegBasis K (d₁ + d₂) p α := by
        apply Subtype.ext
        change MvPolynomial.rename (Fin.castAdd d₂) (polyDegBasis K d₁ (i.1 + 1) α₁).1 *
            MvPolynomial.rename (Fin.natAdd d₁) (polyDegBasis K d₂ (p - (i.1 + 1)) α₂).1 = _
        rw [polyDegSplit_ren_mul (K := K) d₁ d₂, polyDegBasis_val]
        have hexp :
            (Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦
              Fin.addCases (fun a ↦ (α₁.1 a).1) (fun b ↦ (α₂.1 b).1) t) =
            Finsupp.equivFunOnFinite.symm fun t : Fin (d₁ + d₂) ↦ (α.1 t).1 := by
          ext t; refine Fin.addCases ?_ ?_ t <;> intro l <;>
            simp [α, Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [hexp]
      rw [hmul]; simp only [polyDegSplitFwd, Basis.constr_basis]
      have hk1 : ∑ a : Fin d₁, (α.1 (Fin.castAdd d₂ a)).1 = i.1 + 1 := by simp [α, α₁.2]
      have hne_p : i.1 + 1 ≠ p := by omega
      have hne_0 : i.1 + 1 ≠ 0 := by omega
      simp only [hk1, hne_p, hne_0, ↓reduceDIte]
      refine Prod.ext rfl ?_
      dsimp only
      have hgen : ∀ (j : Fin (p - 1)) (hj : j = i)
          (β₁ : {β : Fin d₁ → Fin (j.1 + 1 + 1) // ∑ a, (β a).1 = j.1 + 1})
          (β₂ : {β : Fin d₂ → Fin (p - (j.1 + 1) + 1) // ∑ b, (β b).1 = p - (j.1 + 1)}),
          (∀ a, (β₁.1 a).1 = (α₁.1 a).1) → (∀ b, (β₂.1 b).1 = (α₂.1 b).1) →
          Pi.single (M := fun j : Fin (p - 1) ↦
              PolyDeg K d₁ (j.1 + 1) ⊗[K] PolyDeg K d₂ (p - (j.1 + 1))) j
            (polyDegBasis K d₁ (j.1 + 1) β₁ ⊗ₜ[K] polyDegBasis K d₂ (p - (j.1 + 1)) β₂) =
          Pi.single (M := fun j : Fin (p - 1) ↦
              PolyDeg K d₁ (j.1 + 1) ⊗[K] PolyDeg K d₂ (p - (j.1 + 1))) i
            (polyDegBasis K d₁ (i.1 + 1) α₁ ⊗ₜ[K]
              polyDegBasis K d₂ (p - (i.1 + 1)) α₂) := by
        rintro _ rfl β₁ β₂ hβ₁ hβ₂
        have h1eq : β₁ = α₁ := Subtype.ext (funext fun a ↦ Fin.ext (hβ₁ a))
        have h2eq : β₂ = α₂ := Subtype.ext (funext fun b ↦ Fin.ext (hβ₂ b))
        rw [h1eq, h2eq]
      exact hgen ⟨_, _⟩ (Fin.ext (by dsimp only; omega)) _ _
        (fun a ↦ by simp [α]) (fun b ↦ by simp [α])
    exact fun z ↦ LinearMap.congr_fun hlin z
  apply LinearMap.ext; rintro ⟨⟨f, g⟩, w⟩
  change polyDegSplitFwd K p d₁ d₂
      (polyDegIn1 K d₁ d₂ p f + polyDegIn2 K d₁ d₂ p g +
        ∑ i : Fin (p - 1), polyDegMulMid K p d₁ d₂ i (w i)) = ((f, g), w)
  simp only [map_add, map_sum, h1, h2, h3]
  apply Prod.ext
  · simp [Prod.fst_sum]
  · funext i
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact (h (Finset.mem_univ i)).elim

private lemma polyDeg_directSum_split (p : ℕ) [Fact p.Prime] [CharP K p] (d₁ d₂ : ℕ)
    (u₁ : Module.End K (Fin d₁ → K)) (u₂ : Module.End K (Fin d₂ → K)) :
    let eSum : ((Fin d₁ → K) × (Fin d₂ → K)) ≃ₗ[K] (Fin (d₁ + d₂) → K) :=
      { toFun := fun v ↦ Fin.append v.1 v.2
        map_add' := fun v w ↦ by
          funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
        map_smul' := fun r v ↦ by
          funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
        invFun := fun v ↦ (fun i ↦ v (Fin.castAdd d₂ i), fun j ↦ v (Fin.natAdd d₁ j))
        left_inv := fun v ↦ by ext i <;> simp
        right_inv := fun v ↦ by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp }
    let uSum : Module.End K (Fin (d₁ + d₂) → K) :=
      eSum.toLinearMap.comp ((LinearMap.prodMap u₁ u₂).comp eSum.symm.toLinearMap)
    ∃ e : PolyDeg K (d₁ + d₂) p ≃ₗ[K]
        (PolyDeg K d₁ p × PolyDeg K d₂ p) ×
          (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))),
      (∀ x, e (polyDegAct K uSum p x) =
        (LinearMap.prodMap
          (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p))
          (LinearMap.piMap fun i : Fin (p - 1) ↦
            TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))))
          (e x)) ∧
      (purePSubmodule K p (d₁ + d₂)).map e.toLinearMap =
        ((purePSubmodule K p d₁).prod (purePSubmodule K p d₂)).prod ⊥ := by
  intro eSum uSum
  have hren1_act : ∀ f : MvPolynomial (Fin d₁) K,
      polyAct K uSum (MvPolynomial.rename (Fin.castAdd d₂) f) =
        MvPolynomial.rename (Fin.castAdd d₂) (polyAct K u₁ f) := by
    have hcomp : (polyAct K uSum).comp (MvPolynomial.rename (Fin.castAdd d₂)) =
        (MvPolynomial.rename (Fin.castAdd d₂)).comp (polyAct K u₁) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, polyAct, MvPolynomial.aeval_X,
        map_sum, map_smul, Fin.sum_univ_add]
      have hsymm : eSum.symm (Pi.single (Fin.castAdd d₂ i) (1 : K) : Fin (d₁ + d₂) → K) =
          (Pi.single i (1 : K), 0) := by
        apply Prod.ext
        · funext a
          change (Pi.single (Fin.castAdd d₂ i) (1 : K) : Fin (d₁ + d₂) → K) (Fin.castAdd d₂ a) =
            (Pi.single i (1 : K) : Fin d₁ → K) a
          by_cases h : a = i
          · subst h; simp
          · have hne : Fin.castAdd d₂ a ≠ Fin.castAdd d₂ i :=
              fun hc ↦ h (Fin.ext (by simpa using congrArg Fin.val hc))
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
        · funext a
          change (Pi.single (Fin.castAdd d₂ i) (1 : K) : Fin (d₁ + d₂) → K) (Fin.natAdd d₁ a) = 0
          have hne : Fin.natAdd d₁ a ≠ Fin.castAdd d₂ i := by
            intro hc; have := congrArg Fin.val hc; simp at this; omega
          exact Pi.single_eq_of_ne (M := fun _ : Fin (d₁ + d₂) ↦ K) hne (1 : K)
      have huSum_eq : uSum (Pi.single (Fin.castAdd d₂ i) 1) =
          Fin.append (u₁ (Pi.single i 1)) 0 := by
        change eSum ((LinearMap.prodMap u₁ u₂) (eSum.symm (Pi.single (Fin.castAdd d₂ i) 1))) = _
        rw [hsymm, LinearMap.prodMap_apply, map_zero]; rfl
      have h1 : ∀ l : Fin d₁,
          uSum (Pi.single (Fin.castAdd d₂ i) 1) (Fin.castAdd d₂ l) = u₁ (Pi.single i 1) l := by
        intro l; rw [huSum_eq, Fin.append_left]
      have h2 : ∀ l : Fin d₂,
          uSum (Pi.single (Fin.castAdd d₂ i) 1) (Fin.natAdd d₁ l) = 0 := by
        intro l; rw [huSum_eq, Fin.append_right]; rfl
      simp_rw [h1, h2, zero_smul, Finset.sum_const_zero, add_zero]
    exact fun f ↦ AlgHom.congr_fun hcomp f
  have hren2_act : ∀ g : MvPolynomial (Fin d₂) K,
      polyAct K uSum (MvPolynomial.rename (Fin.natAdd d₁) g) =
        MvPolynomial.rename (Fin.natAdd d₁) (polyAct K u₂ g) := by
    have hcomp : (polyAct K uSum).comp (MvPolynomial.rename (Fin.natAdd d₁)) =
        (MvPolynomial.rename (Fin.natAdd d₁)).comp (polyAct K u₂) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, polyAct, MvPolynomial.aeval_X,
        map_sum, map_smul, Fin.sum_univ_add]
      have hsymm : eSum.symm (Pi.single (Fin.natAdd d₁ j) (1 : K) : Fin (d₁ + d₂) → K) =
          (0, Pi.single j (1 : K)) := by
        apply Prod.ext
        · funext a
          change (Pi.single (Fin.natAdd d₁ j) (1 : K) : Fin (d₁ + d₂) → K) (Fin.castAdd d₂ a) = 0
          have hne : Fin.castAdd d₂ a ≠ Fin.natAdd d₁ j := by
            intro hc; have := congrArg Fin.val hc; simp at this; omega
          exact Pi.single_eq_of_ne (M := fun _ : Fin (d₁ + d₂) ↦ K) hne (1 : K)
        · funext a
          change (Pi.single (Fin.natAdd d₁ j) (1 : K) : Fin (d₁ + d₂) → K) (Fin.natAdd d₁ a) =
            (Pi.single j (1 : K) : Fin d₂ → K) a
          by_cases h : a = j
          · subst h; simp
          · have hne : Fin.natAdd d₁ a ≠ Fin.natAdd d₁ j :=
              fun hc ↦ h (Fin.ext (by simpa using congrArg Fin.val hc))
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
      have huSum_eq : uSum (Pi.single (Fin.natAdd d₁ j) 1) =
          Fin.append 0 (u₂ (Pi.single j 1)) := by
        change eSum ((LinearMap.prodMap u₁ u₂) (eSum.symm (Pi.single (Fin.natAdd d₁ j) 1))) = _
        rw [hsymm, LinearMap.prodMap_apply, map_zero]; rfl
      have h1 : ∀ l : Fin d₁,
          uSum (Pi.single (Fin.natAdd d₁ j) 1) (Fin.castAdd d₂ l) = 0 := by
        intro l; rw [huSum_eq, Fin.append_left]; rfl
      have h2 : ∀ l : Fin d₂,
          uSum (Pi.single (Fin.natAdd d₁ j) 1) (Fin.natAdd d₁ l) = u₂ (Pi.single j 1) l := by
        intro l; rw [huSum_eq, Fin.append_right]
      simp_rw [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]
    exact fun g ↦ AlgHom.congr_fun hcomp g
  let e : PolyDeg K (d₁ + d₂) p ≃ₗ[K]
      (PolyDeg K d₁ p × PolyDeg K d₂ p) ×
        (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))) :=
    { toLinearMap := polyDegSplitFwd K p d₁ d₂
      invFun := polyDegSplitInv K p d₁ d₂
      left_inv := LinearMap.congr_fun (polyDegSplit_inv_comp_fwd (K := K) p d₁ d₂)
      right_inv := LinearMap.congr_fun (polyDegSplit_fwd_comp_inv (K := K) p d₁ d₂) }
  have hψ_equiv : ∀ z, polyDegAct K uSum p (polyDegSplitInv K p d₁ d₂ z) =
      polyDegSplitInv K p d₁ d₂ ((LinearMap.prodMap
          (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p))
          (LinearMap.piMap fun i : Fin (p - 1) ↦
            TensorProduct.map (polyDegAct K u₁ (i.1 + 1))
              (polyDegAct K u₂ (p - (i.1 + 1))))) z) := by
    rintro ⟨⟨f, g⟩, w⟩
    apply Subtype.ext
    simp only [polyDegSplitInv, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
      map_add, map_sum, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
    change polyAct K uSum (polyDegIn1 K d₁ d₂ p f).1 + polyAct K uSum (polyDegIn2 K d₁ d₂ p g).1 +
        ∑ i : Fin (p - 1), polyAct K uSum (polyDegMulMid K p d₁ d₂ i (w i)).1 = _
    congr 1
    · congr 1
      · exact hren1_act f.1
      · exact hren2_act g.1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change polyAct K uSum (polyDegMulMid K p d₁ d₂ i (w i)).1 =
        (polyDegMulMid K p d₁ d₂ i
          (TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))
            (w i))).1
      refine TensorProduct.inductionOn (w i) (fun a b ↦ ?_) (fun x y hx hy ↦ by
        simp only [map_add, Submodule.coe_add, hx, hy])
      change polyAct K uSum
          (MvPolynomial.rename (Fin.castAdd d₂) a.1 * MvPolynomial.rename (Fin.natAdd d₁) b.1) =
        MvPolynomial.rename (Fin.castAdd d₂) (polyAct K u₁ a.1) *
          MvPolynomial.rename (Fin.natAdd d₁) (polyAct K u₂ b.1)
      rw [map_mul, hren1_act, hren2_act]
  have he_equiv : ∀ x, e (polyDegAct K uSum p x) =
      (LinearMap.prodMap
        (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p))
        (LinearMap.piMap fun i : Fin (p - 1) ↦
          TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))))
        (e x) := fun x ↦ by
    apply e.symm.injective
    change polyDegSplitInv K p d₁ d₂ (e (polyDegAct K uSum p x)) = polyDegSplitInv K p d₁ d₂ _
    rw [← hψ_equiv (e x)]
    have hinv : polyDegSplitInv K p d₁ d₂ (e x) = x :=
      LinearMap.congr_fun (polyDegSplit_inv_comp_fwd (K := K) p d₁ d₂) x
    have hinv2 : polyDegSplitInv K p d₁ d₂ (e (polyDegAct K uSum p x)) = polyDegAct K uSum p x :=
      LinearMap.congr_fun (polyDegSplit_inv_comp_fwd (K := K) p d₁ d₂) (polyDegAct K uSum p x)
    rw [hinv, hinv2]
  have hpure_map : (purePSubmodule K p (d₁ + d₂)).map e.toLinearMap =
      ((purePSubmodule K p d₁).prod (purePSubmodule K p d₂)).prod ⊥ := by
    let pureX (d : ℕ) (i : Fin d) : PolyDeg K d p :=
      ⟨MvPolynomial.X i ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (by simpa using (MvPolynomial.isHomogeneous_X K i).pow p)⟩
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, purePSubmodule, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Fin.addCases ?_ ?_ t
      · intro i
        have hEq : pureX (d₁ + d₂) (Fin.castAdd d₂ i) =
            polyDegSplitInv K p d₁ d₂ ((pureX d₁ i, 0), 0) := Subtype.ext <| by
          simp [polyDegSplitInv, polyDegIn1, pureX]
        have heEq : e (polyDegSplitInv K p d₁ d₂ ((pureX d₁ i, 0), 0)) = ((pureX d₁ i, 0), 0) :=
          LinearMap.congr_fun (polyDegSplit_fwd_comp_inv (K := K) p d₁ d₂) ((pureX d₁ i, 0), 0)
        change e (pureX (d₁ + d₂) (Fin.castAdd d₂ i)) ∈ _
        rw [hEq, heEq]
        exact Submodule.mem_prod.mpr
          ⟨Submodule.mem_prod.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, zero_mem _⟩,
            (Submodule.mem_bot K).mpr rfl⟩
      · intro j
        have hEq : pureX (d₁ + d₂) (Fin.natAdd d₁ j) =
            polyDegSplitInv K p d₁ d₂ ((0, pureX d₂ j), 0) := Subtype.ext <| by
          simp [polyDegSplitInv, polyDegIn2, pureX]
        have heEq : e (polyDegSplitInv K p d₁ d₂ ((0, pureX d₂ j), 0)) = ((0, pureX d₂ j), 0) :=
          LinearMap.congr_fun (polyDegSplit_fwd_comp_inv (K := K) p d₁ d₂) ((0, pureX d₂ j), 0)
        change e (pureX (d₁ + d₂) (Fin.natAdd d₁ j)) ∈ _
        rw [hEq, heEq]
        exact Submodule.mem_prod.mpr
          ⟨Submodule.mem_prod.mpr ⟨zero_mem _, Submodule.subset_span ⟨j, rfl⟩⟩,
            (Submodule.mem_bot K).mpr rfl⟩
    · rintro ⟨⟨f, g⟩, w⟩ hmem
      have h1 := (Submodule.mem_prod.mp (Submodule.mem_prod.mp hmem).1).1
      have h2 := (Submodule.mem_prod.mp (Submodule.mem_prod.mp hmem).1).2
      have h3 : w = 0 := (Submodule.mem_bot K).mp (Submodule.mem_prod.mp hmem).2
      subst h3
      refine ⟨polyDegSplitInv K p d₁ d₂ ((f, g), 0), ?_,
        LinearMap.congr_fun (polyDegSplit_fwd_comp_inv (K := K) p d₁ d₂) ((f, g), 0)⟩
      have hψ1 : polyDegIn1 K d₁ d₂ p f ∈ purePSubmodule K p (d₁ + d₂) := by
        have hle : (purePSubmodule K p d₁).map (polyDegIn1 K d₁ d₂ p) ≤
            purePSubmodule K p (d₁ + d₂) := by
          rw [Submodule.map_le_iff_le_comap, purePSubmodule, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap]
          have hEq : polyDegIn1 K d₁ d₂ p (pureX d₁ i) = pureX (d₁ + d₂) (Fin.castAdd d₂ i) :=
            Subtype.ext (by simp [polyDegIn1, pureX])
          change polyDegIn1 K d₁ d₂ p (pureX d₁ i) ∈ purePSubmodule K p (d₁ + d₂)
          rw [hEq]
          exact Submodule.subset_span ⟨Fin.castAdd d₂ i, rfl⟩
        exact hle ⟨f, h1, rfl⟩
      have hψ2 : polyDegIn2 K d₁ d₂ p g ∈ purePSubmodule K p (d₁ + d₂) := by
        have hle : (purePSubmodule K p d₂).map (polyDegIn2 K d₁ d₂ p) ≤
            purePSubmodule K p (d₁ + d₂) := by
          rw [Submodule.map_le_iff_le_comap, purePSubmodule, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap]
          have hEq : polyDegIn2 K d₁ d₂ p (pureX d₂ j) = pureX (d₁ + d₂) (Fin.natAdd d₁ j) :=
            Subtype.ext (by simp [polyDegIn2, pureX])
          change polyDegIn2 K d₁ d₂ p (pureX d₂ j) ∈ purePSubmodule K p (d₁ + d₂)
          rw [hEq]
          exact Submodule.subset_span ⟨Fin.natAdd d₁ j, rfl⟩
        exact hle ⟨g, h2, rfl⟩
      have hsum : polyDegSplitInv K p d₁ d₂ ((f, g), 0) =
          polyDegIn1 K d₁ d₂ p f + polyDegIn2 K d₁ d₂ p g := by simp [polyDegSplitInv]
      rw [hsum]
      exact add_mem hψ1 hψ2
  exact ⟨e, he_equiv, hpure_map⟩

/-- **Moves-check Lemma 2.1(d) (Direct-sum additivity of degree-0 Cartier defect `Δ_0`)**
(`results/half-spin-oddp-moves-check.md` §2 Lemma 2.1(c)–(d), `d2c434d`):
for `V = K^{d₁} × K^{d₂}` with `u = prodMap u₁ u₂`, `Δ_0(V) = sdim(S^p V) - sdim(ker d_0) -
sdim(S^p V / ker d_0)` is additive: `Δ_0(u₁ ⊕ u₂) = Δ_0(u₁) + Δ_0(u₂)`. -/
theorem degPStrand_cartier_degree0_additivity (p : ℕ) [Fact p.Prime] [CharP K p]
    (d₁ d₂ : ℕ) (u₁ : Module.End K (Fin d₁ → K)) (u₂ : Module.End K (Fin d₂ → K))
    (hu₁ : IsUnipotent u₁) (hu₂ : IsUnipotent u₂) :
    let eSum : ((Fin d₁ → K) × (Fin d₂ → K)) ≃ₗ[K] (Fin (d₁ + d₂) → K) :=
      { toFun := fun v ↦ Fin.append v.1 v.2
        map_add' := fun v w ↦ by
          funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
        map_smul' := fun r v ↦ by
          funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
        invFun := fun v ↦ (fun i ↦ v (Fin.castAdd d₂ i), fun j ↦ v (Fin.natAdd d₁ j))
        left_inv := fun v ↦ by ext i <;> simp
        right_inv := fun v ↦ by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp }
    let uSum : Module.End K (Fin (d₁ + d₂) → K) :=
      eSum.toLinearMap.comp ((LinearMap.prodMap u₁ u₂).comp eSum.symm.toLinearMap)
    have hinv : ∀ (d : ℕ) (u : Module.End K (Fin d → K)),
        ∀ x ∈ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos),
          strandAct K u 0 x ∈ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos) :=
      fun d u x hx ↦ by
        rw [LinearMap.mem_ker, strandDiff_equivariant, LinearMap.mem_ker.mp hx, map_zero]
    let Δ₀ (d : ℕ) (u : Module.End K (Fin d → K)) : ZMod p :=
      sdim p (strandAct (p := p) K u 0) -
      sdim p ((strandAct (p := p) K u 0).restrict (hinv d u)) -
      sdim p (Submodule.mapQ (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
        (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
        (strandAct (p := p) K u 0) (fun x hx ↦ hinv d u x hx))
    Δ₀ (d₁ + d₂) uSum = Δ₀ d₁ u₁ + Δ₀ d₂ u₂ := by
  intro eSum uSum hinv Δ₀
  have hpure_inv : ∀ (d : ℕ) (u : Module.End K (Fin d → K)),
      ∀ x ∈ purePSubmodule K p d, polyDegAct K u p x ∈ purePSubmodule K p d := fun d u x hx ↦ by
    obtain ⟨e, he, hmap⟩ := degPStrand0_equiv_polyDeg K p d u
    rw [← hmap] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨strandAct K u 0 y, hinv d u y hy, he y⟩
  have hΔ₀_poly : ∀ (d : ℕ) (u : Module.End K (Fin d → K)),
      Δ₀ d u =
        sdim p (polyDegAct K u p) -
        sdim p ((polyDegAct K u p).restrict (hpure_inv d u)) -
        sdim p (Submodule.mapQ (purePSubmodule K p d) (purePSubmodule K p d)
          (polyDegAct K u p) (hpure_inv d u)) := fun d u ↦ by
    obtain ⟨e, he, hmap⟩ := degPStrand0_equiv_polyDeg K p d u
    have h1 : sdim p (strandAct (p := p) K u 0) = sdim p (polyDegAct K u p) :=
      sdim_conj p _ _ e he
    have h2 : sdim p ((strandAct (p := p) K u 0).restrict (hinv d u)) =
        sdim p ((polyDegAct K u p).restrict (hpure_inv d u)) := by
      let eSub : LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos) ≃ₗ[K]
          purePSubmodule K p d :=
        (LinearEquiv.submoduleMap e _).trans (LinearEquiv.ofEq _ _ hmap)
      exact sdim_conj p _ _ eSub fun ⟨x, hx⟩ ↦ Subtype.ext (he x)
    have h3 : sdim p (Submodule.mapQ (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
          (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
          (strandAct (p := p) K u 0) (fun x hx ↦ hinv d u x hx)) =
        sdim p (Submodule.mapQ (purePSubmodule K p d) (purePSubmodule K p d)
          (polyDegAct K u p) (hpure_inv d u)) := by
      let eQ : (DegPStrand K p d 0 ⧸ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
          ≃ₗ[K] (PolyDeg K d p ⧸ purePSubmodule K p d) :=
        quotEquivOfMap K _ _ e hmap
      refine sdim_conj p _ _ eQ fun q ↦ ?_
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      change Submodule.Quotient.mk (e (strandAct K u 0 x)) =
        Submodule.Quotient.mk (polyDegAct K u p (e x))
      rw [he x]
    dsimp only [Δ₀]
    rw [h1, h2, h3]
  rw [hΔ₀_poly (d₁ + d₂) uSum, hΔ₀_poly d₁ u₁, hΔ₀_poly d₂ u₂]
  obtain ⟨e, he, hmap⟩ := polyDeg_directSum_split K p d₁ d₂ u₁ u₂
  let midAct : Module.End K
      (∀ i : Fin (p - 1), PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))) :=
    LinearMap.piMap fun i : Fin (p - 1) ↦
      TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))
  have hu1_p : IsUnipotent (polyDegAct K u₁ p) := isUnipotent_polyDegAct K p hu₁ p
  have hu2_p : IsUnipotent (polyDegAct K u₂ p) := isUnipotent_polyDegAct K p hu₂ p
  have hmid_unip : IsUnipotent midAct :=
    strandUnip_piMap K fun i ↦
      IsUnipotent.tensorMap (isUnipotent_polyDegAct K p hu₁ (i.1 + 1))
        (isUnipotent_polyDegAct K p hu₂ (p - (i.1 + 1)))
  have h1 : sdim p (polyDegAct K uSum p) =
      sdim p (polyDegAct K u₁ p) + sdim p (polyDegAct K u₂ p) + sdim p midAct := by
    have hprod12 : IsUnipotent (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p)) :=
      strandUnip_prodMap K hu1_p hu2_p
    rw [sdim_conj p _ _ e he, sdim_prodMap p hprod12 hmid_unip, sdim_prodMap p hu1_p hu2_p]
  have h2 : sdim p ((polyDegAct K uSum p).restrict (hpure_inv (d₁ + d₂) uSum)) =
      sdim p ((polyDegAct K u₁ p).restrict (hpure_inv d₁ u₁)) +
      sdim p ((polyDegAct K u₂ p).restrict (hpure_inv d₂ u₂)) := by
    let eSub := (LinearEquiv.submoduleMap e (purePSubmodule K p (d₁ + d₂))).trans
      (LinearEquiv.ofEq _ _ hmap)
    let eP : purePSubmodule K p (d₁ + d₂) ≃ₗ[K]
        (purePSubmodule K p d₁ × purePSubmodule K p d₂) :=
      { toFun := fun x ↦
          let y := eSub x
          (⟨y.1.1.1, (Submodule.mem_prod.mp (Submodule.mem_prod.mp y.2).1).1⟩,
           ⟨y.1.1.2, (Submodule.mem_prod.mp (Submodule.mem_prod.mp y.2).1).2⟩)
        map_add' := fun x y ↦ by ext <;> simp [map_add]
        map_smul' := fun r x ↦ by ext <;> simp [map_smul]
        invFun := fun pq ↦
          eSub.symm ⟨((pq.1.1, pq.2.1), 0),
            Submodule.mem_prod.mpr ⟨Submodule.mem_prod.mpr ⟨pq.1.2, pq.2.2⟩,
              (Submodule.mem_bot K).mpr rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          apply eSub.injective
          apply Subtype.ext
          change (eSub (eSub.symm ⟨(( (e x).1.1, (e x).1.2), 0), _⟩)).1 = (e x)
          rw [LinearEquiv.apply_symm_apply]
          have hbot : (e x).2 = 0 := by
            have hy : e x ∈ ((purePSubmodule K p d₁).prod (purePSubmodule K p d₂)).prod ⊥ := by
              rw [← hmap]; exact ⟨x, hx, rfl⟩
            exact (Submodule.mem_bot K).mp (Submodule.mem_prod.mp hy).2
          exact Prod.ext rfl hbot.symm
        right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
          ext <;> simp [eSub] }
    have heP : ∀ x, eP (((polyDegAct K uSum p).restrict (hpure_inv (d₁ + d₂) uSum)) x) =
        (LinearMap.prodMap ((polyDegAct K u₁ p).restrict (hpure_inv d₁ u₁))
          ((polyDegAct K u₂ p).restrict (hpure_inv d₂ u₂))) (eP x) := fun ⟨x, hx⟩ ↦ by
      apply Prod.ext
      · apply Subtype.ext; exact congrArg (fun z ↦ z.1.1) (he x)
      · apply Subtype.ext; exact congrArg (fun z ↦ z.1.2) (he x)
    rw [sdim_conj p _ _ eP heP,
      sdim_prodMap p (strandUnip_restrict K hu1_p (hpure_inv d₁ u₁))
        (strandUnip_restrict K hu2_p (hpure_inv d₂ u₂))]
  have h3 : sdim p (Submodule.mapQ (purePSubmodule K p (d₁ + d₂))
        (purePSubmodule K p (d₁ + d₂)) (polyDegAct K uSum p) (hpure_inv (d₁ + d₂) uSum)) =
      sdim p (Submodule.mapQ (purePSubmodule K p d₁) (purePSubmodule K p d₁)
        (polyDegAct K u₁ p) (hpure_inv d₁ u₁)) +
      sdim p (Submodule.mapQ (purePSubmodule K p d₂) (purePSubmodule K p d₂)
        (polyDegAct K u₂ p) (hpure_inv d₂ u₂)) +
      sdim p midAct := by
    let eQ1 := quotEquivOfMap K (purePSubmodule K p (d₁ + d₂))
      (((purePSubmodule K p d₁).prod (purePSubmodule K p d₂)).prod ⊥) e hmap
    let eQ2 := quotProdEquivProdQuot K
      ((purePSubmodule K p d₁).prod (purePSubmodule K p d₂))
      (⊥ : Submodule K (∀ i : Fin (p - 1),
        PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1))))
    let eQ3 := LinearEquiv.prodCongr
      (quotProdEquivProdQuot K (purePSubmodule K p d₁) (purePSubmodule K p d₂))
      (Submodule.quotEquivOfEqBot
        (⊥ : Submodule K (∀ i : Fin (p - 1),
          PolyDeg K d₁ (i.1 + 1) ⊗[K] PolyDeg K d₂ (p - (i.1 + 1)))) rfl)
    let eQ := eQ1.trans (eQ2.trans eQ3)
    have heQ : ∀ q, eQ (Submodule.mapQ (purePSubmodule K p (d₁ + d₂))
          (purePSubmodule K p (d₁ + d₂)) (polyDegAct K uSum p) (hpure_inv (d₁ + d₂) uSum) q) =
        (LinearMap.prodMap
          (LinearMap.prodMap
            (Submodule.mapQ (purePSubmodule K p d₁) (purePSubmodule K p d₁)
              (polyDegAct K u₁ p) (hpure_inv d₁ u₁))
            (Submodule.mapQ (purePSubmodule K p d₂) (purePSubmodule K p d₂)
              (polyDegAct K u₂ p) (hpure_inv d₂ u₂)))
          midAct) (eQ q) := fun q ↦ by
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      have hx := he x
      apply Prod.ext
      · apply Prod.ext
        · change Submodule.Quotient.mk (e (polyDegAct K uSum p x)).1.1 =
            Submodule.Quotient.mk (polyDegAct K u₁ p (e x).1.1)
          rw [hx]; rfl
        · change Submodule.Quotient.mk (e (polyDegAct K uSum p x)).1.2 =
            Submodule.Quotient.mk (polyDegAct K u₂ p (e x).1.2)
          rw [hx]; rfl
      · change (e (polyDegAct K uSum p x)).2 = midAct (e x).2
        rw [hx]; rfl
    have hq1_u := strandUnip_mapQ K hu1_p (hpure_inv d₁ u₁)
    have hq2_u := strandUnip_mapQ K hu2_p (hpure_inv d₂ u₂)
    rw [sdim_conj p _ _ eQ heQ,
      sdim_prodMap p (strandUnip_prodMap K hq1_u hq2_u) hmid_unip,
      sdim_prodMap p hq1_u hq2_u]
  rw [h1, h2, h3]
  ring

end DegreePStrandCartier

section HookCheckClaim1

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]

/-- Comultiplication `Δ : Λ^p A → Λ^(p - 1) A ⊗ A` (Chevalley `f` on weight `p`). -/
noncomputable def hookComul (p : ℕ) (hp : 1 ≤ p) :
    (⋀[K]^p A) →ₗ[K] ((⋀[K]^(p - 1) A) ⊗[K] A) :=
  (extContractTensor (LinearMap.id : A →ₗ[K] A) (p - 1)).comp
    (LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp).symm)).toLinearMap

/-- Multiplication `μ : Λ^(p - 1) A ⊗ A → Λ^p A` (Chevalley `e` on weight `p - 2`). -/
noncomputable def hookMul (p : ℕ) (hp : 1 ≤ p) :
    ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] (⋀[K]^p A) :=
  (LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))).toLinearMap.comp
    (TensorProduct.lift <|
      LinearMap.mk₂ K
        (fun ω a ↦ exteriorPower.wedge K A (p - 1) 1 ω (exteriorPower.ιMulti K 1 fun _ ↦ a))
        (fun ω₁ ω₂ a ↦ by simp [map_add])
        (fun c ω a ↦ by simp [map_smul])
        (fun ω a₁ a₂ ↦ by
          have h1 : (fun _ : Fin 1 ↦ a₁ + a₂) =
              Function.update (fun _ : Fin 1 ↦ a₁) 0 (a₁ + a₂) := by funext i; fin_cases i; rfl
          have h2 : (fun _ : Fin 1 ↦ a₁) = Function.update (fun _ : Fin 1 ↦ a₁) 0 a₁ := by
            funext i; fin_cases i; rfl
          have h3 : (fun _ : Fin 1 ↦ a₂) = Function.update (fun _ : Fin 1 ↦ a₁) 0 a₂ := by
            funext i; fin_cases i; rfl
          rw [h1, (exteriorPower.ιMulti K 1).map_update_add, ← h2, ← h3, map_add])
        (fun c ω a ↦ by
          have h1 : (fun _ : Fin 1 ↦ c • a) =
              Function.update (fun _ : Fin 1 ↦ a) 0 (c • a) := by funext i; fin_cases i; rfl
          have h2 : (fun _ : Fin 1 ↦ a) = Function.update (fun _ : Fin 1 ↦ a) 0 a := by
            funext i; fin_cases i; rfl
          rw [h1, (exteriorPower.ιMulti K 1).map_update_smul, ← h2, map_smul]))

omit [FiniteDimensional K A] in
/-- Helper: `hookMul` evaluated on a pure tensor `ιMulti (p - 1) u ⊗ₜ a`. -/
private lemma hookMul_tmul_ιMulti (p : ℕ) (hp : 1 ≤ p) (u : Fin (p - 1) → A) (a : A) :
    hookMul (K := K) (A := A) p hp (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a) =
      LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
        (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
        (exteriorPower.ιMulti K ((p - 1) + 1) (Fin.append u (fun _ ↦ a))) := by
  simp only [hookMul, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, exteriorPower.wedge_ιMulti]

omit [FiniteDimensional K A] in
/-- Helper: `hookComul` evaluated on `ofEq (ιMulti ((p - 1) + 1) w)`. -/
private lemma hookComul_ofEq_ιMulti (p : ℕ) (hp : 1 ≤ p) (w : Fin ((p - 1) + 1) → A) :
    hookComul (K := K) (A := A) p hp
      (LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
        (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
        (exteriorPower.ιMulti K ((p - 1) + 1) w)) =
      ∑ k : Fin ((p - 1) + 1), ((-1 : K) ^ k.1) •
        (exteriorPower.ιMulti K (p - 1) (w ∘ k.succAbove) ⊗ₜ[K] w k) := by
  have hinv : LinearEquiv.ofEq (⋀[K]^p A) (⋀[K]^((p - 1) + 1) A)
      (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp).symm)
      (LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
        (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
        (exteriorPower.ιMulti K ((p - 1) + 1) w)) = exteriorPower.ιMulti K ((p - 1) + 1) w := by
    have h := (LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
      (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))).symm_apply_apply
      (exteriorPower.ιMulti K ((p - 1) + 1) w)
    exact h
  simp only [hookComul, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hinv, extContractTensor_ιMulti]
  simp only [LinearMap.id_apply]

omit [FiniteDimensional K A] in
/-- In char `p`, `hookMul ∘ hookComul = 0` on `Λ^p A`. -/
lemma hookMul_comp_hookComul (p : ℕ) [CharP K p] (hp : 1 ≤ p) :
    (hookMul (K := K) (A := A) p hp).comp (hookComul p hp) = 0 := by
  let eEq := LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
  have heq : ((hookMul (K := K) (A := A) p hp).comp (hookComul p hp)).comp
      eEq.toLinearMap = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change hookMul p hp (hookComul p hp (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w))) = 0
    rw [hookComul_ofEq_ιMulti, map_sum]
    have hterm : ∀ k : Fin ((p - 1) + 1),
        hookMul p hp (((-1 : K) ^ k.1) •
          (exteriorPower.ιMulti K (p - 1) (w ∘ k.succAbove) ⊗ₜ[K] w k)) =
        ((-1 : K) ^ (p - 1)) • eEq (exteriorPower.ιMulti K ((p - 1) + 1) w) := fun k ↦ by
      rw [map_smul, hookMul_tmul_ιMulti]
      have hkm : k.1 + (p - 1 - k.1) < (p - 1) + 1 := by omega
      let σ : Equiv.Perm (Fin ((p - 1) + 1)) := finShiftCycle k.1 (p - 1 - k.1) hkm
      have hcomp : w ∘ σ = Fin.append (w ∘ k.succAbove) (fun _ ↦ w k) := by
        funext t
        have hkeq : k.1 + (p - 1 - k.1) = p - 1 := by omega
        refine Fin.addCases ?_ ?_ t
        · intro j
          have hσ := finShiftCycle_apply k.1 (p - 1 - k.1) hkm (Fin.castAdd 1 j)
          rw [hkeq] at hσ
          simp only [Fin.append_left, Function.comp_apply]
          have hj_lt : (Fin.castAdd 1 j).1 < p - 1 := j.2
          by_cases h1 : j.1 < k.1
          · have hst : σ (Fin.castAdd 1 j) = Fin.castAdd 1 j := Fin.ext (by
              change (σ (Fin.castAdd 1 j)).1 = j.1; simpa [h1] using hσ)
            have hjk : j.castSucc < k := h1
            rw [hst, Fin.succAbove_of_castSucc_lt _ _ hjk]; rfl
          · have hst : (σ (Fin.castAdd 1 j)).1 = j.1 + 1 := by
              simpa [h1, hj_lt] using hσ
            have hjk : k ≤ j.castSucc := Nat.le_of_not_lt h1
            rw [Fin.succAbove_of_le_castSucc _ _ hjk]
            exact congrArg w (Fin.ext hst)
        · intro j
          fin_cases j
          have hσ := finShiftCycle_apply k.1 (p - 1 - k.1) hkm (Fin.natAdd (p - 1) 0)
          rw [hkeq] at hσ
          simp only [Fin.append_right, Function.comp_apply]
          have hnot1 : ¬ p - 1 < k.1 := by omega
          have hst : σ (Fin.natAdd (p - 1) (0 : Fin 1)) = k := Fin.ext (by
            simpa [hnot1] using hσ)
          exact congrArg w hst
      have hperm := (exteriorPower.ιMulti K ((p - 1) + 1)).map_perm w σ
      rw [hcomp] at hperm
      have hι : exteriorPower.ιMulti K ((p - 1) + 1) (Fin.append (w ∘ k.succAbove) (fun _ ↦ w k)) =
          ((-1 : K) ^ (p - 1 - k.1)) • exteriorPower.ιMulti K ((p - 1) + 1) w := by
        rw [hperm, Units.smul_def, finShiftCycle_sign k.1 (p - 1 - k.1) hkm,
          ← Int.cast_smul_eq_zsmul K]
        simp
      rw [hι, map_smul, smul_smul, ← pow_add, Nat.add_sub_of_le (by omega : k.1 ≤ p - 1)]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K (p - 1 + 1)]
    have hpcast : ((p - 1 + 1 : ℕ) : K) = 0 := by
      rw [Nat.sub_add_cancel hp, CharP.cast_eq_zero K p]
    rw [hpcast, zero_smul]
  apply LinearMap.ext; intro z
  have h1 := LinearMap.congr_fun heq (eEq.symm z)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, eEq.apply_symm_apply,
    LinearMap.zero_apply] using h1

omit [FiniteDimensional K A] in
/-- `hookMul` is `x`-equivariant. -/
lemma hookMul_equivariant (p : ℕ) (hp : 1 ≤ p) (x : Module.End K A)
    (z : (⋀[K]^(p - 1) A) ⊗[K] A) :
    hookMul p hp (TensorProduct.map (extMap (p - 1) x) x z) = extMap p x (hookMul p hp z) := by
  have heq : (hookMul (K := K) (A := A) p hp).comp (TensorProduct.map (extMap (p - 1) x) x) =
      (extMap p x).comp (hookMul p hp) := by
    apply TensorProduct.ext'
    intro ω a
    let L₁ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p A) :=
      { toFun := fun η ↦ hookMul p hp (extMap (p - 1) x η ⊗ₜ[K] x a)
        map_add' := fun η₁ η₂ ↦ by rw [map_add, TensorProduct.add_tmul, map_add]
        map_smul' := fun c η ↦ by rw [map_smul, ← TensorProduct.smul_tmul', map_smul]; rfl }
    let L₂ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p A) :=
      { toFun := fun η ↦ extMap p x (hookMul p hp (η ⊗ₜ[K] a))
        map_add' := fun η₁ η₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun c η ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul]; rfl }
    have hL : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro u
      change hookMul p hp (extMap (p - 1) x (exteriorPower.ιMulti K (p - 1) u) ⊗ₜ[K] x a) =
        extMap p x (hookMul p hp (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a))
      rw [extMap, exteriorPower.map_apply_ιMulti, hookMul_tmul_ιMulti, hookMul_tmul_ιMulti,
        extMap_ofEq (Nat.sub_add_cancel hp), extMap, exteriorPower.map_apply_ιMulti]
      congr 2
      funext t
      refine Fin.addCases ?_ ?_ t <;> intro j <;> simp
    exact LinearMap.congr_fun hL ω
  exact LinearMap.congr_fun heq z

omit [FiniteDimensional K A] in
/-- `hookComul` is `x`-equivariant. -/
lemma hookComul_equivariant (p : ℕ) (hp : 1 ≤ p) (x : Module.End K A) (ω : ⋀[K]^p A) :
    TensorProduct.map (extMap (p - 1) x) x (hookComul p hp ω) = hookComul p hp (extMap p x ω) := by
  let eEq := LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
  have heq : ((TensorProduct.map (extMap (p - 1) x) x).comp (hookComul p hp)).comp
      eEq.toLinearMap = ((hookComul p hp).comp (extMap p x)).comp eEq.toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change TensorProduct.map (extMap (p - 1) x) x
        (hookComul p hp (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w))) =
      hookComul p hp (extMap p x (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w)))
    rw [hookComul_ofEq_ιMulti, extMap_ofEq (Nat.sub_add_cancel hp)]
    change TensorProduct.map (extMap (p - 1) x) x _ =
      hookComul p hp (eEq (exteriorPower.map ((p - 1) + 1) x
        (exteriorPower.ιMulti K ((p - 1) + 1) w)))
    rw [exteriorPower.map_apply_ιMulti, hookComul_ofEq_ιMulti, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, TensorProduct.map_tmul, extMap, exteriorPower.map_apply_ιMulti]
    rfl
  have h1 := LinearMap.congr_fun heq (eEq.symm ω)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, eEq.apply_symm_apply] using h1

omit [FiniteDimensional K A] in
/-- `y_T - 1` and `x_T` commute on `Λ^p (A ⊗ K²)`. -/
lemma commute_hook_D_xT (p : ℕ) (x : Module.End K A) :
    Commute (extMap p (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2)) - 1)
      (extMap p (TensorProduct.map x (1 : Module.End K (Fin 2 → K)))) := by
  have h1 : Commute (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2))
      (TensorProduct.map x (1 : Module.End K (Fin 2 → K))) := by
    rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a v; simp
  have h2 : Commute (extMap p (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2)))
      (extMap p (TensorProduct.map x (1 : Module.End K (Fin 2 → K)))) := by
    rw [Commute, SemiconjBy, extMap, extMap, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← exteriorPower.map_comp, ← exteriorPower.map_comp]
    exact congrArg (exteriorPower.map p) h1.eq
  exact h2.sub_left (Commute.one_left _)

omit [FiniteDimensional K A] in
/-- Helper: `hookMul` is surjective on `Λ^p A`. -/
private lemma hookMul_surjective (p : ℕ) (hp : 1 ≤ p) :
    Function.Surjective (hookMul (K := K) (A := A) p hp) := by
  let eEq := LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp))
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro y _
  have hmem : eEq.symm y ∈ (⊤ : Submodule K (⋀[K]^((p - 1) + 1) A)) := trivial
  rw [← exteriorPower.ιMulti_span K ((p - 1) + 1) A] at hmem
  have hmap : eEq (eEq.symm y) ∈ LinearMap.range (hookMul (K := K) (A := A) p hp) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨w, rfl⟩
      refine ⟨exteriorPower.ιMulti K (p - 1) (w ∘ Fin.castSucc) ⊗ₜ[K] w (Fin.last (p - 1)), ?_⟩
      rw [hookMul_tmul_ιMulti]
      congr 2
      funext t
      refine Fin.addCases ?_ ?_ t
      · intro j; simp [Fin.castSucc]
      · intro j; fin_cases j
        simp only [Fin.append_right]
        exact congrArg w (Fin.ext (by simp [Fin.last]))
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  simpa using hmap

/-- Helper: `extContractTensor id r : Λ^(r + 1) A → Λ^r A ⊗ A` is injective on every
finite-dimensional vector space `A`. -/
private lemma extContractTensor_id_injective (r : ℕ) :
    Function.Injective (extContractTensor (K := K) (LinearMap.id : A →ₗ[K] A) r) := by
  classical
  let n := finrank K A
  let b : Module.Basis (Fin n) K A := Module.finBasis K A
  let bR := b.exteriorPower r
  let bR1 := b.exteriorPower (r + 1)
  rw [injective_iff_map_eq_zero]
  intro ω hω
  apply bR1.repr.injective
  rw [map_zero]
  ext S
  let eS : Fin (r + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm S
  let lastEmb : Fin r ↪o Fin (r + 1) := Fin.succAboveOrderEmb (Fin.last r)
  let eS' : Fin r ↪o Fin n := lastEmb.trans eS
  let S' : Set.powersetCard (Fin n) r := Set.powersetCard.ofFinEmbEquiv eS'
  let ψ : ((⋀[K]^r A) ⊗[K] A) →ₗ[K] K :=
    TensorProduct.lift <| LinearMap.mk₂ K
      (fun η a ↦ bR.repr η S' * b.repr a (eS (Fin.last r)))
      (fun η₁ η₂ a ↦ by simp [map_add, add_mul])
      (fun c η a ↦ by simp [map_smul, mul_assoc])
      (fun η a₁ a₂ ↦ by simp [map_add, mul_add])
      (fun c η a ↦ by simp [map_smul]; ring)
  have hbasis : ∀ T : Set.powersetCard (Fin n) (r + 1),
      ψ (extContractTensor (LinearMap.id : A →ₗ[K] A) r (bR1 T)) =
        if T = S then (-1 : K) ^ r else 0 := fun T ↦ by
    let eT : Fin (r + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm T
    have hbT : bR1 T = exteriorPower.ιMulti K (r + 1) (b ∘ eT) := by
      simp [bR1, exteriorPower.basis_apply, exteriorPower.ιMulti_family, eT]
    rw [hbT, extContractTensor_ιMulti, map_sum]
    have hterm : ∀ k : Fin (r + 1),
        ψ (((-1 : K) ^ k.1) •
            (exteriorPower.ιMulti K r ((b ∘ eT) ∘ k.succAbove) ⊗ₜ[K] (b ∘ eT) k)) =
          if T = S ∧ k = Fin.last r then (-1 : K) ^ r else 0 := fun k ↦ by
      rw [map_smul]
      change ((-1 : K) ^ k.1) *
        (bR.repr (exteriorPower.ιMulti K r ((b ∘ eT) ∘ k.succAbove)) S' *
          b.repr (b (eT k)) (eS (Fin.last r))) = _
      let eTk : Fin r ↪o Fin n := (Fin.succAboveOrderEmb k).trans eT
      let Tk : Set.powersetCard (Fin n) r := Set.powersetCard.ofFinEmbEquiv eTk
      have hιTk : exteriorPower.ιMulti K r ((b ∘ eT) ∘ k.succAbove) = bR Tk := by
        simp only [bR, exteriorPower.basis_apply, exteriorPower.ιMulti_family, Tk, eTk,
          Equiv.symm_apply_apply]
        rfl
      rw [hιTk, bR.repr_self, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hcond : T = S ∧ k = Fin.last r
      · rcases hcond with ⟨rfl, rfl⟩
        have hTk : Tk = S' := rfl
        have heq_e : eT = eS := rfl
        simp [hTk, heq_e, Fin.val_last]
      · simp only [hcond, ↓reduceIte]
        by_cases h1 : Tk = S'
        · by_cases h2 : eT k = eS (Fin.last r)
          · exfalso
            apply hcond
            have heTk : eTk = eS' := Set.powersetCard.ofFinEmbEquiv.injective h1
            have hT_eq_S : T.1 = S.1 := by
              have hmem_emb : ∀ (X : Set.powersetCard (Fin n) (r + 1)) (x : Fin n),
                  x ∈ X.1 ↔ ∃ j : Fin (r + 1), Set.powersetCard.ofFinEmbEquiv.symm X j = x := by
                intro X x
                have hX := Set.powersetCard.ofFinEmbEquiv.apply_symm_apply X
                have hX1 : X.1 = (Set.powersetCard.ofFinEmbEquiv
                    (Set.powersetCard.ofFinEmbEquiv.symm X)).1 := congrArg Subtype.val hX.symm
                rw [hX1]
                simp [Set.powersetCard.ofFinEmbEquiv]
              ext x
              rw [hmem_emb T x, hmem_emb S x]
              change (∃ j, eT j = x) ↔ (∃ j, eS j = x)
              constructor
              · rintro ⟨j, rfl⟩
                by_cases hjk : j = k
                · subst hjk; exact ⟨Fin.last r, h2.symm⟩
                · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjk
                  have hval : eTk i = eS' i := congrFun (congrArg DFunLike.coe heTk) i
                  refine ⟨lastEmb i, ?_⟩
                  simpa [eTk, eS', hi] using hval.symm
              · rintro ⟨j, rfl⟩
                by_cases hjl : j = Fin.last r
                · subst hjl; exact ⟨k, h2⟩
                · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjl
                  have hval : eTk i = eS' i := congrFun (congrArg DFunLike.coe heTk) i
                  refine ⟨k.succAbove i, ?_⟩
                  rw [← hi]
                  exact hval
            have hTS : T = S := Subtype.ext hT_eq_S
            subst hTS
            have hk : k = Fin.last r := eT.injective h2
            exact ⟨rfl, hk⟩
          · simp [h1, h2]
        · simp [h1]
    simp only [LinearMap.id_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    by_cases hTS : T = S
    · subst hTS
      rw [Finset.sum_eq_single (Fin.last r)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hTS]
  have h0 : ψ (extContractTensor (LinearMap.id : A →ₗ[K] A) r ω) = 0 := by
    rw [hω, map_zero]
  have hexp : ω = ∑ T : Set.powersetCard (Fin n) (r + 1), (bR1.repr ω T) • bR1 T :=
    (bR1.sum_repr ω).symm
  rw [hexp, map_sum, map_sum] at h0
  have hsum : ∑ T : Set.powersetCard (Fin n) (r + 1),
      ψ (extContractTensor (LinearMap.id : A →ₗ[K] A) r ((bR1.repr ω T) • bR1 T)) =
      bR1.repr ω S * (-1 : K) ^ r := by
    rw [Finset.sum_eq_single S]
    · rw [map_smul, map_smul, hbasis S]
      simp only [↓reduceIte, smul_eq_mul]
    · intro T _ hTS
      rw [map_smul, map_smul, hbasis T]
      simp only [hTS, ↓reduceIte, smul_zero]
    · intro h; exact (h (Finset.mem_univ S)).elim
  rw [hsum] at h0
  have hne : (-1 : K) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)
  exact (mul_eq_zero.mp h0).resolve_right hne

/-- Helper: `hookComul` is injective on `Λ^p A`. -/
private lemma hookComul_injective (p : ℕ) (hp : 1 ≤ p) :
    Function.Injective (hookComul (K := K) (A := A) p hp) := by
  have h1 := extContractTensor_id_injective (K := K) (A := A) (p - 1)
  have h2 := (LinearEquiv.ofEq (⋀[K]^p A) (⋀[K]^((p - 1) + 1) A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp).symm)).injective
  exact h1.comp h2

/-- Helper: primary decomposition for pairwise coprime polynomials annihilating an endomorphism. -/
private lemma primary_decomp_of_pairwise_coprime {V ι : Type*} [AddCommGroup V] [Module K V]
    [Fintype ι] (C : Module.End K V) (P : ι → Polynomial K)
    (hcop : Pairwise fun i j ↦ IsCoprime (P i) (P j))
    (hann : Polynomial.aeval C (∏ i : ι, P i) = 0) :
    ∃ e : (∀ i : ι, LinearMap.ker (Polynomial.aeval C (P i))) ≃ₗ[K] V,
      (∀ v, e v = ∑ i : ι, (v i).1) ∧
      ∀ (T : Module.End K V), Commute T C →
        ∃ (hinv : ∀ i : ι, ∀ x ∈ LinearMap.ker (Polynomial.aeval C (P i)),
            T x ∈ LinearMap.ker (Polynomial.aeval C (P i))),
          ∀ v, e (LinearMap.piMap (fun i ↦ T.restrict (hinv i)) v) = T (e v) := by
  classical
  let Vsub (i : ι) : Submodule K V := LinearMap.ker (Polynomial.aeval C (P i))
  have hspan : ∀ S : Finset ι,
      LinearMap.ker (Polynomial.aeval C (∏ i ∈ S, P i)) ≤ ⨆ i ∈ S, Vsub i := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      intro v hv
      simp only [Finset.prod_empty, map_one, LinearMap.mem_ker, Module.End.one_apply] at hv
      subst hv; exact zero_mem _
    | insert a S ha ih =>
      have hcopS : IsCoprime (P a) (∏ i ∈ S, P i) :=
        IsCoprime.prod_right fun i hi ↦ hcop (fun heq ↦ ha (heq ▸ hi))
      obtain ⟨u, w, huw⟩ := hcopS
      intro v hv
      rw [Finset.prod_insert ha, map_mul] at hv
      have hv_split : v = Polynomial.aeval C (w * ∏ i ∈ S, P i) v +
          Polynomial.aeval C (u * P a) v := by
        have h1 := LinearMap.congr_fun (congrArg (Polynomial.aeval C) huw) v
        simp only [map_add, map_one, LinearMap.add_apply, Module.End.one_apply] at h1
        calc v = Polynomial.aeval C (u * P a) v + Polynomial.aeval C (w * ∏ i ∈ S, P i) v :=
              h1.symm
          _ = Polynomial.aeval C (w * ∏ i ∈ S, P i) v + Polynomial.aeval C (u * P a) v :=
              add_comm _ _
      have h1 : Polynomial.aeval C (w * ∏ i ∈ S, P i) v ∈ Vsub a := by
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul]
        have hmul : P a * (w * ∏ i ∈ S, P i) = w * (P a * ∏ i ∈ S, P i) := by ring
        rw [hmul, map_mul, map_mul, Module.End.mul_apply]
        have hv' : (Polynomial.aeval C (P a) * Polynomial.aeval C (∏ i ∈ S, P i)) v = 0 := hv
        rw [hv', map_zero]
      have h2 : Polynomial.aeval C (u * P a) v ∈ ⨆ i ∈ S, Vsub i := by
        apply ih
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul]
        have hmul : (∏ i ∈ S, P i) * (u * P a) = u * (P a * ∏ i ∈ S, P i) := by ring
        rw [hmul, map_mul, map_mul, Module.End.mul_apply]
        have hv' : (Polynomial.aeval C (P a) * Polynomial.aeval C (∏ i ∈ S, P i)) v = 0 := hv
        rw [hv', map_zero]
      rw [hv_split]
      refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem a
        (Submodule.mem_iSup_of_mem (Finset.mem_insert_self a S) h1)) ?_
      have hle : (⨆ i ∈ S, Vsub i) ≤ ⨆ i ∈ insert a S, Vsub i :=
        iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Finset.mem_insert_of_mem hi) le_rfl
      exact hle h2
  have htop : ⨆ i : ι, Vsub i = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hmem : v ∈ LinearMap.ker (Polynomial.aeval C (∏ i : ι, P i)) := by
      rw [LinearMap.mem_ker, hann, LinearMap.zero_apply]
    have h := hspan Finset.univ hmem
    simpa using h
  have hproj : ∀ i : ι, ∃ π : Module.End K V,
      (∀ v, π v ∈ Vsub i) ∧ (∀ x ∈ Vsub i, π x = x) ∧ (∀ j, j ≠ i → ∀ x ∈ Vsub j, π x = 0) := by
    intro i
    have hcop_i : IsCoprime (P i) (∏ j ∈ Finset.univ.erase i, P j) :=
      IsCoprime.prod_right fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm
    obtain ⟨u, w, huw⟩ := hcop_i
    refine ⟨Polynomial.aeval C (w * ∏ j ∈ Finset.univ.erase i, P j), ?_, ?_, ?_⟩
    · intro v
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul]
      have hmul : P i * (w * ∏ j ∈ Finset.univ.erase i, P j) = w * ∏ j : ι, P j := by
        rw [← Finset.mul_prod_erase Finset.univ P (Finset.mem_univ i)]; ring
      rw [hmul, map_mul, hann, mul_zero, LinearMap.zero_apply]
    · intro x hx
      have h1 := LinearMap.congr_fun (congrArg (Polynomial.aeval C) huw) x
      simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.one_apply] at h1
      rw [LinearMap.mem_ker.mp hx, map_zero, zero_add] at h1
      simpa [map_mul] using h1
    · intro j hji x hx
      have hprod : ∏ k ∈ Finset.univ.erase i, P k =
          P j * ∏ k ∈ (Finset.univ.erase i).erase j, P k :=
        (Finset.mul_prod_erase _ P (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).symm
      rw [hprod]
      have hmul : w * (P j * ∏ k ∈ (Finset.univ.erase i).erase j, P k) =
          (w * ∏ k ∈ (Finset.univ.erase i).erase j, P k) * P j := by ring
      rw [hmul, map_mul, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
  let toF : (∀ i : ι, Vsub i) →ₗ[K] V :=
    { toFun := fun v ↦ ∑ i : ι, (v i).1
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.smul_sum] }
  have hbij : Function.Bijective toF := by
    constructor
    · intro u v huv
      funext i
      obtain ⟨π, _, hπ_i, hπ_ne⟩ := hproj i
      have h1 : π (toF u) = (u i).1 := by
        change π (∑ j : ι, (u j).1) = (u i).1
        rw [map_sum, Finset.sum_eq_single i]
        · exact hπ_i _ (u i).2
        · intro j _ hji; exact hπ_ne j hji _ (u j).2
        · intro h; exact (h (Finset.mem_univ i)).elim
      have h2 : π (toF v) = (v i).1 := by
        change π (∑ j : ι, (v j).1) = (v i).1
        rw [map_sum, Finset.sum_eq_single i]
        · exact hπ_i _ (v i).2
        · intro j _ hji; exact hπ_ne j hji _ (v j).2
        · intro h; exact (h (Finset.mem_univ i)).elim
      exact Subtype.ext (by rw [← h1, huv, h2])
    · intro x
      have hrng : LinearMap.range toF = ⊤ := by
        rw [eq_top_iff, ← htop]
        refine iSup_le fun i z hz ↦ ⟨Pi.single (M := fun j ↦ Vsub j) i ⟨z, hz⟩, ?_⟩
        change ∑ j : ι, (Pi.single (M := fun j ↦ Vsub j) i (⟨z, hz⟩ : Vsub i) j).1 = z
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hx : x ∈ LinearMap.range toF := by rw [hrng]; trivial
      exact hx
  let e := LinearEquiv.ofBijective toF hbij
  refine ⟨e, fun _ ↦ rfl, fun T hTC ↦ ?_⟩
  have hcomm_p : ∀ q : Polynomial K, Commute T (Polynomial.aeval C q) := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_right ih₂
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have hpow : Commute T (C ^ n) := hTC.pow_right n
      rw [Commute, SemiconjBy] at hpow ⊢
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, hpow]
  have hinv : ∀ i : ι, ∀ x ∈ Vsub i, T x ∈ Vsub i := fun i x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢
    have hc := LinearMap.congr_fun (hcomm_p (P i)).eq.symm x
    change Polynomial.aeval C (P i) (T x) = T (Polynomial.aeval C (P i) x) at hc
    rw [hc, hx, map_zero]
  refine ⟨hinv, fun v ↦ ?_⟩
  change ∑ i : ι, T (v i).1 = T (∑ i : ι, (v i).1)
  rw [map_sum]

/-- Helper: `(A ⊗ (Fin 2 → K)) ≃ₗ[K] (A × A)` sending `a ⊗ v ↦ (v 0 • a, v 1 • a)`. -/
private noncomputable def tensorFinTwoEquiv (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    (A ⊗[K] (Fin 2 → K)) ≃ₗ[K] (A × A) :=
  let toF : (A ⊗[K] (Fin 2 → K)) →ₗ[K] (A × A) :=
    TensorProduct.lift
      (LinearMap.mk₂ K (fun a (v : Fin 2 → K) ↦ (v 0 • a, v 1 • a))
        (fun a₁ a₂ v ↦ Prod.ext (smul_add _ _ _) (smul_add _ _ _))
        (fun c a v ↦ Prod.ext (smul_comm _ _ _) (smul_comm _ _ _))
        (fun a v₁ v₂ ↦ Prod.ext (add_smul _ _ _) (add_smul _ _ _))
        (fun c a v ↦ Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)))
  let invF : (A × A) →ₗ[K] (A ⊗[K] (Fin 2 → K)) :=
    LinearMap.coprod
      (TensorProduct.mk K A (Fin 2 → K) |>.flip (Pi.single 0 1))
      (TensorProduct.mk K A (Fin 2 → K) |>.flip (Pi.single 1 1))
  LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun ⟨a, b⟩ ↦ by
      simp [toF, invF])
    (TensorProduct.ext' fun a v ↦ by
      have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : K) + v 1 • Pi.single (1 : Fin 2) (1 : K) := by
        funext i; fin_cases i <;> simp
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.coprod_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
      conv_rhs => rw [hv]
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul'])

/-- Raising `sl₂` operator on `A × A`: `(a, b) ↦ (b, 0)`. -/
private noncomputable def hookE (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    Module.End K (A × A) :=
  (LinearMap.inl K A A).comp (LinearMap.snd K A A)

/-- Lowering `sl₂` operator on `A × A`: `(a, b) ↦ (0, a)`. -/
private noncomputable def hookF (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    Module.End K (A × A) :=
  (LinearMap.inr K A A).comp (LinearMap.fst K A A)

/-- Cartan `sl₂` operator on `A × A`: `(a, b) ↦ (a, -b)`. -/
private noncomputable def hookH (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    Module.End K (A × A) :=
  LinearMap.prodMap 1 (-1)

omit [FiniteDimensional K A] in
private lemma tensorFinTwoEquiv_tmul (a : A) (v : Fin 2 → K) :
    tensorFinTwoEquiv K A (a ⊗ₜ[K] v) = (v 0 • a, v 1 • a) := rfl

omit [FiniteDimensional K A] in
private lemma tensorFinTwoEquiv_intertwine_x (x : Module.End K A) :
    (tensorFinTwoEquiv K A).toLinearMap.comp
        (TensorProduct.map x (1 : Module.End K (Fin 2 → K))) =
      (LinearMap.prodMap x x).comp (tensorFinTwoEquiv K A).toLinearMap := by
  apply TensorProduct.ext'; intro a v
  simp [tensorFinTwoEquiv_tmul]

omit [FiniteDimensional K A] in
private lemma tensorFinTwoEquiv_intertwine_y :
    (tensorFinTwoEquiv K A).toLinearMap.comp
        (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2)) =
      (1 + hookE K A).comp (tensorFinTwoEquiv K A).toLinearMap := by
  apply TensorProduct.ext'; intro a v
  change (jordanBlock K 2 v 0 • a, jordanBlock K 2 v 1 • a) =
    (v 0 • a, v 1 • a) + (v 1 • a, 0)
  have h0 : jordanBlock K 2 v 0 = v 0 + v 1 := by
    simp [jordanBlock, shift]
  have h1 : jordanBlock K 2 v 1 = v 1 := by
    simp [jordanBlock, shift]
  rw [h0, h1, add_smul]
  exact Prod.ext rfl (add_zero _).symm

private lemma isUnipotent_prodMap_self {V : Type*} [AddCommGroup V] [Module K V]
    {f : Module.End K V} (hf : IsUnipotent f) :
    IsUnipotent (LinearMap.prodMap f f) := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, ?_⟩
  have hpow : ∀ k, (LinearMap.prodMap f f - 1) ^ k =
      LinearMap.prodMap ((f - 1) ^ k) ((f - 1) ^ k) := fun k ↦ by
    induction k with
    | zero => apply LinearMap.ext; rintro ⟨a, b⟩; rfl
    | succ k ihk =>
      rw [pow_succ', ihk]
      apply LinearMap.ext; rintro ⟨a, b⟩
      exact Prod.ext
        (by simp [pow_succ', Module.End.mul_apply])
        (by simp [pow_succ', Module.End.mul_apply])
  rw [hpow m, hm]
  apply LinearMap.ext; rintro ⟨a, b⟩; rfl

private lemma isUnipotent_restrict {V : Type*} [AddCommGroup V] [Module K V]
    {f : Module.End K V} (hf : IsUnipotent f) {S : Submodule K V}
    (hinv : ∀ v ∈ S, f v ∈ S) : IsUnipotent (f.restrict hinv) := by
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, ?_⟩
  let g : Module.End K S := f.restrict hinv
  have hpow : ∀ (k : ℕ) (w : S), (((g - 1) ^ k) w).1 = ((f - 1) ^ k) w.1 := fun k ↦ by
    induction k with
    | zero => intro w; rfl
    | succ k ihk =>
      intro w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change (f - 1) (((g - 1) ^ k) w).1 = (f - 1) (((f - 1) ^ k) w.1)
      rw [ihk w]
  apply LinearMap.ext; intro w; apply Subtype.ext
  rw [hpow m w, hm]; rfl

/-- Casimir operator `4 f e + h(h + 2)` on `Λ^p (A × A)`. -/
private noncomputable def hookCasimir (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : Module.End K (⋀[K]^p (A × A)) :=
  (4 : K) • (derivationExt p (hookF K A) * derivationExt p (hookE K A)) +
    derivationExt p (hookH K A) * (derivationExt p (hookH K A) + (2 : K) • 1)

/-- Nonzero Casimir eigenvalues `4 k (k - 1)` for `2 ≤ k ≤ (p - 1) / 2`. -/
private def hookCasEig (K : Type*) [Field K] (k : ℕ) : K :=
  (4 * k * (k - 1) : ℕ)

/-- Index type for the Casimir primary decomposition of `Λ^p (A × A)`: `none` is the top block
`ker(C^2)` and `some k` is the eigenspace `ker(C - c(k))`. -/
private abbrev HookIdx (p : ℕ) := Option {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}

/-- Primary-decomposition polynomials `X^2` (for `none`) and `X - c(k)` (for `some k`). -/
private noncomputable def hookCasPoly (K : Type*) [Field K] (p : ℕ) : HookIdx p → Polynomial K
  | none => Polynomial.X ^ 2
  | some k => Polynomial.X - Polynomial.C (hookCasEig K k.1)

/-- Helper: `(ccExpectedPoly p x 2).coeff p = -sdim p (extMap p (prodMap x x))`. -/
private lemma ccExpectedPoly_two_coeff_eq_neg_sdim (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {x : Module.End K A} (hx : IsUnipotent x) :
    (ccExpectedPoly p x 2).coeff p = -sdim p (extMap p (LinearMap.prodMap x x)) := by
  have hp_ne2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  rw [coeff_ccExpectedPoly]
  have hpow : (-1 : ZMod p) ^ ((2 - 1) * p) = -1 := by
    simp only [Nat.reduceSub, one_mul]
    exact hp_odd.neg_one_pow
  rw [hpow, neg_one_mul]
  congr 1
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ i : Fin (p + 1),
      (sdimLambdaPoly p x).coeff i.1 * (sdimLambdaPoly p x).coeff (p - i.1) =
        sdim p (TensorProduct.map (extMap i.1 x) (extMap (p - i.1) x)) := fun i ↦ by
    rw [coeff_sdimLambdaPoly, coeff_sdimLambdaPoly,
      sdim_tensorMap p hp_ne2 (isUnipotent_extMap p hx i.1) (isUnipotent_extMap p hx (p - i.1))]
  have hunip : ∀ i : Fin (p + 1),
      IsUnipotent (TensorProduct.map (extMap i.1 x) (extMap (p - i.1) x)) := fun i ↦
    isUnipotent_tensorMap p (isUnipotent_extMap p hx i.1) (isUnipotent_extMap p hx (p - i.1))
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← sdim_piMap p _ hunip]
  exact OddPBarrier.sdim_conj p _ _ (extProdEquiv K A A p) (fun v ↦ extProdEquiv_naturality x x p v)

/-- Weight subspace `W_i = im(extProdSummand K A A p i)` of `Λ^p (A × A)`. -/
private noncomputable def hookW (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) (i : Fin (p + 1)) : Submodule K (⋀[K]^p (A × A)) :=
  LinearMap.range (extProdSummand K A A p i)

/-- Weight projection onto `W_i` inside `Λ^p (A × A)`. -/
private noncomputable def hookProj (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (p : ℕ) (i : Fin (p + 1)) : Module.End K (⋀[K]^p (A × A)) :=
  (extProdSummand K A A p i).comp ((LinearMap.proj i).comp (extProdEquiv K A A p).symm.toLinearMap)

private lemma hookProj_summand (p : ℕ) (i j : Fin (p + 1))
    (z : (⋀[K]^j.1 A) ⊗[K] (⋀[K]^(p - j.1) A)) :
    hookProj K A p i (extProdSummand K A A p j z) =
      if i = j then extProdSummand K A A p j z else 0 := by
  classical
  let s : ∀ k : Fin (p + 1), (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A) :=
    Pi.single (M := fun k : Fin (p + 1) ↦ (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A)) j z
  have hsingle : extProdEquiv K A A p s = extProdSummand K A A p j z := by
    simp only [extProdEquiv, LinearEquiv.ofBijective_apply, extProdTo, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single j]
    · simp [s]
    · intro k _ hkj; simp [s, Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hsymm : (extProdEquiv K A A p).symm (extProdSummand K A A p j z) = s := by
    rw [← hsingle, LinearEquiv.symm_apply_apply]
  change extProdSummand K A A p i ((extProdEquiv K A A p).symm (extProdSummand K A A p j z) i) = _
  rw [hsymm]
  by_cases hij : i = j
  · subst hij; simp [s]
  · simp [s, hij]

private lemma hookProj_sum_eq_one (p : ℕ) :
    ∑ i : Fin (p + 1), hookProj K A p i = 1 := by
  apply LinearMap.ext; intro v
  simp only [LinearMap.coe_sum, Finset.sum_apply, Module.End.one_apply, hookProj,
    LinearMap.comp_apply, LinearMap.proj_apply]
  have h := (extProdEquiv K A A p).apply_symm_apply v
  simp only [extProdEquiv, LinearEquiv.ofBijective_apply, extProdTo, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply] at h
  exact h

private lemma hookProj_mem_W (p : ℕ) (i : Fin (p + 1)) (v : ⋀[K]^p (A × A)) :
    hookProj K A p i v ∈ hookW K A p i :=
  ⟨(extProdEquiv K A A p).symm v i, rfl⟩

private lemma hookProj_eq_self_of_mem_W (p : ℕ) (i : Fin (p + 1)) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) : hookProj K A p i v = v := by
  rcases hv with ⟨z, rfl⟩
  rw [hookProj_summand]; simp

private lemma hookProj_eq_zero_of_mem_W_ne (p : ℕ) {i j : Fin (p + 1)} (hij : i ≠ j)
    {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p j) : hookProj K A p i v = 0 := by
  rcases hv with ⟨z, rfl⟩
  rw [hookProj_summand]; simp [hij]

private lemma hookProj_commute_of_preserves_W (p : ℕ) {T : Module.End K (⋀[K]^p (A × A))}
    (hT : ∀ i : Fin (p + 1), ∀ v ∈ hookW K A p i, T v ∈ hookW K A p i) (i : Fin (p + 1)) :
    Commute T (hookProj K A p i) := by
  rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
  have hv : v = ∑ j : Fin (p + 1), hookProj K A p j v := by
    have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v
    simpa [LinearMap.coe_sum, Finset.sum_apply] using this.symm
  change T (hookProj K A p i v) = hookProj K A p i (T v)
  conv_rhs => rw [hv, map_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · exact (hookProj_eq_self_of_mem_W p i (hT i _ (hookProj_mem_W p i v))).symm
  · intro j _ hji
    exact hookProj_eq_zero_of_mem_W_ne p (Ne.symm hji) (hT j _ (hookProj_mem_W p j v))
  · intro h; exact (h (Finset.mem_univ i)).elim

omit [FiniteDimensional K A] in
private lemma hook_sl2_base :
    hookE K A * hookF K A - hookF K A * hookE K A = hookH K A ∧
    hookH K A * hookE K A - hookE K A * hookH K A = (2 : K) • hookE K A ∧
    hookH K A * hookF K A - hookF K A * hookH K A = (-2 : K) • hookF K A ∧
    hookE K A ^ 2 = 0 ∧
    hookF K A ^ 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (by simp [hookE, hookF, hookH]) (by simp [hookE, hookF, hookH])
  · apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (by simp [hookE, hookH, two_smul]) (by simp [hookE, hookH])
  · apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (by simp [hookF, hookH])
      (by simp [hookF, hookH, neg_smul, two_smul, sub_eq_add_neg])
  · apply LinearMap.ext; rintro ⟨a, b⟩
    simp [sq, hookE]
  · apply LinearMap.ext; rintro ⟨a, b⟩
    simp [sq, hookF]

omit [FiniteDimensional K A] in
private lemma hook_sl2_ext (p : ℕ) :
    let e := derivationExt p (hookE K A)
    let f := derivationExt p (hookF K A)
    let h := derivationExt p (hookH K A)
    let C := hookCasimir K A p
    e * f - f * e = h ∧
    h * e - e * h = (2 : K) • e ∧
    h * f - f * h = (-2 : K) • f ∧
    C = (4 : K) • (e * f) + h * (h - (2 : K) • 1) ∧
    Commute C e ∧ Commute C f ∧ Commute C h := by
  obtain ⟨hEF, hHE, hHF, _, _⟩ := hook_sl2_base (K := K) (A := A)
  let e := derivationExt p (hookE K A)
  let f := derivationExt p (hookF K A)
  let h := derivationExt p (hookH K A)
  let C := hookCasimir K A p
  have hef : e * f - f * e = h := by rw [derivationExt_bracket, hEF]
  have hhe : h * e - e * h = (2 : K) • e := by rw [derivationExt_bracket, hHE, derivationExt_smul]
  have hhf : h * f - f * h = (-2 : K) • f := by rw [derivationExt_bracket, hHF, derivationExt_smul]
  have hef_eq : e * f = f * e + h := eq_add_of_sub_eq' hef
  have hhe_eq : h * e = e * h + (2 : K) • e := eq_add_of_sub_eq' hhe
  have hhf_eq : h * f = f * h + (-2 : K) • f := eq_add_of_sub_eq' hhf
  have hC_alt : C = (4 : K) • (e * f) + h * (h - (2 : K) • 1) := by
    change (4 : K) • (f * e) + h * (h + (2 : K) • 1) = (4 : K) • (e * f) + h * (h - (2 : K) • 1)
    rw [hef_eq, smul_add, mul_add, mul_sub, mul_smul_comm, mul_one]
    have h4 : (4 : K) • h = (2 : K) • h + (2 : K) • h := by
      rw [← add_smul]; norm_num
    rw [h4]; abel
  have hCe : Commute C e := by
    rw [Commute, SemiconjBy]
    have h1 : C * e = (4 : K) • (e * f * e) + h * (h - (2 : K) • 1) * e := by
      rw [hC_alt, add_mul, smul_mul_assoc]
    have h2 : e * C = (4 : K) • (e * f * e) + e * (h * (h + (2 : K) • 1)) := by
      change e * ((4 : K) • (f * e) + h * (h + (2 : K) • 1)) = _
      rw [mul_add, mul_smul_comm, mul_assoc]
    rw [h1, h2]
    congr 1
    calc h * (h - (2 : K) • 1) * e = h * (h * e - (2 : K) • e) := by
            rw [mul_assoc, sub_mul, smul_mul_assoc, one_mul]
      _ = h * (e * h) := by rw [hhe_eq, add_sub_cancel_right]
      _ = (h * e) * h := (mul_assoc _ _ _).symm
      _ = (e * h + (2 : K) • e) * h := by rw [hhe_eq]
      _ = e * (h * (h + (2 : K) • 1)) := by
            rw [add_mul, smul_mul_assoc, mul_add, mul_add, mul_smul_comm, mul_one, mul_assoc,
              mul_smul_comm]
  have hCf : Commute C f := by
    rw [Commute, SemiconjBy]
    have h1 : C * f = (4 : K) • (f * e * f) + h * (h + (2 : K) • 1) * f := by
      change ((4 : K) • (f * e) + h * (h + (2 : K) • 1)) * f = _
      rw [add_mul, smul_mul_assoc]
    have h2 : f * C = (4 : K) • (f * e * f) + f * (h * (h - (2 : K) • 1)) := by
      rw [hC_alt, mul_add, mul_smul_comm, mul_assoc]
    rw [h1, h2]
    congr 1
    calc h * (h + (2 : K) • 1) * f = h * (h * f + (2 : K) • f) := by
            rw [mul_assoc, add_mul, smul_mul_assoc, one_mul]
      _ = h * (f * h) := by rw [hhf_eq, add_assoc, neg_smul, neg_add_cancel, add_zero]
      _ = (h * f) * h := (mul_assoc _ _ _).symm
      _ = (f * h + (-2 : K) • f) * h := by rw [hhf_eq]
      _ = f * (h * (h - (2 : K) • 1)) := by
            rw [add_mul, neg_smul, neg_mul, smul_mul_assoc, mul_sub, mul_sub, mul_smul_comm,
              mul_one, mul_assoc, mul_smul_comm, sub_eq_add_neg]
  have hCh : Commute C h := by
    rw [Commute, SemiconjBy]
    have h1 : h * (f * e) = (f * e) * h := by
      calc h * (f * e) = (h * f) * e := (mul_assoc _ _ _).symm
        _ = (f * h + (-2 : K) • f) * e := by rw [hhf_eq]
        _ = f * (h * e) + (-2 : K) • (f * e) := by rw [add_mul, mul_assoc, smul_mul_assoc]
        _ = f * (e * h + (2 : K) • e) + (-2 : K) • (f * e) := by rw [hhe_eq]
        _ = (f * e) * h + (2 : K) • (f * e) + (-2 : K) • (f * e) := by
              rw [mul_add, mul_assoc, mul_smul_comm]
        _ = (f * e) * h := by rw [add_assoc, neg_smul, add_neg_cancel, add_zero]
    have h2 : (h * h + (2 : K) • (h * 1)) * h = h * (h * h + (2 : K) • (h * 1)) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
    change ((4 : K) • (f * e) + h * (h + (2 : K) • 1)) * h =
      h * ((4 : K) • (f * e) + h * (h + (2 : K) • 1))
    rw [mul_add h h, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← h1, h2]
  exact ⟨hef, hhe, hhf, hC_alt, hCe, hCf, hCh⟩

/-- Helper: cardinality of `{t : Fin p | t.1 < k}` is `k` when `k ≤ p`. -/
private lemma card_filter_fin_lt (p k : ℕ) (hk : k ≤ p) :
    (Finset.univ.filter (fun t : Fin p ↦ t.1 < k)).card = k := by
  let emb : Fin k ↪ Fin p :=
    ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hk⟩,
      fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)⟩
  have hbij : Finset.univ.filter (fun t : Fin p ↦ t.1 < k) = Finset.univ.map emb := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

omit [FiniteDimensional K A] in
private lemma hookH_on_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    derivationExt p (hookH K A) v = ((2 * i.1 : ℕ) : K) • v := by
  rcases hv with ⟨z, rfl⟩
  have hL : (derivationExt p (hookH K A)).comp (extProdSummand K A A p i) =
      ((2 * i.1 : ℕ) : K) • extProdSummand K A A p i := by
    apply TensorProduct.ext'; intro a b
    let M₁ : (⋀[K]^i.1 A) →ₗ[K] (⋀[K]^(p - i.1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      LinearMap.mk₂ K (fun x y ↦ derivationExt p (hookH K A) (extProdSummand K A A p i (x ⊗ₜ y)))
        (fun x₁ x₂ y ↦ by rw [TensorProduct.add_tmul, map_add, map_add])
        (fun c x y ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul])
        (fun x y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add])
        (fun c x y ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul])
    let M₂ : (⋀[K]^i.1 A) →ₗ[K] (⋀[K]^(p - i.1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      LinearMap.mk₂ K (fun x y ↦ ((2 * i.1 : ℕ) : K) • extProdSummand K A A p i (x ⊗ₜ y))
        (fun x₁ x₂ y ↦ by rw [TensorProduct.add_tmul, map_add, smul_add])
        (fun c x y ↦ by rw [← TensorProduct.smul_tmul', map_smul, smul_comm])
        (fun x y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add, smul_add])
        (fun c x y ↦ by rw [TensorProduct.tmul_smul, map_smul, smul_comm])
    have hM : M₁ = M₂ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
      change derivationExt p (hookH K A)
          (extProdSummand K A A p i (exteriorPower.ιMulti K i.1 u ⊗ₜ
            exteriorPower.ιMulti K (p - i.1) w)) =
        ((2 * i.1 : ℕ) : K) •
          extProdSummand K A A p i (exteriorPower.ιMulti K i.1 u ⊗ₜ
            exteriorPower.ιMulti K (p - i.1) w)
      have hi : i.1 + (p - i.1) = p := Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)
      rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hi, derivationExt_ιMulti]
      let f := Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hi.symm
      have hterm : ∀ t : Fin p,
          exteriorPower.ιMulti K p (Function.update f t (hookH K A (f t))) =
            (if t.1 < i.1 then (1 : K) else -1) • exteriorPower.ιMulti K p f := fun t ↦ by
        have hft : hookH K A (f t) = (if t.1 < i.1 then (1 : K) else -1) • f t := by
          by_cases ht : t.1 < i.1
          · simp only [ht, ↓reduceIte, one_smul]
            have hcast : Fin.cast hi.symm t = Fin.castAdd (p - i.1) ⟨t.1, ht⟩ := Fin.ext rfl
            simp only [f, Function.comp_apply, hcast, Fin.append_left]
            exact Prod.ext (by simp [hookH]) (by simp [hookH])
          · simp only [ht, ↓reduceIte, neg_smul, one_smul]
            have hcast : Fin.cast hi.symm t = Fin.natAdd i.1 ⟨t.1 - i.1, by omega⟩ :=
              Fin.ext (by simp; omega)
            simp only [f, Function.comp_apply, hcast, Fin.append_right]
            exact Prod.ext (by simp [hookH]) (by simp [hookH])
        rw [hft, (exteriorPower.ιMulti K p).map_update_smul]
        have hupd : Function.update f t (f t) = f := by
          funext s; by_cases hs : s = t <;> simp [hs]
        rw [hupd]
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_smul]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin p ↦ t.1 < i.1)]
      have hcard1 : (Finset.univ.filter (fun t : Fin p ↦ t.1 < i.1)).card = i.1 :=
        card_filter_fin_lt p i.1 (Nat.le_of_lt_succ i.2)
      have hcard2 : (Finset.univ.filter (fun t : Fin p ↦ ¬ t.1 < i.1)).card = p - i.1 := by
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
          (fun t : Fin p ↦ t.1 < i.1)
        rw [Finset.card_univ, Fintype.card_fin, hcard1] at hadd
        omega
      have hs1 : ∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ t.1 < i.1),
          (if t.1 < i.1 then (1 : K) else -1) = (i.1 : K) := by
        have hc : ∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ t.1 < i.1),
            (if t.1 < i.1 then (1 : K) else -1) =
            ∑ _t ∈ Finset.univ.filter (fun t : Fin p ↦ t.1 < i.1), (1 : K) :=
          Finset.sum_congr rfl fun t ht ↦ by simp only [(Finset.mem_filter.mp ht).2, ↓reduceIte]
        rw [hc, Finset.sum_const, hcard1, nsmul_eq_mul, mul_one]
      have hs2 : ∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ ¬ t.1 < i.1),
          (if t.1 < i.1 then (1 : K) else -1) = -((p - i.1 : ℕ) : K) := by
        have hc : ∑ t ∈ Finset.univ.filter (fun t : Fin p ↦ ¬ t.1 < i.1),
            (if t.1 < i.1 then (1 : K) else -1) =
            ∑ _t ∈ Finset.univ.filter (fun t : Fin p ↦ ¬ t.1 < i.1), (-1 : K) :=
          Finset.sum_congr rfl fun t ht ↦ by simp only [(Finset.mem_filter.mp ht).2, ↓reduceIte]
        rw [hc, Finset.sum_const, hcard2, nsmul_eq_mul, mul_neg_one]
      rw [hs1, hs2]
      have hp0 : (p : K) = 0 := CharP.cast_eq_zero K p
      have hle : i.1 ≤ p := Nat.le_of_lt_succ i.2
      rw [Nat.cast_sub hle, hp0]
      push_cast; ring
    exact LinearMap.congr_fun (LinearMap.congr_fun hM a) b
  exact LinearMap.congr_fun hL z

omit [FiniteDimensional K A] in
private lemma hookE_on_W_last (p : ℕ) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩) :
    derivationExt p (hookE K A) v = 0 := by
  rcases hv with ⟨z, rfl⟩
  have hL : (derivationExt p (hookE K A)).comp (extProdSummand K A A p ⟨p, Nat.lt_succ_self p⟩) =
      0 := by
    apply TensorProduct.ext'; intro a b
    let M₁ : (⋀[K]^p A) →ₗ[K] (⋀[K]^(p - p) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      LinearMap.mk₂ K (fun x y ↦ derivationExt p (hookE K A)
          (extProdSummand K A A p ⟨p, Nat.lt_succ_self p⟩ (x ⊗ₜ y)))
        (fun x₁ x₂ y ↦ by rw [TensorProduct.add_tmul, map_add, map_add])
        (fun c x y ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul])
        (fun x y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add])
        (fun c x y ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul])
    have hM : M₁ = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
      change derivationExt p (hookE K A) (extProdSummand K A A p ⟨p, Nat.lt_succ_self p⟩
        (exteriorPower.ιMulti K p u ⊗ₜ exteriorPower.ιMulti K (p - p) w)) = 0
      have hi : p + (p - p) = p := by omega
      rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hi, derivationExt_ιMulti]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have h0 : hookE K A
          ((Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hi.symm) t) =
          0 := by
        have hcast : Fin.cast hi.symm t = Fin.castAdd (p - p) t := Fin.ext rfl
        simp only [Function.comp_apply, hcast, Fin.append_left, hookE, LinearMap.comp_apply,
          LinearMap.snd_apply, LinearMap.inl_apply, map_zero]
      exact (exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)
    exact LinearMap.congr_fun (LinearMap.congr_fun hM a) b
  exact LinearMap.congr_fun hL z

omit [FiniteDimensional K A] in
/-- Helper: any pure wedge `ιMulti p g` whose `s`-entries lie in `A × {0}` and `sᶜ`-entries lie in
`{0} × A` lies in `hookW K A p ⟨s.card, _⟩`. -/
private lemma ιMulti_mem_hookW_of_split (p : ℕ) (g : Fin p → A × A) (s : Finset (Fin p))
    (hs1 : ∀ t ∈ s, (g t).2 = 0) (hs2 : ∀ t ∉ s, (g t).1 = 0) :
    exteriorPower.ιMulti K p g ∈
      hookW K A p ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩ := by
  classical
  set k := s.card
  have hk : k ≤ p := by simpa [k] using Finset.card_le_univ s
  have hsc : sᶜ.card = p - k := by
    have := Finset.card_compl s
    simp only [Fintype.card_fin] at this
    exact this
  let e₁ : Fin k ≃ {t : Fin p // t ∈ s} := s.equivFin.symm
  let e₂ : Fin (p - k) ≃ {t : Fin p // t ∉ s} :=
    ((finCongr hsc.symm).trans (sᶜ).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun t ↦ Finset.mem_compl)
  have hsum : k + (p - k) = p := Nat.add_sub_of_le hk
  let σ : Equiv.Perm (Fin p) :=
    ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
  let u : Fin k → A := fun j ↦ (g (e₁ j).1).1
  let w : Fin (p - k) → A := fun j ↦ (g (e₂ j).1).2
  have hfun : g ∘ σ =
      Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hsum.symm := by
    funext t
    simp only [Function.comp_apply, σ, Equiv.trans_apply, finCongr_apply]
    generalize Fin.cast hsum.symm t = t'
    refine Fin.addCases ?_ ?_ t'
    · intro j
      have hfin : finSumFinEquiv.symm (Fin.castAdd (p - k) j) = Sum.inl j := by
        apply finSumFinEquiv.injective; simp
      rw [hfin]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, Fin.append_left,
        Function.comp_apply, LinearMap.inl_apply]
      exact Prod.ext rfl (hs1 (e₁ j).1 (e₁ j).2)
    · intro j
      have hfin : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j := by
        apply finSumFinEquiv.injective; simp
      rw [hfin]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, Fin.append_right,
        Function.comp_apply, LinearMap.inr_apply]
      exact Prod.ext (hs2 (e₂ j).1 (e₂ j).2) rfl
  have hperm := (exteriorPower.ιMulti K p).map_perm g σ
  rw [hfun] at hperm
  have hvec : exteriorPower.ιMulti K p g =
      (Equiv.Perm.sign σ) • extProdSummand K A A p ⟨k, Nat.lt_succ_of_le hk⟩
        (exteriorPower.ιMulti K k u ⊗ₜ[K] exteriorPower.ιMulti K (p - k) w) := by
    have h1 : (Equiv.Perm.sign σ) • exteriorPower.ιMulti K p g =
        extProdSummand K A A p ⟨k, Nat.lt_succ_of_le hk⟩
          (exteriorPower.ιMulti K k u ⊗ₜ[K] exteriorPower.ιMulti K (p - k) w) := by
      rw [← hperm, extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum]
    calc exteriorPower.ιMulti K p g
        = (1 : ℤˣ) • exteriorPower.ιMulti K p g := (one_smul _ _).symm
      _ = (Equiv.Perm.sign σ * Equiv.Perm.sign σ) • exteriorPower.ιMulti K p g := by
          rw [Int.units_mul_self]
      _ = Equiv.Perm.sign σ • (Equiv.Perm.sign σ • exteriorPower.ιMulti K p g) := mul_smul _ _ _
      _ = _ := by rw [h1]
  rw [hvec, Units.smul_def]
  exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩

omit [FiniteDimensional K A] in
/-- Helper: to prove `T (hookW p i) ≤ S` for a linear map `T` and submodule `S`, it suffices to
check pure tensors `ιMulti i u ⊗ₜ ιMulti (p - i) w`. -/
private lemma hookW_map_le_of_ιMulti (p : ℕ) (i : Fin (p + 1))
    (T : (⋀[K]^p (A × A)) →ₗ[K] (⋀[K]^p (A × A))) (S : Submodule K (⋀[K]^p (A × A)))
    (h : ∀ (u : Fin i.1 → A) (w : Fin (p - i.1) → A),
      T (extProdSummand K A A p i (exteriorPower.ιMulti K i.1 u ⊗ₜ[K]
        exteriorPower.ιMulti K (p - i.1) w)) ∈ S) :
    ∀ v ∈ hookW K A p i, T v ∈ S := by
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add]; exact Submodule.add_mem S ih₁ ih₂
  | tmul a b =>
    have ha : a ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K i.1 (M := A))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨u, rfl⟩
      have hb : b ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K (p - i.1) (M := A))) := by
        rw [exteriorPower.ιMulti_span]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨w, rfl⟩; exact h u w
      · rw [TensorProduct.tmul_zero, map_zero, map_zero]; exact zero_mem S
      · intro x y _ _ hx hy
        rw [TensorProduct.tmul_add, map_add, map_add]; exact Submodule.add_mem S hx hy
      · intro c x _ hx
        rw [TensorProduct.tmul_smul, map_smul, map_smul]; exact Submodule.smul_mem S c hx
    · rw [TensorProduct.zero_tmul, map_zero, map_zero]; exact zero_mem S
    · intro x y _ _ hx hy
      rw [TensorProduct.add_tmul, map_add, map_add]; exact Submodule.add_mem S hx hy
    · intro c x _ hx
      rw [← TensorProduct.smul_tmul', map_smul, map_smul]; exact Submodule.smul_mem S c hx

omit [FiniteDimensional K A] in
private lemma hookE_maps_W (p : ℕ) (i : Fin (p + 1)) (hi : i.1 < p) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    derivationExt p (hookE K A) v ∈ hookW K A p ⟨i.1 + 1, by omega⟩ := by
  classical
  refine hookW_map_le_of_ιMulti p i (derivationExt p (hookE K A))
    (hookW K A p ⟨i.1 + 1, by omega⟩) (fun u w ↦ ?_) v hv
  have hsum : i.1 + (p - i.1) = p := by omega
  rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, derivationExt_ιMulti]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  let f := Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hsum.symm
  by_cases ht : t.1 < i.1
  · have h0 : hookE K A (f t) = 0 := by
      have hcast : Fin.cast hsum.symm t = Fin.castAdd (p - i.1) ⟨t.1, ht⟩ := Fin.ext rfl
      simp only [f, Function.comp_apply, hcast, Fin.append_left, hookE, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.inl_apply, map_zero]
    rw [(exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)]
    exact zero_mem _
  · let s0 : Finset (Fin p) := Finset.univ.filter (fun r : Fin p ↦ r.1 < i.1)
    have ht_not : t ∉ s0 := by simp [s0, ht]
    have hs0_card : s0.card = i.1 := card_filter_fin_lt p i.1 (le_of_lt hi)
    have hcard : (insert t s0).card = i.1 + 1 := by
      rw [Finset.card_insert_of_notMem ht_not, hs0_card]
    have hmem := ιMulti_mem_hookW_of_split (K := K) (A := A) p
      (Function.update f t (hookE K A (f t))) (insert t s0)
      (fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr0
        · simp [hookE]
        · have hrlt : r.1 < i.1 := (Finset.mem_filter.mp hr0).2
          have hrt : r ≠ t := fun h ↦ ht (h ▸ hrlt)
          have hcast : Fin.cast hsum.symm r = Fin.castAdd (p - i.1) ⟨r.1, hrlt⟩ := Fin.ext rfl
          simp only [Function.update_of_ne hrt, f, Function.comp_apply, hcast, Fin.append_left,
            LinearMap.inl_apply])
      (fun r hr ↦ by
        have hrt : r ≠ t := fun h ↦ hr (Finset.mem_insert.mpr (Or.inl h))
        have hrge : ¬ r.1 < i.1 := fun h ↦ hr (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        have hcast : Fin.cast hsum.symm r = Fin.natAdd i.1 ⟨r.1 - i.1, by omega⟩ :=
          Fin.ext (by simp; omega)
        simp only [Function.update_of_ne hrt, f, Function.comp_apply, hcast, Fin.append_right,
          LinearMap.inr_apply])
    have heq_idx : (⟨(insert t s0).card, by omega⟩ : Fin (p + 1)) = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext hcard
    rwa [heq_idx] at hmem

omit [FiniteDimensional K A] in
private lemma hookF_on_W_zero (p : ℕ) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩) :
    derivationExt p (hookF K A) v = 0 := by
  have hL : ∀ v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩,
      derivationExt p (hookF K A) v ∈ (⊥ : Submodule K (⋀[K]^p (A × A))) := by
    refine hookW_map_le_of_ιMulti p ⟨0, Nat.zero_lt_succ p⟩ (derivationExt p (hookF K A)) ⊥ ?_
    intro u w
    rw [Submodule.mem_bot]
    have hsum : 0 + (p - 0) = p := by omega
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, derivationExt_ιMulti]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have h0 : hookF K A
        ((Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘
          Fin.cast hsum.symm) t) = 0 := by
      have hcast : Fin.cast hsum.symm t = Fin.natAdd 0 ⟨t.1, by omega⟩ := Fin.ext (by simp)
      simp only [Function.comp_apply, hcast, Fin.append_right, hookF, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, map_zero]
    exact (exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)
  exact (Submodule.mem_bot K).mp (hL v hv)

omit [FiniteDimensional K A] in
private lemma hookF_maps_W (p : ℕ) (i : Fin (p + 1)) (hi : 0 < i.1) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    derivationExt p (hookF K A) v ∈ hookW K A p ⟨i.1 - 1, by omega⟩ := by
  classical
  refine hookW_map_le_of_ιMulti p i (derivationExt p (hookF K A))
    (hookW K A p ⟨i.1 - 1, by omega⟩) (fun u w ↦ ?_) v hv
  have hsum : i.1 + (p - i.1) = p := by omega
  rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, derivationExt_ιMulti]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  let f := Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hsum.symm
  by_cases ht : t.1 < i.1
  · let s0 : Finset (Fin p) := Finset.univ.filter (fun r : Fin p ↦ r.1 < i.1)
    have ht_mem : t ∈ s0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have hs0_card : s0.card = i.1 := card_filter_fin_lt p i.1 (Nat.le_of_lt_succ i.2)
    have hcard : (s0.erase t).card = i.1 - 1 := by
      rw [Finset.card_erase_of_mem ht_mem, hs0_card]
    have hmem := ιMulti_mem_hookW_of_split (K := K) (A := A) p
      (Function.update f t (hookF K A (f t))) (s0.erase t)
      (fun r hr ↦ by
        have hrt : r ≠ t := Finset.ne_of_mem_erase hr
        have hrlt : r.1 < i.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
        have hcast : Fin.cast hsum.symm r = Fin.castAdd (p - i.1) ⟨r.1, hrlt⟩ := Fin.ext rfl
        simp only [Function.update_of_ne hrt, f, Function.comp_apply, hcast, Fin.append_left,
          LinearMap.inl_apply])
      (fun r hr ↦ by
        by_cases hrt : r = t
        · subst hrt; simp [hookF]
        · have hrge : ¬ r.1 < i.1 := fun h ↦ hr
            (Finset.mem_erase.mpr ⟨hrt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
          have hcast : Fin.cast hsum.symm r = Fin.natAdd i.1 ⟨r.1 - i.1, by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [Function.update_of_ne hrt, f, Function.comp_apply, hcast, Fin.append_right,
            LinearMap.inr_apply])
    have heq_idx : (⟨(s0.erase t).card, by omega⟩ : Fin (p + 1)) = ⟨i.1 - 1, by omega⟩ :=
      Fin.ext hcard
    rwa [heq_idx] at hmem
  · have h0 : hookF K A (f t) = 0 := by
      have hcast : Fin.cast hsum.symm t = Fin.natAdd i.1 ⟨t.1 - i.1, by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [f, Function.comp_apply, hcast, Fin.append_right, hookF, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, map_zero]
    rw [(exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)]
    exact zero_mem _

omit [FiniteDimensional K A] in
private lemma hookExtE_on_W_pos (p : ℕ) (i : Fin (p + 1)) (hi : 0 < i.1) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    extMap p (hookE K A) v = 0 := by
  have hp : 0 < p := by have := i.2; omega
  have hL : ∀ v ∈ hookW K A p i, extMap p (hookE K A) v ∈ (⊥ : Submodule K (⋀[K]^p (A × A))) := by
    refine hookW_map_le_of_ιMulti p i (extMap p (hookE K A)) ⊥ ?_
    intro u w
    rw [Submodule.mem_bot]
    have hsum : i.1 + (p - i.1) = p := by have := i.2; omega
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, extMap,
      exteriorPower.map_apply_ιMulti]
    have h0 : hookE K A
        ((Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘
          Fin.cast hsum.symm) ⟨0, hp⟩) = 0 := by
      have hcast : Fin.cast hsum.symm (⟨0, hp⟩ : Fin p) =
          Fin.castAdd (p - i.1) ⟨0, hi⟩ := Fin.ext rfl
      simp only [Function.comp_apply, hcast, Fin.append_left, hookE, LinearMap.comp_apply,
        LinearMap.snd_apply, LinearMap.inl_apply, map_zero]
    exact (exteriorPower.ιMulti K p).map_coord_zero ⟨0, hp⟩ h0
  exact (Submodule.mem_bot K).mp (hL v hv)

omit [FiniteDimensional K A] in
private lemma hookExtE_maps_W_zero (p : ℕ) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩) :
    extMap p (hookE K A) v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩ := by
  refine hookW_map_le_of_ιMulti p ⟨0, Nat.zero_lt_succ p⟩ (extMap p (hookE K A))
    (hookW K A p ⟨p, Nat.lt_succ_self p⟩) (fun u w ↦ ?_) v hv
  have hsum : 0 + (p - 0) = p := by omega
  rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, extMap,
    exteriorPower.map_apply_ιMulti]
  have hmem := ιMulti_mem_hookW_of_split (K := K) (A := A) p
    (hookE K A ∘ Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘
      Fin.cast hsum.symm)
    Finset.univ (fun _ _ ↦ by simp [hookE]) (fun _ h ↦ (h (Finset.mem_univ _)).elim)
  have heq_idx : (⟨(Finset.univ : Finset (Fin p)).card, by simp⟩ : Fin (p + 1)) =
      ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simp)
  rwa [heq_idx] at hmem

omit [FiniteDimensional K A] in
private lemma hookCasimir_preserves_W (p : ℕ) [CharP K p] (i : Fin (p + 1))
    {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p i) :
    hookCasimir K A p v ∈ hookW K A p i := by
  change (4 : K) • (derivationExt p (hookF K A) (derivationExt p (hookE K A) v)) +
    derivationExt p (hookH K A) (derivationExt p (hookH K A) v + (2 : K) • v) ∈ hookW K A p i
  refine Submodule.add_mem _ ?_ ?_
  · refine Submodule.smul_mem _ _ ?_
    by_cases hip : i.1 < p
    · have he := hookE_maps_W p i hip hv
      have hf := hookF_maps_W p ⟨i.1 + 1, by omega⟩ (by change 0 < i.1 + 1; omega) he
      have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by simp)
      rwa [hidx] at hf
    · have hip_eq : i = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by dsimp only; have := i.2; omega)
      subst hip_eq
      rw [hookE_on_W_last p hv, map_zero]
      exact zero_mem _
  · rw [hookH_on_W p i hv, ← add_smul, map_smul, hookH_on_W p i hv]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv)

omit [FiniteDimensional K A] in
private lemma hookCasimir_on_W_zero (p : ℕ) [CharP K p] {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩) :
    hookCasimir K A p v = 0 := by
  rw [(hook_sl2_ext (K := K) (A := A) p).2.2.2.1]
  change (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) v) +
    derivationExt p (hookH K A) (derivationExt p (hookH K A) v - (2 : K) • v) = 0
  rw [hookF_on_W_zero p hv, map_zero, smul_zero, hookH_on_W p ⟨0, Nat.zero_lt_succ p⟩ hv]
  simp [hookH_on_W p ⟨0, Nat.zero_lt_succ p⟩ hv]

omit [FiniteDimensional K A] in
private lemma hookCasimir_on_W_last (p : ℕ) [CharP K p] {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩) :
    hookCasimir K A p v = 0 := by
  change (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) v) +
    derivationExt p (hookH K A) (derivationExt p (hookH K A) v + (2 : K) • v) = 0
  rw [hookE_on_W_last p hv, map_zero, smul_zero, hookH_on_W p ⟨p, Nat.lt_succ_self p⟩ hv]
  have h2p : ((2 * p : ℕ) : K) = 0 := by rw [Nat.cast_mul, CharP.cast_eq_zero K p, mul_zero]
  simp [h2p, hookH_on_W p ⟨p, Nat.lt_succ_self p⟩ hv]

omit [FiniteDimensional K A] in
private lemma hook_four_fe_on_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) :
    (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) v) =
      hookCasimir K A p v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v := by
  have hC : hookCasimir K A p v =
      (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) v) +
        derivationExt p (hookH K A) (derivationExt p (hookH K A) v + (2 : K) • v) := rfl
  rw [hookH_on_W p i hv, ← add_smul, map_smul, hookH_on_W p i hv, smul_smul] at hC
  have hsc : (((2 * i.1 : ℕ) : K) + 2) * ((2 * i.1 : ℕ) : K) = ((4 * i.1 * (i.1 + 1) : ℕ) : K) := by
    push_cast; ring
  rw [hsc] at hC
  exact eq_sub_of_add_eq hC.symm

omit [FiniteDimensional K A] in
private lemma hook_four_ef_on_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) (hi : 0 < i.1)
    {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p i) :
    (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) v) =
      hookCasimir K A p v - ((4 * (i.1 - 1) * i.1 : ℕ) : K) • v := by
  have hC : hookCasimir K A p v =
      (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) v) +
        derivationExt p (hookH K A) (derivationExt p (hookH K A) v - (2 : K) • v) := by
    rw [(hook_sl2_ext (K := K) (A := A) p).2.2.2.1]; rfl
  rw [hookH_on_W p i hv, ← sub_smul, map_smul, hookH_on_W p i hv, smul_smul] at hC
  have hsc : (((2 * i.1 : ℕ) : K) - 2) * ((2 * i.1 : ℕ) : K) =
      ((4 * (i.1 - 1) * i.1 : ℕ) : K) := by
    simp only [Nat.cast_mul, Nat.cast_sub hi]; push_cast; ring
  rw [hsc] at hC
  exact eq_sub_of_add_eq hC.symm

/-- Invertible factor `U = ∑_{j=0}^{p-2} ((j+1)!)⁻¹ e^j` in `D_P = e * U + extMap p (hookE)`. -/
private noncomputable def hookU (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : Module.End K (⋀[K]^p (A × A)) :=
  ∑ j ∈ Finset.range (p - 1), (((j + 1).factorial : K)⁻¹) • (derivationExt p (hookE K A)) ^ j

private lemma fact_cast_ne_zero_of_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {j : ℕ} (hj : j < p) : (j.factorial : K) ≠ 0 := by
  have hndvd : ¬ p ∣ j.factorial := by
    induction j with
    | zero => exact (Fact.out : p.Prime).not_dvd_one
    | succ k ihk =>
      rw [Nat.factorial_succ]
      intro hdvd
      rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h1 | h2
      · have hle := Nat.le_of_dvd (Nat.succ_pos k) h1
        omega
      · exact ihk (by omega) h2
  intro h0
  exact hndvd ((CharP.cast_eq_zero_iff K p j.factorial).mp h0)

omit [FiniteDimensional K A] in
private lemma hookDP_decomp (p : ℕ) [Fact p.Prime] [CharP K p] :
    extMap p (1 + hookE K A) - 1 =
      derivationExt p (hookE K A) * hookU K A p + extMap p (hookE K A) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hE2 : hookE K A ^ 2 = 0 := (hook_sl2_base (K := K) (A := A)).2.2.2.1
  have hU_mul : derivationExt p (hookE K A) * hookU K A p =
      ∑ j ∈ Finset.Ico 1 p, ((j.factorial : K)⁻¹) • (derivationExt p (hookE K A)) ^ j := by
    simp only [hookU, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [mul_smul_comm, ← pow_succ']
  rw [hU_mul]
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  have h1 : extMap p (1 + hookE K A) (exteriorPower.ιMulti K p v) =
      ∑ S : Finset (Fin p),
        exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) := by
    rw [extMap, exteriorPower.map_apply_ιMulti]
    have hadd : ((1 + hookE K A : Module.End K (A × A)) ∘ v) = (fun i ↦ hookE K A (v i)) + v := by
      funext i; simp [add_comm]
    rw [hadd]
    exact (exteriorPower.ιMulti K p).toMultilinearMap.map_add_univ (fun i ↦ hookE K A (v i)) v
  have hpart : ∑ S : Finset (Fin p),
        exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      ∑ j ∈ Finset.range (p + 1), ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard j,
        exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin p))))
      (t := Finset.range (p + 1)) (g := Finset.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
      (f := fun S ↦ exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i))
    rw [← hfib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext S; simp [Finset.mem_powersetCard]
  have h0 : ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard 0,
      exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      exteriorPower.ιMulti K p v := by
    simp [Finset.powersetCard_zero]
  have hp_top : ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard p,
      exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      extMap p (hookE K A) (exteriorPower.ιMulti K p v) := by
    have hpc : (Finset.univ : Finset (Fin p)).powersetCard p = {Finset.univ} := by
      ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), by rintro rfl; simp⟩
    rw [hpc, Finset.sum_singleton, extMap, exteriorPower.map_apply_ιMulti]
    simp; rfl
  have hmid : ∑ j ∈ Finset.Ico 1 p,
        ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard j,
          exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      ∑ j ∈ Finset.Ico 1 p, ((j.factorial : K)⁻¹) •
        ((derivationExt p (hookE K A)) ^ j) (exteriorPower.ιMulti K p v) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hlt : j < p := (Finset.mem_Ico.mp hj).2
      rw [derivationExt_pow_of_sq_zero p hE2 j v, smul_smul,
        inv_mul_cancel₀ (fact_cast_ne_zero_of_lt_prime (K := K) p hlt), one_smul]
  have hset : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsub_range : ∑ j ∈ Finset.range p,
      ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard j,
        exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      exteriorPower.ιMulti K p v +
      ∑ j ∈ Finset.Ico 1 p, ((j.factorial : K)⁻¹) •
        ((derivationExt p (hookE K A)) ^ j) (exteriorPower.ιMulti K p v) := by
    rw [hset, Finset.sum_insert (by simp), h0, hmid]
  rw [h1, hpart, Finset.sum_range_succ, hp_top, hsub_range]
  abel

/-- Partial Casimir annihilating polynomial `Q_m(X) = X^2 * ∏_{k=2}^m (X - c(k))`. -/
private noncomputable def hookQ (K : Type*) [Field K] (m : ℕ) : Polynomial K :=
  Polynomial.X ^ 2 * ∏ k ∈ Finset.Icc 2 m, (Polynomial.X - Polynomial.C (hookCasEig K k))

omit [FiniteDimensional K A] in
private lemma hookQ_annihilates_W (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∀ m : ℕ, (hm : m ≤ (p - 1) / 2) →
      (∀ v ∈ hookW K A p ⟨m, by omega⟩, Polynomial.aeval (hookCasimir K A p) (hookQ K m) v = 0) ∧
      (∀ v ∈ hookW K A p ⟨p - m, by omega⟩,
        Polynomial.aeval (hookCasimir K A p) (hookQ K m) v = 0) := by
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨t, ht⟩ := hp_odd; omega
  let e := derivationExt p (hookE K A)
  let f := derivationExt p (hookF K A)
  let h := derivationExt p (hookH K A)
  let C := hookCasimir K A p
  obtain ⟨_, _, _, hC_alt, hCe, hCf, _⟩ := hook_sl2_ext (K := K) (A := A) p
  have hcomm_e : ∀ q : Polynomial K, Commute (Polynomial.aeval C q) e := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_left ih₂
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have hpow : Commute (C ^ n) e := hCe.pow_left n
      rw [Commute, SemiconjBy] at hpow ⊢
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, hpow]
  have hcomm_f : ∀ q : Polynomial K, Commute (Polynomial.aeval C q) f := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_left ih₂
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have hpow : Commute (C ^ n) f := hCf.pow_left n
      rw [Commute, SemiconjBy] at hpow ⊢
      simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, hpow]
  intro m
  induction m with
  | zero =>
    intro _
    have hQ0 : hookQ K 0 = Polynomial.X ^ 2 := by simp [hookQ]
    rw [hQ0, map_pow, Polynomial.aeval_X]
    constructor
    · intro v hv
      rw [sq, Module.End.mul_apply, hookCasimir_on_W_zero p hv, map_zero]
    · intro v hv
      have hidx : (⟨p - 0, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simp)
      rw [hidx] at hv
      rw [sq, Module.End.mul_apply, hookCasimir_on_W_last p hv, map_zero]
  | succ m ihm =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      have hQ1 : hookQ K 1 = Polynomial.X ^ 2 := by simp [hookQ]
      rw [hQ1, map_pow, Polynomial.aeval_X]
      constructor
      · intro v hv
        have hC_ef : C v = (4 : K) • e (f v) := by
          dsimp only [C]; rw [hC_alt]
          change (4 : K) • e (f v) + h (h v - (2 : K) • v) = _
          rw [hookH_on_W p ⟨1, by omega⟩ hv]
          simp
        rw [sq, Module.End.mul_apply, hC_ef, map_smul,
          ← Module.End.mul_apply, hCe.eq, Module.End.mul_apply]
        have hf0 : f v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩ := by
          have := hookF_maps_W p ⟨1, by omega⟩ (by change 0 < 1; omega) hv
          simpa using this
        rw [hookCasimir_on_W_zero p hf0, map_zero, smul_zero]
      · intro v hv
        have hC_fe : C v = (4 : K) • f (e v) := by
          change (4 : K) • f (e v) + h (h v + (2 : K) • v) = _
          rw [hookH_on_W p ⟨p - 1, by omega⟩ hv]
          have hzero : ((2 * (p - 1) : ℕ) : K) + 2 = 0 := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), CharP.cast_eq_zero K p]
            push_cast; ring
          rw [← add_smul, hzero, zero_smul, map_zero, add_zero]
        rw [sq, Module.End.mul_apply, hC_fe, map_smul,
          ← Module.End.mul_apply, hCf.eq, Module.End.mul_apply]
        have hep : e v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩ := by
          have := hookE_maps_W p ⟨p - 1, by omega⟩ (by change p - 1 < p; omega) hv
          have hidx : (⟨p - 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at this
        rw [hookCasimir_on_W_last p hep, map_zero, smul_zero]
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
      have hQstep : hookQ K (m + 1) =
          hookQ K m * (Polynomial.X - Polynomial.C (hookCasEig K (m + 1))) := by
        simp only [hookQ, hIcc, Finset.prod_insert hnot]; ring
      rw [hQstep, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
      have hih := ihm (by omega)
      constructor
      · intro v hv
        have hC_sub : (C - hookCasEig K (m + 1) • 1) v = (4 : K) • e (f v) := by
          rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
          dsimp only [C]; rw [hC_alt]
          change (4 : K) • e (f v) + h (h v - (2 : K) • v) - hookCasEig K (m + 1) • v = _
          rw [hookH_on_W p ⟨m + 1, by omega⟩ hv, ← sub_smul, map_smul,
            hookH_on_W p ⟨m + 1, by omega⟩ hv, smul_smul, add_sub_assoc, ← sub_smul]
          have hsc : (((2 * (m + 1) : ℕ) : K) - 2) * ((2 * (m + 1) : ℕ) : K) -
              hookCasEig K (m + 1) = 0 := by
            simp only [hookCasEig, Nat.add_sub_cancel]; push_cast; ring
          dsimp only
          rw [hsc, zero_smul, add_zero]
        rw [Module.End.mul_apply, hC_sub, map_smul,
          ← Module.End.mul_apply, (hcomm_e (hookQ K m)).eq, Module.End.mul_apply]
        have hfm : f v ∈ hookW K A p ⟨m, by omega⟩ := by
          have := hookF_maps_W p ⟨m + 1, by omega⟩ (by change 0 < m + 1; omega) hv
          simpa using this
        rw [hih.1 (f v) hfm, map_zero, smul_zero]
      · intro v hv
        have hC_sub : (C - hookCasEig K (m + 1) • 1) v = (4 : K) • f (e v) := by
          rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
          change (4 : K) • f (e v) + h (h v + (2 : K) • v) - hookCasEig K (m + 1) • v = _
          rw [hookH_on_W p ⟨p - (m + 1), by omega⟩ hv, ← add_smul, map_smul,
            hookH_on_W p ⟨p - (m + 1), by omega⟩ hv, smul_smul, add_sub_assoc, ← sub_smul]
          have hsc : (((2 * (p - (m + 1)) : ℕ) : K) + 2) * ((2 * (p - (m + 1)) : ℕ) : K) -
              hookCasEig K (m + 1) = 0 := by
            have hle : m + 1 ≤ p := by omega
            simp only [hookCasEig, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sub hle,
              CharP.cast_eq_zero K p]
            push_cast; ring
          dsimp only
          rw [hsc, zero_smul, add_zero]
        rw [Module.End.mul_apply, hC_sub, map_smul,
          ← Module.End.mul_apply, (hcomm_f (hookQ K m)).eq, Module.End.mul_apply]
        have hem : e v ∈ hookW K A p ⟨p - m, by omega⟩ := by
          have := hookE_maps_W p ⟨p - (m + 1), by omega⟩ (by change p - (m + 1) < p; omega) hv
          have hidx : (⟨p - (m + 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨p - m, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at this
        rw [hih.2 (e v) hem, map_zero, smul_zero]

private lemma hookCasEig_ne_zero (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (hk : k ∈ Finset.Icc 2 ((p - 1) / 2)) :
    hookCasEig K k ≠ 0 := by
  rw [Finset.mem_Icc] at hk
  have hp_ne2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have h2ne : (2 : K) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := (Fact.out : p.Prime).two_le
    omega
  have h4ne : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
  have hkne : (k : K) ≠ 0 := fun h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff K p k).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hk1ne : ((k - 1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff K p (k - 1)).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  simp only [hookCasEig, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_ne_zero (mul_ne_zero h4ne hkne) hk1ne

private lemma hookCasEig_injective (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.Icc 2 ((p - 1) / 2)) (hk₂ : k₂ ∈ Finset.Icc 2 ((p - 1) / 2))
    (heq : hookCasEig K k₁ = hookCasEig K k₂) : k₁ = k₂ := by
  rw [Finset.mem_Icc] at hk₁ hk₂
  have hp_ne2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have h2ne : (2 : K) ≠ 0 := fun h0 ↦ by
    have hdvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := (Fact.out : p.Prime).two_le
    omega
  have h4ne : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
  have hsub0 : (4 : K) * (((k₁ : K) - (k₂ : K)) * ((k₁ : K) + (k₂ : K) - 1)) = 0 := by
    have h1 : hookCasEig K k₁ - hookCasEig K k₂ = 0 := sub_eq_zero.mpr heq
    simp only [hookCasEig, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k₁),
      Nat.cast_sub (by omega : 1 ≤ k₂), Nat.cast_one] at h1
    linear_combination h1
  have hprod0 := (mul_eq_zero.mp hsub0).resolve_left h4ne
  rcases mul_eq_zero.mp hprod0 with hdiff | hsum
  · rcases le_total k₂ k₁ with hle | hle
    · have hcast : ((k₁ - k₂ : ℕ) : K) = 0 := by rw [Nat.cast_sub hle]; exact hdiff
      have hdvd := (CharP.cast_eq_zero_iff K p (k₁ - k₂)).mp hcast
      by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hcast : ((k₂ - k₁ : ℕ) : K) = 0 := by
        rw [Nat.cast_sub hle]; linear_combination -hdiff
      have hdvd := (CharP.cast_eq_zero_iff K p (k₂ - k₁)).mp hcast
      by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  · exfalso
    have hcast : ((k₁ + k₂ - 1 : ℕ) : K) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k₁ + k₂), Nat.cast_add, Nat.cast_one]; exact hsum
    have hdvd := (CharP.cast_eq_zero_iff K p (k₁ + k₂ - 1)).mp hcast
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Casimir `C` commutes with `x_P` and `D_P`, `hookCasPoly p` is pairwise coprime, and its
product annihilates `C`. -/
private lemma hook_casimir_annihilates (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (x : Module.End K A) :
    let xP : Module.End K (⋀[K]^p (A × A)) := extMap p (LinearMap.prodMap x x)
    let DP : Module.End K (⋀[K]^p (A × A)) := extMap p (1 + hookE K A) - 1
    let C : Module.End K (⋀[K]^p (A × A)) := hookCasimir K A p
    Commute xP C ∧ Commute DP C ∧
    Pairwise (fun i j : HookIdx p ↦ IsCoprime (hookCasPoly K p i) (hookCasPoly K p j)) ∧
    Polynomial.aeval C (∏ i : HookIdx p, hookCasPoly K p i) = 0 := by
  let xP : Module.End K (⋀[K]^p (A × A)) := extMap p (LinearMap.prodMap x x)
  let DP : Module.End K (⋀[K]^p (A × A)) := extMap p (1 + hookE K A) - 1
  let C : Module.End K (⋀[K]^p (A × A)) := hookCasimir K A p
  have hxE : Commute (hookE K A) (LinearMap.prodMap x x) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookE]
  have hxF : Commute (hookF K A) (LinearMap.prodMap x x) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookF]
  have hxH : Commute (hookH K A) (LinearMap.prodMap x x) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookH]
  have hx_e : Commute xP (derivationExt p (hookE K A)) := (commute_derivationExt_extMap p hxE).symm
  have hx_f : Commute xP (derivationExt p (hookF K A)) := (commute_derivationExt_extMap p hxF).symm
  have hx_h : Commute xP (derivationExt p (hookH K A)) := (commute_derivationExt_extMap p hxH).symm
  have hxC : Commute xP C := by
    have hfe : Commute xP ((4 : K) • (derivationExt p (hookF K A) * derivationExt p (hookE K A))) :=
      (hx_f.mul_right hx_e).smul_right (4 : K)
    have hh2 : Commute xP (derivationExt p (hookH K A) *
        (derivationExt p (hookH K A) + (2 : K) • 1)) :=
      hx_h.mul_right (hx_h.add_right ((Commute.one_right xP).smul_right (2 : K)))
    exact hfe.add_right hh2
  have hDC : Commute DP C := by
    rw [show DP = derivationExt p (hookE K A) * hookU K A p + extMap p (hookE K A) from
      hookDP_decomp p]
    have hCe : Commute (derivationExt p (hookE K A)) C :=
      (hook_sl2_ext (K := K) (A := A) p).2.2.2.2.1.symm
    have hCU : Commute (hookU K A p) C := by
      simp only [hookU]
      refine Commute.sum_left _ _ _ fun j _ ↦ (hCe.pow_left j).smul_left _
    have hCextE : Commute (extMap p (hookE K A)) C := by
      rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
      have hv : v = ∑ i : Fin (p + 1), hookProj K A p i v := by
        have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v
        simpa [LinearMap.coe_sum, Finset.sum_apply] using this.symm
      change extMap p (hookE K A) (C v) = C (extMap p (hookE K A) v)
      conv_lhs => rw [hv, map_sum, map_sum]
      conv_rhs => rw [hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_mem := hookProj_mem_W (K := K) (A := A) p i v
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hi0
        subst hi_eq
        rw [hookCasimir_on_W_zero p hi_mem, map_zero,
          hookCasimir_on_W_last p (hookExtE_maps_W_zero p hi_mem)]
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        rw [hookExtE_on_W_pos p i hpos (hookCasimir_preserves_W p i hi_mem),
          hookExtE_on_W_pos p i hpos hi_mem, map_zero]
    exact (hCe.mul_left hCU).add_left hCextE
  have hcop : Pairwise (fun i j : HookIdx p ↦
      IsCoprime (hookCasPoly K p i) (hookCasPoly K p j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some k =>
        have hne := hookCasEig_ne_zero (K := K) p hp_odd k.2
        have h1 : IsCoprime (Polynomial.X : Polynomial K)
            (Polynomial.X - Polynomial.C (hookCasEig K k.1)) :=
          ⟨Polynomial.C (hookCasEig K k.1)⁻¹, -Polynomial.C (hookCasEig K k.1)⁻¹, by
            have hmul :
                Polynomial.C (hookCasEig K k.1)⁻¹ * Polynomial.C (hookCasEig K k.1) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hne, map_one]
            linear_combination hmul⟩
        exact h1.pow_left
    | some k₁ =>
      cases j with
      | none =>
        have hne := hookCasEig_ne_zero (K := K) p hp_odd k₁.2
        have h1 : IsCoprime (Polynomial.X : Polynomial K)
            (Polynomial.X - Polynomial.C (hookCasEig K k₁.1)) :=
          ⟨Polynomial.C (hookCasEig K k₁.1)⁻¹, -Polynomial.C (hookCasEig K k₁.1)⁻¹, by
            have hmul :
                Polynomial.C (hookCasEig K k₁.1)⁻¹ * Polynomial.C (hookCasEig K k₁.1) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hne, map_one]
            linear_combination hmul⟩
        exact h1.pow_left.symm
      | some k₂ =>
        have hkne : k₁.1 ≠ k₂.1 := fun h ↦ hij (congrArg some (Subtype.ext h))
        have hne : hookCasEig K k₂.1 - hookCasEig K k₁.1 ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hkne (hookCasEig_injective p hp_odd k₁.2 k₂.2 h.symm)
        refine ⟨Polynomial.C (hookCasEig K k₂.1 - hookCasEig K k₁.1)⁻¹,
          -Polynomial.C (hookCasEig K k₂.1 - hookCasEig K k₁.1)⁻¹, ?_⟩
        dsimp only [hookCasPoly]
        have hmul : Polynomial.C (hookCasEig K k₂.1 - hookCasEig K k₁.1)⁻¹ *
            (Polynomial.C (hookCasEig K k₂.1) - Polynomial.C (hookCasEig K k₁.1)) = 1 := by
          rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]
        linear_combination hmul
  have hann : Polynomial.aeval C (∏ i : HookIdx p, hookCasPoly K p i) = 0 := by
    have hprod_eq : ∏ i : HookIdx p, hookCasPoly K p i = hookQ K ((p - 1) / 2) := by
      rw [Fintype.prod_option]
      simp only [hookCasPoly, hookQ]
      congr 1
      rw [← Finset.prod_coe_sort (Finset.Icc 2 ((p - 1) / 2))]
    rw [hprod_eq]
    have hdiv : ∀ m : ℕ, m ≤ (p - 1) / 2 → hookQ K m ∣ hookQ K ((p - 1) / 2) := fun m hm ↦ by
      simp only [hookQ]
      refine mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
      exact Finset.Icc_subset_Icc_right hm
    apply LinearMap.ext; intro v
    have hv : v = ∑ j : Fin (p + 1), hookProj K A p j v := by
      have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v
      simpa [LinearMap.coe_sum, Finset.sum_apply] using this.symm
    rw [hv, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_mem := hookProj_mem_W (K := K) (A := A) p j v
    by_cases hj : j.1 ≤ (p - 1) / 2
    · obtain ⟨q, hq⟩ := hdiv j.1 hj
      rw [hq, mul_comm, map_mul, Module.End.mul_apply]
      have hidx : (⟨j.1, by omega⟩ : Fin (p + 1)) = j := Fin.ext rfl
      rw [(hookQ_annihilates_W (K := K) (A := A) p hp_odd j.1 hj).1 _ (hidx.symm ▸ hj_mem),
        map_zero]
    · have hj' : p - j.1 ≤ (p - 1) / 2 := by
        obtain ⟨t, ht⟩ := hp_odd
        have := j.2; omega
      obtain ⟨q, hq⟩ := hdiv (p - j.1) hj'
      rw [hq, mul_comm, map_mul, Module.End.mul_apply]
      have hidx : (⟨p - (p - j.1), by omega⟩ : Fin (p + 1)) = j :=
        Fin.ext (by dsimp only; have := j.2; omega)
      rw [(hookQ_annihilates_W (K := K) (A := A) p hp_odd (p - j.1) hj').2 _ (hidx.symm ▸ hj_mem),
        map_zero]
  exact ⟨hxC, hDC, hcop, hann⟩

/-- Helper: abstract `sdimSP` and `(p - 1)`-layer vanishing for a single Jordan chain of even
length `m < p - 1` built over `(W, g)` with `DM = eM * (1 + eM * Q)`. -/
private lemma hook_chain_sdimSP {W M : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p m : ℕ) [Fact p.Prime] [CharP K p] (hm2 : 2 ≤ m) (hmp : m < p - 1) (hmev : Even m)
    {g : Module.End K W} (hg : IsUnipotent g)
    {eM DM xM Q : Module.End K M} (hcomm : Commute DM xM)
    (hQe : Commute Q eM) (hDM : DM = eM * (1 + eM * Q))
    (Φ : (Fin m → W) ≃ₗ[K] M)
    (hΦx : ∀ c, Φ (LinearMap.piMap (fun _ : Fin m ↦ g) c) = xM (Φ c))
    (hΦe : ∀ c, Φ (fun t : Fin m ↦ if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0) =
      eM (Φ c)) :
    (∀ c : ℕ, blockCount (bottomLayerMap DM xM hcomm (p - 1)) c = 0) ∧
    sdimSP p DM xM hcomm = -sdim p xM := by
  let S : Module.End K (Fin m → W) :=
    { toFun := fun c t ↦ if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0
      map_add' := fun c₁ c₂ ↦ funext fun t ↦ by by_cases h : 0 < t.1 <;> simp [h]
      map_smul' := fun r c ↦ funext fun t ↦ by by_cases h : 0 < t.1 <;> simp [h] }
  let G : Module.End K (Fin m → W) := LinearMap.piMap (fun _ : Fin m ↦ g)
  have hΦS : ∀ c, Φ (S c) = eM (Φ c) := hΦe
  have hΦG : ∀ c, Φ (G c) = xM (Φ c) := hΦx
  have hSG : Commute S G := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro c; funext t
    change (if h : 0 < t.1 then g (c ⟨t.1 - 1, by omega⟩) else 0) =
      g (if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0)
    by_cases h : 0 < t.1 <;> simp [h]
  have hSpow : ∀ (j : ℕ) (c : Fin m → W) (t : Fin m),
      (S ^ j) c t = if h : j ≤ t.1 then c ⟨t.1 - j, by omega⟩ else 0 := fun j ↦ by
    induction j with
    | zero => intro c t; simp
    | succ j ihj =>
      intro c t
      rw [pow_succ', Module.End.mul_apply]
      change (if h : 0 < t.1 then (S ^ j) c ⟨t.1 - 1, by omega⟩ else 0) = _
      by_cases ht0 : 0 < t.1
      · simp only [ht0, ↓reduceDIte, ihj]
        by_cases hj : j + 1 ≤ t.1
        · have hj1 : j ≤ t.1 - 1 := by omega
          simp only [hj, hj1, ↓reduceDIte]
          exact congrArg c (Fin.ext (by dsimp only; omega))
        · have hj1 : ¬ j ≤ t.1 - 1 := by omega
          simp only [hj, hj1, ↓reduceDIte]
      · have hj : ¬ j + 1 ≤ t.1 := by omega
        simp only [ht0, hj, ↓reduceDIte]
  have hSm : S ^ m = 0 := by
    apply LinearMap.ext; intro c; funext t
    rw [hSpow]; have hnot : ¬ m ≤ t.1 := by omega
    simp [hnot]
  have heM_pow : ∀ (j : ℕ) (c : Fin m → W), Φ ((S ^ j) c) = (eM ^ j) (Φ c) := fun j ↦ by
    induction j with
    | zero => intro c; simp
    | succ j ihj =>
      intro c
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hΦS, ihj]
  have heMm : eM ^ m = 0 := by
    apply LinearMap.ext; intro v
    have h1 := heM_pow m (Φ.symm v)
    rw [hSm, LinearMap.zero_apply, map_zero, Φ.apply_symm_apply] at h1
    exact h1.symm
  -- `U = 1 + eM * Q` is a unit commuting with `eM`.
  let U : Module.End K M := 1 + eM * Q
  let N : Module.End K M := -(eM * Q)
  have hNe : Commute N eM := by
    have : Commute (eM * Q) eM := (Commute.refl eM).mul_left hQe
    exact this.neg_left
  have hUe : Commute U eM := (Commute.one_left eM).add_left ((Commute.refl eM).mul_left hQe)
  have hNm : N ^ m = 0 := by
    have h1 : (eM * Q) ^ m = eM ^ m * Q ^ m := hQe.symm.mul_pow m
    rw [show N = (-1 : K) • (eM * Q) by simp [N], smul_pow, h1, heMm, zero_mul, smul_zero]
  let V : Module.End K M := ∑ r ∈ Finset.range m, N ^ r
  have hUV : U * V = 1 := by
    have hU_eq : U = 1 - N := by simp [U, N]
    rw [hU_eq, show (1 - N) * V = V - N * V by rw [sub_mul, one_mul]]
    have htele : ∀ n : ℕ, (∑ r ∈ Finset.range n, N ^ r) - N * (∑ r ∈ Finset.range n, N ^ r) =
        1 - N ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, mul_add, ← pow_succ']
        have h1 : (∑ r ∈ Finset.range n, N ^ r) + N ^ n -
            (N * ∑ r ∈ Finset.range n, N ^ r + N ^ (n + 1)) =
            ((∑ r ∈ Finset.range n, N ^ r) - N * ∑ r ∈ Finset.range n, N ^ r) +
              (N ^ n - N ^ (n + 1)) := by abel
        rw [h1, ihn]; abel
    rw [htele m, hNm, sub_zero]
  have hVU : V * U = 1 := by
    have hcommV : Commute N V := Commute.sum_right _ _ _ fun r _ ↦ Commute.pow_right rfl r
    have hcommUV : Commute U V := by
      rw [show U = 1 - N by simp [U, N]]
      exact (Commute.one_left V).sub_left hcommV
    rw [← hcommUV.eq, hUV]
  have hUV_comm : Commute U V := by rw [Commute, SemiconjBy, hUV, hVU]
  -- `ker DM = ker eM` and `range (DM^j) = range (eM^j)`, so `BottomLayer DM c ≃ₗ BottomLayer eM c`.
  have hDM_U : DM = U * eM := by rw [hDM]; exact hUe.eq.symm
  have hker_eq : LinearMap.ker DM = LinearMap.ker eM := by
    ext v; simp only [LinearMap.mem_ker, hDM_U, Module.End.mul_apply]
    constructor
    · intro h0
      have h1 := congrArg V h0
      rw [← Module.End.mul_apply, hVU, Module.End.one_apply, map_zero] at h1
      exact h1
    · intro h0; rw [h0, map_zero]
  have hrng_eq : ∀ j : ℕ, LinearMap.range (DM ^ j) = LinearMap.range (eM ^ j) := fun j ↦ by
    have hpow : DM ^ j = eM ^ j * U ^ j := by rw [hDM]; exact hUe.symm.mul_pow j
    rw [hpow]
    ext v; simp only [LinearMap.mem_range, Module.End.mul_apply]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨(U ^ j) w, rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨(V ^ j) w, ?_⟩
      rw [← Module.End.mul_apply (U ^ j) (V ^ j), ← hUV_comm.mul_pow, hUV, one_pow,
        Module.End.one_apply]
  have heM_xM : Commute eM xM := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
    have h1 := congrArg Φ (LinearMap.congr_fun hSG.eq (Φ.symm v))
    simp only [Module.End.mul_apply] at h1 ⊢
    rw [hΦS, hΦG, hΦG, hΦS, Φ.apply_symm_apply] at h1
    exact h1
  have hbl_DM_eM : ∀ c : ℕ, ∃ e : BottomLayer DM c ≃ₗ[K] BottomLayer eM c,
      ∀ z, e (bottomLayerMap DM xM hcomm c z) = bottomLayerMap eM xM heM_xM c (e z) := by
    intro c
    have hnum : layerNum DM c = layerNum eM c := by simp [layerNum, hker_eq, hrng_eq]
    let eNum : layerNum DM c ≃ₗ[K] layerNum eM c := LinearEquiv.ofEq _ _ hnum
    have hden : (layerDen DM c).map eNum.toLinearMap = layerDen eM c := by
      ext ⟨v, hv⟩
      constructor
      · rintro ⟨⟨w, hw⟩, hmem, heq⟩
        have hvw : w = v := congrArg Subtype.val heq; subst hvw
        exact ⟨by rw [← hker_eq]; exact hmem.1, by rw [← hrng_eq c]; exact hmem.2⟩
      · intro hmem
        refine ⟨⟨v, by rw [hnum]; exact hv⟩,
          ⟨by rw [hker_eq]; exact hmem.1, by rw [hrng_eq c]; exact hmem.2⟩, rfl⟩
    let eQ' : BottomLayer DM c ≃ₗ[K] BottomLayer eM c :=
      Submodule.Quotient.equiv (layerDen DM c) (layerDen eM c) eNum hden
    refine ⟨eQ', fun z ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    rfl
  -- Compute `BottomLayer S c` for every `c ≥ 1`.
  have hkerS : ∀ x : Fin m → W, x ∈ LinearMap.ker S ↔ ∀ t : Fin m, t.1 + 1 < m → x t = 0 := by
    intro x
    rw [LinearMap.mem_ker]
    constructor
    · intro h0 t ht
      have h := congrFun h0 ⟨t.1 + 1, ht⟩
      simp only [S, LinearMap.coe_mk, AddHom.coe_mk, show 0 < t.1 + 1 by omega, ↓reduceDIte,
        Nat.add_sub_cancel, Pi.zero_apply] at h
      exact h
    · intro hx; funext t
      change (if h : 0 < t.1 then x ⟨t.1 - 1, by omega⟩ else 0) = 0
      split_ifs with h
      · exact hx ⟨t.1 - 1, by omega⟩ (by dsimp only; omega)
      · rfl
  have hrngS : ∀ (j : ℕ) (x : Fin m → W),
      x ∈ LinearMap.range (S ^ j) ↔ ∀ t : Fin m, t.1 < j → x t = 0 := by
    intro j x
    constructor
    · rintro ⟨c, rfl⟩ t ht
      rw [hSpow]; simp [not_le.mpr ht]
    · intro hx
      refine ⟨fun t ↦ if h : t.1 + j < m then x ⟨t.1 + j, h⟩ else 0, ?_⟩
      funext t
      rw [hSpow]
      by_cases hj : j ≤ t.1
      · simp only [hj, ↓reduceDIte, Nat.sub_add_cancel hj, t.2]
      · simp only [hj, ↓reduceDIte]
        exact (hx t (by omega)).symm
  have hsub_ne : ∀ c : ℕ, 1 ≤ c → c ≠ m → Subsingleton (BottomLayer S c) := by
    intro c hc1 hcm
    refine ⟨fun a b ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu⟩, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv⟩, rfl⟩
    rw [Submodule.Quotient.eq]
    change u - v ∈ LinearMap.ker S ⊓ LinearMap.range (S ^ c)
    refine ⟨Submodule.sub_mem _ hu.1 hv.1, ?_⟩
    by_cases hlt : c < m
    · change u - v ∈ LinearMap.range (S ^ c)
      rw [hrngS]
      intro t ht
      have hmem := (hkerS (u - v)).mp (Submodule.sub_mem _ hu.1 hv.1)
      exact hmem t (by omega)
    · have hu0 : u = 0 := by
        have := (hrngS (c - 1) u).mp hu.2
        funext t; exact this t (by omega)
      have hv0 : v = 0 := by
        have := (hrngS (c - 1) v).mp hv.2
        funext t; exact this t (by omega)
      rw [hu0, hv0, sub_self]; exact zero_mem _
  have hbl_m : ∃ e : BottomLayer S m ≃ₗ[K] W,
      ∀ z, e (bottomLayerMap S G hSG m z) = g (e z) := by
    have hden_bot : layerDen S m = ⊥ := by
      ext ⟨u, hu⟩
      simp only [layerDen, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
        Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_inf, hSm, LinearMap.range_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨zero_mem _, rfl⟩⟩
    let lastIdx : Fin m := ⟨m - 1, by omega⟩
    have hsingle_mem : ∀ w : W, Pi.single lastIdx w ∈ layerNum S m := fun w ↦
      Submodule.mem_inf.mpr
        ⟨(hkerS _).mpr fun t ht ↦ Pi.single_eq_of_ne (M := fun _ : Fin m ↦ W)
          (show t ≠ lastIdx from fun h ↦ by
            have := congrArg Fin.val h; dsimp [lastIdx] at this; omega) w,
        (hrngS (m - 1) _).mpr fun t ht ↦ Pi.single_eq_of_ne (M := fun _ : Fin m ↦ W)
          (show t ≠ lastIdx from fun h ↦ by
            have := congrArg Fin.val h; dsimp [lastIdx] at this; omega) w⟩
    let eNumW : layerNum S m ≃ₗ[K] W :=
      LinearEquiv.ofLinearMap
        { toFun := fun u ↦ u.1 lastIdx
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        { toFun := fun w ↦ ⟨Pi.single lastIdx w, hsingle_mem w⟩
          map_add' := fun w₁ w₂ ↦ Subtype.ext (by simp [Pi.single_add])
          map_smul' := fun r w ↦ Subtype.ext (by simp [Pi.single_smul]) }
        (LinearMap.ext fun w ↦ by simp)
        (LinearMap.ext fun ⟨u, hu⟩ ↦ Subtype.ext <| funext fun t ↦ by
          change Pi.single (M := fun _ : Fin m ↦ W) lastIdx (u lastIdx) t = u t
          by_cases ht : t = lastIdx
          · subst ht; simp
          · rw [Pi.single_eq_of_ne ht]
            have hlt : t.1 + 1 < m := by
              have hne : t.1 ≠ m - 1 := fun h ↦ ht (Fin.ext h)
              omega
            exact ((hkerS u).mp hu.1 t hlt).symm)
    let eQ : BottomLayer S m ≃ₗ[K] W := (Submodule.quotEquivOfEqBot _ hden_bot).trans eNumW
    refine ⟨eQ, fun z ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨u, hu⟩, rfl⟩
    rfl
  -- Assemble both conclusions.
  have hbl_DM_S : ∀ c : ℕ, ∃ e : BottomLayer DM c ≃ₗ[K] BottomLayer S c,
      ∀ z, e (bottomLayerMap DM xM hcomm c z) = bottomLayerMap S G hSG c (e z) := fun c ↦ by
    obtain ⟨e1, he1⟩ := hbl_DM_eM c
    let e2 : BottomLayer S c ≃ₗ[K] BottomLayer eM c := bottomLayerEquiv S eM Φ hΦe c
    refine ⟨e1.trans e2.symm, fun z ↦ ?_⟩
    simp only [LinearEquiv.trans_apply]
    rw [he1 z]
    apply e2.injective
    rw [e2.apply_symm_apply]
    have hmap := bottomLayerEquiv_map hSG heM_xM Φ hΦe hΦx c (e2.symm (e1 z))
    rw [e2.apply_symm_apply] at hmap
    exact hmap.symm
  constructor
  · intro c
    obtain ⟨e, he⟩ := hbl_DM_S (p - 1)
    have _ : Subsingleton (BottomLayer S (p - 1)) := hsub_ne (p - 1) (by omega) (by omega)
    rw [blockCount_conj' _ _ e he c]
    exact blockCount_of_subsingleton _ c
  · rw [sdimSP, Finset.sum_eq_single m]
    · obtain ⟨e1, he1⟩ := hbl_DM_S m
      obtain ⟨e2, he2⟩ := hbl_m
      have hs1 : sdim p (bottomLayerMap DM xM hcomm m) = sdim p g :=
        OddPBarrier.sdim_conj p _ _ (e1.trans e2) fun z ↦ by
          simp only [LinearEquiv.trans_apply, he1, he2]
      have hsx : sdim p xM = (m : ZMod p) * sdim p g := by
        rw [← OddPBarrier.sdim_conj p G xM Φ hΦx, sdim_piMap p _ (fun _ ↦ hg)]
        simp
      have hsdim_even : sdimNat p m = -(m : ZMod p) := by
        rw [sdimNat, pow_succ, hmev.neg_one_pow]; ring
      rw [hs1, hsdim_even, hsx]; ring
    · intro c hc hcm
      rw [Finset.mem_Icc] at hc
      obtain ⟨e, he⟩ := hbl_DM_S c
      have _ : Subsingleton (BottomLayer S c) := hsub_ne c hc.1 hcm
      have h0 : sdim p (bottomLayerMap DM xM hcomm c) = 0 := by
        rw [OddPBarrier.sdim_conj p _ _ e he]
        simp [sdim, Module.finrank_zero_of_subsingleton]
      rw [h0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot

/-- Tail sum `∑_{j=0}^{p-3} ((j+2)!)⁻¹ e^j` in `hookU = 1 + e * hookUTail`. -/
private noncomputable def hookUTail (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : Module.End K (⋀[K]^p (A × A)) :=
  ∑ j ∈ Finset.range (p - 2), (((j + 2).factorial : K)⁻¹) • (derivationExt p (hookE K A)) ^ j

omit [FiniteDimensional K A] in
private lemma hookU_eq_one_add_mul (p : ℕ) (hp2 : 2 ≤ p) :
    hookU K A p = 1 + derivationExt p (hookE K A) * hookUTail K A p := by
  have hr : p - 1 = (p - 2) + 1 := by omega
  rw [hookU, hr, Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul]
  rw [add_comm]
  congr 1
  simp only [hookUTail, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, ← pow_succ']

omit [FiniteDimensional K A] in
private lemma hookE_pow_p_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] :
    derivationExt p (hookE K A) ^ p = 0 := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
  rw [derivationExt_pow_of_sq_zero p (hook_sl2_base (K := K) (A := A)).2.2.2.1 p]
  have hp0 : ((p.factorial : ℕ) : K) = 0 :=
    (CharP.cast_eq_zero_iff K p p.factorial).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl)
  rw [hp0, zero_smul]

omit [FiniteDimensional K A] in
private lemma hookE_mul_extE_eq_zero (p : ℕ) :
    derivationExt p (hookE K A) * extMap p (hookE K A) = 0 := by
  have hE2 := (hook_sl2_base (K := K) (A := A)).2.2.2.1
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, Module.End.mul_apply, extMap,
    exteriorPower.map_apply_ιMulti, derivationExt_ιMulti, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have h0 : hookE K A ((hookE K A ∘ v) t) = 0 := by
    change (hookE K A ^ 2) (v t) = 0; rw [hE2]; rfl
  exact (exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)

omit [FiniteDimensional K A] in
private lemma extE_mul_hookE_eq_zero (p : ℕ) :
    extMap p (hookE K A) * derivationExt p (hookE K A) = 0 := by
  have hE2 := (hook_sl2_base (K := K) (A := A)).2.2.2.1
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, Module.End.mul_apply, derivationExt_ιMulti,
    map_sum, extMap, exteriorPower.map_apply_ιMulti, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have h0 : (hookE K A ∘ Function.update v t (hookE K A (v t))) t = 0 := by
    simp only [Function.comp_apply, Function.update_self]
    change (hookE K A ^ 2) (v t) = 0; rw [hE2]; rfl
  exact (exteriorPower.ιMulti K p).map_coord_zero t h0

omit [FiniteDimensional K A] in
private lemma extE_sq_eq_zero (p : ℕ) (hp1 : 1 ≤ p) :
    extMap p (hookE K A) ^ 2 = 0 := by
  have hE2 := (hook_sl2_base (K := K) (A := A)).2.2.2.1
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, sq, Module.End.mul_apply, extMap,
    exteriorPower.map_apply_ιMulti, LinearMap.zero_apply]
  have h0 : (hookE K A ∘ hookE K A ∘ v) ⟨0, hp1⟩ = 0 := by
    change (hookE K A ^ 2) (v ⟨0, hp1⟩) = 0; rw [hE2]; rfl
  exact (exteriorPower.ιMulti K p).map_coord_zero ⟨0, hp1⟩ h0

omit [FiniteDimensional K A] in
private lemma hookDP_pow_of_ge_two (p : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ} (hk : 2 ≤ k) :
    (extMap p (1 + hookE K A) - 1) ^ k =
      (derivationExt p (hookE K A) * hookU K A p) ^ k := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  let e := derivationExt p (hookE K A)
  let U := hookU K A p
  let extE := extMap p (hookE K A)
  have hUe : Commute U e :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  have he_ext : e * extE = 0 := hookE_mul_extE_eq_zero p
  have hext_e : extE * e = 0 := extE_mul_hookE_eq_zero p
  have hext2 : extE ^ 2 = 0 := extE_sq_eq_zero p hp1
  have hbase : (extMap p (1 + hookE K A) - 1) ^ 2 = (e * U) ^ 2 := by
    rw [hookDP_decomp p, sq, sq, add_mul, mul_add, mul_add]
    have h1 : e * U * extE = 0 := by rw [← hUe.eq, mul_assoc, he_ext, mul_zero]
    have h2 : extE * (e * U) = 0 := by rw [← mul_assoc, hext_e, zero_mul]
    have h3 : extE * extE = 0 := by rw [← sq]; exact hext2
    rw [h1, h2, h3, add_zero, add_zero, add_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => exact hbase
  | succ m ihm =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ', pow_succ', ihm]
    conv_lhs => rw [hookDP_decomp p]
    rw [add_mul]
    have hzero : extE * (e * U) ^ (2 + m) = 0 := by
      rw [show 2 + m = (1 + m) + 1 by omega, pow_succ', ← mul_assoc, ← mul_assoc, hext_e, zero_mul,
        zero_mul]
    rw [hzero, add_zero]

omit [FiniteDimensional K A] in
private lemma hookDP_pow_of_extE_zero (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    {v : ⋀[K]^p (A × A)} (hv : extMap p (hookE K A) v = 0) :
    ((extMap p (1 + hookE K A) - 1) ^ k) v =
      ((derivationExt p (hookE K A) * hookU K A p) ^ k) v := by
  match k with
  | 0 => rfl
  | 1 => rw [pow_one, pow_one, hookDP_decomp p, LinearMap.add_apply, hv, add_zero]
  | k + 2 => rw [hookDP_pow_of_ge_two p (by omega)]

omit [FiniteDimensional K A] in
private lemma hookU_pow_of_e_zero (p : ℕ) (hp2 : 2 ≤ p) (n : ℕ) {v : ⋀[K]^p (A × A)}
    (hv : derivationExt p (hookE K A) v = 0) :
    (hookU K A p ^ n) v = v := by
  have hcomm : Commute (derivationExt p (hookE K A)) (hookUTail K A p) :=
    Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right rfl j).smul_right _
  have h1 : hookU K A p v = v := by
    rw [hookU_eq_one_add_mul p hp2, LinearMap.add_apply, Module.End.one_apply, hcomm.eq,
      Module.End.mul_apply, hv, map_zero, add_zero]
  induction n with
  | zero => rfl
  | succ n ihn => rw [pow_succ', Module.End.mul_apply, ihn, h1]

omit [FiniteDimensional K A] in
private lemma hookDP_pow_p_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p) :
    (extMap p (1 + hookE K A) - 1) ^ (p - 1) = derivationExt p (hookE K A) ^ (p - 1) := by
  let e := derivationExt p (hookE K A)
  let U := hookU K A p
  have hUe : Commute U e :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  have hep : e ^ p = 0 := hookE_pow_p_eq_zero p
  rw [hookDP_pow_of_ge_two p (by omega), hUe.symm.mul_pow (p - 1)]
  have hmul : ∀ n : ℕ, e ^ (p - 1) * U ^ n = e ^ (p - 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, ← mul_assoc, ihn, show U = 1 + e * hookUTail K A p from
        hookU_eq_one_add_mul p (by omega), mul_add, mul_one,
        ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hep, zero_mul, add_zero]
  exact hmul (p - 1)

omit [FiniteDimensional K A] in
private lemma hookDP_pow_p_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p) :
    (extMap p (1 + hookE K A) - 1) ^ p = 0 := by
  let e := derivationExt p (hookE K A)
  have hUe : Commute (hookU K A p) e :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  have hsplit : (extMap p (1 + hookE K A) - 1) ^ p =
      (extMap p (1 + hookE K A) - 1) * (extMap p (1 + hookE K A) - 1) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [hsplit, hookDP_pow_p_sub_one p hp3, hookDP_decomp p,
    add_mul, ← hUe.eq, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p),
    hookE_pow_p_eq_zero p, mul_zero, zero_add]
  rw [show p - 1 = (p - 2) + 1 by omega, pow_succ', ← mul_assoc, extE_mul_hookE_eq_zero p, zero_mul]

/-- Helper: opaque-type builder of the Jordan chain equivalence `Φ : (Fin m → W) ≃ₗ[K] Tk`
on a non-top Casimir eigenspace (keeps `exteriorPower` out of scope for fast elaboration). -/
private lemma hook_nontop_chain_build {Tk : Type*} [AddCommGroup Tk] [Module K Tk]
    (p k0 : ℕ) [Fact p.Prime] [CharP K p] (hk1 : 2 ≤ k0) (hk2 : k0 ≤ (p - 1) / 2)
    (hp3 : 3 ≤ p) (ek fk xk : Module.End K Tk)
    (π : Fin (p + 1) → Module.End K Tk)
    (hπ_sum : ∀ z : Tk, ∑ i : Fin (p + 1), π i z = z)
    (hπ_idem : ∀ (i : Fin (p + 1)) (z : Tk), π i (π i z) = π i z)
    (hπ_orth : ∀ (i j : Fin (p + 1)), i ≠ j → ∀ z : Tk, π i (π j z) = 0)
    (hπ_zero_lo : ∀ i : Fin (p + 1), i.1 < k0 → π i = 0)
    (hπ_zero_hi : ∀ i : Fin (p + 1), p - k0 < i.1 → π i = 0)
    (he_maps : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (z : Tk),
      π i z = z → π ⟨i.1 + 1, by omega⟩ (ek z) = ek z)
    (hf_maps : ∀ (i : Fin (p + 1)) (hi : 0 < i.1) (z : Tk),
      π i z = z → π ⟨i.1 - 1, by omega⟩ (fk z) = fk z)
    (hx_comm_e : Commute xk ek)
    (hx_comm_π : ∀ i : Fin (p + 1), Commute xk (π i))
    (lam : ℕ → K)
    (hlam_ne : ∀ i : ℕ, k0 ≤ i → i < p - k0 → lam i ≠ 0)
    (hfe_W : ∀ (i : Fin (p + 1)) (z : Tk), π i z = z → (4 : K) • fk (ek z) = lam i.1 • z)
    (hef_W : ∀ (i : Fin (p + 1)), 0 < i.1 → ∀ (z : Tk),
      π i z = z → (4 : K) • ek (fk z) = lam (i.1 - 1) • z) :
    let m : ℕ := p - 2 * k0 + 1
    let idxK : Fin (p + 1) := ⟨k0, by omega⟩
    let W : Submodule K Tk := LinearMap.range (π idxK)
    have hW_inv : ∀ w ∈ W, xk w ∈ W := by
      rintro _ ⟨v, rfl⟩
      exact ⟨xk v, LinearMap.congr_fun (hx_comm_π idxK).eq.symm v⟩
    ∃ Φ : (Fin m → W) ≃ₗ[K] Tk,
      (∀ c, Φ (LinearMap.piMap (fun _ : Fin m ↦ xk.restrict hW_inv) c) = xk (Φ c)) ∧
      (∀ c, Φ (fun t : Fin m ↦ if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0) = ek (Φ c)) := by
  intro m idxK W hW_inv
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  let g : Module.End K W := xk.restrict hW_inv
  have hek_pow_mem : ∀ (t : ℕ) (ht : t < m) (w : W),
      π ⟨k0 + t, by dsimp [m] at ht; omega⟩ ((ek ^ t) w.1) = (ek ^ t) w.1 := fun t ↦ by
    induction t with
    | zero =>
      intro _ w
      rcases w.2 with ⟨v, hv⟩
      rw [pow_zero, Module.End.one_apply, ← hv]
      exact hπ_idem idxK v
    | succ t iht =>
      intro ht w
      rw [pow_succ', Module.End.mul_apply]
      have hprev := iht (by omega) w
      have hmap := he_maps ⟨k0 + t, by dsimp [m] at ht; omega⟩
        (by dsimp only; dsimp [m] at ht; omega) _ hprev
      have hidx : (⟨k0 + t + 1, by dsimp [m] at ht; omega⟩ : Fin (p + 1)) =
          ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [hidx] at hmap
  have hek_top_zero : ∀ w : W, (ek ^ m) w.1 = 0 := fun w ↦ by
    have hprev := hek_pow_mem (m - 1) (by omega) w
    have h1 : π ⟨p - k0 + 1, by omega⟩ (ek ((ek ^ (m - 1)) w.1)) = ek ((ek ^ (m - 1)) w.1) := by
      have hmap := he_maps ⟨k0 + (m - 1), by dsimp [m]; omega⟩
        (by dsimp only; dsimp [m]; omega) _ hprev
      have hidx : (⟨k0 + (m - 1) + 1, by dsimp [m]; omega⟩ : Fin (p + 1)) =
          ⟨p - k0 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
      rwa [hidx] at hmap
    have heq : (ek ^ m) w.1 = ek ((ek ^ (m - 1)) w.1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ', Module.End.mul_apply]
    rw [heq, ← h1, hπ_zero_hi ⟨p - k0 + 1, by omega⟩ (by dsimp only; omega), LinearMap.zero_apply]
  let fInv : ℕ → Module.End K Tk :=
    Nat.rec 1 (fun t acc ↦ ((4 : K) * (lam (k0 + t))⁻¹) • (acc * fk))
  have hfInv_zero : fInv 0 = 1 := rfl
  have hfInv_succ : ∀ t, fInv (t + 1) = ((4 : K) * (lam (k0 + t))⁻¹) • (fInv t * fk) := fun _ ↦ rfl
  have hfInv_left : ∀ (t : ℕ) (ht : t < m) (w : W), fInv t ((ek ^ t) w.1) = w.1 := fun t ↦ by
    induction t with
    | zero => intro _ w; rw [hfInv_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
    | succ t iht =>
      intro ht w
      rw [hfInv_succ, LinearMap.smul_apply, Module.End.mul_apply, pow_succ', Module.End.mul_apply,
        ← map_smul, mul_comm (4 : K), ← smul_smul]
      have hmem := hek_pow_mem t (by omega) w
      rw [hfe_W ⟨k0 + t, by dsimp [m] at ht; omega⟩ _ hmem, smul_smul,
        inv_mul_cancel₀ (hlam_ne (k0 + t) (by omega) (by dsimp [m] at ht; omega)), one_smul]
      exact iht (by omega) w
  have hfInv_mem : ∀ (t : ℕ) (ht : t < m) (z : Tk),
      π ⟨k0 + t, by dsimp [m] at ht; omega⟩ z = z → fInv t z ∈ W := fun t ↦ by
    induction t with
    | zero => intro _ z hz; exact ⟨z, hz⟩
    | succ t iht =>
      intro ht z hz
      rw [hfInv_succ, LinearMap.smul_apply, Module.End.mul_apply]
      refine Submodule.smul_mem W _ (iht (by omega) (fk z) ?_)
      have hmap := hf_maps ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩
        (by dsimp only; omega) z hz
      have hidx : (⟨k0 + (t + 1) - 1, by dsimp [m] at ht; omega⟩ : Fin (p + 1)) =
          ⟨k0 + t, by dsimp [m] at ht; omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [hidx] at hmap
  have hfInv_right : ∀ (t : ℕ) (ht : t < m) (z : Tk),
      π ⟨k0 + t, by dsimp [m] at ht; omega⟩ z = z → (ek ^ t) (fInv t z) = z := fun t ↦ by
    induction t with
    | zero => intro _ z _; rw [hfInv_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
    | succ t iht =>
      intro ht z hz
      rw [hfInv_succ, LinearMap.smul_apply, Module.End.mul_apply, map_smul, pow_succ',
        Module.End.mul_apply]
      have hfz : π ⟨k0 + t, by dsimp [m] at ht; omega⟩ (fk z) = fk z := by
        have hmap := hf_maps ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩
          (by dsimp only; omega) z hz
        have hidx : (⟨k0 + (t + 1) - 1, by dsimp [m] at ht; omega⟩ : Fin (p + 1)) =
            ⟨k0 + t, by dsimp [m] at ht; omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [hidx] at hmap
      rw [iht (by omega) (fk z) hfz, mul_comm (4 : K), ← smul_smul]
      rw [hef_W ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩ (by dsimp only; omega) z hz]
      have hsub : k0 + (t + 1) - 1 = k0 + t := by omega
      rw [hsub, smul_smul, inv_mul_cancel₀ (hlam_ne (k0 + t) (by omega)
        (by dsimp [m] at ht; omega)), one_smul]
  let toF : (Fin m → W) →ₗ[K] Tk :=
    { toFun := fun c ↦ ∑ t : Fin m, (ek ^ t.1) (c t).1
      map_add' := fun c₁ c₂ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [map_smul, Finset.smul_sum] }
  let invF : Tk →ₗ[K] (Fin m → W) :=
    { toFun := fun z t ↦
        ⟨fInv t.1 (π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ z),
          hfInv_mem t.1 t.2 _ (hπ_idem _ z)⟩
      map_add' := fun z₁ z₂ ↦ funext fun t ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun r z ↦ funext fun t ↦ Subtype.ext (by simp [map_smul]) }
  let Φ : (Fin m → W) ≃ₗ[K] Tk := LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hterm : ∀ t : Fin m,
          (ek ^ t.1) (fInv t.1 (π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ z)) =
            π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ z := fun t ↦
        hfInv_right t.1 t.2 _ (hπ_idem _ z)
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
      conv_rhs => rw [← hπ_sum z]
      refine Finset.sum_bij_ne_zero (fun t _ _ ↦ ⟨k0 + t.1, by dsimp [m] at t; omega⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun t₁ _ _ t₂ _ _ heq ↦ Fin.ext (by
          have := congrArg Fin.val heq; dsimp only at this; omega))
        (fun i _ hi_ne ↦ by
          have hi1 : k0 ≤ i.1 := by
            by_contra hlt; push Not at hlt
            exact hi_ne (by rw [hπ_zero_lo i hlt]; rfl)
          have hi2 : i.1 ≤ p - k0 := by
            by_contra hgt; push Not at hgt
            exact hi_ne (by rw [hπ_zero_hi i hgt]; rfl)
          refine ⟨⟨i.1 - k0, by dsimp [m]; omega⟩, Finset.mem_univ _, ?_,
            Fin.ext (by dsimp only; omega)⟩
          have hidx : (⟨k0 + (i.1 - k0), by omega⟩ : Fin (p + 1)) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx])
        (fun _ _ _ ↦ rfl))
    (LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext <| by
      change fInv t.1 (π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ (∑ s : Fin m, (ek ^ s.1) (c s).1)) =
        (c t).1
      rw [map_sum, map_sum, Finset.sum_eq_single t]
      · rw [hek_pow_mem t.1 t.2 (c t), hfInv_left t.1 t.2 (c t)]
      · intro s _ hst
        have hne : (⟨k0 + t.1, by dsimp [m] at t; omega⟩ : Fin (p + 1)) ≠
            ⟨k0 + s.1, by dsimp [m] at s; omega⟩ := fun h ↦
          hst (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)).symm
        have h0 : π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ ((ek ^ s.1) (c s).1) = 0 := by
          rw [← hek_pow_mem s.1 s.2 (c s)]
          exact hπ_orth _ _ hne _
        rw [h0, map_zero]
      · intro hm; exact (hm (Finset.mem_univ t)).elim)
  refine ⟨Φ, fun c ↦ ?_, fun c ↦ ?_⟩
  · change ∑ t : Fin m, (ek ^ t.1) (g (c t)).1 = xk (∑ t : Fin m, (ek ^ t.1) (c t).1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact LinearMap.congr_fun (hx_comm_e.pow_right t.1).eq.symm (c t).1
  · change ∑ t : Fin m, (ek ^ t.1) (if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0 : W).1 =
      ek (∑ s : Fin m, (ek ^ s.1) (c s).1)
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
    simp only [lt_irrefl, ↓reduceDIte, ZeroMemClass.coe_zero, map_zero, zero_add]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
    have hlast : ek ((ek ^ (m - 1)) (c ⟨m - 1, by omega⟩).1) = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact hek_top_zero _
    rw [hlast, zero_add]
    refine Finset.sum_bij (fun t _ ↦ (⟨t.1 - 1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t.1 := Nat.pos_of_ne_zero fun h ↦
        (Finset.ne_of_mem_erase ht) (Fin.ext h)
      exact Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : 0 < t₁.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.ne_of_mem_erase ht₁) (Fin.ext h)
      have h2 : 0 < t₂.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.ne_of_mem_erase ht₂) (Fin.ext h)
      have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
    · intro s hs
      have hlt : s.1 + 1 < m := by
        have hne : s.1 ≠ m - 1 := fun h ↦ (Finset.ne_of_mem_erase hs) (Fin.ext h)
        omega
      exact ⟨⟨s.1 + 1, hlt⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩,
        Fin.ext (by simp)⟩
    · intro t ht
      have ht0 : 0 < t.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.ne_of_mem_erase ht) (Fin.ext h)
      simp only [ht0, ↓reduceDIte]
      rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel ht0]

/-- Helper: opaque-type wrapper combining `hook_nontop_chain_build` and `hook_chain_sdimSP`
so `hook_nontop_summand` never elaborates `Fin m → W` or `sdimSP` over `exteriorPower`. -/
private lemma hook_nontop_abstract {Tk : Type*} [AddCommGroup Tk] [Module K Tk]
    [FiniteDimensional K Tk] (p k0 : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (hk1 : 2 ≤ k0) (hk2 : k0 ≤ (p - 1) / 2) (hp3 : 3 ≤ p)
    (ek fk xk Dk : Module.End K Tk) (hxk_unip : IsUnipotent xk) (hcomm : Commute Dk xk)
    (π : Fin (p + 1) → Module.End K Tk)
    (hπ_sum : ∀ z : Tk, ∑ i : Fin (p + 1), π i z = z)
    (hπ_idem : ∀ (i : Fin (p + 1)) (z : Tk), π i (π i z) = π i z)
    (hπ_orth : ∀ (i j : Fin (p + 1)), i ≠ j → ∀ z : Tk, π i (π j z) = 0)
    (hπ_zero_lo : ∀ i : Fin (p + 1), i.1 < k0 → π i = 0)
    (hπ_zero_hi : ∀ i : Fin (p + 1), p - k0 < i.1 → π i = 0)
    (he_maps : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (z : Tk),
      π i z = z → π ⟨i.1 + 1, by omega⟩ (ek z) = ek z)
    (hf_maps : ∀ (i : Fin (p + 1)) (hi : 0 < i.1) (z : Tk),
      π i z = z → π ⟨i.1 - 1, by omega⟩ (fk z) = fk z)
    (hx_comm_e : Commute xk ek)
    (hx_comm_π : ∀ i : Fin (p + 1), Commute xk (π i))
    (Qk : Module.End K Tk) (hQk_comm : Commute Qk ek) (hDk_eq : Dk = ek * (1 + ek * Qk))
    (lam : ℕ → K) (hlam_ne : ∀ i : ℕ, k0 ≤ i → i < p - k0 → lam i ≠ 0)
    (hfe_W : ∀ (i : Fin (p + 1)) (z : Tk), π i z = z → (4 : K) • fk (ek z) = lam i.1 • z)
    (hef_W : ∀ (i : Fin (p + 1)), 0 < i.1 → ∀ (z : Tk),
      π i z = z → (4 : K) • ek (fk z) = lam (i.1 - 1) • z) :
    (∀ c : ℕ, blockCount (bottomLayerMap Dk xk hcomm (p - 1)) c = 0) ∧
    sdimSP p Dk xk hcomm = -sdim p xk := by
  obtain ⟨Φ, hΦx, hΦe⟩ := hook_nontop_chain_build p k0 hk1 hk2 hp3 ek fk xk π
    hπ_sum hπ_idem hπ_orth hπ_zero_lo hπ_zero_hi he_maps hf_maps hx_comm_e hx_comm_π
    lam hlam_ne hfe_W hef_W
  let m : ℕ := p - 2 * k0 + 1
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmp : m < p - 1 := by dsimp [m]; omega
  have hmev : Even m := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t + 1 - k0, by dsimp [m]; omega⟩
  have hg_unip : IsUnipotent (xk.restrict (by
      rintro _ ⟨v, rfl⟩
      exact ⟨xk v, LinearMap.congr_fun (hx_comm_π ⟨k0, by omega⟩).eq.symm v⟩ :
      ∀ w ∈ LinearMap.range (π ⟨k0, by omega⟩), xk w ∈ LinearMap.range (π ⟨k0, by omega⟩))) :=
    isUnipotent_restrict hxk_unip _
  exact hook_chain_sdimSP p m hm2 hmp hmev hg_unip hcomm hQk_comm hDk_eq Φ hΦx hΦe

/-- Helper: concrete setup on a non-top Casimir eigenspace `Tk = ker(C - c(k))`. -/
private lemma hook_nontop_proj_and_D (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)})
    (hD_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      (extMap p (1 + hookE K A) - 1) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))))
    (he_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      derivationExt p (hookE K A) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))))
    (hπ_inv : ∀ (i : Fin (p + 1)), ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      hookProj K A p i v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k)))) :
    let Tk := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p (some k)))
    let ek : Module.End K Tk := (derivationExt p (hookE K A)).restrict he_inv
    let π (i : Fin (p + 1)) : Module.End K Tk := (hookProj K A p i).restrict (hπ_inv i)
    let Dk : Module.End K Tk := (extMap p (1 + hookE K A) - 1).restrict hD_inv
    let Qk : Module.End K Tk :=
      ∑ j ∈ Finset.range (p - 2), (((j + 2).factorial : K)⁻¹) • ek ^ j
    (∀ i : Fin (p + 1), i.1 < k.1 → π i = 0) ∧
    (∀ i : Fin (p + 1), p - k.1 < i.1 → π i = 0) ∧
    Commute Qk ek ∧
    Dk = ek * (1 + ek * Qk) := by
  intro Tk ek π Dk Qk
  have hk_bounds := Finset.mem_Icc.mp k.2
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨t, ht⟩ := hp_odd; omega
  have hCv : ∀ v : Tk, hookCasimir K A p v.1 = hookCasEig K k.1 • v.1 := fun v ↦ by
    have h0 : (hookCasimir K A p - hookCasEig K k.1 • 1) v.1 = 0 := by
      have hv := LinearMap.mem_ker.mp v.2
      simpa [hookCasPoly, Algebra.algebraMap_eq_smul_one] using hv
    exact sub_eq_zero.mp h0
  have hQ_eval_ne : ∀ r : ℕ, r < k.1 → (hookQ K r).eval (hookCasEig K k.1) ≠ 0 := fun r hr ↦ by
    simp only [hookQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
    refine mul_ne_zero (pow_ne_zero 2 (hookCasEig_ne_zero p hp_odd k.2)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro l hl; rw [Finset.mem_Icc] at hl
    exact sub_ne_zero.mpr fun heq ↦ by
      have := hookCasEig_injective p hp_odd k.2 (Finset.mem_Icc.mpr ⟨hl.1, by omega⟩) heq
      omega
  have haeval_eig : ∀ (q : Polynomial K) (v : Tk),
      Polynomial.aeval (hookCasimir K A p) q v.1 = (q.eval (hookCasEig K k.1)) • v.1 := fun q v ↦ by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, ih₁, ih₂]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
      have hpow : ∀ t : ℕ, (hookCasimir K A p ^ t) v.1 = (hookCasEig K k.1 ^ t) • v.1 := fun t ↦ by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', Module.End.mul_apply, iht, map_smul, hCv v, smul_smul, pow_succ]
      rw [hpow n, smul_smul]
  have hπ_zero_lo : ∀ (i : Fin (p + 1)), i.1 < k.1 → π i = 0 := fun i hi ↦ by
    apply LinearMap.ext; intro v; apply Subtype.ext
    have hmem : (π i v).1 ∈ hookW K A p i := hookProj_mem_W p i v.1
    have hidx : (⟨i.1, by omega⟩ : Fin (p + 1)) = i := Fin.ext rfl
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd i.1 (by omega)).1 _
      (hidx.symm ▸ hmem)
    rw [haeval_eig] at h0
    exact (smul_eq_zero.mp h0).resolve_left (hQ_eval_ne i.1 hi)
  have hπ_zero_hi : ∀ (i : Fin (p + 1)), p - k.1 < i.1 → π i = 0 := fun i hi ↦ by
    apply LinearMap.ext; intro v; apply Subtype.ext
    have hmem : (π i v).1 ∈ hookW K A p i := hookProj_mem_W p i v.1
    have hidx : (⟨p - (p - i.1), by omega⟩ : Fin (p + 1)) = i :=
      Fin.ext (by dsimp only; have := i.2; omega)
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd (p - i.1) (by omega)).2 _
      (hidx.symm ▸ hmem)
    rw [hidx, haeval_eig] at h0
    exact (smul_eq_zero.mp h0).resolve_left (hQ_eval_ne (p - i.1) (by omega))
  have hπ_sum : ∀ z : Tk, ∑ i : Fin (p + 1), π i z = z := fun z ↦ Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) z.1
    simpa [LinearMap.coe_sum, Finset.sum_apply, π] using this
  have hextE_zero : ∀ v : Tk, extMap p (hookE K A) v.1 = 0 := fun v ↦ by
    have hv : v.1 = ∑ i : Fin (p + 1), (π i v).1 := by
      rw [← AddSubmonoidClass.coe_finsetSum, hπ_sum v]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi0 : i.1 = 0
    · rw [hπ_zero_lo i (by omega), LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero]
    · exact hookExtE_on_W_pos p i (Nat.pos_of_ne_zero hi0) (hookProj_mem_W p i v.1)
  have hQk_comm : Commute Qk ek := Commute.sum_left _ _ _ fun j _ ↦
    (Commute.pow_left rfl j).smul_left _
  have hDk_eq : Dk = ek * (1 + ek * Qk) := by
    have hpow_val : ∀ (j : ℕ) (w : Tk), ((ek ^ j) w).1 =
        ((derivationExt p (hookE K A)) ^ j) w.1 := fun j ↦ by
      induction j with
      | zero => intro w; rfl
      | succ j ihj =>
        intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact congrArg (derivationExt p (hookE K A)) (ihj w)
    apply LinearMap.ext; intro v; apply Subtype.ext
    change (extMap p (1 + hookE K A) - 1) v.1 = derivationExt p (hookE K A) ((1 + ek * Qk) v).1
    have hQ_val : (Qk v).1 = hookUTail K A p v.1 := by
      simp only [Qk, hookUTail, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hpow_val j v)
    have h1Q : ((1 + ek * Qk) v).1 = hookU K A p v.1 := by
      rw [hookU_eq_one_add_mul p (by omega)]
      change v.1 + derivationExt p (hookE K A) (Qk v).1 =
        v.1 + derivationExt p (hookE K A) (hookUTail K A p v.1)
      rw [hQ_val]
    rw [hookDP_decomp p, LinearMap.add_apply, Module.End.mul_apply, hextE_zero v, add_zero, h1Q]
  exact ⟨hπ_zero_lo, hπ_zero_hi, hQk_comm, hDk_eq⟩

/-- Helper (Phase 3B): each non-top Casimir eigenspace `ker(C - c(k))` (`2 ≤ k ≤ (p - 1) / 2`)
has vanishing `(p - 1)`-th layer and satisfies `sdimSP = -sdim`. -/
private lemma hook_nontop_summand (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K A} (hx : IsUnipotent x) (k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)})
    (hx_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      extMap p (LinearMap.prodMap x x) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))))
    (hD_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))),
      (extMap p (1 + hookE K A) - 1) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p)
        (hookCasPoly K p (some k))))
    (hcomm : Commute ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
      ((extMap p (LinearMap.prodMap x x)).restrict hx_inv)) :
    (∀ c : ℕ, blockCount (bottomLayerMap ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
        ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm (p - 1)) c = 0) ∧
    sdimSP p ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
      ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm =
      -sdim p ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) := by
  have hk_bounds := Finset.mem_Icc.mp k.2
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨t, ht⟩ := hp_odd; omega
  let Tk := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p (some k)))
  have hCv : ∀ v : Tk, hookCasimir K A p v.1 = hookCasEig K k.1 • v.1 := fun v ↦ by
    have h0 : (hookCasimir K A p - hookCasEig K k.1 • 1) v.1 = 0 := by
      have hv := LinearMap.mem_ker.mp v.2
      simpa [hookCasPoly, Algebra.algebraMap_eq_smul_one] using hv
    exact sub_eq_zero.mp h0
  obtain ⟨_, _, _, _, hCe, hCf, _⟩ := hook_sl2_ext (K := K) (A := A) p
  have he_inv : ∀ v ∈ Tk, derivationExt p (hookE K A) v ∈ Tk := fun v hv ↦ by
    rw [LinearMap.mem_ker]; simp only [hookCasPoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
    rw [← Module.End.mul_apply, hCe.eq, Module.End.mul_apply, hCv ⟨v, hv⟩, map_smul]
  have hf_inv : ∀ v ∈ Tk, derivationExt p (hookF K A) v ∈ Tk := fun v hv ↦ by
    rw [LinearMap.mem_ker]; simp only [hookCasPoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
    rw [← Module.End.mul_apply, hCf.eq, Module.End.mul_apply, hCv ⟨v, hv⟩, map_smul]
  have hπ_inv : ∀ i : Fin (p + 1), ∀ v ∈ Tk, hookProj K A p i v ∈ Tk := fun i v hv ↦ by
    have hc := hookProj_commute_of_preserves_W (K := K) (A := A) p
      (hookCasimir_preserves_W (K := K) (A := A) p) i
    rw [LinearMap.mem_ker]; simp only [hookCasPoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
    rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, hCv ⟨v, hv⟩, map_smul]
  let ek : Module.End K Tk := (derivationExt p (hookE K A)).restrict he_inv
  let fk : Module.End K Tk := (derivationExt p (hookF K A)).restrict hf_inv
  let π (i : Fin (p + 1)) : Module.End K Tk := (hookProj K A p i).restrict (hπ_inv i)
  let xk : Module.End K Tk := (extMap p (LinearMap.prodMap x x)).restrict hx_inv
  obtain ⟨hπ_zero_lo, hπ_zero_hi, hQk_comm, hDk_eq⟩ :=
    hook_nontop_proj_and_D p hp_odd k hD_inv he_inv hπ_inv
  have hπ_sum : ∀ z : Tk, ∑ i : Fin (p + 1), π i z = z := fun z ↦ Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) z.1
    simpa [LinearMap.coe_sum, Finset.sum_apply, π] using this
  have hπ_mem_W : ∀ (i : Fin (p + 1)) (z : Tk), π i z = z → z.1 ∈ hookW K A p i := fun i z hz ↦ by
    rw [← hz]; exact hookProj_mem_W p i z.1
  have hxk_comm_e : Commute xk ek := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    have hxE : Commute (hookE K A) (LinearMap.prodMap x x) := by
      rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookE]
    exact LinearMap.congr_fun (commute_derivationExt_extMap p hxE).symm.eq v.1
  have hxk_comm_π : ∀ i : Fin (p + 1), Commute xk (π i) := fun i ↦ by
    have hx_pres : ∀ j : Fin (p + 1), ∀ v ∈ hookW K A p j,
        extMap p (LinearMap.prodMap x x) v ∈ hookW K A p j := by
      rintro j _ ⟨z, rfl⟩
      exact ⟨TensorProduct.map (extMap j.1 x) (extMap (p - j.1) x) z,
        (LinearMap.congr_fun (extProdSummand_naturality x x p j) z).symm⟩
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    exact LinearMap.congr_fun (hookProj_commute_of_preserves_W p hx_pres i).eq v.1
  let lam (i : ℕ) : K := hookCasEig K k.1 - ((4 * i * (i + 1) : ℕ) : K)
  have hlam_ne : ∀ i : ℕ, k.1 ≤ i → i < p - k.1 → lam i ≠ 0 := fun i hi1 hi2 ↦ by
    have h2ne : (2 : K) ≠ 0 := fun h0 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    have h4ne : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
    have hfac : lam i = -((4 : K) * (((i + 1 - k.1 : ℕ) : K) * ((k.1 + i : ℕ) : K))) := by
      simp only [lam, hookCasEig, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ k.1), Nat.cast_sub (by omega : k.1 ≤ i + 1),
        Nat.cast_add, Nat.cast_one]; ring
    rw [hfac]
    have hne1 : ((i + 1 - k.1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff K p (i + 1 - k.1)).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hne2 : ((k.1 + i : ℕ) : K) ≠ 0 := fun h0 ↦ by
      have hdvd := (CharP.cast_eq_zero_iff K p (k.1 + i)).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    exact neg_ne_zero.mpr (mul_ne_zero h4ne (mul_ne_zero hne1 hne2))
  exact hook_nontop_abstract p k.1 hp_odd hk_bounds.1 hk_bounds.2 hp3 ek fk xk
    ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
    (isUnipotent_restrict (isUnipotent_extMap p (isUnipotent_prodMap_self hx) p) hx_inv)
    hcomm π hπ_sum
    (fun i z ↦ Subtype.ext (hookProj_eq_self_of_mem_W p i (hookProj_mem_W p i z.1)))
    (fun i j hij z ↦ Subtype.ext (hookProj_eq_zero_of_mem_W_ne p hij (hookProj_mem_W p j z.1)))
    hπ_zero_lo hπ_zero_hi
    (fun i hi z hz ↦ Subtype.ext (hookProj_eq_self_of_mem_W p _
      (hookE_maps_W p i hi (hπ_mem_W i z hz))))
    (fun i hi z hz ↦ Subtype.ext (hookProj_eq_self_of_mem_W p _
      (hookF_maps_W p i hi (hπ_mem_W i z hz))))
    hxk_comm_e hxk_comm_π _ hQk_comm hDk_eq lam hlam_ne
    (fun i z hz ↦ Subtype.ext <| by
      change (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) z.1) = lam i.1 • z.1
      rw [hook_four_fe_on_W p i (hπ_mem_W i z hz), hCv z, ← sub_smul])
    (fun i hi z hz ↦ Subtype.ext <| by
      change (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) z.1) =
        lam (i.1 - 1) • z.1
      rw [hook_four_ef_on_W p i hi (hπ_mem_W i z hz), hCv z, ← sub_smul]
      congr 1; simp only [lam, Nat.sub_add_cancel hi])

/-- Canonical embedding `Λ^p A ↪ Λ^p(A × A)` onto weight space `W_0` via `inr`. -/
private noncomputable def hookEmbed0 (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : (⋀[K]^p A) →ₗ[K] (⋀[K]^p (A × A)) :=
  exteriorPower.map p (LinearMap.inr K A A)

/-- Canonical embedding `Λ^p A ↪ Λ^p(A × A)` onto weight space `W_p` via `inl`. -/
private noncomputable def hookEmbedP (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : (⋀[K]^p A) →ₗ[K] (⋀[K]^p (A × A)) :=
  exteriorPower.map p (LinearMap.inl K A A)

/-- Canonical linear equivalence `A ≃ₗ[K] Λ^(p - (p - 1)) A` when `1 ≤ p`. -/
private noncomputable def hookιOneEquiv (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) (hp1 : 1 ≤ p) : A ≃ₗ[K] (⋀[K]^(p - (p - 1)) A) :=
  let idx0 : Fin (p - (p - 1)) := ⟨0, by omega⟩
  have hfin_eq : ∀ t : Fin (p - (p - 1)), t = idx0 := fun t ↦ Fin.ext (by dsimp [idx0]; omega)
  let toF : A →ₗ[K] (⋀[K]^(p - (p - 1)) A) :=
    { toFun := fun a ↦ exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ a)
      map_add' := fun a₁ a₂ ↦ by
        have h1 : (fun _ : Fin (p - (p - 1)) ↦ a₁ + a₂) =
            Function.update (fun _ ↦ a₁) idx0 (a₁ + a₂) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        have h2 : Function.update (fun _ : Fin (p - (p - 1)) ↦ a₁) idx0 a₁ = (fun _ ↦ a₁) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        have h3 : Function.update (fun _ : Fin (p - (p - 1)) ↦ a₁) idx0 a₂ = (fun _ ↦ a₂) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        rw [h1, (exteriorPower.ιMulti K (p - (p - 1))).map_update_add, h2, h3]
      map_smul' := fun c a ↦ by
        have h1 : (fun _ : Fin (p - (p - 1)) ↦ c • a) =
            Function.update (fun _ ↦ a) idx0 (c • a) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        have h2 : Function.update (fun _ : Fin (p - (p - 1)) ↦ a) idx0 a = (fun _ ↦ a) :=
          funext fun t ↦ by rw [hfin_eq t, Function.update_self]
        rw [h1, (exteriorPower.ιMulti K (p - (p - 1))).map_update_smul, h2]; rfl }
  let invAlt : AlternatingMap K A A (Fin (p - (p - 1))) :=
    { toFun := fun v ↦ v idx0
      map_update_add' := fun v i x y ↦ by
        rw [hfin_eq i, Function.update_self, Function.update_self, Function.update_self]
      map_update_smul' := fun v i c x ↦ by
        rw [hfin_eq i, Function.update_self, Function.update_self]
      map_eq_zero_of_eq' := fun v i j _ hij ↦ (hij (by rw [hfin_eq i, hfin_eq j])).elim }
  let invF : (⋀[K]^(p - (p - 1)) A) →ₗ[K] A := exteriorPower.alternatingMapLinearEquiv invAlt
  LinearEquiv.ofLinearMap toF invF
    (by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      have hinv : invF (exteriorPower.ιMulti K (p - (p - 1)) v) = v idx0 := by
        simp [invF, invAlt]
      change exteriorPower.ιMulti K (p - (p - 1))
          (fun _ ↦ invF (exteriorPower.ιMulti K (p - (p - 1)) v)) =
        exteriorPower.ιMulti K (p - (p - 1)) v
      rw [hinv]
      congr 1; funext t; rw [hfin_eq t])
    (LinearMap.ext fun a ↦ by
      simp [toF, invF, invAlt])

/-- Canonical embedding `Λ^(p - 1) A ⊗ A ↪ Λ^p(A × A)` onto weight space `W_{p - 1}`. -/
private noncomputable def hookEmbedP1 (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) (hp1 : 1 ≤ p) : ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] (⋀[K]^p (A × A)) :=
  (extProdSummand K A A p ⟨p - 1, by omega⟩).comp
    (TensorProduct.congr (LinearEquiv.refl K (⋀[K]^(p - 1) A))
      (hookιOneEquiv K A p hp1)).toLinearMap

omit [FiniteDimensional K A] in
private lemma hookEmbed0_injective (p : ℕ) : Function.Injective (hookEmbed0 K A p) := by
  refine Function.LeftInverse.injective (g := exteriorPower.map p (LinearMap.snd K A A)) fun ω ↦ ?_
  change (exteriorPower.map p (LinearMap.snd K A A) ∘ₗ exteriorPower.map p (LinearMap.inr K A A))
    ω = ω
  rw [← exteriorPower.map_comp]
  have hcomp : (LinearMap.snd K A A).comp (LinearMap.inr K A A) = LinearMap.id := rfl
  rw [hcomp, exteriorPower.map_id, LinearMap.id_apply]

omit [FiniteDimensional K A] in
private lemma hookEmbedP_injective (p : ℕ) : Function.Injective (hookEmbedP K A p) := by
  refine Function.LeftInverse.injective (g := exteriorPower.map p (LinearMap.fst K A A)) fun ω ↦ ?_
  change (exteriorPower.map p (LinearMap.fst K A A) ∘ₗ exteriorPower.map p (LinearMap.inl K A A))
    ω = ω
  rw [← exteriorPower.map_comp]
  have hcomp : (LinearMap.fst K A A).comp (LinearMap.inl K A A) = LinearMap.id := rfl
  rw [hcomp, exteriorPower.map_id, LinearMap.id_apply]

omit [FiniteDimensional K A] in
private lemma hookEmbed0_range (p : ℕ) :
    LinearMap.range (hookEmbed0 K A p) = hookW K A p ⟨0, Nat.zero_lt_succ p⟩ := by
  have heq_ι : ∀ (u : Fin 0 → A) (w : Fin (p - 0) → A),
      extProdSummand K A A p ⟨0, Nat.zero_lt_succ p⟩
        (exteriorPower.ιMulti K 0 u ⊗ₜ[K] exteriorPower.ιMulti K (p - 0) w) =
      hookEmbed0 K A p (exteriorPower.ιMulti K p w) := fun u w ↦ by
    have h0 : 0 + (p - 0) = p := by omega
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti h0, hookEmbed0,
      exteriorPower.map_apply_ιMulti]
    congr 1; funext t
    have hcast : Fin.cast h0.symm t = Fin.natAdd 0 t := Fin.ext (by simp)
    simp only [Function.comp_apply, hcast, Fin.append_right]
  apply le_antisymm
  · rintro _ ⟨ω, rfl⟩
    have hmem : ω ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K p (M := A))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨w, rfl⟩
      rw [← heq_ι Fin.elim0 w]
      exact ⟨_, rfl⟩
    · rw [map_zero]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · intro v hv
    exact hookW_map_le_of_ιMulti p ⟨0, Nat.zero_lt_succ p⟩ LinearMap.id
      (LinearMap.range (hookEmbed0 K A p))
      (fun u w ↦ ⟨exteriorPower.ιMulti K p w, (heq_ι u w).symm⟩) v hv

omit [FiniteDimensional K A] in
private lemma hookEmbedP_range (p : ℕ) :
    LinearMap.range (hookEmbedP K A p) = hookW K A p ⟨p, Nat.lt_succ_self p⟩ := by
  have heq_ι : ∀ (u : Fin p → A) (w : Fin (p - p) → A),
      extProdSummand K A A p ⟨p, Nat.lt_succ_self p⟩
        (exteriorPower.ιMulti K p u ⊗ₜ[K] exteriorPower.ιMulti K (p - p) w) =
      hookEmbedP K A p (exteriorPower.ιMulti K p u) := fun u w ↦ by
    have h0 : p + (p - p) = p := by omega
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti h0, hookEmbedP,
      exteriorPower.map_apply_ιMulti]
    congr 1; funext t
    have hcast : Fin.cast h0.symm t = Fin.castAdd (p - p) t := Fin.ext rfl
    simp only [Function.comp_apply, hcast, Fin.append_left]
  apply le_antisymm
  · rintro _ ⟨ω, rfl⟩
    have hmem : ω ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K p (M := A))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨u, rfl⟩
      rw [← heq_ι u (fun j ↦ (Fin.elim0 (j.cast (Nat.sub_self p))))]
      exact ⟨_, rfl⟩
    · rw [map_zero]; exact zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  · intro v hv
    exact hookW_map_le_of_ιMulti p ⟨p, Nat.lt_succ_self p⟩ LinearMap.id
      (LinearMap.range (hookEmbedP K A p))
      (fun u w ↦ ⟨exteriorPower.ιMulti K p u, (heq_ι u w).symm⟩) v hv

private lemma extProdSummand_injective (p : ℕ) (i : Fin (p + 1)) :
    Function.Injective (extProdSummand K A A p i) := by
  classical
  intro z₁ z₂ h
  let s₁ : ∀ k : Fin (p + 1), (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A) :=
    Pi.single (M := fun k : Fin (p + 1) ↦ (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A)) i z₁
  let s₂ : ∀ k : Fin (p + 1), (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A) :=
    Pi.single (M := fun k : Fin (p + 1) ↦ (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A)) i z₂
  have hsingle : ∀ z, extProdEquiv K A A p
      (Pi.single (M := fun k : Fin (p + 1) ↦ (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A)) i z) =
      extProdSummand K A A p i z := fun z ↦ by
    simp only [extProdEquiv, LinearEquiv.ofBijective_apply, extProdTo, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  have heq : extProdEquiv K A A p s₁ = extProdEquiv K A A p s₂ := by
    rw [hsingle z₁, hsingle z₂, h]
  have hs := congrFun ((extProdEquiv K A A p).injective heq) i
  simpa [s₁, s₂] using hs

private lemma hookEmbedP1_injective (p : ℕ) (hp1 : 1 ≤ p) :
    Function.Injective (hookEmbedP1 K A p hp1) :=
  (extProdSummand_injective p ⟨p - 1, by omega⟩).comp
    (TensorProduct.congr (LinearEquiv.refl K (⋀[K]^(p - 1) A))
      (hookιOneEquiv K A p hp1)).injective

omit [FiniteDimensional K A] in
private lemma hookEmbedP1_range (p : ℕ) (hp1 : 1 ≤ p) :
    LinearMap.range (hookEmbedP1 K A p hp1) = hookW K A p ⟨p - 1, by omega⟩ := by
  rw [hookEmbedP1, hookW, LinearMap.range_comp]
  have htop : LinearMap.range (TensorProduct.congr (LinearEquiv.refl K (⋀[K]^(p - 1) A))
      (hookιOneEquiv K A p hp1)).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (TensorProduct.congr _ _).surjective
  rw [htop, Submodule.map_top]

omit [FiniteDimensional K A] in
private lemma hookEmbed0_equivariant (p : ℕ) (x : Module.End K A) (ω : ⋀[K]^p A) :
    extMap p (LinearMap.prodMap x x) (hookEmbed0 K A p ω) =
      hookEmbed0 K A p (extMap p x ω) := by
  change (exteriorPower.map p (LinearMap.prodMap x x) ∘ₗ
      exteriorPower.map p (LinearMap.inr K A A)) ω =
    (exteriorPower.map p (LinearMap.inr K A A) ∘ₗ exteriorPower.map p x) ω
  rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
  have hcomp : (LinearMap.prodMap x x).comp (LinearMap.inr K A A) =
      (LinearMap.inr K A A).comp x := by apply LinearMap.ext; intro a; simp
  rw [hcomp]

omit [FiniteDimensional K A] in
private lemma hookEmbedP_equivariant (p : ℕ) (x : Module.End K A) (ω : ⋀[K]^p A) :
    extMap p (LinearMap.prodMap x x) (hookEmbedP K A p ω) =
      hookEmbedP K A p (extMap p x ω) := by
  change (exteriorPower.map p (LinearMap.prodMap x x) ∘ₗ
      exteriorPower.map p (LinearMap.inl K A A)) ω =
    (exteriorPower.map p (LinearMap.inl K A A) ∘ₗ exteriorPower.map p x) ω
  rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
  have hcomp : (LinearMap.prodMap x x).comp (LinearMap.inl K A A) =
      (LinearMap.inl K A A).comp x := by apply LinearMap.ext; intro a; simp
  rw [hcomp]

omit [FiniteDimensional K A] in
private lemma hookEmbedP1_equivariant (p : ℕ) (hp1 : 1 ≤ p) (x : Module.End K A)
    (z : (⋀[K]^(p - 1) A) ⊗[K] A) :
    extMap p (LinearMap.prodMap x x) (hookEmbedP1 K A p hp1 z) =
      hookEmbedP1 K A p hp1 (TensorProduct.map (extMap (p - 1) x) x z) := by
  have h1 := LinearMap.congr_fun (extProdSummand_naturality x x p ⟨p - 1, by omega⟩)
    (TensorProduct.congr (LinearEquiv.refl K _) (hookιOneEquiv K A p hp1) z)
  change extMap p (LinearMap.prodMap x x) (hookEmbedP1 K A p hp1 z) = _
  rw [hookEmbedP1, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [show extMap p (LinearMap.prodMap x x) (extProdSummand K A A p ⟨p - 1, by omega⟩ _) =
      extProdSummand K A A p ⟨p - 1, by omega⟩
        (TensorProduct.map (extMap (p - 1) x) (extMap (p - (p - 1)) x)
          (TensorProduct.congr (LinearEquiv.refl K _) (hookιOneEquiv K A p hp1) z)) from h1]
  have heq : (TensorProduct.map (extMap (p - 1) x) (extMap (p - (p - 1)) x)).comp
        (TensorProduct.congr (LinearEquiv.refl K _) (hookιOneEquiv K A p hp1)).toLinearMap =
      (TensorProduct.congr (LinearEquiv.refl K _) (hookιOneEquiv K A p hp1)).toLinearMap.comp
        (TensorProduct.map (extMap (p - 1) x) x) := by
    apply TensorProduct.ext'; intro η a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.map_tmul]
    congr 1
    change exteriorPower.map (p - (p - 1)) x
      (exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ a)) =
      exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ x a)
    rw [exteriorPower.map_apply_ιMulti]; rfl
  exact congrArg (extProdSummand K A A p ⟨p - 1, by omega⟩) (LinearMap.congr_fun heq z)

omit [FiniteDimensional K A] in
private lemma hookE_embedP1 (p : ℕ) (hp1 : 1 ≤ p) (z : (⋀[K]^(p - 1) A) ⊗[K] A) :
    derivationExt p (hookE K A) (hookEmbedP1 K A p hp1 z) =
      hookEmbedP K A p (hookMul p hp1 z) := by
  have heq : (derivationExt p (hookE K A)).comp (hookEmbedP1 K A p hp1) =
      (hookEmbedP K A p).comp (hookMul p hp1) := by
    apply TensorProduct.ext'; intro η a
    let L₁ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      { toFun := fun ξ ↦ derivationExt p (hookE K A) (hookEmbedP1 K A p hp1 (ξ ⊗ₜ[K] a))
        map_add' := fun ξ₁ ξ₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun c ξ ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul]; rfl }
    let L₂ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
      { toFun := fun ξ ↦ hookEmbedP K A p (hookMul p hp1 (ξ ⊗ₜ[K] a))
        map_add' := fun ξ₁ ξ₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun c ξ ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul]; rfl }
    have hL : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
      change derivationExt p (hookE K A)
          (extProdSummand K A A p ⟨p - 1, by omega⟩
            (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K]
              exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ a))) =
        hookEmbedP K A p (hookMul p hp1 (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a))
      have hsum : (p - 1) + (p - (p - 1)) = p := by omega
      rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum, derivationExt_ιMulti,
        hookMul_tmul_ιMulti, exteriorPower_ofEq_ιMulti (Nat.sub_add_cancel hp1), hookEmbedP,
        exteriorPower.map_apply_ιMulti]
      let f := Fin.append (LinearMap.inl K A A ∘ u)
        (LinearMap.inr K A A ∘ fun _ : Fin (p - (p - 1)) ↦ a) ∘ Fin.cast hsum.symm
      rw [Finset.sum_eq_single (⟨p - 1, by omega⟩ : Fin p)]
      · congr 1; funext t
        by_cases ht : t = ⟨p - 1, by omega⟩
        · subst ht
          have h1 : Fin.cast hsum.symm (⟨p - 1, by omega⟩ : Fin p) =
              Fin.natAdd (p - 1) ⟨0, by omega⟩ := Fin.ext (by simp)
          have h2 : Fin.cast (Nat.sub_add_cancel hp1).symm (⟨p - 1, by omega⟩ : Fin p) =
              Fin.natAdd (p - 1) (0 : Fin 1) := Fin.ext (by simp)
          simp only [Function.update_self, Function.comp_apply, h1, h2, Fin.append_right,
            hookE, LinearMap.snd_apply, LinearMap.inr_apply, LinearMap.comp_apply]
        · have ht_lt : t.1 < p - 1 := by
            have hne : t.1 ≠ p - 1 := fun h ↦ ht (Fin.ext h)
            have := t.2; omega
          have h1 : Fin.cast hsum.symm t = Fin.castAdd (p - (p - 1)) ⟨t.1, ht_lt⟩ := Fin.ext rfl
          have h2 : Fin.cast (Nat.sub_add_cancel hp1).symm t =
              Fin.castAdd 1 ⟨t.1, ht_lt⟩ := Fin.ext rfl
          simp only [Function.update_of_ne ht, Function.comp_apply, h1, h2, Fin.append_left]
      · intro t _ hne
        have ht_lt : t.1 < p - 1 := by
          have hne' : t.1 ≠ p - 1 := fun h ↦ hne (Fin.ext h)
          have := t.2; omega
        have h1 : Fin.cast hsum.symm t = Fin.castAdd (p - (p - 1)) ⟨t.1, ht_lt⟩ := Fin.ext rfl
        have h0 : hookE K A (f t) = 0 := by
          simp only [f, Function.comp_apply, h1, Fin.append_left, hookE, LinearMap.comp_apply,
            LinearMap.snd_apply, LinearMap.inl_apply, map_zero]
        exact (exteriorPower.ιMulti K p).map_coord_zero t (by rw [Function.update_self]; exact h0)
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact LinearMap.congr_fun hL η
  exact LinearMap.congr_fun heq z

omit [FiniteDimensional K A] in
private lemma hookF_embedP (p : ℕ) (hp_odd : Odd p) (hp1 : 1 ≤ p) (ω : ⋀[K]^p A) :
    derivationExt p (hookF K A) (hookEmbedP K A p ω) =
      hookEmbedP1 K A p hp1 (hookComul p hp1 ω) := by
  let eEq := LinearEquiv.ofEq (⋀[K]^((p - 1) + 1) A) (⋀[K]^p A)
    (congrArg (fun k ↦ ⋀[K]^k A) (Nat.sub_add_cancel hp1))
  have heq : ((derivationExt p (hookF K A)).comp (hookEmbedP K A p)).comp eEq.toLinearMap =
      ((hookEmbedP1 K A p hp1).comp (hookComul p hp1)).comp eEq.toLinearMap := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
    change derivationExt p (hookF K A)
        (hookEmbedP K A p (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w))) =
      hookEmbedP1 K A p hp1 (hookComul p hp1 (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w)))
    have hsum1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp1
    have hsum2 : (p - 1) + (p - (p - 1)) = p := by omega
    rw [hookComul_ofEq_ιMulti, map_sum, exteriorPower_ofEq_ιMulti hsum1, hookEmbedP,
      exteriorPower.map_apply_ιMulti, derivationExt_ιMulti]
    refine Finset.sum_bij (fun k _ ↦ Fin.cast hsum1.symm k)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin ((p - 1) + 1) → ℕ) h))
      (fun k _ ↦ ⟨Fin.cast hsum1 k, Finset.mem_univ _, by simp⟩)
      (fun k _ ↦ ?_)
    let k' : Fin ((p - 1) + 1) := Fin.cast hsum1.symm k
    have hk_val : k'.1 = k.1 := rfl
    rw [map_smul]
    change exteriorPower.ιMulti K p
        (Function.update (LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k
          (hookF K A ((LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k))) =
      ((-1 : K) ^ k'.1) • extProdSummand K A A p ⟨p - 1, by omega⟩
        (exteriorPower.ιMulti K (p - 1) (w ∘ k'.succAbove) ⊗ₜ[K]
          exteriorPower.ιMulti K (p - (p - 1)) (fun _ ↦ w k'))
    rw [extProdSummand_tmul_ιMulti, exteriorPower_ofEq_ιMulti hsum2]
    have hkm : k.1 + (p - 1 - k.1) < p := by omega
    let σ : Equiv.Perm (Fin p) := finShiftCycle k.1 (p - 1 - k.1) hkm
    have hcomp : (Function.update (LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k
          (hookF K A ((LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k))) ∘ σ =
        Fin.append (LinearMap.inl K A A ∘ w ∘ k'.succAbove)
          (LinearMap.inr K A A ∘ fun _ : Fin (p - (p - 1)) ↦ w k') ∘ Fin.cast hsum2.symm := by
      funext t
      have hkeq : k.1 + (p - 1 - k.1) = p - 1 := by omega
      have hσ := finShiftCycle_apply k.1 (p - 1 - k.1) hkm t
      rw [hkeq] at hσ
      by_cases ht : t.1 < p - 1
      · have hcast2 : Fin.cast hsum2.symm t = Fin.castAdd (p - (p - 1)) ⟨t.1, ht⟩ := Fin.ext rfl
        by_cases h1 : t.1 < k.1
        · have hst : (σ t).1 = t.1 := by simpa [h1] using hσ
          have hne : σ t ≠ k := fun h ↦ by
            have := congrArg Fin.val h; omega
          have htk : (⟨t.1, ht⟩ : Fin (p - 1)).castSucc < k' := h1
          simp only [Function.comp_apply, Function.update_of_ne hne, hcast2, Fin.append_left,
            Fin.succAbove_of_castSucc_lt _ _ htk]
          congr 1; exact congrArg w (Fin.ext (by simpa using hst))
        · have hst : (σ t).1 = t.1 + 1 := by simpa [h1, ht] using hσ
          have hne : σ t ≠ k := fun h ↦ by
            have := congrArg Fin.val h; omega
          have htk : k' ≤ (⟨t.1, ht⟩ : Fin (p - 1)).castSucc := Nat.le_of_not_lt h1
          simp only [Function.comp_apply, Function.update_of_ne hne, hcast2, Fin.append_left,
            Fin.succAbove_of_le_castSucc _ _ htk]
          congr 1; exact congrArg w (Fin.ext (by simpa using hst))
      · have ht_eq : t.1 = p - 1 := by have := t.2; omega
        have hcast2 : Fin.cast hsum2.symm t = Fin.natAdd (p - 1) ⟨0, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hnot1 : ¬ p - 1 < k.1 := by omega
        have hst : σ t = k := Fin.ext (by simpa [ht_eq, hnot1] using hσ)
        simp only [Function.comp_apply, hst, Function.update_self, hcast2, Fin.append_right,
          hookF, LinearMap.inl_apply]
        rfl
    have hperm := (exteriorPower.ιMulti K p).map_perm
      (Function.update (LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k
        (hookF K A ((LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k))) σ
    rw [hcomp] at hperm
    have hsign_eq : ((-1 : K) ^ (p - 1 - k.1)) = (-1 : K) ^ k'.1 := by
      have hev : Even (p - 1) := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t, by omega⟩
      have hmul : (-1 : K) ^ (p - 1 - k.1) * (-1 : K) ^ k.1 = 1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : k.1 ≤ p - 1), hev.neg_one_pow]
      have hsq : (-1 : K) ^ k.1 * (-1 : K) ^ k.1 = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : K) ^ (p - 1 - k.1)
          = (-1 : K) ^ (p - 1 - k.1) * ((-1 : K) ^ k.1 * (-1 : K) ^ k.1) := by rw [hsq, mul_one]
        _ = ((-1 : K) ^ (p - 1 - k.1) * (-1 : K) ^ k.1) * (-1 : K) ^ k.1 := by ring
        _ = (-1 : K) ^ k'.1 := by rw [hmul, one_mul, hk_val]
    have hinv : exteriorPower.ιMulti K p
          (Function.update (LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k
            (hookF K A ((LinearMap.inl K A A ∘ w ∘ Fin.cast hsum1.symm) k))) =
        (Equiv.Perm.sign σ) • exteriorPower.ιMulti K p
          (Fin.append (LinearMap.inl K A A ∘ w ∘ k'.succAbove)
            (LinearMap.inr K A A ∘ fun _ : Fin (p - (p - 1)) ↦ w k') ∘ Fin.cast hsum2.symm) := by
      calc _ = (1 : ℤˣ) • _ := (one_smul _ _).symm
        _ = (Equiv.Perm.sign σ * Equiv.Perm.sign σ) • _ := by rw [Int.units_mul_self]
        _ = Equiv.Perm.sign σ • (Equiv.Perm.sign σ • _) := mul_smul _ _ _
        _ = _ := by rw [← hperm]
    rw [hinv, Units.smul_def, finShiftCycle_sign k.1 (p - 1 - k.1) hkm,
      ← Int.cast_smul_eq_zsmul K]
    simp [hsign_eq]
  have h1 := LinearMap.congr_fun heq (eEq.symm ω)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, eEq.apply_symm_apply] using h1

omit [FiniteDimensional K A] in
private lemma hookE_pow_embed0 (p : ℕ) (hp1 : 1 ≤ p) (ω : ⋀[K]^p A) :
    (derivationExt p (hookE K A) ^ (p - 1)) (hookEmbed0 K A p ω) =
      ((p - 1).factorial : K) • derivationExt p (hookF K A) (hookEmbedP K A p ω) := by
  classical
  have heq : (derivationExt p (hookE K A) ^ (p - 1)).comp (hookEmbed0 K A p) =
      ((p - 1).factorial : K) • ((derivationExt p (hookF K A)).comp (hookEmbedP K A p)) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      hookEmbed0, hookEmbedP, exteriorPower.map_apply_ιMulti,
      derivationExt_pow_of_sq_zero p (hook_sl2_base (K := K) (A := A)).2.2.2.1 (p - 1),
      derivationExt_ιMulti]
    congr 1
    refine Finset.sum_bij (fun S hS ↦ (Finset.univ \ S).min' (by
        have hcard : S.card = p - 1 := (Finset.mem_powersetCard.mp hS).2
        have hpos : 0 < (Finset.univ \ S).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hcard]; omega
        exact Finset.card_pos.mp hpos)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S₁ hS₁ S₂ hS₂ heq_min
      have hc1 : S₁.card = p - 1 := (Finset.mem_powersetCard.mp hS₁).2
      have hc2 : S₂.card = p - 1 := (Finset.mem_powersetCard.mp hS₂).2
      have hcard1 : (Finset.univ \ S₁).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ,
          Fintype.card_fin, hc1]; omega
      have hcard2 : (Finset.univ \ S₂).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₂), Finset.card_univ,
          Fintype.card_fin, hc2]; omega
      obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp hcard2
      have h1 : a₁ = a₂ := by
        have hne1 : (Finset.univ \ S₁).Nonempty := by rw [ha₁]; exact Finset.singleton_nonempty a₁
        have hne2 : (Finset.univ \ S₂).Nonempty := by rw [ha₂]; exact Finset.singleton_nonempty a₂
        have hm1 : (Finset.univ \ S₁).min' hne1 = a₁ := by simp [ha₁]
        have hm2 : (Finset.univ \ S₂).min' hne2 = a₂ := by simp [ha₂]
        rw [← hm1, ← hm2, heq_min]
      subst h1
      ext t
      have ht1 : t ∈ Finset.univ \ S₁ ↔ t = a₁ := by rw [ha₁, Finset.mem_singleton]
      have ht2 : t ∈ Finset.univ \ S₂ ↔ t = a₁ := by rw [ha₂, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ht1 ht2
      tauto
    · intro k _
      refine ⟨Finset.univ.erase k, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]⟩, ?_⟩
      have hdiff : Finset.univ \ Finset.univ.erase k = {k} := by
        ext t; simp
      simp [hdiff]
    · intro S hS
      have hcard : S.card = p - 1 := (Finset.mem_powersetCard.mp hS).2
      have hdiff_card : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hcard]; omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hdiff_card
      have hmin : (Finset.univ \ S).min' (by rw [hk]; exact Finset.singleton_nonempty k) = k := by
        simp [hk]
      rw [hmin]
      congr 1; funext t
      have htS : t ∉ S ↔ t = k := by
        have := Finset.ext_iff.mp hk t
        simpa [Finset.mem_sdiff] using this
      by_cases htk : t = k
      · subst htk
        have hnot : t ∉ S := htS.mpr rfl
        simp [hnot, hookF]
      · have hmem : t ∈ S := by by_contra hnot; exact htk (htS.mp hnot)
        simp [hmem, htk, hookE]
  exact LinearMap.congr_fun heq ω

/-- Helper: abstract dimension-squeeze closing the top Casimir block `T0 = ker(C^2)`. -/
private lemma hook_top_squeeze {T0 H : Type*} [AddCommGroup T0] [Module K T0]
    [FiniteDimensional K T0] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp3 : 3 ≤ p)
    {D0 x0 : Module.End K T0} {xH : Module.End K H} (hc0 : Commute D0 x0)
    (hDp : D0 ^ p = 0) (dim_p dim_p1 : ℕ)
    (hdim_T0 : finrank K T0 = 2 * dim_p + (p - 1) * dim_p1)
    (hdim_H : finrank K H + 2 * dim_p = dim_p1)
    (hdim_bl_p : finrank K (BottomLayer D0 p) = 2 * dim_p)
    (Ψ : H →ₗ[K] BottomLayer D0 (p - 1))
    (hΨ_inj : Function.Injective Ψ)
    (hΨ_eq : ∀ z, Ψ (xH z) = bottomLayerMap D0 x0 hc0 (p - 1) (Ψ z)) :
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D0 x0 hc0 (p - 1)) c) ∧
    sdimSP p D0 x0 hc0 = sdim p xH := by
  have hsum_all : finrank K T0 = ∑ c ∈ Finset.Icc 1 p, c * finrank K (BottomLayer D0 c) := by
    have hpow : ((D0 + 1) - 1) ^ p = 0 := by rwa [add_sub_cancel_right]
    rw [finrank_eq_sum_blockCount_of_pow_eq_zero hpow]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.mem_Icc] at hc
    have hbl := finrank_bottomLayer_eq_blockCount (D0 + 1) hc.1
    rw [add_sub_cancel_right] at hbl
    rw [hbl]
  have hIcc1 : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc2 : Finset.Icc 1 (p - 1) = insert (p - 1) (Finset.Icc 1 (p - 2)) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : p ∉ Finset.Icc 1 (p - 1) := by simp only [Finset.mem_Icc]; omega
  have hnot2 : p - 1 ∉ Finset.Icc 1 (p - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc1, Finset.sum_insert hnot1, hIcc2, Finset.sum_insert hnot2] at hsum_all
  rw [hdim_bl_p, hdim_T0] at hsum_all
  have hle : finrank K H ≤ finrank K (BottomLayer D0 (p - 1)) :=
    LinearMap.finrank_le_finrank_of_injective hΨ_inj
  have htarget : 2 * dim_p + (p - 1) * dim_p1 = p * (2 * dim_p) + (p - 1) * finrank K H := by
    have hmul : p * (2 * dim_p) = 2 * dim_p + (p - 1) * (2 * dim_p) := by
      conv_lhs => rw [show p = 1 + (p - 1) by omega]
      rw [add_mul, one_mul]
    rw [hmul, ← hdim_H, mul_add]
    ring
  have hge_term : (p - 1) * finrank K H ≤ (p - 1) * finrank K (BottomLayer D0 (p - 1)) :=
    Nat.mul_le_mul_left (p - 1) hle
  have hbl_eq : finrank K (BottomLayer D0 (p - 1)) = finrank K H := by
    have hmul_eq : (p - 1) * finrank K (BottomLayer D0 (p - 1)) = (p - 1) * finrank K H := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul_eq
  have hrest_zero : ∑ c ∈ Finset.Icc 1 (p - 2), c * finrank K (BottomLayer D0 c) = 0 := by omega
  have hΨ_bij : Function.Bijective Ψ :=
    ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hbl_eq.symm).mp hΨ_inj⟩
  let eΨ : H ≃ₗ[K] BottomLayer D0 (p - 1) := LinearEquiv.ofBijective Ψ hΨ_bij
  have heΨ_eq : ∀ z, eΨ (xH z) = bottomLayerMap D0 x0 hc0 (p - 1) (eΨ z) := hΨ_eq
  constructor
  · intro c
    exact blockCount_conj' xH (bottomLayerMap D0 x0 hc0 (p - 1)) eΨ heΨ_eq c
  · rw [sdimSP, hIcc2, Finset.sum_insert hnot2]
    have hzero_sum : ∑ c ∈ Finset.Icc 1 (p - 2),
        sdimNat p c * sdim p (bottomLayerMap D0 x0 hc0 c) = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hterm0 := (Finset.sum_eq_zero_iff.mp hrest_zero) c hc
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hdim0 : finrank K (BottomLayer D0 c) = 0 :=
        (Nat.mul_eq_zero.mp hterm0).resolve_left (by omega)
      have _ : Subsingleton (BottomLayer D0 c) := finrank_zero_iff.mp hdim0
      have hs0 : sdim p (bottomLayerMap D0 x0 hc0 c) = 0 := by
        simp [sdim, Module.finrank_zero_of_subsingleton]
      rw [hs0, mul_zero]
    have hsdim_p1 : sdimNat p (p - 1) = 1 := by
      rw [sdimNat, Nat.sub_add_cancel (by omega : 1 ≤ p), hp_odd.neg_one_pow,
        Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one]
      ring
    rw [hzero_sum, add_zero, hsdim_p1, one_mul,
      ← OddPBarrier.sdim_conj p xH (bottomLayerMap D0 x0 hc0 (p - 1)) eΨ heΨ_eq]

/-- Helper: opaque-type weight-step isomorphism, dimension, and `sdim` computation on the top
Casimir block `T0 = ker(C^2)` (keeps `exteriorPower` out of scope for fast elaboration). -/
private lemma hook_top_step_and_sdim {T0 Vp Vp1 : Type*} [AddCommGroup T0] [Module K T0]
    [FiniteDimensional K T0] [AddCommGroup Vp] [Module K Vp] [FiniteDimensional K Vp]
    [AddCommGroup Vp1] [Module K Vp1] [FiniteDimensional K Vp1]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p)
    (e0 f0 C0 x0 : Module.End K T0) (xp : Module.End K Vp) (xp1 : Module.End K Vp1)
    (π0 : Fin (p + 1) → Module.End K T0)
    (hx0_unip : IsUnipotent x0)
    (hC0_sq : ∀ v : T0, C0 (C0 v) = 0)
    (hC0_e0 : Commute C0 e0)
    (hx0_e0 : Commute x0 e0)
    (hx0_π0 : ∀ i : Fin (p + 1), Commute x0 (π0 i))
    (hπ_sum : ∀ v : T0, ∑ i : Fin (p + 1), π0 i v = v)
    (hπ_idem : ∀ (i : Fin (p + 1)) (v : T0), π0 i (π0 i v) = π0 i v)
    (hπ_orth : ∀ (i j : Fin (p + 1)), i ≠ j → ∀ v : T0, π0 i (π0 j v) = 0)
    (he_maps : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 i) → e0 v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩))
    (hf_maps : ∀ (i : Fin (p + 1)) (hi : 0 < i.1) (v : T0),
      v ∈ LinearMap.range (π0 i) → f0 v ∈ LinearMap.range (π0 ⟨i.1 - 1, by omega⟩))
    (hC_maps : ∀ (i : Fin (p + 1)) (v : T0),
      v ∈ LinearMap.range (π0 i) → C0 v ∈ LinearMap.range (π0 i))
    (h4fe : ∀ (i : Fin (p + 1)) (v : T0), v ∈ LinearMap.range (π0 i) →
      (4 : K) • f0 (e0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v)
    (h4ef : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩) →
      (4 : K) • e0 (f0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v)
    (eW0 : Vp ≃ₗ[K] LinearMap.range (π0 ⟨0, Nat.zero_lt_succ p⟩))
    (eWp : Vp ≃ₗ[K] LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩))
    (eWp1 : Vp1 ≃ₗ[K] LinearMap.range (π0 ⟨p - 1, by omega⟩))
    (heW0_x : ∀ ω, (eW0 (xp ω)).1 = x0 (eW0 ω).1)
    (heWp_x : ∀ ω, (eWp (xp ω)).1 = x0 (eWp ω).1)
    (heWp1_x : ∀ z, (eWp1 (xp1 z)).1 = x0 (eWp1 z).1) :
    (∃ eq1p : LinearMap.range (π0 ⟨p - 1 - (p - 2), by omega⟩) ≃ₗ[K]
        LinearMap.range (π0 ⟨p - 1, by omega⟩),
      ∀ v, (eq1p v).1 = (e0 ^ (p - 2)) v.1) ∧
    finrank K T0 = 2 * finrank K Vp + (p - 1) * finrank K Vp1 ∧
    sdim p x0 = 2 * sdim p xp + ((p - 1 : ℕ) : ZMod p) * sdim p xp1 := by
  let T0_i (i : Fin (p + 1)) : Submodule K T0 := LinearMap.range (π0 i)
  have hx0_inv_i : ∀ (i : Fin (p + 1)), ∀ v ∈ T0_i i, x0 v ∈ T0_i i := by
    rintro i _ ⟨v, rfl⟩
    exact ⟨x0 v, LinearMap.congr_fun (hx0_π0 i).eq.symm v⟩
  let x0_i (i : Fin (p + 1)) : Module.End K (T0_i i) := x0.restrict (hx0_inv_i i)
  have hx0_i_unip : ∀ i, IsUnipotent (x0_i i) := fun i ↦ isUnipotent_restrict hx0_unip (hx0_inv_i i)
  let eW : (∀ i : Fin (p + 1), T0_i i) ≃ₗ[K] T0 :=
    LinearEquiv.ofLinearMap
      { toFun := fun v ↦ ∑ i : Fin (p + 1), (v i).1
        map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
      { toFun := fun w i ↦ ⟨π0 i w, ⟨w, rfl⟩⟩
        map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_smul _ _ _) }
      (LinearMap.ext fun w ↦ hπ_sum w)
      (LinearMap.ext fun v ↦ funext fun i ↦ Subtype.ext <| by
        change π0 i (∑ j : Fin (p + 1), (v j).1) = (v i).1
        rw [map_sum, Finset.sum_eq_single i]
        · rcases (v i).2 with ⟨u, hu⟩; rw [← hu, hπ_idem i u]
        · intro j _ hji
          rcases (v j).2 with ⟨u, hu⟩; rw [← hu, hπ_orth i j (Ne.symm hji) u]
        · intro hm; exact (hm (Finset.mem_univ i)).elim)
  have heW_x : ∀ v, eW (LinearMap.piMap x0_i v) = x0 (eW v) := fun v ↦ by
    change ∑ i : Fin (p + 1), x0 (v i).1 = x0 (∑ i : Fin (p + 1), (v i).1)
    rw [map_sum]
  have hstep_iso : ∀ (i : Fin (p + 1)) (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ p - 2),
      ∃ eqv : T0_i i ≃ₗ[K] T0_i ⟨i.1 + 1, by omega⟩,
        (∀ v : T0_i i, (eqv v).1 = e0 v.1) ∧
        (∀ v : T0_i i, eqv (x0_i i v) = x0_i ⟨i.1 + 1, by omega⟩ (eqv v)) := fun i hi1 hi2 ↦ by
    let μ : K := ((4 * i.1 * (i.1 + 1) : ℕ) : K)
    have hμ_ne : μ ≠ 0 := by
      have h2ne : (2 : K) ≠ 0 := fun h0 ↦ by
        have hdvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
        have := Nat.le_of_dvd (by decide) hdvd; omega
      have h4ne : (4 : K) ≠ 0 := by
        rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
      have hi_ne : (i.1 : K) ≠ 0 := fun h0 ↦ by
        have hdvd := (CharP.cast_eq_zero_iff K p i.1).mp h0
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hi1_ne : ((i.1 + 1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
        have hdvd := (CharP.cast_eq_zero_iff K p (i.1 + 1)).mp h0
        have := Nat.le_of_dvd (by omega) hdvd; omega
      simp only [μ, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_ne_zero (mul_ne_zero h4ne hi_ne) hi1_ne
    let g : Module.End K T0 := (-4 * μ⁻¹) • f0 - (4 * μ⁻¹ ^ 2) • (C0 * f0)
    have hinv_mem : ∀ w : T0_i ⟨i.1 + 1, by omega⟩, g w.1 ∈ T0_i i := fun w ↦ by
      have hf_w : f0 w.1 ∈ T0_i i := by
        have hmap := hf_maps ⟨i.1 + 1, by omega⟩ (by dsimp only; omega) w.1 w.2
        have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by simp)
        rwa [hidx] at hmap
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hf_w)
        (Submodule.smul_mem _ _ (hC_maps i _ hf_w))
    let eqv : T0_i i ≃ₗ[K] T0_i ⟨i.1 + 1, by omega⟩ :=
      LinearEquiv.ofLinearMap
        { toFun := fun v ↦ ⟨e0 v.1, he_maps i (by omega) v.1 v.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        { toFun := fun w ↦ ⟨g w.1, hinv_mem w⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        (LinearMap.ext fun w ↦ Subtype.ext <| by
          change e0 (g w.1) = w.1
          have h1 : e0 (g w.1) = (-μ⁻¹) • ((4 : K) • e0 (f0 w.1)) -
              (μ⁻¹ ^ 2) • C0 ((4 : K) • e0 (f0 w.1)) := by
            simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
              map_sub, map_smul, ← Module.End.mul_apply e0 C0, ← hC0_e0.eq,
              Module.End.mul_apply C0 e0, smul_smul]
            ring_nf
          rw [h1, h4ef i (by omega) w.1 w.2, show ((4 * i.1 * (i.1 + 1) : ℕ) : K) = μ from rfl,
            map_sub, map_smul, hC0_sq w.1, zero_sub, smul_sub, smul_neg, smul_smul, smul_smul,
            neg_mul, inv_mul_cancel₀ hμ_ne]
          have hμ2 : μ⁻¹ ^ 2 * μ = μ⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hμ_ne, mul_one]
          rw [hμ2]; simp [neg_smul, sub_eq_add_neg])
        (LinearMap.ext fun v ↦ Subtype.ext <| by
          change g (e0 v.1) = v.1
          have h1 : g (e0 v.1) = (-μ⁻¹) • ((4 : K) • f0 (e0 v.1)) -
              (μ⁻¹ ^ 2) • C0 ((4 : K) • f0 (e0 v.1)) := by
            simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
              map_smul, smul_smul]
            ring_nf
          rw [h1, h4fe i v.1 v.2, show ((4 * i.1 * (i.1 + 1) : ℕ) : K) = μ from rfl,
            map_sub, map_smul, hC0_sq v.1, zero_sub, smul_sub, smul_neg, smul_smul, smul_smul,
            neg_mul, inv_mul_cancel₀ hμ_ne]
          have hμ2 : μ⁻¹ ^ 2 * μ = μ⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hμ_ne, mul_one]
          rw [hμ2]; simp [neg_smul, sub_eq_add_neg])
    refine ⟨eqv, fun _ ↦ rfl, fun v ↦ Subtype.ext ?_⟩
    exact LinearMap.congr_fun hx0_e0.eq.symm v.1
  have hmid_iso : ∀ (d : ℕ) (hd : d ≤ p - 2),
      ∃ eqv : T0_i ⟨p - 1 - d, by omega⟩ ≃ₗ[K] T0_i ⟨p - 1, by omega⟩,
        (∀ v, (eqv v).1 = (e0 ^ d) v.1) ∧
        (∀ v, eqv (x0_i _ v) = x0_i ⟨p - 1, by omega⟩ (eqv v)) := fun d ↦ by
    induction d with
    | zero => intro _; exact ⟨LinearEquiv.refl K _, fun _ ↦ rfl, fun _ ↦ rfl⟩
    | succ d ihd =>
      intro hd
      obtain ⟨eq1, h1_e, h1_x⟩ := hstep_iso ⟨p - 1 - (d + 1), by omega⟩
        (by dsimp only; omega) (by dsimp only; omega)
      obtain ⟨eq2, h2_e, h2_x⟩ := ihd (by omega)
      have hidx : (⟨p - 1 - (d + 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨p - 1 - d, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      let eqCast : T0_i ⟨p - 1 - (d + 1) + 1, by omega⟩ ≃ₗ[K] T0_i ⟨p - 1 - d, by omega⟩ :=
        LinearEquiv.ofEq _ _ (congrArg T0_i hidx)
      refine ⟨(eq1.trans eqCast).trans eq2, fun v ↦ ?_, fun v ↦ ?_⟩
      · simp only [LinearEquiv.trans_apply, h2_e]
        have hval : (eqCast (eq1 v)).1 = e0 v.1 := by change (eq1 v).1 = e0 v.1; exact h1_e v
        rw [hval, ← Module.End.mul_apply, ← pow_succ]
      · simp only [LinearEquiv.trans_apply, h1_x]
        have hcast_x : eqCast (x0_i _ (eq1 v)) = x0_i _ (eqCast (eq1 v)) := Subtype.ext rfl
        rw [hcast_x, h2_x]
  have hsplit_univ : (Finset.univ : Finset (Fin (p + 1))) =
      insert ⟨0, Nat.zero_lt_succ p⟩ (insert ⟨p, Nat.lt_succ_self p⟩
        (Finset.univ.filter fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases h0 : i.1 = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases hp_eq : i.1 = p
      · exact Or.inr (Or.inl (Fin.ext hp_eq))
      · exact Or.inr (Or.inr ⟨by omega, by have := i.2; omega⟩)
  have hnot_p : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ∉
      Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1) := by simp; omega
  have hnot_0 : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) ∉
      insert ⟨p, Nat.lt_succ_self p⟩
        (Finset.univ.filter fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1) := by
    simp [Fin.ext_iff]; omega
  have hcard_mid : (Finset.univ.filter fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1).card =
      p - 1 := by
    have htot := congrArg Finset.card hsplit_univ
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnot_0,
      Finset.card_insert_of_notMem hnot_p] at htot
    omega
  obtain ⟨eq1p, heq1p_e, _⟩ := hmid_iso (p - 2) le_rfl
  refine ⟨⟨eq1p, heq1p_e⟩, ?_, ?_⟩
  · rw [← eW.finrank_eq, Module.finrank_pi_fintype, hsplit_univ, Finset.sum_insert hnot_0,
      Finset.sum_insert hnot_p, ← eW0.finrank_eq, ← eWp.finrank_eq]
    have hmid_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1),
        finrank K (T0_i i) = (p - 1) * finrank K Vp1 := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1),
          finrank K (T0_i i) = finrank K Vp1 := fun i hi ↦ by
        have h1 := (Finset.mem_filter.mp hi).2
        obtain ⟨eqv, _, _⟩ := hmid_iso (p - 1 - i.1) (by omega)
        have hidx : (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin (p + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [← (LinearEquiv.ofEq _ _ (congrArg T0_i hidx)).finrank_eq, eqv.finrank_eq,
          ← eWp1.finrank_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_mid, smul_eq_mul]
    rw [hmid_sum]; ring
  · rw [← OddPBarrier.sdim_conj p _ _ eW heW_x, sdim_piMap p x0_i hx0_i_unip, hsplit_univ,
      Finset.sum_insert hnot_0, Finset.sum_insert hnot_p,
      ← OddPBarrier.sdim_conj p _ _ eW0 (fun ω ↦ Subtype.ext (heW0_x ω)),
      ← OddPBarrier.sdim_conj p _ _ eWp (fun ω ↦ Subtype.ext (heWp_x ω))]
    have hmid_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1),
        sdim p (x0_i i) = ((p - 1 : ℕ) : ZMod p) * sdim p xp1 := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1),
          sdim p (x0_i i) = sdim p xp1 := fun i hi ↦ by
        have h1 := (Finset.mem_filter.mp hi).2
        obtain ⟨eqv, _, h_x⟩ := hmid_iso (p - 1 - i.1) (by omega)
        have hidx : (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin (p + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        let eqCast : T0_i ⟨p - 1 - (p - 1 - i.1), by omega⟩ ≃ₗ[K] T0_i i :=
          LinearEquiv.ofEq _ _ (congrArg T0_i hidx)
        rw [← OddPBarrier.sdim_conj p (x0_i ⟨p - 1 - (p - 1 - i.1), by omega⟩) (x0_i i) eqCast
            (fun _ ↦ Subtype.ext rfl),
          OddPBarrier.sdim_conj p _ _ eqv h_x,
          ← OddPBarrier.sdim_conj p _ _ eWp1 (fun z ↦ Subtype.ext (heWp1_x z))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_mid, nsmul_eq_mul]
    rw [hmid_sum]; ring

/-- Helper: opaque-type full proof for the top Casimir block `T0 = ker(C^2)` combining
`hook_top_step_and_sdim` and `hook_top_squeeze` (keeps `exteriorPower` out of scope). -/
private lemma hook_top_abstract_all {T0 Vp Vp1 : Type*} [AddCommGroup T0] [Module K T0]
    [FiniteDimensional K T0] [AddCommGroup Vp] [Module K Vp] [FiniteDimensional K Vp]
    [AddCommGroup Vp1] [Module K Vp1] [FiniteDimensional K Vp1]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp1 : 1 ≤ p) (hp3 : 3 ≤ p)
    (e0 f0 C0 x0 D0 : Module.End K T0) (xp : Module.End K Vp) (xp1 : Module.End K Vp1)
    (π0 : Fin (p + 1) → Module.End K T0)
    (hx0_unip : IsUnipotent x0) (hcomm : Commute D0 x0)
    (hC0_sq : ∀ v : T0, C0 (C0 v) = 0)
    (hC0_e0 : Commute C0 e0) (hx0_e0 : Commute x0 e0)
    (hx0_π0 : ∀ i : Fin (p + 1), Commute x0 (π0 i))
    (hπ_sum : ∀ v : T0, ∑ i : Fin (p + 1), π0 i v = v)
    (hπ_idem : ∀ (i : Fin (p + 1)) (v : T0), π0 i (π0 i v) = π0 i v)
    (hπ_orth : ∀ (i j : Fin (p + 1)), i ≠ j → ∀ v : T0, π0 i (π0 j v) = 0)
    (he0_maps : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 i) → e0 v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩))
    (hf0_maps : ∀ (i : Fin (p + 1)) (hi : 0 < i.1) (v : T0),
      v ∈ LinearMap.range (π0 i) → f0 v ∈ LinearMap.range (π0 ⟨i.1 - 1, by omega⟩))
    (hC0_pres : ∀ (i : Fin (p + 1)) (v : T0),
      v ∈ LinearMap.range (π0 i) → C0 v ∈ LinearMap.range (π0 i))
    (h4fe : ∀ (i : Fin (p + 1)) (v : T0), v ∈ LinearMap.range (π0 i) →
      (4 : K) • f0 (e0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v)
    (h4ef : ∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩) →
      (4 : K) • e0 (f0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v)
    (he0_last : ∀ v ∈ LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩), e0 v = 0)
    (μ : Vp1 →ₗ[K] Vp) (hμ_surj : Function.Surjective μ)
    (Δ : Vp →ₗ[K] Vp1) (hΔ_inj : Function.Injective Δ) (hμΔ : μ.comp Δ = 0)
    (hker_inv : ∀ z ∈ LinearMap.ker μ, xp1 z ∈ LinearMap.ker μ)
    (hsub_inv : ∀ z ∈ (LinearMap.range Δ).comap (LinearMap.ker μ).subtype,
      (xp1.restrict hker_inv) z ∈ (LinearMap.range Δ).comap (LinearMap.ker μ).subtype)
    (emb0 : Vp →ₗ[K] T0) (embP : Vp →ₗ[K] T0) (embP1 : Vp1 →ₗ[K] T0)
    (hemb0_inj : Function.Injective emb0) (hembP_inj : Function.Injective embP)
    (hembP1_inj : Function.Injective embP1)
    (hemb0_range : LinearMap.range emb0 = LinearMap.range (π0 ⟨0, Nat.zero_lt_succ p⟩))
    (hembP_range : LinearMap.range embP = LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩))
    (hembP1_range : LinearMap.range embP1 = LinearMap.range (π0 ⟨p - 1, by omega⟩))
    (hemb0_x : ∀ ω, emb0 (xp ω) = x0 (emb0 ω))
    (hembP_x : ∀ ω, embP (xp ω) = x0 (embP ω))
    (hembP1_x : ∀ z, embP1 (xp1 z) = x0 (embP1 z))
    (hD0_p : D0 ^ p = 0) (hD0_p1 : D0 ^ (p - 1) = e0 ^ (p - 1))
    (he0_p1_emb0 : ∀ ω, (e0 ^ (p - 1)) (emb0 ω) = ((p - 1).factorial : K) • embP1 (Δ ω))
    (he0_embP1 : ∀ z, e0 (embP1 z) = embP (μ z))
    (hD0_ker_of_e0 : ∀ z, e0 (embP1 z) = 0 → D0 (embP1 z) = 0)
    (hD0_p2_on_1 : ∀ v ∈ LinearMap.range (π0 ⟨p - 1 - (p - 2), by omega⟩),
      e0 ((e0 ^ (p - 2)) v) = 0 → (D0 ^ (p - 2)) v = (e0 ^ (p - 2)) v) :
    let xH := Submodule.mapQ _ _ (xp1.restrict hker_inv) hsub_inv
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D0 x0 hcomm (p - 1)) c) ∧
    sdimSP p D0 x0 hcomm = sdim p xH ∧
    sdim p x0 = 2 * sdim p xp + ((p - 1 : ℕ) : ZMod p) * sdim p xp1 := by
  intro xH
  let T0_i (i : Fin (p + 1)) : Submodule K T0 := LinearMap.range (π0 i)
  let eW0 : Vp ≃ₗ[K] T0_i ⟨0, Nat.zero_lt_succ p⟩ :=
    LinearEquiv.ofBijective
      (emb0.codRestrict (T0_i ⟨0, Nat.zero_lt_succ p⟩) fun ω ↦ by
        change emb0 ω ∈ LinearMap.range (π0 ⟨0, Nat.zero_lt_succ p⟩)
        rw [← hemb0_range]; exact ⟨ω, rfl⟩)
      ⟨fun ω₁ ω₂ h ↦ hemb0_inj (congrArg Subtype.val h),
       fun ⟨v, hv⟩ ↦ by
        have hmem : v ∈ LinearMap.range emb0 := by rwa [hemb0_range]
        rcases hmem with ⟨ω, hω⟩
        exact ⟨ω, Subtype.ext hω⟩⟩
  let eWp : Vp ≃ₗ[K] T0_i ⟨p, Nat.lt_succ_self p⟩ :=
    LinearEquiv.ofBijective
      (embP.codRestrict (T0_i ⟨p, Nat.lt_succ_self p⟩) fun ω ↦ by
        change embP ω ∈ LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩)
        rw [← hembP_range]; exact ⟨ω, rfl⟩)
      ⟨fun ω₁ ω₂ h ↦ hembP_inj (congrArg Subtype.val h),
       fun ⟨v, hv⟩ ↦ by
        have hmem : v ∈ LinearMap.range embP := by rwa [hembP_range]
        rcases hmem with ⟨ω, hω⟩
        exact ⟨ω, Subtype.ext hω⟩⟩
  let eWp1 : Vp1 ≃ₗ[K] T0_i ⟨p - 1, by omega⟩ :=
    LinearEquiv.ofBijective
      (embP1.codRestrict (T0_i ⟨p - 1, by omega⟩) fun z ↦ by
        change embP1 z ∈ LinearMap.range (π0 ⟨p - 1, by omega⟩)
        rw [← hembP1_range]; exact ⟨z, rfl⟩)
      ⟨fun z₁ z₂ h ↦ hembP1_inj (congrArg Subtype.val h),
       fun ⟨v, hv⟩ ↦ by
        have hmem : v ∈ LinearMap.range embP1 := by rwa [hembP1_range]
        rcases hmem with ⟨z, hz⟩
        exact ⟨z, Subtype.ext hz⟩⟩
  obtain ⟨⟨eq1p, heq1p_e⟩, hdim_T0, hsdim_x0_raw⟩ := hook_top_step_and_sdim p hp3 e0 f0 C0 x0
    xp xp1 π0 hx0_unip hC0_sq hC0_e0 hx0_e0 hx0_π0 hπ_sum hπ_idem hπ_orth
    he0_maps hf0_maps hC0_pres h4fe h4ef eW0 eWp eWp1
    (fun ω ↦ hemb0_x ω) (fun ω ↦ hembP_x ω) (fun z ↦ hembP1_x z)
  let dim_p : ℕ := finrank K Vp
  let dim_p1 : ℕ := finrank K Vp1
  let imDeltaW : Submodule K T0 := (LinearMap.range Δ).map embP1
  have hrange_D0_p1 : LinearMap.range (D0 ^ (p - 1)) = imDeltaW ⊔ T0_i ⟨p, Nat.lt_succ_self p⟩ := by
    have hfact_ne : ((p - 1).factorial : K) ≠ 0 := fact_cast_ne_zero_of_lt_prime p (by omega)
    have he0_pow_W_zero : ∀ (i : Fin (p + 1)), 2 ≤ i.1 → ∀ v : T0, v ∈ T0_i i →
        (e0 ^ (p - 1)) v = 0 := fun i hi2 v hv ↦ by
      have hshift : ∀ (t : ℕ) (ht : i.1 + t ≤ p),
          (e0 ^ t) v ∈ T0_i ⟨i.1 + t, by omega⟩ := fun t ↦ by
        induction t with
        | zero => intro _; exact hv
        | succ t iht =>
          intro ht
          rw [pow_succ', Module.End.mul_apply]
          have hmap := he0_maps ⟨i.1 + t, by omega⟩ (by dsimp only; omega) _ (iht (by omega))
          have hidx : (⟨i.1 + t + 1, by omega⟩ : Fin (p + 1)) = ⟨i.1 + (t + 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at hmap
      have htop_mem : (e0 ^ (p - i.1)) v ∈ T0_i ⟨p, Nat.lt_succ_self p⟩ := by
        have h1 := hshift (p - i.1) (by have := i.2; omega)
        have hidx : (⟨i.1 + (p - i.1), by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ :=
          Fin.ext (by dsimp only; have := i.2; omega)
        rwa [hidx] at h1
      have hzero1 : (e0 ^ (p - i.1 + 1)) v = 0 := by
        rw [pow_succ', Module.End.mul_apply]
        exact he0_last _ htop_mem
      have hsplit : p - 1 = (p - 1 - (p - i.1 + 1)) + (p - i.1 + 1) := by have := i.2; omega
      rw [hsplit, pow_add, Module.End.mul_apply, hzero1, map_zero]
    rw [hD0_p1]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [← hπ_sum v, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi0 : i.1 = 0
      · have hidx : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hi0
        subst hidx
        obtain ⟨ω, hω⟩ := eW0.surjective ⟨π0 ⟨0, Nat.zero_lt_succ p⟩ v, ⟨v, rfl⟩⟩
        have hval : π0 ⟨0, Nat.zero_lt_succ p⟩ v = emb0 ω := (congrArg Subtype.val hω).symm
        rw [hval, he0_p1_emb0 ω]
        exact Submodule.mem_sup_left ⟨((p - 1).factorial : K) • Δ ω,
          Submodule.smul_mem _ _ ⟨ω, rfl⟩, map_smul embP1 _ _⟩
      · by_cases hi1 : i.1 = 1
        · have hidx : i = ⟨p - 1 - (p - 2), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]
          let w1 : T0_i ⟨p - 1 - (p - 2), by omega⟩ := ⟨π0 _ v, ⟨v, rfl⟩⟩
          have hpow : (e0 ^ (p - 1)) w1.1 = e0 (eq1p w1).1 := by
            have he_pow : e0 ^ (p - 1) = e0 * e0 ^ (p - 2) := by
              rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
            rw [he_pow, Module.End.mul_apply, heq1p_e w1]
          rw [show π0 ⟨p - 1 - (p - 2), by omega⟩ v = w1.1 from rfl, hpow]
          refine Submodule.mem_sup_right ?_
          have hmap := he0_maps ⟨p - 1, by omega⟩ (by dsimp only; omega) _ (eq1p w1).2
          have hidxp : (⟨p - 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidxp] at hmap
        · rw [he0_pow_W_zero i (by omega) (π0 i v) ⟨v, rfl⟩]
          exact zero_mem _
    · refine sup_le ?_ ?_
      · rintro _ ⟨_, ⟨ω, rfl⟩, rfl⟩
        refine ⟨(((p - 1).factorial : K)⁻¹) • emb0 ω, ?_⟩
        rw [map_smul, he0_p1_emb0 ω, smul_smul, inv_mul_cancel₀ hfact_ne, one_smul]
      · intro v hv
        obtain ⟨ω, hω⟩ := eWp.surjective ⟨v, hv⟩
        obtain ⟨z, hz⟩ := hμ_surj ω
        let w1 := eq1p.symm (eWp1 z)
        refine ⟨w1.1, ?_⟩
        have hpow : (e0 ^ (p - 1)) w1.1 = e0 (eWp1 z).1 := by
          have hstep : (e0 ^ (p - 2)) w1.1 = (eWp1 z).1 := by
            rw [← heq1p_e w1, eq1p.apply_symm_apply]
          have he_pow : e0 ^ (p - 1) = e0 * e0 ^ (p - 2) := by
            rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
          rw [he_pow, Module.End.mul_apply, hstep]
        rw [hpow]
        change e0 (embP1 z) = v
        rw [he0_embP1 z, hz]
        exact congrArg Subtype.val hω
  have himDeltaW_le : imDeltaW ≤ T0_i ⟨p - 1, by omega⟩ := by
    rintro _ ⟨z, _, rfl⟩
    change embP1 z ∈ LinearMap.range (π0 ⟨p - 1, by omega⟩)
    rw [← hembP1_range]; exact ⟨z, rfl⟩
  have hdisj_top : Disjoint imDeltaW (T0_i ⟨p, Nat.lt_succ_self p⟩) := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rcases himDeltaW_le hv1 with ⟨u₁, hu₁⟩
    rcases hv2 with ⟨u₂, hu₂⟩
    have h1 : π0 ⟨p - 1, by omega⟩ v = v := by rw [← hu₁, hπ_idem]
    have h2 : π0 ⟨p - 1, by omega⟩ v = 0 := by
      rw [← hu₂]
      exact hπ_orth ⟨p - 1, by omega⟩ ⟨p, Nat.lt_succ_self p⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega) u₂
    exact h1.symm.trans h2
  have hdim_bl_p : finrank K (BottomLayer D0 p) = 2 * dim_p := by
    have hnum_eq : layerNum D0 p = imDeltaW ⊔ T0_i ⟨p, Nat.lt_succ_self p⟩ := by
      rw [layerNum, hrange_D0_p1, inf_eq_right, ← hrange_D0_p1]
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hp1, hD0_p]
      rfl
    have hden_bot : layerDen D0 p = ⊥ := by
      ext ⟨v, hv⟩
      simp only [layerDen, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
        Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_inf, hD0_p, LinearMap.range_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨zero_mem _, rfl⟩⟩
    have hbl_eq_num : finrank K (BottomLayer D0 p) = finrank K (layerNum D0 p) :=
      (Submodule.quotEquivOfEqBot _ hden_bot).finrank_eq
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq imDeltaW (T0_i ⟨p, Nat.lt_succ_self p⟩)
    rw [hdisj_top.eq_bot, finrank_bot, add_zero] at hsup
    have him_dim : finrank K imDeltaW = dim_p := by
      dsimp only [imDeltaW, dim_p]
      rw [← (Submodule.equivMapOfInjective embP1 hembP1_inj _).finrank_eq,
        (LinearEquiv.ofInjective Δ hΔ_inj).finrank_eq.symm]
    have htop_dim : finrank K (T0_i ⟨p, Nat.lt_succ_self p⟩) = dim_p := eWp.finrank_eq.symm
    rw [hbl_eq_num, hnum_eq, hsup, him_dim, htop_dim]; ring
  have hmem_num_p1 : ∀ z ∈ LinearMap.ker μ, embP1 z ∈ layerNum D0 (p - 1) := fun z hz ↦ by
    have he_zero : e0 (embP1 z) = 0 := by rw [he0_embP1 z, LinearMap.mem_ker.mp hz, map_zero]
    have hker : embP1 z ∈ LinearMap.ker D0 := LinearMap.mem_ker.mpr (hD0_ker_of_e0 z he_zero)
    have hrng : embP1 z ∈ LinearMap.range (D0 ^ (p - 2)) := by
      let w1 := eq1p.symm (eWp1 z)
      refine ⟨w1.1, ?_⟩
      have he_eq : (e0 ^ (p - 2)) w1.1 = embP1 z := by
        rw [← heq1p_e w1, eq1p.apply_symm_apply]; rfl
      rw [hD0_p2_on_1 w1.1 w1.2 (he_eq.symm ▸ he_zero), he_eq]
    exact Submodule.mem_inf.mpr ⟨hker, by simpa [Nat.sub_sub] using hrng⟩
  let f0_num : LinearMap.ker μ →ₗ[K] layerNum D0 (p - 1) :=
    { toFun := fun z ↦ ⟨embP1 z.1, hmem_num_p1 z.1 z.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add embP1 _ _)
      map_smul' := fun r z ↦ Subtype.ext (map_smul embP1 r z.1) }
  let Ψ0 : LinearMap.ker μ →ₗ[K] BottomLayer D0 (p - 1) :=
    (layerDen D0 (p - 1)).mkQ.comp f0_num
  have hΨ0_ker : (LinearMap.range Δ).comap (LinearMap.ker μ).subtype ≤ LinearMap.ker Ψ0 := by
    rintro ⟨z, hz⟩ ⟨ω, hω⟩
    rw [LinearMap.mem_ker, show Ψ0 ⟨z, hz⟩ = Submodule.Quotient.mk ⟨embP1 z, hmem_num_p1 z hz⟩
      from rfl, Submodule.Quotient.mk_eq_zero]
    refine ⟨(hmem_num_p1 z hz).1, ?_⟩
    rw [hrange_D0_p1]
    exact Submodule.mem_sup_left ⟨z, ⟨ω, hω⟩, rfl⟩
  let Ψ := Submodule.liftQ _ Ψ0 hΨ0_ker
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    have hmem : embP1 z ∈ LinearMap.range (D0 ^ (p - 1)) := by
      have h0 : Submodule.Quotient.mk (p := layerDen D0 (p - 1))
          ⟨embP1 z, hmem_num_p1 z hz⟩ = 0 := hq
      exact ((Submodule.Quotient.mk_eq_zero _).mp h0).2
    rw [hrange_D0_p1, Submodule.mem_sup] at hmem
    rcases hmem with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
    have hproj : π0 ⟨p - 1, by omega⟩ (embP1 z) = π0 ⟨p - 1, by omega⟩ u₁ := by
      rcases hu₂ with ⟨v₂, hv₂⟩
      have h2 : π0 ⟨p - 1, by omega⟩ u₂ = 0 := by
        rw [← hv₂]
        exact hπ_orth ⟨p - 1, by omega⟩ ⟨p, Nat.lt_succ_self p⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega) v₂
      rw [← hsum, map_add, h2, add_zero]
    have hself1 : π0 ⟨p - 1, by omega⟩ (embP1 z) = embP1 z := by
      rcases (eWp1 z).2 with ⟨v₁, hv₁⟩
      change π0 ⟨p - 1, by omega⟩ (eWp1 z).1 = (eWp1 z).1
      rw [← hv₁, hπ_idem]
    have hself2 : π0 ⟨p - 1, by omega⟩ u₁ = u₁ := by
      rcases himDeltaW_le hu₁ with ⟨v₁, hv₁⟩
      rw [← hv₁, hπ_idem]
    rw [hself1, hself2] at hproj
    rcases hu₁ with ⟨z', hz', hz'eq⟩
    have hzz' : z = z' := hembP1_inj (hproj.trans hz'eq.symm)
    subst hzz'
    exact hz'
  have hΨ_eq : ∀ q, Ψ (xH q) = bottomLayerMap D0 x0 hcomm (p - 1) (Ψ q) := fun q ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩
    change Submodule.Quotient.mk (p := layerDen D0 (p - 1)) ⟨embP1 _, _⟩ =
      Submodule.Quotient.mk (p := layerDen D0 (p - 1)) ⟨x0 (embP1 z), _⟩
    congr 1; apply Subtype.ext
    exact hembP1_x z
  have hdim_H : finrank K (LinearMap.ker μ ⧸ (LinearMap.range Δ).comap (LinearMap.ker μ).subtype) +
      2 * dim_p = dim_p1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker μ
    rw [LinearMap.range_eq_top.mpr hμ_surj, finrank_top] at hrn
    have hquot := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype)
    have hcomap_dim : finrank K ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype) = dim_p := by
      have hle : LinearMap.range Δ ≤ LinearMap.ker μ := by
        rintro _ ⟨ω, rfl⟩
        exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hμΔ ω)
      have hmap : Submodule.map (LinearMap.ker μ).subtype
          ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype) = LinearMap.range Δ := by
        ext z; simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_comap]
        exact ⟨by rintro ⟨⟨_, _⟩, hw, rfl⟩; exact hw, fun hw ↦ ⟨⟨z, hle hw⟩, hw, rfl⟩⟩
      rw [(Submodule.equivMapOfInjective (LinearMap.ker μ).subtype Subtype.val_injective
            ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype)).finrank_eq, hmap,
        (LinearEquiv.ofInjective Δ hΔ_inj).finrank_eq.symm]
    omega
  obtain ⟨hbc, hsp⟩ := hook_top_squeeze p hp_odd hp3 hcomm hD0_p dim_p dim_p1 hdim_T0 hdim_H
    hdim_bl_p Ψ hΨ_inj hΨ_eq
  exact ⟨hbc, hsp, hsdim_x0_raw⟩

/-- Helper: concrete `D0`/`e0` power and embedding identities on any submodule `T0` of
`⋀[K]^p (A × A)`, parameterized by `T0` and maps to avoid `whnf` unfolding `hookCasimir`. -/
private lemma hook_top_D0_facts (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp1 : 1 ≤ p)
    (hp3 : 3 ≤ p) (T0 : Submodule K (⋀[K]^p (A × A)))
    (e0 D0 : Module.End K T0) (π0 : Fin (p + 1) → Module.End K T0)
    (emb0 embP : (⋀[K]^p A) →ₗ[K] T0) (embP1 : ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] T0)
    (he0 : ∀ v : T0, (e0 v).1 = derivationExt p (hookE K A) v.1)
    (hD0 : ∀ v : T0, (D0 v).1 = (extMap p (1 + hookE K A) - 1) v.1)
    (hπ0 : ∀ (i : Fin (p + 1)) (v : T0), (π0 i v).1 = hookProj K A p i v.1)
    (hemb0 : ∀ ω, (emb0 ω).1 = hookEmbed0 K A p ω)
    (hembP : ∀ ω, (embP ω).1 = hookEmbedP K A p ω)
    (hembP1 : ∀ z, (embP1 z).1 = hookEmbedP1 K A p hp1 z) :
    D0 ^ p = 0 ∧
    D0 ^ (p - 1) = e0 ^ (p - 1) ∧
    (∀ ω, (e0 ^ (p - 1)) (emb0 ω) = ((p - 1).factorial : K) • embP1 (hookComul p hp1 ω)) ∧
    (∀ z, e0 (embP1 z) = embP (hookMul p hp1 z)) ∧
    (∀ z, e0 (embP1 z) = 0 → D0 (embP1 z) = 0) ∧
    (∀ v ∈ LinearMap.range (π0 ⟨p - 1 - (p - 2), by omega⟩),
      e0 ((e0 ^ (p - 2)) v) = 0 → (D0 ^ (p - 2)) v = (e0 ^ (p - 2)) v) := by
  let D_amb : Module.End K (⋀[K]^p (A × A)) := extMap p (1 + hookE K A) - 1
  have hD0_pow_val : ∀ (k : ℕ) (v : T0), ((D0 ^ k) v).1 = (D_amb ^ k) v.1 := fun k ↦ by
    induction k with
    | zero => intro v; rfl
    | succ k ihk =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hD0]
      exact congrArg D_amb (ihk v)
  have he0_pow_val : ∀ (k : ℕ) (v : T0), ((e0 ^ k) v).1 =
      ((derivationExt p (hookE K A)) ^ k) v.1 := fun k ↦ by
    induction k with
    | zero => intro v; rfl
    | succ k ihk =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, he0]
      exact congrArg (derivationExt p (hookE K A)) (ihk v)
  have hUe : Commute (hookU K A p) (derivationExt p (hookE K A)) :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro v; apply Subtype.ext
    rw [hD0_pow_val, hookDP_pow_p_eq_zero p hp3]; rfl
  · apply LinearMap.ext; intro v; apply Subtype.ext
    rw [hD0_pow_val, he0_pow_val, hookDP_pow_p_sub_one p hp3]
  · intro ω; apply Subtype.ext
    rw [he0_pow_val, hemb0, SetLike.val_smul, hembP1,
      hookE_pow_embed0 p hp1 ω, hookF_embedP p hp_odd hp1 ω]
  · intro z; apply Subtype.ext
    rw [he0, hembP1, hembP, hookE_embedP1 p hp1 z]
  · intro z hz; apply Subtype.ext
    have he_zero : derivationExt p (hookE K A) (embP1 z).1 = 0 := by
      rw [← he0]; exact congrArg Subtype.val hz
    have hextE_zero : extMap p (hookE K A) (embP1 z).1 = 0 :=
      hookExtE_on_W_pos p ⟨p - 1, by omega⟩ (by dsimp only; omega)
        (by rw [hembP1, ← hookEmbedP1_range p hp1]; exact ⟨z, rfl⟩)
    rw [hD0, hookDP_decomp p, LinearMap.add_apply, hextE_zero, add_zero, ← hUe.eq,
      Module.End.mul_apply, he_zero, map_zero]; rfl
  · intro v hv he0v; apply Subtype.ext
    rw [hD0_pow_val, he0_pow_val]
    have hv_W : v.1 ∈ hookW K A p ⟨p - 1 - (p - 2), by omega⟩ := by
      rcases hv with ⟨w, rfl⟩; rw [hπ0]; exact hookProj_mem_W p _ w.1
    have hv_extE : extMap p (hookE K A) v.1 = 0 :=
      hookExtE_on_W_pos p ⟨p - 1 - (p - 2), by omega⟩ (by dsimp only; omega) hv_W
    have he_zero : derivationExt p (hookE K A) (((derivationExt p (hookE K A)) ^ (p - 2)) v.1) =
        0 := by rw [← he0_pow_val, ← he0]; exact congrArg Subtype.val he0v
    rw [hookDP_pow_of_extE_zero p (p - 2) hv_extE, hUe.symm.mul_pow (p - 2),
      (hUe.pow_left (p - 2)).pow_right (p - 2) |>.eq.symm, Module.End.mul_apply,
      hookU_pow_of_e_zero p (by omega) (p - 2) he_zero]

/-- Helper: concrete `sl_2` and Casimir invariance facts on `T0 = ker(C^2)`, split out of
`hook_top_summand` to keep kernel `whnf` fast. -/
private lemma hook_top_inv_facts (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    let T0 := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none))
    (∀ v : T0, hookCasimir K A p (hookCasimir K A p v.1) = 0) ∧
    (∀ v ∈ T0, derivationExt p (hookE K A) v ∈ T0) ∧
    (∀ v ∈ T0, derivationExt p (hookF K A) v ∈ T0) ∧
    (∀ v ∈ T0, hookCasimir K A p v ∈ T0) ∧
    (∀ i : Fin (p + 1), ∀ v ∈ T0, hookProj K A p i v ∈ T0) ∧
    (∀ v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩, v ∈ T0) ∧
    (∀ v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩, v ∈ T0) ∧
    (∀ v ∈ hookW K A p ⟨p - 1, by omega⟩, v ∈ T0) := by
  intro T0
  have hC2 : ∀ v : T0, hookCasimir K A p (hookCasimir K A p v.1) = 0 := fun v ↦ by
    have hv := LinearMap.mem_ker.mp v.2
    simpa [hookCasPoly, sq, Module.End.mul_apply] using hv
  have hmem_T0 : ∀ v, hookCasimir K A p (hookCasimir K A p v) = 0 → v ∈ T0 := fun v hv ↦ by
    rw [LinearMap.mem_ker]; simpa [hookCasPoly, sq, Module.End.mul_apply] using hv
  obtain ⟨_, _, _, _, hCe, hCf, _⟩ := hook_sl2_ext (K := K) (A := A) p
  refine ⟨hC2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; exact hmem_T0 _ <| by
      rw [← Module.End.mul_apply (hookCasimir K A p) (derivationExt p (hookE K A)), hCe.eq,
        Module.End.mul_apply (derivationExt p (hookE K A)),
        ← Module.End.mul_apply (hookCasimir K A p) (derivationExt p (hookE K A)), hCe.eq,
        Module.End.mul_apply (derivationExt p (hookE K A)), hC2 ⟨v, hv⟩, map_zero]
  · intro v hv; exact hmem_T0 _ <| by
      rw [← Module.End.mul_apply (hookCasimir K A p) (derivationExt p (hookF K A)), hCf.eq,
        Module.End.mul_apply (derivationExt p (hookF K A)),
        ← Module.End.mul_apply (hookCasimir K A p) (derivationExt p (hookF K A)), hCf.eq,
        Module.End.mul_apply (derivationExt p (hookF K A)), hC2 ⟨v, hv⟩, map_zero]
  · intro v hv; exact hmem_T0 _ (by rw [hC2 ⟨v, hv⟩, map_zero])
  · intro i v hv
    have hc := hookProj_commute_of_preserves_W (K := K) (A := A) p
      (hookCasimir_preserves_W (K := K) (A := A) p) i
    exact hmem_T0 _ <| by
      rw [← Module.End.mul_apply (hookCasimir K A p) (hookProj K A p i), hc.eq,
        Module.End.mul_apply (hookProj K A p i),
        ← Module.End.mul_apply (hookCasimir K A p) (hookProj K A p i), hc.eq,
        Module.End.mul_apply (hookProj K A p i), hC2 ⟨v, hv⟩, map_zero]
  · intro v hv
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd 0 (by omega)).1 v hv
    have hQ0 : hookQ K 0 = hookCasPoly K p none := by simp [hookQ, hookCasPoly]
    rw [LinearMap.mem_ker, ← hQ0]; exact h0
  · intro v hv
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd 0 (by omega)).2 v hv
    have hQ0 : hookQ K 0 = hookCasPoly K p none := by simp [hookQ, hookCasPoly]
    rw [LinearMap.mem_ker, ← hQ0]; exact h0
  · intro v hv
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd 1 (by omega)).2 v hv
    have hQ1 : hookQ K 1 = hookCasPoly K p none := by simp [hookQ, hookCasPoly]
    rw [LinearMap.mem_ker, ← hQ1]; exact h0

/-- Helper: concrete weight-projector, `sl_2`, and embedding properties on any submodule `T0` of
`⋀[K]^p (A × A)`, parameterized by `T0` and maps to keep elaboration heartbeats low. -/
private lemma hook_top_proj_facts (p : ℕ) [Fact p.Prime] [CharP K p] (hp1 : 1 ≤ p) (hp3 : 3 ≤ p)
    {x : Module.End K A} (T0 : Submodule K (⋀[K]^p (A × A)))
    (e0 f0 C0 x0 : Module.End K T0) (π0 : Fin (p + 1) → Module.End K T0)
    (emb0 embP : (⋀[K]^p A) →ₗ[K] T0) (embP1 : ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] T0)
    (he0 : ∀ v : T0, (e0 v).1 = derivationExt p (hookE K A) v.1)
    (hf0 : ∀ v : T0, (f0 v).1 = derivationExt p (hookF K A) v.1)
    (hC0 : ∀ v : T0, (C0 v).1 = hookCasimir K A p v.1)
    (hx0 : ∀ v : T0, (x0 v).1 = extMap p (LinearMap.prodMap x x) v.1)
    (hπ0 : ∀ (i : Fin (p + 1)) (v : T0), (π0 i v).1 = hookProj K A p i v.1)
    (hemb0 : ∀ ω, (emb0 ω).1 = hookEmbed0 K A p ω)
    (hembP : ∀ ω, (embP ω).1 = hookEmbedP K A p ω)
    (hembP1 : ∀ z, (embP1 z).1 = hookEmbedP1 K A p hp1 z) :
    Commute C0 e0 ∧
    Commute x0 e0 ∧
    (∀ i : Fin (p + 1), Commute x0 (π0 i)) ∧
    (∀ v : T0, ∑ i : Fin (p + 1), π0 i v = v) ∧
    (∀ (i : Fin (p + 1)) (v : T0), π0 i (π0 i v) = π0 i v) ∧
    (∀ (i j : Fin (p + 1)), i ≠ j → ∀ v : T0, π0 i (π0 j v) = 0) ∧
    (∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 i) → e0 v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩)) ∧
    (∀ (i : Fin (p + 1)) (hi : 0 < i.1) (v : T0),
      v ∈ LinearMap.range (π0 i) → f0 v ∈ LinearMap.range (π0 ⟨i.1 - 1, by omega⟩)) ∧
    (∀ (i : Fin (p + 1)) (v : T0),
      v ∈ LinearMap.range (π0 i) → C0 v ∈ LinearMap.range (π0 i)) ∧
    (∀ (i : Fin (p + 1)) (v : T0), v ∈ LinearMap.range (π0 i) →
      (4 : K) • f0 (e0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v) ∧
    (∀ (i : Fin (p + 1)) (hi : i.1 < p) (v : T0),
      v ∈ LinearMap.range (π0 ⟨i.1 + 1, by omega⟩) →
      (4 : K) • e0 (f0 v) = C0 v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v) ∧
    (∀ v ∈ LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩), e0 v = 0) ∧
    Function.Injective emb0 ∧
    Function.Injective embP ∧
    Function.Injective embP1 ∧
    LinearMap.range emb0 = LinearMap.range (π0 ⟨0, Nat.zero_lt_succ p⟩) ∧
    LinearMap.range embP = LinearMap.range (π0 ⟨p, Nat.lt_succ_self p⟩) ∧
    LinearMap.range embP1 = LinearMap.range (π0 ⟨p - 1, by omega⟩) ∧
    (∀ ω, emb0 (extMap p x ω) = x0 (emb0 ω)) ∧
    (∀ ω, embP (extMap p x ω) = x0 (embP ω)) ∧
    (∀ z, embP1 (TensorProduct.map (extMap (p - 1) x) x z) = x0 (embP1 z)) := by
  obtain ⟨_, _, _, _, hCe, _, _⟩ := hook_sl2_ext (K := K) (A := A) p
  have hmem_T0_i : ∀ (i : Fin (p + 1)) (v : T0),
      v ∈ LinearMap.range (π0 i) ↔ v.1 ∈ hookW K A p i := fun i v ↦ by
    constructor
    · rintro ⟨w, rfl⟩; rw [hπ0]; exact hookProj_mem_W p i w.1
    · intro hv; exact ⟨v, Subtype.ext (by rw [hπ0]; exact hookProj_eq_self_of_mem_W p i hv)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    rw [Module.End.mul_apply, Module.End.mul_apply, hC0, he0, he0, hC0]
    exact LinearMap.congr_fun hCe.eq v.1
  · rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    rw [Module.End.mul_apply, Module.End.mul_apply, hx0, he0, he0, hx0]
    have hxE : Commute (hookE K A) (LinearMap.prodMap x x) := by
      rw [Commute, SemiconjBy]; apply LinearMap.ext; rintro ⟨a, b⟩; simp [hookE]
    exact LinearMap.congr_fun (commute_derivationExt_extMap p hxE).symm.eq v.1
  · intro i
    have hx_pres : ∀ j : Fin (p + 1), ∀ v ∈ hookW K A p j,
        extMap p (LinearMap.prodMap x x) v ∈ hookW K A p j := by
      rintro j _ ⟨z, rfl⟩
      exact ⟨TensorProduct.map (extMap j.1 x) (extMap (p - j.1) x) z,
        (LinearMap.congr_fun (extProdSummand_naturality x x p j) z).symm⟩
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v; apply Subtype.ext
    rw [Module.End.mul_apply, Module.End.mul_apply, hx0, hπ0, hπ0, hx0]
    exact LinearMap.congr_fun (hookProj_commute_of_preserves_W p hx_pres i).eq v.1
  · intro v; apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have hsum : ∑ i : Fin (p + 1), (π0 i v).1 = ∑ i : Fin (p + 1), hookProj K A p i v.1 :=
      Finset.sum_congr rfl fun i _ ↦ hπ0 i v
    rw [hsum]
    have := LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v.1
    simpa [LinearMap.coe_sum, Finset.sum_apply] using this
  · intro i v; apply Subtype.ext
    rw [hπ0, hπ0]; exact hookProj_eq_self_of_mem_W p i (hookProj_mem_W p i v.1)
  · intro i j hij v; apply Subtype.ext
    rw [hπ0, hπ0]; exact hookProj_eq_zero_of_mem_W_ne p hij (hookProj_mem_W p j v.1)
  · intro i hi v hv
    rw [hmem_T0_i, he0]; exact hookE_maps_W p i hi ((hmem_T0_i i v).mp hv)
  · intro i hi v hv
    rw [hmem_T0_i, hf0]; exact hookF_maps_W p i hi ((hmem_T0_i i v).mp hv)
  · intro i v hv
    rw [hmem_T0_i, hC0]; exact hookCasimir_preserves_W p i ((hmem_T0_i i v).mp hv)
  · intro i v hv; apply Subtype.ext
    rw [SetLike.val_smul, hf0, he0, Submodule.coe_sub, hC0, SetLike.val_smul]
    exact hook_four_fe_on_W p i ((hmem_T0_i i v).mp hv)
  · intro i hi v hv; apply Subtype.ext
    rw [SetLike.val_smul, he0, hf0, Submodule.coe_sub, hC0, SetLike.val_smul]
    have h1 := hook_four_ef_on_W p ⟨i.1 + 1, by omega⟩ (by dsimp only; omega)
      ((hmem_T0_i _ v).mp hv)
    simpa only [Nat.add_sub_cancel] using h1
  · intro v hv; apply Subtype.ext
    rw [he0]; exact hookE_on_W_last p ((hmem_T0_i _ v).mp hv)
  · intro ω₁ ω₂ h
    exact hookEmbed0_injective p (by rw [← hemb0, ← hemb0]; exact congrArg Subtype.val h)
  · intro ω₁ ω₂ h
    exact hookEmbedP_injective p (by rw [← hembP, ← hembP]; exact congrArg Subtype.val h)
  · intro z₁ z₂ h
    exact hookEmbedP1_injective p hp1 (by rw [← hembP1, ← hembP1]; exact congrArg Subtype.val h)
  · ext v; rw [hmem_T0_i, ← hookEmbed0_range]
    exact ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, by rw [← hemb0]; exact congrArg Subtype.val hω⟩,
      fun ⟨ω, hω⟩ ↦ ⟨ω, Subtype.ext (by rw [hemb0]; exact hω)⟩⟩
  · ext v; rw [hmem_T0_i, ← hookEmbedP_range]
    exact ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, by rw [← hembP]; exact congrArg Subtype.val hω⟩,
      fun ⟨ω, hω⟩ ↦ ⟨ω, Subtype.ext (by rw [hembP]; exact hω)⟩⟩
  · ext v; rw [hmem_T0_i, ← hookEmbedP1_range p hp1]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hembP1]; exact congrArg Subtype.val hz⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext (by rw [hembP1]; exact hz)⟩⟩
  · intro ω; apply Subtype.ext; rw [hemb0, hx0, hemb0]; exact (hookEmbed0_equivariant p x ω).symm
  · intro ω; apply Subtype.ext; rw [hembP, hx0, hembP]; exact (hookEmbedP_equivariant p x ω).symm
  · intro z; apply Subtype.ext
    rw [hembP1, hx0, hembP1]; exact (hookEmbedP1_equivariant p hp1 x z).symm

/-- Helper (Phase 3B): on the top Casimir block `T_top = ker(C^2)`, `F_{p - 1}(T_top) ≃ₗ H`
`x`-equivariantly, `sdimSP(T_top) = sdim(xH)`, and
`sdim(x_0) = 2 * sdim(Λ^p A) - sdim(A) * sdim(Λ^(p - 1) A)`. -/
private lemma hook_top_summand (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K A} (hx : IsUnipotent x)
    (hx_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)),
      extMap p (LinearMap.prodMap x x) v ∈
        LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)))
    (hD_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)),
      (extMap p (1 + hookE K A) - 1) v ∈
        LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)))
    (hcomm : Commute ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
      ((extMap p (LinearMap.prodMap x x)).restrict hx_inv))
    (hp1 : 1 ≤ p)
    (hker_inv : ∀ z ∈ LinearMap.ker (hookMul (K := K) (A := A) p hp1),
      TensorProduct.map (extMap (p - 1) x) x z ∈ LinearMap.ker (hookMul (K := K) (A := A) p hp1))
    (hsub_inv : ∀ z ∈ (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
        (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype,
      ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) z ∈
        (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
          (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype) :
    let xH := Submodule.mapQ _ _ ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv)
      hsub_inv
    (∀ c : ℕ, blockCount xH c =
      blockCount (bottomLayerMap ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
        ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm (p - 1)) c) ∧
    sdimSP p ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
      ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm = sdim p xH ∧
    sdim p ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) =
      2 * sdim p (extMap p x) - sdim p x * sdim p (extMap (p - 1) x) := by
  intro xH
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨t, ht⟩ := hp_odd; omega
  have hp_ne2 : p ≠ 2 := by omega
  have hinv := hook_top_inv_facts (K := K) (A := A) p hp_odd hp3
  let T0 := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none))
  let e0 : Module.End K T0 := (derivationExt p (hookE K A)).restrict hinv.2.1
  let f0 : Module.End K T0 := (derivationExt p (hookF K A)).restrict hinv.2.2.1
  let C0 : Module.End K T0 := (hookCasimir K A p).restrict hinv.2.2.2.1
  let π0 (i : Fin (p + 1)) : Module.End K T0 := (hookProj K A p i).restrict (hinv.2.2.2.2.1 i)
  let emb0 : (⋀[K]^p A) →ₗ[K] T0 :=
    (hookEmbed0 K A p).codRestrict T0 fun ω ↦
      hinv.2.2.2.2.2.1 _ (by rw [← hookEmbed0_range]; exact ⟨ω, rfl⟩)
  let embP : (⋀[K]^p A) →ₗ[K] T0 :=
    (hookEmbedP K A p).codRestrict T0 fun ω ↦
      hinv.2.2.2.2.2.2.1 _ (by rw [← hookEmbedP_range]; exact ⟨ω, rfl⟩)
  let embP1 : ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] T0 :=
    (hookEmbedP1 K A p hp1).codRestrict T0 fun z ↦
      hinv.2.2.2.2.2.2.2 _ (by rw [← hookEmbedP1_range p hp1]; exact ⟨z, rfl⟩)
  have hD0 := hook_top_D0_facts p hp_odd hp1 hp3 T0 e0
    ((extMap p (1 + hookE K A) - 1).restrict hD_inv) π0 emb0 embP embP1
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hpr := hook_top_proj_facts p hp1 hp3 T0 e0 f0 C0
    ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) π0 emb0 embP embP1
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have habs := hook_top_abstract_all
    (T0 := T0) (Vp := ⋀[K]^p A) (Vp1 := (⋀[K]^(p - 1) A) ⊗[K] A)
    p hp_odd hp1 hp3 e0 f0 C0
    ((extMap p (LinearMap.prodMap x x)).restrict hx_inv)
    ((extMap p (1 + hookE K A) - 1).restrict hD_inv)
    (extMap p x) (TensorProduct.map (extMap (p - 1) x) x) π0
    (isUnipotent_restrict (isUnipotent_extMap p (isUnipotent_prodMap_self hx) p) hx_inv) hcomm
    (fun v ↦ Subtype.ext (hinv.1 v))
    hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2.1 hpr.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.1
    (hookMul (K := K) (A := A) p hp1) (hookMul_surjective p hp1)
    (hookComul (K := K) (A := A) p hp1) (hookComul_injective p hp1) (hookMul_comp_hookComul p hp1)
    hker_inv hsub_inv emb0 embP embP1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hD0.1 hD0.2.1 hD0.2.2.1 hD0.2.2.2.1 hD0.2.2.2.2.1 hD0.2.2.2.2.2
  refine ⟨habs.1, habs.2.1, ?_⟩
  rw [habs.2.2, sdim_tensorMap p hp_ne2 (isUnipotent_extMap p hx (p - 1)) hx,
    Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one]
  ring

/-- Helper: abstract assembly of `hook_check_claim1` from a primary decomposition, keeping the
ambient exterior-power spaces opaque so `isDefEq` never unfolds `CliffordAlgebra`. -/
private lemma hook_assemble_from_decomp {V₁ V₂ H : Type*} [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (p : ℕ) [Fact p.Prime] [CharP K p] {Q : HookIdx p → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    {D₁ x₁ : Module.End K V₁} {D₂ x₂ : Module.End K V₂} {xH : Module.End K H}
    {Di xi : ∀ i, Module.End K (Q i)}
    (hc₁ : Commute D₁ x₁) (hc₂ : Commute D₂ x₂) (hci : ∀ i, Commute (Di i) (xi i))
    (hxi_unip : ∀ i, IsUnipotent (xi i))
    (eExt : V₁ ≃ₗ[K] V₂) (heExt_D : ∀ z, eExt (D₁ z) = D₂ (eExt z))
    (heExt_x : ∀ z, eExt (x₁ z) = x₂ (eExt z))
    (eDec : (∀ i, Q i) ≃ₗ[K] V₂)
    (hD_inter : ∀ v, eDec (LinearMap.piMap Di v) = D₂ (eDec v))
    (hx_inter : ∀ v, eDec (LinearMap.piMap xi v) = x₂ (eDec v))
    (htop_bc : ∀ c, blockCount xH c =
      blockCount (bottomLayerMap (Di none) (xi none) (hci none) (p - 1)) c)
    (htop_sp : sdimSP p (Di none) (xi none) (hci none) = sdim p xH)
    (hnontop_bc : ∀ k c,
      blockCount (bottomLayerMap (Di (some k)) (xi (some k)) (hci (some k)) (p - 1)) c = 0)
    (hnontop_sp : ∀ k,
      sdimSP p (Di (some k)) (xi (some k)) (hci (some k)) = -sdim p (xi (some k)))
    (eCC s0 : ZMod p) (heCC : eCC = -sdim p x₂) (hs0 : sdim p (xi none) = s0) :
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D₁ x₁ hc₁ (p - 1)) c) ∧
    sdimSP p D₁ x₁ hc₁ - eCC = sdim p xH + s0 := by
  constructor
  · intro c
    rw [blockCount_bottomLayerMap_conj hc₁ hc₂ eExt heExt_D heExt_x,
      ← blockCount_bottomLayerMap_conj (commute_piMap hci) hc₂ eDec hD_inter hx_inter,
      blockCount_bottomLayerMap_piMap hci, Fintype.sum_option]
    have hzero : ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)},
        blockCount (bottomLayerMap (Di (some k)) (xi (some k)) (hci (some k)) (p - 1)) c = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hnontop_bc k c
    rw [hzero, add_zero]
    exact htop_bc c
  · have hsdimSP_eq : sdimSP p D₁ x₁ hc₁ =
        sdim p xH - ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}, sdim p (xi (some k)) := by
      rw [sdimSP_conj p hc₁ hc₂ eExt heExt_D heExt_x,
        ← sdimSP_conj p (commute_piMap hci) hc₂ eDec hD_inter hx_inter,
        sdimSP_piMap p hci hxi_unip, Fintype.sum_option, htop_sp]
      have hsum : ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)},
          sdimSP p (Di (some k)) (xi (some k)) (hci (some k)) =
          -(∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}, sdim p (xi (some k))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hnontop_sp k
      rw [hsum, sub_eq_add_neg]
    have hsdim2_eq : sdim p x₂ = s0 +
        ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}, sdim p (xi (some k)) := by
      rw [← OddPBarrier.sdim_conj p _ _ eDec hx_inter, sdim_piMap p xi hxi_unip, Fintype.sum_option,
        hs0]
    rw [hsdimSP_eq, heCC, sub_neg_eq_add, hsdim2_eq]
    ring

/-- **Hook-check Claim 1** (`results/half-spin-oddp-hook-check.md` §1, `a392de0`):
for every odd prime `p`, field `K` of characteristic `p`, and finite-dimensional `A` with unipotent
`x : End_K(A)`:
on `T = Λ^p(A ⊗ K²)` with commuting operators `x_T = Λ^p(x ⊗ 1)` and `y_T = Λ^p(1 ⊗ J_2)`
(`D = y_T - 1`):
1. `μ ∘ Δ = 0` on `Λ^p A`, and both `Δ` and `μ` are `x`-equivariant.
2. `H = ker μ / im Δ` is `x`-equivariantly isomorphic to the `(p - 1)`-th layer
   `F_{p - 1}(Λ^p(A ⊠ J_2^P))` (hence identical full Jordan type).
3. `e_CC = e_H` in `ZMod p`, where
   `e_CC = sdimSP p D x_T - [t^p] P̄_A(-t)^2` and
   `e_H = sdim p x_H - sdim p x * sdim p (extMap (p - 1) x) + 2 * sdim p (extMap p x)`. -/
theorem hook_check_claim1 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K A} (hx : IsUnipotent x) :
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
    let xT : Module.End K (⋀[K]^p (A ⊗[K] (Fin 2 → K))) :=
      extMap p (TensorProduct.map x (1 : Module.End K (Fin 2 → K)))
    let yT : Module.End K (⋀[K]^p (A ⊗[K] (Fin 2 → K))) :=
      extMap p (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2))
    let D : Module.End K (⋀[K]^p (A ⊗[K] (Fin 2 → K))) := yT - 1
    have hcomm : Commute D xT := commute_hook_D_xT p x
    have hker_inv : ∀ z ∈ LinearMap.ker (hookMul (K := K) (A := A) p hp1),
        TensorProduct.map (extMap (p - 1) x) x z ∈
          LinearMap.ker (hookMul (K := K) (A := A) p hp1) := fun z hz ↦ by
      rw [LinearMap.mem_ker] at hz ⊢
      rw [hookMul_equivariant, hz, map_zero]
    have hsub_inv : ∀ z ∈ (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
          (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype,
        ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) z ∈
          (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
            (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype := by
      rintro ⟨z, hz⟩ ⟨ω, hω⟩
      exact ⟨extMap p x ω, by
        change hookComul p hp1 (extMap p x ω) = TensorProduct.map (extMap (p - 1) x) x z
        rw [← hookComul_equivariant, hω]; rfl⟩
    let xH : Module.End K (LinearMap.ker (hookMul (K := K) (A := A) p hp1) ⧸
        (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
          (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype) :=
      Submodule.mapQ _ _ ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) hsub_inv
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D xT hcomm (p - 1)) c) ∧
    sdimSP p D xT hcomm - (ccExpectedPoly p x 2).coeff p =
      sdim p xH - sdim p x * sdim p (extMap (p - 1) x) + 2 * sdim p (extMap p x) := by
  intro hp1 xT yT D hcomm hker_inv hsub_inv xH
  -- Step 1: Transport `(D, xT)` from `Λ^p(A ⊗ K²)` to `(DP, xP)` on `Λ^p(A × A)`.
  let eAU := tensorFinTwoEquiv K A
  let eExt : (⋀[K]^p (A ⊗[K] (Fin 2 → K))) ≃ₗ[K] (⋀[K]^p (A × A)) :=
    LinearEquiv.ofLinearMap (exteriorPower.map p eAU.toLinearMap)
      (exteriorPower.map p eAU.symm.toLinearMap)
      (by
        rw [← exteriorPower.map_comp]
        have h : eAU.toLinearMap.comp eAU.symm.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro v; simp
        rw [h, exteriorPower.map_id])
      (by
        rw [← exteriorPower.map_comp]
        have h : eAU.symm.toLinearMap.comp eAU.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro v; simp
        rw [h, exteriorPower.map_id])
  let xP : Module.End K (⋀[K]^p (A × A)) := extMap p (LinearMap.prodMap x x)
  let DP : Module.End K (⋀[K]^p (A × A)) := extMap p (1 + hookE K A) - 1
  have heExt_x : ∀ z, eExt (xT z) = xP (eExt z) := fun z ↦ by
    change (exteriorPower.map p eAU.toLinearMap).comp (exteriorPower.map p _) z =
      (exteriorPower.map p _).comp (exteriorPower.map p eAU.toLinearMap) z
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, tensorFinTwoEquiv_intertwine_x]
  have heExt_D : ∀ z, eExt (D z) = DP (eExt z) := fun z ↦ by
    have hy : eExt (yT z) = extMap p (1 + hookE K A) (eExt z) := by
      change (exteriorPower.map p eAU.toLinearMap).comp (exteriorPower.map p _) z =
        (exteriorPower.map p _).comp (exteriorPower.map p eAU.toLinearMap) z
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, tensorFinTwoEquiv_intertwine_y]
    simp only [D, DP, LinearMap.sub_apply, Module.End.one_apply, map_sub, hy]
  have hcommP : Commute DP xP := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro w
    have h1 := congrArg eExt (LinearMap.congr_fun hcomm.eq (eExt.symm w))
    simp only [Module.End.mul_apply] at h1 ⊢
    rw [heExt_D, heExt_x, heExt_x, heExt_D, eExt.apply_symm_apply] at h1
    exact h1
  -- Step 2: Primary decomposition under the Casimir operator `C`.
  obtain ⟨hxC, hDC, hcop, hann⟩ := hook_casimir_annihilates (A := A) p hp_odd x
  obtain ⟨eDec, _, hDec_comm⟩ := primary_decomp_of_pairwise_coprime (hookCasimir K A p)
    (hookCasPoly K p) hcop hann
  obtain ⟨hx_inv, hx_inter⟩ := hDec_comm xP hxC
  obtain ⟨hD_inv, hD_inter⟩ := hDec_comm DP hDC
  let Di (i : HookIdx p) : Module.End K _ := DP.restrict (hD_inv i)
  let xi (i : HookIdx p) : Module.End K _ := xP.restrict (hx_inv i)
  have hcomm_i : ∀ i : HookIdx p, Commute (Di i) (xi i) := fun i ↦ by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
    apply Subtype.ext
    exact LinearMap.congr_fun hcommP.eq v.1
  have hxP_unip : IsUnipotent xP := isUnipotent_extMap p (isUnipotent_prodMap_self hx) p
  have hxi_unip : ∀ i : HookIdx p, IsUnipotent (xi i) := fun i ↦
    isUnipotent_restrict hxP_unip (hx_inv i)
  have htop := hook_top_summand p hp_odd hx (hx_inv none) (hD_inv none) (hcomm_i none)
    hp1 hker_inv hsub_inv
  have hnontop := fun k ↦ hook_nontop_summand p hp_odd hx k (hx_inv (some k))
    (hD_inv (some k)) (hcomm_i (some k))
  -- Step 3: Assemble both goals from the primary decomposition.
  have hres := hook_assemble_from_decomp p hcomm hcommP hcomm_i hxi_unip eExt heExt_D heExt_x
    eDec hD_inter hx_inter htop.1 htop.2.1 (fun k c ↦ (hnontop k).1 c) (fun k ↦ (hnontop k).2)
    ((ccExpectedPoly p x 2).coeff p)
    (2 * sdim p (extMap p x) - sdim p x * sdim p (extMap (p - 1) x))
    (ccExpectedPoly_two_coeff_eq_neg_sdim p hp_odd hx) htop.2.2
  refine ⟨hres.1, ?_⟩
  rw [hres.2]
  ring

end HookCheckClaim1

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
