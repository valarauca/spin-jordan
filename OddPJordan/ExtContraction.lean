module

public import OddPBarrier.Basic

set_option linter.style.header false

/-!
# Exterior Contraction and Derivation Bracket Toolkit

Shared multilinear exterior-power contraction (`extContract`, `extContractTensor`) and Lie
derivation identities (`derivationExt_add`, `derivationExt_smul`, `derivationExt_sub`,
`derivationExt_bracket`, `commute_derivationExt_extMap`, `derivationExt_pow_of_sq_zero`) used
across `OddPJordan.DegreePStrand`, `OddPJordan.HookCheck`, and `OddPJordan.CharZeroAndConnecting`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section ExtContraction

variable {K M W : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]

/-- Cycle permutation on `Fin r` shifting `a, a+1, …, a+m-1` up by 1 and sending `a+m ↦ a`. -/
def finShiftCycle {r : ℕ} (a : ℕ) : ∀ (m : ℕ), a + m < r → Equiv.Perm (Fin r)
  | 0, _ => 1
  | m + 1, hm =>
      Equiv.swap (⟨a, by omega⟩ : Fin r) (⟨a + m + 1, hm⟩ : Fin r) *
        finShiftCycle a m (by omega)

lemma finShiftCycle_sign {r : ℕ} (a : ℕ) :
    ∀ (m : ℕ) (hm : a + m < r), (Equiv.Perm.sign (finShiftCycle a m hm) : ℤ) = (-1 : ℤ) ^ m
  | 0, _ => by simp [finShiftCycle]
  | m + 1, hm => by
      rw [finShiftCycle, map_mul, Units.val_mul, finShiftCycle_sign a m (by omega)]
      have hne : (⟨a, by omega⟩ : Fin r) ≠ ⟨a + m + 1, hm⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [Equiv.Perm.sign_swap hne]
      simp [pow_succ']

lemma finShiftCycle_apply {r : ℕ} (a : ℕ) :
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
lemma derivationExt_pow_of_sq_zero {V : Type*} [AddCommGroup V] [Module K V]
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
lemma exteriorPower_ofEq_ιMulti {V : Type*} [AddCommGroup V] [Module K V]
    {a b : ℕ} (h : a = b) (w : Fin a → V) :
    LinearEquiv.ofEq (⋀[K]^a V) (⋀[K]^b V) (congrArg (fun m ↦ ⋀[K]^m V) h)
      (exteriorPower.ιMulti K a w) =
      exteriorPower.ιMulti K b (w ∘ Fin.cast h.symm) := by
  subst h; rfl

end ExtContraction

end OddPJordan
