module

public import OddPBarrier.Restriction
public import Mathlib.LinearAlgebra.Trace

set_option linter.style.header false

/-!
# Barrier B-O1 / Q2: Equivalence of `(S)` (`n_1(Λ^odd L) = 0`) and the Parity Law `P(d)`

Formalizes **Barrier B-O1 / Q2** (`results/half-spin-oddp-n1-contra.md` §2, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-contra.md` row 1, `632c10a`):

Attempting to prove `n_1(Λ^odd L) = 0` for all all-even unipotent `L` cannot bypass the full
block-parity law `P(d)` for every single even block `J_d`. Any failure of `P(d)` — i.e., any
wrong-parity block `J_k` (`p ∤ k`, `k ≢ a + 1 (mod 2)`) inside `Λ^a(J_d)` for even `d` — forces a
trivial summand `J_1` in `Λ^odd(L)` for an explicit 2-block or 3-block all-even operator `L`:

* **`blockCount_tensor_jordanBlock_two`**: for `2 ≤ m` and `¬ p ∣ m` in characteristic `p`,
  `J_2 ⊗ J_m ≅ J_{m + 1} ⊕ J_{m - 1}`.
* **`n1_tensor_self_pos`**: for `1 ≤ k` and `¬ p ∣ k` in characteristic `p`,
  `1 ≤ n1 (J_k ⊗ J_k)` (since `J_k ⊗ J_k^* ≅ End(J_k)` splits off `K · id` via the trace).
* **`barrier_BO1_wrong_parity_gives_trivial_odd`**: if `p` is an odd prime, `d` is even, `a ≤ d`,
  and `Λ^a(J_d)` has a block `J_k` with `¬ p ∣ k` and `k % 2 ≠ (a + 1) % 2`:
  - if `Even a` (so `Even k`), `L = J_d ⊕ J_k` is all-even and satisfies `1 ≤ n1 (extOdd L)`;
  - if `Odd a` (so `Odd k`), there exists even `m ≥ 2` with `¬ p ∣ m` and `k ∈ {m - 1, m + 1}`,
    so `L = J_d ⊕ J_2 ⊕ J_m` is all-even and satisfies `1 ≤ n1 (extOdd L)`.
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan
open scoped TensorProduct

section TensorBuildingBlocks

variable {K : Type*} [Field K]

private lemma isUnipotent_jordanBlock (d : ℕ) : IsUnipotent (jordanBlock K d) := by
  refine ⟨d, ?_⟩
  rw [jordanBlock_sub_one]
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [shift_pow_apply]
  simp [not_lt.mpr (by omega : d ≤ i.1 + d)]

/-- **Clebsch-Gordan splitting for `J_2 ⊗ J_m`** (`results/half-spin-oddp-n1-contra.md` §2,
`632c10a`): over a field `K` of characteristic `p`, if `2 ≤ m` and `¬ p ∣ m`, then
`J_2 ⊗ J_m ≅ J_{m + 1} ⊕ J_{m - 1}`. -/
theorem blockCount_tensor_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p]
    {m : ℕ} (hm : 2 ≤ m) (hndvd : ¬ p ∣ m) (c : ℕ) :
    blockCount (TensorProduct.map (jordanBlock K 2) (jordanBlock K m)) c =
      (if c = m + 1 then 1 else 0) + (if c = m - 1 then 1 else 0) := by
  let β : Module.End K (Fin m → K) := shift K m
  let F : Module.End K ((Fin m → K) × (Fin m → K)) :=
    { toFun := fun p ↦ (p.1 + β p.1 + p.2 + β p.2, p.2 + β p.2)
      map_add' := fun a b ↦ Prod.ext (by simp [map_add]; abel) (by simp [map_add]; abel)
      map_smul' := fun r a ↦ Prod.ext (by simp [map_smul, smul_add])
        (by simp [map_smul, smul_add]) }
  -- Identify `(Fin 2 → K) ⊗ (Fin m → K) ≃ (Fin m → K) × (Fin m → K)`
  let e : ((Fin 2 → K) ⊗[K] (Fin m → K)) ≃ₗ[K] ((Fin m → K) × (Fin m → K)) :=
    LinearEquiv.ofLinearMap
      (TensorProduct.lift
        { toFun := fun v ↦
            { toFun := fun x ↦ (v 0 • x, v 1 • x)
              map_add' := fun x₁ x₂ ↦ Prod.ext (smul_add _ _ _) (smul_add _ _ _)
              map_smul' := fun r x ↦ Prod.ext (smul_comm _ _ _) (smul_comm _ _ _) }
          map_add' := fun v₁ v₂ ↦ LinearMap.ext fun x ↦
            Prod.ext (add_smul _ _ _) (add_smul _ _ _)
          map_smul' := fun r v ↦ LinearMap.ext fun x ↦
            Prod.ext (mul_smul _ _ _) (mul_smul _ _ _) })
      (LinearMap.coprod
        (TensorProduct.mk K (Fin 2 → K) (Fin m → K) (Pi.single 0 1))
        (TensorProduct.mk K (Fin 2 → K) (Fin m → K) (Pi.single 1 1)))
      (LinearMap.ext fun ⟨x₀, x₁⟩ ↦ by simp)
      (TensorProduct.ext' fun v x ↦ by
        have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : K) +
            v 1 • Pi.single (1 : Fin 2) (1 : K) := by
          ext i; fin_cases i <;> simp
        simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coprod_apply, TensorProduct.mk_apply]
        rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', ← TensorProduct.add_tmul, ← hv])
  have he : ∀ z, e (TensorProduct.map (jordanBlock K 2) (jordanBlock K m) z) = F (e z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul v x =>
      have hj20 : jordanBlock K 2 v 0 = v 0 + v 1 := by
        simp [jordanBlock, shift]
      have hj21 : jordanBlock K 2 v 1 = v 1 := by
        simp [jordanBlock, shift]
      have hjm : jordanBlock K m x = x + β x := rfl
      refine Prod.ext ?_ ?_
      · change jordanBlock K 2 v 0 • jordanBlock K m x =
          v 0 • x + β (v 0 • x) + v 1 • x + β (v 1 • x)
        rw [hj20, hjm, map_smul, map_smul, add_smul, smul_add, smul_add]
        abel
      · change jordanBlock K 2 v 1 • jordanBlock K m x = v 1 • x + β (v 1 • x)
        rw [hj21, hjm, map_smul, smul_add]
    | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  rw [blockCount_conj' _ F e he c]
  set N : Module.End K ((Fin m → K) × (Fin m → K)) := F - 1
  have hN_apply : ∀ x₀ x₁, N (x₀, x₁) = (β x₀ + x₁ + β x₁, β x₁) := fun x₀ x₁ ↦ by
    refine Prod.ext ?_ ?_
    · change (x₀ + β x₀ + x₁ + β x₁) - x₀ = β x₀ + x₁ + β x₁; abel
    · change (x₁ + β x₁) - x₁ = β x₁; abel
  -- Closed formula for `N ^ (k + 1)`
  have hN_pow : ∀ k (x₀ x₁ : Fin m → K),
      (N ^ (k + 1)) (x₀, x₁) =
        ((β ^ (k + 1)) x₀ + ((k + 1 : ℕ) : K) • ((β ^ k) (x₁ + β x₁)), (β ^ (k + 1)) x₁) := by
    intro k
    induction k with
    | zero =>
      intro x₀ x₁
      simp [hN_apply, add_assoc]
    | succ k ih =>
      intro x₀ x₁
      rw [pow_succ', Module.End.mul_apply, ih, hN_apply]
      refine Prod.ext ?_ ?_
      · have h1 : β ((β ^ (k + 1)) x₀) = (β ^ (k + 2)) x₀ := by
          rw [← Module.End.mul_apply, ← pow_succ']
        have h2 : β ((β ^ k) (x₁ + β x₁)) = (β ^ (k + 1)) (x₁ + β x₁) := by
          rw [← Module.End.mul_apply, ← pow_succ']
        have h3 : (β ^ (k + 1)) x₁ + β ((β ^ (k + 1)) x₁) = (β ^ (k + 1)) (x₁ + β x₁) := by
          rw [map_add]
          congr 1
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
        rw [map_add, map_smul, h1, h2, add_assoc, h3]
        push_cast
        module
      · rw [← Module.End.mul_apply, ← pow_succ']
  have hβm : β ^ m = 0 := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change (shift K m ^ m) v i = 0
    rw [shift_pow_apply]
    simp [not_lt.mpr (by omega : m ≤ i.1 + m)]
  have hNm1 : N ^ (m + 1) = 0 := by
    refine LinearMap.ext fun ⟨x₀, x₁⟩ ↦ ?_
    rw [hN_pow m x₀ x₁, hβm, LinearMap.zero_apply, smul_zero, add_zero]
    have hβm1 : β ^ (m + 1) = 0 := by rw [pow_succ, hβm, zero_mul]
    rw [hβm1, LinearMap.zero_apply, LinearMap.zero_apply]
    rfl
  have hNm_ne : (N ^ m) (0, Pi.single ⟨m - 1, by omega⟩ (1 : K)) ≠ 0 := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpow_m : N ^ m = N ^ ((m - 1) + 1) := congrArg (N ^ ·) hm_eq
    rw [hpow_m, hN_pow (m - 1)]
    intro h0
    have hfst := congrArg (fun p : (Fin m → K) × (Fin m → K) ↦ p.1 ⟨0, by omega⟩) h0
    rw [map_zero, zero_add] at hfst
    have hshift1 : (β ^ (m - 1)) (Pi.single ⟨m - 1, by omega⟩ (1 : K)) ⟨0, by omega⟩ = 1 := by
      change (shift K m ^ (m - 1)) (Pi.single ⟨m - 1, by omega⟩ (1 : K)) ⟨0, by omega⟩ = 1
      rw [shift_pow_apply]
      have hlt : 0 + (m - 1) < m := by omega
      simp only [hlt, ↓reduceDIte]
      have heq : (⟨0 + (m - 1), hlt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp)
      rw [heq, Pi.single_eq_same]
    have hshift2 : (β ^ (m - 1)) (β (Pi.single ⟨m - 1, by omega⟩ (1 : K))) ⟨0, by omega⟩ = 0 := by
      have hpow : (β ^ (m - 1)) (β (Pi.single ⟨m - 1, by omega⟩ (1 : K))) =
          (β ^ m) (Pi.single ⟨m - 1, by omega⟩ (1 : K)) := by
        rw [← Module.End.mul_apply, ← pow_succ, ← hm_eq]
      rw [hpow, hβm, LinearMap.zero_apply, Pi.zero_apply]
    rw [map_add] at hfst
    dsimp only at hfst
    rw [Pi.smul_apply, Pi.add_apply, hshift1, hshift2, add_zero, smul_eq_mul,
      mul_one, ← hm_eq] at hfst
    exact hndvd ((CharP.cast_eq_zero_iff K p m).mp hfst)
  -- `dim ker N = 2` via explicit isomorphism `K × K ≃ ker N`
  have hβ_apply : ∀ (v : Fin m → K) (i : Fin m),
      β v i = if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0 := fun v i ↦ by
    simpa [β] using shift_pow_apply K m 1 v i
  have hker : finrank K (LinearMap.ker N) = 2 := by
    have hmemKer : ∀ a b : K,
        (a • Pi.single ⟨0, by omega⟩ (1 : K) - b • Pi.single ⟨1, by omega⟩ (1 : K),
         b • Pi.single ⟨0, by omega⟩ (1 : K)) ∈ LinearMap.ker N := by
      intro a b
      rw [LinearMap.mem_ker, hN_apply]
      have hβ0 : β (Pi.single ⟨0, by omega⟩ (1 : K)) = 0 := by
        funext i
        rw [hβ_apply]
        split_ifs with hlt
        · have hne : (⟨i.1 + 1, hlt⟩ : Fin m) ≠ ⟨0, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          exact Pi.single_eq_of_ne hne (1 : K)
        · rfl
      have hβ1 : β (Pi.single ⟨1, by omega⟩ (1 : K)) = Pi.single ⟨0, by omega⟩ (1 : K) := by
        funext i
        rw [hβ_apply]
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hlt : i.1 + 1 < m := by omega
          simp only [hlt, ↓reduceDIte]
          have h1 : (⟨i.1 + 1, hlt⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, hi_eq, Pi.single_eq_same, Pi.single_eq_same]
        · have hine : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
          rw [Pi.single_eq_of_ne hine]
          split_ifs with hlt
          · have hne : (⟨i.1 + 1, hlt⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [Pi.single_eq_of_ne hne]
          · rfl
      refine Prod.ext ?_ ?_
      · change β (a • Pi.single (⟨0, by omega⟩ : Fin m) (1 : K) -
            b • Pi.single (⟨1, by omega⟩ : Fin m) (1 : K)) +
            b • Pi.single (⟨0, by omega⟩ : Fin m) (1 : K) +
            β (b • Pi.single (⟨0, by omega⟩ : Fin m) (1 : K)) = 0
        rw [map_sub, map_smul, map_smul, map_smul, hβ0, hβ1, smul_zero, zero_sub,
          neg_add_cancel, smul_zero, add_zero]
      · change β (b • Pi.single (⟨0, by omega⟩ : Fin m) (1 : K)) = 0
        rw [map_smul, hβ0, smul_zero]
    let eKer : (K × K) ≃ₗ[K] LinearMap.ker N :=
      { toFun := fun ⟨a, b⟩ ↦ ⟨_, hmemKer a b⟩
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Subtype.ext (Prod.ext (funext fun i ↦ by
          simp only [Submodule.coe_add, Prod.fst_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]; ring) (funext fun i ↦ by
          simp only [Submodule.coe_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; ring))
        map_smul' := fun r ⟨a, b⟩ ↦ Subtype.ext (Prod.ext (funext fun i ↦ by
          simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring)
          (funext fun i ↦ by
          simp only [Submodule.coe_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring))
        invFun := fun v ↦ (v.1.1 ⟨0, by omega⟩, v.1.2 ⟨0, by omega⟩)
        left_inv := fun ⟨a, b⟩ ↦ by
          have h10 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this
          refine Prod.ext ?_ ?_
          · change ((a • Pi.single (⟨0, by omega⟩ : Fin m) (1 : K) -
                b • Pi.single (⟨1, by omega⟩ : Fin m) (1 : K) : Fin m → K)
              ⟨0, by omega⟩) = a
            simp
          · simp
        right_inv := fun ⟨⟨x₀, x₁⟩, hv⟩ ↦ by
          rw [LinearMap.mem_ker, hN_apply] at hv
          have hx₁_ker : β x₁ = 0 := congrArg Prod.snd hv
          have hx₀_eq : β x₀ + x₁ = 0 := by
            have h1 := congrArg Prod.fst hv
            rw [hx₁_ker, add_zero] at h1
            exact h1
          have hx₁_zero : ∀ i : Fin m, 1 ≤ i.1 → x₁ i = 0 := fun i hi ↦ by
            have h := congr_fun hx₁_ker ⟨i.1 - 1, by have := i.2; omega⟩
            rw [hβ_apply] at h
            have hlt : i.1 - 1 + 1 < m := by have := i.2; omega
            simp only [hlt, ↓reduceDIte] at h
            have heq : (⟨i.1 - 1 + 1, hlt⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            rwa [heq] at h
          have hx₀_one : x₀ ⟨1, by omega⟩ = -(x₁ ⟨0, by omega⟩) := by
            have h := congr_fun hx₀_eq ⟨0, by omega⟩
            rw [Pi.add_apply, hβ_apply] at h
            have hlt : 0 + 1 < m := by omega
            simp only [hlt, ↓reduceDIte] at h
            exact eq_neg_of_add_eq_zero_left h
          have hx₀_ge2 : ∀ i : Fin m, 2 ≤ i.1 → x₀ i = 0 := fun i hi ↦ by
            have h := congr_fun hx₀_eq ⟨i.1 - 1, by have := i.2; omega⟩
            rw [Pi.add_apply, hβ_apply] at h
            have hlt : i.1 - 1 + 1 < m := by have := i.2; omega
            simp only [hlt, ↓reduceDIte] at h
            have heq : (⟨i.1 - 1 + 1, hlt⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            rw [heq, hx₁_zero ⟨i.1 - 1, by have := i.2; omega⟩ (by dsimp; omega), add_zero] at h
            exact h
          apply Subtype.ext
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
          · change ((x₀ ⟨0, by omega⟩ • Pi.single (⟨0, by omega⟩ : Fin m) (1 : K) -
                x₁ ⟨0, by omega⟩ • Pi.single (⟨1, by omega⟩ : Fin m) (1 : K) : Fin m → K) i) = x₀ i
            by_cases hi0 : i.1 = 0
            · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi]; simp
            · by_cases hi1 : i.1 = 1
              · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
                rw [hi]; simp [hx₀_one]
              · have hne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
                have hne1 : i ≠ ⟨1, by omega⟩ := fun h ↦ hi1 (congrArg Fin.val h)
                simp [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, hx₀_ge2 i (by omega)]
          · change (x₁ ⟨0, by omega⟩ • Pi.single (⟨0, by omega⟩ : Fin m) (1 : K)) i = x₁ i
            by_cases hi0 : i.1 = 0
            · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi]; simp
            · have hne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
              simp [Pi.single_eq_of_ne hne0, hx₁_zero i (by omega)] }
    rw [← eKer.finrank_eq, Module.finrank_prod, finrank_self]
  -- Deduce `δ j = rankSeq F j - rankSeq F (j + 1)` uniquely from `δ 0 = 2`, `δ m ≥ 1`,
  -- `δ (m + 1) = 0`, and `∑_{j ≤ m} δ j = 2 * m`!
  let δ : ℕ → ℕ := fun j ↦ rankSeq F j - rankSeq F (j + 1)
  have hδ_anti : Antitone δ := antitone_nat_of_succ_le fun j ↦ rankSeq_convex F (by omega)
  have hδ0 : δ 0 = 2 := by
    dsimp [δ]
    rw [rankSeq_sub_succ_eq_finrank_ker_inf_range]
    have hr0 : LinearMap.range ((F - 1) ^ 0) = ⊤ := by
      rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id]
    rw [hr0, inf_top_eq]
    exact hker
  have hδ_le2 : ∀ j, δ j ≤ 2 := fun j ↦ (hδ_anti (Nat.zero_le j)).trans_eq hδ0
  have hr0 : rankSeq F 0 = 2 * m := by
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top,
      Module.finrank_prod, finrank_fin_fun]
    omega
  have hr_ge : ∀ j, m + 1 ≤ j → rankSeq F j = 0 := fun j hj ↦ by
    rw [rankSeq]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    change finrank K (LinearMap.range (N ^ (m + 1 + t))) = 0
    rw [pow_add, hNm1, zero_mul, LinearMap.range_zero, finrank_bot]
  have hrm_pos : 1 ≤ rankSeq F m := by
    have : Nontrivial (LinearMap.range (N ^ m)) :=
      ⟨⟨⟨_, ⟨(0, Pi.single ⟨m - 1, by omega⟩ (1 : K)), rfl⟩⟩, 0,
        fun h ↦ hNm_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos (R := K) (M := LinearMap.range (N ^ m))
  have hδm_ge1 : 1 ≤ δ m := by
    dsimp [δ]
    rw [hr_ge (m + 1) le_rfl, Nat.sub_zero]
    exact hrm_pos
  have hδ_ge : ∀ j, m + 1 ≤ j → δ j = 0 := fun j hj ↦ by
    dsimp [δ]
    rw [hr_ge j hj, hr_ge (j + 1) (by omega), Nat.sub_zero]
  have hsum : ∑ j ∈ Finset.range (m + 1), δ j = 2 * m := by
    have htele : ∀ k, ∑ j ∈ Finset.range k, δ j = rankSeq F 0 - rankSeq F k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 := rankSeq_succ_le F k
        have h2 := rankSeq_antitone F (Nat.zero_le k)
        dsimp [δ]
        omega
    rw [htele (m + 1), hr0, hr_ge (m + 1) le_rfl, Nat.sub_zero]
  have hδm_eq1 : δ m = 1 := by
    by_contra hne
    have h2 : δ m = 2 := by have := hδ_le2 m; omega
    have hall : ∀ j ∈ Finset.range (m + 1), δ j = 2 := fun j hj ↦ by
      have h1 := hδ_anti (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      have h3 := hδ_le2 j
      omega
    have hsum2 : ∑ j ∈ Finset.range (m + 1), δ j = 2 * (m + 1) := by
      rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    omega
  have hsum_m : ∑ j ∈ Finset.range m, δ j = 2 * m - 1 := by
    rw [Finset.sum_range_succ, hδm_eq1] at hsum
    omega
  have hδ_m1 : δ (m - 1) = 1 := by
    by_contra hne
    have hge1 : 1 ≤ δ (m - 1) := by
      have := hδ_anti (by omega : m - 1 ≤ m); omega
    have h2 : δ (m - 1) = 2 := by have := hδ_le2 (m - 1); omega
    have hall : ∀ j ∈ Finset.range m, δ j = 2 := fun j hj ↦ by
      have h1 := hδ_anti (by have := Finset.mem_range.mp hj; omega : j ≤ m - 1)
      have h3 := hδ_le2 j
      omega
    have hsum2 : ∑ j ∈ Finset.range m, δ j = 2 * m := by
      rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    omega
  have hδ_lt : ∀ j, j < m - 1 → δ j = 2 := by
    intro j hj
    by_contra hne
    have hle1 : δ j ≤ 1 := by have := hδ_le2 j; omega
    have hsum_split : ∑ i ∈ Finset.range m, δ i =
        (∑ i ∈ Finset.range (m - 1), δ i) + δ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, Finset.sum_range_succ]
    have hlt_sum : ∑ i ∈ Finset.range (m - 1), δ i < ∑ _i ∈ Finset.range (m - 1), 2 := by
      refine Finset.sum_lt_sum (fun i _ ↦ hδ_le2 i) ⟨j, Finset.mem_range.mpr hj, by omega⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
    omega
  -- Read off `blockCount F c = δ (c - 1) - δ c`
  rcases c with _ | k
  · have hm1 : 0 ≠ m - 1 := by omega
    simp [blockCount, hm1]
  have hbc : blockCount F (k + 1) = δ k - δ (k + 1) := rfl
  rw [hbc]
  have hcases : k + 1 < m - 1 ∨ k + 1 = m - 1 ∨ k + 1 = m ∨ k + 1 = m + 1 ∨ m + 1 < k + 1 := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h5
  · rw [hδ_lt k (by omega), hδ_lt (k + 1) h1]
    have hne1 : k ≠ m := by omega
    have hne2 : k + 1 ≠ m - 1 := by omega
    simp [hne1, hne2]
  · rw [h2, hδ_lt k (by omega), hδ_m1]
    simp [show m - 1 ≠ m + 1 by omega]
  · rw [h3, show k = m - 1 by omega, hδ_m1, hδm_eq1]
    simp [show m ≠ m - 1 by omega]
  · rw [h4, show k = m by omega, hδm_eq1, hδ_ge (m + 1) le_rfl]
    simp [show m + 1 ≠ m - 1 by omega]
  · rw [hδ_ge k (by omega), hδ_ge (k + 1) (by omega)]
    have hne1 : k ≠ m := by omega
    have hne2 : k + 1 ≠ m - 1 := by omega
    simp [hne1, hne2]

/-- **Trivial summand in `J_k ⊗ J_k`** (`results/half-spin-oddp-n1-contra.md` §2, `632c10a`):
if `1 ≤ k` and `¬ p ∣ k` in characteristic `p`, then `J_k ⊗ J_k` contains a trivial summand `J_1`
(`1 ≤ n1 (J_k ⊗ J_k)`). Proved via `J_k ⊗ J_k^* ≅ End(K^k) = K · id ⊕ ker(trace)`. -/
theorem n1_tensor_self_pos (p : ℕ) [Fact p.Prime] [CharP K p]
    {k : ℕ} (hndvd : ¬ p ∣ k) :
    1 ≤ n1 (TensorProduct.map (jordanBlock K k) (jordanBlock K k)) := by
  let u : (Module.End K (Fin k → K))ˣ := (isUnipotent_jordanBlock (K := K) k).isUnit_one_add.unit
  have hu : (u : Module.End K (Fin k → K)) = jordanBlock K k := by
    change 1 + (jordanBlock K k - 1) = jordanBlock K k; abel
  let eJ : (Fin k → K) ≃ₗ[K] (Fin k → K) :=
    LinearEquiv.ofLinearMap (jordanBlock K k) ((u⁻¹ : (Module.End K (Fin k → K))ˣ) : Module.End K _)
      (by rw [← Module.End.mul_eq_comp, ← hu, Units.mul_inv]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← hu, Units.inv_mul]; rfl)
  let invJ : Module.End K (Fin k → K) := eJ.symm.toLinearMap
  have hbc_dual_inv : ∀ d, blockCount invJ.dualMap d = blockCount (jordanBlock K k) d := fun d ↦ by
    rw [blockCount_dualMap, blockCount_symm_eq eJ d]
    rfl
  have hinv_unip : IsUnipotent invJ.dualMap := by
    obtain ⟨n, hn⟩ := isUnipotent_jordanBlock (K := K) k
    have hinv_u : IsUnipotent invJ := by
      refine ⟨n, ?_⟩
      have hsub : invJ - 1 = -(invJ * (jordanBlock K k - 1)) := by
        rw [mul_sub, mul_one]
        have hmul : invJ * jordanBlock K k = 1 := by
          refine LinearMap.ext fun x ↦ eJ.symm_apply_apply x
        rw [hmul, neg_sub]
      rw [hsub]
      have hcomm : Commute invJ (jordanBlock K k - 1) := by
        change invJ * (jordanBlock K k - 1) = (jordanBlock K k - 1) * invJ
        have h1 : invJ * jordanBlock K k = 1 := LinearMap.ext fun x ↦ eJ.symm_apply_apply x
        have h2 : jordanBlock K k * invJ = 1 := LinearMap.ext fun x ↦ eJ.apply_symm_apply x
        rw [mul_sub, sub_mul, h1, h2, mul_one, one_mul]
      rw [neg_pow, hcomm.mul_pow, hn, mul_zero, mul_zero]
    obtain ⟨m, hm⟩ := hinv_u
    refine ⟨m, ?_⟩
    have hsub : invJ.dualMap - 1 = (invJ - 1).dualMap := by
      refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by simp
    have hpow : ∀ t, (invJ - 1).dualMap ^ t = ((invJ - 1) ^ t).dualMap := by
      intro t
      induction t with
      | zero => refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by simp
      | succ t ih =>
        rw [pow_succ, ih, pow_succ']
        refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by simp [Module.End.mul_apply]
    rw [hsub, hpow m, hm]
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by simp
  have hcongr : n1 (TensorProduct.map (jordanBlock K k) (jordanBlock K k)) =
      n1 (TensorProduct.map invJ.dualMap (jordanBlock K k)) := by
    dsimp [n1]
    exact (blockCount_tensor_congr hinv_unip (isUnipotent_jordanBlock k)
      (isUnipotent_jordanBlock k) (isUnipotent_jordanBlock k) hbc_dual_inv
      (fun _ ↦ rfl) 1).symm
  rw [hcongr]
  -- Conjugate `invJ^* ⊗ J_k` to `Φ(A) = J_k * A * J_k⁻¹` on `End K (Fin k → K)`
  let Φ : Module.End K (Module.End K (Fin k → K)) :=
    { toFun := fun A ↦ jordanBlock K k * A * invJ
      map_add' := fun A B ↦ by rw [mul_add, add_mul]
      map_smul' := fun r A ↦ by simp }
  let eqv := dualTensorHomEquiv K (Fin k → K) (Fin k → K)
  have heqv : ∀ z, eqv (TensorProduct.map invJ.dualMap (jordanBlock K k) z) = Φ (eqv z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul φ v =>
      refine LinearMap.ext fun x ↦ ?_
      change (φ (invJ x)) • jordanBlock K k v = jordanBlock K k ((φ (invJ x)) • v)
      rw [map_smul]
    | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  dsimp [n1]
  rw [blockCount_conj' _ Φ eqv heqv 1]
  -- Split `End(K^k) ≃ K × ker(trace)` equivariantly using `trace(1) = k ≠ 0`
  let tr := LinearMap.trace K (Fin k → K)
  have htr1 : tr 1 = (k : K) := by
    change LinearMap.trace K (Fin k → K) LinearMap.id = (k : K)
    rw [LinearMap.trace_id, finrank_fin_fun]
  have hk_ne : (k : K) ≠ 0 := fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff K p k).mp h0)
  have htr_inv : ∀ A, tr (Φ A) = tr A := fun A ↦ by
    dsimp [Φ, tr]
    rw [LinearMap.trace_mul_comm K (jordanBlock K k * A) invJ, ← mul_assoc]
    have hmul : invJ * jordanBlock K k = 1 := LinearMap.ext fun x ↦ eJ.symm_apply_apply x
    rw [hmul, one_mul]
  let Φ₀ : Module.End K (LinearMap.ker tr) :=
    { toFun := fun A ↦ ⟨Φ A.1, by
        rw [LinearMap.mem_ker, htr_inv]
        exact LinearMap.mem_ker.mp A.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add Φ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul Φ _ _) }
  let eSplit : Module.End K (Fin k → K) ≃ₗ[K] K × LinearMap.ker tr :=
    { toFun := fun A ↦
        ((k : K)⁻¹ * tr A,
         ⟨A - ((k : K)⁻¹ * tr A) • 1, by
           rw [LinearMap.mem_ker, map_sub, map_smul, htr1, smul_eq_mul,
             mul_comm ((k : K)⁻¹), mul_assoc, inv_mul_cancel₀ hk_ne, mul_one, sub_self]⟩)
      map_add' := fun A B ↦ Prod.ext (by simp [map_add, mul_add])
        (Subtype.ext (by simp [map_add, mul_add, add_smul]; abel))
      map_smul' := fun r A ↦ Prod.ext (by simp [map_smul]; ring)
        (Subtype.ext (by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply, Prod.smul_mk, SetLike.mk_smul_mk,
            smul_sub, mul_smul]
          rw [smul_comm]))
      invFun := fun p ↦ p.1 • 1 + p.2.1
      left_inv := fun A ↦ by dsimp; abel
      right_inv := fun ⟨c, ⟨A, hA⟩⟩ ↦ by
        have htrA : tr A = 0 := LinearMap.mem_ker.mp hA
        have hc : (k : K)⁻¹ * tr (c • 1 + A) = c := by
          rw [map_add, map_smul, htr1, htrA, add_zero, smul_eq_mul, mul_left_comm,
            inv_mul_cancel₀ hk_ne, mul_one]
        refine Prod.ext hc (Subtype.ext ?_)
        dsimp
        rw [hc, add_sub_cancel_left] }
  have hSplit : ∀ A, eSplit (Φ A) = LinearMap.prodMap (1 : Module.End K K) Φ₀ (eSplit A) := by
    intro A
    have hΦ1 : Φ 1 = 1 := by
      dsimp [Φ]
      rw [mul_one]
      exact LinearMap.ext fun x ↦ eJ.apply_symm_apply x
    refine Prod.ext (by simp [eSplit, htr_inv]) (Subtype.ext ?_)
    change Φ A - ((k : K)⁻¹ * tr (Φ A)) • 1 = Φ (A - ((k : K)⁻¹ * tr A) • 1)
    rw [htr_inv, map_sub, map_smul, hΦ1]
  rw [blockCount_conj' Φ (LinearMap.prodMap (1 : Module.End K K) Φ₀) eSplit hSplit 1,
    blockCount_prodMap, blockCount_one, finrank_self]
  simp

end TensorBuildingBlocks

section BarrierBO1

variable {K : Type*} [Field K]

/-- **Barrier B-O1 / Q2** (`results/half-spin-oddp-n1-contra.md` §2, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-contra.md` row 1, `632c10a`):

Let `p` be an odd prime and `d` be even. Suppose `Λ^a(J_d)` (`a ≤ d`) contains a wrong-parity
Jordan block `J_k` — i.e., `¬ p ∣ k`, `0 < blockCount (extMap a (jordanBlock K d)) k`, and
`k % 2 ≠ (a + 1) % 2`. Then there exists an explicit all-even unipotent direct sum `L` (of 2
blocks if `Even a`, or 3 blocks if `Odd a`) such that `1 ≤ n1 (extOdd L)`:
* If `Even a`, then `Even k` and `L = J_d ⊕ J_k` has `1 ≤ n1 (extOdd L)`.
* If `Odd a`, then `Odd k` and there exists even `m ≥ 2` with `¬ p ∣ m` such that
  `L = J_d ⊕ (J_2 ⊕ J_m)` has `1 ≤ n1 (extOdd L)`.

Thus any proof that `n_1(Λ^odd L) = 0` for all all-even `L` must necessarily prove the full
block-parity law `P(d)` for every even `d`. -/
private lemma isUnipotent_prodMap {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g) : IsUnipotent (LinearMap.prodMap f g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b, ?_⟩
  have hpow : ∀ n, (LinearMap.prodMap f g - 1) ^ n =
      LinearMap.prodMap ((f - 1) ^ n) ((g - 1) ^ n) := by
    intro n
    induction n with
    | zero => refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext rfl rfl
    | succ n ih =>
      rw [pow_succ, ih]
      refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
      · change ((f - 1) ^ n) (f x - x) = ((f - 1) ^ (n + 1)) x
        rw [pow_succ, Module.End.mul_apply]; rfl
      · change ((g - 1) ^ n) (g y - y) = ((g - 1) ^ (n + 1)) y
        rw [pow_succ, Module.End.mul_apply]; rfl
  rw [hpow]
  have h1 : (f - 1) ^ max a b = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_left a b)
    rw [ht, pow_add, ha, zero_mul]
  have h2 : (g - 1) ^ max a b = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_right a b)
    rw [ht, pow_add, hb, zero_mul]
  rw [h1, h2]
  refine LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl

private lemma le_sum_univ_nat {ι : Type*} [Fintype ι] (g : ι → ℕ) (i : ι) :
    g i ≤ ∑ j : ι, g j :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

private lemma blockCount_extMap_le_extOdd {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (f : Module.End K M) {r : ℕ} (hr : Odd r) (hrd : r ≤ finrank K M)
    (c : ℕ) :
    blockCount (extMap r f) c ≤ blockCount (extOdd f) c := by
  rw [extOdd, blockCount_piMap]
  exact le_sum_univ_nat
    (fun i : {i : Fin (finrank K M + 1) // Odd i.1} ↦ blockCount (extMap i.1.1 f) c)
    ⟨⟨r, by omega⟩, hr⟩

private lemma blockCount_tensor_extMap_le_prodMap {M N : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (a b c : ℕ) :
    blockCount (TensorProduct.map (extMap a f) (extMap b g)) c ≤
      blockCount (extMap (a + b) (LinearMap.prodMap f g)) c := by
  rw [blockCount_extMap_prodMap]
  have hcongr : ∀ {x y : ℕ}, x = y →
      blockCount (TensorProduct.map (extMap a f) (extMap x g)) c =
        blockCount (TensorProduct.map (extMap a f) (extMap y g)) c := by
    rintro x y rfl; rfl
  rw [← hcongr (Nat.add_sub_cancel_left a b)]
  exact le_sum_univ_nat
    (fun i : Fin (a + b + 1) ↦ blockCount (TensorProduct.map (extMap i.1 f)
      (extMap (a + b - i.1) g)) c)
    ⟨a, by omega⟩

theorem barrier_BO1_wrong_parity_gives_trivial_odd (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : p ≠ 2) {d a k : ℕ} (ha : a ≤ d) (hndvd : ¬ p ∣ k)
    (hpos : 0 < blockCount (extMap a (jordanBlock K d)) k)
    (hwrong : k % 2 ≠ (a + 1) % 2) :
    (Even a → Even k ∧
      1 ≤ n1 (extOdd (LinearMap.prodMap (jordanBlock K d) (jordanBlock K k)))) ∧
    (Odd a → Odd k ∧ ∃ m : ℕ, Even m ∧ 2 ≤ m ∧ ¬ p ∣ m ∧
      1 ≤ n1 (extOdd (LinearMap.prodMap (jordanBlock K d)
        (LinearMap.prodMap (jordanBlock K 2) (jordanBlock K m))))) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hext_unip : IsUnipotent (extMap a (jordanBlock K d)) :=
    isUnipotent_extMap p (isUnipotent_jordanBlock d) a
  obtain ⟨r, g, eExt, hg_unip, heExt⟩ :=
    exists_prodMap_jordanBlock_of_blockCount_pos hext_unip hpos
  have htriv : 1 ≤ blockCount (TensorProduct.map (jordanBlock K k) (jordanBlock K k)) 1 :=
    n1_tensor_self_pos p hndvd
  constructor
  · intro ha_even
    have hk_even : Even k := by
      rcases ha_even with ⟨t, rfl⟩
      rw [Nat.even_iff]
      omega
    refine ⟨hk_even, ?_⟩
    have ha1_odd : Odd (a + 1) := ha_even.add_one
    have ha1_le : a + 1 ≤ finrank K ((Fin d → K) × (Fin k → K)) := by
      rw [Module.finrank_prod, finrank_fin_fun, finrank_fin_fun]
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        exact hndvd (dvd_zero p)
      omega
    dsimp [n1]
    have hle1 := blockCount_extMap_le_extOdd (LinearMap.prodMap (jordanBlock K d) (jordanBlock K k))
      ha1_odd ha1_le 1
    have hle2 := blockCount_tensor_extMap_le_prodMap (jordanBlock K d) (jordanBlock K k) a 1 1
    have hle3 : blockCount (TensorProduct.map (jordanBlock K k) (jordanBlock K k)) 1 ≤
        blockCount (TensorProduct.map (extMap a (jordanBlock K d))
          (extMap 1 (jordanBlock K k))) 1 := by
      have hcongr := blockCount_tensor_congr hext_unip
        (isUnipotent_prodMap (isUnipotent_jordanBlock k) hg_unip)
        (isUnipotent_extMap p (isUnipotent_jordanBlock k) 1) (isUnipotent_jordanBlock k)
        (fun c ↦ blockCount_conj' _ _ eExt heExt c)
        (fun c ↦ blockCount_extMap_one (jordanBlock K k) c) 1
      rw [hcongr, blockCount_tensor_prodMap_left]
      exact Nat.le_add_right _ _
    omega
  · intro ha_odd
    have hk_odd : Odd k := by
      rcases ha_odd with ⟨t, rfl⟩
      rw [Nat.odd_iff]
      omega
    have hex_m : ∃ m : ℕ, Even m ∧ 2 ≤ m ∧ ¬ p ∣ m ∧ (k = m + 1 ∨ k = m - 1) := by
      by_cases hk1 : k = 1
      · refine ⟨2, even_two, le_rfl, ?_, Or.inr (by omega)⟩
        intro hdvd
        have := Nat.le_of_dvd (by decide) hdvd
        omega
      · have hk3 : 3 ≤ k := by rcases hk_odd with ⟨t, rfl⟩; omega
        by_cases hdvd1 : p ∣ k - 1
        · refine ⟨k + 1, hk_odd.add_one, by omega, ?_, Or.inr (by omega)⟩
          intro hdvd2
          have h2 : p ∣ (k + 1) - (k - 1) := Nat.dvd_sub hdvd2 hdvd1
          have hsub : (k + 1) - (k - 1) = 2 := by omega
          rw [hsub] at h2
          have := Nat.le_of_dvd (by decide) h2
          omega
        · refine ⟨k - 1, ?_, by omega, hdvd1, Or.inl (by omega)⟩
          rcases hk_odd with ⟨t, rfl⟩
          exact ⟨t, by omega⟩
    obtain ⟨m, hm_even, hm2, hm_ndvd, hkm⟩ := hex_m
    refine ⟨hk_odd, m, hm_even, hm2, hm_ndvd, ?_⟩
    have ha2_odd : Odd (a + 2) := by rcases ha_odd with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
    let L2 := LinearMap.prodMap (jordanBlock K 2) (jordanBlock K m)
    have hL2_unip : IsUnipotent L2 :=
      isUnipotent_prodMap (isUnipotent_jordanBlock 2) (isUnipotent_jordanBlock m)
    have ha2_le : a + 2 ≤ finrank K ((Fin d → K) × ((Fin 2 → K) × (Fin m → K))) := by
      rw [Module.finrank_prod, Module.finrank_prod, finrank_fin_fun, finrank_fin_fun,
        finrank_fin_fun]
      omega
    dsimp [n1]
    have hle1 := blockCount_extMap_le_extOdd (LinearMap.prodMap (jordanBlock K d) L2)
      ha2_odd ha2_le 1
    have hle2 := blockCount_tensor_extMap_le_prodMap (jordanBlock K d) L2 a 2 1
    have hpos_L2 : 0 < blockCount (extMap 2 L2) k := by
      have hle_mid := blockCount_tensor_extMap_le_prodMap (jordanBlock K 2) (jordanBlock K m) 1 1 k
      have hcongr_2m := blockCount_tensor_congr
        (isUnipotent_extMap p (isUnipotent_jordanBlock 2) 1) (isUnipotent_jordanBlock 2)
        (isUnipotent_extMap p (isUnipotent_jordanBlock m) 1) (isUnipotent_jordanBlock m)
        (fun c ↦ blockCount_extMap_one (jordanBlock K 2) c)
        (fun c ↦ blockCount_extMap_one (jordanBlock K m) c) k
      rw [hcongr_2m, blockCount_tensor_jordanBlock_two p hm2 hm_ndvd k] at hle_mid
      have hmid_val : 1 ≤ (if k = m + 1 then 1 else 0) + (if k = m - 1 then 1 else 0) := by
        rcases hkm with rfl | rfl <;> simp
      exact lt_of_lt_of_le (by omega) hle_mid
    obtain ⟨r₂, g₂, eL2, hg2_unip, heL2⟩ :=
      exists_prodMap_jordanBlock_of_blockCount_pos (isUnipotent_extMap p hL2_unip 2) hpos_L2
    have hle3 : blockCount (TensorProduct.map (jordanBlock K k) (jordanBlock K k)) 1 ≤
        blockCount (TensorProduct.map (extMap a (jordanBlock K d)) (extMap 2 L2)) 1 := by
      have hcongr := blockCount_tensor_congr hext_unip
        (isUnipotent_prodMap (isUnipotent_jordanBlock k) hg_unip)
        (isUnipotent_extMap p hL2_unip 2)
        (isUnipotent_prodMap (isUnipotent_jordanBlock k) hg2_unip)
        (fun c ↦ blockCount_conj' _ _ eExt heExt c)
        (fun c ↦ blockCount_conj' _ _ eL2 heL2 c) 1
      rw [hcongr, blockCount_tensor_prodMap_left, blockCount_tensor_prodMap_right]
      omega
    change 1 ≤ blockCount (extOdd (LinearMap.prodMap (jordanBlock K d) L2)) 1
    omega

end BarrierBO1

end OddPBarrier
