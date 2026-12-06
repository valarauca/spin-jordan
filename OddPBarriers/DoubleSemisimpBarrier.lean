module

public import JordanCore.Defs
public import JordanCore.Layers
import JordanCore.Basic

set_option linter.style.header false

/-!
# Barrier: Non-Commutativity of Iterated Semisimplification (`sdimSP`)

Counterexample establishing that iterated semisimplification `sdimSP` is **order-dependent** on
`C_p × C_p`-modules for every odd prime `p` and every field `K`.

On `M = Fin (p + 1) → K` with commuting nilpotent operators `D₁, D₂` satisfying
`D₁^p = 0`, `D₁^(p-1) ≠ 0`, `D₂^2 = 0`, `D₂ ≠ 0`, `D₁ D₂ = D₂ D₁ = 0`:
* `sdimSP p D₁ (1 + D₂) = 1` in `ZMod p`;
* `sdimSP p D₂ (1 + D₁) = -1` in `ZMod p`;
* hence `sdimSP p D₁ (1 + D₂) ≠ sdimSP p D₂ (1 + D₁)` for all odd primes `p`.
-/

namespace OddPBarriers

open Module JordanCore

private lemma sdim_eq_zero_of_subsingleton {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {p : ℕ} {f : Module.End K M} (hsub : Subsingleton M) :
    sdim p f = 0 := by
  haveI := hsub; rw [sdim, Module.finrank_zero_of_subsingleton]; simp

private noncomputable def bottomLayerLiftEquiv {K M N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] (D : Module.End K M) (c : ℕ)
    (φ : layerNum D c →ₗ[K] N) (hker : LinearMap.ker φ = layerDen D c)
    (hsurj : Function.Surjective φ) : BottomLayer D c ≃ₗ[K] N :=
  LinearEquiv.ofBijective (Submodule.liftQ (layerDen D c) φ (by rw [← hker]))
    ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self],
     fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨Submodule.Quotient.mk x, hx⟩⟩

public section

universe u

variable (K : Type u) [Field K]

/-- First nilpotent operator `D₁` on `Fin (p + 1) → K`: Jordan shift on `0 .. p - 1`, zero on `p`. -/
@[expose] def doubleSemisimpD1 (p : ℕ) : Module.End K (Fin (p + 1) → K) where
  toFun v i := if h : i.1 + 1 < p then v ⟨i.1 + 1, by omega⟩ else 0
  map_add' _ _ := by ext i; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> simp

/-- Second nilpotent operator `D₂` on `Fin (p + 1) → K`: sends coordinate `p - 1` to `p`. -/
@[expose] def doubleSemisimpD2 (p : ℕ) (hp : 1 ≤ p) : Module.End K (Fin (p + 1) → K) where
  toFun v i := if i.1 = p then v ⟨p - 1, by omega⟩ else 0
  map_add' _ _ := by ext i; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> simp

lemma doubleSemisimpD1_pow_apply (p k : ℕ) (hk : 1 ≤ k) (v : Fin (p + 1) → K) (i : Fin (p + 1)) :
    (doubleSemisimpD1 K p ^ k) v i = if h : i.1 + k < p then v ⟨i.1 + k, by omega⟩ else 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [doubleSemisimpD1]
    · rw [pow_succ', Module.End.mul_apply]
      change (if h : i.1 + 1 < p then (doubleSemisimpD1 K p ^ k) v ⟨i.1 + 1, by omega⟩ else 0) = _
      split_ifs with h1 h2 h2
      · rw [ih (by omega)]; dsimp only
        simp only [show i.1 + 1 + k < p by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [ih (by omega)]; dsimp only; simp [show ¬ i.1 + 1 + k < p by omega]
      · omega
      · rfl

lemma doubleSemisimpD1_pow_prime (p : ℕ) (hp : 1 ≤ p) : doubleSemisimpD1 K p ^ p = 0 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [doubleSemisimpD1_pow_apply K p p hp v i]; simp [show ¬ i.1 + p < p by omega]

lemma doubleSemisimpD1_pow_sub_one_ne_zero (p : ℕ) (hp2 : 2 ≤ p) :
    doubleSemisimpD1 K p ^ (p - 1) ≠ 0 := by
  intro hzero
  have hval := congrFun (LinearMap.congr_fun hzero (Pi.single ⟨p - 1, by omega⟩ (1 : K))) ⟨0, by omega⟩
  rw [doubleSemisimpD1_pow_apply K p (p - 1) (by omega)] at hval
  simp only [show 0 + (p - 1) < p by omega, ↓reduceDIte, LinearMap.zero_apply, Pi.zero_apply] at hval
  rw [show (⟨0 + (p - 1), by omega⟩ : Fin (p + 1)) = ⟨p - 1, by omega⟩ from Fin.ext (by simp),
    Pi.single_eq_same] at hval
  exact one_ne_zero hval

lemma doubleSemisimpD2_sq (p : ℕ) (hp : 1 ≤ p) : doubleSemisimpD2 K p hp ^ 2 = 0 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [sq, Module.End.mul_apply]
    simp only [doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply]
    split_ifs <;> first | omega | rfl

lemma doubleSemisimpD2_ne_zero (p : ℕ) (hp : 1 ≤ p) : doubleSemisimpD2 K p hp ≠ 0 := by
  intro hzero
  have hval := congrFun (LinearMap.congr_fun hzero (Pi.single ⟨p - 1, by omega⟩ (1 : K))) ⟨p, by omega⟩
  simp only [doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.single_eq_same,
    LinearMap.zero_apply, Pi.zero_apply] at hval
  exact one_ne_zero hval

lemma doubleSemisimpD2_pow_prime (p : ℕ) (hp2 : 2 ≤ p) :
    doubleSemisimpD2 K p (by omega) ^ p = 0 := by
  rw [show p = 2 + (p - 2) by omega, pow_add, doubleSemisimpD2_sq K p (by omega), zero_mul]

lemma doubleSemisimpD1_mul_D2 (p : ℕ) (hp : 1 ≤ p) :
    doubleSemisimpD1 K p * doubleSemisimpD2 K p hp = 0 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [Module.End.mul_apply]
    simp only [doubleSemisimpD1, doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Pi.zero_apply]
    split_ifs <;> first | omega | rfl

lemma doubleSemisimpD2_mul_D1 (p : ℕ) (hp : 1 ≤ p) :
    doubleSemisimpD2 K p hp * doubleSemisimpD1 K p = 0 :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [Module.End.mul_apply]
    simp only [doubleSemisimpD1, doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Pi.zero_apply]
    split_ifs <;> first | omega | rfl

lemma commute_doubleSemisimpD1_one_add_D2 (p : ℕ) (hp : 1 ≤ p) :
    Commute (doubleSemisimpD1 K p) (1 + doubleSemisimpD2 K p hp) :=
  Commute.add_right (Commute.one_right _)
    (by rw [Commute, SemiconjBy, doubleSemisimpD1_mul_D2, doubleSemisimpD2_mul_D1])

lemma commute_doubleSemisimpD2_one_add_D1 (p : ℕ) (hp : 1 ≤ p) :
    Commute (doubleSemisimpD2 K p hp) (1 + doubleSemisimpD1 K p) :=
  Commute.add_right (Commute.one_right _)
    (by rw [Commute, SemiconjBy, doubleSemisimpD2_mul_D1, doubleSemisimpD1_mul_D2])

/-- First order: `sdimSP p D₁ (1 + D₂) = 1` in `ZMod p`. -/
theorem sdimSP_doubleSemisimp_order1 (p : ℕ) (hp3 : 3 ≤ p) :
    sdimSP p (doubleSemisimpD1 K p) (1 + doubleSemisimpD2 K p (by omega))
      (commute_doubleSemisimpD1_one_add_D2 K p (by omega)) = 1 := by
  set D1 := doubleSemisimpD1 K p; set D2 := doubleSemisimpD2 K p (by omega)
  have hcomm := commute_doubleSemisimpD1_one_add_D2 K p (by omega)
  have hmem_ker : ∀ v, v ∈ LinearMap.ker D1 ↔
      ∀ j : Fin (p + 1), 1 ≤ j.1 → j.1 < p → v j = 0 := fun v ↦ by
    rw [LinearMap.mem_ker]; refine ⟨fun hv j hj1 hjp ↦ ?_, fun hv ↦ funext fun i ↦ ?_⟩
    · have h0 := congrFun hv ⟨j.1 - 1, by omega⟩
      simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        show j.1 - 1 + 1 < p by omega, ↓reduceDIte] at h0
      rwa [show (⟨j.1 - 1 + 1, by omega⟩ : Fin (p + 1)) = j from Fin.ext (by dsimp; omega)] at h0
    · simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h1 <;> [exact hv ⟨i.1 + 1, by omega⟩ (by dsimp; omega) h1; rfl]
  have hmem_im : ∀ v, v ∈ LinearMap.range D1 ↔
      v ⟨p - 1, by omega⟩ = 0 ∧ v ⟨p, by omega⟩ = 0 := fun v ↦ by
    refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ ⟨by simp [D1, doubleSemisimpD1], by simp [D1, doubleSemisimpD1]⟩,
      fun ⟨hp1, hpp⟩ ↦ ⟨fun i ↦ if h : 1 ≤ i.1 ∧ i.1 < p then v ⟨i.1 - 1, by omega⟩ else 0,
        funext fun i ↦ ?_⟩⟩
    simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : i.1 + 1 < p
    · simp only [h1, ↓reduceDIte, show 1 ≤ i.1 + 1 ∧ i.1 + 1 < p by omega]; rfl
    · simp only [h1, ↓reduceDIte]
      by_cases hip : i.1 = p
      · rw [show i = ⟨p, by omega⟩ from Fin.ext hip, hpp]
      · rw [show i = ⟨p - 1, by omega⟩ from Fin.ext (by have := i.2; omega), hp1]
  rw [sdimSP, Finset.sum_eq_single 1]
  · let evalP : layerNum D1 1 →ₗ[K] (Fin 1 → K) :=
      { toFun := fun v _ ↦ v.1 ⟨p, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let e1 : BottomLayer D1 1 ≃ₗ[K] (Fin 1 → K) :=
      bottomLayerLiftEquiv D1 1 evalP
        (by
          ext ⟨v, hv⟩; rw [LinearMap.mem_ker]
          refine ⟨fun h0 ↦ ⟨hv.1, ?_⟩, fun hden ↦ funext fun _ ↦
            ((hmem_im v).mp (by simpa [pow_one] using hden.2)).2⟩
          change v ∈ LinearMap.range (D1 ^ 1); rw [pow_one, hmem_im]
          exact ⟨(hmem_ker v).mp hv.1 ⟨p - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
            congrFun h0 0⟩)
        (fun f ↦ let v : Fin (p + 1) → K := fun i ↦ if i.1 = p then f 0 else 0
          ⟨⟨v, (hmem_ker v).mpr fun j _ hjp ↦ by simp [v, show j.1 ≠ p by omega], ⟨v, by simp⟩⟩,
            funext fun j ↦ by rw [Subsingleton.elim j 0]; simp [evalP, v]⟩)
    rw [sdim_conj p _ _ e1 fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩; funext _
      change v ⟨p, by omega⟩ + D2 v ⟨p, by omega⟩ = v ⟨p, by omega⟩
      have hvp1 := (hmem_ker v).mp hv.1 ⟨p - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      simp [D2, doubleSemisimpD2, hvp1], sdim_one, finrank_fin_fun]; simp
  · intro c hc hc1
    have hc2 : 2 ≤ c := by rw [Finset.mem_Icc] at hc; omega
    have hcp : c ≤ p - 1 := (Finset.mem_Icc.mp hc).2
    have hpow_mem : ∀ w, w ∈ LinearMap.ker D1 → w ∈ LinearMap.range (D1 ^ (c - 1)) →
        w ∈ LinearMap.range (D1 ^ c) := fun w hwk ⟨z, hz⟩ ↦ by
      have hw_all : ∀ i : Fin (p + 1), i.1 ≠ 0 → w i = 0 := fun i hi0 ↦ by
        by_cases hip : i.1 < p
        · exact (hmem_ker w).mp hwk i (by omega) hip
        · rw [← hz, doubleSemisimpD1_pow_apply K p (c - 1) (by omega) z i]
          simp [show ¬ i.1 + (c - 1) < p by omega]
      refine ⟨fun j ↦ if j.1 = c then w ⟨0, by omega⟩ else 0, funext fun i ↦ ?_⟩
      rw [doubleSemisimpD1_pow_apply K p c (by omega)]
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simp [show c < p by omega]
      · rw [hw_all i hi0]; split_ifs <;> simp [hi0]
    have hsub : Subsingleton (BottomLayer D1 c) := ⟨fun a b ↦ by
      rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu1, hu2⟩, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv1, hv2⟩, rfl⟩
      rw [Submodule.Quotient.eq]
      exact ⟨Submodule.sub_mem _ hu1 hv1,
        Submodule.sub_mem _ (hpow_mem u hu1 hu2) (hpow_mem v hv1 hv2)⟩⟩
    rw [sdim_eq_zero_of_subsingleton hsub, mul_zero]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot

/-- Second order: `sdimSP p D₂ (1 + D₁) = -1` in `ZMod p`. -/
theorem sdimSP_doubleSemisimp_order2 (p : ℕ) (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    sdimSP p (doubleSemisimpD2 K p (by omega)) (1 + doubleSemisimpD1 K p)
      (commute_doubleSemisimpD2_one_add_D1 K p (by omega)) = -1 := by
  set D1 := doubleSemisimpD1 K p; set D2 := doubleSemisimpD2 K p (by omega)
  have hcomm := commute_doubleSemisimpD2_one_add_D1 K p (by omega)
  have hmem_ker2 : ∀ v, v ∈ LinearMap.ker D2 ↔ v ⟨p - 1, by omega⟩ = 0 := fun v ↦ by
    rw [LinearMap.mem_ker]
    refine ⟨fun hv ↦ by simpa [D2, doubleSemisimpD2] using congrFun hv ⟨p, by omega⟩,
      fun hv ↦ funext fun i ↦ by
        simp only [D2, doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        split_ifs <;> [exact hv; rfl]⟩
  have hmem_im2 : ∀ v, v ∈ LinearMap.range D2 ↔ ∀ i : Fin (p + 1), i.1 < p → v i = 0 := fun v ↦
    ⟨fun ⟨_, hw⟩ i hi ↦ by rw [← hw]; simp [D2, doubleSemisimpD2, show i.1 ≠ p by omega],
     fun hv ↦ ⟨fun j ↦ if j.1 = p - 1 then v ⟨p, by omega⟩ else 0, funext fun i ↦ by
       simp only [D2, doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk]
       split_ifs with h
       · rw [show i = ⟨p, by omega⟩ from Fin.ext h]
       · exact (hv i (by have := i.2; omega)).symm⟩⟩
  have hD2_pow : ∀ k, 2 ≤ k → D2 ^ k = 0 := fun k hk ↦ by
    rw [show k = 2 + (k - 2) by omega, pow_add, doubleSemisimpD2_sq K p (by omega), zero_mul]
  have hterm1 : ((-1 : ZMod p) ^ (1 + 1) * (1 : ZMod p)) *
      sdim p (bottomLayerMap D2 (1 + D1) hcomm 1) = 1 := by
    let proj : layerNum D2 1 →ₗ[K] (Fin (p - 1) → K) :=
      { toFun := fun v i ↦ v.1 ⟨i.1, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let e1 : BottomLayer D2 1 ≃ₗ[K] (Fin (p - 1) → K) :=
      bottomLayerLiftEquiv D2 1 proj
        (by
          ext ⟨v, hv⟩; rw [LinearMap.mem_ker]
          refine ⟨fun h0 ↦ ⟨hv.1, ?_⟩, fun hden ↦ funext fun i ↦
            (hmem_im2 v).mp (by simpa [pow_one] using hden.2) ⟨i.1, by omega⟩ (by dsimp; omega)⟩
          change v ∈ LinearMap.range (D2 ^ 1); rw [pow_one, hmem_im2]; intro i hi
          by_cases hlast : i.1 = p - 1
          · rw [show i = ⟨p - 1, by omega⟩ from Fin.ext hlast]; exact (hmem_ker2 v).mp hv.1
          · exact congrFun h0 ⟨i.1, by omega⟩)
        (fun f ↦ let v : Fin (p + 1) → K := fun i ↦ if h : i.1 < p - 1 then f ⟨i.1, h⟩ else 0
          ⟨⟨v, (hmem_ker2 v).mpr (by simp [v]), ⟨v, by simp⟩⟩, funext fun i ↦ by simp [proj, v, i.2]⟩)
    rw [sdim_conj p _ _ e1 fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩; funext i
      change v ⟨i.1, by omega⟩ + D1 v ⟨i.1, by omega⟩ =
        v ⟨i.1, by omega⟩ + (if h : i.1 + 1 < p - 1 then v ⟨i.1 + 1, by omega⟩ else 0)
      congr 1; simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk,
        show i.1 + 1 < p by omega, ↓reduceDIte]
      split_ifs with h2
      · rfl
      · rw [show (⟨i.1 + 1, by omega⟩ : Fin (p + 1)) = ⟨p - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact (hmem_ker2 v).mp hv.1, sdim_jordanBlock p (by omega : 0 < p - 1)]
    have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p), hp_odd.neg_one_pow, hcast]; norm_num
  have hterm2 : ((-1 : ZMod p) ^ (2 + 1) * (2 : ZMod p)) *
      sdim p (bottomLayerMap D2 (1 + D1) hcomm 2) = -2 := by
    let evalP : layerNum D2 2 →ₗ[K] (Fin 1 → K) :=
      { toFun := fun v _ ↦ v.1 ⟨p, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let e2 : BottomLayer D2 2 ≃ₗ[K] (Fin 1 → K) :=
      bottomLayerLiftEquiv D2 2 evalP
        (by
          ext ⟨v, hv⟩; rw [LinearMap.mem_ker]
          refine ⟨fun h0 ↦ ⟨hv.1, ?_⟩, fun hden ↦ funext fun _ ↦ ?_⟩
          · change v ∈ LinearMap.range (D2 ^ 2)
            rw [hD2_pow 2 le_rfl, LinearMap.range_zero, Submodule.mem_bot]; funext i
            by_cases hip : i.1 = p
            · rw [show i = ⟨p, by omega⟩ from Fin.ext hip]; exact congrFun h0 0
            · exact (hmem_im2 v).mp (by simpa [pow_one] using hv.2) i (by have := i.2; omega)
          · have hv0 : v = 0 := by
              have h2 := hden.2; change v ∈ LinearMap.range (D2 ^ 2) at h2
              rwa [hD2_pow 2 le_rfl, LinearMap.range_zero, Submodule.mem_bot] at h2
            rw [hv0]; rfl)
        (fun f ↦ let v : Fin (p + 1) → K := fun i ↦ if i.1 = p then f 0 else 0
          ⟨⟨v, (hmem_ker2 v).mpr (by simp [v, show p - 1 ≠ p by omega]),
            by rw [show 2 - 1 = 1 by decide, pow_one, hmem_im2]; intro i hi; simp [v, show i.1 ≠ p by omega]⟩,
           funext fun j ↦ by rw [Subsingleton.elim j 0]; simp [evalP, v]⟩)
    rw [sdim_conj p _ _ e2 fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩; funext _
      change v ⟨p, by omega⟩ + D1 v ⟨p, by omega⟩ = v ⟨p, by omega⟩
      simp [D1, doubleSemisimpD1], sdim_one, finrank_fin_fun]; norm_num
  have hsplit : Finset.Icc 1 (p - 1) =
      insert 1 (insert 2 ((Finset.Icc 1 (p - 1)).filter fun c ↦ c ≠ 1 ∧ c ≠ 2)) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_filter]; omega
  rw [sdimSP, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hrest : ∑ c ∈ (Finset.Icc 1 (p - 1)).filter (fun c ↦ c ≠ 1 ∧ c ≠ 2),
      ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p)) *
        sdim p (bottomLayerMap D2 (1 + D1) hcomm c) = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hc
      have hsub : Subsingleton (BottomLayer D2 c) := ⟨fun a b ↦ by
        rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, _, hu2⟩, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, _, hv2⟩, rfl⟩
        rw [hD2_pow (c - 1) (by omega), LinearMap.range_zero, Submodule.mem_bot] at hu2 hv2
        congr 1; exact Subtype.ext (hu2.trans hv2.symm)⟩
      rw [sdim_eq_zero_of_subsingleton hsub, mul_zero]
  rw [hrest, add_zero, hterm1, hterm2]; ring

/-- **Barrier Theorem (`barrier_sdimSP_noncomm`)**: for every odd prime `p` and every field `K`,
iterated `sdimSP` does **not** commute on `C_p × C_p`-modules: on the `(p + 1)`-dimensional
module `K[D₁, D₂]/(D₁^p, D₂^2, D₁ D₂)`, `sdimSP p D₁ (1 + D₂) ≠ sdimSP p D₂ (1 + D₁)`. -/
theorem barrier_sdimSP_noncomm (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : FiniteDimensional K M)
      (D₁ D₂ : Module.End K M)
      (h12 : Commute D₁ (1 + D₂)) (h21 : Commute D₂ (1 + D₁)),
      finrank K M = p + 1 ∧
      D₁ ^ p = 0 ∧ D₁ ^ (p - 1) ≠ 0 ∧ D₂ ^ 2 = 0 ∧ D₂ ≠ 0 ∧ D₂ ^ p = 0 ∧
      D₁ * D₂ = 0 ∧ D₂ * D₁ = 0 ∧ Commute D₁ D₂ ∧
      sdimSP p D₁ (1 + D₂) h12 ≠ sdimSP p D₂ (1 + D₁) h21 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  refine ⟨Fin (p + 1) → K, inferInstance, inferInstance, inferInstance,
    doubleSemisimpD1 K p, doubleSemisimpD2 K p (by omega),
    commute_doubleSemisimpD1_one_add_D2 K p (by omega),
    commute_doubleSemisimpD2_one_add_D1 K p (by omega),
    Module.finrank_fin_fun K,
    doubleSemisimpD1_pow_prime K p (by omega), doubleSemisimpD1_pow_sub_one_ne_zero K p (by omega),
    doubleSemisimpD2_sq K p (by omega), doubleSemisimpD2_ne_zero K p (by omega),
    doubleSemisimpD2_pow_prime K p (by omega), doubleSemisimpD1_mul_D2 K p (by omega),
    doubleSemisimpD2_mul_D1 K p (by omega),
    by rw [Commute, SemiconjBy, doubleSemisimpD1_mul_D2, doubleSemisimpD2_mul_D1], ?_⟩
  rw [sdimSP_doubleSemisimp_order1 K p hp3, sdimSP_doubleSemisimp_order2 K p hp_odd hp3]
  intro hEq
  have h20 : (2 : ZMod p) = 0 := by
    have := congrArg (· + (1 : ZMod p)) hEq; norm_num at this; exact this
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20))
  omega

end

end OddPBarriers
