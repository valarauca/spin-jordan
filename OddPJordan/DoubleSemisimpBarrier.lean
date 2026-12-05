module

public import OddPJordan.LayerSplitting

set_option linter.style.header false

/-!
# Barrier: Non-Commutativity of Iterated `sdimSP` on `C_p × C_p`

Formalizes a counterexample for **every** odd prime `p` and **every** field `K` (in particular,
any field of characteristic `p`) to the commutativity of iterated semisimplification
superdimensions on `C_p × C_p`-modules (refuting the untested "double semisimplification commutes
up to `sdim`" hypothesis noted in `results/half-spin-oddp-kgen-phi-extend.md` §8 and
`results/half-spin-oddp-kgen-phi-factcheck-extend.md` §"Steps that move the difficulty"):

On `M = Fin (p + 1) → K` (representing `K[D₁, D₂] / (D₁^p, D₂^2, D₁ D₂)`), the commuting nilpotent
operators `D₁, D₂` satisfy `D₁^p = 0`, `D₂^p = 0`, `D₁ * D₂ = 0`, `D₂ * D₁ = 0`, yet
* `sdimSP p D₁ (1 + D₂) = 1` in `ZMod p`,
* `sdimSP p D₂ (1 + D₁) = -1` in `ZMod p`,
so `sdimSP p D₁ (1 + D₂) ≠ sdimSP p D₂ (1 + D₁)` for every odd prime `p`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier

section DoubleSemisimpBarrier

universe u

variable (K : Type u) [Field K]

/-- First nilpotent operator `D₁` on `Fin (p + 1) → K`:
Jordan shift on `0 .. p - 1`, zero on `p`. -/
def doubleSemisimpD1 (p : ℕ) : Module.End K (Fin (p + 1) → K) where
  toFun v i := if h : i.1 + 1 < p then v ⟨i.1 + 1, by omega⟩ else 0
  map_add' v₁ v₂ := by ext i; dsimp; split_ifs <;> simp
  map_smul' c v := by ext i; dsimp; split_ifs <;> simp

/-- Second nilpotent operator `D₂` on `Fin (p + 1) → K`:
sends coordinate `p - 1` to coordinate `p`. -/
def doubleSemisimpD2 (p : ℕ) (hp : 1 ≤ p) : Module.End K (Fin (p + 1) → K) where
  toFun v i := if i.1 = p then v ⟨p - 1, by omega⟩ else 0
  map_add' v₁ v₂ := by ext i; dsimp; split_ifs <;> simp
  map_smul' c v := by ext i; dsimp; split_ifs <;> simp

lemma doubleSemisimpD1_pow_apply (p k : ℕ) (hk : 1 ≤ k) (v : Fin (p + 1) → K) (i : Fin (p + 1)) :
    (doubleSemisimpD1 K p ^ k) v i = if h : i.1 + k < p then v ⟨i.1 + k, by omega⟩ else 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [doubleSemisimpD1]
    · rw [pow_succ', Module.End.mul_apply]
      change (if h : i.1 + 1 < p then
        (doubleSemisimpD1 K p ^ k) v ⟨i.1 + 1, by omega⟩ else 0) = _
      split_ifs with h1 h2 h2
      · rw [ih (by omega)]; dsimp only
        have hlt : i.1 + 1 + k < p := by omega
        simp only [hlt, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      · rw [ih (by omega)]; dsimp only
        have hnot : ¬ i.1 + 1 + k < p := by omega
        simp [hnot]
      · omega
      · rfl

lemma doubleSemisimpD1_pow_prime (p : ℕ) (hp : 1 ≤ p) : doubleSemisimpD1 K p ^ p = 0 := by
  apply LinearMap.ext; intro v; funext i
  rw [doubleSemisimpD1_pow_apply K p p hp v i]
  have hnot : ¬ i.1 + p < p := by omega
  simp [hnot]

lemma doubleSemisimpD1_pow_sub_one_ne_zero (p : ℕ) (hp2 : 2 ≤ p) :
    doubleSemisimpD1 K p ^ (p - 1) ≠ 0 := by
  intro hzero
  have hval := congrFun (LinearMap.congr_fun hzero (Pi.single ⟨p - 1, by omega⟩ (1 : K)))
    ⟨0, by omega⟩
  rw [doubleSemisimpD1_pow_apply K p (p - 1) (by omega)] at hval
  have hlt : 0 + (p - 1) < p := by omega
  simp only [hlt, ↓reduceDIte, LinearMap.zero_apply, Pi.zero_apply] at hval
  have heq : (⟨0 + (p - 1), by omega⟩ : Fin (p + 1)) = ⟨p - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq, Pi.single_eq_same] at hval
  exact one_ne_zero hval

lemma doubleSemisimpD2_sq (p : ℕ) (hp : 1 ≤ p) : doubleSemisimpD2 K p hp ^ 2 = 0 := by
  apply LinearMap.ext; intro v; funext i
  rw [sq, Module.End.mul_apply]
  simp only [doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

lemma doubleSemisimpD2_ne_zero (p : ℕ) (hp : 1 ≤ p) : doubleSemisimpD2 K p hp ≠ 0 := by
  intro hzero
  have hval := congrFun (LinearMap.congr_fun hzero (Pi.single ⟨p - 1, by omega⟩ (1 : K)))
    ⟨p, by omega⟩
  simp only [doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
    Pi.single_eq_same, LinearMap.zero_apply, Pi.zero_apply] at hval
  exact one_ne_zero hval

lemma doubleSemisimpD2_pow_prime (p : ℕ) (hp2 : 2 ≤ p) :
    doubleSemisimpD2 K p (by omega) ^ p = 0 := by
  have hp_eq : p = 2 + (p - 2) := by omega
  calc doubleSemisimpD2 K p (by omega) ^ p
      = doubleSemisimpD2 K p (by omega) ^ (2 + (p - 2)) :=
        congrArg (doubleSemisimpD2 K p (by omega) ^ ·) hp_eq
    _ = doubleSemisimpD2 K p (by omega) ^ 2 * doubleSemisimpD2 K p (by omega) ^ (p - 2) :=
        pow_add _ _ _
    _ = 0 := by rw [doubleSemisimpD2_sq K p (by omega), zero_mul]

lemma doubleSemisimpD1_mul_D2 (p : ℕ) (hp : 1 ≤ p) :
    doubleSemisimpD1 K p * doubleSemisimpD2 K p hp = 0 := by
  apply LinearMap.ext; intro v; funext i
  rw [Module.End.mul_apply]
  simp only [doubleSemisimpD1, doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply, Pi.zero_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

lemma doubleSemisimpD2_mul_D1 (p : ℕ) (hp : 1 ≤ p) :
    doubleSemisimpD2 K p hp * doubleSemisimpD1 K p = 0 := by
  apply LinearMap.ext; intro v; funext i
  rw [Module.End.mul_apply]
  simp only [doubleSemisimpD1, doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply, Pi.zero_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

lemma commute_doubleSemisimpD1_one_add_D2 (p : ℕ) (hp : 1 ≤ p) :
    Commute (doubleSemisimpD1 K p) (1 + doubleSemisimpD2 K p hp) := by
  refine Commute.add_right (Commute.one_right _) ?_
  rw [Commute, SemiconjBy, doubleSemisimpD1_mul_D2, doubleSemisimpD2_mul_D1]

lemma commute_doubleSemisimpD2_one_add_D1 (p : ℕ) (hp : 1 ≤ p) :
    Commute (doubleSemisimpD2 K p hp) (1 + doubleSemisimpD1 K p) := by
  refine Commute.add_right (Commute.one_right _) ?_
  rw [Commute, SemiconjBy, doubleSemisimpD2_mul_D1, doubleSemisimpD1_mul_D2]

/-- First order: `sdimSP p D₁ (1 + D₂) = 1` in `ZMod p`. -/
theorem sdimSP_doubleSemisimp_order1 (p : ℕ) (hp3 : 3 ≤ p) :
    sdimSP p (doubleSemisimpD1 K p) (1 + doubleSemisimpD2 K p (by omega))
      (commute_doubleSemisimpD1_one_add_D2 K p (by omega)) = 1 := by
  set D1 := doubleSemisimpD1 K p
  set D2 := doubleSemisimpD2 K p (by omega)
  have hcomm := commute_doubleSemisimpD1_one_add_D2 K p (by omega)
  have hmem_ker : ∀ v, v ∈ LinearMap.ker D1 ↔
      ∀ j : Fin (p + 1), 1 ≤ j.1 → j.1 < p → v j = 0 := by
    intro v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv j hj1 hjp
      have h0 := congrFun hv ⟨j.1 - 1, by omega⟩
      simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        show j.1 - 1 + 1 < p by omega, ↓reduceDIte] at h0
      have hjEq : (⟨j.1 - 1 + 1, by omega⟩ : Fin (p + 1)) = j := Fin.ext (by dsimp; omega)
      rwa [hjEq] at h0
    · intro hv; funext i
      simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h1
      · exact hv ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; exact h1)
      · rfl
  have hmem_im : ∀ v, v ∈ LinearMap.range D1 ↔
      v ⟨p - 1, by omega⟩ = 0 ∧ v ⟨p, by omega⟩ = 0 := by
    intro v
    constructor
    · rintro ⟨w, rfl⟩
      constructor
      · simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with h
        · exfalso; omega
        · rfl
      · simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with h
        · exfalso; omega
        · rfl
    · rintro ⟨hp1, hpp⟩
      refine ⟨fun i ↦ if h : 1 ≤ i.1 ∧ i.1 < p then v ⟨i.1 - 1, by omega⟩ else 0, ?_⟩
      funext i
      have hi_lt : i.1 < p + 1 := i.2
      simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : i.1 + 1 < p
      · have h12 : 1 ≤ i.1 + 1 ∧ i.1 + 1 < p := by omega
        simp only [h1, ↓reduceDIte, h12, ↓reduceDIte]
        rfl
      · simp only [h1, ↓reduceDIte]
        by_cases hip : i.1 = p
        · have : i = ⟨p, by omega⟩ := Fin.ext hip
          rw [this, hpp]
        · have : i = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, hp1]
  have hvanish : ∀ c ∈ Finset.Icc 1 (p - 1), c ≠ 1 →
      sdimNat p c * sdim p (bottomLayerMap D1 (1 + D2) hcomm c) = 0 := by
    intro c hc hc1
    have hc2 : 2 ≤ c := by rw [Finset.mem_Icc] at hc; omega
    have hcp : c ≤ p - 1 := (Finset.mem_Icc.mp hc).2
    have hsub : Subsingleton (BottomLayer D1 c) := by
      refine ⟨fun a b ↦ ?_⟩
      rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu1, hu2⟩, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv1, hv2⟩, rfl⟩
      rw [Submodule.Quotient.eq]
      refine ⟨Submodule.sub_mem _ hu1 hv1, ?_⟩
      have hpow_mem : ∀ w, w ∈ LinearMap.ker D1 → w ∈ LinearMap.range (D1 ^ (c - 1)) →
          w ∈ LinearMap.range (D1 ^ c) := fun w hwk ⟨z, hz⟩ ↦ by
        have hw_all : ∀ i : Fin (p + 1), i.1 ≠ 0 → w i = 0 := fun i hi0 ↦ by
          by_cases hip : i.1 < p
          · exact (hmem_ker w).mp hwk i (by omega) hip
          · rw [← hz, doubleSemisimpD1_pow_apply K p (c - 1) (by omega) z i]
            have hnot : ¬ i.1 + (c - 1) < p := by omega
            simp [hnot]
        refine ⟨fun j ↦ if j.1 = c then w ⟨0, by omega⟩ else 0, ?_⟩
        funext i
        rw [doubleSemisimpD1_pow_apply K p c (by omega)]
        by_cases hi0 : i.1 = 0
        · have hiEq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hiEq]
          have hlt : c < p := by omega
          simp [hlt]
        · rw [hw_all i hi0]
          by_cases hlt : i.1 + c < p
          · simp [hlt, hi0]
          · simp [hlt]
      exact Submodule.sub_mem _ (hpow_mem u hu1 hu2) (hpow_mem v hv1 hv2)
    rw [sdim_eq_zero_of_subsingleton hsub, mul_zero]
  rw [sdimSP, Finset.sum_eq_single 1]
  · let evalP : layerNum D1 1 →ₗ[K] (Fin 1 → K) :=
      { toFun := fun v _ ↦ v.1 ⟨p, by omega⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker_evalP : LinearMap.ker evalP = layerDen D1 1 := by
      ext ⟨v, hv⟩
      rw [LinearMap.mem_ker]
      constructor
      · intro h0
        have hvp : v ⟨p, by omega⟩ = 0 := congrFun h0 0
        refine ⟨hv.1, ?_⟩
        change v ∈ LinearMap.range (D1 ^ 1)
        rw [pow_one, hmem_im]
        exact ⟨(hmem_ker v).mp hv.1 ⟨p - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), hvp⟩
      · intro hden
        funext _
        have him : v ∈ LinearMap.range D1 := by simpa [pow_one] using hden.2
        exact ((hmem_im v).mp him).2
    have hsurj_evalP : Function.Surjective evalP := by
      intro f
      let v : Fin (p + 1) → K := fun i ↦ if i.1 = p then f 0 else 0
      have hv : v ∈ layerNum D1 1 := by
        refine ⟨(hmem_ker v).mpr fun j _ hjp ↦ ?_, ⟨v, by simp⟩⟩
        simp [v, show j.1 ≠ p by omega]
      refine ⟨⟨v, hv⟩, funext fun j ↦ ?_⟩
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0; simp [evalP, v]
    let e1 : BottomLayer D1 1 ≃ₗ[K] (Fin 1 → K) :=
      LinearEquiv.ofBijective (Submodule.liftQ (layerDen D1 1) evalP (by rw [← hker_evalP]))
        ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker_evalP, Submodule.mkQ_map_self],
         fun f ↦ by
           obtain ⟨v, rfl⟩ := hsurj_evalP f
           exact ⟨Submodule.Quotient.mk v, rfl⟩⟩
    have he1_map : ∀ z, e1 (bottomLayerMap D1 (1 + D2) hcomm 1 z) =
        (1 : Module.End K (Fin 1 → K)) (e1 z) := by
      intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
      funext _
      change v ⟨p, by omega⟩ + D2 v ⟨p, by omega⟩ = v ⟨p, by omega⟩
      have hvp1 : v ⟨p - 1, by omega⟩ = 0 :=
        (hmem_ker v).mp hv.1 ⟨p - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      simp [D2, doubleSemisimpD2, hvp1]
    rw [sdim_conj p _ _ e1 he1_map]
    have h1 : sdim p (1 : Module.End K (Fin 1 → K)) = 1 := by
      rw [sdim, finrank_fin_fun, Finset.Icc_self, Finset.sum_singleton, blockCount_one,
        finrank_fin_fun]
      simp
    rw [h1, sdimNat]; simp
  · intro c hc hc1; exact hvanish c hc hc1
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot

/-- Second order: `sdimSP p D₂ (1 + D₁) = -1` in `ZMod p`. -/
theorem sdimSP_doubleSemisimp_order2 (p : ℕ) (hp_odd : Odd p) (hp3 : 3 ≤ p) :
    sdimSP p (doubleSemisimpD2 K p (by omega)) (1 + doubleSemisimpD1 K p)
      (commute_doubleSemisimpD2_one_add_D1 K p (by omega)) = -1 := by
  set D1 := doubleSemisimpD1 K p
  set D2 := doubleSemisimpD2 K p (by omega)
  have hcomm := commute_doubleSemisimpD2_one_add_D1 K p (by omega)
  have hmem_ker2 : ∀ v, v ∈ LinearMap.ker D2 ↔ v ⟨p - 1, by omega⟩ = 0 := by
    intro v; rw [LinearMap.mem_ker]
    constructor
    · intro hv
      have h0 := congrFun hv ⟨p, by omega⟩
      simpa [D2, doubleSemisimpD2] using h0
    · intro hv; funext i
      simp only [D2, doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs <;> simp [hv]
  have hmem_im2 : ∀ v, v ∈ LinearMap.range D2 ↔ ∀ i : Fin (p + 1), i.1 ≠ p → v i = 0 := by
    intro v
    constructor
    · rintro ⟨w, rfl⟩ i hi
      simp [D2, doubleSemisimpD2, hi]
    · intro hv
      refine ⟨fun i ↦ if i.1 = p - 1 then v ⟨p, by omega⟩ else 0, ?_⟩
      funext i
      simp only [D2, doubleSemisimpD2, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hip : i.1 = p
      · have hiEq : i = ⟨p, by omega⟩ := Fin.ext hip
        rw [hiEq]; simp
      · simp [hip, hv i hip]
  have hvanish : ∀ c ∈ Finset.Icc 1 (p - 1), c ≠ 1 → c ≠ 2 →
      sdimNat p c * sdim p (bottomLayerMap D2 (1 + D1) hcomm c) = 0 := by
    intro c hc hc1 hc2
    have hc3 : 3 ≤ c := by rw [Finset.mem_Icc] at hc; omega
    have hpow0 : D2 ^ (c - 1) = 0 := by
      rw [show c - 1 = 2 + (c - 3) by omega, pow_add, doubleSemisimpD2_sq K p (by omega),
        zero_mul]
    have hsub : Subsingleton (BottomLayer D2 c) := by
      refine ⟨fun a b ↦ ?_⟩
      rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu1, hu2⟩, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv1, hv2⟩, rfl⟩
      rw [hpow0] at hu2 hv2
      rcases hu2 with ⟨_, rfl⟩
      rcases hv2 with ⟨_, rfl⟩
      rfl
    rw [sdim_eq_zero_of_subsingleton hsub, mul_zero]
  have hterm1 : sdimNat p 1 * sdim p (bottomLayerMap D2 (1 + D1) hcomm 1) = 1 := by
    let proj : layerNum D2 1 →ₗ[K] (Fin (p - 1) → K) :=
      { toFun := fun v j ↦ v.1 ⟨j.1, by omega⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker_proj : LinearMap.ker proj = layerDen D2 1 := by
      ext ⟨v, hv⟩
      rw [LinearMap.mem_ker]
      constructor
      · intro h0
        refine ⟨hv.1, ?_⟩
        change v ∈ LinearMap.range (D2 ^ 1)
        rw [pow_one, hmem_im2]
        intro i hi
        have hi_lt : i.1 < p + 1 := i.2
        by_cases hlt : i.1 < p - 1
        · have hj := congrFun h0 ⟨i.1, hlt⟩
          simpa [proj] using hj
        · have hiEq : i = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hiEq]; exact (hmem_ker2 v).mp hv.1
      · intro hden
        have him : v ∈ LinearMap.range D2 := by simpa [pow_one] using hden.2
        funext j
        have hj_lt : j.1 < p - 1 := j.2
        exact (hmem_im2 v).mp him ⟨j.1, by omega⟩ (by dsimp; omega)
    have hsurj_proj : Function.Surjective proj := by
      intro f
      let v : Fin (p + 1) → K := fun i ↦ if h : i.1 < p - 1 then f ⟨i.1, h⟩ else 0
      have hv : v ∈ layerNum D2 1 :=
        ⟨(hmem_ker2 v).mpr (by simp [v]), ⟨v, by simp⟩⟩
      refine ⟨⟨v, hv⟩, funext fun j ↦ ?_⟩
      simp [proj, v, j.2]
    let e1 : BottomLayer D2 1 ≃ₗ[K] (Fin (p - 1) → K) :=
      LinearEquiv.ofBijective (Submodule.liftQ (layerDen D2 1) proj (by rw [← hker_proj]))
        ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker_proj, Submodule.mkQ_map_self],
         fun f ↦ by
           obtain ⟨v, rfl⟩ := hsurj_proj f
           exact ⟨Submodule.Quotient.mk v, rfl⟩⟩
    have he1_map : ∀ z, e1 (bottomLayerMap D2 (1 + D1) hcomm 1 z) =
        jordanBlock K (p - 1) (e1 z) := by
      intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
      funext j
      change v ⟨j.1, by omega⟩ + D1 v ⟨j.1, by omega⟩ =
        v ⟨j.1, by omega⟩ + shift K (p - 1) (fun t : Fin (p - 1) ↦ v ⟨t.1, by omega⟩) j
      congr 1
      simp only [D1, doubleSemisimpD1, LinearMap.coe_mk, AddHom.coe_mk, shift, LinearMap.pi_apply]
      have hj_lt : j.1 + 1 < p := by omega
      simp only [hj_lt, ↓reduceDIte]
      by_cases hj2 : j.1 + 1 < p - 1
      · simp [hj2]
      · simp only [hj2, ↓reduceDIte, LinearMap.zero_apply]
        have hEq : (⟨j.1 + 1, by omega⟩ : Fin (p + 1)) = ⟨p - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hEq]
        exact (hmem_ker2 v).mp hv.1
    rw [sdim_conj p _ _ e1 he1_map, sdim_jordanBlock (K := K) p (by omega : 0 < p - 1), sdimNat]
    have hpow_neg : (-1 : ZMod p) ^ (p - 1 + 1) = -1 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact hp_odd.neg_one_pow
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_one]
    simp [hpow_neg, hpm1]
  have hterm2 : sdimNat p 2 * sdim p (bottomLayerMap D2 (1 + D1) hcomm 2) = -2 := by
    let evalP : layerNum D2 2 →ₗ[K] (Fin 1 → K) :=
      { toFun := fun v _ ↦ v.1 ⟨p, by omega⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker_evalP : LinearMap.ker evalP = layerDen D2 2 := by
      ext ⟨v, hv⟩
      rw [LinearMap.mem_ker]
      constructor
      · intro h0
        have hvp : v ⟨p, by omega⟩ = 0 := congrFun h0 0
        have him : v ∈ LinearMap.range D2 := by simpa [pow_one] using hv.2
        have hv0 : v = 0 := funext fun i ↦ by
          by_cases hip : i.1 = p
          · have : i = ⟨p, by omega⟩ := Fin.ext hip; rw [this, hvp]; rfl
          · exact (hmem_im2 v).mp him i hip
        subst hv0; exact Submodule.zero_mem _
      · intro hden
        have h2 : v ∈ LinearMap.range (D2 ^ 2) := hden.2
        rw [doubleSemisimpD2_sq K p (by omega)] at h2
        rcases h2 with ⟨_, rfl⟩
        rfl
    have hsurj_evalP : Function.Surjective evalP := by
      intro f
      let v : Fin (p + 1) → K := fun i ↦ if i.1 = p then f 0 else 0
      have hv_im : v ∈ LinearMap.range (D2 ^ 1) := by
        rw [pow_one, hmem_im2]; intro i hi; simp [v, hi]
      have hv : v ∈ layerNum D2 2 :=
        ⟨(hmem_ker2 v).mpr (by simp [v, show p - 1 ≠ p by omega]), hv_im⟩
      refine ⟨⟨v, hv⟩, funext fun j ↦ ?_⟩
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0; simp [evalP, v]
    let e2 : BottomLayer D2 2 ≃ₗ[K] (Fin 1 → K) :=
      LinearEquiv.ofBijective (Submodule.liftQ (layerDen D2 2) evalP (by rw [← hker_evalP]))
        ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker_evalP, Submodule.mkQ_map_self],
         fun f ↦ by
           obtain ⟨v, rfl⟩ := hsurj_evalP f
           exact ⟨Submodule.Quotient.mk v, rfl⟩⟩
    have he2_map : ∀ z, e2 (bottomLayerMap D2 (1 + D1) hcomm 2 z) =
        (1 : Module.End K (Fin 1 → K)) (e2 z) := by
      intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
      funext _
      change v ⟨p, by omega⟩ + D1 v ⟨p, by omega⟩ = v ⟨p, by omega⟩
      simp [D1, doubleSemisimpD1]
    rw [sdim_conj p _ _ e2 he2_map]
    have h1 : sdim p (1 : Module.End K (Fin 1 → K)) = 1 := by
      rw [sdim, finrank_fin_fun, Finset.Icc_self, Finset.sum_singleton, blockCount_one,
        finrank_fin_fun]
      simp
    rw [h1, sdimNat]; norm_num
  have hsplit : Finset.Icc 1 (p - 1) =
      insert 1 (insert 2 ((Finset.Icc 1 (p - 1)).filter fun c ↦ c ≠ 1 ∧ c ≠ 2)) := by
    ext c; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_filter]; omega
  rw [sdimSP, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hrest : ∑ c ∈ (Finset.Icc 1 (p - 1)).filter (fun c ↦ c ≠ 1 ∧ c ≠ 2),
      sdimNat p c * sdim p (bottomLayerMap D2 (1 + D1) hcomm c) = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by
      rw [Finset.mem_filter] at hc
      exact hvanish c hc.1 hc.2.1 hc.2.2
  rw [hrest, add_zero, hterm1, hterm2]
  ring

/-- **Barrier Theorem (`barrier_sdimSP_noncomm`)**: for every odd prime `p` and every field `K`
(in particular, any field of characteristic `p`), iterated `sdimSP` does **not** commute on
`C_p × C_p`-modules: there exists a `(p + 1)`-dimensional module (`K[D₁, D₂]/(D₁^p, D₂^2, D₁ D₂)`)
with commuting nilpotent operators `D₁, D₂` (`D₁^p = 0`, `D₁^(p - 1) ≠ 0`, `D₂^2 = 0`, `D₂ ≠ 0`,
`D₂^p = 0`, `D₁ D₂ = D₂ D₁ = 0`) such that
`sdimSP p D₁ (1 + D₂) ≠ sdimSP p D₂ (1 + D₁)`. -/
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
    doubleSemisimpD1_pow_prime K p (by omega),
    doubleSemisimpD1_pow_sub_one_ne_zero K p (by omega),
    doubleSemisimpD2_sq K p (by omega),
    doubleSemisimpD2_ne_zero K p (by omega),
    doubleSemisimpD2_pow_prime K p (by omega),
    doubleSemisimpD1_mul_D2 K p (by omega),
    doubleSemisimpD2_mul_D1 K p (by omega),
    by rw [Commute, SemiconjBy, doubleSemisimpD1_mul_D2, doubleSemisimpD2_mul_D1], ?_⟩
  rw [sdimSP_doubleSemisimp_order1 K p hp3, sdimSP_doubleSemisimp_order2 K p hp_odd hp3]
  intro hEq
  have h20 : (2 : ZMod p) = 0 := by
    have := congrArg (· + (1 : ZMod p)) hEq
    norm_num at this
    exact this
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

end DoubleSemisimpBarrier

end OddPJordan
