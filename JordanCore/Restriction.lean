module

public import JordanCore.KrullSchmidt
public import JordanCore.Layers
import JordanCore.TensorJordan
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.TensorProduct.Pi

set_option linter.style.header false

/-!
# JordanCore.Restriction

Prop. 6.1 injectivity of `p`-th power on `I_p`, plus Lemma Z (`F_k` kills `J_2 → J_1`, `J_1 → J_2`,
and `shift 2` tensored with `id_W` for `w^p = 1`).
-/

namespace JordanCore

open Module
open scoped TensorProduct

private lemma tensor_left_intertwine {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {a b : ℕ} (f : (Fin a → K) →ₗ[K] (Fin b → K))
    (hf : ∀ v, f (jordanBlock K a v) = jordanBlock K b (f v)) (w : Module.End K W) (x : (Fin a → K) ⊗[K] W) :
    TensorProduct.map f LinearMap.id ((TensorProduct.map (jordanBlock K a) w - 1) x) =
      (TensorProduct.map (jordanBlock K b) w - 1) (TensorProduct.map f LinearMap.id x) := by
  have hc : (TensorProduct.map f (LinearMap.id : Module.End K W)).comp (TensorProduct.map (jordanBlock K a) w) =
      (TensorProduct.map (jordanBlock K b) w).comp (TensorProduct.map f LinearMap.id) := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
      show f.comp (jordanBlock K a) = (jordanBlock K b).comp f from LinearMap.ext hf]
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; rw [← LinearMap.comp_apply, hc, LinearMap.comp_apply]

public section

variable {K M N W : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup W] [Module K W]

/-- **Proposition 6.1 (injectivity of `p`-th power on `I_p`)**: if `f ≡ g (mod I_p)` and
`f^p` and `g^p` have identical Jordan types, then `f` and `g` have identical Jordan types. -/
theorem prop61_res_injective_on_Ip (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g)
    (hsame : SameModIp p f g) (hpow : ∀ k, blockCount (f ^ p) k = blockCount (g ^ p) k) :
    ∀ c, blockCount f c = blockCount g c := by
  have hp : p.Prime := Fact.out
  have hpow_block : ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (u : Module.End K V) (hu : IsUnipotent u) (k : ℕ) (hk : 1 ≤ k),
      blockCount (u ^ p) k =
        p * blockCount u (p * k) +
          ∑ r ∈ Finset.Icc 1 (p - 1),
            (r * blockCount u (p * (k - 1) + r) + (p - r) * blockCount u (p * k + r)) := by
    intro V _ _ _ u hu k hk
    obtain ⟨m, a, e, ha, he, hcard⟩ := exists_piMap_jordanBlock hu
    have he_p : ∀ x, e ((u ^ p) x) = LinearMap.piMap (fun i ↦ jordanBlock K (a i) ^ p) (e x) := by
      have hp_conj : ∀ t x, e ((u ^ t) x) = LinearMap.piMap (fun i ↦ jordanBlock K (a i) ^ t) (e x) := fun t ↦ by
        induction t with
        | zero => intro x; rfl
        | succ t ih => intro x; rw [pow_succ', Module.End.mul_apply, he, ih]; funext i; simp [pow_succ']
      exact hp_conj p
    rw [blockCount_conj _ _ e he_p k, blockCount_piMap]
    simp_rw [blockCount_jordanBlock_pow_prime p _ hk]
    have hsum_eq : ∀ d, 0 < d → (Finset.univ.filter fun i : Fin m ↦ a i = d).card = blockCount u d :=
      fun d hd ↦ (hcard d hd).symm
    have hsplit : ∀ i : Fin m,
        (if k = a i / p + 1 then a i % p else 0) + (if k = a i / p then p - a i % p else 0) =
        (if a i = p * k then p else 0) +
        ∑ r ∈ Finset.Icc 1 (p - 1),
          ((if a i = p * (k - 1) + r then r else 0) + (if a i = p * k + r then p - r else 0)) := fun i ↦ by
      have hdm := Nat.div_add_mod (a i) p
      have hmlt := Nat.mod_lt (a i) hp.pos
      by_cases hmod0 : a i % p = 0
      · have heq_ai : a i = p * (a i / p) := by omega
        have hsum0 : ∑ r ∈ Finset.Icc 1 (p - 1),
            ((if a i = p * (k - 1) + r then r else 0) + (if a i = p * k + r then p - r else 0)) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            have := Finset.mem_Icc.mp hr; simp [show a i ≠ p * (k - 1) + r by omega, show a i ≠ p * k + r by omega]
        rw [hmod0, hsum0, add_zero]; simp only [Nat.sub_zero, ite_self, zero_add]
        by_cases hkd : k = a i / p <;> [simp [hkd, heq_ai]; simp [hkd, show a i ≠ p * k by omega]]
      · have hr_mem : a i % p ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [if_neg (show a i ≠ p * k by omega), zero_add, Finset.sum_eq_single (a i % p)
          (fun r hr hne ↦ by
            have := Finset.mem_Icc.mp hr; simp [show a i ≠ p * (k - 1) + r by omega, show a i ≠ p * k + r by omega])
          (fun h ↦ absurd hr_mem h)]
        congr 1
        · by_cases h1 : k = a i / p + 1
          · simp [h1, show a i = p * (k - 1) + a i % p by rw [h1, Nat.add_sub_cancel]; omega]
          · simp [h1, show a i ≠ p * (k - 1) + a i % p by omega]
        · by_cases h2 : k = a i / p
          · simp [h2, show a i = p * k + a i % p by rw [h2]; omega]
          · simp [h2, show a i ≠ p * k + a i % p by omega]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, hsum_eq (p * k) (by nlinarith [hp.pos])]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 := (Finset.mem_Icc.mp hr).1
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, hsum_eq (p * (k - 1) + r) (by omega)]
      · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, hsum_eq (p * k + r) (by omega)]
  intro c
  by_cases hdvd : p ∣ c
  · rcases hdvd with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h1 := hpow_block f hf k hk; have h2 := hpow_block g hg k hk
      have hrem : ∀ r ∈ Finset.Icc 1 (p - 1),
          r * blockCount f (p * (k - 1) + r) + (p - r) * blockCount f (p * k + r) =
          r * blockCount g (p * (k - 1) + r) + (p - r) * blockCount g (p * k + r) := fun r hr ↦ by
        have hrb := Finset.mem_Icc.mp hr
        rw [hsame _ (by rw [Nat.dvd_add_right (dvd_mul_right p _)]; exact Nat.not_dvd_of_pos_of_lt hrb.1 (by omega)),
            hsame _ (by rw [Nat.dvd_add_right (dvd_mul_right p _)]; exact Nat.not_dvd_of_pos_of_lt hrb.1 (by omega))]
      have hpeq := hpow k; rw [h1, h2, Finset.sum_congr rfl hrem] at hpeq
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
  · exact hsame c hdvd

def j2Proj (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 1 → K) where toFun v _ := v 1; map_add' _ _ := rfl; map_smul' _ _ := rfl
def j2Incl (K : Type*) [Field K] : (Fin 1 → K) →ₗ[K] (Fin 2 → K) where
  toFun v i := if i = 0 then v 0 else 0; map_add' _ _ := funext fun i ↦ by fin_cases i <;> simp; map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp

theorem j2Proj_tensor_intertwine (w : Module.End K W) (x : (Fin 2 → K) ⊗[K] W) :
    TensorProduct.map (j2Proj K) LinearMap.id ((TensorProduct.map (jordanBlock K 2) w - 1) x) = (TensorProduct.map (jordanBlock K 1) w - 1) (TensorProduct.map (j2Proj K) LinearMap.id x) :=
  tensor_left_intertwine (j2Proj K) (fun _ ↦ funext fun i ↦ by fin_cases i; simp [j2Proj, jordanBlock, shift]) w x

theorem j2Incl_tensor_intertwine (w : Module.End K W) (x : (Fin 1 → K) ⊗[K] W) :
    TensorProduct.map (j2Incl K) LinearMap.id ((TensorProduct.map (jordanBlock K 1) w - 1) x) = (TensorProduct.map (jordanBlock K 2) w - 1) (TensorProduct.map (j2Incl K) LinearMap.id x) :=
  tensor_left_intertwine (j2Incl K) (fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [j2Incl, jordanBlock, shift]) w x

theorem shift2_tensor_intertwine (w : Module.End K W) (x : (Fin 2 → K) ⊗[K] W) :
    TensorProduct.map (shift K 2) LinearMap.id ((TensorProduct.map (jordanBlock K 2) w - 1) x) = (TensorProduct.map (jordanBlock K 2) w - 1) (TensorProduct.map (shift K 2) LinearMap.id x) :=
  tensor_left_intertwine (shift K 2) (fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [jordanBlock, shift]) w x

/-- **Lemma Z**: `F_k` kills `π ⊗ id_W`, `ι ⊗ id_W`, and `shift 2 ⊗ id_W` for `w^p = 1`, `1 ≤ k ≤ p - 1`. -/
theorem lemmaZ (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K W] {w : Module.End K W} (hw : w ^ p = 1) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    bottomLayerHom (TensorProduct.map (jordanBlock K 2) w - 1) (TensorProduct.map (jordanBlock K 1) w - 1) (TensorProduct.map (j2Proj K) LinearMap.id) (j2Proj_tensor_intertwine w) k = 0 ∧
    bottomLayerHom (TensorProduct.map (jordanBlock K 1) w - 1) (TensorProduct.map (jordanBlock K 2) w - 1) (TensorProduct.map (j2Incl K) LinearMap.id) (j2Incl_tensor_intertwine w) k = 0 ∧
    bottomLayerHom (TensorProduct.map (jordanBlock K 2) w - 1) (TensorProduct.map (jordanBlock K 2) w - 1) (TensorProduct.map (shift K 2) LinearMap.id) (shift2_tensor_intertwine w) k = 0 := by
  classical; have hw_nil : (w - 1) ^ p = 0 := by have h := sub_one_pow_prime_pow p w 1; rwa [pow_one, hw, sub_self] at h
  obtain ⟨r, d, eW, hpos, heW, _⟩ := exists_piMap_jordanBlock_of_pow_eq_zero hw_nil
  have hsingle : ∀ m, 1 ≤ m → m ≤ p → finrank K (BottomLayer (TensorProduct.map (jordanBlock K 2) (jordanBlock K m) - 1) k) = 0 ∨
      finrank K (BottomLayer (TensorProduct.map (jordanBlock K 1) (jordanBlock K m) - 1) k) = 0 := fun m hm1 hmp ↦ by
    rw [finrank_bottomLayer_eq_blockCount _ hk1, finrank_bottomLayer_eq_blockCount _ hk1, blockCount_tensor_jordanBlock_two_le_prime p hm1 hmp k, blockCount_tensor_jordanBlock_one_left, blockCount_jordanBlock K hm1 k]
    by_cases hkm : k = m <;> [(left; subst hkm; simp [show k ≠ p by omega, show k ≠ k + 1 by omega, show ¬ (2 ≤ k ∧ k = k - 1) by omega]); (right; simp [hkm])]
  have hkill : ∀ {a b : ℕ} (f : (Fin a → K) →ₗ[K] (Fin b → K)) (hf : ∀ v, f (jordanBlock K a v) = jordanBlock K b (f v)),
      (∀ j : Fin r, finrank K (BottomLayer (TensorProduct.map (jordanBlock K a) (jordanBlock K (d j)) - 1) k) = 0 ∨
        finrank K (BottomLayer (TensorProduct.map (jordanBlock K b) (jordanBlock K (d j)) - 1) k) = 0) →
      bottomLayerHom (TensorProduct.map (jordanBlock K a) w - 1) (TensorProduct.map (jordanBlock K b) w - 1) (TensorProduct.map f LinearMap.id) (tensor_left_intertwine f hf w) k = 0 := fun {a b} f hf h0 ↦ by
    let mkE (n : ℕ) := (TensorProduct.congr (LinearEquiv.refl K (Fin n → K)) eW).trans (TensorProduct.piRight K K (Fin n → K) fun j ↦ Fin (d j) → K)
    have hmkD : ∀ (n : ℕ) x, mkE n ((TensorProduct.map (jordanBlock K n) w - 1) x) = (LinearMap.piMap fun j ↦ TensorProduct.map (jordanBlock K n) (jordanBlock K (d j)) - 1) (mkE n x) := fun n x ↦ by
      have hu : ∀ z, mkE n (TensorProduct.map (jordanBlock K n) w z) = (LinearMap.piMap fun j ↦ TensorProduct.map (jordanBlock K n) (jordanBlock K (d j))) (mkE n z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with | tmul x y => ext j; simp [mkE, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, heW]; rfl | add x y hx hy => simp [map_add, hx, hy]
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hu x]; ext j; simp
    let Ea := (bottomLayerEquiv _ _ (mkE a) (hmkD a) k).trans (bottomLayerPiEquiv _ k); let Eb := (bottomLayerEquiv _ _ (mkE b) (hmkD b) k).trans (bottomLayerPiEquiv _ k)
    refine LinearMap.ext fun z ↦ Eb.injective (by
      rw [LinearMap.zero_apply, map_zero]; ext j; rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
      have hcomm : (Eb (bottomLayerHom _ _ (TensorProduct.map f LinearMap.id) (tensor_left_intertwine f hf w) k (Submodule.Quotient.mk v))) j =
          bottomLayerHom _ _ (TensorProduct.map f (LinearMap.id : Module.End K (Fin (d j) → K))) (tensor_left_intertwine f hf _) k ((Ea (Submodule.Quotient.mk v)) j) := by
        simp only [Ea, Eb, LinearEquiv.trans_apply, bottomLayerHom_mkQ]
        change Submodule.Quotient.mk (⟨(mkE b (TensorProduct.map f LinearMap.id v.1)) j, _⟩ : _) = Submodule.Quotient.mk (⟨TensorProduct.map f LinearMap.id ((mkE a v.1) j), _⟩ : _)
        congr 1; apply Subtype.ext; induction v.1 using TensorProduct.inductionOn with | tmul x y => simp [mkE, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul] | add x y hx hy => simp [map_add, hx, hy]
      rw [hcomm]; rcases h0 j with hA | hB
      · haveI : Subsingleton (BottomLayer _ k) := Module.finrank_zero_iff.mp hA; rw [Subsingleton.elim ((Ea _) j) 0, map_zero]; rfl
      · haveI : Subsingleton (BottomLayer _ k) := Module.finrank_zero_iff.mp hB; exact Subsingleton.elim _ _)
  have hproj := hkill (j2Proj K) (fun _ ↦ funext fun i ↦ by fin_cases i; simp [j2Proj, jordanBlock, shift]) fun j ↦ hsingle (d j) (hpos j).1 (hpos j).2
  refine ⟨hproj, hkill (j2Incl K) (fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [j2Incl, jordanBlock, shift]) fun j ↦ (hsingle (d j) (hpos j).1 (hpos j).2).symm, ?_⟩
  have hcomp : (TensorProduct.map (j2Incl K) (LinearMap.id : Module.End K W)).comp (TensorProduct.map (j2Proj K) LinearMap.id) = TensorProduct.map (shift K 2) LinearMap.id := by
    rw [← TensorProduct.map_comp, LinearMap.id_comp, show (j2Incl K).comp (j2Proj K) = shift K 2 from LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [j2Incl, j2Proj, shift]]
  have hfac := bottomLayerHom_comp (TensorProduct.map (j2Incl K) LinearMap.id) (j2Incl_tensor_intertwine w) (TensorProduct.map (j2Proj K) LinearMap.id) (j2Proj_tensor_intertwine w) k
  rw [hproj, LinearMap.comp_zero] at hfac; rw [← hfac]; ext v; simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ]; congr 1; exact Subtype.ext (LinearMap.congr_fun hcomp.symm v.1)

end

end JordanCore
