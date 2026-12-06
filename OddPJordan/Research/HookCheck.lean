module

public import JordanCore.Exterior
public import JordanCore.Layers
import JordanCore.Basic
import OddPJordan.Engine.VerP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

set_option linter.style.header false

/-!
# Hook Reduction for `c = 2` (`hook_check_claim1`)

Formalizes `results/half-spin-oddp-hook-check.md` §1 (`84d4eac` / `a392de0`):
* `hookComul` (`Δ : Λ^p A → Λ^(p - 1) A ⊗ A`) and `hookMul` (`μ : Λ^(p - 1) A ⊗ A → Λ^p A`),
  their `x`-equivariance (`hookMul_equivariant`, `hookComul_equivariant`), and `μ ∘ Δ = 0` in
  characteristic `p` (`hookMul_comp_hookComul`).
* **Claim 1** (`hook_check_claim1`): for every odd prime `p`, field `K` of characteristic `p`,
  and finite-dimensional `A` with unipotent `x`, on `T = Λ^p(A ⊗ K²)` with `x_T = Λ^p(x ⊗ 1)` and
  `D = Λ^p(1 ⊗ J_2) - 1`, `H = ker μ / im Δ` has identical Jordan type to `F_{p - 1}(T)` and
  `sdimSP p D x_T - [t^p] P̄_A(-t)² = sdim p x_H - sdim p x * sdim p (Λ^(p-1) x) + 2 * sdim p (Λ^p x)`.
-/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-! ### 1. General Algebraic & Polynomial Utilities -/

private lemma isUnipotent_restrict {V : Type*} [AddCommGroup V] [Module K V]
    {f : Module.End K V} (hf : IsUnipotent f) {S : Submodule K V}
    (hS : ∀ v ∈ S, f v ∈ S) : IsUnipotent (f.restrict hS) := by
  obtain ⟨k, hk⟩ := hf
  have hpow : ∀ n (w : S), (((f.restrict hS - 1) ^ n) w).1 = ((f - 1) ^ n) w.1 := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; exact congrArg (f - 1) (ih w)
  exact ⟨k, LinearMap.ext fun w ↦ Subtype.ext (by rw [hpow, hk]; rfl)⟩

private lemma natCast_ne_zero_of_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn1 : 0 < n) (hnp : n < p) : (n : K) ≠ 0 := fun h0 ↦ by
  have := Nat.le_of_dvd hn1 ((CharP.cast_eq_zero_iff K p n).mp h0); omega

private lemma four_ne_zero_of_odd_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    (4 : K) ≠ 0 := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  have h2 : (2 : K) ≠ 0 := by simpa using natCast_ne_zero_of_lt_prime (K := K) p (by omega : 0 < 2) (by omega)
  rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2

private lemma aeval_commute {V : Type*} [AddCommGroup V] [Module K V]
    {T C : Module.End K V} (hTC : Commute T C) (q : Polynomial K) :
    Commute T (Polynomial.aeval C q) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add_right ih₂
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    exact ((Commute.one_right T).smul_right a).mul_right (hTC.pow_right n)

private def rangeEquivOfInj {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (f : U →ₗ[K] V) (hf : Function.Injective f)
    (S : Submodule K V) (hr : LinearMap.range f = S) : U ≃ₗ[K] S :=
  LinearEquiv.ofBijective (f.codRestrict S fun u ↦ hr ▸ ⟨u, rfl⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by rcases hr.symm ▸ hv with ⟨u, hu⟩; exact ⟨u, Subtype.ext hu⟩⟩

private lemma card_filter_fin_lt (p k : ℕ) (hk : k ≤ p) :
    (Finset.univ.filter (fun t : Fin p ↦ t.1 < k)).card = k := by
  let emb : Fin k ↪ Fin p := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hk⟩, fun _ _ h ↦ Fin.ext (congrArg Fin.val h)⟩
  have hbij : Finset.univ.filter (fun t : Fin p ↦ t.1 < k) = Finset.univ.map emb := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (P : Polynomial R) (j : ℕ) :
    (P.comp (-Polynomial.X)).coeff j = (-1 : R) ^ j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow,
      show Polynomial.C a * ((-1 : Polynomial R) ^ n * Polynomial.X ^ n) = Polynomial.monomial n (a * (-1 : R) ^ n) by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg, map_one]; ring]
    simp only [Polynomial.coeff_monomial]; split_ifs with h <;> [subst h; skip] <;> ring

private lemma lambdaPoly_neg_sq_coeff [FiniteDimensional K A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {x : Module.End K A} (hx : IsUnipotent x) :
    let P_A : Polynomial (ZMod p) :=
      ∑ r ∈ Finset.range (finrank K A + 1), Polynomial.C (sdim p (extMap r x)) * Polynomial.X ^ r
    ((P_A.comp (-Polynomial.X)) ^ 2).coeff p = -sdim p (extMap p (LinearMap.prodMap x x)) := by
  intro P_A
  have hp_ne2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hcoeff : ∀ r, P_A.coeff r = sdim p (extMap r x) := fun r ↦ by
    dsimp only [P_A]; rw [Polynomial.finsetSum_coeff]
    by_cases hr : r ≤ finrank K A
    · rw [Finset.sum_eq_single r (fun k _ hk ↦ by simp [Ne.symm hk]) (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
    · rw [Finset.sum_eq_zero fun k hk ↦ by rw [Finset.mem_range] at hk; simp [show r ≠ k by omega]]
      exact (sdim_eq_zero_of_inIp p fun d _ ↦ blockCount_extMap_of_finrank_lt x (by omega) d).symm
  rw [← Polynomial.pow_comp, coeff_comp_neg_X, hp_odd.neg_one_pow, neg_one_mul]
  congr 1; rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ i : Fin (p + 1), P_A.coeff i.1 * P_A.coeff (p - i.1) =
      sdim p (TensorProduct.map (extMap i.1 x) (extMap (p - i.1) x)) := fun i ↦ by
    rw [hcoeff, hcoeff, sdim_tensorMap p hp_ne2 (isUnipotent_extMap hx i.1) (isUnipotent_extMap hx (p - i.1))]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
    ← sdim_piMap p _ fun i : Fin (p + 1) ↦ isUnipotent_tensorMap (isUnipotent_extMap hx i.1) (isUnipotent_extMap hx (p - i.1))]
  exact sdim_conj p _ _ (extProdEquiv K A A p) (extProdEquiv_naturality x x p)

private lemma primary_decomp_of_pairwise_coprime {V ι : Type*} [AddCommGroup V] [Module K V]
    [Fintype ι] (C : Module.End K V) (P : ι → Polynomial K)
    (hcop : Pairwise fun i j ↦ IsCoprime (P i) (P j))
    (hann : Polynomial.aeval C (∏ i : ι, P i) = 0) :
    ∃ e : (∀ i : ι, LinearMap.ker (Polynomial.aeval C (P i))) ≃ₗ[K] V,
      ∀ (T : Module.End K V), Commute T C →
        ∃ (hinv : ∀ i : ι, ∀ x ∈ LinearMap.ker (Polynomial.aeval C (P i)), T x ∈ LinearMap.ker (Polynomial.aeval C (P i))),
          ∀ v, e (LinearMap.piMap (fun i ↦ T.restrict (hinv i)) v) = T (e v) := by
  classical
  have hcop_e : ∀ i : ι, IsCoprime (P i) (∏ j ∈ Finset.univ.erase i, P j) := fun i ↦
    IsCoprime.prod_right fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm
  choose u w huw using hcop_e
  let q (i : ι) : Polynomial K := w i * ∏ j ∈ Finset.univ.erase i, P j
  let π (i : ι) : Module.End K V := Polynomial.aeval C (q i)
  have hπ_mem : ∀ i v, π i v ∈ LinearMap.ker (Polynomial.aeval C (P i)) := fun i v ↦ by
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul,
      show P i * q i = w i * ∏ j : ι, P j by rw [← Finset.mul_prod_erase Finset.univ P (Finset.mem_univ i)]; dsimp [q]; ring,
      map_mul, hann, mul_zero, LinearMap.zero_apply]
  have hπ_self : ∀ i {x}, x ∈ LinearMap.ker (Polynomial.aeval C (P i)) → π i x = x := fun i {x} hx ↦ by
    have h1 := LinearMap.congr_fun (congrArg (Polynomial.aeval C) (huw i)) x
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at h1
    rw [LinearMap.mem_ker.mp hx, map_zero, zero_add] at h1; simpa [π, q, map_mul] using h1
  have hπ_ne : ∀ {i j}, j ≠ i → ∀ {x}, x ∈ LinearMap.ker (Polynomial.aeval C (P j)) → π i x = 0 := fun {i j} hji {x} hx ↦ by
    have hprod := (Finset.mul_prod_erase (Finset.univ.erase i) P (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).symm
    have hq : q i = (w i * ∏ k ∈ (Finset.univ.erase i).erase j, P k) * P j := by dsimp [q]; rw [hprod]; ring
    rw [show π i x = Polynomial.aeval C (q i) x from rfl, hq, map_mul, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
  have hprod_dvd : ∀ (S : Finset ι) {R : Polynomial K}, (∀ k ∈ S, P k ∣ R) → (∏ k ∈ S, P k) ∣ R := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro R _; simp
    | insert a S ha ih =>
      intro R hR
      obtain ⟨r, hr⟩ := hR a (Finset.mem_insert_self a S)
      obtain ⟨s, hs⟩ := ih fun k hk ↦ hR k (Finset.mem_insert_of_mem hk)
      obtain ⟨c, d, hcd⟩ := IsCoprime.prod_right fun k hk ↦ hcop (fun h ↦ ha (h ▸ hk))
      rw [Finset.prod_insert ha]
      refine ⟨c * s + d * r, ?_⟩
      calc R = (c * P a + d * ∏ k ∈ S, P k) * R := by rw [hcd, one_mul]
        _ = c * P a * ((∏ k ∈ S, P k) * s) + d * (∏ k ∈ S, P k) * (P a * r) := by rw [add_mul]; nth_rw 1 [hs]; rw [hr]
        _ = P a * (∏ k ∈ S, P k) * (c * s + d * r) := by ring
  have hsum_one : ∑ i : ι, π i = 1 := by
    let R : Polynomial K := 1 - ∑ i : ι, q i
    obtain ⟨t, ht⟩ := hprod_dvd Finset.univ (R := R) fun k _ ↦ by
      rw [show R = (1 - q k) - ∑ i ∈ Finset.univ.erase k, q i by
        dsimp [R]; rw [← Finset.add_sum_erase _ q (Finset.mem_univ k)]; ring]
      refine dvd_sub ⟨u k, by have := huw k; dsimp [q]; linear_combination -this⟩ (Finset.dvd_sum fun i hi ↦ ?_)
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ k⟩)) _
    have h0 : Polynomial.aeval C R = 0 := by rw [ht, map_mul, hann, zero_mul]
    rw [map_sub, map_one, map_sum, sub_eq_zero] at h0; exact h0.symm
  let e : (∀ i : ι, LinearMap.ker (Polynomial.aeval C (P i))) ≃ₗ[K] V := LinearEquiv.ofLinearMap
    { toFun := fun v ↦ ∑ i, (v i).1, map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib], map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
    { toFun := fun v i ↦ ⟨π i v, hπ_mem i v⟩, map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_add _ _ _), map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_smul _ _ _) }
    (LinearMap.ext fun v ↦ by simpa [LinearMap.coe_sum, Finset.sum_apply] using LinearMap.congr_fun hsum_one v)
    (LinearMap.ext fun v ↦ funext fun i ↦ Subtype.ext <| by
      change π i (∑ j, (v j).1) = (v i).1; rw [map_sum, Finset.sum_eq_single i (fun j _ hji ↦ hπ_ne hji (v j).2) (fun h ↦ absurd (Finset.mem_univ i) h)]; exact hπ_self i (v i).2)
  refine ⟨e, fun T hTC ↦ ⟨fun i x hx ↦ ?_, fun v ↦ by change ∑ i, T (v i).1 = T (∑ i, (v i).1); rw [map_sum]⟩⟩
  rw [LinearMap.mem_ker]; rw [LinearMap.mem_ker] at hx
  rw [show Polynomial.aeval C (P i) (T x) = T (Polynomial.aeval C (P i) x) from LinearMap.congr_fun (aeval_commute hTC (P i)).eq.symm x, hx, map_zero]

/-! ### 2. `hookComulRaw`, `hookMulRaw`, Exactness Helpers, and `A ⊗ K² ≃ A × A` -/

private noncomputable def hookComulRaw (p : ℕ) (hp : 1 ≤ p) :
    (⋀[K]^p A) →ₗ[K] ((⋀[K]^(p - 1) A) ⊗[K] A) :=
  (extContractTensor (LinearMap.id : A →ₗ[K] A) (p - 1)).comp
    (extCastEquiv (Nat.sub_add_cancel hp)).symm.toLinearMap

private noncomputable def hookMulRaw (p : ℕ) (hp : 1 ≤ p) :
    ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] (⋀[K]^p A) :=
  (extCastEquiv (Nat.sub_add_cancel hp)).toLinearMap.comp
    (TensorProduct.lift <| (exteriorPower.wedge K A (p - 1) 1).compl₁₂
      LinearMap.id (exteriorPower.oneEquiv K A).symm.toLinearMap)

private lemma hookMulRaw_tmul_ιMulti (p : ℕ) (hp : 1 ≤ p) (u : Fin (p - 1) → A) (a : A) :
    hookMulRaw (K := K) (A := A) p hp (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a) =
      extCastEquiv (Nat.sub_add_cancel hp) (exteriorPower.ιMulti K ((p - 1) + 1) (Fin.append u (fun _ ↦ a))) := by
  simp only [hookMulRaw, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, LinearMap.id_apply, exteriorPower.oneEquiv_symm_apply, exteriorPower.wedge_ιMulti]

private lemma hookComulRaw_ofEq_ιMulti (p : ℕ) (hp : 1 ≤ p) (w : Fin ((p - 1) + 1) → A) :
    hookComulRaw (K := K) (A := A) p hp (extCastEquiv (Nat.sub_add_cancel hp) (exteriorPower.ιMulti K ((p - 1) + 1) w)) =
      ∑ k : Fin ((p - 1) + 1), ((-1 : K) ^ k.1) • (exteriorPower.ιMulti K (p - 1) (w ∘ k.succAbove) ⊗ₜ[K] w k) := by
  simp only [hookComulRaw, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    extContractTensor_ιMulti, LinearMap.id_apply]

private lemma hookMulRaw_comp_hookComulRaw (p : ℕ) [CharP K p] (hp : 1 ≤ p) :
    (hookMulRaw (K := K) (A := A) p hp).comp (hookComulRaw p hp) = 0 := by
  let eEq := extCastEquiv (K := K) (M := A) (Nat.sub_add_cancel hp)
  have heq : ((hookMulRaw (K := K) (A := A) p hp).comp (hookComulRaw p hp)).comp eEq.toLinearMap = 0 := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
    change hookMulRaw p hp (hookComulRaw p hp (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w))) = 0
    rw [hookComulRaw_ofEq_ιMulti, map_sum]
    have hterm : ∀ k : Fin ((p - 1) + 1),
        hookMulRaw p hp (((-1 : K) ^ k.1) • (exteriorPower.ιMulti K (p - 1) (w ∘ k.succAbove) ⊗ₜ[K] w k)) =
        ((-1 : K) ^ (p - 1)) • eEq (exteriorPower.ιMulti K ((p - 1) + 1) w) := fun k ↦ by
      rw [map_smul, hookMulRaw_tmul_ιMulti]
      have hkm : k.1 + (p - 1 - k.1) < (p - 1) + 1 := by omega
      let σ : Equiv.Perm (Fin ((p - 1) + 1)) := finShiftCycle k.1 (p - 1 - k.1) hkm
      have hcomp : w ∘ σ = Fin.append (w ∘ k.succAbove) (fun _ ↦ w k) := funext fun t ↦ by
        have hkeq : k.1 + (p - 1 - k.1) = p - 1 := by omega
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) t
        · have hσ := finShiftCycle_apply k.1 (p - 1 - k.1) hkm (Fin.castAdd 1 j); rw [hkeq] at hσ
          simp only [Fin.append_left, Function.comp_apply]
          by_cases h1 : j.1 < k.1
          · rw [show σ (Fin.castAdd 1 j) = Fin.castAdd 1 j from Fin.ext (by simpa [h1] using hσ),
              Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < k from h1)]; rfl
          · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_lt h1)]
            exact congrArg w (Fin.ext (by simpa [h1, j.2] using hσ))
        · fin_cases j; have hσ := finShiftCycle_apply k.1 (p - 1 - k.1) hkm (Fin.natAdd (p - 1) 0); rw [hkeq] at hσ
          simp only [Fin.append_right, Function.comp_apply]
          exact congrArg w (Fin.ext (by simpa [show ¬ p - 1 < k.1 by omega] using hσ))
      have hperm := (exteriorPower.ιMulti K ((p - 1) + 1)).map_perm w σ
      rw [hcomp, Units.smul_def, finShiftCycle_sign, ← Int.cast_smul_eq_zsmul K] at hperm
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at hperm
      rw [hperm, map_smul, smul_smul, ← pow_add, Nat.add_sub_of_le (by omega : k.1 ≤ p - 1)]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K, Nat.sub_add_cancel hp, CharP.cast_eq_zero K p, zero_smul]
  exact LinearMap.ext fun z ↦ by simpa [eEq.apply_symm_apply] using LinearMap.congr_fun heq (eEq.symm z)

private lemma hookMulRaw_surjective (p : ℕ) (hp : 1 ≤ p) :
    Function.Surjective (hookMulRaw (K := K) (A := A) p hp) := by
  let eEq := extCastEquiv (K := K) (M := A) (Nat.sub_add_cancel hp)
  rw [← LinearMap.range_eq_top, eq_top_iff]; intro y _
  have hmem : eEq.symm y ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K ((p - 1) + 1) (M := A))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  suffices h : eEq (eEq.symm y) ∈ LinearMap.range (hookMulRaw (K := K) (A := A) p hp) by simpa using h
  refine Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hmem
  subst hw
  refine ⟨exteriorPower.ιMulti K (p - 1) (w ∘ Fin.castSucc) ⊗ₜ[K] w (Fin.last (p - 1)), ?_⟩
  rw [hookMulRaw_tmul_ιMulti]; congr 2; funext t
  refine Fin.addCases (fun j ↦ by simp [Fin.castSucc]) (fun j ↦ by fin_cases j; exact congrArg w (Fin.ext (by simp [Fin.last]))) t

private lemma extContractTensor_id_injective [FiniteDimensional K A] (r : ℕ) :
    Function.Injective (extContractTensor (K := K) (LinearMap.id : A →ₗ[K] A) r) := by
  classical
  let n := finrank K A; let b := Module.finBasis K A
  let bR := b.exteriorPower r; let bR1 := b.exteriorPower (r + 1)
  have hlink : ∀ (φ : A →ₗ[K] K) (z : ⋀[K]^(r + 1) A),
      extContract φ r z = (TensorProduct.rid K (⋀[K]^r A)).toLinearMap
        ((LinearMap.lTensor (⋀[K]^r A) φ) (extContractTensor (LinearMap.id : A →ₗ[K] A) r z)) := fun φ z ↦
    LinearMap.congr_fun (by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        extContract_ιMulti, extContractTensor_ιMulti, LinearMap.id_apply, map_sum, map_smul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_smul]) z
  have hmem_emb : ∀ {m} (X : Set.powersetCard (Fin n) m) (x : Fin n),
      x ∈ X.1 ↔ ∃ j : Fin m, Set.powersetCard.ofFinEmbEquiv.symm X j = x := fun X x ↦ by
    rw [show X.1 = (Set.powersetCard.ofFinEmbEquiv (Set.powersetCard.ofFinEmbEquiv.symm X)).1 from
      congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply X).symm]
    simp [Set.powersetCard.ofFinEmbEquiv]
  rw [injective_iff_map_eq_zero]; intro ω hω
  apply bR1.repr.injective; rw [map_zero]; ext S
  let eS : Fin (r + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm S
  let S' : Set.powersetCard (Fin n) r := Set.powersetCard.ofFinEmbEquiv ((Fin.succAboveOrderEmb (Fin.last r)).trans eS)
  have hbasis : ∀ T : Set.powersetCard (Fin n) (r + 1),
      bR.repr (extContract (b.coord (eS (Fin.last r))) r (bR1 T)) S' = if T = S then (-1 : K) ^ r else 0 := fun T ↦ by
    let eT : Fin (r + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm T
    rw [show bR1 T = exteriorPower.ιMulti K (r + 1) (b ∘ eT) by simp [bR1, exteriorPower.basis_apply, exteriorPower.ιMulti_family, eT],
      extContract_ιMulti, map_sum, Finsupp.finset_sum_apply]
    have hterm : ∀ k : Fin (r + 1),
        bR.repr (((-1 : K) ^ k.1 * b.coord (eS (Fin.last r)) (b (eT k))) •
          exteriorPower.ιMulti K r ((b ∘ eT) ∘ k.succAbove)) S' = if T = S ∧ k = Fin.last r then (-1 : K) ^ r else 0 := fun k ↦ by
      let Tk : Set.powersetCard (Fin n) r := Set.powersetCard.ofFinEmbEquiv ((Fin.succAboveOrderEmb k).trans eT)
      have hιTk : exteriorPower.ιMulti K r ((b ∘ eT) ∘ k.succAbove) = bR Tk := by
        simp only [bR, exteriorPower.basis_apply, exteriorPower.ιMulti_family, Tk, Equiv.symm_apply_apply]; rfl
      rw [hιTk, map_smul, Finsupp.smul_apply, smul_eq_mul, bR.repr_self, b.coord_apply, b.repr_self,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases hc : T = S ∧ k = Fin.last r
      · rcases hc with ⟨rfl, rfl⟩; simp [Tk, S', eT, eS, Fin.val_last]
      · simp only [hc, ↓reduceIte]; by_cases h1 : Tk = S' <;> by_cases h2 : eT k = eS (Fin.last r) <;> try simp [h1, h2]
        exfalso; apply hc
        have hTS : T = S := Subtype.ext <| Set.ext fun x ↦ by
          have heq_emb := Set.powersetCard.ofFinEmbEquiv.injective h1
          rw [hmem_emb T x, hmem_emb S x]; change (∃ j, eT j = x) ↔ (∃ j, eS j = x)
          have hsub : ∀ {a : Fin (r + 1)} (f : Fin (r + 1) ↪o Fin n), (∃ j, f j = x) ↔ f a = x ∨ ∃ i : Fin r, f (a.succAbove i) = x :=
            fun {a} f ↦ ⟨fun ⟨j, hj⟩ ↦ if hja : j = a then Or.inl (hja ▸ hj) else let ⟨i, hi⟩ := Fin.exists_succAbove_eq hja; Or.inr ⟨i, hi.symm ▸ hj⟩,
              fun h ↦ h.elim (fun h1 ↦ ⟨a, h1⟩) (fun ⟨i, hi⟩ ↦ ⟨a.succAbove i, hi⟩)⟩
          rw [hsub (a := k) eT, hsub (a := Fin.last r) eS, h2]
          exact or_congr_right (exists_congr fun i ↦ by rw [show eT (k.succAbove i) = eS ((Fin.last r).succAbove i) from congrFun (congrArg DFunLike.coe heq_emb) i])
        subst hTS; exact ⟨rfl, eT.injective h2⟩
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    by_cases hTS : T = S
    · subst hTS; rw [Finset.sum_eq_single (Fin.last r) (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · simp [hTS]
  have h0 : bR.repr (extContract (b.coord (eS (Fin.last r))) r ω) S' = 0 := by rw [hlink, hω, map_zero, map_zero, map_zero]; rfl
  rw [← bR1.sum_repr ω, map_sum, map_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single S
    (fun T _ hTS ↦ by rw [map_smul, map_smul, Finsupp.smul_apply, hbasis T, if_neg hTS, smul_zero])
    (fun h ↦ absurd (Finset.mem_univ S) h), map_smul, map_smul, Finsupp.smul_apply, hbasis S, if_pos rfl, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero))

private lemma hookComulRaw_injective [FiniteDimensional K A] (p : ℕ) (hp : 1 ≤ p) :
    Function.Injective (hookComulRaw (K := K) (A := A) p hp) :=
  (extContractTensor_id_injective (K := K) (A := A) (p - 1)).comp (extCastEquiv (Nat.sub_add_cancel hp)).symm.injective

private noncomputable def tensorFinTwoEquiv (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    (A ⊗[K] (Fin 2 → K)) ≃ₗ[K] (A × A) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ K (fun a (v : Fin 2 → K) ↦ (v 0 • a, v 1 • a))
      (fun _ _ _ ↦ Prod.ext (smul_add _ _ _) (smul_add _ _ _)) (fun _ _ _ ↦ Prod.ext (smul_comm _ _ _) (smul_comm _ _ _))
      (fun _ _ _ ↦ Prod.ext (add_smul _ _ _) (add_smul _ _ _)) (fun _ _ _ ↦ Prod.ext (mul_smul _ _ _) (mul_smul _ _ _))))
    (LinearMap.coprod ((TensorProduct.mk K A (Fin 2 → K)).flip (Pi.single 0 1)) ((TensorProduct.mk K A (Fin 2 → K)).flip (Pi.single 1 1)))
    (LinearMap.ext fun ⟨_, _⟩ ↦ by simp)
    (TensorProduct.ext' fun a v ↦ by
      have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : K) + v 1 • Pi.single (1 : Fin 2) (1 : K) := funext fun i ↦ by fin_cases i <;> simp
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.coprod_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
      conv_rhs => rw [hv]
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul'])

private noncomputable def hookE (K A : Type*) [Field K] [AddCommGroup A] [Module K A] : Module.End K (A × A) :=
  (LinearMap.inl K A A).comp (LinearMap.snd K A A)
private noncomputable def hookF (K A : Type*) [Field K] [AddCommGroup A] [Module K A] : Module.End K (A × A) :=
  (LinearMap.inr K A A).comp (LinearMap.fst K A A)
private noncomputable def hookH (K A : Type*) [Field K] [AddCommGroup A] [Module K A] : Module.End K (A × A) :=
  LinearMap.prodMap 1 (-1)

private lemma tensorFinTwoEquiv_intertwine_x (x : Module.End K A) (z : A ⊗[K] (Fin 2 → K)) :
    tensorFinTwoEquiv K A (TensorProduct.map x (1 : Module.End K (Fin 2 → K)) z) =
      LinearMap.prodMap x x (tensorFinTwoEquiv K A z) :=
  LinearMap.congr_fun (TensorProduct.ext' fun _ _ ↦ by simp [tensorFinTwoEquiv]) z

private lemma tensorFinTwoEquiv_intertwine_y (z : A ⊗[K] (Fin 2 → K)) :
    tensorFinTwoEquiv K A (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2) z) =
      (1 + hookE K A) (tensorFinTwoEquiv K A z) :=
  LinearMap.congr_fun (TensorProduct.ext' fun a v ↦ by
    change (jordanBlock K 2 v 0 • a, jordanBlock K 2 v 1 • a) = (v 0 • a, v 1 • a) + (v 1 • a, 0)
    have h0 : jordanBlock K 2 v 0 = v 0 + v 1 := by simp [jordanBlock, shift]
    have h1 : jordanBlock K 2 v 1 = v 1 := by simp [jordanBlock, shift]
    rw [h0, h1, add_smul]; exact Prod.ext rfl (add_zero _).symm) z

/-! ### 3. Weight-Space Decomposition `Λ^p(A × A) = ⨁_i W_i` and `sl₂` / Casimir Action -/

private noncomputable def hookSummand (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) (i : Fin (p + 1)) : (⋀[K]^i.1 A) ⊗[K] (⋀[K]^(p - i.1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
  TensorProduct.lift <| ((exteriorPower.wedge K (A × A) i.1 (p - i.1)).compl₁₂
    (exteriorPower.map i.1 (LinearMap.inl K A A)) (exteriorPower.map (p - i.1) (LinearMap.inr K A A))).compr₂
      (extCastEquiv (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))).toLinearMap

private lemma hookSummand_tmul_ιMulti (p : ℕ) (i : Fin (p + 1)) (u : Fin i.1 → A) (w : Fin (p - i.1) → A) :
    hookSummand K A p i (exteriorPower.ιMulti K i.1 u ⊗ₜ[K] exteriorPower.ιMulti K (p - i.1) w) =
      exteriorPower.ιMulti K p (Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘
        Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)).symm) := by
  simp only [hookSummand, TensorProduct.lift.tmul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe, extCastEquiv_ιMulti]

private lemma hookSummand_naturality (x : Module.End K A) (p : ℕ) (i : Fin (p + 1))
    (z : (⋀[K]^i.1 A) ⊗[K] (⋀[K]^(p - i.1) A)) :
    extMap p (LinearMap.prodMap x x) (hookSummand K A p i z) =
      hookSummand K A p i (TensorProduct.map (extMap i.1 x) (extMap (p - i.1) x) z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h1 h2 => simp only [map_add, h1, h2]
  | tmul a b =>
    have hL : extMap i.1 (LinearMap.prodMap x x) (exteriorPower.map i.1 (LinearMap.inl K A A) a) =
        exteriorPower.map i.1 (LinearMap.inl K A A) (extMap i.1 x a) :=
      LinearMap.congr_fun (by rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact LinearMap.ext fun _ ↦ by simp) a
    have hR : extMap (p - i.1) (LinearMap.prodMap x x) (exteriorPower.map (p - i.1) (LinearMap.inr K A A) b) =
        exteriorPower.map (p - i.1) (LinearMap.inr K A A) (extMap (p - i.1) x b) :=
      LinearMap.congr_fun (by rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact LinearMap.ext fun _ ↦ by simp) b
    simp only [hookSummand, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, ← extCastEquiv_extMap, extMap_wedge, hL, hR]

private noncomputable def hookW (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) (i : Fin (p + 1)) : Submodule K (⋀[K]^p (A × A)) :=
  LinearMap.range (hookSummand K A p i)

private lemma ιMulti_mem_hookW_of_split (p : ℕ) (g : Fin p → A × A) (s : Finset (Fin p))
    (hs1 : ∀ t ∈ s, (g t).2 = 0) (hs2 : ∀ t ∉ s, (g t).1 = 0) :
    exteriorPower.ιMulti K p g ∈ hookW K A p ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩ := by
  classical
  set k := s.card; have hk : k ≤ p := by simpa [k] using Finset.card_le_univ s
  have hsc : sᶜ.card = p - k := by simpa [Fintype.card_fin] using Finset.card_compl s
  have hsum : k + (p - k) = p := Nat.add_sub_of_le hk
  let e₁ : Fin k ≃ {t : Fin p // t ∈ s} := s.equivFin.symm
  let e₂ : Fin (p - k) ≃ {t : Fin p // t ∉ s} := ((finCongr hsc.symm).trans (sᶜ).equivFin.symm).trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let σ : Equiv.Perm (Fin p) := ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
  let u : Fin k → A := fun j ↦ (g (e₁ j).1).1; let w : Fin (p - k) → A := fun j ↦ (g (e₂ j).1).2
  have hfun : g ∘ σ = Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hsum.symm := funext fun t ↦ by
    simp only [Function.comp_apply, σ, Equiv.trans_apply, finCongr_apply]; generalize Fin.cast hsum.symm t = t'
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) t'
    · rw [Fin.append_left, show finSumFinEquiv.symm (Fin.castAdd (p - k) j) = Sum.inl j from finSumFinEquiv.injective (by simp)]
      exact Prod.ext rfl (hs1 (e₁ j).1 (e₁ j).2)
    · rw [Fin.append_right, show finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j from finSumFinEquiv.injective (by simp)]
      exact Prod.ext (hs2 (e₂ j).1 (e₂ j).2) rfl
  have hperm := (exteriorPower.ιMulti K p).map_perm g σ; rw [hfun, ← hookSummand_tmul_ιMulti p ⟨k, Nat.lt_succ_of_le hk⟩ u w] at hperm
  rw [show exteriorPower.ιMulti K p g = (Equiv.Perm.sign σ) • hookSummand K A p ⟨k, Nat.lt_succ_of_le hk⟩ _ by
    rw [← hperm, ← mul_smul, Int.units_mul_self, one_smul], Units.smul_def]
  exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩

private lemma hookW_map_le_of_ιMulti (p : ℕ) (i : Fin (p + 1))
    (T : Module.End K (⋀[K]^p (A × A))) (S : Submodule K (⋀[K]^p (A × A)))
    (h : ∀ (u : Fin i.1 → A) (w : Fin (p - i.1) → A),
      T (hookSummand K A p i (exteriorPower.ιMulti K i.1 u ⊗ₜ[K] exteriorPower.ιMulti K (p - i.1) w)) ∈ S) :
    ∀ v ∈ hookW K A p i, T v ∈ S := by
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | add _ _ h1 h2 => rw [map_add, map_add]; exact Submodule.add_mem S h1 h2
  | tmul a b =>
    have ha : a ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K i.1 (M := A))) := by rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction (fun _ ⟨u, hu⟩ ↦ ?_) (by simp [zero_mem])
      (fun _ _ _ _ hx hy ↦ by rw [TensorProduct.add_tmul, map_add, map_add]; exact Submodule.add_mem S hx hy)
      (fun c _ _ hx ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul]; exact Submodule.smul_mem S c hx) ha
    subst hu
    have hb : b ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K (p - i.1) (M := A))) := by rw [exteriorPower.ιMulti_span]; trivial
    exact Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ hw ▸ h u w) (by simp [zero_mem])
      (fun _ _ _ _ hx hy ↦ by rw [TensorProduct.tmul_add, map_add, map_add]; exact Submodule.add_mem S hx hy)
      (fun c _ _ hx ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul]; exact Submodule.smul_mem S c hx) hb

private noncomputable def hookProdTo (K A : Type*) [Field K] [AddCommGroup A] [Module K A] (p : ℕ) :
    (∀ i : Fin (p + 1), (⋀[K]^i.1 A) ⊗[K] (⋀[K]^(p - i.1) A)) →ₗ[K] (⋀[K]^p (A × A)) :=
  ∑ i : Fin (p + 1), (hookSummand K A p i).comp (LinearMap.proj i)

private noncomputable def hookProdEquiv (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (p : ℕ) :
    (∀ i : Fin (p + 1), (⋀[K]^i.1 A) ⊗[K] (⋀[K]^(p - i.1) A)) ≃ₗ[K] (⋀[K]^p (A × A)) := by
  classical
  have hsurj : Function.Surjective (hookProdTo K A p) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span K p (A × A), Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [show v = (fun k ↦ LinearMap.inl K A A (v k).1) + (fun k ↦ LinearMap.inr K A A (v k).2) from funext fun _ ↦ by ext <;> simp]
    change (exteriorPower.ιMulti K p (M := A × A)).toMultilinearMap _ ∈ _
    rw [(exteriorPower.ιMulti K p (M := A × A)).toMultilinearMap.map_add_univ]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    obtain ⟨z, hz⟩ := ιMulti_mem_hookW_of_split p (s.piecewise (fun k ↦ LinearMap.inl K A A (v k).1) (fun k ↦ LinearMap.inr K A A (v k).2)) s
      (fun t ht ↦ by simp [Finset.piecewise_eq_of_mem _ _ _ ht]) (fun t ht ↦ by simp [Finset.piecewise_eq_of_notMem _ _ _ ht])
    refine ⟨Pi.single (M := fun i : Fin (p + 1) ↦ (⋀[K]^i.1 A) ⊗[K] (⋀[K]^(p - i.1) A)) ⟨s.card, _⟩ z, ?_⟩
    simp only [hookProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single ⟨s.card, _⟩ (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simpa using hz
  exact LinearEquiv.ofBijective (hookProdTo K A p)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (extProdEquiv K A A p).finrank_eq).mpr hsurj, hsurj⟩

private noncomputable def hookProj (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (p : ℕ) (i : Fin (p + 1)) : Module.End K (⋀[K]^p (A × A)) :=
  (hookSummand K A p i).comp ((LinearMap.proj i).comp (hookProdEquiv K A p).symm.toLinearMap)

private lemma hookProdEquiv_single [FiniteDimensional K A] (p : ℕ) (i : Fin (p + 1))
    (z : (⋀[K]^i.1 A) ⊗[K] (⋀[K]^(p - i.1) A)) :
    hookProdEquiv K A p (Pi.single (M := fun k : Fin (p + 1) ↦ (⋀[K]^k.1 A) ⊗[K] (⋀[K]^(p - k.1) A)) i z) =
      hookSummand K A p i z := by
  classical
  change hookProdTo K A p (Pi.single i z) = _
  simp only [hookProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp

private lemma hookSummand_injective [FiniteDimensional K A] (p : ℕ) (i : Fin (p + 1)) :
    Function.Injective (hookSummand K A p i) := fun z₁ z₂ h ↦ by
  classical
  have := congrFun ((hookProdEquiv K A p).injective (by rw [hookProdEquiv_single, hookProdEquiv_single, h])) i
  simpa using this

private lemma hookProj_summand [FiniteDimensional K A] (p : ℕ) (i j : Fin (p + 1))
    (z : (⋀[K]^j.1 A) ⊗[K] (⋀[K]^(p - j.1) A)) :
    hookProj K A p i (hookSummand K A p j z) = if i = j then hookSummand K A p j z else 0 := by
  classical
  change hookSummand K A p i ((hookProdEquiv K A p).symm (hookSummand K A p j z) i) = _
  rw [← hookProdEquiv_single p j z, LinearEquiv.symm_apply_apply]
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [hij]

private lemma hookProj_sum_eq_one [FiniteDimensional K A] (p : ℕ) : ∑ i : Fin (p + 1), hookProj K A p i = 1 :=
  LinearMap.ext fun v ↦ by simpa [hookProj, hookProdTo] using (hookProdEquiv K A p).apply_symm_apply v

private lemma hookProj_mem_W [FiniteDimensional K A] (p : ℕ) (i : Fin (p + 1)) (v : ⋀[K]^p (A × A)) :
    hookProj K A p i v ∈ hookW K A p i := ⟨(hookProdEquiv K A p).symm v i, rfl⟩

private lemma hookProj_eq_self_of_mem_W [FiniteDimensional K A] (p : ℕ) (i : Fin (p + 1))
    {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p i) : hookProj K A p i v = v := by
  rcases hv with ⟨z, rfl⟩; simp [hookProj_summand]

private lemma hookProj_eq_zero_of_mem_W_ne [FiniteDimensional K A] (p : ℕ) {i j : Fin (p + 1)}
    (hij : i ≠ j) {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p j) : hookProj K A p i v = 0 := by
  rcases hv with ⟨z, rfl⟩; simp [hookProj_summand, hij]

private lemma hookProj_commute_of_preserves_W [FiniteDimensional K A] (p : ℕ)
    {T : Module.End K (⋀[K]^p (A × A))} (hT : ∀ i, ∀ v ∈ hookW K A p i, T v ∈ hookW K A p i) (i : Fin (p + 1)) :
    Commute T (hookProj K A p i) := by
  rw [Commute, SemiconjBy]; refine LinearMap.ext fun v ↦ ?_
  have hv : v = ∑ j : Fin (p + 1), hookProj K A p j v := by
    simpa [LinearMap.coe_sum, Finset.sum_apply] using (LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v).symm
  change T (hookProj K A p i v) = hookProj K A p i (T v); conv_rhs => rw [hv, map_sum, map_sum]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ hookProj_eq_zero_of_mem_W_ne p (Ne.symm hji) (hT j _ (hookProj_mem_W p j v)))
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  exact (hookProj_eq_self_of_mem_W p i (hT i _ (hookProj_mem_W p i v))).symm

private noncomputable def hookCasimir (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (p : ℕ) : Module.End K (⋀[K]^p (A × A)) :=
  (4 : K) • (derivationExt p (hookF K A) * derivationExt p (hookE K A)) +
    derivationExt p (hookH K A) * (derivationExt p (hookH K A) + (2 : K) • 1)

private def hookCasEig (K : Type*) [Field K] (k : ℕ) : K := (4 * k * (k - 1) : ℕ)
private abbrev HookIdx (p : ℕ) := Option {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}
private noncomputable def hookCasPoly (K : Type*) [Field K] (p : ℕ) : HookIdx p → Polynomial K
  | none => Polynomial.X ^ 2
  | some k => Polynomial.X - Polynomial.C (hookCasEig K k.1)

private lemma hook_sl2_base :
    hookE K A * hookF K A - hookF K A * hookE K A = hookH K A ∧
    hookH K A * hookE K A - hookE K A * hookH K A = (2 : K) • hookE K A ∧
    hookH K A * hookF K A - hookF K A * hookH K A = (-2 : K) • hookF K A ∧
    hookE K A ^ 2 = 0 ∧ hookF K A ^ 2 = 0 :=
  ⟨LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [hookE, hookF, hookH]) (by simp [hookE, hookF, hookH]),
   LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [hookE, hookH, two_smul]) (by simp [hookE, hookH]),
   LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [hookF, hookH]) (by simp [hookF, hookH, neg_smul, two_smul, sub_eq_add_neg]),
   LinearMap.ext fun ⟨_, _⟩ ↦ by simp [sq, hookE],
   LinearMap.ext fun ⟨_, _⟩ ↦ by simp [sq, hookF]⟩

private lemma hook_sl2_ext (p : ℕ) :
    let e := derivationExt p (hookE K A); let f := derivationExt p (hookF K A)
    let h := derivationExt p (hookH K A); let C := hookCasimir K A p
    e * f - f * e = h ∧ h * e - e * h = (2 : K) • e ∧ h * f - f * h = (-2 : K) • f ∧
    C = (4 : K) • (e * f) + h * (h - (2 : K) • 1) ∧ Commute C e ∧ Commute C f ∧ Commute C h := by
  obtain ⟨hEF, hHE, hHF, _, _⟩ := hook_sl2_base (K := K) (A := A)
  let e := derivationExt p (hookE K A); let f := derivationExt p (hookF K A)
  let h := derivationExt p (hookH K A); let C := hookCasimir K A p
  have hef : e * f - f * e = h := by rw [derivationExt_bracket, hEF]
  have hhe : h * e - e * h = (2 : K) • e := by rw [derivationExt_bracket, hHE, derivationExt_smul]
  have hhf : h * f - f * h = (-2 : K) • f := by rw [derivationExt_bracket, hHF, derivationExt_smul]
  have hef_eq : e * f = f * e + h := eq_add_of_sub_eq' hef
  have hhe_eq : h * e = e * h + (2 : K) • e := eq_add_of_sub_eq' hhe
  have hhf_eq : h * f = f * h + (-2 : K) • f := eq_add_of_sub_eq' hhf
  have hC_alt : C = (4 : K) • (e * f) + h * (h - (2 : K) • 1) := by
    change (4 : K) • (f * e) + h * (h + (2 : K) • 1) = _
    rw [hef_eq, smul_add, mul_add, mul_sub, mul_smul_comm, mul_one,
      show (4 : K) • h = (2 : K) • h + (2 : K) • h by rw [← add_smul]; norm_num]; abel
  have hCe : Commute C e := by
    rw [Commute, SemiconjBy, show C * e = (4 : K) • (e * f * e) + h * (h - (2 : K) • 1) * e by rw [hC_alt, add_mul, smul_mul_assoc],
      show e * C = (4 : K) • (e * f * e) + e * (h * (h + (2 : K) • 1)) by change e * ((4 : K) • (f * e) + _) = _; rw [mul_add, mul_smul_comm, mul_assoc]]
    congr 1; calc h * (h - (2 : K) • 1) * e = h * (e * h) := by rw [mul_assoc, sub_mul, smul_mul_assoc, one_mul, hhe_eq, add_sub_cancel_right]
      _ = (e * h + (2 : K) • e) * h := by rw [← mul_assoc, hhe_eq]
      _ = e * (h * (h + (2 : K) • 1)) := by rw [add_mul, smul_mul_assoc, mul_add, mul_add, mul_smul_comm, mul_one, mul_assoc, mul_smul_comm]
  have hCf : Commute C f := by
    rw [Commute, SemiconjBy, show C * f = (4 : K) • (f * e * f) + h * (h + (2 : K) • 1) * f by change ((4 : K) • (f * e) + _) * f = _; rw [add_mul, smul_mul_assoc],
      show f * C = (4 : K) • (f * e * f) + f * (h * (h - (2 : K) • 1)) by rw [hC_alt, mul_add, mul_smul_comm, mul_assoc]]
    congr 1; calc h * (h + (2 : K) • 1) * f = h * (f * h) := by rw [mul_assoc, add_mul, smul_mul_assoc, one_mul, hhf_eq, add_assoc, neg_smul, neg_add_cancel, add_zero]
      _ = (f * h + (-2 : K) • f) * h := by rw [← mul_assoc, hhf_eq]
      _ = f * (h * (h - (2 : K) • 1)) := by rw [add_mul, neg_smul, neg_mul, smul_mul_assoc, mul_sub, mul_sub, mul_smul_comm, mul_one, mul_assoc, mul_smul_comm, sub_eq_add_neg]
  have hCh : Commute C h := by
    have h1 : h * (f * e) = (f * e) * h := by
      calc h * (f * e) = f * (e * h + (2 : K) • e) + (-2 : K) • (f * e) := by rw [← mul_assoc, hhf_eq, add_mul, mul_assoc, smul_mul_assoc, hhe_eq]
        _ = (f * e) * h := by rw [mul_add, mul_assoc, mul_smul_comm, add_assoc, neg_smul, add_neg_cancel, add_zero]
    change ((4 : K) • (f * e) + h * (h + (2 : K) • 1)) * h = h * ((4 : K) • (f * e) + h * (h + (2 : K) • 1))
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← h1]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
  exact ⟨hef, hhe, hhf, hC_alt, hCe, hCf, hCh⟩

private lemma hookH_on_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p i) :
    derivationExt p (hookH K A) v = ((2 * i.1 : ℕ) : K) • v := by
  have hsub : ∀ v ∈ hookW K A p i, (derivationExt p (hookH K A) - ((2 * i.1 : ℕ) : K) • 1) v ∈ (⊥ : Submodule K _) :=
    hookW_map_le_of_ιMulti p i _ ⊥ fun u w ↦ by
      rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
        hookSummand_tmul_ιMulti, derivationExt_ιMulti]
      have hi : i.1 + (p - i.1) = p := Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)
      let f := Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hi.symm
      have hterm : ∀ t : Fin p, exteriorPower.ιMulti K p (Function.update f t (hookH K A (f t))) =
          (if t.1 < i.1 then (1 : K) else -1) • exteriorPower.ιMulti K p f := fun t ↦ by
        have hft : hookH K A (f t) = (if t.1 < i.1 then (1 : K) else -1) • f t := by
          by_cases ht : t.1 < i.1
          · simp only [ht, ↓reduceIte, one_smul, f, Function.comp_apply,
              show Fin.cast hi.symm t = Fin.castAdd (p - i.1) ⟨t.1, ht⟩ from Fin.ext rfl, Fin.append_left]
            exact Prod.ext (by simp [hookH]) (by simp [hookH])
          · simp only [ht, ↓reduceIte, neg_smul, one_smul, f, Function.comp_apply,
              show Fin.cast hi.symm t = Fin.natAdd i.1 ⟨t.1 - i.1, by omega⟩ from Fin.ext (by simp; omega), Fin.append_right]
            exact Prod.ext (by simp [hookH]) (by simp [hookH])
        rw [hft, (exteriorPower.ιMulti K p).map_update_smul, Function.update_eq_self]
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_smul]; congr 1
      have hc1 : (Finset.univ.filter (fun t : Fin p ↦ t.1 < i.1)).card = i.1 := card_filter_fin_lt p i.1 (Nat.le_of_lt_succ i.2)
      have hc2 : (Finset.univ.filter (fun t : Fin p ↦ ¬ t.1 < i.1)).card = p - i.1 := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p))) (fun t : Fin p ↦ t.1 < i.1)
        rw [Finset.card_univ, Fintype.card_fin, hc1] at this; omega
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin p ↦ t.1 < i.1),
        Finset.sum_congr rfl fun _ ht ↦ if_pos (Finset.mem_filter.mp ht).2,
        Finset.sum_congr rfl fun _ ht ↦ if_neg (Finset.mem_filter.mp ht).2,
        Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one,
        Nat.cast_sub (Nat.le_of_lt_succ i.2), CharP.cast_eq_zero K p]; push_cast; ring
  exact sub_eq_zero.mp ((Submodule.mem_bot K).mp (hsub v hv))

private lemma hookE_on_W_last (p : ℕ) {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩) :
    derivationExt p (hookE K A) v = 0 :=
  (Submodule.mem_bot K).mp <| hookW_map_le_of_ιMulti p ⟨p, Nat.lt_succ_self p⟩ (derivationExt p (hookE K A)) ⊥ (fun u w ↦ by
    rw [Submodule.mem_bot, hookSummand_tmul_ιMulti, derivationExt_ιMulti]
    refine Finset.sum_eq_zero fun t _ ↦ (exteriorPower.ιMulti K p).map_coord_zero t ?_
    simp only [Function.update_self, Function.comp_apply,
      show Fin.cast (Nat.add_sub_of_le (le_refl p)).symm t = Fin.castAdd (p - p) t from Fin.ext rfl,
      Fin.append_left, hookE, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inl_apply, map_zero]) v hv

private lemma hookF_on_W_zero (p : ℕ) {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩) :
    derivationExt p (hookF K A) v = 0 :=
  (Submodule.mem_bot K).mp <| hookW_map_le_of_ιMulti p ⟨0, Nat.zero_lt_succ p⟩ (derivationExt p (hookF K A)) ⊥ (fun u w ↦ by
    rw [Submodule.mem_bot, hookSummand_tmul_ιMulti, derivationExt_ιMulti]
    refine Finset.sum_eq_zero fun t _ ↦ (exteriorPower.ιMulti K p).map_coord_zero t ?_
    simp only [Function.update_self, Function.comp_apply,
      show Fin.cast (Nat.add_sub_of_le (Nat.zero_le p)).symm t = Fin.natAdd 0 ⟨t.1, by omega⟩ from Fin.ext (by simp),
      Fin.append_right, hookF, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inr_apply, map_zero]) v hv

private lemma hookE_maps_W (p : ℕ) (i : Fin (p + 1)) (hi : i.1 < p) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) : derivationExt p (hookE K A) v ∈ hookW K A p ⟨i.1 + 1, by omega⟩ := by
  classical
  refine hookW_map_le_of_ιMulti p i (derivationExt p (hookE K A)) (hookW K A p ⟨i.1 + 1, by omega⟩) (fun u w ↦ ?_) v hv
  have hsum : i.1 + (p - i.1) = p := by omega
  rw [hookSummand_tmul_ιMulti, derivationExt_ιMulti]; refine Submodule.sum_mem _ fun t _ ↦ ?_
  let f := Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hsum.symm
  by_cases ht : t.1 < i.1
  · rw [(exteriorPower.ιMulti K p).map_coord_zero t (by
      simp only [Function.update_self, f, Function.comp_apply, show Fin.cast hsum.symm t = Fin.castAdd (p - i.1) ⟨t.1, ht⟩ from Fin.ext rfl,
        Fin.append_left, hookE, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inl_apply, map_zero])]; exact zero_mem _
  · let s0 := Finset.univ.filter (fun r : Fin p ↦ r.1 < i.1)
    have hcard : (insert t s0).card = i.1 + 1 := by rw [Finset.card_insert_of_notMem (by simp [s0, ht]), card_filter_fin_lt p i.1 hi.le]
    have hmem := ιMulti_mem_hookW_of_split p (Function.update f t (hookE K A (f t))) (insert t s0)
      (fun r hr ↦ (Finset.mem_insert.mp hr).elim (fun h ↦ by subst h; simp [hookE]) fun hr0 ↦ by
        have hrlt := (Finset.mem_filter.mp hr0).2
        simp [Function.update_of_ne (show r ≠ t from fun h ↦ ht (h ▸ hrlt)), f, show Fin.cast hsum.symm r = Fin.castAdd (p - i.1) ⟨r.1, hrlt⟩ from Fin.ext rfl])
      (fun r hr ↦ by
        have hrt : r ≠ t := fun h ↦ hr (Finset.mem_insert.mpr (Or.inl h))
        have hrge : ¬ r.1 < i.1 := fun h ↦ hr (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        simp [Function.update_of_ne hrt, f, show Fin.cast hsum.symm r = Fin.natAdd i.1 ⟨r.1 - i.1, by omega⟩ from Fin.ext (by simp; omega)])
    rwa [show (⟨(insert t s0).card, _⟩ : Fin (p + 1)) = ⟨i.1 + 1, by omega⟩ from Fin.ext hcard] at hmem

private lemma hookF_maps_W (p : ℕ) (i : Fin (p + 1)) (hi : 0 < i.1) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) : derivationExt p (hookF K A) v ∈ hookW K A p ⟨i.1 - 1, by omega⟩ := by
  classical
  refine hookW_map_le_of_ιMulti p i (derivationExt p (hookF K A)) (hookW K A p ⟨i.1 - 1, by omega⟩) (fun u w ↦ ?_) v hv
  have hsum : i.1 + (p - i.1) = p := Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)
  rw [hookSummand_tmul_ιMulti, derivationExt_ιMulti]; refine Submodule.sum_mem _ fun t _ ↦ ?_
  let f := Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ w) ∘ Fin.cast hsum.symm
  by_cases ht : t.1 < i.1
  · let s0 := Finset.univ.filter (fun r : Fin p ↦ r.1 < i.1)
    have hcard : (s0.erase t).card = i.1 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩), card_filter_fin_lt p i.1 (Nat.le_of_lt_succ i.2)]
    have hmem := ιMulti_mem_hookW_of_split p (Function.update f t (hookF K A (f t))) (s0.erase t)
      (fun r hr ↦ by
        have hrlt := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hr), f, show Fin.cast hsum.symm r = Fin.castAdd (p - i.1) ⟨r.1, hrlt⟩ from Fin.ext rfl])
      (fun r hr ↦ if hrt : r = t then (by subst hrt; simp [hookF]) else by
        have hrge : ¬ r.1 < i.1 := fun h ↦ hr (Finset.mem_erase.mpr ⟨hrt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
        simp [Function.update_of_ne hrt, f, show Fin.cast hsum.symm r = Fin.natAdd i.1 ⟨r.1 - i.1, by omega⟩ from Fin.ext (by simp; omega)])
    rwa [show (⟨(s0.erase t).card, _⟩ : Fin (p + 1)) = ⟨i.1 - 1, by omega⟩ from Fin.ext hcard] at hmem
  · rw [(exteriorPower.ιMulti K p).map_coord_zero t (by
      simp only [Function.update_self, f, Function.comp_apply, show Fin.cast hsum.symm t = Fin.natAdd i.1 ⟨t.1 - i.1, by omega⟩ from Fin.ext (by simp; omega),
        Fin.append_right, hookF, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inr_apply, map_zero])]; exact zero_mem _

private lemma hookExtE_on_W_pos (p : ℕ) (i : Fin (p + 1)) (hi : 0 < i.1) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) : extMap p (hookE K A) v = 0 :=
  have hp : 0 < p := by have := i.2; omega
  (Submodule.mem_bot K).mp <| hookW_map_le_of_ιMulti p i (extMap p (hookE K A)) ⊥ (fun u w ↦ by
    rw [Submodule.mem_bot, hookSummand_tmul_ιMulti, extMap, exteriorPower.map_apply_ιMulti]
    exact (exteriorPower.ιMulti K p).map_coord_zero ⟨0, hp⟩ (by
      simp only [Function.comp_apply, show Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)).symm ⟨0, hp⟩ = Fin.castAdd (p - i.1) ⟨0, hi⟩ from Fin.ext rfl,
        Fin.append_left, hookE, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inl_apply, map_zero])) v hv

private lemma hookExtE_maps_W_zero (p : ℕ) {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩) :
    extMap p (hookE K A) v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩ :=
  hookW_map_le_of_ιMulti p ⟨0, Nat.zero_lt_succ p⟩ (extMap p (hookE K A)) (hookW K A p ⟨p, Nat.lt_succ_self p⟩) (fun u w ↦ by
    rw [hookSummand_tmul_ιMulti, extMap, exteriorPower.map_apply_ιMulti]
    have hmem := ιMulti_mem_hookW_of_split p _ Finset.univ (fun _ _ ↦ by simp [hookE]) (fun _ h ↦ (h (Finset.mem_univ _)).elim)
    rwa [show (⟨(Finset.univ : Finset (Fin p)).card, _⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ from Fin.ext (by simp)] at hmem) v hv

private lemma hookCasimir_preserves_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) {v : ⋀[K]^p (A × A)}
    (hv : v ∈ hookW K A p i) : hookCasimir K A p v ∈ hookW K A p i := by
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
  · by_cases hip : i.1 < p
    · have hf := hookF_maps_W p ⟨i.1 + 1, by omega⟩ (by omega) (hookE_maps_W p i hip hv)
      rwa [show (⟨i.1 + 1 - 1, _⟩ : Fin (p + 1)) = i from Fin.ext (by simp)] at hf
    · have hip_eq : i = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by have := i.2; omega)
      subst hip_eq; rw [hookE_on_W_last p hv, map_zero]; exact zero_mem _
  · change derivationExt p (hookH K A) (derivationExt p (hookH K A) v + (2 : K) • v) ∈ _
    rw [hookH_on_W p i hv, ← add_smul, map_smul, hookH_on_W p i hv]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv)

private lemma hook_four_fe_on_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p i) :
    (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) v) =
      hookCasimir K A p v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v := by
  have hC : hookCasimir K A p v = (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) v) +
      derivationExt p (hookH K A) (derivationExt p (hookH K A) v + (2 : K) • v) := rfl
  rw [hookH_on_W p i hv, ← add_smul, map_smul, hookH_on_W p i hv, smul_smul,
    show (((2 * i.1 : ℕ) : K) + 2) * ((2 * i.1 : ℕ) : K) = ((4 * i.1 * (i.1 + 1) : ℕ) : K) by push_cast; ring] at hC
  exact eq_sub_of_add_eq hC.symm

private lemma hook_four_ef_on_W (p : ℕ) [CharP K p] (i : Fin (p + 1)) (hi : 0 < i.1) {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p i) :
    (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) v) =
      hookCasimir K A p v - ((4 * (i.1 - 1) * i.1 : ℕ) : K) • v := by
  have hC : hookCasimir K A p v = (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) v) +
      derivationExt p (hookH K A) (derivationExt p (hookH K A) v - (2 : K) • v) := by
    rw [(hook_sl2_ext (K := K) (A := A) p).2.2.2.1]; rfl
  rw [hookH_on_W p i hv, ← sub_smul, map_smul, hookH_on_W p i hv, smul_smul,
    show (((2 * i.1 : ℕ) : K) - 2) * ((2 * i.1 : ℕ) : K) = ((4 * (i.1 - 1) * i.1 : ℕ) : K) by
      simp only [Nat.cast_mul, Nat.cast_sub hi]; push_cast; ring] at hC
  exact eq_sub_of_add_eq hC.symm

private lemma hookCasimir_on_W_zero (p : ℕ) [CharP K p] {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p ⟨0, Nat.zero_lt_succ p⟩) :
    hookCasimir K A p v = 0 := by
  rw [(hook_sl2_ext (K := K) (A := A) p).2.2.2.1]
  change (4 : K) • derivationExt p (hookE K A) (derivationExt p (hookF K A) v) +
    derivationExt p (hookH K A) (derivationExt p (hookH K A) v - (2 : K) • v) = 0
  rw [hookF_on_W_zero p hv, map_zero, smul_zero, hookH_on_W p ⟨0, Nat.zero_lt_succ p⟩ hv]; simp [hookH_on_W p ⟨0, Nat.zero_lt_succ p⟩ hv]

private lemma hookCasimir_on_W_last (p : ℕ) [CharP K p] {v : ⋀[K]^p (A × A)} (hv : v ∈ hookW K A p ⟨p, Nat.lt_succ_self p⟩) :
    hookCasimir K A p v = 0 := by
  change (4 : K) • derivationExt p (hookF K A) (derivationExt p (hookE K A) v) +
    derivationExt p (hookH K A) (derivationExt p (hookH K A) v + (2 : K) • v) = 0
  rw [hookE_on_W_last p hv, map_zero, smul_zero, hookH_on_W p ⟨p, Nat.lt_succ_self p⟩ hv]
  have h2p : ((2 * p : ℕ) : K) = 0 := by rw [Nat.cast_mul, CharP.cast_eq_zero K p, mul_zero]
  simp [h2p, hookH_on_W p ⟨p, Nat.lt_succ_self p⟩ hv]

/-! ### 4. `D_P` Expansion, Powers, and Casimir Annihilating Polynomial -/

private noncomputable def hookU (K A : Type*) [Field K] [AddCommGroup A] [Module K A] (p : ℕ) : Module.End K (⋀[K]^p (A × A)) :=
  ∑ j ∈ Finset.range (p - 1), (((j + 1).factorial : K)⁻¹) • (derivationExt p (hookE K A)) ^ j
private noncomputable def hookUTail (K A : Type*) [Field K] [AddCommGroup A] [Module K A] (p : ℕ) : Module.End K (⋀[K]^p (A × A)) :=
  ∑ j ∈ Finset.range (p - 2), (((j + 2).factorial : K)⁻¹) • (derivationExt p (hookE K A)) ^ j

private lemma hookU_eq_one_add_mul (p : ℕ) (hp2 : 2 ≤ p) :
    hookU K A p = 1 + derivationExt p (hookE K A) * hookUTail K A p := by
  rw [hookU, show p - 1 = (p - 2) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul]
  rw [add_comm, hookUTail, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul_comm, ← pow_succ']

private lemma hookDP_decomp (p : ℕ) [Fact p.Prime] [CharP K p] :
    extMap p (1 + hookE K A) - 1 = derivationExt p (hookE K A) * hookU K A p + extMap p (hookE K A) := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hE2 := (hook_sl2_base (K := K) (A := A)).2.2.2.1
  have hU_mul : derivationExt p (hookE K A) * hookU K A p =
      ∑ j ∈ Finset.Ico 1 p, ((j.factorial : K)⁻¹) • (derivationExt p (hookE K A)) ^ j := by
    rw [hookU, Finset.mul_sum]
    exact Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega), by rw [Finset.mem_Ico] at hj; omega⟩)
      (fun _ _ ↦ by rw [mul_smul_comm, ← pow_succ'])
  rw [hU_mul]; apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  have h1 : extMap p (1 + hookE K A) (exteriorPower.ιMulti K p v) =
      ∑ S : Finset (Fin p), exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) := by
    rw [extMap, exteriorPower.map_apply_ιMulti, show ((1 + hookE K A : Module.End K (A × A)) ∘ v) = (fun i ↦ hookE K A (v i)) + v from funext fun _ ↦ by simp [add_comm]]
    exact (exteriorPower.ιMulti K p).toMultilinearMap.map_add_univ (fun i ↦ hookE K A (v i)) v
  have hpart : (∑ S : Finset (Fin p), exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i)) =
      ∑ j ∈ Finset.range (p + 1), ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard j,
        exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (p + 1)) (g := Finset.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr (by ext S; simp [Finset.mem_powersetCard]) fun _ _ ↦ rfl
  have hp_top : ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard p, exteriorPower.ιMulti K p (fun i ↦ if i ∈ S then hookE K A (v i) else v i) =
      extMap p (hookE K A) (exteriorPower.ιMulti K p v) := by
    rw [show (Finset.univ : Finset (Fin p)).powersetCard p = {Finset.univ} by
      ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), by rintro rfl; simp⟩, Finset.sum_singleton, extMap, exteriorPower.map_apply_ιMulti]
    simp; rfl
  rw [h1, hpart, Finset.sum_range_succ, hp_top, show Finset.range p = insert 0 (Finset.Ico 1 p) by ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp), Finset.powersetCard_zero, Finset.sum_singleton,
    Finset.sum_congr rfl fun j hj ↦ by
      rw [derivationExt_pow_of_sq_zero p hE2 j v, smul_smul, inv_mul_cancel₀ (natCast_factorial_ne_zero (K := K) p (Finset.mem_Ico.mp hj).2), one_smul]]
  simp only [Finset.notMem_empty, ↓reduceIte]; abel

private lemma hookE_pow_p_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] : derivationExt p (hookE K A) ^ p = 0 := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply, derivationExt_pow_of_sq_zero p (hook_sl2_base (K := K) (A := A)).2.2.2.1 p,
    (CharP.cast_eq_zero_iff K p p.factorial).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl), zero_smul]

private lemma hookE_extE_annihil (p : ℕ) (hp1 : 1 ≤ p) :
    derivationExt p (hookE K A) * extMap p (hookE K A) = 0 ∧
    extMap p (hookE K A) * derivationExt p (hookE K A) = 0 ∧ extMap p (hookE K A) ^ 2 = 0 := by
  have hE0 : ∀ x, hookE K A (hookE K A x) = 0 := fun x ↦ by
    simpa [sq, Module.End.mul_apply] using LinearMap.congr_fun (hook_sl2_base (K := K) (A := A)).2.2.2.1 x
  refine ⟨?_, ?_, ?_⟩ <;> (apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v)
  · simp only [LinearMap.compAlternatingMap_apply, Module.End.mul_apply, extMap, exteriorPower.map_apply_ιMulti, derivationExt_ιMulti, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun t _ ↦ (exteriorPower.ιMulti K p).map_coord_zero t (by simp [hE0])
  · simp only [LinearMap.compAlternatingMap_apply, Module.End.mul_apply, derivationExt_ιMulti, map_sum, extMap, exteriorPower.map_apply_ιMulti, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun t _ ↦ (exteriorPower.ιMulti K p).map_coord_zero t (by simp [hE0])
  · simp only [LinearMap.compAlternatingMap_apply, sq, Module.End.mul_apply, extMap, exteriorPower.map_apply_ιMulti, LinearMap.zero_apply]
    exact (exteriorPower.ιMulti K p).map_coord_zero ⟨0, hp1⟩ (by simp [hE0])

private lemma hookDP_pow_of_ge_two (p : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ} (hk : 2 ≤ k) :
    (extMap p (1 + hookE K A) - 1) ^ k = (derivationExt p (hookE K A) * hookU K A p) ^ k := by
  obtain ⟨he_ext, hext_e, hext2⟩ := hookE_extE_annihil (K := K) (A := A) p (Fact.out : p.Prime).pos
  have hUe : Commute (hookU K A p) (derivationExt p (hookE K A)) :=
    Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  have hbase : (extMap p (1 + hookE K A) - 1) ^ 2 = (derivationExt p (hookE K A) * hookU K A p) ^ 2 := by
    rw [hookDP_decomp p, sq, sq, add_mul, mul_add, mul_add, ← hUe.eq, mul_assoc, he_ext, mul_zero,
      ← mul_assoc, hext_e, zero_mul, ← sq, hext2, add_zero, add_zero, add_zero, hUe.eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => exact hbase
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ', pow_succ', ih]
    conv_lhs => rw [hookDP_decomp p]
    rw [add_mul, show extMap p (hookE K A) * (derivationExt p (hookE K A) * hookU K A p) ^ (2 + m) = 0 by
      rw [show 2 + m = (1 + m) + 1 by omega, pow_succ', ← mul_assoc, ← mul_assoc, hext_e, zero_mul, zero_mul], add_zero]

private lemma hookDP_pow_facts (p : ℕ) [Fact p.Prime] [CharP K p] (hp3 : 3 ≤ p) :
    (extMap p (1 + hookE K A) - 1) ^ (p - 1) = derivationExt p (hookE K A) ^ (p - 1) ∧
    (extMap p (1 + hookE K A) - 1) ^ p = 0 ∧
    (∀ (k : ℕ) (v : ⋀[K]^p (A × A)), extMap p (hookE K A) v = 0 →
      ((extMap p (1 + hookE K A) - 1) ^ k) v = ((derivationExt p (hookE K A) * hookU K A p) ^ k) v) ∧
    (∀ (n : ℕ) (v : ⋀[K]^p (A × A)), derivationExt p (hookE K A) v = 0 → (hookU K A p ^ n) v = v) := by
  let e := derivationExt p (hookE K A); let U := hookU K A p
  have hUe : Commute U e := Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  have hTe : Commute e (hookUTail K A p) := Commute.sum_right _ _ _ fun j _ ↦ (Commute.pow_right rfl j).smul_right _
  have hep := hookE_pow_p_eq_zero (K := K) (A := A) p
  have hp1 : (extMap p (1 + hookE K A) - 1) ^ (p - 1) = e ^ (p - 1) := by
    rw [hookDP_pow_of_ge_two p (by omega), hUe.symm.mul_pow (p - 1)]
    have hm : ∀ n, e ^ (p - 1) * U ^ n = e ^ (p - 1) := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih, hookU_eq_one_add_mul p (by omega), mul_add, mul_one,
          ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hep, zero_mul, add_zero]
    exact hm (p - 1)
  refine ⟨hp1, ?_, fun k v hv ↦ ?_, fun n v hv ↦ ?_⟩
  · rw [show p = (p - 1) + 1 by omega, pow_succ', hp1, hookDP_decomp p, add_mul, ← hUe.eq, mul_assoc,
      ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), hep, mul_zero, zero_add,
      show p - 1 = (p - 2) + 1 by omega, pow_succ', ← mul_assoc, (hookE_extE_annihil p (by omega)).2.1, zero_mul]
  · match k with
    | 0 => rfl
    | 1 => rw [pow_one, pow_one, hookDP_decomp p, LinearMap.add_apply, hv, add_zero]
    | k + 2 => rw [hookDP_pow_of_ge_two p (by omega)]
  · have h1 : U v = v := by rw [hookU_eq_one_add_mul p (by omega), LinearMap.add_apply, Module.End.one_apply, hTe.eq, Module.End.mul_apply, hv, map_zero, add_zero]
    induction n with | zero => rfl | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, h1]

private noncomputable def hookQ (K : Type*) [Field K] (m : ℕ) : Polynomial K :=
  Polynomial.X ^ 2 * ∏ k ∈ Finset.Icc 2 m, (Polynomial.X - Polynomial.C (hookCasEig K k))

private lemma hookQ_annihilates_W (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∀ m : ℕ, m ≤ (p - 1) / 2 →
      (∀ v ∈ hookW K A p ⟨m, by omega⟩, Polynomial.aeval (hookCasimir K A p) (hookQ K m) v = 0) ∧
      (∀ v ∈ hookW K A p ⟨p - m, by omega⟩, Polynomial.aeval (hookCasimir K A p) (hookQ K m) v = 0) := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  let e := derivationExt p (hookE K A); let f := derivationExt p (hookF K A); let C := hookCasimir K A p
  obtain ⟨_, _, _, _, hCe, hCf, _⟩ := hook_sl2_ext (K := K) (A := A) p
  intro m; induction m with
  | zero =>
    intro _; rw [show hookQ K 0 = Polynomial.X ^ 2 by simp [hookQ], map_pow, Polynomial.aeval_X]
    exact ⟨fun v hv ↦ by rw [sq, Module.End.mul_apply, hookCasimir_on_W_zero p hv, map_zero],
      fun v hv ↦ by rw [sq, Module.End.mul_apply, hookCasimir_on_W_last p (by simpa using hv), map_zero]⟩
  | succ m ihm =>
    intro hm
    have hstep : ∀ (i : Fin (p + 1)) (c : K) (P : Polynomial K),
        (C - c • 1) = (C - c • 1) → True := fun _ _ _ _ ↦ trivial
    by_cases hm0 : m = 0
    · subst hm0; rw [show hookQ K 1 = Polynomial.X ^ 2 by simp [hookQ], map_pow, Polynomial.aeval_X]
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · have hCv : C v = (4 : K) • e (f v) := by
          have := hook_four_ef_on_W p ⟨1, by omega⟩ (by omega) hv; simp at this; exact this.symm
        rw [sq, Module.End.mul_apply, hCv, map_smul, ← Module.End.mul_apply, hCe.eq, Module.End.mul_apply,
          hookCasimir_on_W_zero p (by simpa using hookF_maps_W p ⟨1, by omega⟩ (by omega) hv), map_zero, smul_zero]
      · have hCv : C v = (4 : K) • f (e v) := by
          have := hook_four_fe_on_W p ⟨p - 1, by omega⟩ hv
          have h0 : ((4 * (p - 1) * (p - 1 + 1) : ℕ) : K) = 0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.cast_mul, CharP.cast_eq_zero K p, mul_zero]
          rw [h0, zero_smul, sub_zero] at this; exact this.symm
        rw [sq, Module.End.mul_apply, hCv, map_smul, ← Module.End.mul_apply, hCf.eq, Module.End.mul_apply,
          hookCasimir_on_W_last p (by rwa [show (⟨p - 1 + 1, _⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ from Fin.ext (by dsimp; omega)] at *
            using hookE_maps_W p ⟨p - 1, by omega⟩ (by dsimp; omega) hv), map_zero, smul_zero]
    · have hQstep : hookQ K (m + 1) = hookQ K m * (Polynomial.X - Polynomial.C (hookCasEig K (m + 1))) := by
        simp only [hookQ, show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp : m + 1 ∉ Finset.Icc 2 m)]; ring
      rw [hQstep, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have hih := ihm (by omega)
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · have hCv : (C - hookCasEig K (m + 1) • 1) v = (4 : K) • e (f v) := by
          have := hook_four_ef_on_W p ⟨m + 1, by omega⟩ (by omega) hv
          rw [show ((4 * (m + 1 - 1) * (m + 1) : ℕ) : K) = hookCasEig K (m + 1) by simp [hookCasEig]; ring] at this
          simpa [LinearMap.sub_apply, LinearMap.smul_apply] using this.symm
        rw [Module.End.mul_apply, hCv, map_smul, ← Module.End.mul_apply, (aeval_commute hCe.symm (hookQ K m)).symm.eq,
          Module.End.mul_apply, hih.1 (f v) (by simpa using hookF_maps_W p ⟨m + 1, by omega⟩ (by omega) hv), map_zero, smul_zero]
      · have hCv : (C - hookCasEig K (m + 1) • 1) v = (4 : K) • f (e v) := by
          have := hook_four_fe_on_W p ⟨p - (m + 1), by omega⟩ hv
          rw [show ((4 * (p - (m + 1)) * (p - (m + 1) + 1) : ℕ) : K) = hookCasEig K (m + 1) by
            simp only [hookCasEig, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : m + 1 ≤ p), CharP.cast_eq_zero K p]; push_cast; ring] at this
          simpa [LinearMap.sub_apply, LinearMap.smul_apply] using this.symm
        have hem : e v ∈ hookW K A p ⟨p - m, by omega⟩ := by
          have h1 := hookE_maps_W p ⟨p - (m + 1), by omega⟩ (by dsimp; omega) hv
          rwa [show (⟨p - (m + 1) + 1, _⟩ : Fin (p + 1)) = ⟨p - m, by omega⟩ from Fin.ext (by dsimp; omega)] at h1
        rw [Module.End.mul_apply, hCv, map_smul, ← Module.End.mul_apply, (aeval_commute hCf.symm (hookQ K m)).symm.eq,
          Module.End.mul_apply, hih.2 (e v) hem, map_zero, smul_zero]

private lemma hookCasEig_ne_zero (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (hk : k ∈ Finset.Icc 2 ((p - 1) / 2)) : hookCasEig K k ≠ 0 := by
  rw [Finset.mem_Icc] at hk; simp only [hookCasEig, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_ne_zero (mul_ne_zero (four_ne_zero_of_odd_prime p hp_odd) (natCast_ne_zero_of_lt_prime p (by omega) (by omega)))
    (natCast_ne_zero_of_lt_prime p (by omega) (by omega))

private lemma hookCasEig_injective (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.Icc 2 ((p - 1) / 2)) (hk₂ : k₂ ∈ Finset.Icc 2 ((p - 1) / 2))
    (heq : hookCasEig K k₁ = hookCasEig K k₂) : k₁ = k₂ := by
  rw [Finset.mem_Icc] at hk₁ hk₂
  have hsub0 : (4 : K) * (((k₁ : K) - (k₂ : K)) * ((k₁ : K) + (k₂ : K) - 1)) = 0 := by
    have h1 := sub_eq_zero.mpr heq
    simp only [hookCasEig, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k₁), Nat.cast_sub (by omega : 1 ≤ k₂), Nat.cast_one] at h1
    linear_combination h1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_left (four_ne_zero_of_odd_prime p hp_odd)) with hd | hs
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact natCast_ne_zero_of_lt_prime (K := K) p (by omega : 0 < k₂ - k₁) (by omega) (by rw [Nat.cast_sub hlt.le]; linear_combination -hd)
    · exact natCast_ne_zero_of_lt_prime (K := K) p (by omega : 0 < k₁ - k₂) (by omega) (by rw [Nat.cast_sub hgt.le]; exact hd)
  · exact absurd (by rw [Nat.cast_sub (by omega : 1 ≤ k₁ + k₂), Nat.cast_add, Nat.cast_one]; exact hs)
      (natCast_ne_zero_of_lt_prime (K := K) p (by omega : 0 < k₁ + k₂ - 1) (by omega))

private lemma hook_casimir_annihilates [FiniteDimensional K A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) (x : Module.End K A) :
    Commute (extMap p (LinearMap.prodMap x x)) (hookCasimir K A p) ∧
    Commute (extMap p (1 + hookE K A) - 1) (hookCasimir K A p) ∧
    Pairwise (fun i j : HookIdx p ↦ IsCoprime (hookCasPoly K p i) (hookCasPoly K p j)) ∧
    Polynomial.aeval (hookCasimir K A p) (∏ i : HookIdx p, hookCasPoly K p i) = 0 := by
  let xP := extMap p (LinearMap.prodMap x x); let C := hookCasimir K A p
  have hx_e : Commute xP (derivationExt p (hookE K A)) := (commute_derivationExt_extMap p (LinearMap.ext fun ⟨_, _⟩ ↦ by simp [hookE])).symm
  have hx_f : Commute xP (derivationExt p (hookF K A)) := (commute_derivationExt_extMap p (LinearMap.ext fun ⟨_, _⟩ ↦ by simp [hookF])).symm
  have hx_h : Commute xP (derivationExt p (hookH K A)) := (commute_derivationExt_extMap p (LinearMap.ext fun ⟨_, _⟩ ↦ by simp [hookH])).symm
  have hxC : Commute xP C := ((hx_f.mul_right hx_e).smul_right (4 : K)).add_right (hx_h.mul_right (hx_h.add_right ((Commute.one_right xP).smul_right 2)))
  have hCe : Commute (derivationExt p (hookE K A)) C := (hook_sl2_ext (K := K) (A := A) p).2.2.2.2.1.symm
  have hDC : Commute (extMap p (1 + hookE K A) - 1) C := by
    rw [hookDP_decomp p]
    refine (hCe.mul_left (Commute.sum_left _ _ _ fun j _ ↦ (hCe.pow_left j).smul_left _)).add_left (LinearMap.ext fun v ↦ ?_)
    have hv : v = ∑ i : Fin (p + 1), hookProj K A p i v := by
      simpa [LinearMap.coe_sum, Finset.sum_apply] using (LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v).symm
    change extMap p (hookE K A) (C v) = C (extMap p (hookE K A) v); conv_lhs => rw [hv, map_sum, map_sum]
    conv_rhs => rw [hv, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_mem := hookProj_mem_W (K := K) (A := A) p i v
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hi0; subst hi_eq
      rw [hookCasimir_on_W_zero p hi_mem, map_zero, hookCasimir_on_W_last p (hookExtE_maps_W_zero p hi_mem)]
    · rw [hookExtE_on_W_pos p i (Nat.pos_of_ne_zero hi0) (hookCasimir_preserves_W p i hi_mem),
        hookExtE_on_W_pos p i (Nat.pos_of_ne_zero hi0) hi_mem, map_zero]
  have hlin_cop : ∀ a b : K, a ≠ b → IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := fun a b hab ↦
    ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, by
      have hm : Polynomial.C (b - a)⁻¹ * (Polynomial.C b - Polynomial.C a) = 1 := by rw [← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]
      linear_combination hm⟩
  have hcop : Pairwise (fun i j : HookIdx p ↦ IsCoprime (hookCasPoly K p i) (hookCasPoly K p j)) := fun i j hij ↦ by
    cases i with
    | none => cases j with
      | none => exact absurd rfl hij
      | some k => simpa [hookCasPoly] using (hlin_cop 0 (hookCasEig K k.1) (hookCasEig_ne_zero p hp_odd k.2).symm).pow_left (m := 2)
    | some k₁ => cases j with
      | none => simpa [hookCasPoly] using (hlin_cop 0 (hookCasEig K k₁.1) (hookCasEig_ne_zero p hp_odd k₁.2).symm).pow_left (m := 2) |>.symm
      | some k₂ => exact hlin_cop _ _ fun h ↦ hij (congrArg some (Subtype.ext (hookCasEig_injective p hp_odd k₁.2 k₂.2 h)))
  have hann : Polynomial.aeval C (∏ i : HookIdx p, hookCasPoly K p i) = 0 := by
    rw [show ∏ i : HookIdx p, hookCasPoly K p i = hookQ K ((p - 1) / 2) by
      rw [Fintype.prod_option]; simp only [hookCasPoly, hookQ]; congr 1; rw [← Finset.prod_coe_sort]]
    have hdiv : ∀ m ≤ (p - 1) / 2, hookQ K m ∣ hookQ K ((p - 1) / 2) := fun m hm ↦
      mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hm))
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ j : Fin (p + 1), hookProj K A p j v := by
      simpa [LinearMap.coe_sum, Finset.sum_apply] using (LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v).symm
    rw [hv, map_sum, LinearMap.zero_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_mem := hookProj_mem_W (K := K) (A := A) p j v
    by_cases hj : j.1 ≤ (p - 1) / 2
    · obtain ⟨q, hq⟩ := hdiv j.1 hj; rw [hq, mul_comm, map_mul, Module.End.mul_apply]
      rw [(hookQ_annihilates_W (K := K) (A := A) p hp_odd j.1 hj).1 _ (show (⟨j.1, by omega⟩ : Fin (p + 1)) = j from Fin.ext rfl ▸ hj_mem), map_zero]
    · have hj' : p - j.1 ≤ (p - 1) / 2 := by obtain ⟨t, ht⟩ := hp_odd; have := j.2; omega
      obtain ⟨q, hq⟩ := hdiv (p - j.1) hj'; rw [hq, mul_comm, map_mul, Module.End.mul_apply]
      rw [(hookQ_annihilates_W (K := K) (A := A) p hp_odd (p - j.1) hj').2 _
        (show (⟨p - (p - j.1), by omega⟩ : Fin (p + 1)) = j from Fin.ext (by dsimp; have := j.2; omega) ▸ hj_mem), map_zero]
  exact ⟨hxC, hDC, hcop, hann⟩

/-! ### 5. Shared Opaque `HookWeightBlock` & Non-Top Casimir Summands -/

private structure HookWeightBlock (K : Type*) [Field K] (p : ℕ) (T : Type*)
    [AddCommGroup T] [Module K T] where
  e : Module.End K T
  f : Module.End K T
  C : Module.End K T
  x : Module.End K T
  π : Fin (p + 1) → Module.End K T
  hCe : Commute C e
  hxe : Commute x e
  hxπ : ∀ i, Commute x (π i)
  hπ_sum : ∀ v, ∑ i : Fin (p + 1), π i v = v
  hπ_idem : ∀ i v, π i (π i v) = π i v
  hπ_orth : ∀ i j, i ≠ j → ∀ v, π i (π j v) = 0
  he_maps : ∀ (i : Fin (p + 1)), i.1 < p → ∀ v ∈ LinearMap.range (π i), e v ∈ LinearMap.range (π ⟨i.1 + 1, by omega⟩)
  hf_maps : ∀ (i : Fin (p + 1)), 0 < i.1 → ∀ v ∈ LinearMap.range (π i), f v ∈ LinearMap.range (π ⟨i.1 - 1, by omega⟩)
  hC_maps : ∀ i, ∀ v ∈ LinearMap.range (π i), C v ∈ LinearMap.range (π i)
  h4fe : ∀ i, ∀ v ∈ LinearMap.range (π i), (4 : K) • f (e v) = C v - ((4 * i.1 * (i.1 + 1) : ℕ) : K) • v
  h4ef : ∀ (i : Fin (p + 1)), 0 < i.1 → ∀ v ∈ LinearMap.range (π i), (4 : K) • e (f v) = C v - ((4 * (i.1 - 1) * i.1 : ℕ) : K) • v
  he_last : ∀ v ∈ LinearMap.range (π ⟨p, Nat.lt_succ_self p⟩), e v = 0

private noncomputable def mkHookWeightBlock [FiniteDimensional K A] (p : ℕ) [CharP K p]
    {x : Module.End K A} (T : Submodule K (⋀[K]^p (A × A)))
    (he_inv : ∀ v ∈ T, derivationExt p (hookE K A) v ∈ T)
    (hf_inv : ∀ v ∈ T, derivationExt p (hookF K A) v ∈ T)
    (hC_inv : ∀ v ∈ T, hookCasimir K A p v ∈ T)
    (hx_inv : ∀ v ∈ T, extMap p (LinearMap.prodMap x x) v ∈ T)
    (hπ_inv : ∀ i : Fin (p + 1), ∀ v ∈ T, hookProj K A p i v ∈ T) :
    HookWeightBlock K p T :=
  let π (i : Fin (p + 1)) : Module.End K T := (hookProj K A p i).restrict (hπ_inv i)
  have hmem : ∀ (i : Fin (p + 1)) (v : T), v ∈ LinearMap.range (π i) ↔ v.1 ∈ hookW K A p i := fun i v ↦
    ⟨fun ⟨w, hw⟩ ↦ hw ▸ hookProj_mem_W p i w.1, fun hv ↦ ⟨v, Subtype.ext (hookProj_eq_self_of_mem_W p i hv)⟩⟩
  have hx_pres : ∀ j, ∀ v ∈ hookW K A p j, extMap p (LinearMap.prodMap x x) v ∈ hookW K A p j := by
    rintro j _ ⟨z, rfl⟩; exact ⟨_, (hookSummand_naturality x p j z).symm⟩
  { e := (derivationExt p (hookE K A)).restrict he_inv
    f := (derivationExt p (hookF K A)).restrict hf_inv
    C := (hookCasimir K A p).restrict hC_inv
    x := (extMap p (LinearMap.prodMap x x)).restrict hx_inv
    π := π
    hCe := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (hook_sl2_ext (K := K) (A := A) p).2.2.2.2.1.eq v.1)
    hxe := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun
      (commute_derivationExt_extMap p (LinearMap.ext fun ⟨_, _⟩ ↦ by simp [hookE])).symm.eq v.1)
    hxπ := fun i ↦ LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (hookProj_commute_of_preserves_W p hx_pres i).eq v.1)
    hπ_sum := fun v ↦ Subtype.ext <| by
      rw [AddSubmonoidClass.coe_finsetSum]
      simpa [LinearMap.coe_sum, Finset.sum_apply, π] using LinearMap.congr_fun (hookProj_sum_eq_one (K := K) (A := A) p) v.1
    hπ_idem := fun i v ↦ Subtype.ext (hookProj_eq_self_of_mem_W p i (hookProj_mem_W p i v.1))
    hπ_orth := fun i j hij v ↦ Subtype.ext (hookProj_eq_zero_of_mem_W_ne p hij (hookProj_mem_W p j v.1))
    he_maps := fun i hi v hv ↦ (hmem _ _).mpr (hookE_maps_W p i hi ((hmem i v).mp hv))
    hf_maps := fun i hi v hv ↦ (hmem _ _).mpr (hookF_maps_W p i hi ((hmem i v).mp hv))
    hC_maps := fun i v hv ↦ (hmem i _).mpr (hookCasimir_preserves_W p i ((hmem i v).mp hv))
    h4fe := fun i v hv ↦ Subtype.ext (hook_four_fe_on_W p i ((hmem i v).mp hv))
    h4ef := fun i hi v hv ↦ Subtype.ext (hook_four_ef_on_W p i hi ((hmem i v).mp hv))
    he_last := fun v hv ↦ Subtype.ext (hookE_on_W_last p ((hmem _ v).mp hv)) }

private lemma bottomLayer_mul_unit_equiv {M : Type*} [AddCommGroup M] [Module K M]
    {eM DM xM U V : Module.End K M} (hcommD : Commute DM xM) (hcomme : Commute eM xM)
    (hUe : Commute U eM) (hDM : DM = eM * U) (hUV : U * V = 1) (hVU : V * U = 1) (c : ℕ) :
    ∃ e : BottomLayer DM c ≃ₗ[K] BottomLayer eM c,
      ∀ z, e (bottomLayerMap DM xM hcommD c z) = bottomLayerMap eM xM hcomme c (e z) := by
  have hUV_comm : Commute U V := by rw [Commute, SemiconjBy, hUV, hVU]
  have hker : LinearMap.ker DM = LinearMap.ker eM := by
    ext v; simp only [LinearMap.mem_ker, hDM, ← hUe.eq, Module.End.mul_apply]
    exact ⟨fun h ↦ by have h1 := congrArg V h; rw [← Module.End.mul_apply, hVU, Module.End.one_apply, map_zero] at h1; exact h1, fun h ↦ by rw [h, map_zero]⟩
  have hrng : ∀ j, LinearMap.range (DM ^ j) = LinearMap.range (eM ^ j) := fun j ↦ by
    rw [hDM, hUe.symm.mul_pow j]; ext v; simp only [LinearMap.mem_range, Module.End.mul_apply]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨(U ^ j) w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨(V ^ j) w, by rw [← Module.End.mul_apply (U ^ j), ← hUV_comm.mul_pow, hUV, one_pow, Module.End.one_apply, hw]⟩⟩
  have hnum : layerNum DM c = layerNum eM c := by simp [layerNum, hker, hrng]
  let eNum : layerNum DM c ≃ₗ[K] layerNum eM c := LinearEquiv.ofEq _ _ hnum
  have hden : (layerDen DM c).map eNum.toLinearMap = layerDen eM c := by
    ext ⟨v, hv⟩; constructor
    · rintro ⟨⟨w, _⟩, hm, heq⟩; cases congrArg Subtype.val heq; exact ⟨hker ▸ hm.1, hrng c ▸ hm.2⟩
    · intro hm; exact ⟨⟨v, hnum ▸ hv⟩, ⟨hker.symm ▸ hm.1, (hrng c).symm ▸ hm.2⟩, rfl⟩
  exact ⟨Submodule.Quotient.equiv (layerDen DM c) (layerDen eM c) eNum hden, fun z ↦ by
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨_, _⟩, rfl⟩; rfl⟩

private lemma hook_chain_sdimSP {W M : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (p m : ℕ) [Fact p.Prime] [CharP K p]
    (hm2 : 2 ≤ m) (hmp : m < p - 1) (hmev : Even m) {g : Module.End K W} (hg : IsUnipotent g)
    {eM DM xM Q : Module.End K M} (hcomm : Commute DM xM) (hQe : Commute Q eM) (hDM : DM = eM * (1 + eM * Q))
    (Φ : (Fin m → W) ≃ₗ[K] M) (hΦx : ∀ c, Φ (LinearMap.piMap (fun _ : Fin m ↦ g) c) = xM (Φ c))
    (hΦe : ∀ c, Φ (fun t : Fin m ↦ if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0) = eM (Φ c)) :
    (∀ c : ℕ, blockCount (bottomLayerMap DM xM hcomm (p - 1)) c = 0) ∧ sdimSP p DM xM hcomm = -sdim p xM := by
  let S : Module.End K (Fin m → W) :=
    { toFun := fun c t ↦ if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0
      map_add' := fun _ _ ↦ funext fun t ↦ by by_cases h : 0 < t.1 <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun t ↦ by by_cases h : 0 < t.1 <;> simp [h] }
  let G : Module.End K (Fin m → W) := LinearMap.piMap fun _ : Fin m ↦ g
  have hSG : Commute S G := LinearMap.ext fun c ↦ funext fun t ↦ by by_cases h : 0 < t.1 <;> simp [S, G, h]
  have hSpow : ∀ j c (t : Fin m), (S ^ j) c t = if h : j ≤ t.1 then c ⟨t.1 - j, by omega⟩ else 0 := fun j ↦ by
    induction j with
    | zero => intro _ _; simp
    | succ j ih => intro c t; rw [pow_succ', Module.End.mul_apply]; change (if h : 0 < t.1 then (S ^ j) c ⟨t.1 - 1, by omega⟩ else 0) = _
                   by_cases ht : 0 < t.1 <;> [simp only [ht, ↓reduceDIte, ih]; simp [ht, show ¬ j + 1 ≤ t.1 by omega]]
                   by_cases hj : j + 1 ≤ t.1 <;> [simp only [hj, show j ≤ t.1 - 1 by omega, ↓reduceDIte]; simp [hj, show ¬ j ≤ t.1 - 1 by omega]]
                   exact congrArg c (Fin.ext (by dsimp; omega))
  have hSm : S ^ m = 0 := LinearMap.ext fun c ↦ funext fun t ↦ by rw [hSpow]; simp [show ¬ m ≤ t.1 by omega]
  have heM_pow : ∀ j c, Φ ((S ^ j) c) = (eM ^ j) (Φ c) := fun j ↦ by
    induction j with | zero => intro _; simp | succ j ih => intro c; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hΦe, ih]
  have heMm : eM ^ m = 0 := LinearMap.ext fun v ↦ by simpa [hSm] using (heM_pow m (Φ.symm v)).symm
  let U : Module.End K M := 1 + eM * Q; let N : Module.End K M := -(eM * Q); let V : Module.End K M := ∑ r ∈ Finset.range m, N ^ r
  have hUe : Commute U eM := (Commute.one_left eM).add_left ((Commute.refl eM).mul_left hQe)
  have hNm : N ^ m = 0 := by rw [show N = (-1 : K) • (eM * Q) by simp [N], smul_pow, hQe.symm.mul_pow m, heMm, zero_mul, smul_zero]
  have hVU : V * U = 1 := by rw [show U = 1 - N by simp [U, N], geom_sum_mul_neg, hNm, sub_zero]
  have hUV : U * V = 1 := by rw [← ((Commute.one_left V).sub_left (Commute.sum_right _ _ _ fun r _ ↦ Commute.pow_right rfl r)).eq, ← show U = 1 - N by simp [U, N], hVU]
  have heM_xM : Commute eM xM := LinearMap.ext fun v ↦ by
    have h1 := congrArg Φ (LinearMap.congr_fun hSG.eq (Φ.symm v)); simp only [Module.End.mul_apply] at h1 ⊢
    rwa [hΦe, hΦx, hΦx, hΦe, Φ.apply_symm_apply] at h1
  have hbl_DM_S : ∀ c, ∃ e : BottomLayer DM c ≃ₗ[K] BottomLayer S c, ∀ z, e (bottomLayerMap DM xM hcomm c z) = bottomLayerMap S G hSG c (e z) := fun c ↦ by
    obtain ⟨e1, he1⟩ := bottomLayer_mul_unit_equiv hcomm heM_xM hUe hDM hUV hVU c
    let e2 := bottomLayerEquiv S eM Φ hΦe c
    refine ⟨e1.trans e2.symm, fun z ↦ e2.injective ?_⟩
    simp only [LinearEquiv.trans_apply, he1, e2.apply_symm_apply]
    have hm := bottomLayerEquiv_map hSG heM_xM Φ hΦe hΦx c (e2.symm (e1 z)); rwa [e2.apply_symm_apply] at hm
  have hkerS : ∀ u : Fin m → W, u ∈ LinearMap.ker S ↔ ∀ t : Fin m, t.1 + 1 < m → u t = 0 := fun u ↦
    ⟨fun h0 t ht ↦ by simpa [S, show 0 < t.1 + 1 by omega] using congrFun (LinearMap.mem_ker.mp h0) ⟨t.1 + 1, ht⟩,
     fun hu ↦ LinearMap.mem_ker.mpr <| funext fun t ↦ by by_cases h : 0 < t.1 <;> [exact hu ⟨t.1 - 1, by omega⟩ (by dsimp; omega); simp [S, h]]⟩
  have hrngS : ∀ j (u : Fin m → W), u ∈ LinearMap.range (S ^ j) ↔ ∀ t : Fin m, t.1 < j → u t = 0 := fun j u ↦
    ⟨fun ⟨c, hc⟩ t ht ↦ by rw [← hc, hSpow]; simp [not_le.mpr ht],
     fun hu ↦ ⟨fun t ↦ if h : t.1 + j < m then u ⟨t.1 + j, h⟩ else 0, funext fun t ↦ by
       rw [hSpow]; by_cases hj : j ≤ t.1 <;> [simp only [hj, ↓reduceDIte, Nat.sub_add_cancel hj, t.2]; simp [hj, (hu t (by omega)).symm]]⟩⟩
  have hsub_ne : ∀ c, 1 ≤ c → c ≠ m → Subsingleton (BottomLayer S c) := fun c hc1 hcm ↦ ⟨fun a b ↦ by
    rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu⟩, rfl⟩; rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv⟩, rfl⟩
    rw [Submodule.Quotient.eq]; refine ⟨Submodule.sub_mem _ hu.1 hv.1, ?_⟩
    by_cases hlt : c < m
    · exact (hrngS c _).mpr fun t ht ↦ (hkerS _).mp (Submodule.sub_mem _ hu.1 hv.1) t (by omega)
    · rw [show u = 0 from funext fun t ↦ (hrngS (c - 1) u).mp hu.2 t (by omega),
          show v = 0 from funext fun t ↦ (hrngS (c - 1) v).mp hv.2 t (by omega), sub_self]; exact zero_mem _⟩
  have hbl_m : ∃ e : BottomLayer S m ≃ₗ[K] W, ∀ z, e (bottomLayerMap S G hSG m z) = g (e z) := by
    have hden_bot : layerDen S m = ⊥ := by
      ext ⟨u, _⟩; simp only [layerDen, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_inf, hSm, LinearMap.range_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨zero_mem _, rfl⟩⟩
    let last : Fin m := ⟨m - 1, by omega⟩
    let eNumW : layerNum S m ≃ₗ[K] W := LinearEquiv.ofLinearMap
      { toFun := fun u ↦ u.1 last, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      { toFun := fun w ↦ ⟨Pi.single last w, Submodule.mem_inf.mpr
          ⟨(hkerS _).mpr fun t ht ↦ Pi.single_eq_of_ne (show t ≠ last from fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega) w,
           (hrngS (m - 1) _).mpr fun t ht ↦ Pi.single_eq_of_ne (show t ≠ last from fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega) w⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [Pi.single_add]), map_smul' := fun _ _ ↦ Subtype.ext (by simp [Pi.single_smul]) }
      (LinearMap.ext fun _ ↦ by simp)
      (LinearMap.ext fun ⟨u, hu⟩ ↦ Subtype.ext <| funext fun t ↦ by
        by_cases ht : t = last <;> [subst ht; rw [Pi.single_eq_of_ne ht]]
        · simp
        · exact ((hkerS u).mp hu.1 t (by have : t.1 ≠ m - 1 := fun h ↦ ht (Fin.ext h); omega)).symm)
    exact ⟨(Submodule.quotEquivOfEqBot _ hden_bot).trans eNumW, fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨_, _⟩, rfl⟩; rfl⟩
  refine ⟨fun c ↦ ?_, ?_⟩
  · obtain ⟨e, he⟩ := hbl_DM_S (p - 1); haveI := hsub_ne (p - 1) (by omega) (by omega)
    rw [blockCount_conj _ _ e he c]; exact blockCount_of_subsingleton _ c
  · rw [sdimSP, Finset.sum_eq_single m (fun c hc hcm ↦ by
      obtain ⟨e, he⟩ := hbl_DM_S c; haveI := hsub_ne c (Finset.mem_Icc.mp hc).1 hcm
      rw [sdim_conj p _ _ e he, sdim, Module.finrank_zero_of_subsingleton]; simp)
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
    obtain ⟨e1, he1⟩ := hbl_DM_S m; obtain ⟨e2, he2⟩ := hbl_m
    rw [sdim_conj p _ _ (e1.trans e2) (fun z ↦ by simp [he1, he2]),
      ← sdim_conj p G xM Φ hΦx, sdim_piMap p _ fun _ ↦ hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      pow_succ, hmev.neg_one_pow]; ring

private lemma hook_nontop_abstract {Tk : Type*} [AddCommGroup Tk] [Module K Tk] [FiniteDimensional K Tk]
    (p k0 : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hk1 : 2 ≤ k0) (hk2 : k0 ≤ (p - 1) / 2) (hp3 : 3 ≤ p)
    (B : HookWeightBlock K p Tk) (Dk Qk : Module.End K Tk) (hxk_unip : IsUnipotent B.x)
    (hcomm : Commute Dk B.x) (hQk_comm : Commute Qk B.e) (hDk_eq : Dk = B.e * (1 + B.e * Qk))
    (hC_eig : ∀ v : Tk, B.C v = hookCasEig K k0 • v)
    (hπ_zero_lo : ∀ i : Fin (p + 1), i.1 < k0 → B.π i = 0)
    (hπ_zero_hi : ∀ i : Fin (p + 1), p - k0 < i.1 → B.π i = 0) :
    (∀ c : ℕ, blockCount (bottomLayerMap Dk B.x hcomm (p - 1)) c = 0) ∧ sdimSP p Dk B.x hcomm = -sdim p B.x := by
  let m : ℕ := p - 2 * k0 + 1; let idxK : Fin (p + 1) := ⟨k0, by omega⟩; let W : Submodule K Tk := LinearMap.range (B.π idxK)
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hW_inv : ∀ w ∈ W, B.x w ∈ W := by rintro _ ⟨v, rfl⟩; exact ⟨B.x v, LinearMap.congr_fun (B.hxπ idxK).eq.symm v⟩
  let lam (i : ℕ) : K := hookCasEig K k0 - ((4 * i * (i + 1) : ℕ) : K)
  have hlam_ne : ∀ i, k0 ≤ i → i < p - k0 → lam i ≠ 0 := fun i hi1 hi2 ↦ by
    rw [show lam i = -((4 : K) * (((i + 1 - k0 : ℕ) : K) * ((k0 + i : ℕ) : K))) by
      simp only [lam, hookCasEig, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k0), Nat.cast_sub (by omega : k0 ≤ i + 1), Nat.cast_add, Nat.cast_one]; ring]
    exact neg_ne_zero.mpr (mul_ne_zero (four_ne_zero_of_odd_prime p hp_odd)
      (mul_ne_zero (natCast_ne_zero_of_lt_prime p (by omega) (by omega)) (natCast_ne_zero_of_lt_prime p (by omega) (by omega))))
  have he_pow_mem : ∀ (t : ℕ) (ht : t < m) (w : W), (B.e ^ t) w.1 ∈ LinearMap.range (B.π ⟨k0 + t, by dsimp [m] at ht; omega⟩) := fun t ↦ by
    induction t with | zero => intro _ w; exact w.2 | succ t ih =>
      intro ht w; rw [pow_succ', Module.End.mul_apply]
      have h1 := B.he_maps ⟨k0 + t, by dsimp [m] at ht; omega⟩ (by dsimp [m] at ht ⊢; omega) _ (ih (by omega) w)
      rwa [show (⟨k0 + t + 1, _⟩ : Fin (p + 1)) = ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩ from Fin.ext (by dsimp; omega)] at h1
  have he_top_zero : ∀ w : W, (B.e ^ m) w.1 = 0 := fun w ↦ by
    have h1 := B.he_maps ⟨k0 + (m - 1), by dsimp [m]; omega⟩ (by dsimp [m]; omega) _ (he_pow_mem (m - 1) (by omega) w)
    rw [show (⟨k0 + (m - 1) + 1, _⟩ : Fin (p + 1)) = ⟨p - k0 + 1, by omega⟩ from Fin.ext (by dsimp [m]; omega)] at h1
    rcases h1 with ⟨v, hv⟩; rw [show m = (m - 1) + 1 by omega, pow_succ', Module.End.mul_apply, ← hv, hπ_zero_hi _ (by dsimp; omega)]; rfl
  let fInv : ℕ → Module.End K Tk := Nat.rec 1 (fun t acc ↦ ((4 : K) * (lam (k0 + t))⁻¹) • (acc * B.f))
  have hfInv_left : ∀ (t : ℕ) (ht : t < m) (w : W), fInv t ((B.e ^ t) w.1) = w.1 := fun t ↦ by
    induction t with | zero => intro _ _; rfl | succ t ih =>
      intro ht w; change ((4 : K) * (lam (k0 + t))⁻¹) • fInv t (B.f (B.e ((B.e ^ t) w.1))) = w.1
      rw [← map_smul, mul_comm (4 : K), ← smul_smul, B.h4fe _ _ (he_pow_mem t (by omega) w), hC_eig, ← sub_smul,
        smul_smul, inv_mul_cancel₀ (hlam_ne (k0 + t) (by omega) (by dsimp [m] at ht; omega)), one_smul]; exact ih (by omega) w
  have hfInv_mem : ∀ (t : ℕ) (ht : t < m) {z : Tk}, z ∈ LinearMap.range (B.π ⟨k0 + t, by dsimp [m] at ht; omega⟩) → fInv t z ∈ W := fun t ↦ by
    induction t with | zero => intro _ _ hz; exact hz | succ t ih =>
      intro ht z hz; refine Submodule.smul_mem W _ (ih (by omega) ?_)
      have h1 := B.hf_maps ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩ (by dsimp; omega) _ hz
      rwa [show (⟨k0 + (t + 1) - 1, _⟩ : Fin (p + 1)) = ⟨k0 + t, by dsimp [m] at ht; omega⟩ from Fin.ext (by dsimp; omega)] at h1
  have hfInv_right : ∀ (t : ℕ) (ht : t < m) {z : Tk}, z ∈ LinearMap.range (B.π ⟨k0 + t, by dsimp [m] at ht; omega⟩) → (B.e ^ t) (fInv t z) = z := fun t ↦ by
    induction t with | zero => intro _ _ _; rfl | succ t ih =>
      intro ht z hz; change (B.e ^ (t + 1)) (((4 : K) * (lam (k0 + t))⁻¹) • fInv t (B.f z)) = z
      have hfz : B.f z ∈ LinearMap.range (B.π ⟨k0 + t, by dsimp [m] at ht; omega⟩) := by
        have h1 := B.hf_maps ⟨k0 + (t + 1), by dsimp [m] at ht; omega⟩ (by dsimp; omega) _ hz
        rwa [show (⟨k0 + (t + 1) - 1, _⟩ : Fin (p + 1)) = ⟨k0 + t, by dsimp [m] at ht; omega⟩ from Fin.ext (by dsimp; omega)] at h1
      rw [map_smul, pow_succ', Module.End.mul_apply, ih (by omega) hfz, mul_comm (4 : K), ← smul_smul,
        B.h4ef _ (by dsimp; omega) z hz, hC_eig, ← sub_smul, show k0 + (t + 1) - 1 = k0 + t by omega,
        smul_smul, inv_mul_cancel₀ (hlam_ne (k0 + t) (by omega) (by dsimp [m] at ht; omega)), one_smul]
  let Φ : (Fin m → W) ≃ₗ[K] Tk := LinearEquiv.ofLinearMap
    { toFun := fun c ↦ ∑ t : Fin m, (B.e ^ t.1) (c t).1, map_add' := fun _ _ ↦ by simp [map_add, Finset.sum_add_distrib], map_smul' := fun _ _ ↦ by simp [map_smul, Finset.smul_sum] }
    { toFun := fun z t ↦ ⟨fInv t.1 (B.π ⟨k0 + t.1, by dsimp [m] at t; omega⟩ z), hfInv_mem t.1 t.2 ⟨z, rfl⟩⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp [map_add]), map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp [map_smul]) }
    (LinearMap.ext fun z ↦ by
      change ∑ t : Fin m, (B.e ^ t.1) (fInv t.1 (B.π ⟨k0 + t.1, _⟩ z)) = z
      rw [Finset.sum_congr rfl fun t _ ↦ hfInv_right t.1 t.2 ⟨z, rfl⟩]
      conv_rhs => rw [← B.hπ_sum z]
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin (p + 1) ↦ k0 ≤ i.1 ∧ i.1 ≤ p - k0) Finset.univ) (fun i _ hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hi
        rcases hi with hlt | hgt <;> [rw [hπ_zero_lo i hlt]; rw [hπ_zero_hi i hgt]] <;> rfl)]
      exact Finset.sum_bij (fun t _ ↦ ⟨k0 + t.1, by dsimp [m] at t; omega⟩)
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by dsimp [m] at t; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi ↦ ⟨⟨i.1 - k0, by have := (Finset.mem_filter.mp hi).2; dsimp [m]; omega⟩, Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
        (fun _ _ ↦ rfl))
    (LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext <| by
      change fInv t.1 (B.π ⟨k0 + t.1, _⟩ (∑ s : Fin m, (B.e ^ s.1) (c s).1)) = (c t).1
      rw [map_sum, map_sum, Finset.sum_eq_single t (fun s _ hst ↦ by
        rcases he_pow_mem s.1 s.2 (c s) with ⟨v, hv⟩
        rw [← hv, B.hπ_orth _ _ (fun h ↦ hst (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).symm) v, map_zero])
        (fun h ↦ absurd (Finset.mem_univ t) h)]
      rcases he_pow_mem t.1 t.2 (c t) with ⟨v, hv⟩; rw [← hv, B.hπ_idem, hv, hfInv_left t.1 t.2 (c t)])
  refine hook_chain_sdimSP p m hm2 (by dsimp [m]; omega) (by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t + 1 - k0, by dsimp [m]; omega⟩)
    (isUnipotent_restrict hxk_unip hW_inv) hcomm hQk_comm hDk_eq Φ
    (fun c ↦ by change ∑ t : Fin m, (B.e ^ t.1) (B.x (c t).1) = B.x (∑ t : Fin m, (B.e ^ t.1) (c t).1); rw [map_sum]; exact Finset.sum_congr rfl fun t _ ↦ LinearMap.congr_fun (B.hxe.pow_right t.1).eq.symm (c t).1)
    (fun c ↦ by
      change ∑ t : Fin m, (B.e ^ t.1) (if h : 0 < t.1 then c ⟨t.1 - 1, by omega⟩ else 0 : W).1 = B.e (∑ s : Fin m, (B.e ^ s.1) (c s).1)
      rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m)), dif_neg (lt_irrefl 0), ZeroMemClass.coe_zero, map_zero, zero_add]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
      rw [show B.e ((B.e ^ (m - 1)) (c ⟨m - 1, by omega⟩).1) = 0 by rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]; exact he_top_zero _, zero_add]
      exact Finset.sum_bij (fun t _ ↦ (⟨t.1 - 1, by omega⟩ : Fin m))
        (fun t ht ↦ Finset.mem_erase.mpr ⟨fun h ↦ by have := Finset.ne_of_mem_erase ht; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by have h1 : 0 < t₁.1 := Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase ht₁ (Fin.ext h0); have h2 : 0 < t₂.1 := Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase ht₂ (Fin.ext h0); have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
        (fun s hs ↦ ⟨⟨s.1 + 1, by have : s.1 ≠ m - 1 := fun h ↦ Finset.ne_of_mem_erase hs (Fin.ext h); omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, Fin.ext (by simp)⟩)
        (fun t ht ↦ by have ht0 : 0 < t.1 := Nat.pos_of_ne_zero fun h0 ↦ Finset.ne_of_mem_erase ht (Fin.ext h0); simp only [ht0, ↓reduceDIte]; rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel ht0]))

private lemma hook_nontop_summand [FiniteDimensional K A] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K A} (hx : IsUnipotent x) (k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)})
    (hx_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p (some k))),
      extMap p (LinearMap.prodMap x x) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p (some k))))
    (hD_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p (some k))),
      (extMap p (1 + hookE K A) - 1) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p (some k))))
    (hcomm : Commute ((extMap p (1 + hookE K A) - 1).restrict hD_inv) ((extMap p (LinearMap.prodMap x x)).restrict hx_inv)) :
    (∀ c : ℕ, blockCount (bottomLayerMap ((extMap p (1 + hookE K A) - 1).restrict hD_inv) ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm (p - 1)) c = 0) ∧
    sdimSP p ((extMap p (1 + hookE K A) - 1).restrict hD_inv) ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm =
      -sdim p ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) := by
  have hk := Finset.mem_Icc.mp k.2
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  let Tk := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p (some k)))
  have hCv : ∀ v : Tk, hookCasimir K A p v.1 = hookCasEig K k.1 • v.1 := fun v ↦
    sub_eq_zero.mp (by simpa [hookCasPoly, Algebra.algebraMap_eq_smul_one] using LinearMap.mem_ker.mp v.2)
  have hinv_of_comm : ∀ {T : Module.End K (⋀[K]^p (A × A))}, Commute (hookCasimir K A p) T → ∀ v ∈ Tk, T v ∈ Tk := fun hC v hv ↦ by
    rw [LinearMap.mem_ker]; simp only [hookCasPoly, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    rw [← Module.End.mul_apply, hC.eq, Module.End.mul_apply, hCv ⟨v, hv⟩, map_smul]
  obtain ⟨_, _, _, _, hCe, hCf, _⟩ := hook_sl2_ext (K := K) (A := A) p
  let B := mkHookWeightBlock p Tk (hinv_of_comm hCe) (hinv_of_comm hCf) (hinv_of_comm rfl) hx_inv
    (fun i ↦ hinv_of_comm (hookProj_commute_of_preserves_W p (hookCasimir_preserves_W p) i))
  have haeval_eig : ∀ (q : Polynomial K) (v : Tk), Polynomial.aeval (hookCasimir K A p) q v.1 = (q.eval (hookCasEig K k.1)) • v.1 := fun q v ↦ by
    induction q using Polynomial.induction_on' with
    | add _ _ h1 h2 => rw [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, h1, h2]
    | monomial n a =>
      have hpow : ∀ t, (hookCasimir K A p ^ t) v.1 = (hookCasEig K k.1 ^ t) • v.1 := fun t ↦ by
        induction t with | zero => simp | succ t ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hCv v, smul_smul, pow_succ]
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, hpow, smul_smul]
  have hQ_ne : ∀ r < k.1, (hookQ K r).eval (hookCasEig K k.1) ≠ 0 := fun r hr ↦ by
    simp only [hookQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
    exact mul_ne_zero (pow_ne_zero 2 (hookCasEig_ne_zero p hp_odd k.2)) (Finset.prod_ne_zero_iff.mpr fun l hl ↦
      sub_ne_zero.mpr fun h ↦ by have := hookCasEig_injective p hp_odd k.2 (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hl).1, by have := (Finset.mem_Icc.mp hl).2; omega⟩) h; have := (Finset.mem_Icc.mp hl).2; omega)
  have hπ_lo : ∀ i : Fin (p + 1), i.1 < k.1 → B.π i = 0 := fun i hi ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd i.1 (by omega)).1 (B.π i v).1
      (show (⟨i.1, by omega⟩ : Fin (p + 1)) = i from Fin.ext rfl ▸ hookProj_mem_W p i v.1)
    rw [haeval_eig] at h0; exact (smul_eq_zero.mp h0).resolve_left (hQ_ne i.1 hi)
  have hπ_hi : ∀ i : Fin (p + 1), p - k.1 < i.1 → B.π i = 0 := fun i hi ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
    have hidx : (⟨p - (p - i.1), by omega⟩ : Fin (p + 1)) = i := Fin.ext (by dsimp; have := i.2; omega)
    have h0 := (hookQ_annihilates_W (K := K) (A := A) p hp_odd (p - i.1) (by omega)).2 (B.π i v).1 (hidx ▸ hookProj_mem_W p i v.1)
    rw [haeval_eig] at h0; exact (smul_eq_zero.mp h0).resolve_left (hQ_ne (p - i.1) (by omega))
  let Qk : Module.End K Tk := ∑ j ∈ Finset.range (p - 2), (((j + 2).factorial : K)⁻¹) • B.e ^ j
  have hDk_eq : (extMap p (1 + hookE K A) - 1).restrict hD_inv = B.e * (1 + B.e * Qk) := by
    have hpow_v : ∀ j (w : Tk), ((B.e ^ j) w).1 = ((derivationExt p (hookE K A)) ^ j) w.1 := fun j ↦ by
      induction j with | zero => intro _; rfl | succ j ih => intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; exact congrArg (derivationExt p (hookE K A)) (ih w)
    have hext0 : ∀ v : Tk, extMap p (hookE K A) v.1 = 0 := fun v ↦ by
      rw [show v.1 = ∑ i : Fin (p + 1), (B.π i v).1 by rw [← AddSubmonoidClass.coe_finsetSum, B.hπ_sum v], map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ if hi0 : i.1 = 0 then (by rw [hπ_lo i (by omega), LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero])
        else hookExtE_on_W_pos p i (Nat.pos_of_ne_zero hi0) (hookProj_mem_W p i v.1)
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    change (extMap p (1 + hookE K A) - 1) v.1 = derivationExt p (hookE K A) ((1 + B.e * Qk) v).1
    rw [hookDP_decomp p, LinearMap.add_apply, Module.End.mul_apply, hext0 v, add_zero, hookU_eq_one_add_mul p (by omega)]
    congr 1; change v.1 + derivationExt p (hookE K A) (hookUTail K A p v.1) = v.1 + derivationExt p (hookE K A) (Qk v).1
    congr 2; simp only [Qk, hookUTail, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hpow_v j v).symm
  exact hook_nontop_abstract p k.1 hp_odd hk.1 hk.2 hp3 B ((extMap p (1 + hookE K A) - 1).restrict hD_inv) Qk
    (isUnipotent_restrict (isUnipotent_extMap (isUnipotent_prodMap hx hx) p) hx_inv) hcomm
    (Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _) hDk_eq (fun v ↦ Subtype.ext (hCv v)) hπ_lo hπ_hi

/-! ### 6. Top Casimir Summand (`ker(C²)`) & Embeddings -/

private noncomputable def hookEmbed0 (K A : Type*) [Field K] [AddCommGroup A] [Module K A] (p : ℕ) : (⋀[K]^p A) →ₗ[K] (⋀[K]^p (A × A)) :=
  exteriorPower.map p (LinearMap.inr K A A)
private noncomputable def hookEmbedP (K A : Type*) [Field K] [AddCommGroup A] [Module K A] (p : ℕ) : (⋀[K]^p A) →ₗ[K] (⋀[K]^p (A × A)) :=
  exteriorPower.map p (LinearMap.inl K A A)
private noncomputable def hookEmbedP1 (K A : Type*) [Field K] [AddCommGroup A] [Module K A] (p : ℕ) (hp1 : 1 ≤ p) :
    ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] (⋀[K]^p (A × A)) :=
  (hookSummand K A p ⟨p - 1, by omega⟩).comp
    (TensorProduct.congr (LinearEquiv.refl K (⋀[K]^(p - 1) A))
      ((exteriorPower.oneEquiv K A).symm.trans (extCastEquiv (by omega : 1 = p - (p - 1))))).toLinearMap

private lemma hookEmbed0_range (p : ℕ) : LinearMap.range (hookEmbed0 K A p) = hookW K A p ⟨0, Nat.zero_lt_succ p⟩ := by
  have hι : ∀ (u : Fin 0 → A) (w : Fin (p - 0) → A),
      hookSummand K A p ⟨0, Nat.zero_lt_succ p⟩ (exteriorPower.ιMulti K 0 u ⊗ₜ[K] exteriorPower.ιMulti K (p - 0) w) =
        hookEmbed0 K A p (exteriorPower.ιMulti K p w) := fun u w ↦ by
    rw [hookSummand_tmul_ιMulti, hookEmbed0, exteriorPower.map_apply_ιMulti]; congr 1; funext t
    simp [show Fin.cast (Nat.add_sub_of_le (Nat.zero_le p)).symm t = Fin.natAdd 0 t from Fin.ext (by simp)]
  refine le_antisymm ?_ (fun v hv ↦ hookW_map_le_of_ιMulti p ⟨0, Nat.zero_lt_succ p⟩ LinearMap.id _ (fun u w ↦ ⟨_, (hι u w).symm⟩) v hv)
  rintro _ ⟨ω, rfl⟩; have hm : ω ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K p (M := A))) := by rw [exteriorPower.ιMulti_span]; trivial
  exact Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ hw ▸ ⟨_, hι Fin.elim0 w⟩) (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2) (fun c _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) hm

private lemma hookEmbedP_range (p : ℕ) : LinearMap.range (hookEmbedP K A p) = hookW K A p ⟨p, Nat.lt_succ_self p⟩ := by
  have hι : ∀ (u : Fin p → A) (w : Fin (p - p) → A),
      hookSummand K A p ⟨p, Nat.lt_succ_self p⟩ (exteriorPower.ιMulti K p u ⊗ₜ[K] exteriorPower.ιMulti K (p - p) w) =
        hookEmbedP K A p (exteriorPower.ιMulti K p u) := fun u w ↦ by
    rw [hookSummand_tmul_ιMulti, hookEmbedP, exteriorPower.map_apply_ιMulti]; congr 1; funext t
    simp [show Fin.cast (Nat.add_sub_of_le (le_refl p)).symm t = Fin.castAdd (p - p) t from Fin.ext rfl]
  refine le_antisymm ?_ (fun v hv ↦ hookW_map_le_of_ιMulti p ⟨p, Nat.lt_succ_self p⟩ LinearMap.id _ (fun u w ↦ ⟨_, (hι u w).symm⟩) v hv)
  rintro _ ⟨ω, rfl⟩; have hm : ω ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K p (M := A))) := by rw [exteriorPower.ιMulti_span]; trivial
  exact Submodule.span_induction (fun _ ⟨u, hu⟩ ↦ hu ▸ ⟨_, hι u (fun j ↦ Fin.elim0 (j.cast (Nat.sub_self p)))⟩) (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2) (fun c _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) hm

private lemma hookEmbedP1_tmul_ιMulti (p : ℕ) (hp1 : 1 ≤ p) (u : Fin (p - 1) → A) (a : A) :
    hookEmbedP1 K A p hp1 (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a) =
      exteriorPower.ιMulti K p (Fin.append (LinearMap.inl K A A ∘ u) (LinearMap.inr K A A ∘ fun _ : Fin (p - (p - 1)) ↦ a) ∘
        Fin.cast (Nat.add_sub_of_le (by omega : p - 1 ≤ p)).symm) := by
  simp only [hookEmbedP1, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.trans_apply, exteriorPower.oneEquiv_symm_apply, extCastEquiv_ιMulti]
  exact hookSummand_tmul_ιMulti p ⟨p - 1, by omega⟩ u (fun _ ↦ a)

private lemma hookEmbedP1_equivariant (p : ℕ) (hp1 : 1 ≤ p) (x : Module.End K A) (z : (⋀[K]^(p - 1) A) ⊗[K] A) :
    extMap p (LinearMap.prodMap x x) (hookEmbedP1 K A p hp1 z) =
      hookEmbedP1 K A p hp1 (TensorProduct.map (extMap (p - 1) x) x z) := by
  rw [hookEmbedP1, LinearMap.comp_apply, hookSummand_naturality]
  congr 1; induction z using TensorProduct.inductionOn with
  | add _ _ h1 h2 => simp only [map_add, h1, h2]
  | tmul η a =>
    simp only [LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.map_tmul, LinearEquiv.trans_apply]
    congr 1; rw [← extCastEquiv_extMap]; congr 1
    rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply, extMap, exteriorPower.map_apply_ιMulti]; rfl

private lemma hookE_embedP1 (p : ℕ) (hp1 : 1 ≤ p) (z : (⋀[K]^(p - 1) A) ⊗[K] A) :
    derivationExt p (hookE K A) (hookEmbedP1 K A p hp1 z) = hookEmbedP K A p (hookMulRaw p hp1 z) := by
  refine LinearMap.congr_fun (TensorProduct.ext' fun η a ↦ ?_) z
  let L₁ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
    ((derivationExt p (hookE K A)).comp (hookEmbedP1 K A p hp1)).comp ((TensorProduct.mk K _ A).flip a)
  let L₂ : (⋀[K]^(p - 1) A) →ₗ[K] (⋀[K]^p (A × A)) :=
    ((hookEmbedP K A p).comp (hookMulRaw p hp1)).comp ((TensorProduct.mk K _ A).flip a)
  exact LinearMap.congr_fun (show L₁ = L₂ by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
    change derivationExt p (hookE K A) (hookEmbedP1 K A p hp1 (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a)) =
      hookEmbedP K A p (hookMulRaw p hp1 (exteriorPower.ιMulti K (p - 1) u ⊗ₜ[K] a))
    rw [hookEmbedP1_tmul_ιMulti, derivationExt_ιMulti, hookMulRaw_tmul_ιMulti, extCastEquiv_ιMulti, hookEmbedP, exteriorPower.map_apply_ιMulti]
    rw [Finset.sum_eq_single (⟨p - 1, by omega⟩ : Fin p) (fun t _ hne ↦ by
      have ht : t.1 < p - 1 := by have : t.1 ≠ p - 1 := fun h ↦ hne (Fin.ext h); have := t.2; omega
      exact (exteriorPower.ιMulti K p).map_coord_zero t (by
        simp only [Function.update_self, Function.comp_apply,
          show Fin.cast (Nat.add_sub_of_le (by omega : p - 1 ≤ p)).symm t = Fin.castAdd (p - (p - 1)) ⟨t.1, ht⟩ from Fin.ext rfl,
          Fin.append_left, hookE, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inl_apply, map_zero]))
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    congr 1; funext t; by_cases ht : t = ⟨p - 1, by omega⟩
    · subst ht; simp only [Function.update_self, Function.comp_apply,
        show Fin.cast (Nat.add_sub_of_le (by omega : p - 1 ≤ p)).symm ⟨p - 1, by omega⟩ = Fin.natAdd (p - 1) ⟨0, by omega⟩ from Fin.ext (by simp),
        show Fin.cast (Nat.sub_add_cancel hp1).symm ⟨p - 1, by omega⟩ = Fin.natAdd (p - 1) (0 : Fin 1) from Fin.ext (by simp),
        Fin.append_right, hookE, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inr_apply]
    · have hlt : t.1 < p - 1 := by have : t.1 ≠ p - 1 := fun h ↦ ht (Fin.ext h); have := t.2; omega
      simp only [Function.update_of_ne ht, Function.comp_apply,
        show Fin.cast (Nat.add_sub_of_le (by omega : p - 1 ≤ p)).symm t = Fin.castAdd (p - (p - 1)) ⟨t.1, hlt⟩ from Fin.ext rfl,
        show Fin.cast (Nat.sub_add_cancel hp1).symm t = Fin.castAdd 1 ⟨t.1, hlt⟩ from Fin.ext rfl, Fin.append_left]) η

private lemma hookF_embedP (p : ℕ) (hp_odd : Odd p) (hp1 : 1 ≤ p) (ω : ⋀[K]^p A) :
    derivationExt p (hookF K A) (hookEmbedP K A p ω) = hookEmbedP1 K A p hp1 (hookComulRaw p hp1 ω) := by
  let eEq := extCastEquiv (K := K) (M := A) (Nat.sub_add_cancel hp1)
  have heq : ((derivationExt p (hookF K A)).comp (hookEmbedP K A p)).comp eEq.toLinearMap =
      ((hookEmbedP1 K A p hp1).comp (hookComulRaw p hp1)).comp eEq.toLinearMap := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
    change derivationExt p (hookF K A) (hookEmbedP K A p (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w))) =
      hookEmbedP1 K A p hp1 (hookComulRaw p hp1 (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w)))
    rw [hookComulRaw_ofEq_ιMulti, map_sum, extCastEquiv_ιMulti, hookEmbedP, exteriorPower.map_apply_ιMulti, derivationExt_ιMulti]
    refine Finset.sum_bij (fun k _ ↦ Fin.cast (Nat.sub_add_cancel hp1).symm k) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h)) (fun k _ ↦ ⟨Fin.cast (Nat.sub_add_cancel hp1) k, Finset.mem_univ _, by simp⟩) fun k _ ↦ ?_
    let k' : Fin ((p - 1) + 1) := Fin.cast (Nat.sub_add_cancel hp1).symm k
    rw [map_smul, hookEmbedP1_tmul_ιMulti]
    have hkm : k.1 + (p - 1 - k.1) < p := by omega
    let σ : Equiv.Perm (Fin p) := finShiftCycle k.1 (p - 1 - k.1) hkm
    have hcomp : Function.update (LinearMap.inl K A A ∘ w ∘ Fin.cast (Nat.sub_add_cancel hp1).symm) k
          (hookF K A ((LinearMap.inl K A A ∘ w ∘ Fin.cast (Nat.sub_add_cancel hp1).symm) k)) ∘ σ =
        Fin.append (LinearMap.inl K A A ∘ w ∘ k'.succAbove) (LinearMap.inr K A A ∘ fun _ : Fin (p - (p - 1)) ↦ w k') ∘
          Fin.cast (Nat.add_sub_of_le (by omega : p - 1 ≤ p)).symm := funext fun t ↦ by
      have hσ := finShiftCycle_apply k.1 (p - 1 - k.1) hkm t; rw [show k.1 + (p - 1 - k.1) = p - 1 by omega] at hσ
      by_cases ht : t.1 < p - 1
      · have hc2 : Fin.cast (Nat.add_sub_of_le (by omega : p - 1 ≤ p)).symm t = Fin.castAdd (p - (p - 1)) ⟨t.1, ht⟩ := Fin.ext rfl
        by_cases h1 : t.1 < k.1
        · have hst : (σ t).1 = t.1 := by simpa [h1] using hσ
          simp only [Function.comp_apply, Function.update_of_ne (show σ t ≠ k from fun h ↦ by have := congrArg Fin.val h; omega),
            hc2, Fin.append_left, Fin.succAbove_of_castSucc_lt _ _ (show (⟨t.1, ht⟩ : Fin (p - 1)).castSucc < k' from h1)]
          congr 1; exact congrArg w (Fin.ext (by simpa using hst))
        · have hst : (σ t).1 = t.1 + 1 := by simpa [h1, ht] using hσ
          simp only [Function.comp_apply, Function.update_of_ne (show σ t ≠ k from fun h ↦ by have := congrArg Fin.val h; omega),
            hc2, Fin.append_left, Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_lt h1)]
          congr 1; exact congrArg w (Fin.ext (by simpa using hst))
      · have hst : σ t = k := Fin.ext (by simpa [show t.1 = p - 1 by have := t.2; omega, show ¬ p - 1 < k.1 by omega] using hσ)
        simp only [Function.comp_apply, hst, Function.update_self,
          show Fin.cast (Nat.add_sub_of_le (by omega : p - 1 ≤ p)).symm t = Fin.natAdd (p - 1) ⟨0, by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right, hookF, LinearMap.inl_apply]; rfl
    have hperm := (exteriorPower.ιMulti K p).map_perm _ σ; rw [hcomp] at hperm
    have hsign : ((-1 : K) ^ (p - 1 - k.1)) = (-1 : K) ^ k'.1 := by
      have hev : Even (p - 1) := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t, by omega⟩
      have hm1 : (-1 : K) ^ (p - 1 - k.1) * (-1 : K) ^ k.1 = 1 := by rw [← pow_add, Nat.sub_add_cancel (by omega : k.1 ≤ p - 1), hev.neg_one_pow]
      have hm2 : (-1 : K) ^ k.1 * (-1 : K) ^ k.1 = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : K) ^ (p - 1 - k.1) = ((-1 : K) ^ (p - 1 - k.1) * (-1 : K) ^ k.1) * (-1 : K) ^ k.1 := by rw [mul_assoc, hm2, mul_one]
        _ = (-1 : K) ^ k'.1 := by rw [hm1, one_mul]; rfl
    rw [show exteriorPower.ιMulti K p _ = (Equiv.Perm.sign σ) • _ by rw [← hperm, ← mul_smul, Int.units_mul_self, one_smul],
      Units.smul_def, finShiftCycle_sign, ← Int.cast_smul_eq_zsmul K]; simp [hsign]
  simpa [eEq.apply_symm_apply] using LinearMap.congr_fun heq (eEq.symm ω)

private lemma hookE_pow_embed0 (p : ℕ) (hp1 : 1 ≤ p) (ω : ⋀[K]^p A) :
    (derivationExt p (hookE K A) ^ (p - 1)) (hookEmbed0 K A p ω) =
      ((p - 1).factorial : K) • derivationExt p (hookF K A) (hookEmbedP K A p ω) := by
  classical
  refine LinearMap.congr_fun ?_ ω; apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    hookEmbed0, hookEmbedP, exteriorPower.map_apply_ιMulti,
    derivationExt_pow_of_sq_zero p (hook_sl2_base (K := K) (A := A)).2.2.2.1 (p - 1), derivationExt_ιMulti]
  congr 1; symm
  refine Finset.sum_bij (fun k _ ↦ Finset.univ.erase k)
    (fun k _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]⟩)
    (fun k₁ _ k₂ _ heq ↦ by by_contra hne; exact (Finset.notMem_erase k₁ Finset.univ) (heq ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₁⟩))
    (fun S hS ↦ by
      have hc : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]; omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
      refine ⟨k, Finset.mem_univ k, by ext t; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; rw [← Finset.mem_singleton, ← hk, Finset.mem_compl]; tauto⟩)
    (fun k _ ↦ congrArg _ <| funext fun t ↦ by by_cases htk : t = k <;> [subst htk; skip] <;> simp [htk, hookE, hookF])

private lemma hook_top_step_and_sdim {T0 Vp Vp1 : Type*} [AddCommGroup T0] [Module K T0] [FiniteDimensional K T0]
    [AddCommGroup Vp] [Module K Vp] [FiniteDimensional K Vp] [AddCommGroup Vp1] [Module K Vp1] [FiniteDimensional K Vp1]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp3 : 3 ≤ p) (B : HookWeightBlock K p T0)
    (xp : Module.End K Vp) (xp1 : Module.End K Vp1) (hx0_unip : IsUnipotent B.x) (hC0_sq : ∀ v : T0, B.C (B.C v) = 0)
    (eW0 : Vp ≃ₗ[K] LinearMap.range (B.π ⟨0, Nat.zero_lt_succ p⟩))
    (eWp : Vp ≃ₗ[K] LinearMap.range (B.π ⟨p, Nat.lt_succ_self p⟩))
    (eWp1 : Vp1 ≃ₗ[K] LinearMap.range (B.π ⟨p - 1, by omega⟩))
    (heW0_x : ∀ ω, (eW0 (xp ω)).1 = B.x (eW0 ω).1) (heWp_x : ∀ ω, (eWp (xp ω)).1 = B.x (eWp ω).1)
    (heWp1_x : ∀ z, (eWp1 (xp1 z)).1 = B.x (eWp1 z).1) :
    (∃ eq1p : LinearMap.range (B.π ⟨p - 1 - (p - 2), by omega⟩) ≃ₗ[K] LinearMap.range (B.π ⟨p - 1, by omega⟩),
      ∀ v, (eq1p v).1 = (B.e ^ (p - 2)) v.1) ∧
    finrank K T0 = 2 * finrank K Vp + (p - 1) * finrank K Vp1 ∧
    sdim p B.x = 2 * sdim p xp + ((p - 1 : ℕ) : ZMod p) * sdim p xp1 := by
  let T0_i (i : Fin (p + 1)) := LinearMap.range (B.π i)
  have hx_i : ∀ i, ∀ v ∈ T0_i i, B.x v ∈ T0_i i := by rintro i _ ⟨v, rfl⟩; exact ⟨B.x v, LinearMap.congr_fun (B.hxπ i).eq.symm v⟩
  let x0_i (i : Fin (p + 1)) := B.x.restrict (hx_i i)
  let eW : (∀ i : Fin (p + 1), T0_i i) ≃ₗ[K] T0 := LinearEquiv.ofLinearMap
    { toFun := fun v ↦ ∑ i, (v i).1, map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib], map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
    { toFun := fun w i ↦ ⟨B.π i w, ⟨w, rfl⟩⟩, map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_add _ _ _), map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_smul _ _ _) }
    (LinearMap.ext B.hπ_sum)
    (LinearMap.ext fun v ↦ funext fun i ↦ Subtype.ext <| by
      change B.π i (∑ j, (v j).1) = (v i).1; rw [map_sum, Finset.sum_eq_single i (fun j _ hji ↦ by rcases (v j).2 with ⟨u, hu⟩; rw [← hu, B.hπ_orth i j (Ne.symm hji) u]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      rcases (v i).2 with ⟨u, hu⟩; rw [← hu, B.hπ_idem i u])
  have hstep : ∀ (i : Fin (p + 1)), 1 ≤ i.1 → i.1 ≤ p - 2 →
      ∃ eqv : T0_i i ≃ₗ[K] T0_i ⟨i.1 + 1, by omega⟩, (∀ v, (eqv v).1 = B.e v.1) ∧ (∀ v, eqv (x0_i i v) = x0_i _ (eqv v)) := fun i hi1 hi2 ↦ by
    let μ : K := ((4 * i.1 * (i.1 + 1) : ℕ) : K)
    have hμ_ne : μ ≠ 0 := by
      simp only [μ, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_ne_zero (mul_ne_zero (four_ne_zero_of_odd_prime p hp_odd) (natCast_ne_zero_of_lt_prime p (by omega) (by omega)))
        (natCast_ne_zero_of_lt_prime p (by omega) (by omega))
    let g : Module.End K T0 := (-4 * μ⁻¹) • B.f - (4 * μ⁻¹ ^ 2) • (B.C * B.f)
    have hμ2 : μ⁻¹ ^ 2 * μ = μ⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hμ_ne, mul_one]
    have hinv_m : ∀ w : T0_i ⟨i.1 + 1, by omega⟩, g w.1 ∈ T0_i i := fun w ↦ by
      have hf := B.hf_maps ⟨i.1 + 1, by omega⟩ (by dsimp; omega) w.1 w.2
      rw [show (⟨i.1 + 1 - 1, _⟩ : Fin (p + 1)) = i from Fin.ext (by simp)] at hf
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ (B.hC_maps i _ hf))
    refine ⟨LinearEquiv.ofLinearMap
      { toFun := fun v ↦ ⟨B.e v.1, B.he_maps i (by omega) v.1 v.2⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      { toFun := fun w ↦ ⟨g w.1, hinv_m w⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      (LinearMap.ext fun w ↦ Subtype.ext <| by
        change B.e (g w.1) = w.1
        have h1 : B.e (g w.1) = (-μ⁻¹) • ((4 : K) • B.e (B.f w.1)) - (μ⁻¹ ^ 2) • B.C ((4 : K) • B.e (B.f w.1)) := by
          simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sub, map_smul,
            ← Module.End.mul_apply B.e B.C, ← B.hCe.eq, Module.End.mul_apply B.C B.e, smul_smul]; congr 1 <;> congr 1 <;> ring
        have h4 := B.h4ef ⟨i.1 + 1, by omega⟩ (by dsimp; omega) w.1 w.2; simp only [Nat.add_sub_cancel] at h4
        rw [h1, h4, show ((4 * i.1 * (i.1 + 1) : ℕ) : K) = μ from rfl, map_sub, map_smul, hC0_sq w.1, zero_sub,
          smul_sub, smul_neg, smul_smul, smul_smul, neg_mul, inv_mul_cancel₀ hμ_ne, hμ2]; simp [neg_smul, sub_eq_add_neg])
      (LinearMap.ext fun v ↦ Subtype.ext <| by
        change g (B.e v.1) = v.1
        have h1 : g (B.e v.1) = (-μ⁻¹) • ((4 : K) • B.f (B.e v.1)) - (μ⁻¹ ^ 2) • B.C ((4 : K) • B.f (B.e v.1)) := by
          simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
        rw [h1, B.h4fe i v.1 v.2, show ((4 * i.1 * (i.1 + 1) : ℕ) : K) = μ from rfl, map_sub, map_smul, hC0_sq v.1, zero_sub,
          smul_sub, smul_neg, smul_smul, smul_smul, neg_mul, inv_mul_cancel₀ hμ_ne, hμ2]; simp [neg_smul, sub_eq_add_neg]),
      fun _ ↦ rfl, fun v ↦ Subtype.ext (LinearMap.congr_fun B.hxe.eq.symm v.1)⟩
  have hmid : ∀ d ≤ p - 2, ∃ eqv : T0_i ⟨p - 1 - d, by omega⟩ ≃ₗ[K] T0_i ⟨p - 1, by omega⟩,
      (∀ v, (eqv v).1 = (B.e ^ d) v.1) ∧ (∀ v, eqv (x0_i _ v) = x0_i _ (eqv v)) := fun d ↦ by
    induction d with
    | zero => intro _; exact ⟨LinearEquiv.refl K _, fun _ ↦ rfl, fun _ ↦ rfl⟩
    | succ d ih =>
      intro hd; obtain ⟨eq1, h1e, h1x⟩ := hstep ⟨p - 1 - (d + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
      obtain ⟨eq2, h2e, h2x⟩ := ih (by omega)
      let eqC := LinearEquiv.ofEq _ _ (congrArg T0_i (show (⟨p - 1 - (d + 1) + 1, by omega⟩ : Fin (p + 1)) = ⟨p - 1 - d, by omega⟩ from Fin.ext (by dsimp; omega)))
      exact ⟨(eq1.trans eqC).trans eq2, fun v ↦ by simp only [LinearEquiv.trans_apply, h2e, show (eqC (eq1 v)).1 = B.e v.1 from h1e v, ← Module.End.mul_apply, ← pow_succ],
        fun v ↦ by simp only [LinearEquiv.trans_apply, h1x, show eqC (x0_i _ (eq1 v)) = x0_i _ (eqC (eq1 v)) from Subtype.ext rfl, h2x]⟩
  let midS := Finset.univ.filter fun i : Fin (p + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ p - 1
  have hsplit : (Finset.univ : Finset (Fin (p + 1))) = insert ⟨0, Nat.zero_lt_succ p⟩ (insert ⟨p, Nat.lt_succ_self p⟩ midS) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, midS, true_and, true_iff]
    by_cases h0 : i.1 = 0 <;> [exact Or.inl (Fin.ext h0); by_cases hp' : i.1 = p <;> [exact Or.inr (Or.inl (Fin.ext hp')); exact Or.inr (Or.inr ⟨by omega, by have := i.2; omega⟩)]]
  have hnp : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ∉ midS := by simp [midS]; omega
  have hn0 : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) ∉ insert ⟨p, Nat.lt_succ_self p⟩ midS := by simp [midS, Fin.ext_iff]; omega
  have hcard : midS.card = p - 1 := by
    have := congrArg Finset.card hsplit; rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hnp] at this; omega
  obtain ⟨eq1p, heq1p, _⟩ := hmid (p - 2) le_rfl
  refine ⟨⟨eq1p, heq1p⟩, ?_, ?_⟩
  · rw [← eW.finrank_eq, Module.finrank_pi_fintype, hsplit, Finset.sum_insert hn0, Finset.sum_insert hnp, ← eW0.finrank_eq, ← eWp.finrank_eq,
      Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨eqv, _, _⟩ := hmid (p - 1 - i.1) (by have := (Finset.mem_filter.mp hi).2; omega)
        rw [← (LinearEquiv.ofEq _ _ (congrArg T0_i (show (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin (p + 1)) = i from Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)))).finrank_eq, eqv.finrank_eq, ← eWp1.finrank_eq],
      Finset.sum_const, hcard, smul_eq_mul]; ring
  · rw [← sdim_conj p _ _ eW (fun v ↦ by change ∑ i, B.x (v i).1 = B.x (∑ i, (v i).1); rw [map_sum]),
      sdim_piMap p x0_i (fun i ↦ isUnipotent_restrict hx0_unip (hx_i i)), hsplit, Finset.sum_insert hn0, Finset.sum_insert hnp,
      ← sdim_conj p _ _ eW0 (fun ω ↦ Subtype.ext (heW0_x ω)), ← sdim_conj p _ _ eWp (fun ω ↦ Subtype.ext (heWp_x ω)),
      Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨eqv, _, hx⟩ := hmid (p - 1 - i.1) (by have := (Finset.mem_filter.mp hi).2; omega)
        let eqC := LinearEquiv.ofEq _ _ (congrArg T0_i (show (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin (p + 1)) = i from Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)))
        rw [← sdim_conj p _ (x0_i i) eqC (fun _ ↦ Subtype.ext rfl), sdim_conj p _ _ eqv hx, ← sdim_conj p _ _ eWp1 (fun z ↦ Subtype.ext (heWp1_x z))],
      Finset.sum_const, hcard, nsmul_eq_mul]; ring

private lemma hook_top_squeeze {T0 H : Type*} [AddCommGroup T0] [Module K T0] [FiniteDimensional K T0]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp3 : 3 ≤ p)
    {D0 x0 : Module.End K T0} {xH : Module.End K H} (hc0 : Commute D0 x0) (hDp : D0 ^ p = 0)
    (dim_p dim_p1 : ℕ) (hdim_T0 : finrank K T0 = 2 * dim_p + (p - 1) * dim_p1) (hdim_H : finrank K H + 2 * dim_p = dim_p1)
    (hdim_bl_p : finrank K (BottomLayer D0 p) = 2 * dim_p) (Ψ : H →ₗ[K] BottomLayer D0 (p - 1))
    (hΨ_inj : Function.Injective Ψ) (hΨ_eq : ∀ z, Ψ (xH z) = bottomLayerMap D0 x0 hc0 (p - 1) (Ψ z)) :
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D0 x0 hc0 (p - 1)) c) ∧ sdimSP p D0 x0 hc0 = sdim p xH := by
  have hsum : finrank K T0 = ∑ c ∈ Finset.Icc 1 p, finrank K (BottomLayer D0 c) * c := by
    rw [finrank_eq_sum_blockCount_of_pow_eq_zero (f := D0 + 1) (by rwa [add_sub_cancel_right])]
    exact Finset.sum_congr rfl fun c hc ↦ by have hbl := finrank_bottomLayer_eq_blockCount (D0 + 1) (Finset.mem_Icc.mp hc).1; rw [add_sub_cancel_right] at hbl; rw [hbl]
  have hI1 : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hI2 : Finset.Icc 1 (p - 1) = insert (p - 1) (Finset.Icc 1 (p - 2)) := by ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI1, Finset.sum_insert (by simp; omega), hI2, Finset.sum_insert (by simp; omega), hdim_bl_p, hdim_T0] at hsum
  have hle : finrank K H ≤ finrank K (BottomLayer D0 (p - 1)) := LinearMap.finrank_le_finrank_of_injective hΨ_inj
  have hmul : 2 * dim_p * p = 2 * dim_p + 2 * dim_p * (p - 1) := by conv_lhs => rw [show p = 1 + (p - 1) by omega]; rw [mul_add, mul_one]
  have htgt : 2 * dim_p + (p - 1) * dim_p1 = 2 * dim_p * p + finrank K H * (p - 1) := by rw [hmul, ← hdim_H, mul_add]; ring
  have hge : finrank K H * (p - 1) ≤ finrank K (BottomLayer D0 (p - 1)) * (p - 1) := Nat.mul_le_mul_right (p - 1) hle
  have hbl_eq : finrank K (BottomLayer D0 (p - 1)) = finrank K H := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) (by omega)
  have hrest0 : ∑ c ∈ Finset.Icc 1 (p - 2), finrank K (BottomLayer D0 c) * c = 0 := by omega
  let eΨ : H ≃ₗ[K] BottomLayer D0 (p - 1) := LinearEquiv.ofBijective Ψ ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hbl_eq.symm).mp hΨ_inj⟩
  refine ⟨fun c ↦ blockCount_conj xH _ eΨ hΨ_eq c, ?_⟩
  rw [sdimSP, hI2, Finset.sum_insert (by simp; omega), Finset.sum_eq_zero fun c hc ↦ by
    have h0 := (Nat.mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hrest0) c hc)).resolve_right (by have := (Finset.mem_Icc.mp hc).1; omega)
    haveI : Subsingleton (BottomLayer D0 c) := finrank_zero_iff.mp h0; rw [sdim, Module.finrank_zero_of_subsingleton]; simp,
    add_zero, Nat.sub_add_cancel (by omega : 1 ≤ p), hp_odd.neg_one_pow, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one,
    ← sdim_conj p xH _ eΨ hΨ_eq]; ring

private lemma hook_top_abstract_all {T0 Vp Vp1 : Type*} [AddCommGroup T0] [Module K T0] [FiniteDimensional K T0]
    [AddCommGroup Vp] [Module K Vp] [FiniteDimensional K Vp] [AddCommGroup Vp1] [Module K Vp1] [FiniteDimensional K Vp1]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hp1 : 1 ≤ p) (hp3 : 3 ≤ p)
    (B : HookWeightBlock K p T0) (D0 : Module.End K T0) (xp : Module.End K Vp) (xp1 : Module.End K Vp1)
    (hx0_unip : IsUnipotent B.x) (hcomm : Commute D0 B.x) (hC0_sq : ∀ v : T0, B.C (B.C v) = 0)
    (μ : Vp1 →ₗ[K] Vp) (hμ_surj : Function.Surjective μ) (Δ : Vp →ₗ[K] Vp1) (hΔ_inj : Function.Injective Δ) (hμΔ : μ.comp Δ = 0)
    (hker_inv : ∀ z ∈ LinearMap.ker μ, xp1 z ∈ LinearMap.ker μ)
    (hsub_inv : ∀ z ∈ (LinearMap.range Δ).comap (LinearMap.ker μ).subtype, (xp1.restrict hker_inv) z ∈ (LinearMap.range Δ).comap (LinearMap.ker μ).subtype)
    (emb0 embP : Vp →ₗ[K] T0) (embP1 : Vp1 →ₗ[K] T0) (hemb0_inj : Function.Injective emb0) (hembP_inj : Function.Injective embP) (hembP1_inj : Function.Injective embP1)
    (hemb0_r : LinearMap.range emb0 = LinearMap.range (B.π ⟨0, Nat.zero_lt_succ p⟩))
    (hembP_r : LinearMap.range embP = LinearMap.range (B.π ⟨p, Nat.lt_succ_self p⟩))
    (hembP1_r : LinearMap.range embP1 = LinearMap.range (B.π ⟨p - 1, by omega⟩))
    (hemb0_x : ∀ ω, emb0 (xp ω) = B.x (emb0 ω)) (hembP_x : ∀ ω, embP (xp ω) = B.x (embP ω)) (hembP1_x : ∀ z, embP1 (xp1 z) = B.x (embP1 z))
    (hD0_p : D0 ^ p = 0) (hD0_p1 : D0 ^ (p - 1) = B.e ^ (p - 1))
    (he0_p1_emb0 : ∀ ω, (B.e ^ (p - 1)) (emb0 ω) = ((p - 1).factorial : K) • embP1 (Δ ω)) (he0_embP1 : ∀ z, B.e (embP1 z) = embP (μ z))
    (hD0_ker_of_e0 : ∀ z, B.e (embP1 z) = 0 → D0 (embP1 z) = 0)
    (hD0_p2_on_1 : ∀ v ∈ LinearMap.range (B.π ⟨p - 1 - (p - 2), by omega⟩), B.e ((B.e ^ (p - 2)) v) = 0 → (D0 ^ (p - 2)) v = (B.e ^ (p - 2)) v) :
    let xH := Submodule.mapQ _ _ (xp1.restrict hker_inv) hsub_inv
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D0 B.x hcomm (p - 1)) c) ∧
    sdimSP p D0 B.x hcomm = sdim p xH ∧ sdim p B.x = 2 * sdim p xp + ((p - 1 : ℕ) : ZMod p) * sdim p xp1 := by
  intro xH
  let eW0 := rangeEquivOfInj emb0 hemb0_inj _ hemb0_r
  let eWp := rangeEquivOfInj embP hembP_inj _ hembP_r
  let eWp1 := rangeEquivOfInj embP1 hembP1_inj _ hembP1_r
  obtain ⟨⟨eq1p, heq1p⟩, hdim_T0, hsdim_x0⟩ := hook_top_step_and_sdim p hp_odd hp3 B xp xp1 hx0_unip hC0_sq eW0 eWp eWp1 hemb0_x hembP_x hembP1_x
  let imΔ : Submodule K T0 := (LinearMap.range Δ).map embP1
  have himΔ_le : imΔ ≤ LinearMap.range (B.π ⟨p - 1, by omega⟩) := by rintro _ ⟨z, _, rfl⟩; rw [← hembP1_r]; exact ⟨z, rfl⟩
  have hrange : LinearMap.range (D0 ^ (p - 1)) = imΔ ⊔ LinearMap.range (B.π ⟨p, Nat.lt_succ_self p⟩) := by
    have hfact_ne : ((p - 1).factorial : K) ≠ 0 := natCast_factorial_ne_zero p (by omega)
    have he_shift : ∀ (i : Fin (p + 1)) (t : ℕ) (ht : i.1 + t ≤ p) {v}, v ∈ LinearMap.range (B.π i) → (B.e ^ t) v ∈ LinearMap.range (B.π ⟨i.1 + t, by omega⟩) := fun i t ↦ by
      induction t with | zero => intro _ _ hv; exact hv | succ t ih =>
        intro ht v hv; rw [pow_succ', Module.End.mul_apply]
        have h1 := B.he_maps ⟨i.1 + t, by omega⟩ (by dsimp; omega) _ (ih (by omega) hv)
        rwa [show (⟨i.1 + t + 1, _⟩ : Fin (p + 1)) = ⟨i.1 + (t + 1), by omega⟩ from Fin.ext (by dsimp; omega)] at h1
    rw [hD0_p1]; apply le_antisymm
    · rintro _ ⟨v, rfl⟩; rw [← B.hπ_sum v, map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi0 : i.1 = 0
      · have hidx : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext hi0; subst hidx
        obtain ⟨ω, hω⟩ := eW0.surjective ⟨B.π _ v, ⟨v, rfl⟩⟩
        rw [show B.π ⟨0, Nat.zero_lt_succ p⟩ v = emb0 ω from (congrArg Subtype.val hω).symm, he0_p1_emb0 ω]
        exact Submodule.mem_sup_left ⟨((p - 1).factorial : K) • Δ ω, Submodule.smul_mem _ _ ⟨ω, rfl⟩, map_smul embP1 _ _⟩
      · by_cases hi1 : i.1 = 1
        · have hidx : i = ⟨p - 1 - (p - 2), by omega⟩ := Fin.ext (by dsimp; omega); rw [hidx]
          let w1 : LinearMap.range (B.π ⟨p - 1 - (p - 2), by omega⟩) := ⟨B.π _ v, ⟨v, rfl⟩⟩
          rw [show (B.e ^ (p - 1)) w1.1 = B.e (eq1p w1).1 by rw [show p - 1 = (p - 2) + 1 by omega, pow_succ', Module.End.mul_apply, heq1p]]
          have h1 := B.he_maps ⟨p - 1, by omega⟩ (by dsimp; omega) _ (eq1p w1).2
          rw [show (⟨p - 1 + 1, _⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ from Fin.ext (by dsimp; omega)] at h1
          exact Submodule.mem_sup_right h1
        · have htop : (B.e ^ (p - i.1)) (B.π i v) ∈ LinearMap.range (B.π ⟨p, Nat.lt_succ_self p⟩) := by
            have h1 := he_shift i (p - i.1) (by have := i.2; omega) ⟨v, rfl⟩
            rwa [show (⟨i.1 + (p - i.1), _⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ from Fin.ext (by have := i.2; dsimp; omega)] at h1
          rw [show p - 1 = (p - 1 - (p - i.1 + 1)) + (p - i.1 + 1) by have := i.2; omega, pow_add, Module.End.mul_apply,
            pow_succ', Module.End.mul_apply, B.he_last _ htop, map_zero]; exact zero_mem _
    · refine sup_le (by rintro _ ⟨_, ⟨ω, rfl⟩, rfl⟩; exact ⟨(((p - 1).factorial : K)⁻¹) • emb0 ω, by rw [map_smul, he0_p1_emb0, smul_smul, inv_mul_cancel₀ hfact_ne, one_smul]⟩) ?_
      intro v hv; obtain ⟨ω, hω⟩ := eWp.surjective ⟨v, hv⟩; obtain ⟨z, hz⟩ := hμ_surj ω
      let w1 := eq1p.symm (eWp1 z); refine ⟨w1.1, ?_⟩
      rw [show p - 1 = (p - 2) + 1 by omega, pow_succ', Module.End.mul_apply, ← heq1p w1, eq1p.apply_symm_apply]
      change B.e (embP1 z) = v; rw [he0_embP1, hz]; exact congrArg Subtype.val hω
  have hdisj : Disjoint imΔ (LinearMap.range (B.π ⟨p, Nat.lt_succ_self p⟩)) := Submodule.disjoint_def.mpr fun v hv1 hv2 ↦ by
    rcases himΔ_le hv1 with ⟨u₁, hu₁⟩; rcases hv2 with ⟨u₂, hu₂⟩
    have h1 : B.π ⟨p - 1, by omega⟩ v = v := by rw [← hu₁, B.hπ_idem]
    have h2 : B.π ⟨p - 1, by omega⟩ v = 0 := by rw [← hu₂]; exact B.hπ_orth _ _ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) u₂
    exact h1.symm.trans h2
  have hdim_bl_p : finrank K (BottomLayer D0 p) = 2 * finrank K Vp := by
    have hnum : layerNum D0 p = imΔ ⊔ LinearMap.range (B.π ⟨p, Nat.lt_succ_self p⟩) := by
      rw [layerNum, hrange, inf_eq_right, ← hrange]; rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hp1, hD0_p]; rfl
    have hden : layerDen D0 p = ⊥ := by
      ext ⟨v, _⟩; simp only [layerDen, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_inf, hD0_p, LinearMap.range_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨zero_mem _, rfl⟩⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq imΔ (LinearMap.range (B.π ⟨p, Nat.lt_succ_self p⟩))
    rw [hdisj.eq_bot, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective embP1 hembP1_inj _).finrank_eq,
      (LinearEquiv.ofInjective Δ hΔ_inj).finrank_eq.symm, eWp.finrank_eq.symm] at hsup
    rw [(Submodule.quotEquivOfEqBot _ hden).finrank_eq, hnum, hsup]; ring
  have hmem_num : ∀ z ∈ LinearMap.ker μ, embP1 z ∈ layerNum D0 (p - 1) := fun z hz ↦ by
    have he0 : B.e (embP1 z) = 0 := by rw [he0_embP1, LinearMap.mem_ker.mp hz, map_zero]
    let w1 := eq1p.symm (eWp1 z)
    have hstep : (B.e ^ (p - 2)) w1.1 = embP1 z := by rw [← heq1p w1, eq1p.apply_symm_apply]; rfl
    exact Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr (hD0_ker_of_e0 z he0), by simpa [Nat.sub_sub] using (⟨w1.1, (hD0_p2_on_1 w1.1 w1.2 (hstep.symm ▸ he0)).trans hstep⟩ : embP1 z ∈ LinearMap.range (D0 ^ (p - 2)))⟩
  let Ψ0 : LinearMap.ker μ →ₗ[K] BottomLayer D0 (p - 1) := (layerDen D0 (p - 1)).mkQ.comp
    { toFun := fun z ↦ ⟨embP1 z.1, hmem_num z.1 z.2⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let Ψ := Submodule.liftQ _ Ψ0 (by
    rintro ⟨z, hz⟩ ⟨ω, hω⟩; rw [LinearMap.mem_ker, show Ψ0 ⟨z, hz⟩ = Submodule.Quotient.mk ⟨embP1 z, hmem_num z hz⟩ from rfl, Submodule.Quotient.mk_eq_zero]
    exact ⟨(hmem_num z hz).1, hrange.symm ▸ Submodule.mem_sup_left ⟨z, ⟨ω, hω⟩, rfl⟩⟩)
  have hΨ_inj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).mpr fun q hq ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, hz⟩, rfl⟩; rw [Submodule.Quotient.mk_eq_zero]
    have hmem : embP1 z ∈ LinearMap.range (D0 ^ (p - 1)) := ((Submodule.Quotient.mk_eq_zero _).mp (hq : Submodule.Quotient.mk ⟨embP1 z, hmem_num z hz⟩ = 0)).2
    rw [hrange, Submodule.mem_sup] at hmem; rcases hmem with ⟨u₁, hu₁, u₂, ⟨v₂, hv₂⟩, hsum⟩
    have hp2 : B.π ⟨p - 1, by omega⟩ u₂ = 0 := by rw [← hv₂]; exact B.hπ_orth _ _ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) v₂
    have hproj : B.π ⟨p - 1, by omega⟩ (embP1 z) = B.π ⟨p - 1, by omega⟩ u₁ := by rw [← hsum, map_add, hp2, add_zero]
    rcases (eWp1 z).2 with ⟨v₁, hv₁⟩; rcases himΔ_le hu₁ with ⟨w₁, hw₁⟩
    rw [show B.π ⟨p - 1, by omega⟩ (embP1 z) = embP1 z by change B.π _ (eWp1 z).1 = (eWp1 z).1; rw [← hv₁, B.hπ_idem],
      show B.π ⟨p - 1, by omega⟩ u₁ = u₁ by rw [← hw₁, B.hπ_idem]] at hproj
    rcases hu₁ with ⟨z', hz', hz'eq⟩; rw [hembP1_inj (hproj.trans hz'eq.symm)]; exact hz'
  have hdim_H : finrank K (LinearMap.ker μ ⧸ (LinearMap.range Δ).comap (LinearMap.ker μ).subtype) + 2 * finrank K Vp = finrank K Vp1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker μ; rw [LinearMap.range_eq_top.mpr hμ_surj, finrank_top] at hrn
    have hq := Submodule.finrank_quotient_add_finrank ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype)
    have hmap : Submodule.map (LinearMap.ker μ).subtype ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype) = LinearMap.range Δ := by
      ext z; simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_comap]
      exact ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ hw, fun hw ↦ ⟨⟨z, by rcases hw with ⟨ω, rfl⟩; exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hμΔ ω)⟩, hw, rfl⟩⟩
    have hc : finrank K ((LinearMap.range Δ).comap (LinearMap.ker μ).subtype) = finrank K Vp := by
      rw [(Submodule.equivMapOfInjective (LinearMap.ker μ).subtype Subtype.val_injective _).finrank_eq, hmap, (LinearEquiv.ofInjective Δ hΔ_inj).finrank_eq.symm]
    omega
  obtain ⟨hbc, hsp⟩ := hook_top_squeeze p hp_odd hp3 hcomm hD0_p (finrank K Vp) (finrank K Vp1) hdim_T0 hdim_H hdim_bl_p Ψ hΨ_inj
    fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨z, _⟩, rfl⟩; exact congrArg _ (Subtype.ext (hembP1_x z))
  exact ⟨hbc, hsp, hsdim_x0⟩

private lemma hook_top_summand [FiniteDimensional K A] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K A} (hx : IsUnipotent x)
    (hx_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)),
      extMap p (LinearMap.prodMap x x) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)))
    (hD_inv : ∀ v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)),
      (extMap p (1 + hookE K A) - 1) v ∈ LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none)))
    (hcomm : Commute ((extMap p (1 + hookE K A) - 1).restrict hD_inv) ((extMap p (LinearMap.prodMap x x)).restrict hx_inv))
    (hp1 : 1 ≤ p)
    (hker_inv : ∀ z ∈ LinearMap.ker (hookMulRaw (K := K) (A := A) p hp1), TensorProduct.map (extMap (p - 1) x) x z ∈ LinearMap.ker (hookMulRaw (K := K) (A := A) p hp1))
    (hsub_inv : ∀ z ∈ (LinearMap.range (hookComulRaw (K := K) (A := A) p hp1)).comap (LinearMap.ker (hookMulRaw (K := K) (A := A) p hp1)).subtype,
      ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) z ∈ (LinearMap.range (hookComulRaw (K := K) (A := A) p hp1)).comap (LinearMap.ker (hookMulRaw (K := K) (A := A) p hp1)).subtype) :
    let xH := Submodule.mapQ _ _ ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) hsub_inv
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap ((extMap p (1 + hookE K A) - 1).restrict hD_inv) ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm (p - 1)) c) ∧
    sdimSP p ((extMap p (1 + hookE K A) - 1).restrict hD_inv) ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) hcomm = sdim p xH ∧
    sdim p ((extMap p (LinearMap.prodMap x x)).restrict hx_inv) = 2 * sdim p (extMap p x) - sdim p x * sdim p (extMap (p - 1) x) := by
  intro xH
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  let T0 := LinearMap.ker (Polynomial.aeval (hookCasimir K A p) (hookCasPoly K p none))
  have hC2 : ∀ v : T0, hookCasimir K A p (hookCasimir K A p v.1) = 0 := fun v ↦ by
    simpa [hookCasPoly, sq, Module.End.mul_apply] using LinearMap.mem_ker.mp v.2
  have hmem_T0 : ∀ {T : Module.End K (⋀[K]^p (A × A))}, Commute (hookCasimir K A p) T → ∀ v ∈ T0, T v ∈ T0 := fun hC v hv ↦ by
    rw [LinearMap.mem_ker]; simp only [hookCasPoly, map_pow, Polynomial.aeval_X, sq, Module.End.mul_apply]
    rw [← Module.End.mul_apply (hookCasimir K A p), hC.eq, Module.End.mul_apply, ← Module.End.mul_apply (hookCasimir K A p), hC.eq, Module.End.mul_apply, hC2 ⟨v, hv⟩, map_zero]
  obtain ⟨_, _, _, _, hCe, hCf, _⟩ := hook_sl2_ext (K := K) (A := A) p
  let B := mkHookWeightBlock p T0 (hmem_T0 hCe) (hmem_T0 hCf) (hmem_T0 rfl) hx_inv
    (fun i ↦ hmem_T0 (hookProj_commute_of_preserves_W p (hookCasimir_preserves_W p) i))
  have hW_mem_T0 : ∀ {m} (hm : m ≤ 1), (∀ v ∈ hookW K A p ⟨m, by omega⟩, v ∈ T0) ∧ (∀ v ∈ hookW K A p ⟨p - m, by omega⟩, v ∈ T0) := fun {m} hm ↦ by
    have hQm : hookQ K m = hookCasPoly K p none := by
      have hemp : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hookQ, hookCasPoly, hemp]
    have h := hookQ_annihilates_W (K := K) (A := A) p hp_odd m (by omega)
    exact ⟨fun v hv ↦ by rw [LinearMap.mem_ker, ← hQm]; exact h.1 v hv, fun v hv ↦ by rw [LinearMap.mem_ker, ← hQm]; exact h.2 v hv⟩
  let emb0 : (⋀[K]^p A) →ₗ[K] T0 := (hookEmbed0 K A p).codRestrict T0 fun ω ↦ (hW_mem_T0 (m := 0) (by omega)).1 _ (hookEmbed0_range p ▸ ⟨ω, rfl⟩)
  let embP : (⋀[K]^p A) →ₗ[K] T0 := (hookEmbedP K A p).codRestrict T0 fun ω ↦ (hW_mem_T0 (m := 0) (by omega)).2 _ (by simpa [← hookEmbedP_range p] using (⟨ω, rfl⟩ : hookEmbedP K A p ω ∈ LinearMap.range (hookEmbedP K A p)))
  have hEmbP1_range : LinearMap.range (hookEmbedP1 K A p hp1) = hookW K A p ⟨p - 1, by omega⟩ := by
    rw [hookEmbedP1, hookW, LinearMap.range_comp, LinearMap.range_eq_top.mpr (TensorProduct.congr _ _).surjective, Submodule.map_top]
  let embP1 : ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] T0 := (hookEmbedP1 K A p hp1).codRestrict T0 fun z ↦ (hW_mem_T0 (m := 1) le_rfl).2 _ (hEmbP1_range ▸ ⟨z, rfl⟩)
  let D0 := (extMap p (1 + hookE K A) - 1).restrict hD_inv
  have hpow_val : ∀ {f : Module.End K (⋀[K]^p (A × A))} (hf : ∀ v ∈ T0, f v ∈ T0) (k : ℕ) (v : T0), ((f.restrict hf ^ k) v).1 = (f ^ k) v.1 := fun hf k ↦ by
    induction k with | zero => intro _; rfl | succ k ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; exact congrArg f (ih v)
  obtain ⟨hDP_p1, hDP_p, hDP_ext0, hU_e0⟩ := hookDP_pow_facts (K := K) (A := A) p hp3
  have hUe : Commute (hookU K A p) (derivationExt p (hookE K A)) := Commute.sum_left _ _ _ fun j _ ↦ (Commute.pow_left rfl j).smul_left _
  have hmem_i : ∀ (i : Fin (p + 1)) (v : T0), v ∈ LinearMap.range (B.π i) ↔ v.1 ∈ hookW K A p i := fun i v ↦
    ⟨fun ⟨w, hw⟩ ↦ hw ▸ hookProj_mem_W p i w.1, fun hv ↦ ⟨v, Subtype.ext (hookProj_eq_self_of_mem_W p i hv)⟩⟩
  have hEmb0_inj : Function.Injective (hookEmbed0 K A p) := Function.LeftInverse.injective (g := exteriorPower.map p (LinearMap.snd K A A)) fun ω ↦ by
    change (exteriorPower.map p _ ∘ₗ exteriorPower.map p _) ω = ω; rw [← exteriorPower.map_comp]; exact LinearMap.congr_fun exteriorPower.map_id ω
  have hEmbP_inj : Function.Injective (hookEmbedP K A p) := Function.LeftInverse.injective (g := exteriorPower.map p (LinearMap.fst K A A)) fun ω ↦ by
    change (exteriorPower.map p _ ∘ₗ exteriorPower.map p _) ω = ω; rw [← exteriorPower.map_comp]; exact LinearMap.congr_fun exteriorPower.map_id ω
  have hEmbP1_inj : Function.Injective (hookEmbedP1 K A p hp1) :=
    (hookSummand_injective p ⟨p - 1, by omega⟩).comp (TensorProduct.congr _ _).injective
  have habs := hook_top_abstract_all (T0 := T0) (Vp := ⋀[K]^p A) (Vp1 := (⋀[K]^(p - 1) A) ⊗[K] A)
    p hp_odd hp1 hp3 B D0 (extMap p x) (TensorProduct.map (extMap (p - 1) x) x)
    (isUnipotent_restrict (isUnipotent_extMap (isUnipotent_prodMap hx hx) p) hx_inv) hcomm (fun v ↦ Subtype.ext (hC2 v))
    (hookMulRaw p hp1) (hookMulRaw_surjective p hp1) (hookComulRaw p hp1) (hookComulRaw_injective p hp1) (hookMulRaw_comp_hookComulRaw p hp1)
    hker_inv hsub_inv emb0 embP embP1 (fun _ _ h ↦ hEmb0_inj (congrArg Subtype.val h)) (fun _ _ h ↦ hEmbP_inj (congrArg Subtype.val h)) (fun _ _ h ↦ hEmbP1_inj (congrArg Subtype.val h))
    (by ext v; rw [hmem_i, ← hookEmbed0_range]; exact ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, congrArg Subtype.val hω⟩, fun ⟨ω, hω⟩ ↦ ⟨ω, Subtype.ext hω⟩⟩)
    (by ext v; rw [hmem_i, ← hookEmbedP_range]; exact ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, congrArg Subtype.val hω⟩, fun ⟨ω, hω⟩ ↦ ⟨ω, Subtype.ext hω⟩⟩)
    (by ext v; rw [hmem_i, ← hEmbP1_range]; exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩)
    (fun ω ↦ Subtype.ext <| LinearMap.congr_fun (by change exteriorPower.map p (LinearMap.inr K A A) ∘ₗ exteriorPower.map p x = exteriorPower.map p (LinearMap.prodMap x x) ∘ₗ exteriorPower.map p (LinearMap.inr K A A); rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact LinearMap.ext fun _ ↦ by simp) ω)
    (fun ω ↦ Subtype.ext <| LinearMap.congr_fun (by change exteriorPower.map p (LinearMap.inl K A A) ∘ₗ exteriorPower.map p x = exteriorPower.map p (LinearMap.prodMap x x) ∘ₗ exteriorPower.map p (LinearMap.inl K A A); rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact LinearMap.ext fun _ ↦ by simp) ω)
    (fun z ↦ Subtype.ext (hookEmbedP1_equivariant p hp1 x z).symm)
    (LinearMap.ext fun v ↦ Subtype.ext (by rw [hpow_val hD_inv, hDP_p]; rfl))
    (LinearMap.ext fun v ↦ Subtype.ext (by rw [hpow_val hD_inv, hpow_val (hmem_T0 hCe), hDP_p1]))
    (fun ω ↦ Subtype.ext (by rw [hpow_val (hmem_T0 hCe)]; exact (hookE_pow_embed0 p hp1 ω).trans (congrArg _ (hookF_embedP p hp_odd hp1 ω))))
    (fun z ↦ Subtype.ext (hookE_embedP1 p hp1 z))
    (fun z hz ↦ Subtype.ext <| by
      have he0 : derivationExt p (hookE K A) (embP1 z).1 = 0 := congrArg Subtype.val hz
      have hext0 : extMap p (hookE K A) (embP1 z).1 = 0 := hookExtE_on_W_pos p ⟨p - 1, by omega⟩ (by dsimp; omega) (hEmbP1_range ▸ ⟨z, rfl⟩)
      change (extMap p (1 + hookE K A) - 1) (embP1 z).1 = 0
      rw [hookDP_decomp p, LinearMap.add_apply, hext0, add_zero, ← hUe.eq, Module.End.mul_apply, he0, map_zero])
    (fun v hv he0v ↦ Subtype.ext <| by
      rw [hpow_val hD_inv, hpow_val (hmem_T0 hCe)]
      have hext0 := hookExtE_on_W_pos p ⟨p - 1 - (p - 2), by omega⟩ (by dsimp; omega) ((hmem_i _ v).mp hv)
      have he0 : derivationExt p (hookE K A) (((derivationExt p (hookE K A)) ^ (p - 2)) v.1) = 0 := by rw [← hpow_val (hmem_T0 hCe)]; exact congrArg Subtype.val he0v
      rw [hDP_ext0 (p - 2) v.1 hext0, hUe.symm.mul_pow (p - 2), ((hUe.pow_left (p - 2)).pow_right (p - 2)).eq.symm, Module.End.mul_apply, hU_e0 (p - 2) _ he0])
  refine ⟨habs.1, habs.2.1, ?_⟩
  rw [habs.2.2, sdim_tensorMap p (by omega) (isUnipotent_extMap hx (p - 1)) hx, Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one]; ring

private lemma hook_assemble_from_decomp {V₁ V₂ H : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (p : ℕ) [Fact p.Prime] [CharP K p] {Q : HookIdx p → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    {D₁ x₁ : Module.End K V₁} {D₂ x₂ : Module.End K V₂} {xH : Module.End K H} {Di xi : ∀ i, Module.End K (Q i)}
    (hc₁ : Commute D₁ x₁) (hc₂ : Commute D₂ x₂) (hci : ∀ i, Commute (Di i) (xi i)) (hxi_unip : ∀ i, IsUnipotent (xi i))
    (eExt : V₁ ≃ₗ[K] V₂) (heExt_D : ∀ z, eExt (D₁ z) = D₂ (eExt z)) (heExt_x : ∀ z, eExt (x₁ z) = x₂ (eExt z))
    (eDec : (∀ i, Q i) ≃ₗ[K] V₂) (hD_inter : ∀ v, eDec (LinearMap.piMap Di v) = D₂ (eDec v)) (hx_inter : ∀ v, eDec (LinearMap.piMap xi v) = x₂ (eDec v))
    (htop_bc : ∀ c, blockCount xH c = blockCount (bottomLayerMap (Di none) (xi none) (hci none) (p - 1)) c)
    (htop_sp : sdimSP p (Di none) (xi none) (hci none) = sdim p xH)
    (hnontop_bc : ∀ k c, blockCount (bottomLayerMap (Di (some k)) (xi (some k)) (hci (some k)) (p - 1)) c = 0)
    (hnontop_sp : ∀ k, sdimSP p (Di (some k)) (xi (some k)) (hci (some k)) = -sdim p (xi (some k)))
    (eCC s0 : ZMod p) (heCC : eCC = -sdim p x₂) (hs0 : sdim p (xi none) = s0) :
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D₁ x₁ hc₁ (p - 1)) c) ∧ sdimSP p D₁ x₁ hc₁ - eCC = sdim p xH + s0 := by
  refine ⟨fun c ↦ ?_, ?_⟩
  · rw [blockCount_bottomLayerMap_conj hc₁ hc₂ eExt heExt_D heExt_x,
      ← blockCount_bottomLayerMap_conj (commute_piMap hci) hc₂ eDec hD_inter hx_inter,
      blockCount_bottomLayerMap_piMap hci, Fintype.sum_option, Finset.sum_eq_zero fun k _ ↦ hnontop_bc k c, add_zero]
    exact htop_bc c
  · have hsp : sdimSP p D₁ x₁ hc₁ = sdim p xH - ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}, sdim p (xi (some k)) := by
      rw [sdimSP_conj p hc₁ hc₂ eExt heExt_D heExt_x, ← sdimSP_conj p (commute_piMap hci) hc₂ eDec hD_inter hx_inter,
        sdimSP_piMap p hci hxi_unip, Fintype.sum_option, htop_sp,
        Finset.sum_congr rfl fun k _ ↦ hnontop_sp k, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hs2 : sdim p x₂ = s0 + ∑ k : {k : ℕ // k ∈ Finset.Icc 2 ((p - 1) / 2)}, sdim p (xi (some k)) := by
      rw [← sdim_conj p _ _ eDec hx_inter, sdim_piMap p xi hxi_unip, Fintype.sum_option, hs0]
    rw [hsp, heCC, sub_neg_eq_add, hs2]; ring

end PrivateHelpers

public section

section HookCheckClaim1

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Comultiplication `Δ : Λ^p A → Λ^(p - 1) A ⊗ A` (Chevalley `f` on weight `p`). -/
noncomputable def hookComul (p : ℕ) (hp : 1 ≤ p) :
    (⋀[K]^p A) →ₗ[K] ((⋀[K]^(p - 1) A) ⊗[K] A) :=
  hookComulRaw p hp

/-- Multiplication `μ : Λ^(p - 1) A ⊗ A → Λ^p A` (Chevalley `e` on weight `p - 2`). -/
noncomputable def hookMul (p : ℕ) (hp : 1 ≤ p) :
    ((⋀[K]^(p - 1) A) ⊗[K] A) →ₗ[K] (⋀[K]^p A) :=
  hookMulRaw p hp

/-- In char `p`, `hookMul ∘ hookComul = 0` on `Λ^p A`. -/
theorem hookMul_comp_hookComul (p : ℕ) [CharP K p] (hp : 1 ≤ p) :
    (hookMul (K := K) (A := A) p hp).comp (hookComul p hp) = 0 :=
  hookMulRaw_comp_hookComulRaw p hp

/-- `hookMul` is `x`-equivariant. -/
theorem hookMul_equivariant (p : ℕ) (hp : 1 ≤ p) (x : Module.End K A)
    (z : (⋀[K]^(p - 1) A) ⊗[K] A) :
    hookMul p hp (TensorProduct.map (extMap (p - 1) x) x z) = extMap p x (hookMul p hp z) :=
  LinearMap.congr_fun (TensorProduct.ext' fun ω a ↦ by
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, hookMul, hookMulRaw, LinearEquiv.coe_coe,
      TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.id_apply, ← extCastEquiv_extMap, extMap_wedge]
    congr 2; rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply, extMap, exteriorPower.map_apply_ιMulti]; rfl) z

/-- `hookComul` is `x`-equivariant. -/
theorem hookComul_equivariant (p : ℕ) (hp : 1 ≤ p) (x : Module.End K A) (ω : ⋀[K]^p A) :
    TensorProduct.map (extMap (p - 1) x) x (hookComul p hp ω) = hookComul p hp (extMap p x ω) := by
  let eEq := extCastEquiv (K := K) (M := A) (Nat.sub_add_cancel hp)
  have heq : ((TensorProduct.map (extMap (p - 1) x) x).comp (hookComul p hp)).comp eEq.toLinearMap =
      ((hookComul p hp).comp (extMap p x)).comp eEq.toLinearMap := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
    change TensorProduct.map (extMap (p - 1) x) x (hookComulRaw p hp (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w))) =
      hookComulRaw p hp (extMap p x (eEq (exteriorPower.ιMulti K ((p - 1) + 1) w)))
    rw [hookComulRaw_ofEq_ιMulti, ← extCastEquiv_extMap, extMap, exteriorPower.map_apply_ιMulti, hookComulRaw_ofEq_ιMulti, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, TensorProduct.map_tmul, extMap, exteriorPower.map_apply_ιMulti]; rfl
  simpa [eEq.apply_symm_apply] using LinearMap.congr_fun heq (eEq.symm ω)

/-- `y_T - 1` and `x_T` commute on `Λ^p (A ⊗ K²)`. -/
theorem commute_hook_D_xT (p : ℕ) (x : Module.End K A) :
    Commute (extMap p (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2)) - 1)
      (extMap p (TensorProduct.map x (1 : Module.End K (Fin 2 → K)))) := by
  have h1 : Commute (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2))
      (TensorProduct.map x (1 : Module.End K (Fin 2 → K))) := TensorProduct.ext' fun _ _ ↦ by simp
  exact (show Commute (extMap p _) (extMap p _) by rw [Commute, SemiconjBy, ← extMap_mul, ← extMap_mul, h1.eq]).sub_left (Commute.one_left _)

/-- **Hook-check Claim 1** (`results/half-spin-oddp-hook-check.md` §1, `a392de0`):
for every odd prime `p`, field `K` of characteristic `p`, and finite-dimensional `A` with unipotent
`x : End_K(A)`:
on `T = Λ^p(A ⊗ K²)` with commuting operators `x_T = Λ^p(x ⊗ 1)` and `y_T = Λ^p(1 ⊗ J_2)`
(`D = y_T - 1`), writing `P_A(t) = ∑_r sdim(Λ^r x) t^r`:
1. `H = ker μ / im Δ` has identical Jordan block multiplicities to the `(p - 1)`-th layer
   `F_{p - 1}(Λ^p(A ⊠ J_2^P))`.
2. `e_CC = e_H` in `ZMod p`, where `e_CC = sdimSP p D x_T - [t^p] P_A(-t)^2` and
   `e_H = sdim p x_H - sdim p x * sdim p (extMap (p - 1) x) + 2 * sdim p (extMap p x)`. -/
theorem hook_check_claim1 [FiniteDimensional K A] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K A} (hx : IsUnipotent x) :
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
    let xT : Module.End K (⋀[K]^p (A ⊗[K] (Fin 2 → K))) :=
      extMap p (TensorProduct.map x (1 : Module.End K (Fin 2 → K)))
    let yT : Module.End K (⋀[K]^p (A ⊗[K] (Fin 2 → K))) :=
      extMap p (TensorProduct.map (1 : Module.End K A) (jordanBlock K 2))
    let D : Module.End K (⋀[K]^p (A ⊗[K] (Fin 2 → K))) := yT - 1
    let P_A : Polynomial (ZMod p) :=
      ∑ r ∈ Finset.range (finrank K A + 1), Polynomial.C (sdim p (extMap r x)) * Polynomial.X ^ r
    have hcomm : Commute D xT := commute_hook_D_xT p x
    have hker_inv : ∀ z ∈ LinearMap.ker (hookMul (K := K) (A := A) p hp1),
        TensorProduct.map (extMap (p - 1) x) x z ∈ LinearMap.ker (hookMul (K := K) (A := A) p hp1) := fun z hz ↦ by
      rw [LinearMap.mem_ker] at hz ⊢; rw [hookMul_equivariant, hz, map_zero]
    have hsub_inv : ∀ z ∈ (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
          (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype,
        ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) z ∈
          (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
            (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype := by
      rintro ⟨z, _⟩ ⟨ω, hω⟩; exact ⟨extMap p x ω, by change hookComul p hp1 (extMap p x ω) = _; rw [← hookComul_equivariant, hω]; rfl⟩
    let xH : Module.End K (LinearMap.ker (hookMul (K := K) (A := A) p hp1) ⧸
        (LinearMap.range (hookComul (K := K) (A := A) p hp1)).comap
          (LinearMap.ker (hookMul (K := K) (A := A) p hp1)).subtype) :=
      Submodule.mapQ _ _ ((TensorProduct.map (extMap (p - 1) x) x).restrict hker_inv) hsub_inv
    (∀ c : ℕ, blockCount xH c = blockCount (bottomLayerMap D xT hcomm (p - 1)) c) ∧
    sdimSP p D xT hcomm - ((P_A.comp (-Polynomial.X)) ^ 2).coeff p =
      sdim p xH - sdim p x * sdim p (extMap (p - 1) x) + 2 * sdim p (extMap p x) := by
  intro hp1 xT yT D P_A hcomm hker_inv hsub_inv xH
  let eExt := extMapLinearEquiv p (tensorFinTwoEquiv K A)
  let xP : Module.End K (⋀[K]^p (A × A)) := extMap p (LinearMap.prodMap x x)
  let DP : Module.End K (⋀[K]^p (A × A)) := extMap p (1 + hookE K A) - 1
  have heExt_x : ∀ z, eExt (xT z) = xP (eExt z) := extMapLinearEquiv_naturality p (tensorFinTwoEquiv K A) (tensorFinTwoEquiv_intertwine_x x)
  have heExt_D : ∀ z, eExt (D z) = DP (eExt z) := fun z ↦ by
    simp only [D, DP, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      extMapLinearEquiv_naturality p (tensorFinTwoEquiv K A) tensorFinTwoEquiv_intertwine_y z]
  have hcommP : Commute DP xP := LinearMap.ext fun w ↦ by
    have h1 := congrArg eExt (LinearMap.congr_fun hcomm.eq (eExt.symm w))
    simp only [Module.End.mul_apply] at h1 ⊢; rwa [heExt_D, heExt_x, heExt_x, heExt_D, eExt.apply_symm_apply] at h1
  obtain ⟨hxC, hDC, hcop, hann⟩ := hook_casimir_annihilates (A := A) p hp_odd x
  obtain ⟨eDec, hDec_comm⟩ := primary_decomp_of_pairwise_coprime (hookCasimir K A p) (hookCasPoly K p) hcop hann
  obtain ⟨hx_inv, hx_inter⟩ := hDec_comm xP hxC
  obtain ⟨hD_inv, hD_inter⟩ := hDec_comm DP hDC
  have hcomm_i : ∀ i : HookIdx p, Commute (DP.restrict (hD_inv i)) (xP.restrict (hx_inv i)) :=
    fun i ↦ LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun hcommP.eq v.1)
  have hxi_unip : ∀ i : HookIdx p, IsUnipotent (xP.restrict (hx_inv i)) :=
    fun i ↦ isUnipotent_restrict (isUnipotent_extMap (isUnipotent_prodMap hx hx) p) (hx_inv i)
  have htop := hook_top_summand p hp_odd hx (hx_inv none) (hD_inv none) (hcomm_i none) hp1 hker_inv hsub_inv
  have hnontop := fun k ↦ hook_nontop_summand p hp_odd hx k (hx_inv (some k)) (hD_inv (some k)) (hcomm_i (some k))
  have hres := hook_assemble_from_decomp p hcomm hcommP hcomm_i hxi_unip eExt heExt_D heExt_x eDec hD_inter hx_inter
    htop.1 htop.2.1 (fun k c ↦ (hnontop k).1 c) (fun k ↦ (hnontop k).2)
    (((P_A.comp (-Polynomial.X)) ^ 2).coeff p) (2 * sdim p (extMap p x) - sdim p x * sdim p (extMap (p - 1) x))
    (lambdaPoly_neg_sq_coeff p hp_odd hx) htop.2.2
  exact ⟨hres.1, by rw [hres.2]; ring⟩

end HookCheckClaim1

end OddPJordan
