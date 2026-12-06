module

public import JordanCore.KrullSchmidt
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi

set_option linter.style.header false

/-!
# JordanCore.Orbit

Permutation and cyclic-group orbit engine, Hopf shear, augmentation ideal, cyclic orbit induction,
twisted shifts, coordinate/function-tensor combinators, and the Schanuel / Heller shift theorem.
-/

namespace JordanCore

open Module
open scoped TensorProduct BigOperators

private lemma pi_eq_sum_single {K ι : Type*} [Semiring K] [Fintype ι] [DecidableEq ι] (v : ι → K) :
    v = ∑ i : ι, v i • Pi.single i (1 : K) := by
  funext x; simp [Finset.sum_apply, Pi.single_apply]

private lemma zmod_sub_one_val {q : ℕ} [NeZero q] (a : ZMod q) :
    (a - 1).val = if a.val = 0 then q - 1 else a.val - 1 := by
  have hq : 0 < q := NeZero.pos q; have hlt := a.val_lt
  split_ifs with h
  · have ha : a = 0 := by rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]
    have hneg : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := (eq_neg_of_add_eq_zero_left <| by
      rw [← Nat.cast_one (R := ZMod q), ← Nat.cast_add, Nat.sub_add_cancel hq, ZMod.natCast_self]).symm
    rw [ha, zero_sub, hneg, ZMod.val_natCast_of_lt (by omega)]
  · have hsub : a - 1 = ((a.val - 1 : ℕ) : ZMod q) := (eq_sub_of_add_eq <| by
      rw [← Nat.cast_one (R := ZMod q), ← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]).symm
    rw [hsub, ZMod.val_natCast_of_lt (by omega)]

private lemma const_of_zmod_shift_fix {K : Type*} {q : ℕ} [NeZero q] {v : ZMod q → K}
    (hv : ∀ x, v (x - 1) = v x) (g : ZMod q) : v g = v 0 := by
  have hnat : ∀ n : ℕ, v (n : ZMod q) = v 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => have h1 := hv ((n + 1 : ℕ) : ZMod q); rw [Nat.cast_succ, add_sub_cancel_right] at h1; rw [Nat.cast_succ]; exact h1.symm.trans ih
  rw [← ZMod.natCast_zmod_val g]; exact hnat g.val

private lemma pow_sub_one_intertwine {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : Module.End K M} {g : Module.End K N} (φ : M →ₗ[K] N)
    (hφ : ∀ x, φ (f x) = g (φ x)) (k : ℕ) (x : M) : φ (((f - 1) ^ k) x) = ((g - 1) ^ k) (φ x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; simp [map_sub, hφ]

private def permOrbitSetoid {α : Type*} {q : ℕ} (hq : 0 < q) (σ : Equiv.Perm α) (hσ : σ ^ q = 1) : Setoid α where
  r x y := ∃ n : ℕ, (σ ^ n) x = y
  iseqv :=
    { refl := fun x ↦ ⟨0, by simp⟩
      symm := fun {x y} ⟨n, hn⟩ ↦ ⟨q - n % q, by
        have hmod : σ ^ n = σ ^ (n % q) := by conv_lhs => rw [← Nat.div_add_mod n q]; rw [pow_add, pow_mul, hσ, one_pow, one_mul]
        rw [← hn, hmod, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt n hq)), hσ]; rfl⟩
      trans := fun ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ ↦ ⟨n₂ + n₁, by rw [pow_add, Equiv.Perm.mul_apply, h₁, h₂]⟩ }

private lemma minPeriod_spec {α : Type*} {q : ℕ} (hq : 0 < q) (σ : Equiv.Perm α) (hσ : σ ^ q = 1) (x₀ : α) :
    ∃ m : ℕ, 0 < m ∧ m ∣ q ∧ (σ ^ m) x₀ = x₀ ∧ (∀ t, 0 < t → t < m → (σ ^ t) x₀ ≠ x₀) ∧ (∀ n, (σ ^ n) x₀ = (σ ^ (n % m)) x₀) := by
  classical
  have hex : ∃ n, 0 < n ∧ (σ ^ n) x₀ = x₀ := ⟨q, hq, by rw [hσ]; rfl⟩
  let m := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1; have hm_fix : (σ ^ m) x₀ = x₀ := (Nat.find_spec hex).2
  have hm_min : ∀ t, 0 < t → t < m → (σ ^ t) x₀ ≠ x₀ := fun t ht hlt hfix ↦ Nat.find_min hex hlt ⟨ht, hfix⟩
  have hmul : ∀ r, (σ ^ (m * r)) x₀ = x₀ := fun r ↦ by
    induction r with | zero => simp | succ r ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hm_fix]
  have hmod : ∀ n, (σ ^ n) x₀ = (σ ^ (n % m)) x₀ := fun n ↦ by
    conv_lhs => rw [← Nat.mod_add_div n m]; rw [pow_add, Equiv.Perm.mul_apply, hmul]
  exact ⟨m, hm_pos, Nat.dvd_of_mod_eq_zero <| Classical.byContradiction fun hne ↦
    hm_min (q % m) (Nat.pos_of_ne_zero hne) (Nat.mod_lt q hm_pos) (by rw [← hmod q, hσ]; rfl), hm_fix, hm_min, hmod⟩

private def prefixProdInv {K : Type*} [Field K] {p : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
    (Ainv : Fin p → Module.End K W) : ∀ k, k < p → Module.End K W
  | 0, _ => 1
  | k + 1, hk => prefixProdInv Ainv k (by omega) * Ainv ⟨k + 1, hk⟩

public section

/-! ### 1. Cyclic group model `cycOp`, Hopf shear, and augmentation ideal -/

section CyclicModel

instance instNeZeroPrimePow (p : ℕ) [Fact p.Prime] (k : ℕ) : NeZero (p ^ k) :=
  ⟨(pow_pos (Fact.out : p.Prime).pos k).ne'⟩

variable (K : Type*) [Field K]

/-- Cyclic shift operator on `K[C_q] = (ZMod q → K)` sending `e_g ↦ e_{g + 1}`. -/
@[expose] def cycOp (q : ℕ) : Module.End K (ZMod q → K) :=
  { toFun := fun v g ↦ v (g - 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

variable {K}

@[simp] theorem cycOp_apply (q : ℕ) (v : ZMod q → K) (g : ZMod q) : cycOp K q v g = v (g - 1) := rfl

theorem cycOp_single (q : ℕ) [NeZero q] (g : ZMod q) (c : K) : cycOp K q (Pi.single g c) = Pi.single (g + 1) c := by
  funext x; simp only [cycOp_apply, Pi.single_apply]
  by_cases h : x - 1 = g
  · simp [eq_add_of_sub_eq h]
  · simp [h, show x ≠ g + 1 from fun hx ↦ h (by rw [hx, add_sub_cancel_right])]

theorem cycOp_pow_eq_one (q : ℕ) [NeZero q] : cycOp K q ^ q = 1 := by
  have hpow : ∀ n (v : ZMod q → K) g, (cycOp K q ^ n) v g = v (g - (n : ZMod q)) := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ n ih => intro v g; rw [pow_succ, Module.End.mul_apply, ih, cycOp_apply, Nat.cast_succ, sub_sub]
  exact LinearMap.ext fun v ↦ funext fun g ↦ by rw [hpow, ZMod.natCast_self, sub_zero]; rfl

theorem sum_pow_eq_sub_one_pow_pred {R : Type*} [Ring R] [Algebra K R] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (u : R) :
    ∑ j : Fin (p ^ k), u ^ j.1 = (u - 1) ^ (p ^ k - 1) := by
  have hpoly : (∑ j ∈ Finset.range (p ^ k), (Polynomial.X : Polynomial K) ^ j) = (Polynomial.X - 1) ^ (p ^ k - 1) :=
    mul_right_cancel₀ (by simpa using Polynomial.X_sub_C_ne_zero (1 : K)) <| by
      rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos k),
        sub_pow_char_pow_of_commute p k (Commute.one_right Polynomial.X), one_pow]
  have heval := congrArg (Polynomial.aeval u) hpoly
  simp only [map_sum, map_pow, map_sub, map_one, Polynomial.aeval_X] at heval
  rw [← heval, Fin.sum_univ_eq_sum_range (fun j ↦ u ^ j) (p ^ k)]

/-- **Hopf shear isomorphism**: for `g ^ q = 1`, conjugates `cycOp K q ⊗ g` to `cycOp K q ⊗ 1`. -/
noncomputable def cycOpTensorShear {M : Type*} [AddCommGroup M] [Module K M]
    (q : ℕ) [NeZero q] (g : Module.End K M) (hg : g ^ q = 1) : ((ZMod q → K) ⊗[K] M) ≃ₗ[K] ((ZMod q → K) ⊗[K] M) :=
  let e := (TensorProduct.comm K (ZMod q → K) M).trans (TensorProduct.piScalarRight K K M (ZMod q))
  (e.trans
    { toFun := fun w a ↦ (g ^ (q - a.val)) (w a), invFun := fun w a ↦ (g ^ a.val) (w a)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _
      left_inv := fun _ ↦ funext fun a ↦ by rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt a.val_lt), hg]; rfl
      right_inv := fun _ ↦ funext fun a ↦ by rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt a.val_lt), hg]; rfl }).trans e.symm

theorem cycOpTensorShear_map {M : Type*} [AddCommGroup M] [Module K M] (q : ℕ) [NeZero q]
    (g : Module.End K M) (hg : g ^ q = 1) (z : (ZMod q → K) ⊗[K] M) :
    cycOpTensorShear q g hg (TensorProduct.map (cycOp K q) g z) = TensorProduct.map (cycOp K q) 1 (cycOpTensorShear q g hg z) := by
  let e := (TensorProduct.comm K (ZMod q → K) M).trans (TensorProduct.piScalarRight K K M (ZMod q))
  apply e.injective
  have he_map : ∀ (h : Module.End K M) u (a : ZMod q), e (TensorProduct.map (cycOp K q) h u) a = h (e u (a - 1)) := fun h u a ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul _ _ => simp [e, map_smul] | add _ _ hx hy => simp [map_add, hx, hy]
  have he_sh : ∀ u a, e (cycOpTensorShear q g hg u) a = (g ^ (q - a.val)) (e u a) := fun u a ↦ by
    change e (e.symm (fun b ↦ (g ^ (q - b.val)) (e u b))) a = _; rw [e.apply_symm_apply]
  funext a; rw [he_sh, he_map, he_map, he_sh, Module.End.one_apply, ← Module.End.mul_apply, ← pow_succ, zmod_sub_one_val]
  have ha_lt := a.val_lt
  by_cases ha0 : a.val = 0
  · rw [if_pos ha0, ha0, Nat.sub_zero, pow_succ', hg, mul_one, show q - (q - 1) = 1 by omega, pow_one]
  · rw [if_neg ha0, show q - (a.val - 1) = q - a.val + 1 by omega]

theorem blockCount_cycOp (p : ℕ) [Fact p.Prime] [CharP K p] (k c : ℕ) :
    blockCount (cycOp K (p ^ k)) c = if c = p ^ k then 1 else 0 := by
  have hunip : IsUnipotent (cycOp K (p ^ k)) := ⟨p ^ k, by rw [sub_one_pow_prime_pow p _ k, cycOp_pow_eq_one, sub_self]⟩
  have hker : finrank K (LinearMap.ker (cycOp K (p ^ k) - 1)) = 1 := by
    let eK : K ≃ₗ[K] LinearMap.ker (cycOp K (p ^ k) - 1) :=
      { toFun := fun t ↦ ⟨fun _ ↦ t, by rw [LinearMap.mem_ker]; ext _; simp⟩, invFun := fun v ↦ v.1 0
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, hv⟩ ↦ Subtype.ext <| funext fun g ↦
          (const_of_zmod_shift_fix (fun x ↦ sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hv) x)) g).symm }
    rw [← eK.finrank_eq, Module.finrank_self]
  rw [blockCount_eq_single_of_finrank_ker_eq_one hunip hker c, Module.finrank_fintype_fun_eq_card, ZMod.card]

noncomputable def cycOpEquiv (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    (Fin (p ^ k) → K) ≃ₗ[K] (ZMod (p ^ k) → K) :=
  (exists_linearEquiv_of_blockCount_eq (isUnipotent_jordanBlock K (p ^ k))
    ⟨p ^ k, by rw [sub_one_pow_prime_pow p (cycOp K (p ^ k)) k, cycOp_pow_eq_one, sub_self]⟩
    fun c ↦ by rw [blockCount_jordanBlock K (pow_pos (Fact.out : p.Prime).pos k), blockCount_cycOp p k c]).choose

theorem cycOpEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (v : Fin (p ^ k) → K) :
    cycOpEquiv K p k (jordanBlock K (p ^ k) v) = cycOp K (p ^ k) (cycOpEquiv K p k v) :=
  (exists_linearEquiv_of_blockCount_eq (isUnipotent_jordanBlock K (p ^ k))
    ⟨p ^ k, by rw [sub_one_pow_prime_pow p (cycOp K (p ^ k)) k, cycOp_pow_eq_one, sub_self]⟩
    fun c ↦ by rw [blockCount_jordanBlock K (pow_pos (Fact.out : p.Prime).pos k), blockCount_cycOp p k c]).choose_spec v

theorem blockCount_tensor_cycOp_free {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (g : Module.End K M) (hg : g ^ (p ^ k) = 1) (c : ℕ) :
    blockCount (TensorProduct.map (cycOp K (p ^ k)) g) c = if c = p ^ k then finrank K M else 0 := by
  rw [blockCount_conj _ _ (cycOpTensorShear (p ^ k) g hg) (cycOpTensorShear_map (p ^ k) g hg) c,
    blockCount_tensor_id_right, blockCount_cycOp p k c]; split_ifs <;> ring

def augForm (K : Type*) [Field K] (q : ℕ) [NeZero q] : (ZMod q → K) →ₗ[K] K :=
  { toFun := fun v ↦ ∑ g : ZMod q, v g, map_add' := fun _ _ ↦ Finset.sum_add_distrib
    map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
@[simp] theorem augForm_apply (q : ℕ) [NeZero q] (v : ZMod q → K) : augForm K q v = ∑ g : ZMod q, v g := rfl
@[expose] def augIdeal (K : Type*) [Field K] (q : ℕ) [NeZero q] : Submodule K (ZMod q → K) := LinearMap.ker (augForm K q)

theorem cycOp_mem_augIdeal (q : ℕ) [NeZero q] {v : ZMod q → K} (hv : v ∈ augIdeal K q) : cycOp K q v ∈ augIdeal K q := by
  rw [augIdeal, LinearMap.mem_ker, augForm_apply] at hv ⊢; rw [← hv]
  exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod q)) (fun g ↦ v (g - 1)) v fun _ ↦ rfl

@[expose] def augIdealOp (K : Type*) [Field K] (q : ℕ) [NeZero q] : Module.End K (augIdeal K q) :=
  LinearMap.restrict (cycOp K q) fun _ hv ↦ cycOp_mem_augIdeal q hv

theorem isUnipotent_augIdealOp (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) : IsUnipotent (augIdealOp K (p ^ k)) :=
  ⟨p ^ k, LinearMap.ext fun _ ↦ Subtype.ext <| by
    rw [pow_sub_one_intertwine (augIdeal K (p ^ k)).subtype (fun _ ↦ rfl), sub_one_pow_prime_pow p _ k, cycOp_pow_eq_one, sub_self]; rfl⟩

theorem blockCount_augIdealOp (p : ℕ) [Fact p.Prime] [CharP K p] (k c : ℕ) :
    blockCount (augIdealOp K (p ^ k)) c = blockCount (jordanBlock K (p ^ k - 1)) c := by
  let q := p ^ k
  have hfin : finrank K (augIdeal K q) = q - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (augForm K q)
    rw [LinearMap.range_eq_top.mpr (fun a ↦ ⟨Pi.single 0 a, by simp⟩), finrank_top,
      Module.finrank_self, Module.finrank_fintype_fun_eq_card, ZMod.card q] at hrn
    change finrank K (LinearMap.ker (augForm K q)) = q - 1; omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · haveI : Subsingleton (augIdeal K (p ^ 0)) := (Module.finrank_zero_iff (R := K)).mp (by rw [hfin]; simp [q])
    haveI : Subsingleton (Fin (p ^ 0 - 1) → K) := (Module.finrank_zero_iff (R := K)).mp (by simp [finrank_fin_fun])
    rw [blockCount_of_subsingleton, blockCount_of_subsingleton]
  · have hq_gt1 : 1 < q := lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_self_pow hk.ne' p)
    have hconst : (fun _ : ZMod q ↦ (1 : K)) ∈ augIdeal K q := by
      rw [augIdeal, LinearMap.mem_ker, augForm_apply, Finset.sum_const, Finset.card_univ,
        ZMod.card q, nsmul_eq_mul, mul_one, CharP.cast_eq_zero_iff K p q]; exact dvd_pow_self p hk.ne'
    have hker : finrank K (LinearMap.ker (augIdealOp K q - 1)) = 1 := by
      let eK : K ≃ₗ[K] LinearMap.ker (augIdealOp K q - 1) :=
        { toFun := fun t ↦ ⟨⟨fun _ ↦ t, by rw [show (fun _ : ZMod q ↦ t) = t • (fun _ ↦ (1 : K)) from funext fun _ ↦ by simp]; exact Submodule.smul_mem _ t hconst⟩,
            by rw [LinearMap.mem_ker]; apply Subtype.ext; ext _; simp [augIdealOp]⟩
          invFun := fun v ↦ v.1.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, hkv⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun g ↦
            (const_of_zmod_shift_fix (fun x ↦ sub_eq_zero.mp (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hkv)) x)) g).symm }
      rw [← eK.finrank_eq, Module.finrank_self]
    rw [blockCount_eq_single_of_finrank_ker_eq_one (isUnipotent_augIdealOp p k) hker c, hfin, blockCount_jordanBlock K (by omega)]

noncomputable def augIdealEquiv (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    (Fin (p ^ k - 1) → K) ≃ₗ[K] augIdeal K (p ^ k) :=
  (exists_linearEquiv_of_blockCount_eq (isUnipotent_jordanBlock K (p ^ k - 1))
    (isUnipotent_augIdealOp p k) fun c ↦ (blockCount_augIdealOp p k c).symm).choose

theorem augIdealEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (v : Fin (p ^ k - 1) → K) :
    augIdealEquiv K p k (jordanBlock K (p ^ k - 1) v) = augIdealOp K (p ^ k) (augIdealEquiv K p k v) :=
  (exists_linearEquiv_of_blockCount_eq (isUnipotent_jordanBlock K (p ^ k - 1))
    (isUnipotent_augIdealOp p k) fun c ↦ (blockCount_augIdealOp p k c).symm).choose_spec v

end CyclicModel

/-! ### 2. Permutation & cyclic orbit engine -/

section PermOrbit

variable {K : Type*} [Field K]

/-- Cyclic `+1` shift permutation on `Fin n` (`i ↦ (i + 1) % n`). -/
@[expose] def cycPerm (n : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := Fin.ext (by
    dsimp only; by_cases h : i.1 + 1 = n
    · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < n), show i.1 + 1 + n - 1 = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
  right_inv i := Fin.ext (by
    dsimp only; by_cases h0 : i.1 = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.sub_add_cancel hn, Nat.mod_self]
    · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < n), Nat.sub_add_cancel (by omega : 1 ≤ i.1), Nat.mod_eq_of_lt i.2])

theorem cycPerm_pow (n : ℕ) (hn : 0 < n) (k : ℕ) (i : Fin n) : ((cycPerm n hn ^ k) i).1 = (i.1 + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; change (((cycPerm n hn ^ k) i).1 + 1) % n = _; rw [ih, Nat.mod_add_mod, add_assoc]

theorem cycPerm_pow_self (n : ℕ) (hn : 0 < n) : cycPerm n hn ^ n = 1 := by
  ext i; rw [cycPerm_pow, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]; rfl

theorem cycPerm_symm_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((cycPerm n hn).symm i).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
  change (i.1 + n - 1) % n = _; by_cases h0 : i.1 = 0
  · rw [if_pos h0, h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h0, show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

@[expose] def permOp (K : Type*) [Field K] {X : Type*} (σ : Equiv.Perm X) : Module.End K (X → K) :=
  { toFun := fun v x ↦ v (σ.symm x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem permOp_apply {X : Type*} (σ : Equiv.Perm X) (v : X → K) (x : X) : permOp K σ v x = v (σ.symm x) := rfl
@[simp] theorem permOp_one {X : Type*} : permOp K (1 : Equiv.Perm X) = 1 := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Equiv.Perm.one_def]
theorem permOp_mul {X : Type*} (σ τ : Equiv.Perm X) : permOp K (σ * τ) = permOp K σ * permOp K τ :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Module.End.mul_apply, Equiv.Perm.mul_def]
theorem permOp_pow {X : Type*} (σ : Equiv.Perm X) (n : ℕ) : permOp K σ ^ n = permOp K (σ ^ n) := by
  induction n with | zero => simp | succ n ih => rw [pow_succ', pow_succ', ih, ← permOp_mul]

theorem permOp_single {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (x : X) (c : K) :
    permOp K σ (Pi.single x c) = Pi.single (σ x) c := by
  funext y; simp only [permOp_apply, Pi.single_apply]; by_cases h : σ.symm y = x
  · simp [show y = σ x by rw [← h, Equiv.apply_symm_apply]]
  · simp [h, show y ≠ σ x from fun hy ↦ h (by rw [hy, Equiv.symm_apply_apply])]

/-- **Generalized monomial-permutation orbit decomposition**: for finite `α`, `σ^(p^k) = 1`, and
monomial `M` (`M^(p^k) = 1`, `M e_x = c x • e_{σ x}`, `c x ≠ 0`) in char `p`, `d * blockCount M d`
counts elements of minimal period `d`. -/
theorem blockCount_monomial_perm {α : Type*} [Fintype α] [DecidableEq α] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    (σ : Equiv.Perm α) (hσ : σ ^ (p ^ k) = 1) (M : Module.End K (α → K)) (hM_pow : M ^ (p ^ k) = 1)
    (c : α → K) (hc : ∀ x, c x ≠ 0) (hM : ∀ x, M (Pi.single x 1) = c x • Pi.single (σ x) 1) (d : ℕ) :
    d * blockCount M d = (Finset.univ.filter fun x : α ↦ 0 < d ∧ (σ ^ d) x = x ∧ ∀ t : Fin d, 0 < t.1 → (σ ^ t.1) x ≠ x).card := by
  classical
  have hp : p.Prime := Fact.out; have hq_pos : 0 < p ^ k := pow_pos hp.pos k
  have hM_coord : ∀ (v : α → K) (x : α), M v x = c (σ.symm x) * v (σ.symm x) := fun v x ↦ by
    conv_lhs => rw [pi_eq_sum_single v, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (σ.symm x)]
    · rw [map_smul, hM, Pi.smul_apply, Pi.smul_apply, Equiv.apply_symm_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    · intro i _ hne; rw [map_smul, hM, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne (fun h ↦ hne (by rw [h, Equiv.symm_apply_apply])), smul_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let rel := permOrbitSetoid hq_pos σ hσ; let Orb := Quotient rel; letI : Fintype Orb := Quotient.fintype rel
  have hrel_pow : ∀ (n : ℕ) (x : α), Quotient.mk rel ((σ ^ n) x) = Quotient.mk rel x := fun n x ↦ (@Quotient.sound α rel x ((σ ^ n) x) ⟨n, rfl⟩).symm
  choose m _ hm_dvd hm_fix hm_min hm_mod using fun o : Orb ↦ minPeriod_spec hq_pos σ hσ o.out
  choose j hj_le hmj using fun o : Orb ↦ (Nat.dvd_prime_pow hp).mp (hm_dvd o)
  have hpos : ∀ o, 0 < p ^ j o := fun o ↦ pow_pos hp.pos (j o)
  have hfix : ∀ o, (σ ^ p ^ j o) o.out = o.out := fun o ↦ hmj o ▸ hm_fix o
  have hmin : ∀ o t, 0 < t → t < p ^ j o → (σ ^ t) o.out ≠ o.out := fun o ↦ hmj o ▸ hm_min o
  have hmod : ∀ o n, (σ ^ n) o.out = (σ ^ (n % p ^ j o)) o.out := fun o ↦ hmj o ▸ hm_mod o
  let orbEquiv : (Σ o : Orb, ZMod (p ^ j o)) ≃ α := Equiv.ofBijective (fun s ↦ (σ ^ s.2.val) s.1.out)
    ⟨fun ⟨o₁, a⟩ ⟨o₂, b⟩ hab ↦ by
      have ho : o₁ = o₂ := by
        rw [← Quotient.out_eq o₁, ← hrel_pow a.val o₁.out, hab, hrel_pow, Quotient.out_eq]
      subst ho; refine Sigma.ext rfl (heq_of_eq <| Classical.byContradiction fun hne ↦ ?_)
      have hdiff : ∀ u v : ZMod (p ^ j o₁), u.val < v.val → (σ ^ u.val) o₁.out = (σ ^ v.val) o₁.out → False := fun u v huv heq ↦ by
        have hlt := v.val_lt; have := congrArg (σ ^ u.val).symm heq
        rw [show v.val = u.val + (v.val - u.val) by omega, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
        exact hmin o₁ (v.val - u.val) (by omega) (by omega) this.symm
      rcases lt_or_gt_of_ne (fun h ↦ hne (by rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h])) with h | h
      · exact hdiff a b h hab
      · exact hdiff b a h hab.symm,
     fun x ↦ by
      let o := Quotient.mk rel x; obtain ⟨n, hn⟩ := Quotient.exact (Quotient.out_eq o : Quotient.mk rel o.out = Quotient.mk rel x)
      exact ⟨⟨o, (n : ZMod (p ^ j o))⟩, by change (σ ^ (n : ZMod (p ^ j o)).val) o.out = x; rw [ZMod.val_natCast, ← hmod o n, hn]⟩⟩
  let w (o : Orb) : ℕ → K := Nat.rec 1 fun n acc ↦ acc * c ((σ ^ n) o.out)
  have hw_ne : ∀ o n, w o n ≠ 0 := fun o n ↦ by induction n with | zero => exact one_ne_zero | succ n ih => exact mul_ne_zero ih (hc _)
  have hM_pow_s : ∀ o n, (M ^ n) (Pi.single o.out 1) = w o n • Pi.single ((σ ^ n) o.out) 1 := fun o n ↦ by
    induction n with
    | zero => simp [w]
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hM, smul_smul, ← Equiv.Perm.mul_apply, ← pow_succ']; rfl
  have hwm : ∀ o, w o (p ^ j o) = 1 := fun o ↦ by
    have hmr : ∀ r, (M ^ (p ^ j o * r)) (Pi.single o.out 1) = w o (p ^ j o) ^ r • Pi.single o.out 1 := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.mul_succ, add_comm, pow_add, Module.End.mul_apply, ih, map_smul, hM_pow_s, hfix o, smul_smul, pow_succ]
    have h1 := congrFun (hmr (p ^ (k - j o))) o.out
    rw [← pow_add, Nat.add_sub_cancel' (hj_le o), hM_pow, Module.End.one_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    exact sub_eq_zero.mp (pow_eq_zero (n := p ^ (k - j o)) <| by rw [sub_pow_char_pow_of_commute p (k - j o) (Commute.one_right _), one_pow, ← h1, sub_self])
  let gAt (g : ∀ o : Orb, ZMod (p ^ j o) → K) (s : Σ o : Orb, ZMod (p ^ j o)) : K := w s.1 s.2.val * g s.1 s.2
  let eAll : (∀ o : Orb, ZMod (p ^ j o) → K) ≃ₗ[K] (α → K) :=
    { toFun := fun g x ↦ gAt g (orbEquiv.symm x), invFun := fun f o a ↦ (w o a.val)⁻¹ * f (orbEquiv ⟨o, a⟩)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [gAt, mul_add]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [gAt, smul_eq_mul]; ring
      left_inv := fun g ↦ funext fun o ↦ funext fun a ↦ by
        change (w o a.val)⁻¹ * gAt g (orbEquiv.symm (orbEquiv ⟨o, a⟩)) = g o a; rw [orbEquiv.symm_apply_apply]; exact inv_mul_cancel_left₀ (hw_ne o _) _
      right_inv := fun f ↦ funext fun x ↦ by
        obtain ⟨⟨o, a⟩, rfl⟩ := orbEquiv.surjective x; change gAt _ (orbEquiv.symm (orbEquiv ⟨o, a⟩)) = _
        rw [orbEquiv.symm_apply_apply]; exact mul_inv_cancel_left₀ (hw_ne o _) _ }
  have heAll : ∀ g, eAll (LinearMap.piMap (fun o ↦ cycOp K (p ^ j o)) g) = M (eAll g) := fun g ↦ funext fun x ↦ by
    obtain ⟨⟨o, a⟩, rfl⟩ := orbEquiv.surjective x
    have hprev : σ.symm (orbEquiv ⟨o, a⟩) = orbEquiv ⟨o, a - 1⟩ := by
      apply σ.injective; rw [Equiv.apply_symm_apply]; change (σ ^ a.val) o.out = σ ((σ ^ (a - 1).val) o.out)
      rw [← Equiv.Perm.mul_apply, ← pow_succ', zmod_sub_one_val]; have ha_lt := a.val_lt
      by_cases ha0 : a.val = 0
      · rw [if_pos ha0, ha0, Nat.sub_add_cancel (hpos o), hfix o]; simp
      · rw [if_neg ha0, Nat.sub_add_cancel (by omega)]
    have hw_step : w o (a - 1).val * c (orbEquiv ⟨o, a - 1⟩) = w o a.val := by
      change w o ((a - 1).val + 1) = w o a.val; rw [zmod_sub_one_val]; have ha_lt := a.val_lt
      split_ifs with ha0
      · rw [Nat.sub_add_cancel (hpos o), hwm o, ha0]; rfl
      · rw [Nat.sub_add_cancel (by omega)]
    rw [hM_coord, hprev]
    change gAt (LinearMap.piMap (fun o ↦ cycOp K (p ^ j o)) g) (orbEquiv.symm (orbEquiv ⟨o, a⟩)) = c (orbEquiv ⟨o, a - 1⟩) * gAt g (orbEquiv.symm (orbEquiv ⟨o, a - 1⟩))
    rw [orbEquiv.symm_apply_apply, orbEquiv.symm_apply_apply]
    change w o a.val * g o (a - 1) = c (orbEquiv ⟨o, a - 1⟩) * (w o (a - 1).val * g o (a - 1))
    linear_combination -(g o (a - 1)) * hw_step
  rw [← blockCount_conj _ M eAll heAll d, blockCount_piMap, Finset.mul_sum, Finset.card_filter, ← Equiv.sum_comp orbEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun o _ ↦ ?_; rw [blockCount_cycOp p (j o) d]
  have hP : ∀ a : ZMod (p ^ j o), (0 < d ∧ (σ ^ d) (orbEquiv ⟨o, a⟩) = orbEquiv ⟨o, a⟩ ∧ ∀ t : Fin d, 0 < t.1 → (σ ^ t.1) (orbEquiv ⟨o, a⟩) ≠ orbEquiv ⟨o, a⟩) ↔ d = p ^ j o := fun a ↦ by
    have hiff : ∀ t, (σ ^ t) ((σ ^ a.val) o.out) = (σ ^ a.val) o.out ↔ (σ ^ t) o.out = o.out := fun t ↦ by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm t _, pow_add, Equiv.Perm.mul_apply]; exact (σ ^ a.val).injective.eq_iff
    constructor
    · rintro ⟨hd0, hfx, hmn⟩; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin o d hd0 hlt ((hiff d).mp hfx)
      · exact hmn ⟨p ^ j o, hgt⟩ (hpos o) ((hiff (p ^ j o)).mpr (hfix o))
    · rintro rfl; exact ⟨hpos o, (hiff (p ^ j o)).mpr (hfix o), fun t ht h ↦ hmin o t.1 ht t.2 ((hiff t.1).mp h)⟩
  simp_rw [hP]; rw [Finset.sum_const, Finset.card_univ, ZMod.card (p ^ j o), smul_eq_mul]; split_ifs with h <;> simp [h]

theorem permOp_free_of_free_action {α : Type*} [Fintype α] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    (σ : Equiv.Perm α) (hσ : σ ^ (p ^ k) = 1) (hfree : ∀ x : α, ∀ t : Fin (p ^ k), 0 < t.1 → (σ ^ t.1) x ≠ x) :
    (permOp K σ - 1) ^ (p ^ k) = 0 ∧ ∀ c, c ≠ p ^ k → blockCount (permOp K σ) c = 0 := by
  classical
  have hpow : (permOp K σ - 1) ^ (p ^ k) = 0 := by rw [sub_one_pow_prime_pow p _ k, permOp_pow, hσ, permOp_one, sub_self]
  refine ⟨hpow, fun c hc ↦ ?_⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · simp
  · by_cases hlt : c < p ^ k
    · have h := blockCount_monomial_perm (K := K) p k σ hσ (permOp K σ) (by rw [permOp_pow, hσ, permOp_one])
        (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun x ↦ by rw [one_smul]; exact permOp_single σ x 1) c
      have hemp : (Finset.univ.filter fun x : α ↦ 0 < c ∧ (σ ^ c) x = x ∧ ∀ t : Fin c, 0 < t.1 → (σ ^ t.1) x ≠ x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x _ ⟨_, hfix, _⟩ ↦ hfree x ⟨c, hlt⟩ hc0 hfix
      rw [hemp, Finset.card_empty] at h; exact (mul_eq_zero.mp h).resolve_left hc0.ne'
    · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hpow (by omega)

/-- Induced permutation on `{α : β → Fin b // ∑ x, (α x).1 = k}` from `σ : Equiv.Perm β`. -/
def monIdxPermOn {β : Type*} [Fintype β] (b k : ℕ) (σ : Equiv.Perm β) :
    Equiv.Perm {α : β → Fin b // ∑ x : β, (α x).1 = k} where
  toFun α := ⟨fun x ↦ α.1 (σ.symm x), (Fintype.sum_equiv σ.symm _ (fun x ↦ (α.1 x).1) fun _ ↦ rfl).trans α.2⟩
  invFun α := ⟨fun x ↦ α.1 (σ x), (Fintype.sum_equiv σ _ (fun x ↦ (α.1 x).1) fun _ ↦ rfl).trans α.2⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| funext fun _ ↦ by simp
@[simp] theorem monIdxPermOn_apply {β : Type*} [Fintype β] (b k : ℕ) (σ : Equiv.Perm β)
    (α : {α : β → Fin b // ∑ x : β, (α x).1 = k}) (x : β) : (monIdxPermOn b k σ α).1 x = α.1 (σ.symm x) := rfl
theorem monIdxPermOn_pow {β : Type*} [Fintype β] (b k : ℕ) (σ : Equiv.Perm β) (t : ℕ)
    (α : {α : β → Fin b // ∑ x : β, (α x).1 = k}) (x : β) : ((monIdxPermOn b k σ ^ t) α).1 x = α.1 ((σ ^ t).symm x) := by
  induction t generalizing x with
  | zero => simp [Equiv.Perm.one_def]
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, monIdxPermOn_apply, ih, pow_succ', Equiv.Perm.mul_def, Equiv.symm_trans_apply]

end PermOrbit

/-! ### 3. Cyclic orbit induction and twisted shifts -/

section CyclicInduction

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

@[expose] def cyclicShift (K : Type*) [Field K] (n : ℕ) [NeZero n] : Module.End K (Fin n → K) :=
  { toFun := fun v i ↦ v (i - 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem cyclicShift_apply (n : ℕ) [NeZero n] (v : Fin n → K) (i : Fin n) : cyclicShift K n v i = v (i - 1) := rfl

@[expose] def twistedShift (n : ℕ) [NeZero n] (f : Module.End K M) : Module.End K (Fin n → M) :=
  { toFun := fun w i ↦ if i = 0 then (f ^ n) (w ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) else w ⟨i.1 - 1, by omega⟩
    map_add' := fun _ _ ↦ funext fun i ↦ by by_cases h : i = 0 <;> simp [h]
    map_smul' := fun _ _ ↦ funext fun i ↦ by by_cases h : i = 0 <;> simp [h] }
@[simp] theorem twistedShift_apply (n : ℕ) [NeZero n] (f : Module.End K M) (w : Fin n → M) (i : Fin n) :
    twistedShift n f w i = if i = 0 then (f ^ n) (w ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) else w ⟨i.1 - 1, by omega⟩ := rfl

@[expose] def twistedCyclicOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module K W] (A : Fin p → Module.End K W) : Module.End K (Fin p → W) :=
  { toFun := fun w i ↦ A i (w ((cycPerm p (Fact.out : p.Prime).pos).symm i))
    map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
@[simp] theorem twistedCyclicOp_apply (p : ℕ) [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module K W]
    (A : Fin p → Module.End K W) (w : Fin p → W) (i : Fin p) :
    twistedCyclicOp K p A w i = A i (w ((cycPerm p (Fact.out : p.Prime).pos).symm i)) := rfl

@[expose] def cyclicIndOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module K W] (f : Module.End K W) : Module.End K (Fin p → W) :=
  twistedCyclicOp K p fun i ↦ if i.1 = 0 then f else 1

@[simp] theorem cyclicIndOp_apply (p : ℕ) [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module K W]
    (f : Module.End K W) (w : Fin p → W) (i : Fin p) :
    cyclicIndOp K p f w i = if h : i.1 = 0 then f (w ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩) else w ⟨i.1 - 1, by omega⟩ := by
  have hp : p.Prime := Fact.out; change (if i.1 = 0 then f else 1) (w ((cycPerm p hp.pos).symm i)) = _
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte, ↓reduceDIte]; exact congrArg (f ∘ w) (Fin.ext (by rw [cycPerm_symm_val, if_pos hi]))
  · simp only [hi, ↓reduceIte, ↓reduceDIte, Module.End.one_apply]; exact congrArg w (Fin.ext (by rw [cycPerm_symm_val, if_neg hi]))

theorem cyclicIndOp_sub_one_pow_mul (p : ℕ) [Fact p.Prime] [CharP K p] {W : Type*}
    [AddCommGroup W] [Module K W] (f : Module.End K W) (k : ℕ) (w : Fin p → W) (i : Fin p) :
    ((cyclicIndOp K p f - 1) ^ (p * k)) w i = ((f - 1) ^ k) (w i) := by
  have hp1 : ∀ (u : Fin p → W) j, ((cyclicIndOp K p f - 1) ^ p) u j = (f - 1) (u j) := fun u j ↦ by
    have hle : ∀ t ≤ p, ∀ (v : Fin p → W) l, (cyclicIndOp K p f ^ t) v l =
        if h : l.1 < t then f (v ⟨l.1 + p - t, by omega⟩) else v ⟨l.1 - t, by omega⟩ := fun t ↦ by
      induction t with
      | zero => intro _ _; simp
      | succ t ih =>
        intro ht v l; rw [pow_succ', Module.End.mul_apply, cyclicIndOp_apply]
        by_cases hl0 : l.1 = 0
        · simp only [hl0, ↓reduceDIte, ih (by omega), show ¬ p - 1 < t by omega, Nat.succ_pos]; congr 2; exact Fin.ext (by dsimp; omega)
        · simp only [hl0, ↓reduceDIte, ih (by omega)]
          by_cases hlt : l.1 < t + 1
          · simp only [hlt, show l.1 - 1 < t by omega, ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega)
          · simp only [hlt, show ¬ l.1 - 1 < t by omega, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
    have h1 := sub_one_pow_prime_pow (K := K) p (cyclicIndOp K p f) 1
    rw [pow_one] at h1; rw [h1]; change (cyclicIndOp K p f ^ p) u j - u j = f (u j) - u j; rw [hle p le_rfl u j]; simp [j.2]
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, Module.End.mul_apply, ih, hp1, pow_succ, Module.End.mul_apply]

theorem blockCount_cyclicIndOp (p : ℕ) [Fact p.Prime] [CharP K p] {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {f : Module.End K W} (hf : IsUnipotent f) :
    (∀ c, ¬ p ∣ c → blockCount (cyclicIndOp K p f) c = 0) ∧ (∀ d, 1 ≤ d → blockCount (cyclicIndOp K p f) (p * d) = blockCount f d) := by
  classical
  have hp : p.Prime := Fact.out
  have hJ : ∀ {d : ℕ}, 1 ≤ d → ∀ c, blockCount (cyclicIndOp K p (jordanBlock K d)) c = if c = p * d then 1 else 0 := fun {d} hd c ↦ by
    let u := cyclicIndOp K p (jordanBlock K d)
    have hunip : IsUnipotent u := ⟨p * d, LinearMap.ext fun w ↦ funext fun i ↦ by rw [cyclicIndOp_sub_one_pow_mul p, jordanBlock_sub_one, shift_pow_self]; rfl⟩
    have hconst : ∀ w ∈ LinearMap.ker (u - 1), ∀ (n : ℕ) (hn : n < p), w ⟨n, hn⟩ = w ⟨0, hp.pos⟩ := fun w hw n ↦ by
      have hfix : ∀ l, u w l = w l := fun l ↦ sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hw) l)
      induction n with
      | zero => intro _; rfl
      | succ n ih => intro hn; have hs := hfix ⟨n + 1, hn⟩; rw [show u w ⟨n + 1, hn⟩ = w ⟨n, by omega⟩ by simp [u]] at hs; exact hs.symm.trans (ih (by omega))
    have hker : finrank K (LinearMap.ker (u - 1)) = 1 := by
      let eK : LinearMap.ker (u - 1) ≃ₗ[K] LinearMap.ker (jordanBlock K d - 1) :=
        { toFun := fun ⟨w, hw⟩ ↦ ⟨w ⟨0, hp.pos⟩, by
            have h0 : u w ⟨0, hp.pos⟩ = w ⟨0, hp.pos⟩ := sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hw) ⟨0, hp.pos⟩)
            simp only [u, cyclicIndOp_apply, ↓reduceDIte, hconst w hw (p - 1) (by omega)] at h0
            rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, h0, sub_self]⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨fun _ ↦ v, by
            have hv' : jordanBlock K d v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
            rw [LinearMap.mem_ker]; funext i; simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, Pi.zero_apply, u, cyclicIndOp_apply]
            by_cases hi : i.1 = 0 <;> simp [hi, hv']⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl
          left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| funext fun ⟨n, hn⟩ ↦ (hconst w hw n hn).symm }
      have hrn := LinearMap.finrank_range_add_finrank_ker (jordanBlock K d - 1)
      have hr1 : finrank K (LinearMap.range (jordanBlock K d - 1)) = d - 1 := by simpa [rankSeq] using rankSeq_jordanBlock K d 1
      rw [hr1, finrank_fin_fun] at hrn; rw [eK.finrank_eq]; omega
    rw [blockCount_eq_single_of_finrank_ker_eq_one hunip hker c, Module.finrank_pi_fintype]; simp
  obtain ⟨r, d, eW, hpos, heW, _⟩ := exists_piMap_jordanBlock hf
  let eAll : (Fin p → W) ≃ₗ[K] (∀ j : Fin r, Fin p → Fin (d j) → K) :=
    { toFun := fun w j i ↦ eW (w i) j, invFun := fun v i ↦ eW.symm (fun j ↦ v j i)
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [map_smul]
      left_inv := fun w ↦ funext fun i ↦ eW.symm_apply_apply (w i)
      right_inv := fun v ↦ funext fun j ↦ funext fun i ↦ congrFun (eW.apply_symm_apply (fun l ↦ v l i)) j }
  have hconj : ∀ w, eAll (cyclicIndOp K p f w) = LinearMap.piMap (fun j ↦ cyclicIndOp K p (jordanBlock K (d j))) (eAll w) := fun w ↦ funext fun j ↦ funext fun i ↦ by
    simp only [eAll, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.piMap_apply, cyclicIndOp_apply]
    by_cases h : i.1 = 0 <;> simp [h, heW]
  refine ⟨fun c hc ↦ ?_, fun m _ ↦ ?_⟩
  · rw [blockCount_conj _ _ eAll hconj c, blockCount_piMap]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hJ (hpos j) c]; simp [show c ≠ p * d j from fun h ↦ hc (h ▸ dvd_mul_right p (d j))]
  · rw [blockCount_conj _ _ eAll hconj (p * m), blockCount_piMap, blockCount_conj f _ eW heW m, blockCount_piMap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hJ (hpos j) (p * m), blockCount_jordanBlock K (hpos j) m]
    by_cases h : m = d j
    · simp [h]
    · simp [h, show p * m ≠ p * d j from fun heq ↦ h (Nat.mul_left_cancel hp.pos heq)]

theorem inIp_of_cyclic_pieces (p : ℕ) [Fact p.Prime] [CharP K p] {V W₀ : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W₀] [Module K W₀] [FiniteDimensional K W₀] {u : Module.End K V}
    {h : Module.End K W₀} (hh : IsUnipotent h) (e : V ≃ₗ[K] (Fin p → W₀)) (he : ∀ v, e (u v) = cyclicIndOp K p h (e v)) : InIp p u := fun c hc ↦ by
  rw [blockCount_conj u (cyclicIndOp K p h) e he c]; exact (blockCount_cyclicIndOp p hh).1 c hc

@[expose] def prefixProd {p : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
    (A : Fin p → Module.End K W) : ∀ k, k < p → Module.End K W
  | 0, _ => 1
  | k + 1, hk => A ⟨k + 1, hk⟩ * prefixProd A k (by omega)

theorem twistedCyclicOp_conj_cyclicIndOp (p : ℕ) [Fact p.Prime] {W : Type*} [AddCommGroup W] [Module K W]
    (A Ainv : Fin p → Module.End K W) (hAI : ∀ i, A i * Ainv i = 1) (hIA : ∀ i, Ainv i * A i = 1) :
    ∃ e : (Fin p → W) ≃ₗ[K] (Fin p → W), ∀ w, e (twistedCyclicOp K p A w) =
      cyclicIndOp K p (A ⟨0, (Fact.out : p.Prime).pos⟩ * prefixProd A (p - 1) (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)) (e w) := by
  have hp : p.Prime := Fact.out
  have hmul : ∀ k (hk : k < p), prefixProd A k hk * prefixProdInv Ainv k hk = 1 := fun k ↦ by
    induction k with
    | zero => intro _; simp [prefixProd, prefixProdInv]
    | succ k ih => intro hk; simp only [prefixProd, prefixProdInv]; rw [mul_assoc, ← mul_assoc (prefixProd A k (by omega)), ih (by omega), one_mul, hAI]
  have himul : ∀ k (hk : k < p), prefixProdInv Ainv k hk * prefixProd A k hk = 1 := fun k ↦ by
    induction k with
    | zero => intro _; simp [prefixProd, prefixProdInv]
    | succ k ih => intro hk; simp only [prefixProd, prefixProdInv]; rw [mul_assoc, ← mul_assoc (Ainv ⟨k + 1, hk⟩), hIA, one_mul, ih (by omega)]
  let e : (Fin p → W) ≃ₗ[K] (Fin p → W) :=
    { toFun := fun w i ↦ prefixProdInv Ainv i.1 i.2 (w i), invFun := fun w i ↦ prefixProd A i.1 i.2 (w i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _
      left_inv := fun w ↦ funext fun i ↦ by change (prefixProd A i.1 i.2 * prefixProdInv Ainv i.1 i.2) (w i) = w i; rw [hmul]; rfl
      right_inv := fun w ↦ funext fun i ↦ by change (prefixProdInv Ainv i.1 i.2 * prefixProd A i.1 i.2) (w i) = w i; rw [himul]; rfl }
  refine ⟨e, fun w ↦ funext fun ⟨n, hn⟩ ↦ ?_⟩
  cases n with
  | zero =>
    have hs0 : (cycPerm p hp.pos).symm ⟨0, hn⟩ = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := Fin.ext (by simp [cycPerm_symm_val])
    rw [cyclicIndOp_apply]; simp only [↓reduceDIte]
    change prefixProdInv Ainv 0 hn (A ⟨0, hn⟩ (w ((cycPerm p hp.pos).symm ⟨0, hn⟩))) = (A ⟨0, _⟩ * prefixProd A (p - 1) _) (prefixProdInv Ainv (p - 1) _ (w ⟨p - 1, _⟩))
    rw [hs0]; simp only [prefixProdInv, Module.End.one_apply, Module.End.mul_apply]; rw [← Module.End.mul_apply (prefixProd A (p - 1) _), hmul, Module.End.one_apply]
  | succ k =>
    have hsk : (cycPerm p hp.pos).symm ⟨k + 1, hn⟩ = ⟨k, by omega⟩ := Fin.ext (by simp [cycPerm_symm_val])
    rw [cyclicIndOp_apply]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    change prefixProdInv Ainv (k + 1) hn (A ⟨k + 1, hn⟩ (w ((cycPerm p hp.pos).symm ⟨k + 1, hn⟩))) = prefixProdInv Ainv k (by omega) (w ⟨k, by omega⟩)
    rw [hsk]; simp only [prefixProdInv, Module.End.mul_apply]; rw [← Module.End.mul_apply (Ainv ⟨k + 1, hn⟩), hIA, Module.End.one_apply]

theorem inIp_of_twistedCyclicOp (p : ℕ) [Fact p.Prime] [CharP K p] {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] {u : Module.End K V}
    (hu : IsUnipotent u) (A : Fin p → Module.End K W) (e : V ≃ₗ[K] (Fin p → W)) (he : ∀ v, e (u v) = twistedCyclicOp K p A (e v)) : InIp p u := by
  classical
  have hp : p.Prime := Fact.out; obtain ⟨U, hU⟩ := isUnit_of_isUnipotent hu
  have hu_inj : Function.Injective u := fun _ _ hxy ↦ by
    have := congrArg ((U⁻¹ : (Module.End K V)ˣ) : Module.End K V) (by rwa [← hU] at hxy); simpa [← Module.End.mul_apply] using this
  have htw_inj : Function.Injective (twistedCyclicOp K p A) := fun _ _ hEq ↦
    e.symm.injective <| hu_inj <| e.injective <| by rw [he, he, e.apply_symm_apply, e.apply_symm_apply, hEq]
  have hA_bij : ∀ i : Fin p, Function.Bijective (A i) := fun i ↦ by
    have hinj : Function.Injective (A i) := fun x y hxy ↦ by
      let σ := cycPerm p hp.pos
      have htw : twistedCyclicOp K p A (Pi.single (σ.symm i) x) = twistedCyclicOp K p A (Pi.single (σ.symm i) y) := funext fun j ↦ by
        simp only [twistedCyclicOp_apply]; by_cases hj : j = i
        · subst hj; simp [σ, hxy]
        · simp [σ, Pi.single_eq_of_ne (fun h ↦ hj (σ.symm.injective h))]
      simpa using congrFun (htw_inj htw) (σ.symm i)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Ainv : Fin p → Module.End K W := fun i ↦ (LinearEquiv.ofBijective (A i) (hA_bij i)).symm
  obtain ⟨etw, hetw⟩ := twistedCyclicOp_conj_cyclicIndOp p A Ainv
    (fun i ↦ LinearMap.ext fun w ↦ (LinearEquiv.ofBijective (A i) (hA_bij i)).apply_symm_apply w)
    (fun i ↦ LinearMap.ext fun w ↦ (LinearEquiv.ofBijective (A i) (hA_bij i)).symm_apply_apply w)
  let M₀ := A ⟨0, hp.pos⟩ * prefixProd A (p - 1) (Nat.sub_lt hp.pos Nat.one_pos)
  have heAll : ∀ v, (e.trans etw) (u v) = cyclicIndOp K p M₀ ((e.trans etw) v) := fun v ↦ by simp only [LinearEquiv.trans_apply, he, hetw, M₀]
  obtain ⟨N, hN⟩ := isUnipotent_conj (e.trans etw) heAll hu
  exact inIp_of_cyclic_pieces p ⟨N, LinearMap.ext fun x ↦ by
    have h0 : ((cyclicIndOp K p M₀ - 1) ^ (p * N)) (fun _ ↦ x) ⟨0, hp.pos⟩ = 0 := by rw [mul_comm, pow_mul, hN, zero_pow hp.ne_zero]; rfl
    rwa [cyclicIndOp_sub_one_pow_mul p] at h0⟩ (e.trans etw) heAll

end CyclicInduction

/-! ### 4. Coordinate and function-tensor combinators -/

section CoordCombinators

variable {K : Type*} [Field K]

def prodFunOp {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (f : Module.End K (A → K)) (g : Module.End K (B → K)) : Module.End K ((A × B) → K) :=
  { toFun := fun v ab ↦ ∑ x : A, ∑ y : B, f (Pi.single x 1) ab.1 * g (Pi.single y 1) ab.2 * v (x, y)
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
@[simp] theorem prodFunOp_apply {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (f : Module.End K (A → K)) (g : Module.End K (B → K)) (v : (A × B) → K) (ab : A × B) :
    prodFunOp f g v ab = ∑ x : A, ∑ y : B, f (Pi.single x 1) ab.1 * g (Pi.single y 1) ab.2 * v (x, y) := rfl

noncomputable def prodFunEquivTensor (K : Type*) [Field K] (A B : Type*) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    ((A × B) → K) ≃ₗ[K] ((A → K) ⊗[K] (B → K)) :=
  ({ toFun := fun v b a ↦ v (a, b), invFun := fun w p ↦ w p.2 p.1
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
    ((A × B) → K) ≃ₗ[K] (B → A → K)).trans (TensorProduct.piScalarRight K K (A → K) B).symm

theorem prodFunEquivTensor_map {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (f : Module.End K (A → K)) (g : Module.End K (B → K)) (v : (A × B) → K) :
    prodFunEquivTensor K A B (prodFunOp f g v) = TensorProduct.map f g (prodFunEquivTensor K A B v) := by
  have hsymm : ∀ z, prodFunOp f g ((prodFunEquivTensor K A B).symm z) = (prodFunEquivTensor K A B).symm (TensorProduct.map f g z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u w =>
      funext ⟨a, b⟩
      have hev : ∀ (u' : A → K) (w' : B → K) (p : A × B), (prodFunEquivTensor K A B).symm (u' ⊗ₜ[K] w') p = w' p.2 * u' p.1 := fun _ _ _ ↦ by simp [prodFunEquivTensor]
      rw [TensorProduct.map_tmul, hev, prodFunOp_apply]; simp_rw [hev]
      have hfu : f u a = ∑ x : A, u x * f (Pi.single x 1) a := by conv_lhs => rw [pi_eq_sum_single u, map_sum]; simp [Finset.sum_apply]
      have hgw : g w b = ∑ y : B, w y * g (Pi.single y 1) b := by conv_lhs => rw [pi_eq_sum_single w, map_sum]; simp [Finset.sum_apply]
      rw [hfu, hgw, Finset.sum_mul_sum, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    | add _ _ hx hy => simp [map_add, hx, hy]
  apply (prodFunEquivTensor K A B).symm.injective; rw [LinearEquiv.symm_apply_apply, ← hsymm, LinearEquiv.symm_apply_apply]

def coordAct {ι : Type*} [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I]
    (j : ι) (f : Module.End K (I → K)) : Module.End K ((ι → I) → K) :=
  { toFun := fun v α ↦ ∑ x : I, f (Pi.single x 1) (α j) * v (Function.update α j x)
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
@[simp] theorem coordAct_apply {ι : Type*} [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I]
    (j : ι) (f : Module.End K (I → K)) (v : (ι → I) → K) (α : ι → I) :
    coordAct j f v α = ∑ x : I, f (Pi.single x 1) (α j) * v (Function.update α j x) := rfl
@[simp] theorem coordAct_zero {ι : Type*} [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I] (j : ι) :
    coordAct (K := K) (I := I) j 0 = 0 := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
@[simp] theorem coordAct_one {ι : Type*} [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I] (j : ι) :
    coordAct (K := K) (I := I) j 1 = 1 := LinearMap.ext fun _ ↦ funext fun α ↦ by
  rw [coordAct_apply, Finset.sum_eq_single (α j)]
  · simp
  · intro _ _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem coordAct_add {ι : Type*} [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I] (j : ι) (a b : Module.End K (I → K)) :
    coordAct j (a + b) = coordAct j a + coordAct j b := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
theorem coordAct_sub {ι : Type*} [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I] (j : ι) (a b : Module.End K (I → K)) :
    coordAct j (a - b) = coordAct j a - coordAct j b := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [sub_mul, Finset.sum_sub_distrib]

theorem coordAct_mul {ι : Type*} [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I] (j : ι) (a b : Module.End K (I → K)) :
    coordAct j (a * b) = coordAct j a * coordAct j b := LinearMap.ext fun v ↦ funext fun α ↦ by
  simp only [coordAct_apply, Module.End.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hab : a (b (Pi.single x 1)) (α j) = ∑ y : I, b (Pi.single x 1) y * a (Pi.single y 1) (α j) := by
    conv_lhs => rw [pi_eq_sum_single (b (Pi.single x 1)), map_sum]; simp [Finset.sum_apply]
  rw [hab, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Function.update_idem, Function.update_self]; ring

theorem coordAct_pow {ι : Type*} [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I] (j : ι) (f : Module.End K (I → K)) (n : ℕ) :
    coordAct j (f ^ n) = coordAct j f ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, coordAct_mul, ih]

theorem coordAct_comm {ι : Type*} [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I]
    {j₁ j₂ : ι} (hne : j₁ ≠ j₂) (f g : Module.End K (I → K)) : Commute (coordAct j₁ f) (coordAct j₂ g) := by
  rw [Commute, SemiconjBy]; refine LinearMap.ext fun _ ↦ funext fun _ ↦ ?_
  simp only [coordAct_apply, Module.End.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Function.update_of_ne hne, Function.update_of_ne hne.symm, Function.update_comm hne]; ring

@[expose] def split0Idx (p : ℕ) (hp : 0 < p) (I : Type*) : (Fin p → I) ≃ I × ({j : Fin p // j ≠ ⟨0, hp⟩} → I) where
  toFun α := (α ⟨0, hp⟩, fun j ↦ α j.1)
  invFun x j := if h : j = ⟨0, hp⟩ then x.1 else x.2 ⟨j, h⟩
  left_inv α := funext fun j ↦ by by_cases h : j = ⟨0, hp⟩; · subst h; simp; · simp [h]
  right_inv _ := Prod.ext (by simp) (funext fun ⟨_, hj⟩ ↦ by simp [hj])

noncomputable def split0Equiv (K : Type*) [Field K] (p : ℕ) (hp : 0 < p) (I : Type*) [Fintype I] [DecidableEq I] :
    ((Fin p → I) → K) ≃ₗ[K] (I → K) ⊗[K] (({j : Fin p // j ≠ ⟨0, hp⟩} → I) → K) :=
  ({ toFun := fun v x ↦ v ((split0Idx p hp I).symm x), invFun := fun w α ↦ w (split0Idx p hp I α)
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
     left_inv := fun v ↦ funext fun α ↦ congrArg v ((split0Idx p hp I).left_inv α)
     right_inv := fun w ↦ funext fun x ↦ congrArg w ((split0Idx p hp I).right_inv x) } :
    ((Fin p → I) → K) ≃ₗ[K] (I × ({j : Fin p // j ≠ ⟨0, hp⟩} → I) → K)).trans (prodFunEquivTensor K I ({j : Fin p // j ≠ ⟨0, hp⟩} → I))

end CoordCombinators

/-! ### 5. Schanuel / Heller shift via rank-nullity -/

section HellerShift

variable {K A F B : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup F] [Module K F] [AddCommGroup B] [Module K B]

theorem free_module_rank_ker_range [FiniteDimensional K F] {fF : Module.End K F} {q : ℕ}
    (hq : (fF - 1) ^ q = 0) (hfree : ∀ c, c ≠ q → blockCount fF c = 0) :
    (∀ k, k ≤ q → rankSeq fF k = (q - k) * blockCount fF q) ∧
    (∀ k, k ≤ q → finrank K (LinearMap.ker ((fF - 1) ^ k)) = k * blockCount fF q) ∧
    (∀ k, k ≤ q → LinearMap.range ((fF - 1) ^ (q - k)) = LinearMap.ker ((fF - 1) ^ k)) := by
  have hrank : ∀ k, k ≤ q → rankSeq fF k = (q - k) * blockCount fF q := fun k _ ↦ by
    rw [rankSeq_eq_sum_blockCount_of_pow_eq_zero hq k]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp
    · rw [Finset.sum_eq_single q (fun c _ hcq ↦ by rw [hfree c hcq, zero_mul]) (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hq0, le_rfl⟩) h), mul_comm]
  have hdim : finrank K F = q * blockCount fF q := by have h0 := hrank 0 (Nat.zero_le q); rwa [rankSeq_zero, Nat.sub_zero] at h0
  have hker : ∀ k, k ≤ q → finrank K (LinearMap.ker ((fF - 1) ^ k)) = k * blockCount fF q := fun k hk ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((fF - 1) ^ k)
    change rankSeq fF k + _ = _ at hrn; rw [hrank k hk, hdim] at hrn
    have := (add_mul (q - k) k (blockCount fF q)).symm; rw [Nat.sub_add_cancel hk] at this; omega
  exact ⟨hrank, hker, fun k hk ↦ Submodule.eq_of_le_of_finrank_eq
    (fun _ ⟨x, hx⟩ ↦ hx ▸ by rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hk, hq, LinearMap.zero_apply])
    (by change rankSeq fF (q - k) = _; rw [hrank (q - k) (Nat.sub_le q k), hker k hk, Nat.sub_sub_self hk])⟩

theorem heller_shift_blockCount [FiniteDimensional K A] [FiniteDimensional K F] [FiniteDimensional K B]
    {fA : Module.End K A} {fF : Module.End K F} {fB : Module.End K B} {q : ℕ} (ι : A →ₗ[K] F) (π : F →ₗ[K] B)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π) (hexact : LinearMap.range ι = LinearMap.ker π)
    (hι_map : ∀ a, ι (fA a) = fF (ι a)) (hπ_map : ∀ x, π (fF x) = fB (π x))
    (hq : (fF - 1) ^ q = 0) (hfree : ∀ c, c ≠ q → blockCount fF c = 0) :
    (∀ j, 1 ≤ j → j < q → blockCount fA j = blockCount fB (q - j)) ∧
    (∀ j, 1 ≤ j → j < q → blockCount fB j = blockCount fA (q - j)) := by
  have hι_pow := pow_sub_one_intertwine ι hι_map; have hπ_pow := pow_sub_one_intertwine π hπ_map
  have hπ_ι : ∀ a, π (ι a) = 0 := fun a ↦ by rw [← LinearMap.mem_ker, ← hexact]; exact ⟨a, rfl⟩
  obtain ⟨hrF, hkerF, hkrF⟩ := free_module_rank_ker_range hq hfree; set m := blockCount fF q
  have hdim_ses : finrank K A + finrank K B = q * m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, ← hexact, LinearMap.finrank_range_of_inj hι_inj] at hrn
    have h0 := hrF 0 (Nat.zero_le q); rw [rankSeq_zero, Nat.sub_zero] at h0; omega
  have hrank_id : ∀ k, k ≤ q → rankSeq fB k + finrank K A = (q - k) * m + rankSeq fA (q - k) := fun k hk ↦ by
    let P : Submodule K F := (LinearMap.ker ((fB - 1) ^ k)).comap π
    have hdimP1 : finrank K P = finrank K (LinearMap.ker ((fB - 1) ^ k)) + finrank K A := by
      let πP := LinearMap.codRestrict (LinearMap.ker ((fB - 1) ^ k)) (π.comp P.subtype) (fun x ↦ x.2)
      have hsurjP : Function.Surjective πP := fun ⟨b, hb⟩ ↦ let ⟨x, hx⟩ := hπ_surj b; ⟨⟨x, by change π x ∈ _; rw [hx]; exact hb⟩, Subtype.ext hx⟩
      have hkerP : finrank K (LinearMap.ker πP) = finrank K A :=
        (LinearEquiv.ofBijective
          (LinearMap.codRestrict _ (LinearMap.codRestrict _ ι fun a ↦ by change π (ι a) ∈ _; rw [hπ_ι a]; exact Submodule.zero_mem _) fun a ↦ Subtype.ext (hπ_ι a))
          ⟨fun _ _ h ↦ hι_inj (congrArg (fun z ↦ z.1.1) h), fun ⟨⟨x, _⟩, hx⟩ ↦ by obtain ⟨a, rfl⟩ : x ∈ LinearMap.range ι := by rw [hexact]; exact congrArg Subtype.val hx; exact ⟨a, rfl⟩⟩).symm.finrank_eq
      have hrn := LinearMap.finrank_range_add_finrank_ker πP; rw [LinearMap.range_eq_top.mpr hsurjP, finrank_top, hkerP] at hrn; omega
    let g : P →ₗ[K] F := ((fF - 1) ^ k).comp P.subtype
    have hker_g : finrank K (LinearMap.ker g) = k * m := by
      rw [← (LinearEquiv.ofBijective
        (LinearMap.codRestrict _ (LinearMap.codRestrict _ (LinearMap.ker ((fF - 1) ^ k)).subtype
          fun x ↦ by change ((fB - 1) ^ k) (π x.1) = 0; rw [← hπ_pow k, LinearMap.mem_ker.mp x.2, map_zero]) fun x ↦ LinearMap.mem_ker.mp x.2)
        ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h), fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩).finrank_eq, hkerF k hk]
    have hkr' := hkrF (q - k) (Nat.sub_le q k); rw [Nat.sub_sub_self hk] at hkr'
    have hrange_g : LinearMap.range g = Submodule.map ι (LinearMap.ker ((fA - 1) ^ (q - k))) := by
      ext y; constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        obtain ⟨a, ha⟩ : ((fF - 1) ^ k) x ∈ LinearMap.range ι := by rw [hexact]; change π (((fF - 1) ^ k) x) = 0; rw [hπ_pow k]; exact hx
        refine ⟨a, ?_, ha⟩; rw [LinearMap.mem_ker]; apply hι_inj; rw [hι_pow (q - k), ha, map_zero]
        exact LinearMap.mem_ker.mp (by rw [← hkr']; exact ⟨x, rfl⟩)
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨x, hx⟩ : ι a ∈ LinearMap.range ((fF - 1) ^ k) := by rw [hkr', LinearMap.mem_ker, ← hι_pow (q - k), LinearMap.mem_ker.mp ha, map_zero]
        exact ⟨⟨x, by change ((fB - 1) ^ k) (π x) = 0; rw [← hπ_pow k, hx, hπ_ι a]⟩, hx⟩
    have hrn_g := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange_g, (Submodule.equivMapOfInjective ι hι_inj _).symm.finrank_eq, hker_g, hdimP1] at hrn_g
    have hrnA := LinearMap.finrank_range_add_finrank_ker ((fA - 1) ^ (q - k))
    have hrnB := LinearMap.finrank_range_add_finrank_ker ((fB - 1) ^ k)
    change rankSeq fA (q - k) + _ = _ at hrnA; change rankSeq fB k + _ = _ at hrnB
    have := (add_mul (q - k) k m).symm; rw [Nat.sub_add_cancel hk] at this; omega
  have hmain : ∀ j, 1 ≤ j → j < q → blockCount fB j = blockCount fA (q - j) := fun j hj1 hjq ↦ by
    have h1 := hrank_id (j - 1) (by omega); have h2 := hrank_id j (by omega); have h3 := hrank_id (j + 1) (by omega)
    have hm1 : (q - (j - 1)) * m = (q - j - 1) * m + 2 * m := by rw [show q - (j - 1) = (q - j - 1) + 2 by omega, add_mul]
    have hm2 : (q - j) * m = (q - j - 1) * m + m := by rw [show q - j = (q - j - 1) + 1 by omega, add_mul, one_mul]
    rw [hm1, show q - (j - 1) = q - j + 1 by omega] at h1; rw [hm2] at h2; rw [show q - (j + 1) = q - j - 1 by omega] at h3
    have := rankSeq_antitone fB (by omega : j - 1 ≤ j); have := rankSeq_succ_le fB j
    have := rankSeq_antitone fA (by omega : q - j - 1 ≤ q - j); have := rankSeq_succ_le fA (q - j)
    simp only [blockCount]; omega
  refine ⟨fun j hj1 hjq ↦ ?_, hmain⟩; have h := hmain (q - j) (by omega) (by omega); rw [Nat.sub_sub_self (by omega)] at h; exact h.symm

end HellerShift

end

end JordanCore
