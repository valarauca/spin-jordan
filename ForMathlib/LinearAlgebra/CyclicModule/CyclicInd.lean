/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.RegularNorm
import ForMathlib.LinearAlgebra.End.JordanBlock
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cyclic Induction Endomorphisms, Bottom Layers, and Jordan-Block Identification

Basis-free cyclic induction `Module.End.cyclicInd` on `Fin n → M` over `[Semiring R]`, its
binomial-vanishing power laws and nilpotency closure, exact `BottomLayer` vanishing and
identification over arbitrary `[Ring R]`, and the exact ring-level Jordan-block equivalence
`cyclicIndUnipEquiv : cyclicInd n (JordanBlock.unip R e) ≃ₗ[R] JordanBlock.unip R (n * e)`.
-/

open LinearMap

/-- Explicit value of `(finRotate n).symm i`. -/
theorem finRotate_symm_apply_eq {n : ℕ} (i : Fin n) :
    (finRotate n).symm i =
      if h : i.1 = 0 then ⟨n - 1, by omega⟩
      else ⟨i.1 - 1, by omega⟩ := by
  rw [Equiv.symm_apply_eq]
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hi := i.2
    split_ifs with h
    · apply Fin.ext
      rw [finRotate_apply, Fin.val_add_one,
        ite_eq_left (Fin.ext (by dsimp) : (⟨m + 1 - 1, _⟩ : Fin (m + 1)) = Fin.last m)]
      exact h
    · apply Fin.ext
      rw [finRotate_apply, Fin.val_add_one, ite_eq_right fun heq => by
        have := congrArg Fin.val heq
        simp at this
        omega]
      dsimp
      omega

theorem finRotate_symm_val_add_one_iff {n : ℕ} (i : Fin n) :
    ((finRotate n).symm i).1 + 1 = n ↔ i.1 = 0 := by
  rw [finRotate_symm_apply_eq]
  split_ifs with h
  · exact iff_of_true (Nat.sub_add_cancel (by omega)) h
  · exact iff_of_false (show i.1 - 1 + 1 ≠ n by omega) h

theorem finRotate_pow_self (n : ℕ) : finRotate n ^ n = 1 := by
  cases n with
  | zero => exact Equiv.ext fun i => Fin.elim0 i
  | succ m =>
    have hadd : ∀ (t : ℕ) (i : Fin (m + 1)),
        (finRotate (m + 1) ^ t) i = i + Fin.ofNat (m + 1) t :=
      Nat.rec (fun _ => by simp) fun t ih i => by
        rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, ih, add_assoc]
        exact congrArg (i + ·) (Fin.ext <| by simp [Fin.val_add, Nat.add_mod])
    exact Equiv.ext fun i => by simp [hadd]

theorem finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      intro hfix
      rw [finRotate_apply] at hfix
      have h0 := congrArg Fin.val (add_left_cancel (hfix.trans (add_zero _).symm))
      simp at h0

theorem eq_const_of_comp_finRotate_symm {α : Type*} {n : ℕ} (hn : 1 ≤ n) {s : Fin n → α}
    (hs : ∀ j : Fin n, s ((finRotate n).symm j) = s j) : s = fun _ => s ⟨0, hn⟩ := by
  have hconst : ∀ m : ℕ, ∀ hm : m < n, s ⟨m, hm⟩ = s ⟨0, hn⟩ := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      have hstep := hs ⟨m + 1, hm⟩
      rw [finRotate_symm_apply_eq, dite_eq_right (Nat.succ_ne_zero m)] at hstep
      exact hstep.symm.trans (ih (by omega))
  exact funext fun j => hconst j.1 j.2

/-- Twisted cyclic shift of `Fin n → α` induced by `f : α → α`:
`(cyclicShiftFun n f v) 0 = f (v (n - 1))` and `(cyclicShiftFun n f v) (i + 1) = v i`. -/
def cyclicShiftFun {α : Type*} (n : ℕ) (f : α → α) (v : Fin n → α) (i : Fin n) : α :=
  if i.1 = 0 then f (v ((finRotate n).symm i)) else v ((finRotate n).symm i)

theorem cyclicShiftFun_iterate_apply {α : Type*} {n k : ℕ} (hk : k ≤ n) (f : α → α)
    (v : Fin n → α) (i : Fin n) :
    ((cyclicShiftFun n f)^[k] v) i =
      if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩
      else f (v ⟨i.1 + n - k, by omega⟩) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicShiftFun, finRotate_symm_apply_eq]
    split_ifs with h0 h1
    · omega
    · rw [ih (by omega) ⟨n - 1, by omega⟩, dite_eq_left (show k ≤ n - 1 by omega)]
      exact congrArg f (congrArg v (Fin.ext (show n - 1 - k = i.1 + n - (k + 1) by omega)))
    · rw [ih (by omega) ⟨i.1 - 1, by omega⟩, dite_eq_left (show k ≤ i.1 - 1 by omega)]
      exact congrArg v (Fin.ext (show i.1 - 1 - k = i.1 - (k + 1) by omega))
    · rw [ih (by omega) ⟨i.1 - 1, by omega⟩, dite_eq_right (show ¬ k ≤ i.1 - 1 by omega)]
      exact congrArg f (congrArg v (Fin.ext (show i.1 - 1 + n - k = i.1 + n - (k + 1) by omega)))

namespace Module.End

section CyclicIndSemiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Basis-free cyclic induction endomorphism on `Fin n → M`:
`(cyclicInd n g v) 0 = g (v (n - 1))` and `(cyclicInd n g v) (i + 1) = v i`. -/
def cyclicInd (n : ℕ) (g : Module.End R M) : Module.End R (Fin n → M) where
  toFun := cyclicShiftFun n g
  map_add' _ _ := funext fun _ => by
    dsimp only [cyclicShiftFun, Pi.add_apply]
    split_ifs <;> simp
  map_smul' _ _ := funext fun _ => by
    dsimp only [cyclicShiftFun, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

@[simp]
theorem cyclicInd_apply {n : ℕ} (g : Module.End R M) (v : Fin n → M) (i : Fin n) :
    cyclicInd n g v i =
      if i.1 = 0 then g (v ((finRotate n).symm i)) else v ((finRotate n).symm i) := rfl

theorem cyclicInd_apply_val {n : ℕ} (g : Module.End R M) (v : Fin n → M) (i : Fin n) :
    cyclicInd n g v i =
      if h : i.1 = 0 then g (v ⟨n - 1, by omega⟩)
      else v ⟨i.1 - 1, by omega⟩ := by
  rw [cyclicInd_apply, finRotate_symm_apply_eq]
  split_ifs <;> rfl

theorem cyclicInd_single {n : ℕ} (g : Module.End R M) (j : Fin n) (m : M) :
    cyclicInd n g (Pi.single j m) =
      if h : j.1 + 1 < n then Pi.single ⟨j.1 + 1, h⟩ m
      else Pi.single ⟨0, by omega⟩ (g m) := by
  ext i
  rw [cyclicInd_apply_val]
  split_ifs with h1 h2 h3
  · simp [Fin.ext_iff, show n - 1 ≠ j.1 by omega, show i.1 ≠ j.1 + 1 by omega]
  · rw [show (⟨n - 1, by omega⟩ : Fin n) = j from Fin.ext (show n - 1 = j.1 by omega),
      Pi.single_eq_same, show i = ⟨0, by omega⟩ from Fin.ext h1, Pi.single_eq_same]
  · simp [Pi.single_apply, Fin.ext_iff, show i.1 - 1 = j.1 ↔ i.1 = j.1 + 1 by omega]
  · simp [Fin.ext_iff, show i.1 - 1 ≠ j.1 by omega, show i.1 ≠ 0 by omega]

theorem cyclicInd_pow_apply {n k : ℕ} (hk : k ≤ n) (g : Module.End R M)
    (v : Fin n → M) (i : Fin n) :
    ((cyclicInd n g) ^ k) v i =
      if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩
      else g (v ⟨i.1 + n - k, by omega⟩) := by
  rw [Module.End.pow_apply]
  exact cyclicShiftFun_iterate_apply hk g v i

theorem cyclicInd_pow_single_zero {n k : ℕ} (hk : k < n) (g : Module.End R M) (m : M) :
    ((cyclicInd n g) ^ k) (Pi.single ⟨0, by omega⟩ m) = Pi.single ⟨k, hk⟩ m := by
  ext i
  rw [cyclicInd_pow_apply (le_of_lt hk)]
  split_ifs with h
  · simp [Pi.single_apply, Fin.ext_iff, show i.1 - k = 0 ↔ i.1 = k by omega]
  · simp [Fin.ext_iff, show i.1 + n - k ≠ 0 by omega, show i.1 ≠ k by omega]

theorem cyclicInd_pow_self (n : ℕ) (g : Module.End R M) :
    cyclicInd n g ^ n = LinearMap.piMap (fun _ : Fin n => g) :=
  LinearMap.ext fun v => funext fun i => by
    rw [cyclicInd_pow_apply le_rfl, dite_eq_right (not_le.mpr i.2)]
    exact congrArg g (congrArg v (Fin.ext (show i.1 + n - n = i.1 by omega)))

theorem piMap_comp_cyclicInd {M' : Type*} [AddCommMonoid M'] [Module R M'] (n : ℕ)
    {g : Module.End R M} {g' : Module.End R M'} {f : M →ₗ[R] M'} (hf : f ∘ₗ g = g' ∘ₗ f) :
    LinearMap.piMap (fun _ : Fin n => f) ∘ₗ cyclicInd n g =
      cyclicInd n g' ∘ₗ LinearMap.piMap (fun _ : Fin n => f) :=
  LinearMap.ext fun v => funext fun i => by
    change f (cyclicInd n g v i) = cyclicInd n g' (fun j => f (v j)) i
    rw [cyclicInd_apply, cyclicInd_apply]
    split_ifs
    · exact LinearMap.congr_fun hf _
    · rfl

end CyclicIndSemiring

section CyclicIndRing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

section BinomialPow

variable {n : ℕ} (hn : 1 ≤ n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

theorem cyclicInd_sub_one_pow_self (g : Module.End R M) :
    (cyclicInd n g - 1) ^ n = LinearMap.piMap (fun _ : Fin n => g - 1) := by
  rw [sub_one_pow_eq_pow_sub_one_of_choose_eq_zero (cyclicInd n g) hn
      (fun k hk0 hk => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk0 hk)),
    cyclicInd_pow_self]
  exact LinearMap.ext fun _ => funext fun _ => rfl

theorem cyclicInd_sub_one_pow_mul (g : Module.End R M) (q : ℕ) :
    (cyclicInd n g - 1) ^ (n * q) = LinearMap.piMap (fun _ : Fin n => (g - 1) ^ q) := by
  rw [pow_mul, cyclicInd_sub_one_pow_self hn hchoose, piMap_pow]

theorem cyclicInd_sub_one_pow_mul_eq_zero {q : ℕ} {g : Module.End R M} (hg : (g - 1) ^ q = 0) :
    (cyclicInd n g - 1) ^ (n * q) = 0 := by
  rw [cyclicInd_sub_one_pow_mul hn hchoose, hg]
  exact LinearMap.ext fun _ => funext fun _ => rfl

theorem _root_.IsNilpotent.cyclicInd_sub_one {g : Module.End R M} (hg : IsNilpotent (g - 1)) :
    IsNilpotent (cyclicInd n g - 1) :=
  let ⟨q, hq⟩ := hg
  ⟨n * q, cyclicInd_sub_one_pow_mul_eq_zero hn hchoose hq⟩

theorem cyclicInd_sub_one_pow_sub_one_single_zero (g : Module.End R M) (m : M) :
    ((cyclicInd n g - 1) ^ (n - 1)) (Pi.single ⟨0, hn⟩ m) = fun _ => m := by
  rw [sub_one_pow_sub_one_eq_geom_sum_of_choose_eq_zero (cyclicInd n g) hn
    (fun k hk0 hk => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk0 hk))]
  ext i
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single i.1]
  · rw [cyclicInd_pow_single_zero i.2, Pi.single_eq_same]
  · intro k hk hne
    rw [cyclicInd_pow_single_zero (Finset.mem_range.mp hk),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (Ne.symm hne))]
  · exact fun hi => absurd (Finset.mem_range.mpr i.2) hi

theorem ker_inf_range_cyclicInd_sub_one_pow (g : Module.End R M) (k : ℕ) :
    LinearMap.ker (cyclicInd n g - 1) ⊓ LinearMap.range ((cyclicInd n g - 1) ^ k) =
      (LinearMap.ker (g - 1) ⊓ LinearMap.range ((g - 1) ^ (k / n))).map
        (LinearMap.pi fun _ : Fin n => LinearMap.id) := by
  set N := cyclicInd n g - 1
  set D := g - 1
  apply le_antisymm
  · rintro v ⟨hker, w, rfl⟩
    have hconst : ∀ j : ℕ, ∀ (hj : j < n), (N ^ k) w ⟨j, hj⟩ = (N ^ k) w ⟨0, hn⟩ := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro hj
        have hstep := sub_eq_zero.mp (congrFun (mem_ker.mp hker) ⟨j + 1, hj⟩)
        rw [cyclicInd_apply_val, dite_eq_right (Nat.succ_ne_zero j)] at hstep
        exact hstep.symm.trans (ih (by omega))
    refine ⟨(N ^ k) w ⟨0, hn⟩, ⟨?_, ?_⟩, funext fun i => (hconst i.1 i.2).symm⟩
    · have h0 := congrFun (mem_ker.mp hker) ⟨0, hn⟩
      change cyclicInd n g ((N ^ k) w) ⟨0, hn⟩ - (N ^ k) w ⟨0, hn⟩ = 0 at h0
      rw [cyclicInd_apply_val, dite_eq_left rfl, hconst (n - 1) (by omega)] at h0
      exact h0
    · have hmul : N ^ k = (N ^ (n * (k / n))) ∘ₗ (N ^ (k % n)) := by
        rw [← Module.End.mul_eq_comp, ← pow_add, Nat.div_add_mod]
      refine ⟨(N ^ (k % n)) w ⟨0, hn⟩, ?_⟩
      have hev := (congrFun (LinearMap.congr_fun hmul w) ⟨0, hn⟩).symm
      rw [comp_apply, cyclicInd_sub_one_pow_mul hn hchoose] at hev
      exact hev
  · rintro _ ⟨m, ⟨hm_ker, x, rfl⟩, rfl⟩
    refine ⟨mem_ker.mpr (funext fun i => ?_), ?_⟩
    · change cyclicInd n g (fun _ => (D ^ (k / n)) x) i - (D ^ (k / n)) x = 0
      rw [cyclicInd_apply_val]
      split_ifs
      · exact mem_ker.mp hm_ker
      · exact sub_self _
    · have hle : k ≤ n * (k / n) + (n - 1) := by
        have := Nat.mod_lt k hn
        have := Nat.div_add_mod k n
        omega
      let t := n * (k / n) + (n - 1) - k
      refine ⟨(N ^ t) (Pi.single ⟨0, hn⟩ x), ?_⟩
      calc (N ^ k) ((N ^ t) (Pi.single ⟨0, hn⟩ x))
          = (N ^ (n - 1)) ((N ^ (n * (k / n))) (Pi.single ⟨0, hn⟩ x)) := by
            rw [← Module.End.mul_apply, ← pow_add, ← Module.End.mul_apply, ← pow_add,
              show n - 1 + n * (k / n) = k + t by omega]
        _ = (N ^ (n - 1)) (Pi.single ⟨0, hn⟩ ((D ^ (k / n)) x)) := by
            rw [cyclicInd_sub_one_pow_mul hn hchoose]
            refine congrArg (N ^ (n - 1)) (funext fun i => ?_)
            by_cases hi : i = ⟨0, hn⟩
            · subst hi
              simp [D]
            · simp [hi]
        _ = fun _ => (D ^ (k / n)) x :=
            cyclicInd_sub_one_pow_sub_one_single_zero hn hchoose g _

/-- Bottom-layer vanishing of `cyclicInd n g - 1` when `¬ n ∣ (k + 1)` over `[Ring R]`.
(Substantive for `2 ≤ n`.) -/
theorem cyclicInd_sub_one_subsingleton_bottomLayer (g : Module.End R M)
    {k : ℕ} (hk : ¬ n ∣ (k + 1)) :
    Subsingleton (BottomLayer (cyclicInd n g - 1) k) := by
  have hdiv : (k + 1) / n = k / n := by
    have hdm := Nat.div_add_mod k n
    have hlt : k % n + 1 < n := lt_of_le_of_ne (Nat.mod_lt k hn) fun heq =>
      hk ⟨k / n + 1, by rw [mul_add, mul_one]; omega⟩
    rw [show k + 1 = n * (k / n) + (k % n + 1) by omega,
      Nat.mul_add_div hn, Nat.div_eq_of_lt hlt, add_zero]
  rw [BottomLayer.subsingleton_iff]
  have heq : LinearMap.ker (cyclicInd n g - 1) ⊓ LinearMap.range ((cyclicInd n g - 1) ^ k) =
      LinearMap.ker (cyclicInd n g - 1) ⊓ LinearMap.range ((cyclicInd n g - 1) ^ (k + 1)) := by
    rw [ker_inf_range_cyclicInd_sub_one_pow hn hchoose,
      ker_inf_range_cyclicInd_sub_one_pow hn hchoose, hdiv]
  exact heq.le.trans inf_le_right

/-- Exact bottom-layer identification of `cyclicInd n g - 1` at `(q + 1) * n - 1`
over `[Ring R]`. -/
noncomputable def cyclicInd_sub_one_bottomLayerEquiv (g : Module.End R M) (q : ℕ) :
    BottomLayer (cyclicInd n g - 1) ((q + 1) * n - 1) ≃ₗ[R] BottomLayer (g - 1) q := by
  let diag : M →ₗ[R] (Fin n → M) := LinearMap.pi fun _ : Fin n => LinearMap.id
  have hpos : 1 ≤ (q + 1) * n := Nat.mul_pos (Nat.succ_pos q) hn
  have hdiv1 : ((q + 1) * n - 1) / n = q := by
    have heq : (q + 1) * n - 1 = n * q + (n - 1) := by
      rw [Nat.add_one_mul, mul_comm q n]
      omega
    rw [heq, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), add_zero]
  have hdiv2 : ((q + 1) * n - 1 + 1) / n = q + 1 := by
    rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ hn]
  have hmap1 := (ker_inf_range_cyclicInd_sub_one_pow hn hchoose g ((q + 1) * n - 1)).trans
    (by rw [hdiv1])
  have hmap2 := (ker_inf_range_cyclicInd_sub_one_pow hn hchoose g ((q + 1) * n - 1 + 1)).trans
    (by rw [hdiv2])
  let hp : LinearMap.ker (g - 1) ⊓ LinearMap.range ((g - 1) ^ q) ≤
      (LinearMap.ker (cyclicInd n g - 1) ⊓
        LinearMap.range ((cyclicInd n g - 1) ^ ((q + 1) * n - 1))).comap diag :=
    fun m hm => by
      rw [Submodule.mem_comap, hmap1]
      exact ⟨m, hm, rfl⟩
  let hq : (LinearMap.ker (g - 1) ⊓ LinearMap.range ((g - 1) ^ q)) ⊓
      (LinearMap.ker (g - 1) ⊓ LinearMap.range ((g - 1) ^ (q + 1))) ≤
      (LinearMap.ker (cyclicInd n g - 1) ⊓
        LinearMap.range ((cyclicInd n g - 1) ^ ((q + 1) * n - 1 + 1))).comap diag :=
    fun m hm => by
      rw [Submodule.mem_comap, hmap2]
      exact ⟨m, hm.2, rfl⟩
  refine (LinearEquiv.ofBijective (Submodule.subquotientMap diag hp hq) ⟨?_, ?_⟩).symm
  · refine (Submodule.subquotientMap_injective_iff diag hp hq).mpr fun m ⟨_, hm2⟩ => ?_
    rw [SetLike.mem_coe, Submodule.mem_comap, hmap2] at hm2
    obtain ⟨m', hm', heq⟩ := hm2
    exact (show m' = m from congrFun heq ⟨0, hn⟩) ▸ hm'
  · refine fun z => Submodule.Quotient.induction_on _ z fun ⟨v, hv⟩ => ?_
    rw [hmap1] at hv
    obtain ⟨m, hm, rfl⟩ := hv
    exact ⟨Submodule.Quotient.mk ⟨m, hm⟩, rfl⟩

end BinomialPow

end CyclicIndRing

section CyclicIndUnip

variable (R : Type*) [Ring R]

section UnipBinomial

variable {n : ℕ} (hn : 1 ≤ n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

theorem cyclicInd_unip_sub_one_pow_eq_zero (e : ℕ) :
    (cyclicInd n (JordanBlock.unip R e) - 1) ^ (n * e) = 0 :=
  cyclicInd_sub_one_pow_mul_eq_zero hn hchoose (by
    simpa [JordanBlock.unip] using JordanBlock.shift_pow_self R e)

/-- Exact ring-level Jordan-block identification `cyclicInd n (unip R e) ≃ₗ[R] unip R (n * e)`. -/
noncomputable def cyclicIndUnipEquiv (e : ℕ) :
    (Fin n → Fin e → R) ≃ₗ[R] (Fin (n * e) → R) := by
  by_cases he0 : e = 0
  · subst he0
    have : IsEmpty (Fin (n * 0)) := ⟨fun i => Nat.not_lt_zero i.1 (by simpa using i.2)⟩
    exact LinearEquiv.ofBijective 0
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have he : 0 < e := Nat.pos_of_ne_zero he0
  have hne : 1 ≤ n * e := Nat.mul_pos hn he
  let e₀ : Fin (n * e) → R := Pi.single ⟨0, hne⟩ 1
  let v₀ : Fin n → Fin e → R := Pi.single ⟨0, hn⟩ (Pi.single ⟨0, he⟩ 1)
  have hv₀ : ((cyclicInd n (JordanBlock.unip R e) - 1) ^ (n * e)) v₀ = 0 := by
    rw [cyclicInd_unip_sub_one_pow_eq_zero R hn hchoose e, LinearMap.zero_apply]
  let Φ := JordanBlock.ofKerPow (N := cyclicInd n (JordanBlock.unip R e) - 1) v₀ hv₀
  have hΦs : Φ ∘ₗ JordanBlock.shift R (n * e) =
      (cyclicInd n (JordanBlock.unip R e) - 1) ∘ₗ Φ := JordanBlock.ofKerPow_intertwine v₀ hv₀
  have hΦu : Φ ∘ₗ JordanBlock.unip R (n * e) = cyclicInd n (JordanBlock.unip R e) ∘ₗ Φ :=
    intertwine_sub_one_iff.mp (by simpa [JordanBlock.unip] using hΦs)
  let Ψ : (Fin n → Fin e → R) →ₗ[R] (Fin (n * e) → R) :=
    { toFun := fun v => ∑ k : Fin n, ∑ q : Fin e,
        v k q • (JordanBlock.unip R (n * e) ^ k.1) ((JordanBlock.shift R (n * e) ^ (q.1 * n)) e₀)
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, mul_smul] }
  have hΨs : ∀ (k : Fin n) (q : Fin e),
      Ψ (Pi.single k (Pi.single q 1)) =
        (JordanBlock.unip R (n * e) ^ k.1) ((JordanBlock.shift R (n * e) ^ (q.1 * n)) e₀) :=
    fun k q => by
      change ∑ k' : Fin n, ∑ q' : Fin e, _ = _
      rw [Finset.sum_eq_single k (fun _ _ h => Finset.sum_eq_zero fun _ _ => by
            simp [Pi.single_eq_of_ne h]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single q (fun _ _ h => by simp [Pi.single_eq_of_ne h])
          (fun h => absurd (Finset.mem_univ _) h)]
      simp
  have hv_sum : ∀ v : Fin n → Fin e → R,
      v = ∑ k : Fin n, ∑ q : Fin e, v k q • Pi.single k (Pi.single q (1 : R)) := fun v => by
    ext k q
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k
      (fun k' _ hne => by
        rw [Finset.sum_apply, Finset.sum_apply]
        exact Finset.sum_eq_zero fun q' _ => by
          simp [Pi.single_eq_of_ne (Ne.symm hne)])
      (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single q
      (fun q' _ hne => by simp [Pi.single_eq_of_ne (Ne.symm hne)])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hΨu : Ψ ∘ₗ cyclicInd n (JordanBlock.unip R e) = JordanBlock.unip R (n * e) ∘ₗ Ψ := by
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [hv_sum v]
    conv_rhs => rw [hv_sum v]
    simp only [comp_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ =>
      congrArg (v k q • ·) ?_
    rw [cyclicInd_single, hΨs]
    split_ifs with hk
    · rw [hΨs, pow_succ', Module.End.mul_apply]
    · have hpow : JordanBlock.unip R (n * e) ((JordanBlock.unip R (n * e) ^ k.1)
          ((JordanBlock.shift R (n * e) ^ (q.1 * n)) e₀)) =
          (1 + JordanBlock.shift R (n * e) ^ n) ((JordanBlock.shift R (n * e) ^ (q.1 * n)) e₀) := by
        rw [← Module.End.mul_apply, ← pow_succ', show k.1 + 1 = n by omega,
          eq_add_of_sub_eq' (JordanBlock.unip_pow_sub_one_of_choose_eq_zero R (d := n * e) hn
            hchoose), add_comm]
      rw [hpow, JordanBlock.unip, LinearMap.add_apply, LinearMap.add_apply, Module.End.one_apply,
        Module.End.one_apply, JordanBlock.shift_single]
      split_ifs with hq
      · rw [Pi.single_add, map_add, hΨs, hΨs]
        simp [pow_zero, ← Module.End.mul_apply, ← pow_add, Nat.add_one_mul, add_comm]
      · rw [add_zero, hΨs]
        simp only [pow_zero, ← Module.End.mul_apply, ← pow_add]
        rw [JordanBlock.shift_pow_eq_zero_of_le R (n := n + q.1 * n) (by
          calc n * e ≤ n * (q.1 + 1) := Nat.mul_le_mul_left n (not_lt.mp hq)
            _ = n + q.1 * n := by rw [mul_add, mul_one, mul_comm q.1 n, add_comm]),
          LinearMap.zero_apply, add_zero, one_mul]
  have hΦΨ : Φ ∘ₗ Ψ = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [hv_sum v]
    conv_rhs => rw [hv_sum v]
    simp only [comp_apply, id_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ =>
      congrArg (v k q • ·) ?_
    rw [hΨs]
    have h1 := LinearMap.congr_fun (comp_pow_eq_pow_comp hΦu k.1)
      ((JordanBlock.shift R (n * e) ^ (q.1 * n)) e₀)
    have h2 := LinearMap.congr_fun (comp_pow_eq_pow_comp hΦs (q.1 * n)) e₀
    simp only [comp_apply] at h1 h2
    rw [h1, h2,
      show Φ e₀ = v₀ by simp [Φ, e₀],
      mul_comm q.1 n, cyclicInd_sub_one_pow_mul hn hchoose,
      show LinearMap.piMap (fun _ : Fin n => (JordanBlock.unip R e - 1) ^ q.1) v₀ =
        Pi.single ⟨0, hn⟩ (Pi.single q 1) from funext fun i => by
          by_cases hi : i = ⟨0, hn⟩
          · subst hi
            simpa [v₀, JordanBlock.unip] using JordanBlock.shift_pow_single_zero R he q 1
          · simp [v₀, hi],
      cyclicInd_pow_single_zero k.2]
  have hΨΦ : Ψ ∘ₗ Φ = LinearMap.id := by
    have hsh : (Ψ ∘ₗ Φ) ∘ₗ JordanBlock.shift R (n * e) =
        JordanBlock.shift R (n * e) ∘ₗ (Ψ ∘ₗ Φ) := by
      have hΨsh : Ψ ∘ₗ (cyclicInd n (JordanBlock.unip R e) - 1) =
          JordanBlock.shift R (n * e) ∘ₗ Ψ := by
        simpa [JordanBlock.unip] using intertwine_sub_one_iff.mpr hΨu
      rw [comp_assoc, hΦs, ← comp_assoc, hΨsh, comp_assoc]
    refine (Pi.basisFun R (Fin (n * e))).ext fun j => ?_
    simp only [id_apply, Pi.basisFun_apply]
    rw [← JordanBlock.shift_pow_single_zero R hne j 1]
    have hj := LinearMap.congr_fun (comp_pow_eq_pow_comp hsh j.1) (Pi.single ⟨0, hne⟩ 1)
    simp only [comp_apply] at hj ⊢
    rw [hj,
      show Φ (Pi.single ⟨0, hne⟩ 1) = v₀ by simp [Φ],
      show Ψ v₀ = Pi.single ⟨0, hne⟩ 1 by simpa [v₀, e₀] using hΨs ⟨0, hn⟩ ⟨0, he⟩]
  exact LinearEquiv.ofLinearMap Ψ Φ hΨΦ hΦΨ

theorem cyclicIndUnipEquiv_intertwine (e : ℕ) :
    (cyclicIndUnipEquiv R hn hchoose e).toLinearMap ∘ₗ cyclicInd n (JordanBlock.unip R e) =
      JordanBlock.unip R (n * e) ∘ₗ (cyclicIndUnipEquiv R hn hchoose e).toLinearMap := by
  by_cases he0 : e = 0
  · subst he0
    exact LinearMap.ext fun _ => funext fun i => (Nat.not_lt_zero i.1 (by simpa using i.2)).elim
  have he : 0 < e := Nat.pos_of_ne_zero he0
  have hshift : (cyclicIndUnipEquiv R hn hchoose e).symm.toLinearMap ∘ₗ
        JordanBlock.shift R (n * e) =
      (cyclicInd n (JordanBlock.unip R e) - 1) ∘ₗ
        (cyclicIndUnipEquiv R hn hchoose e).symm.toLinearMap := by
    simpa [cyclicIndUnipEquiv, he0] using
      JordanBlock.ofKerPow_intertwine (N := cyclicInd n (JordanBlock.unip R e) - 1)
        (Pi.single ⟨0, hn⟩ (Pi.single ⟨0, he⟩ (1 : R)))
        (by rw [cyclicInd_unip_sub_one_pow_eq_zero R hn hchoose e, LinearMap.zero_apply])
  refine symm_comp_eq_comp_symm (e₁ := (cyclicIndUnipEquiv R hn hchoose e).symm)
    (e₂ := (cyclicIndUnipEquiv R hn hchoose e).symm) ?_
  exact intertwine_sub_one_iff.mp (by simpa [JordanBlock.unip] using hshift)

end UnipBinomial

end CyclicIndUnip

end Module.End
