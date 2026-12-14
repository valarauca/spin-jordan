/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.JordanBlock
import ForMathlib.LinearAlgebra.CyclicModule.CyclicInd
import ForMathlib.LinearAlgebra.CyclicModule.TensorInd
import ForMathlib.LinearAlgebra.ExteriorAlgebra.PiSplitting
import ForMathlib.LinearAlgebra.ExteriorAlgebra.ShearLayer

/-!
# Mod-`I_p` Block Counts, Tensor Induction Congruence, and Exterior-Power Bridge

Thin `Core` client of `CyclicInd`, `TensorInd`, and `ExteriorAlgebra.PiSplitting`, lifting all
`blockCount` and `SameModIp` theorems to prime powers `p ^ r` across all primes `p` (including
`p = 2`) using `(hp : p.Prime) (hp0 : (p : R) = 0)`:
* `[Ring R]` `blockCount_cyclicInd_sub_one_of_not_dvd`, `blockCount_cyclicInd_sub_one_mul`.
* `[CommSemiring R]` monoidal laws `subsingletonEquiv_comp_tenOp`, `tenOpMulEquiv`,
  `tenOpMulEquiv_intertwine`, and cyclic-module triviality `tenOp_one_of_cyclic`.
* `[CommRing R]` characteristic-free `IsNilpotent.exteriorPower_map_sub_one`,
  `blockCount_tenOp_eq_of_equiv`, `SameModIp.tenOp_piMap`, `SameModIp.tenOp_prodMap`,
  `blockCount_tenOp_cyclicInd_eq_zero`, `blockCount_tenOp_unip_eq_zero_of_dvd`.
* `[Field K] [Module.Finite K]` `blockCount_tenOp_eq_sum`, `mul_blockCount_tenOp_unip_le`,
  `SameModIp.tenOp_congr`.
* `[CommRing R]` `blockCount_exteriorPower_cyclicInd_eq_zero`,
  `SameModIp.exteriorPower_cyclicInd_mul`, `blockCount_exteriorPower_unip_mul`,
  `blockCount_exteriorPower_unip_mul_eq_zero`, `SameModIp.exteriorPower_unip_mul`,
  `SameModIp.exteriorPower_primePow_unip`.
-/

open LinearMap Module.End
open scoped TensorProduct

namespace Module.End

private theorem blockCount_eq_zero_of_subsingleton_bottomLayer {R M : Type*} [Ring R]
    [Nontrivial R] [AddCommGroup M] [Module R M] {N : Module.End R M} {d c : ℕ} (hc : ¬ d ∣ c)
    (hsub : ∀ k, ¬ d ∣ (k + 1) → Subsingleton (BottomLayer N k)) :
    blockCount N c = 0 := by
  cases c with
  | zero => exact absurd (dvd_zero d) hc
  | succ k =>
    simp only [blockCount, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    have := hsub k hc
    exact Module.finrank_zero_of_subsingleton

private theorem sameModIp_of_bottomLayerEquiv {R M₁ M₂ : Type*} [Ring R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] {p : ℕ} {N₁ : Module.End R M₁}
    {N₂ : Module.End R M₂} (heqv : ∀ k, ¬ p ∣ (k + 1) → BottomLayer N₁ k ≃ₗ[R] BottomLayer N₂ k) :
    SameModIp p N₁ N₂ := by
  intro c hc
  cases c with
  | zero => exact absurd (dvd_zero p) hc
  | succ k =>
    simp only [blockCount, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    exact (heqv k hc).finrank_eq

section CyclicIndBlockCount

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (g : Module.End R M)
  {n : ℕ} (hn : 1 ≤ n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- Non-`n`-divisible Jordan blocks of `cyclicInd n g - 1` vanish over arbitrary `[Ring R]` with
vanishing middle binomials. (Non-vacuous for `2 ≤ n`.) -/
theorem blockCount_cyclicInd_sub_one_of_not_dvd [Nontrivial R] {c : ℕ} (hc : ¬ n ∣ c) :
    blockCount (cyclicInd n g - 1) c = 0 :=
  blockCount_eq_zero_of_subsingleton_bottomLayer hc fun _ hk =>
    cyclicInd_sub_one_subsingleton_bottomLayer hn hchoose g hk

/-- Exact `n`-scaled Jordan block multiplicities of `cyclicInd n g - 1` over arbitrary `[Ring R]`
with vanishing middle binomials. -/
theorem blockCount_cyclicInd_sub_one_mul (e : ℕ) :
    blockCount (cyclicInd n g - 1) (n * e) = blockCount (g - 1) e := by
  cases e with
  | zero => simp [blockCount]
  | succ q =>
    have hne : n * (q + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero q)
    simp only [blockCount, hne, Nat.succ_ne_zero, ↓reduceIte]
    rw [mul_comm n (q + 1)]
    exact (cyclicInd_sub_one_bottomLayerEquiv hn hchoose g q).finrank_eq

end CyclicIndBlockCount

section TenOpMonoidal

private def finMulEquivSigma (m n : ℕ) : Fin (m * n) ≃ Σ (_ : Fin m), Fin n where
  toFun k :=
    have hm : 0 < m := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) k.2)
    ⟨⟨k.1 % m, Nat.mod_lt _ hm⟩,
      ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr (lt_of_lt_of_eq k.2 (mul_comm m n))⟩⟩
  invFun p := ⟨p.2.1 * m + p.1.1, by nlinarith [p.1.2, p.2.2]⟩
  left_inv k := Fin.ext <| by
    have := Nat.div_add_mod k.1 m
    dsimp only
    rw [mul_comm]
    omega
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hi
    refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_))
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
    · dsimp only
      rw [mul_comm j m, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero]

/-- `tenOp 1 g` is conjugate to `g` via `PiTensorProduct.subsingletonEquiv 0` over
`[CommSemiring R]`. -/
theorem subsingletonEquiv_comp_tenOp {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (g : Module.End R M) :
    (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => M) 0).toLinearMap ∘ₗ
        tenOp 1 g =
      g ∘ₗ (PiTensorProduct.subsingletonEquiv (R := R)
        (s := fun _ : Fin 1 => M) 0).toLinearMap :=
  PiTensorProduct.ext <| MultilinearMap.ext fun v => by
    simp only [LinearMap.compMultilinearMap_apply, comp_apply, LinearEquiv.coe_toLinearMap,
      tenOp_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod, cyclicInd_apply, Fin.val_zero,
      ↓reduceIte]
    exact congrArg g (congrArg v (Subsingleton.elim _ _))

/-- Canonical flattening equivalence
`(⨂[R] (_ : Fin (m * n)), M) ≃ₗ[R] ⨂[R] (_ : Fin m), ⨂[R] (_ : Fin n), M`
over `[CommSemiring R]`. -/
noncomputable def tenOpMulEquiv (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    (m n : ℕ) :
    (⨂[R] (_ : Fin (m * n)), M) ≃ₗ[R] (⨂[R] (_ : Fin m), ⨂[R] (_ : Fin n), M) :=
  (PiTensorProduct.reindex R (fun _ : Fin (m * n) => M) (finMulEquivSigma m n)).trans
    (PiTensorProduct.sigmaEquiv R fun _ : Σ (_ : Fin m), Fin n => M)

/-- Multiplicativity of `tenOp` over `[CommSemiring R]` for all `m n : ℕ`:
`tenOp (m * n) g` is conjugate to `tenOp m (tenOp n g)` via `tenOpMulEquiv`. -/
theorem tenOpMulEquiv_intertwine {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (m n : ℕ) (g : Module.End R M) :
    (tenOpMulEquiv R M m n).toLinearMap ∘ₗ tenOp (m * n) g =
      tenOp m (tenOp n g) ∘ₗ (tenOpMulEquiv R M m n).toLinearMap :=
  PiTensorProduct.ext <| MultilinearMap.ext fun v => by
    have hsymm (i : Fin m) (j : Fin n) :
        ((finMulEquivSigma m n).symm ⟨i, j⟩).1 = j.1 * m + i.1 := rfl
    simp only [LinearMap.compMultilinearMap_apply, comp_apply, LinearEquiv.coe_toLinearMap,
      tenOpMulEquiv, LinearEquiv.trans_apply, tenOp_tprod, PiTensorProduct.reindex_tprod,
      PiTensorProduct.sigmaEquiv_tprod]
    refine congrArg (PiTensorProduct.tprod R) (funext fun i => ?_)
    rw [cyclicInd_apply_val]
    split_ifs with hi
    · rw [tenOp_tprod]
      refine congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
      rw [cyclicInd_apply_val, cyclicInd_apply_val]
      simp only [hsymm]
      split_ifs with h0 hj h1
      · refine congrArg g (congrArg v (Fin.ext ?_))
        simp only [hsymm]
        have := Nat.sub_mul n 1 m
        have := i.2
        have := j.2
        have := Nat.le_mul_of_pos_left m (show 0 < n by omega)
        have hcomm : m * n = n * m := mul_comm m n
        omega
      · exfalso
        have := i.2
        have := Nat.mul_pos (Nat.pos_of_ne_zero hj) (show 0 < m by omega)
        omega
      · exfalso
        rw [hi, h1, zero_mul, add_zero] at h0
        exact h0 rfl
      · refine congrArg v (Fin.ext ?_)
        simp only [hsymm]
        have := Nat.sub_mul j.1 1 m
        have := i.2
        have := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero h1)
        omega
    · refine congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
      rw [cyclicInd_apply_val, dite_eq_right (by rw [hsymm]; omega)]
      refine congrArg v (Fin.ext ?_)
      simp only [hsymm]
      omega

/-- `tenOp n 1 = 1` on any cyclic module `M` over `[CommSemiring R]` for all `n : ℕ`. -/
theorem tenOp_one_of_cyclic {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (m₀ : M) (hm₀ : ∀ x : M, ∃ r : R, r • m₀ = x) (n : ℕ) :
    tenOp n (1 : Module.End R M) = 1 :=
  PiTensorProduct.ext <| MultilinearMap.ext fun v => by
    classical
    choose r hr using fun i : Fin n => hm₀ (v i)
    have hv : v = fun i => r i • m₀ := funext fun i => (hr i).symm
    have hcyc : cyclicInd n (1 : Module.End R M) v = fun i => r ((finRotate n).symm i) • m₀ :=
      funext fun i => by
        rw [cyclicInd_apply, Module.End.one_apply, ite_self, hv]
    simp only [LinearMap.compMultilinearMap_apply, tenOp_tprod, Module.End.one_apply, hcyc]
    rw [hv, MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ,
      Fintype.prod_equiv (finRotate n).symm _ r fun _ => rfl]

/-- Characteristic-free `[CommRing R]` nilpotency closure of `exteriorPower.map a g - 1` for
arbitrary `M : Type*` and `a : ℕ`. -/
theorem _root_.IsNilpotent.exteriorPower_map_sub_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {g : Module.End R M} (hg : IsNilpotent (g - 1)) (a : ℕ) :
    IsNilpotent (exteriorPower.map a g - 1) := by
  have h1 : PiTensorProduct.map (fun _ : Fin a => 1 + (g - 1)) - 1 =
      PiTensorProduct.map (fun _ : Fin a => g) - 1 := by simp [add_sub_cancel]
  obtain ⟨m, hm⟩ := h1 ▸ IsNilpotent.piTensorProduct_one_add_sub_one (fun _ : Fin a => hg)
  exact ⟨m, pow_eq_zero_of_surjective
    (intertwine_sub_one_iff.mpr (exteriorPower.map_comp_fromTensorPower a g).symm)
    (exteriorPower.fromTensorPower_surjective a) hm⟩

/-- Ring-level equivalence invariance of `blockCount (tenOp n g - 1) c` over `[CommRing R]`. -/
theorem blockCount_tenOp_eq_of_equiv {R M M' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {n : ℕ} {g : Module.End R M} {g' : Module.End R M'}
    (e : M ≃ₗ[R] M') (he : e.toLinearMap ∘ₗ g = g' ∘ₗ e.toLinearMap) (c : ℕ) :
    blockCount (tenOp n g - 1) c = blockCount (tenOp n g' - 1) c := by
  cases c with
  | zero => simp [blockCount]
  | succ k =>
    simp only [blockCount, Nat.succ_ne_zero, ↓reduceIte]
    exact (tenOp_sub_one_bottomLayerEquiv_of_equiv e he k).finrank_eq

end TenOpMonoidal

section CommRingPrimeBridge

variable {R : Type*} [CommRing R] {p r : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

/-- Ring-level prime-power finite-product additivity of `tenOp (p ^ r)` mod `I_p` for all primes
`p` (including `p = 2`) and all `r : ℕ`. -/
theorem SameModIp.tenOp_piMap {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    {g : ∀ i, Module.End R (F i)} (hg : ∀ i, IsUnit (g i)) :
    SameModIp p (tenOp (p ^ r) (LinearMap.piMap g) - 1)
      (LinearMap.piMap fun i => tenOp (p ^ r) (g i) - 1) := by
  cases nonempty_fintype ι
  exact sameModIp_of_bottomLayerEquiv fun k hk =>
    (tenOp_piMap_bottomLayerEquiv hp hp0 g hg hk).trans
      (BottomLayer.piEquiv (fun i => tenOp (p ^ r) (g i) - 1) k).symm

/-- Ring-level prime-power binary direct-sum additivity of `tenOp (p ^ r)` mod `I_p`. -/
theorem SameModIp.tenOp_prodMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {g₁ : Module.End R M₁} {g₂ : Module.End R M₂}
    (hg₁ : IsUnit g₁) (hg₂ : IsUnit g₂) :
    SameModIp p (tenOp (p ^ r) (g₁.prodMap g₂) - 1)
      ((tenOp (p ^ r) g₁ - 1).prodMap (tenOp (p ^ r) g₂ - 1)) :=
  sameModIp_of_bottomLayerEquiv fun k hk =>
    (tenOp_prodMap_bottomLayerEquiv hp hp0 hg₁ hg₂ hk).trans
      (BottomLayer.prodEquiv (tenOp (p ^ r) g₁ - 1) (tenOp (p ^ r) g₂ - 1) k).symm

/-- Ring-level prime-power vanishing of `tenOp (p ^ r) (cyclicInd (p ^ s) g) - 1` mod `I_p`
for all `r : ℕ`, `1 ≤ s`, and `IsUnit g`. (Requires `1 ≤ s`: false at `s = 0`.) -/
theorem blockCount_tenOp_cyclicInd_eq_zero [Nontrivial R] {M : Type*} [AddCommGroup M]
    [Module R M] {s c : ℕ} (hs : 1 ≤ s) {g : Module.End R M} (hg : IsUnit g) (hc : ¬ p ∣ c) :
    blockCount (tenOp (p ^ r) (cyclicInd (p ^ s) g) - 1) c = 0 :=
  blockCount_eq_zero_of_subsingleton_bottomLayer hc fun _ hk =>
    tenOp_cyclicInd_subsingleton_bottomLayer (r := r) hp hp0 hs hg hk

/-- Ring-level prime-power vanishing of `tenOp (p ^ r) (JordanBlock.unip R e) - 1` mod `I_p`
whenever `p ∣ e` (all primes `p` including `p = 2`, all `r e : ℕ`). -/
theorem blockCount_tenOp_unip_eq_zero_of_dvd [Nontrivial R] {e c : ℕ}
    (he : p ∣ e) (hc : ¬ p ∣ c) :
    blockCount (tenOp (p ^ r) (JordanBlock.unip R e) - 1) c = 0 := by
  obtain ⟨m, rfl⟩ := he
  have h1 : p * m = p ^ 1 * m := by rw [pow_one]
  rw [h1]
  have hpos1 : 1 ≤ p ^ 1 := Nat.one_le_pow 1 p hp.pos
  have hch1 := choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 1
  exact (blockCount_tenOp_eq_of_equiv (cyclicIndUnipEquiv R hpos1 hch1 m)
    (cyclicIndUnipEquiv_intertwine R hpos1 hch1 m) c).symm.trans <|
    blockCount_tenOp_cyclicInd_eq_zero (r := r) (s := 1) hp hp0 le_rfl
      (IsNilpotent.isUnit_one_add ⟨m, JordanBlock.shift_pow_self R m⟩) hc

/-- Ring-level prime-power vanishing of `exteriorPower.map a (cyclicInd (p ^ r) g) - 1` mod `I_p`
for `¬ p ^ r ∣ a` and `IsUnit g`. (All primes `p` including `p = 2`; non-vacuous for `1 ≤ r`.) -/
theorem blockCount_exteriorPower_cyclicInd_eq_zero [Nontrivial R] {M : Type*} [AddCommGroup M]
    [Module R M] {a c : ℕ} {g : Module.End R M} (hg : IsUnit g)
    (ha : ¬ p ^ r ∣ a) (hc : ¬ p ∣ c) :
    blockCount (exteriorPower.map a (cyclicInd (p ^ r) g) - 1) c = 0 :=
  blockCount_eq_zero_of_subsingleton_bottomLayer hc fun _ hk =>
    exteriorPower_cyclicInd_subsingleton_bottomLayer hp hp0 hg ha hk

/-- Proposition 4 at prime-power level over arbitrary `[CommRing R]` with `(p : R) = 0` and
`IsUnit g` (all primes `p` including `p = 2`, all `r k : ℕ`):
`⋀^(p ^ r * k)(cyclicInd (p ^ r) g) ≡ tenOp (p ^ r) (⋀^k g) (mod I_p)`. -/
theorem SameModIp.exteriorPower_cyclicInd_mul {M : Type*} [AddCommGroup M] [Module R M]
    {k : ℕ} {g : Module.End R M} (hg : IsUnit g) :
    SameModIp p (exteriorPower.map (p ^ r * k) (cyclicInd (p ^ r) g) - 1)
      (tenOp (p ^ r) (exteriorPower.map k g) - 1) :=
  sameModIp_of_bottomLayerEquiv fun _ hk =>
    exteriorPower_cyclicInd_bottomLayerEquiv hp hp0 hg hk

/-- Ring-level block-count identification between `⋀^a(unip R (p ^ r * e)) - 1` and
`⋀^a(cyclicInd (p ^ r) (unip R e)) - 1` via `cyclicIndUnipEquiv`. -/
theorem blockCount_exteriorPower_unip_mul (e a c : ℕ) :
    blockCount (exteriorPower.map a (JordanBlock.unip R (p ^ r * e)) - 1) c =
      blockCount (exteriorPower.map a (cyclicInd (p ^ r) (JordanBlock.unip R e)) - 1) c := by
  have hpos := Nat.one_le_pow r p hp.pos
  have hch := choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r
  refine (blockCount_eq_of_equiv (exteriorPower.mapEquiv a (cyclicIndUnipEquiv R hpos hch e))
    (intertwine_sub_one_iff.mpr ?_) c).symm
  simp only [exteriorPower.mapEquiv_toLinearMap, ← exteriorPower.map_comp,
    cyclicIndUnipEquiv_intertwine R hpos hch e]

/-- Jordan-block specialization of `blockCount_exteriorPower_cyclicInd_eq_zero`:
for `¬ p ^ r ∣ a` and `¬ p ∣ c`, `⋀^a(unip R (p ^ r * e)) - 1` has zero `c`-blocks over arbitrary
`[CommRing R]` with `(p : R) = 0`. (All primes `p` including `p = 2`; non-vacuous for `1 ≤ r`.) -/
theorem blockCount_exteriorPower_unip_mul_eq_zero [Nontrivial R] {e a c : ℕ}
    (ha : ¬ p ^ r ∣ a) (hc : ¬ p ∣ c) :
    blockCount (exteriorPower.map a (JordanBlock.unip R (p ^ r * e)) - 1) c = 0 := by
  rw [blockCount_exteriorPower_unip_mul hp hp0 e a c]
  exact blockCount_exteriorPower_cyclicInd_eq_zero hp hp0
    (IsNilpotent.isUnit_one_add ⟨e, JordanBlock.shift_pow_self R e⟩) ha hc

/-- Jordan-block specialization of Proposition 4 over arbitrary `[CommRing R]` with `(p : R) = 0`
(all primes `p` including `p = 2`, all `r e k : ℕ`):
`⋀^(p ^ r * k)(unip R (p ^ r * e)) ≡ tenOp (p ^ r) (⋀^k (unip R e)) (mod I_p)`. -/
theorem SameModIp.exteriorPower_unip_mul {e k : ℕ} :
    SameModIp p (exteriorPower.map (p ^ r * k) (JordanBlock.unip R (p ^ r * e)) - 1)
      (tenOp (p ^ r) (exteriorPower.map k (JordanBlock.unip R e)) - 1) := by
  intro c hc
  rw [blockCount_exteriorPower_unip_mul hp hp0 e (p ^ r * k) c]
  exact SameModIp.exteriorPower_cyclicInd_mul hp hp0
    (IsNilpotent.isUnit_one_add ⟨e, JordanBlock.shift_pow_self R e⟩) c hc

/-- Degree-`p ^ r` specialization of `SameModIp.exteriorPower_unip_mul` over `[CommRing R]`
(all primes `p` including `p = 2`, all `r e : ℕ`):
`⋀^(p ^ r)(unip R (p ^ r * e)) ≡ tenOp (p ^ r) (unip R e) (mod I_p)`. -/
theorem SameModIp.exteriorPower_primePow_unip {e : ℕ} :
    SameModIp p (exteriorPower.map (p ^ r) (JordanBlock.unip R (p ^ r * e)) - 1)
      (tenOp (p ^ r) (JordanBlock.unip R e) - 1) := by
  intro c hc
  have h := SameModIp.exteriorPower_unip_mul (r := r) (e := e) (k := 1) hp hp0 c hc
  rw [mul_one] at h
  exact h.trans <| blockCount_tenOp_eq_of_equiv (exteriorPower.oneEquiv R (Fin e → R))
    (exteriorPower.oneEquiv_naturality (JordanBlock.unip R e)) c

end CommRingPrimeBridge

section TenOpFieldCongr

variable {K : Type*} [Field K] {p r : ℕ} (hp : p.Prime) (hp0 : (p : K) = 0)
include hp hp0

/-- Prime-power Jordan-block expansion of `blockCount (tenOp (p ^ r) g - 1) c` for `¬ p ∣ c`. -/
theorem blockCount_tenOp_eq_sum {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {n c : ℕ} {g : Module.End K V} (hg : (g - 1) ^ n = 0) (hc : ¬ p ∣ c) :
    blockCount (tenOp (p ^ r) g - 1) c =
      ∑ s ∈ Finset.Icc 1 n,
        blockCount (g - 1) s * blockCount (tenOp (p ^ r) (JordanBlock.unip K s) - 1) c := by
  obtain ⟨m, d, hd, e, he⟩ := JordanBlock.exists_jordanDecomposition hg
  have heg : e.toLinearMap ∘ₗ g =
      LinearMap.piMap (fun i => JordanBlock.unip K (d i)) ∘ₗ e.toLinearMap := by
    ext v i j
    have h0 := congrFun (congrArg (fun f : V →ₗ[K] _ => f v) he) i
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      Pi.sub_apply, sub_eq_iff_eq_add] at h0
    simpa [JordanBlock.unip, LinearMap.piMap, add_comm] using congrFun h0 j
  have hunip_unit : ∀ i : Fin m, IsUnit (JordanBlock.unip K (d i)) := fun i =>
    IsNilpotent.isUnit_one_add ⟨d i, JordanBlock.shift_pow_self K (d i)⟩
  rw [blockCount_tenOp_eq_of_equiv e heg c,
    SameModIp.tenOp_piMap hp hp0 hunip_unit c hc, blockCount_piMap]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 n) (g := d)
    fun i _ => Finset.mem_Icc.mpr (hd i)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hcard : blockCount (g - 1) s = (Finset.univ.filter fun i : Fin m => d i = s).card := by
    rw [blockCount_eq_of_equiv e he s, blockCount_piMap, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [blockCount_shift]
    have hs0 : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
    split_ifs <;> omega
  rw [hcard, Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
    Finset.sum_const, smul_eq_mul]

/-- Quantitative lower bound for prime-power `tenOp (p ^ r)` block counts from any Jordan summand
`J_e` of `g - 1` (all primes `p` including `p = 2`, all `r e c : ℕ`). -/
theorem mul_blockCount_tenOp_unip_le {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {e c : ℕ} {g : Module.End K V} (hg : IsNilpotent (g - 1)) (hc : ¬ p ∣ c) :
    blockCount (g - 1) e * blockCount (tenOp (p ^ r) (JordanBlock.unip K e) - 1) c ≤
      blockCount (tenOp (p ^ r) g - 1) c := by
  rcases Nat.eq_zero_or_pos e with rfl | he1
  · simp [blockCount]
  · obtain ⟨n, hn⟩ := hg
    rw [blockCount_tenOp_eq_sum hp hp0 (pow_eq_zero_of_le (le_max_left n e) hn) hc]
    let F : ℕ → ℕ := fun s =>
      blockCount (g - 1) s * blockCount (tenOp (p ^ r) (JordanBlock.unip K s) - 1) c
    change F e ≤ ∑ s ∈ Finset.Icc 1 (max n e), F s
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨he1, le_max_right n e⟩)

/-- Mod-`I_p` congruence for prime-power tensor induction `tenOp (p ^ r)` over `[Field K]`. -/
theorem SameModIp.tenOp_congr {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [Module.Finite K V₁] [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    {g₁ : Module.End K V₁} {g₂ : Module.End K V₂}
    (hg₁ : IsNilpotent (g₁ - 1)) (hg₂ : IsNilpotent (g₂ - 1))
    (h : SameModIp p (g₁ - 1) (g₂ - 1)) :
    SameModIp p (tenOp (p ^ r) g₁ - 1) (tenOp (p ^ r) g₂ - 1) :=
  SameModIp.of_blockCount_eq_sum hg₁ hg₂ h
    (fun _ _ hn hc => blockCount_tenOp_eq_sum hp hp0 hn hc)
    (fun _ _ hn hc => blockCount_tenOp_eq_sum hp hp0 hn hc)
    (fun _ _ hs hc => blockCount_tenOp_unip_eq_zero_of_dvd hp hp0 hs hc)

end TenOpFieldCongr

end Module.End
