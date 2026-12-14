/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.GradedExpAlg
import Core.Negligible
import ForMathlib.LinearAlgebra.End.JordanBlockSplit
import ForMathlib.RingTheory.BinomialLucas
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Characteristic-`p` Radical Splitting and `pSplit` Layer-Parity Transfer for `GradedExpAlg`

Double-Jordan-block peeling (`Core.of_singleBlock_jordan`), prime-power reduction, Theorem A
(`map_add_sub_isNegligible`), `hasParity_pSplit_transfer`, and Theorem B (`hasParity_pSplit`).
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u

section BlockPeeling

/-- Split a finite product of Jordan blocks into its head block and tail product. -/
def piSuccEquiv {R : Type*} [CommRing R] {r : ℕ} (sz : Fin (r + 1) → ℕ) :
    (∀ i : Fin (r + 1), Fin (sz i) → R) ≃ₗ[R]
      (Fin (sz 0) → R) × (∀ i : Fin r, Fin (sz i.succ) → R) where
  toFun v := (v 0, fun i => v i.succ)
  invFun p := Fin.cons p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext (Fin.cases rfl fun _ => rfl)
  right_inv _ := rfl

/-- `piSuccEquiv` intertwines `piMap (shift R (sz i))` with the head/tail product shift. -/
theorem piSuccEquiv_intertwine {R : Type*} [CommRing R] {r : ℕ} (sz : Fin (r + 1) → ℕ) :
    (piSuccEquiv (R := R) sz).toLinearMap ∘ₗ (LinearMap.piMap fun i => JordanBlock.shift R (sz i)) =
      ((JordanBlock.shift R (sz 0)).prodMap
        (LinearMap.piMap fun i : Fin r => JordanBlock.shift R (sz i.succ))) ∘ₗ
        (piSuccEquiv sz).toLinearMap :=
  rfl

/-- Nilpotency bound `(piMap (shift R (sz i))) ^ p = 0` when every block size is `≤ p`. -/
theorem piMap_shift_pow_eq_zero {R : Type*} [CommRing R] {r p : ℕ} {sz : Fin r → ℕ}
    (hsz : ∀ i, sz i ≤ p) :
    (LinearMap.piMap fun i : Fin r => JordanBlock.shift R (sz i)) ^ p = 0 := by
  rw [piMap_pow]
  exact ext fun _ => funext fun i => by simp [JordanBlock.shift_pow_eq_zero_of_le R (hsz i)]

/-- Factor a linear map through a binary product decomposition of its codomain. -/
theorem factor_codomain_prod {R M N N₁ N₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (e : N ≃ₗ[R] N₁ × N₂) (T : M →ₗ[R] N) :
    e.symm.toLinearMap ∘ₗ ((fst R N₁ N₂ ∘ₗ e.toLinearMap ∘ₗ T).prodMap
        (snd R N₁ N₂ ∘ₗ e.toLinearMap ∘ₗ T)) ∘ₗ prod id id = T :=
  LinearMap.ext fun v => e.symm_apply_apply (T v)

/-- Factor a linear map through a binary product decomposition of its domain. -/
theorem factor_domain_prod {R M M₁ M₂ N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] M₁ × M₂) (T : M →ₗ[R] N) :
    id.coprod id ∘ₗ ((T ∘ₗ e.symm.toLinearMap ∘ₗ inl R M₁ M₂).prodMap
        (T ∘ₗ e.symm.toLinearMap ∘ₗ inr R M₁ M₂)) ∘ₗ e.toLinearMap = T :=
  LinearMap.ext fun v => by
    simp [← map_add, show ((e v).1, (0 : M₂)) + ((0 : M₁), (e v).2) = e v from
      Prod.ext (add_zero _) (zero_add _)]

/-- Projecting a `VanishesBelow t` map to head/tail codomain blocks preserves `VanishesBelow t`. -/
theorem vanishesBelow_piSucc_codomain {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {t r : ℕ} {sz : Fin (r + 1) → ℕ} {D : Module.End R M}
    {T : M →ₗ[R] ∀ i : Fin (r + 1), Fin (sz i) → R}
    (hT : VanishesBelow t D (LinearMap.piMap fun i => JordanBlock.shift R (sz i)) T) :
    VanishesBelow t D (JordanBlock.shift R (sz 0))
        (fst R _ _ ∘ₗ (piSuccEquiv sz).toLinearMap ∘ₗ T) ∧
      VanishesBelow t D (LinearMap.piMap fun i : Fin r => JordanBlock.shift R (sz i.succ))
        (snd R _ _ ∘ₗ (piSuccEquiv sz).toLinearMap ∘ₗ T) := by
  have hTe := hT.comp_left (piSuccEquiv_intertwine (R := R) sz)
  exact ⟨hTe.comp_left rfl, hTe.comp_left rfl⟩

/-- Restricting a `VanishesBelow t` map to head/tail domain blocks preserves `VanishesBelow t`. -/
theorem vanishesBelow_piSucc_domain {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {t r : ℕ} {sz : Fin (r + 1) → ℕ} {D : Module.End R N}
    {T : (∀ i : Fin (r + 1), Fin (sz i) → R) →ₗ[R] N}
    (hT : VanishesBelow t (LinearMap.piMap fun i => JordanBlock.shift R (sz i)) D T) :
    VanishesBelow t (JordanBlock.shift R (sz 0)) D
        (T ∘ₗ (piSuccEquiv sz).symm.toLinearMap ∘ₗ inl R _ _) ∧
      VanishesBelow t (LinearMap.piMap fun i : Fin r => JordanBlock.shift R (sz i.succ)) D
        (T ∘ₗ (piSuccEquiv sz).symm.toLinearMap ∘ₗ inr R _ _) := by
  have hTe := hT.comp_right (symm_comp_eq_comp_symm (piSuccEquiv_intertwine (R := R) sz))
  exact ⟨by simpa only [comp_assoc] using hTe.comp_right (ext fun _ => by simp),
    by simpa only [comp_assoc] using hTe.comp_right (ext fun _ => by simp)⟩

/-- Prime binomial coefficients vanish in characteristic `p`. -/
theorem choose_prime_cast_eq_zero {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (k : ℕ) (hk0 : 0 < k) (hkp : k < p) : (p.choose k : R) = 0 :=
  choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero R p) hk0 hkp

/-- Functorial `pSplit` transfer from `HasLayerParity` on `PSplitSpace` to `HasParity`. -/
theorem hasParity_pSplit_transfer {K A B : Type*} [Field K] {p i k r ε : ℕ} [Fact p.Prime]
    [CharP K p] [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    (hr : r ≤ p ^ (i + 1)) (hkp : k + 1 ≤ p ∨ (r = 0 ∧ k ≤ p))
    {mapW : Module.End K (Fin (k * p ^ (i + 1) + r) → K) → Module.End K A}
    {mapS : Module.End K (JordanBlock.PSplitSpace K k (p ^ (i + 1)) r) → Module.End K B}
    (hmap1 : mapW 1 = 1) (e : A ≃ₗ[K] B) (hcomp : ∀ g₁ g₂, mapS (g₁ ∘ₗ g₂) = mapS g₁ ∘ₗ mapS g₂)
    (hpow : ∀ {q : ℕ}, 0 < q → (∀ j, 0 < j → j < q → (q.choose j : K) = 0) → ∀ D,
      (mapW (1 + D) - 1) ^ q = mapW (1 + D ^ q) - 1)
    (hconj : ∀ g, e.toLinearMap ∘ₗ mapW g = mapS ((JordanBlock.pSplitEquiv K (k := k)
      (pow_pos (Fact.out : p.Prime).pos (i + 1)) hr).conj g) ∘ₗ e.toLinearMap)
    (hneg : IsNegligible p (mapS (1 + JordanBlock.pSplitD K k (p ^ (i + 1)) r) - 1)
      (mapS (1 + JordanBlock.pSplitD K k (p ^ (i + 1)) r) - 1)
      (mapS (1 + JordanBlock.pSplitRho K (pow_pos (Fact.out : p.Prime).pos (i + 1)) hr) - 1))
    (hmain : HasLayerParity p (mapS (1 + JordanBlock.pSplitD K k (p ^ (i + 1)) r) - 1)
      (mapS (JordanBlock.pSplitU K k (p ^ (i + 1)) r)) ε) :
    HasParity p (mapW (JordanBlock.unip K (k * p ^ (i + 1) + r)) - 1) ε := by
  have hp : p.Prime := Fact.out
  have hq : 0 < p ^ (i + 1) := pow_pos hp.pos (i + 1)
  have hch (e : ℕ) := choose_prime_pow_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p) e
  rw [← hasLayerParity_iff_hasParity hq (dvd_pow_self p (Nat.succ_ne_zero i))
      (hp.eq_two_or_odd'.elim Or.inr fun ho => Or.inl ho.pow) (by
        rw [← pow_succ', JordanBlock.unip, hpow (pow_pos hp.pos _) (hch _),
          JordanBlock.shift_pow_eq_zero_of_le K
            ((pow_succ' p (i + 1)).symm ▸ JordanBlock.pSplit_le_mul hr hkp),
          add_zero, hmap1, sub_self]),
    add_sub_cancel, hasLayerParity_iff_of_equiv e (by
      rw [JordanBlock.unip, hpow hq (hch _), intertwine_sub_one_iff]
      exact hconj _)
      ((hcomp _ _).symm ▸ (JordanBlock.pSplitEquiv_conj_unip K hq hr).symm ▸ hconj _)]
  simpa only [add_sub_cancel, map_add, show (JordanBlock.pSplitEquiv K (k := k) hq hr).conj 1 = 1
    from ext fun _ => by simp [LinearEquiv.conj_apply], JordanBlock.pSplitEquiv_conj_shift_pow]
    using (hasLayerParity_comp_one_add_iff hmain.comm hneg).mpr hmain

/-- Predicate on triples `(D_M, D_N, T)` of endomorphisms and a linear map `M →ₗ[K] N`. -/
abbrev EndMapPred (K : Type u) [Field K] :=
  ∀ {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N],
    Module.End K M → Module.End K N → (M →ₗ[K] N) → Prop

/-- Single-block base hypothesis for `of_singleBlock_jordan` at cutoff `m` and threshold `t`. -/
abbrev SingleBlockJordan (K : Type u) [Field K] (m t : ℕ) (P : EndMapPred K) : Prop :=
  ∀ {a b : ℕ}, 1 ≤ a → a ≤ m → 1 ≤ b → b ≤ m →
    ∀ {T : (Fin a → K) →ₗ[K] (Fin b → K)},
      VanishesBelow t (JordanBlock.shift K a) (JordanBlock.shift K b) T →
      P (JordanBlock.shift K a) (JordanBlock.shift K b) T

/-- Closure properties enabling double-Jordan-block peeling over `[Field K]`. -/
structure JordanBlockClosed (K : Type u) [Field K] (m t : ℕ) (P : EndMapPred K) : Prop where
  sub : ∀ {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {D_M : Module.End K M} {D_N : Module.End K N} {T : M →ₗ[K] N},
    (Subsingleton M ∨ Subsingleton N) → P D_M D_N T
  comp : ∀ {M' M : Type u} [AddCommGroup M'] [Module K M'] [AddCommGroup M] [Module K M]
    {D_M' : Module.End K M'} {D_M : Module.End K M} {S_M : M' →ₗ[K] M}
    {N N' : Type u} [AddCommGroup N] [Module K N] [AddCommGroup N'] [Module K N']
    {D_N : Module.End K N} {D_N' : Module.End K N'} {S_N : N →ₗ[K] N'} {T : M →ₗ[K] N},
    S_N ∘ₗ D_N = D_N' ∘ₗ S_N → S_M ∘ₗ D_M' = D_M ∘ₗ S_M →
    P D_M D_N T → P D_M' D_N' (S_N ∘ₗ T ∘ₗ S_M)
  prodMap : ∀ {M₁ N₁ : Type u} [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁]
    [AddCommGroup N₁] [Module K N₁] {D₁ : Module.End K M₁} {D₁' : Module.End K N₁}
    {T₁ : M₁ →ₗ[K] N₁} {M₂ N₂ : Type u} [AddCommGroup M₂] [Module K M₂] [Module.Finite K M₂]
    [AddCommGroup N₂] [Module K N₂] {D₂ : Module.End K M₂} {D₂' : Module.End K N₂}
    {T₂ : M₂ →ₗ[K] N₂},
    D₁ ^ m = 0 → D₂ ^ m = 0 → D₁' ^ m = 0 → D₂' ^ m = 0 →
    VanishesBelow t D₁ D₁' T₁ → VanishesBelow t D₂ D₂' T₂ →
    P D₁ D₁' T₁ → P D₂ D₂' T₂ → P (D₁.prodMap D₂) (D₁'.prodMap D₂') (T₁.prodMap T₂)
  single : SingleBlockJordan K m t P

/-- Master double-Jordan-block peeling theorem over `[Field K]` for cutoff `m` and threshold `t`. -/
theorem of_singleBlock_jordan {K : Type u} [Field K] {m t : ℕ} {P : EndMapPred K}
    (hC : JordanBlockClosed K m t P)
    {M : Type u} [AddCommGroup M] [Module K M] [Module.Finite K M] {D_M : Module.End K M}
    {N : Type u} [AddCommGroup N] [Module K N] [Module.Finite K N] {D_N : Module.End K N}
    (hDM : D_M ^ m = 0) (hDN : D_N ^ m = 0) {T : M →ₗ[K] N} (hT : VanishesBelow t D_M D_N T) :
    P D_M D_N T := by
  have hcod {a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m) {r : ℕ} : ∀ (sz : Fin r → ℕ)
      (_ : ∀ i, 1 ≤ sz i ∧ sz i ≤ m) {T' : (Fin a → K) →ₗ[K] ∀ i : Fin r, Fin (sz i) → K},
      VanishesBelow t (JordanBlock.shift K a) (piMap fun i => JordanBlock.shift K (sz i)) T' →
      P (JordanBlock.shift K a) (piMap fun i => JordanBlock.shift K (sz i)) T' := by
    induction r with
    | zero => exact fun _ _ _ _ => hC.sub (Or.inr inferInstance)
    | succ r ih =>
      intro sz hsz T' hT'
      obtain ⟨hT₁, hT₂⟩ := vanishesBelow_piSucc_codomain hT'
      have hsm := JordanBlock.shift_pow_eq_zero_of_le K ham
      rw [← factor_codomain_prod (piSuccEquiv (R := K) sz) T']
      exact hC.comp (symm_comp_eq_comp_symm (piSuccEquiv_intertwine sz))
        (rfl : prod id id ∘ₗ JordanBlock.shift K a = _)
        (hC.prodMap hsm hsm (JordanBlock.shift_pow_eq_zero_of_le K (hsz 0).2)
          (piMap_shift_pow_eq_zero fun i => (hsz i.succ).2) hT₁ hT₂
          (hC.single ha1 ham (hsz 0).1 (hsz 0).2 hT₁)
          (ih (fun i => sz i.succ) (fun i => hsz i.succ) hT₂))
  obtain ⟨rN, szN, hszN, eN, heN⟩ := JordanBlock.exists_jordanDecomposition hDN
  obtain ⟨rM, szM, hszM, eM, heM⟩ := JordanBlock.exists_jordanDecomposition hDM
  have hT' := (hT.comp_left heN).comp_right (symm_comp_eq_comp_symm heM)
  suffices h : P _ _ ((eN.toLinearMap ∘ₗ T) ∘ₗ eM.symm.toLinearMap) by
    convert hC.comp (symm_comp_eq_comp_symm heN) heM h using 1
    exact ext fun v => by simp
  generalize (eN.toLinearMap ∘ₗ T) ∘ₗ eM.symm.toLinearMap = T' at hT' ⊢
  clear hT eM heM eN heN T
  revert szM hszM T' hT'
  induction rM with
  | zero => exact fun _ _ _ _ => hC.sub (Or.inl inferInstance)
  | succ r ih =>
    intro sz hsz T' hT'
    obtain ⟨hT₁, hT₂⟩ := vanishesBelow_piSucc_domain hT'
    have hDN' := piMap_shift_pow_eq_zero (R := K) fun i => (hszN i).2
    rw [← factor_domain_prod (piSuccEquiv (R := K) sz) T']
    exact hC.comp (ext fun _ => by simp only [comp_apply, coprod_apply, prodMap_apply, id_apply,
        LinearMap.map_add]) (piSuccEquiv_intertwine sz)
      (hC.prodMap (JordanBlock.shift_pow_eq_zero_of_le K (hsz 0).2)
        (piMap_shift_pow_eq_zero fun i => (hsz i.succ).2) hDN' hDN' hT₁ hT₂
        (hcod (hsz 0).1 (hsz 0).2 szN hszN hT₁)
        (ih (fun i => sz i.succ) (fun i => hsz i.succ) _ hT₂))

/-- Mod-2 parity arithmetic for the two `pSplit` tensor summands `(q - r, k)` and `(r, k + 1)`. -/
theorem pSplit_parity {k q r p : ℕ} (hpq : p ∣ q) (hodd : Odd q ∨ p = 2) (hr : r ≤ q) :
    (1 ≤ k → k < p → (q - r) % 2 = (k * q + r + k - 1) % 2) ∧
      (k + 1 < p → r % 2 = (k * q + r + (k + 1) - 1) % 2) := by
  rcases hodd with ⟨t, ht⟩ | rfl
  · have hw : k * q + r = 2 * (k * t) + k + r := by rw [ht]; ring
    exact ⟨fun _ _ => by omega, fun _ => by omega⟩
  · obtain ⟨t, ht⟩ := hpq
    exact ⟨fun hk1 hkp => by
        rw [show k = 1 by omega, one_mul, ht]
        omega,
      fun hkp => by rw [show k = 0 by omega, zero_mul, zero_add]; omega⟩

end BlockPeeling

section PSplitDefs

variable {R : Type u} [CommRing R] (F : GradedExpAlg R)

/-- Single-degree `pSplit` layer-parity predicate for an `(a, b)` tensor block at degree `m`. -/
abbrev GradedExpAlg.HasPSplitBlockLayerParity (p m w a b : ℕ) : Prop :=
  HasLayerParity p
    (F.map m (1 + (JordanBlock.shift R b).lTensor (Fin a → R)) - 1)
    (F.map m ((JordanBlock.unip R a).rTensor (Fin b → R)))
    (m * (w - 1) + 1)

/-- Bundled `pSplit` hypotheses for `w = k * p ^ (i + 1) + r ≤ p ^ (i + 2)` and degrees `≤ n`. -/
structure GradedExpAlg.PSplitHypothesis (p i k r n : ℕ) : Prop where
  hr : r ≤ p ^ (i + 1)
  hkp : k + 1 ≤ p ∨ (r = 0 ∧ k ≤ p)
  h1 : ∀ a, p ≤ a → a ≤ n →
    F.HasPSplitBlockLayerParity p a (k * p ^ (i + 1) + r) (p ^ (i + 1) - r) k
  h2 : ∀ b, p ≤ b → b ≤ n →
    F.HasPSplitBlockLayerParity p b (k * p ^ (i + 1) + r) r (k + 1)

/-- Characteristic-`p` specialization of `F.map_one_add_sub_one_pow_eq_zero`. -/
theorem GradedExpAlg.map_one_add_sub_one_pow_p_eq_zero {p : ℕ} [Fact p.Prime] [CharP R p]
    {M : Type u} [AddCommGroup M] [Module R M] {D : Module.End R M} (hD : D ^ p = 0) (k : ℕ) :
    (F.map k (1 + D) - 1) ^ p = 0 :=
  F.map_one_add_sub_one_pow_eq_zero (Fact.out : p.Prime).one_le choose_prime_cast_eq_zero hD k

/-- Trivial `a = 0` block layer-parity for any positive degree `1 ≤ m` over `[CommRing R]`. -/
theorem GradedExpAlg.hasPSplitBlockLayerParity_zero [Nontrivial R] {p m w b : ℕ} (hm : 1 ≤ m) :
    F.HasPSplitBlockLayerParity p m w 0 b := by
  have : Subsingleton ((Fin 0 → R) ⊗[R] (Fin b → R)) := subsingleton_iff.mpr fun x y => by
    have h0 (z : (Fin 0 → R) ⊗[R] (Fin b → R)) : z = 0 :=
      TensorProduct.inductionOn (motive := (· = 0)) z
        (fun u _ => by rw [Subsingleton.elim u 0, TensorProduct.zero_tmul])
        fun _ _ hx hy => by rw [hx, hy, add_zero]
    rw [h0 x, h0 y]
  have := F.subsingleton_of_subsingleton_of_pos (V := (Fin 0 → R) ⊗[R] (Fin b → R)) hm
  exact ⟨Subsingleton.elim _ _, fun _ _ _ => HasParity.of_subsingleton _⟩

end PSplitDefs

section FieldEngine

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (F : GradedExpAlg K)
  {M N V : Type u} [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Vandermonde–Lucas degree lifting for negligibility of `F.map`. -/
theorem GradedExpAlg.isNegligible_map_of_choose_not_dvd {D_M : Module.End K M}
    {D_N : Module.End K N} (hDM : D_M ^ p = 0) {T : M →ₗ[K] N} (hTi : T ∘ₗ D_M = D_N ∘ₗ T)
    {n k : ℕ} (hch : ¬ p ∣ n.choose k)
    (hk : IsNegligible p (F.map k (1 + D_M) - 1) (F.map k (1 + D_N) - 1) (F.map k T)) :
    IsNegligible p (F.map n (1 + D_M) - 1) (F.map n (1 + D_N) - 1) (F.map n T) := by
  have hkn : k ≤ n := le_of_not_gt fun hgt => hch (Nat.choose_eq_zero_of_lt hgt ▸ dvd_zero p)
  let kf : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hkn⟩
  have hmul : IsNegligible p (F.map n (1 + D_M) - 1) (F.map n (1 + D_N) - 1)
      ((n.choose k) • F.map n T) :=
    (F.choose_smul_map T n kf).symm ▸ F.vanishesBelow_mulComponent_comp_comulComponent n kf
      (hk.tensorMap_left (F.map_one_add_sub_one_pow_p_eq_zero hDM k)
        (F.map_one_add_sub_one_pow_p_eq_zero hDM (n - k)) (F.map_intertwine_sub_one hTi (n - k)))
  have hne : (n.choose k : K) ≠ 0 := (Ring.isUnit_natCast_of_not_dvd (R := K) hch).ne_zero
  have hsmul := hmul.smul (n.choose k : K)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul

/-- Automatic negligibility of `F.map m T` in every degree `m` with `¬ p ∣ m`. -/
theorem GradedExpAlg.isNegligible_map_of_not_dvd {D_M : Module.End K M} {D_N : Module.End K N}
    (hDM : D_M ^ p = 0) {T : M →ₗ[K] N} (hT : IsNegligible p D_M D_N T) {m : ℕ}
    (hm : ¬ p ∣ m) :
    IsNegligible p (F.map m (1 + D_M) - 1) (F.map m (1 + D_N) - 1) (F.map m T) :=
  F.isNegligible_map_of_choose_not_dvd hDM hT.intertwine (k := 1) (by simpa using hm)
    (F.vanishesBelow_map_one_iff.mpr hT)

/-- Prime-power reduction for `HasSingleBlockSplitting`: degrees `p ≤ m ≤ d` reduce to `p ^ e`. -/
theorem GradedExpAlg.hasSingleBlockSplitting_of_prime_pow (d : ℕ)
    (hpow : ∀ {a b : ℕ}, 1 ≤ a → a ≤ p → 1 ≤ b → b ≤ p →
      ∀ {T : (Fin a → K) →ₗ[K] (Fin b → K)},
        IsInRad p (JordanBlock.shift K a) (JordanBlock.shift K b) T →
        ∀ {e : ℕ}, 1 ≤ e → p ^ e ≤ d →
        IsNegligible p (F.map (p ^ e) (JordanBlock.unip K a) - 1)
          (F.map (p ^ e) (JordanBlock.unip K b) - 1) (F.map (p ^ e) T)) :
    HasSingleBlockSplitting F p d := by
  intro a b ha1 hap hb1 hbp T hT m hpm hmd
  have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Fact.out : p.Prime).pos hpm)
  have hsp : JordanBlock.shift K a ^ p = 0 := JordanBlock.shift_pow_eq_zero_of_le K hap
  let e := m.factorization p
  refine F.isNegligible_map_of_choose_not_dvd hsp hT.intertwine
    (Nat.not_dvd_choose_ordProj Fact.out hm0) ?_
  rcases Nat.eq_zero_or_pos e with he0 | he1
  · exact (he0.symm ▸ pow_zero p).symm ▸ F.vanishesBelow_map_one_iff.mpr (hT.mono (Nat.sub_le p 1))
  · exact hpow ha1 hap hb1 hbp hT he1
      (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m p)) hmd)

/-- Product-map negligibility step powering both block inductions in `radMap_isNegligible`. -/
theorem GradedExpAlg.isNegligible_map_prodMap
    {M₁ M₂ N₁ N₂ : Type u} [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁]
    [AddCommGroup M₂] [Module K M₂] [Module.Finite K M₂]
    [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂]
    {D₁ : Module.End K M₁} {D₂ : Module.End K M₂} {D₁' : Module.End K N₁} {D₂' : Module.End K N₂}
    (hD₁ : D₁ ^ p = 0) (hD₂ : D₂ ^ p = 0) {T₁ : M₁ →ₗ[K] N₁} {T₂ : M₂ →ₗ[K] N₂}
    (h₁i : T₁ ∘ₗ D₁ = D₁' ∘ₗ T₁) (h₂i : T₂ ∘ₗ D₂ = D₂' ∘ₗ T₂) {m : ℕ} (hm1 : 1 ≤ m)
    (h₁ : ∀ k, 1 ≤ k → k ≤ m → IsNegligible p (F.map k (1 + D₁) - 1) (F.map k (1 + D₁') - 1)
      (F.map k T₁))
    (h₂ : ∀ k, 1 ≤ k → k ≤ m → IsNegligible p (F.map k (1 + D₂) - 1) (F.map k (1 + D₂') - 1)
      (F.map k T₂)) :
    IsNegligible p (F.map m (1 + D₁.prodMap D₂) - 1) (F.map m (1 + D₁'.prodMap D₂') - 1)
      (F.map m (T₁.prodMap T₂)) := by
  have hg := (vanishesBelow_directSum_iff (fun k : Fin (m + 1) =>
      TensorProduct.map (F.map k.1 T₁) (F.map (m - k.1) T₂))).mpr fun k => by
    have hF₁ := F.map_one_add_sub_one_pow_p_eq_zero hD₁ k.1
    have hF₂ := F.map_one_add_sub_one_pow_p_eq_zero hD₂ (m - k.1)
    exact if hk : 1 ≤ k.1 then (h₁ k.1 hk (Nat.lt_succ_iff.mp k.2)).tensorMap_left hF₁ hF₂
      (F.map_intertwine_sub_one h₂i (m - k.1))
    else (h₂ (m - k.1) (by omega) (Nat.sub_le m k.1)).tensorMap_right hF₁ hF₂
      (F.map_intertwine_sub_one h₁i k.1)
  convert hg.of_equiv (F.prodEquiv M₁ M₂ m).symm (F.prodEquiv N₁ N₂ m).symm
    (symm_comp_eq_comp_symm (F.prodEquiv_intertwine_sub_one D₁ D₂ m))
    (symm_comp_eq_comp_symm (F.prodEquiv_intertwine_sub_one D₁' D₂' m)) using 1
  rw [LinearEquiv.symm_symm, ← comp_assoc, symm_comp_eq_comp_symm (F.prodEquiv_natural T₁ T₂ m),
    comp_assoc, (F.prodEquiv M₁ M₂ m).symm_comp, comp_id]

section Splitting

variable [Module.Finite K N] {d : ℕ} (hsplit : HasSingleBlockSplitting F p d)
  {D_M : Module.End K M} {D_N : Module.End K N} (hDM : D_M ^ p = 0) (hDN : D_N ^ p = 0)
include hsplit hDM hDN

/-- Multi-block radical-map negligibility in degrees `1 ≤ m ≤ d` from `HasSingleBlockSplitting`. -/
theorem GradedExpAlg.radMap_isNegligible {T : M →ₗ[K] N} (hT : IsInRad p D_M D_N T)
    {m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    IsNegligible p (F.map m (1 + D_M) - 1) (F.map m (1 + D_N) - 1) (F.map m T) :=
  of_singleBlock_jordan (K := K) (m := p) (t := p)
    (P := fun D₁ D₂ f => ∀ k, 1 ≤ k → k ≤ d →
      IsNegligible p (F.map k (1 + D₁) - 1) (F.map k (1 + D₂) - 1) (F.map k f))
    { sub := fun hsub k hk1 _ => VanishesBelow.of_subsingleton
        (hsub.elim (fun h => Or.inl (F.subsingleton_of_subsingleton_of_pos hk1))
          (fun h => Or.inr (F.subsingleton_of_subsingleton_of_pos hk1))) _
      comp := fun hSN hSM h k hk1 hkd => by
        rw [F.map_comp, F.map_comp]
        exact ((h k hk1 hkd).comp_right (F.map_intertwine_sub_one hSM k)).comp_left
          (F.map_intertwine_sub_one hSN k)
      prodMap := fun hD₁ hD₂ _ _ hT₁ hT₂ h₁ h₂ k hk1 hkd =>
        F.isNegligible_map_prodMap hD₁ hD₂ hT₁.intertwine hT₂.intertwine hk1
          (fun j hj1 hjk => h₁ j hj1 (le_trans hjk hkd))
          (fun j hj1 hjk => h₂ j hj1 (le_trans hjk hkd))
      single := fun {_ _} ha1 hap hb1 hbp {_} hT₁ k hk1 hkd =>
        if hkp : p ∣ k then hsplit ha1 hap hb1 hbp hT₁ (Nat.le_of_dvd hk1 hkp) hkd
        else F.isNegligible_map_of_not_dvd (JordanBlock.shift_pow_eq_zero_of_le K hap)
          (hT₁.mono (Nat.sub_le p 1)) hkp }
    hDM hDN hT m hm1 hmd

/-- Theorem A (Generalized Multi-Block Additive Radical Perturbation Negligibility). -/
theorem GradedExpAlg.map_add_sub_isNegligible {f ρ : M →ₗ[K] N} (hf : f ∘ₗ D_M = D_N ∘ₗ f)
    (hρ : IsInRad p D_M D_N ρ) {n : ℕ} (hnd : n ≤ d) :
    IsNegligible p (F.map n (1 + D_M) - 1) (F.map n (1 + D_N) - 1)
      (F.map n (f + ρ) - F.map n f) := by
  rw [F.map_add_sub f ρ n]
  refine VanishesBelow.sum fun k _ => F.vanishesBelow_mulComponent_comp_comulComponent n k.castSucc
    ((F.radMap_isNegligible hsplit hDM hDN hρ (by omega : 1 ≤ n - k.1) (by omega)).tensorMap_right
      (F.map_one_add_sub_one_pow_p_eq_zero hDM k.1)
      (F.map_one_add_sub_one_pow_p_eq_zero hDM (n - k.1)) (F.map_intertwine_sub_one hf k.1))

end Splitting

section IterLayer

variable {D x : Module.End K V} {ε : ℕ} (hD : D ^ p = 0) (h : HasLayerParity p D x ε)
  (hx : ∀ c, 1 ≤ c → c < p →
    IsNilpotent (BottomLayer.map (intertwine_sub_one h.comm) (c - 1)))
include hD h hx

/-- Iterated tensor-power layer-parity transfer from `D ^ p = 0` and bottom-layer nilpotency. -/
theorem hasLayerParity_iterTensor (a : ℕ) :
    HasLayerParity p (iterGroupTensor D a) (iterTensorMap x a) (a * (ε + 1) + 1) ∧
      ∀ c, 1 ≤ c → c < p → IsNilpotent (BottomLayer.map
        (intertwine_sub_one (iterTensorMap_comp_iterGroupTensor h.comm a)) (c - 1)) := by
  induction a with
  | zero =>
    exact ⟨(hasLayerParity_iff_of_equiv ((TensorProduct.rid K K).symm.trans
        (TensorProduct.congr (LinearEquiv.refl K K) (LinearEquiv.funUnique (Fin 1) K K).symm))
        (ext fun _ => by simp [iterGroupTensor, show JordanBlock.shift K 1 = 0 by
          simpa using JordanBlock.shift_pow_eq_zero_of_le K (le_refl 1)])
        (ext fun _ => by simp [iterTensorMap])).mpr
      (hasLayerParity_lTensor_shift (x := (1 : Module.End K K)) fun _ _ => by
        simpa using HasParity.zero (R := K) (M := K) (p := p)),
      fun _ _ _ => ⟨1, BottomLayer.map_pow_eq_zero _ (by simp [iterTensorMap, one_eq_id]) _⟩⟩
  | succ k ih =>
    exact (hasLayerParity_tensor hD (iterGroupTensor_pow_eq_zero (Fact.out : p.Prime).one_le
      choose_prime_cast_eq_zero hD k) h ih.1 hx ih.2).imp_left
      (·.congr_mod (congrArg (· % 2) (by ring)))

/-- Low-degree (`a < p`) automatic layer-parity transfer from `D ^ p = 0`. -/
theorem GradedExpAlg.hasLayerParity_of_lt_prime {a : ℕ} (ha : a < p) :
    HasLayerParity p (F.map a (1 + D) - 1) (F.map a x) (a * (ε + 1) + 1) :=
  (hasLayerParity_iterTensor hD h hx a).1.of_retract
    (F.iterTensorRetract (Ring.isUnit_factorial_of_lt (R := K) ha))
    (F.iterComul_natural x a).symm
    (by simp only [iterTensorRetract, smul_comp, comp_smul, F.iterMul_natural])

end IterLayer

/-- Theorem B (Master `pSplit` Layer-Parity → Parity Engine, all primes `p`, all degrees `n`). -/
theorem GradedExpAlg.hasParity_pSplit {i k r n : ℕ} (hsplit : HasSingleBlockSplitting F p n)
    (h : F.PSplitHypothesis p i k r n) :
    HasParity p (F.map n (JordanBlock.unip K (k * p ^ (i + 1) + r)) - 1)
      (n * (k * p ^ (i + 1) + r - 1) + 1) := by
  obtain ⟨hr, hkp, h1, h2⟩ := h
  have hp : p.Prime := Fact.out
  let q := p ^ (i + 1)
  let w := k * q + r
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [F.map_zero_eq _ id, F.map_id, ← one_eq_id, sub_self]
      simpa using HasParity.zero (R := K) (M := F.obj (Fin w → K) 0) (p := p)
    · have : Subsingleton (Fin w → K) := hw0 ▸ inferInstance
      have := F.subsingleton_of_subsingleton_of_pos (V := Fin w → K) hn1
      exact HasParity.of_subsingleton _
  have hq : 0 < q := pow_pos hp.pos (i + 1)
  obtain ⟨hD₁p, hD₂p, hDp⟩ := JordanBlock.pSplitD_pow_eq_zero K (q := q) hkp
  refine hasParity_pSplit_transfer (mapS := F.map n) hr hkp (F.map_id n)
    (F.mapEquiv n (JordanBlock.pSplitEquiv K (k := k) hq hr)) (fun g₁ g₂ => F.map_comp n g₁ g₂)
    (fun hq' hch' D => F.map_one_add_sub_one_pow hq' hch' D n)
    (fun g => (F.map_comp n _ g).symm.trans
      ((congrArg (F.map n) (intertwine_of_conj_eq rfl)).trans (F.map_comp n _ _)))
    (by simpa [one_eq_id, F.map_id] using F.map_add_sub_isNegligible hsplit hDp hDp (f := 1)
          (by simp [one_eq_id]) (JordanBlock.pSplitRho_vanishesBelow K hq hr p) le_rfl) ?_
  rw [hasLayerParity_iff_of_equiv (F.prodEquiv _ _ n)
      (F.prodEquiv_intertwine_sub_one _ _ n) (F.prodEquiv_natural _ _ n),
    hasLayerParity_directSum_iff]
  have hlt {a b m : ℕ} (ha : a ≤ q) (hmp : m < p) (hpar : 1 ≤ b → b < p → a % 2 = (w + b - 1) % 2)
      (hDbp : ((JordanBlock.shift K b).lTensor (Fin a → K)) ^ p = 0) :
      F.HasPSplitBlockLayerParity p m w a b :=
    (F.hasLayerParity_of_lt_prime hDbp (hasLayerParity_lTensor_shift fun hb1 hbp => by
        simpa [JordanBlock.unip] using HasParity.shift fun _ => hpar hb1 hbp)
      (fun _ _ _ => ⟨q, BottomLayer.map_pow_eq_zero _ (by
        simpa [JordanBlock.rTensor_unip_eq_one_add] using
          JordanBlock.rTensor_shift_pow_eq_zero K ha) _⟩) hmp).congr_mod
      (by rw [show w + 1 = (w - 1) + 2 by omega, mul_add]; omega)
  have hnil {a b m : ℕ} (ha : a ≤ q) :
      (F.map m ((JordanBlock.unip K a).rTensor (Fin b → K)) - 1) ^ q = 0 :=
    (JordanBlock.rTensor_unip_eq_one_add K a (W := Fin b → K)) ▸
      F.map_one_add_sub_one_pow_eq_zero hq
        (choose_prime_pow_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p) _)
        (JordanBlock.rTensor_shift_pow_eq_zero K ha) m
  obtain ⟨hpar1, hpar2⟩ := pSplit_parity (dvd_pow_self p (Nat.succ_ne_zero i))
    (hp.eq_two_or_odd'.elim Or.inr fun ho => Or.inl ho.pow) hr
  intro j
  refine (hasLayerParity_tensor (F.map_one_add_sub_one_pow_p_eq_zero hD₁p j.1)
    (F.map_one_add_sub_one_pow_p_eq_zero hD₂p (n - j.1))
    (if hjp : j.1 < p then hlt (Nat.sub_le q r) hjp hpar1 hD₁p
      else h1 j.1 (not_lt.mp hjp) (Nat.lt_succ_iff.mp j.2))
    (if hbp : n - j.1 < p then hlt hr hbp (fun _ => hpar2) hD₂p
      else h2 (n - j.1) (not_lt.mp hbp) (Nat.sub_le n j.1))
    (fun _ _ _ => ⟨q, BottomLayer.map_pow_eq_zero _ (hnil (Nat.sub_le q r)) _⟩)
    (fun _ _ _ => ⟨q, BottomLayer.map_pow_eq_zero _ (hnil hr) _⟩)).1.congr_mod <| by
    rw [show j.1 * (w - 1) + 1 + ((n - j.1) * (w - 1) + 1) + 1 =
      (j.1 + (n - j.1)) * (w - 1) + 3 by ring, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.2)]
    exact show (n * (w - 1) + 3) % 2 = (n * (w - 1) + 1) % 2 by omega

end FieldEngine

end Core
