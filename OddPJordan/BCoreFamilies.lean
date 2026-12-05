module

public import OddPJordan.SymPKoszul
public import OddPJordan.CommutingCC
public import OddPJordan.LayerSplitting
public import OddPJordan.Theorem3And67

set_option linter.style.header false

/-!
# Unconditional `(B_core)` Families and Extended `solve_thm69`

This file combines the exact degree-`p` Frobenius-quotient theorem `SymPKoszul` with the
module-level `c = p` layer theorem (`blockCount_bottomLayer_extMap_jordanBlock_prime`) and
layer splitting (`kgen_phi_corollaryB`, `pSplit_jordanBlock_equiv`) to establish new
unconditional `(B_core)` and `P(d)` families and extend unconditional `solve_thm69`.

## Main results

1. **`bottomLayer_extMap_p_sub_one`**: for an odd prime `p`, field `K` of characteristic `p`,
   and `M = J_w ⊠ J_{p - 1}^P`, all non-free `P`-layers `F_{c'}^P(Λ^p M)` with `1 ≤ c' ≤ p - 2`
   vanish, and `F_{p - 1}^P(Λ^p M) ≃ₗ[K] SymPModFrob K w p` as `K[x]`-modules.
2. **`extMap_tensor_jordanBlock_dual_equiv`**: `(1 + D, x)`-equivariant exterior duality
   `⋀^r(J_w ⊠ J_c^P) ≃ₗ[K] ⋀^(w * c - r)(J_w ⊠ J_c^P)` for all `r ≤ w * c`.
3. **`HasLayerParity`** closure laws under conjugation, tensor product, direct sum, exterior
   powers of direct sums, `r < p`, duality `r ↔ w * c - r`, and the exact `c = 0, 1, p - 1, p`
   degree-`p` layers.
4. **Unconditional `(B_core)` and `P(d)` theorems**:
   - `bCore_deg3_all_d`: degree-3 `(B_core)` for **all** `d : ℕ` in characteristic `3`.
   - `hasParity_extMap_jordanBlock_char3_lt_18`: full `P(d)` for all even `d < 18` at `p = 3`
     (settling `d = 14, 16`, and all `3^k * e` via `theorem6_mul_prime_pow`).
   - `bCore_degP_of_split`, `bCore_degP_sq_sub`, `bCore_degP_sq_add`: degree-`p` `(B_core)` for
     settled Level-2 splits and all `p^2 ± w` (`1 ≤ w < p`, plus `p^2 - p`).
   - `hasParity_extMap_jordanBlock_level2_settled`, `hasParity_extMap_jordanBlock_sq_sub`,
     `hasParity_extMap_jordanBlock_sq_add`, `hasParity_extMap_jordanBlock_char7_24`: full `P(d)`
     for even `d < 2 * p^2` in these families (including `d = 24` at `p = 7`).
   - `solve_thm69_extended`: unconditional multi-block `solve_thm69` (`HasParity`,
     `n1 (extOdd u) = 0`, `2 ≤ n1 (extEven u)`, `S⁺ ≇ S⁻`) for all very even
     `L = ⨁ J_{p^{k_i} * e_i}` with every `e_i` in any settled even family.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

/-! ### 1. Exact `c = p - 1` Degree-`p` Layer Theorem -/

section LayerPSubOne

variable {K : Type*} [Field K]

/-- Helper: on a free `K[C_p]`-module (`(u - 1)^p = 0`, `∀ c ≠ p, blockCount u c = 0`),
`ker (u - 1) = range ((u - 1)^(p - 1))` and `ker ((u - 1)^(p - 1)) = range (u - 1)`. -/
private lemma free_ker_range_pow_prime {F : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] (p : ℕ) [Fact p.Prime] {u : Module.End K F}
    (hDp : (u - 1) ^ p = 0) (hfree : ∀ c, c ≠ p → blockCount u c = 0) :
    LinearMap.ker (u - 1) = LinearMap.range ((u - 1) ^ (p - 1)) ∧
    LinearMap.ker ((u - 1) ^ (p - 1)) = LinearMap.range (u - 1) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨k, a, e, ha_pos, he, hcard⟩ := exists_piMap_jordanBlock ⟨p, hDp⟩
  have ha_eq : ∀ j : Fin k, a j = p := fun j ↦ by
    by_contra hne
    have h0 := hfree (a j) hne
    rw [hcard (a j) (ha_pos j)] at h0
    have hpos : 0 < (Finset.univ.filter fun i : Fin k ↦ a i = a j).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  have he_sub : ∀ (t : ℕ) (v : F),
      e (((u - 1) ^ t) v) = (LinearMap.piMap fun j ↦ shift K (a j) ^ t) (e v) := by
    intro t
    induction t with
    | zero =>
      intro v; funext j; rfl
    | succ t ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply]
      have h1 : ∀ w, e ((u - 1) w) = (LinearMap.piMap fun j ↦ shift K (a j)) (e w) := fun w ↦ by
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, he]
        funext j
        change jordanBlock K (a j) (e w j) - e w j = shift K (a j) (e w j)
        simp [jordanBlock]
      rw [h1, ih]
      funext j
      change shift K (a j) ((shift K (a j) ^ t) (e v j)) = (shift K (a j) ^ (t + 1)) (e v j)
      rw [pow_succ', Module.End.mul_apply]
  have hshift_ker : ∀ (j : Fin k) (w : Fin (a j) → K),
      shift K (a j) w = 0 ↔ ∃ z, (shift K (a j) ^ (p - 1)) z = w := fun j w ↦ by
    have haj : a j = p := ha_eq j
    constructor
    · intro hw
      refine ⟨fun i ↦ if i.1 = p - 1 then w ⟨0, by omega⟩ else 0, ?_⟩
      funext i
      rw [shift_pow_apply]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]
        simp only [zero_add, show p - 1 < a j by omega, ↓reduceDIte, ↓reduceIte]
      · have hnot : ¬ i.1 + (p - 1) < a j := by omega
        simp only [hnot, ↓reduceDIte]
        have hprev : i.1 - 1 + 1 < a j := by omega
        have h0 := congrFun hw ⟨i.1 - 1, by omega⟩
        rw [show shift K (a j) = shift K (a j) ^ 1 from (pow_one _).symm, shift_pow_apply] at h0
        simp only [hprev, ↓reduceDIte, Pi.zero_apply] at h0
        have hi_eq : (⟨i.1 - 1 + 1, hprev⟩ : Fin (a j)) = i := Fin.ext (by dsimp only; omega)
        rw [hi_eq] at h0
        exact h0.symm
    · rintro ⟨z, rfl⟩
      have hmul : shift K (a j) * shift K (a j) ^ (p - 1) = 0 := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), ← haj, shift_pow_self]
      exact LinearMap.congr_fun hmul z
  have hshift_kerp : ∀ (j : Fin k) (w : Fin (a j) → K),
      (shift K (a j) ^ (p - 1)) w = 0 ↔ ∃ z, shift K (a j) z = w := fun j w ↦ by
    have haj : a j = p := ha_eq j
    constructor
    · intro hw
      have hw_top : w ⟨p - 1, by omega⟩ = 0 := by
        have h0 := congrFun hw ⟨0, by omega⟩
        rw [shift_pow_apply] at h0
        have hlt : 0 + (p - 1) < a j := by omega
        simp only [hlt, ↓reduceDIte, Pi.zero_apply] at h0
        have hidx : (⟨0 + (p - 1), hlt⟩ : Fin (a j)) = ⟨p - 1, by omega⟩ := Fin.ext (zero_add _)
        rwa [hidx] at h0
      refine ⟨fun i ↦ if h : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else 0, ?_⟩
      funext i
      rw [show shift K (a j) = shift K (a j) ^ 1 from (pow_one _).symm, shift_pow_apply]
      by_cases hi : i.1 + 1 < a j
      · simp only [hi, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
      · simp only [hi, ↓reduceDIte]
        have hi_top : i = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi_top, hw_top]
    · rintro ⟨z, rfl⟩
      have hmul : shift K (a j) ^ (p - 1) * shift K (a j) = 0 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), ← haj, shift_pow_self]
      exact LinearMap.congr_fun hmul z
  constructor
  · ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      have hev : ∀ j, shift K (a j) (e v j) = 0 := fun j ↦ by
        have h := congrFun (he_sub 1 v) j
        rw [pow_one, hv, map_zero, Pi.zero_apply] at h
        simpa [pow_one] using h.symm
      choose z hz using fun j ↦ (hshift_ker j (e v j)).mp (hev j)
      refine ⟨e.symm z, e.injective ?_⟩
      rw [he_sub (p - 1), e.apply_symm_apply]
      funext j; exact hz j
    · rintro ⟨z, rfl⟩
      have hmul : (u - 1) * (u - 1) ^ (p - 1) = 0 := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), hDp]
      exact LinearMap.congr_fun hmul z
  · ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      have hev : ∀ j, (shift K (a j) ^ (p - 1)) (e v j) = 0 := fun j ↦ by
        have h := congrFun (he_sub (p - 1) v) j
        rw [hv, map_zero, Pi.zero_apply] at h
        exact h.symm
      choose z hz using fun j ↦ (hshift_kerp j (e v j)).mp (hev j)
      refine ⟨e.symm z, e.injective ?_⟩
      have h1 := he_sub 1 (e.symm z)
      rw [pow_one, e.apply_symm_apply] at h1
      rw [h1]
      funext j
      simpa [pow_one] using hz j
    · rintro ⟨z, rfl⟩
      have hmul : (u - 1) ^ (p - 1) * (u - 1) = 0 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hDp]
      exact LinearMap.congr_fun hmul z

/-- Helper: tensoring a free `K[C_p]`-module on the left with any `K[C_p]`-module yields a free
`K[C_p]`-module. -/
private lemma free_tensor_of_free_left {F M : Type*} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] {uF : Module.End K F} {uM : Module.End K M}
    (hFp : (uF - 1) ^ p = 0) (hMp : (uM - 1) ^ p = 0)
    (hfree : ∀ c, c ≠ p → blockCount uF c = 0) :
    ((TensorProduct.map uF uM - 1) ^ p = 0) ∧
    (∀ c, c ≠ p → blockCount (TensorProduct.map uF uM) c = 0) := by
  have hp : p.Prime := Fact.out
  have hF1 : uF ^ p = 1 := by
    have h := sub_one_pow_prime_pow p uF 1
    rw [pow_one, hFp] at h; exact sub_eq_zero.mp h.symm
  have hM1 : uM ^ p = 1 := by
    have h := sub_one_pow_prime_pow p uM 1
    rw [pow_one, hMp] at h; exact sub_eq_zero.mp h.symm
  have hten_pow : (TensorProduct.map uF uM - 1) ^ p = 0 := by
    rw [← pow_one p, sub_one_pow_prime_pow p _ 1, pow_one]
    have hpow : ∀ t, (TensorProduct.map uF uM) ^ t = TensorProduct.map (uF ^ t) (uM ^ t) := by
      intro t; induction t with
      | zero => apply TensorProduct.ext'; intro a b; simp
      | succ t iht =>
        rw [pow_succ', pow_succ', pow_succ', iht]
        apply TensorProduct.ext'; intro a b; simp
    rw [hpow p, hF1, hM1]
    have h1 : TensorProduct.map (1 : Module.End K F) (1 : Module.End K M) = 1 := by
      apply TensorProduct.ext'; intro a b; simp
    rw [h1, sub_self]
  refine ⟨hten_pow, fun c hcp ↦ ?_⟩
  by_cases hgt : p < c
  · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hten_pow hgt
  · by_cases hc0 : c = 0
    · subst hc0; simp [blockCount]
    · have hcndvd : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      obtain ⟨k, a, e, ha_pos, he, hcard⟩ := exists_piMap_jordanBlock ⟨p, hFp⟩
      have ha_eq : ∀ j : Fin k, a j = p := fun j ↦ by
        by_contra hne
        have h0 := hfree (a j) hne
        rw [hcard (a j) (ha_pos j)] at h0
        have hpos : 0 < (Finset.univ.filter fun i : Fin k ↦ a i = a j).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        omega
      rw [blockCount_tensor_conj e (LinearEquiv.refl K M) (f := uF)
          (f' := LinearMap.piMap fun j ↦ jordanBlock K (a j)) (g := uM) (g' := uM)
          he (fun _ ↦ rfl) c,
        blockCount_tensor_piMap_left]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hconj : blockCount (TensorProduct.map (jordanBlock K (a j)) uM) c =
          blockCount (TensorProduct.map (jordanBlock K p) uM) c := by
        have haux : ∀ {n : ℕ}, n = p →
            blockCount (TensorProduct.map (jordanBlock K n) uM) c =
              blockCount (TensorProduct.map (jordanBlock K p) uM) c := by
          rintro _ rfl; rfl
        exact haux (ha_eq j)
      rw [hconj, blockCount_tensor_comm]
      exact inIp_tensor_jordanBlock_prime p ⟨p, hMp⟩ c hcndvd

/-- Helper: abstract `x`-equivariant isomorphism between two `BottomLayer` spaces, isolating
`LinearEquiv.trans`/`symm`/`bottomLayerEquiv_map` from concrete module types. -/
private def LayerEquiv {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]
    (DM xM : Module.End K M) (hM : Commute DM xM) (cM : ℕ)
    (DN xN : Module.End K N) (hN : Commute DN xN) (cN : ℕ) : Prop :=
  ∃ e : BottomLayer DM cM ≃ₗ[K] BottomLayer DN cN,
    ∀ z, e (bottomLayerMap DM xM hM cM z) = bottomLayerMap DN xN hN cN (e z)

private lemma layerEquiv_trans {M N P : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    {DM xM : Module.End K M} {hM : Commute DM xM} {cM : ℕ}
    {DN xN : Module.End K N} {hN : Commute DN xN} {cN : ℕ}
    {DP xP : Module.End K P} {hP : Commute DP xP} {cP : ℕ}
    (h₁ : LayerEquiv DM xM hM cM DN xN hN cN) (h₂ : LayerEquiv DN xN hN cN DP xP hP cP) :
    LayerEquiv DM xM hM cM DP xP hP cP := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun z ↦ by simp only [LinearEquiv.trans_apply, he₁, he₂]⟩

private lemma layerEquiv_symm {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {DM xM : Module.End K M} {hM : Commute DM xM} {cM : ℕ}
    {DN xN : Module.End K N} {hN : Commute DN xN} {cN : ℕ}
    (h : LayerEquiv DM xM hM cM DN xN hN cN) :
    LayerEquiv DN xN hN cN DM xM hM cM := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun z ↦ ?_⟩
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]

private lemma layerEquiv_of_equiv {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {DM xM : Module.End K M} {hM : Commute DM xM}
    {DN xN : Module.End K N} {hN : Commute DN xN}
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) (c : ℕ) :
    LayerEquiv DM xM hM c DN xN hN c :=
  ⟨bottomLayerEquiv DM DN e heD c, bottomLayerEquiv_map hM hN e heD hex c⟩

private lemma layerEquiv_finrank_eq {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM xM : Module.End K M} {hM : Commute DM xM} {cM : ℕ}
    {DN xN : Module.End K N} {hN : Commute DN xN} {cN : ℕ}
    (h : LayerEquiv DM xM hM cM DN xN hN cN) :
    finrank K (BottomLayer DM cM) = finrank K (BottomLayer DN cN) := by
  obtain ⟨e, _⟩ := h; exact e.finrank_eq

private lemma layerEquiv_trans_any {M N Q : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q]
    {DM xM : Module.End K M} {hM : Commute DM xM} {cM : ℕ}
    {DN xN : Module.End K N} {hN : Commute DN xN} {cN : ℕ}
    {xQ : Module.End K Q}
    (h₁ : LayerEquiv DM xM hM cM DN xN hN cN)
    (h₂ : ∃ e : BottomLayer DN cN ≃ₗ[K] Q, ∀ z, e (bottomLayerMap DN xN hN cN z) = xQ (e z)) :
    ∃ e : BottomLayer DM cM ≃ₗ[K] Q, ∀ z, e (bottomLayerMap DM xM hM cM z) = xQ (e z) := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun z ↦ by simp only [LinearEquiv.trans_apply, he₁, he₂]⟩

private lemma layerEquiv_extMap_of_equiv {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (r : ℕ) {uM xM : Module.End K M} {uN xN : Module.End K N}
    (hM : Commute (extMap r uM - 1) (extMap r xM))
    (hN : Commute (extMap r uN - 1) (extMap r xN))
    (e : M ≃ₗ[K] N) (heU : ∀ v, e (uM v) = uN (e v)) (heX : ∀ v, e (xM v) = xN (e v)) (c : ℕ) :
    LayerEquiv (extMap r uM - 1) (extMap r xM) hM c (extMap r uN - 1) (extMap r xN) hN c := by
  let eExt := extMapLinearEquiv r e
  have heExt_D : ∀ z, eExt ((extMap r uM - 1) z) = (extMap r uN - 1) (eExt z) := fun z ↦ by
    have hlin : (exteriorPower.map r e.toLinearMap).comp (exteriorPower.map r uM) =
        (exteriorPower.map r uN).comp (exteriorPower.map r e.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; exact heU
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    congr 1; exact LinearMap.congr_fun hlin z
  have heExt_X : ∀ z, eExt (extMap r xM z) = extMap r xN (eExt z) := fun z ↦ by
    have hlin : (exteriorPower.map r e.toLinearMap).comp (exteriorPower.map r xM) =
        (exteriorPower.map r xN).comp (exteriorPower.map r e.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; exact heX
    exact LinearMap.congr_fun hlin z
  exact layerEquiv_of_equiv eExt heExt_D heExt_X c

/-- Helper: if `f` commutes with `g` on `M`, then `subWrapEnd f - 1` commutes with
`subWrapEnd g` on any jointly invariant submodule `S`. -/
private lemma subWrapEnd_commute_sub_one {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : Module.End K M} {S : Submodule K M}
    (hf : ∀ x ∈ S, f x ∈ S) (hg : ∀ x ∈ S, g x ∈ S)
    (hcomm : Commute f g) :
    Commute (subWrapEnd f hf - 1) (subWrapEnd g hg) := by
  refine Commute.sub_left ?_ (Commute.one_left _)
  rw [Commute, SemiconjBy]; apply LinearMap.ext; intro z
  apply (subWrapEquiv S).injective; apply Subtype.ext
  exact LinearMap.congr_fun hcomm.eq (subWrapEquiv S z).1

/-- Helper: `BottomLayer` of `ker(π)` when `E = N ⊕ F` (`F` free over `P`, `uPE = 1` on `N`,
`π ∘ uPE = π`, and `π` maps `N` bijectively onto `S ≤ Q`):
layers `1 ≤ c' ≤ p - 2` vanish, and layer `p - 1` is `uA`-equivariantly isomorphic to `Q ⧸ S`. -/
private lemma bottomLayer_ker_pi_of_split {E Q N F K0 : Type*}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    [AddCommGroup K0] [Module K K0] [FiniteDimensional K K0]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {uPE uAE : Module.End K E} {uAQ : Module.End K Q} {uPF : Module.End K F}
    {uPK uAK : Module.End K K0}
    (hcommE : Commute (uPE - 1) uAE) (hcommK : Commute (uPK - 1) uAK)
    (π : E →ₗ[K] Q) (hπ_surj : Function.Surjective π)
    (hπP : ∀ v, π (uPE v) = π v) (hπA : ∀ v, π (uAE v) = uAQ (π v))
    (eK : K0 ≃ₗ[K] LinearMap.ker π)
    (huPK : ∀ z, (eK (uPK z)).1 = uPE (eK z).1)
    (huAK : ∀ z, (eK (uAK z)).1 = uAE (eK z).1)
    (S : Submodule K Q) (hS_inv : ∀ q ∈ S, uAQ q ∈ S)
    (e : E ≃ₗ[K] (N × F))
    (heP : ∀ v, e (uPE v) = LinearMap.prodMap 1 uPF (e v))
    (hFp : (uPF - 1) ^ p = 0) (hfree : ∀ c, c ≠ p → blockCount uPF c = 0)
    (hNS_mem : ∀ n : N, π (e.symm (n, 0)) ∈ S)
    (hNS_inj : ∀ n : N, π (e.symm (n, 0)) = 0 → n = 0)
    (hNS_surj : ∀ s ∈ S, ∃ n : N, π (e.symm (n, 0)) = s) :
    (∀ c', 1 ≤ c' → c' ≤ p - 2 → finrank K (BottomLayer (uPK - 1) c') = 0) ∧
    (∃ eQ : BottomLayer (uPK - 1) (p - 1) ≃ₗ[K] (Q ⧸ S),
      ∀ z, eQ (bottomLayerMap (uPK - 1) uAK hcommK (p - 1) z) =
        Submodule.mapQ S S uAQ (fun q hq ↦ hS_inv q hq) (eQ z)) := by
  set DE : Module.End K E := uPE - 1
  set DK : Module.End K K0 := uPK - 1
  set DF : Module.End K F := uPF - 1
  have heDE1 : ∀ w : E, e (DE w) = (0, DF (e w).2) := fun w ↦ by
    change e (uPE w - w) = (0, uPF (e w).2 - (e w).2)
    rw [map_sub, heP]
    exact Prod.ext (sub_self _) rfl
  have heDE : ∀ (t : ℕ) (v : E), 1 ≤ t → e ((DE ^ t) v) = (0, (DF ^ t) (e v).2) := by
    intro t
    induction t with
    | zero => intro _ h; omega
    | succ t ih =>
      intro v _
      cases t with
      | zero => rw [pow_one, pow_one]; exact heDE1 v
      | succ t =>
        rw [pow_succ' DE, pow_succ' DF, Module.End.mul_apply, Module.End.mul_apply, heDE1,
          ih v (Nat.succ_pos t)]
  have hDE_mem_ker : ∀ v : E, DE v ∈ LinearMap.ker π := fun v ↦ by
    rw [LinearMap.mem_ker]
    change π (uPE v - v) = 0
    rw [map_sub, hπP, sub_self]
  have hDE_pow_mem_ker : ∀ (t : ℕ) (v : E), 1 ≤ t → (DE ^ t) v ∈ LinearMap.ker π := by
    intro t v ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
    rw [pow_succ', Module.End.mul_apply]
    exact hDE_mem_ker _
  have hDK_val : ∀ (t : ℕ) (z : K0), (eK ((DK ^ t) z)).1 = (DE ^ t) (eK z).1 := by
    intro t
    induction t with
    | zero => intro z; rfl
    | succ t ih =>
      intro z
      rw [pow_succ' DK, pow_succ' DE, Module.End.mul_apply, Module.End.mul_apply]
      have h1 : (eK (DK ((DK ^ t) z))).1 = DE (eK ((DK ^ t) z)).1 := by
        simp only [DK, DE, LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
          huPK]
      rw [h1, ih]
  obtain ⟨hF_ker, hF_kerp⟩ := free_ker_range_pow_prime p hFp hfree
  have hker_DK_eq : ∀ z : K0, z ∈ LinearMap.ker DK →
      ∃ v : E, (DE ^ (p - 1)) v = (eK z).1 := by
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hDEz : DE (eK z).1 = 0 := by
      have h1 := hDK_val 1 z; rw [pow_one, pow_one, hz, map_zero] at h1; exact h1.symm
    have hDFz : DF (e (eK z).1).2 = 0 := by
      have h := heDE 1 (eK z).1 le_rfl
      rw [pow_one, pow_one, hDEz, map_zero] at h
      exact (Prod.mk.inj h).2.symm
    have hmem : (e (eK z).1).2 ∈ LinearMap.range (DF ^ (p - 1)) := by
      rw [← hF_ker]; exact hDFz
    obtain ⟨f, hf⟩ := hmem
    have hsub_eq : (eK z).1 =
        e.symm ((e (eK z).1).1, 0) + (DE ^ (p - 1)) (e.symm (0, f)) := by
      apply e.injective
      rw [map_add, e.apply_symm_apply, heDE (p - 1) _ (by omega), e.apply_symm_apply]
      exact Prod.ext (by simp) (by simp [hf])
    have hn0 : (e (eK z).1).1 = 0 := by
      apply hNS_inj
      have hπz : π (eK z).1 = 0 := (eK z).2
      rw [hsub_eq, map_add, LinearMap.mem_ker.mp (hDE_pow_mem_ker (p - 1) _ (by omega)),
        add_zero] at hπz
      exact hπz
    refine ⟨e.symm (0, f), ?_⟩
    rw [hsub_eq, hn0, show (0, (0 : F)) = (0 : N × F) from rfl, map_zero, zero_add]
  have hDE_pow_in_DK : ∀ (t : ℕ) (v : E) (ht : 1 ≤ t),
      eK.symm ⟨(DE ^ t) v, hDE_pow_mem_ker t v ht⟩ ∈ LinearMap.range (DK ^ (t - 1)) := by
    intro t v ht
    refine ⟨eK.symm ⟨DE v, hDE_mem_ker v⟩, ?_⟩
    apply eK.injective; apply Subtype.ext
    rw [hDK_val, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    change (DE ^ (t - 1)) (DE v) = (DE ^ t) v
    rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel ht]
  constructor
  · intro c' hc1 hc'le
    have hsub : Subsingleton (BottomLayer DK c') := by
      refine ⟨fun a b ↦ ?_⟩
      suffices h0 : ∀ x : BottomLayer DK c', x = 0 by rw [h0 a, h0 b]
      intro x
      rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨z, hz⟩, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨hz.1, ?_⟩
      obtain ⟨v, hv⟩ := hker_DK_eq z hz.1
      have hmem_pm2 : z ∈ LinearMap.range (DK ^ (p - 2)) := by
        have h1 := hDE_pow_in_DK (p - 1) v (by omega)
        have hzeq : eK.symm ⟨(DE ^ (p - 1)) v, hDE_pow_mem_ker (p - 1) v (by omega)⟩ = z := by
          apply eK.injective; apply Subtype.ext
          rw [LinearEquiv.apply_symm_apply]; exact hv
        rw [hzeq, show p - 1 - 1 = p - 2 by omega] at h1
        exact h1
      obtain ⟨w, hw⟩ := hmem_pm2
      refine ⟨(DK ^ (p - 2 - c')) w, ?_⟩
      change (DK ^ c') ((DK ^ (p - 2 - c')) w) = z
      rw [← Module.End.mul_apply, ← pow_add, show c' + (p - 2 - c') = p - 2 by omega]
      exact hw
    exact Module.finrank_zero_of_subsingleton
  · have hmem_num : ∀ v : E,
        eK.symm ⟨(DE ^ (p - 1)) v, hDE_pow_mem_ker (p - 1) v (by omega)⟩ ∈ layerNum DK (p - 1) := by
      intro v
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        apply eK.injective; apply Subtype.ext
        rw [show DK _ = (DK ^ 1) _ from by rw [pow_one], hDK_val 1,
          LinearEquiv.apply_symm_apply, pow_one, map_zero]
        change DE ((DE ^ (p - 1)) v) = 0
        apply e.injective
        rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p),
          heDE p v (by omega), hFp, LinearMap.zero_apply, map_zero]; rfl
      · exact SetLike.mem_coe.mpr (hDE_pow_in_DK (p - 1) v (by omega))
    let Φ : E →ₗ[K] BottomLayer DK (p - 1) :=
      { toFun := fun v ↦ Submodule.Quotient.mk ⟨eK.symm
            ⟨(DE ^ (p - 1)) v, hDE_pow_mem_ker (p - 1) v (by omega)⟩, hmem_num v⟩
        map_add' := fun v₁ v₂ ↦ by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]
          congr 1; apply Subtype.ext; apply eK.injective; apply Subtype.ext
          simp [map_add]
        map_smul' := fun c v ↦ by
          change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext; apply eK.injective; apply Subtype.ext
          simp [map_smul] }
    have hΦ_surj : Function.Surjective Φ := by
      intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨v, hv⟩ := hker_DK_eq k hk.1
      refine ⟨v, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply eK.injective; apply Subtype.ext
      rw [LinearEquiv.apply_symm_apply]; exact hv
    have hΦ_A : ∀ v : E, Φ (uAE v) = bottomLayerMap DK uAK hcommK (p - 1) (Φ v) := fun v ↦ by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; apply eK.injective; apply Subtype.ext
      change (eK (eK.symm ⟨(DE ^ (p - 1)) (uAE v), _⟩)).1 =
        (eK (uAK (eK.symm ⟨(DE ^ (p - 1)) v, _⟩))).1
      rw [LinearEquiv.apply_symm_apply, huAK, LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun (hcommE.pow_left (p - 1)).eq v
    let Ψ : E →ₗ[K] (Q ⧸ S) := S.mkQ.comp π
    have hΨ_surj : Function.Surjective Ψ := (Submodule.mkQ_surjective S).comp hπ_surj
    have hΨ_A : ∀ v : E, Ψ (uAE v) =
        Submodule.mapQ S S uAQ (fun q hq ↦ hS_inv q hq) (Ψ v) := fun v ↦ by
      simp [Ψ, hπA]
    have hker_eq : LinearMap.ker Φ = LinearMap.ker Ψ := by
      ext v
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      constructor
      · intro hv
        change Submodule.Quotient.mk _ = (0 : BottomLayer DK (p - 1)) at hv
        rw [Submodule.Quotient.mk_eq_zero] at hv
        obtain ⟨k, hk⟩ := hv.2
        have hDE_eq : (DE ^ (p - 1)) (v - (eK k).1) = 0 := by
          rw [map_sub, sub_eq_zero]
          have h1 := congrArg (fun z : K0 ↦ (eK z).1) hk
          rw [hDK_val] at h1
          simp only [Submodule.coe_subtype, LinearEquiv.apply_symm_apply] at h1
          exact h1.symm
        have hDF_eq : (DF ^ (p - 1)) (e (v - (eK k).1)).2 = 0 := by
          have h := heDE (p - 1) (v - (eK k).1) (by omega)
          rw [hDE_eq, map_zero] at h
          exact (Prod.mk.inj h).2.symm
        have hmem_im : (e (v - (eK k).1)).2 ∈ LinearMap.range DF := by
          rw [← hF_kerp]; exact hDF_eq
        obtain ⟨f, hf⟩ := hmem_im
        have hv_decomp : v - (eK k).1 =
            e.symm ((e (v - (eK k).1)).1, 0) + DE (e.symm (0, f)) := by
          apply e.injective
          rw [map_add, e.apply_symm_apply]
          have h1 := heDE 1 (e.symm (0, f)) le_rfl
          rw [pow_one, pow_one, e.apply_symm_apply] at h1
          rw [h1]
          exact Prod.ext (by simp) (by simp [hf])
        have hπ_eq : π v = π (e.symm ((e (v - (eK k).1)).1, 0)) := by
          have h1 := congrArg π hv_decomp
          rw [map_sub, (eK k).2, sub_zero, map_add,
            LinearMap.mem_ker.mp (hDE_mem_ker _), add_zero] at h1
          exact h1
        change S.mkQ (π v) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hπ_eq]
        exact hNS_mem _
      · intro hv
        change S.mkQ (π v) = 0 at hv
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
        obtain ⟨n, hn⟩ := hNS_surj (π v) hv
        have hk_mem : v - e.symm (n, 0) ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hn, sub_self]
        change Submodule.Quotient.mk _ = (0 : BottomLayer DK (p - 1))
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨(hmem_num v).1, ?_⟩
        refine ⟨eK.symm ⟨v - e.symm (n, 0), hk_mem⟩, ?_⟩
        apply eK.injective; apply Subtype.ext
        rw [hDK_val]
        simp only [Submodule.coe_subtype, LinearEquiv.apply_symm_apply]
        rw [map_sub]
        have hn0 : (DE ^ (p - 1)) (e.symm (n, 0)) = 0 := by
          apply e.injective
          rw [heDE (p - 1) _ (by omega), e.apply_symm_apply, map_zero, map_zero]; rfl
        rw [hn0, sub_zero]
    let eQ : BottomLayer DK (p - 1) ≃ₗ[K] (Q ⧸ S) :=
      (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).symm.trans
        ((Submodule.quotEquivOfEq _ _ hker_eq).trans
          (LinearMap.quotKerEquivOfSurjective Ψ hΨ_surj))
    have heQ_apply : ∀ w : E, eQ (Φ w) = Ψ w := fun w ↦ by
      have hL : (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).symm (Φ w) =
          Submodule.Quotient.mk w := by
        apply (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj).injective
        rw [LinearEquiv.apply_symm_apply]; rfl
      simp only [eQ, LinearEquiv.trans_apply, hL]
      rfl
    refine ⟨eQ, fun z ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hΦ_surj z
    rw [← hΦ_A v, heQ_apply (uAE v), heQ_apply v, hΨ_A v]

/-- Block-triangular index equivalence `Fin w × Fin p ≃ Fin (w * (p - 1) + w)` placing `j < p - 1`
in the first `w * (p - 1)` coordinates and `j = p - 1` in the last `w` coordinates. -/
private def prodBlockIdx (w p : ℕ) (hp2 : 2 ≤ p) :
    Fin w × Fin p ≃ Fin (w * (p - 1) + w) where
  toFun := fun ⟨i, j⟩ ↦
    if h : j.1 < p - 1 then
      Fin.castAdd w ⟨i.1 * (p - 1) + j.1, by
        have h1 : (i.1 + 1) * (p - 1) ≤ w * (p - 1) := Nat.mul_le_mul_right _ i.2
        rw [add_mul, one_mul] at h1; omega⟩
    else
      Fin.natAdd (w * (p - 1)) i
  invFun := fun t ↦
    if h : t.1 < w * (p - 1) then
      (⟨t.1 / (p - 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (mul_comm _ _))⟩,
       ⟨t.1 % (p - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩)
    else
      (⟨t.1 - w * (p - 1), by omega⟩, ⟨p - 1, by omega⟩)
  left_inv := by
    rintro ⟨i, j⟩
    dsimp only
    by_cases h : j.1 < p - 1
    · have hlt : i.1 * (p - 1) + j.1 < w * (p - 1) := by
        have h1 : (i.1 + 1) * (p - 1) ≤ w * (p - 1) := Nat.mul_le_mul_right _ i.2
        rw [add_mul, one_mul] at h1; omega
      simp only [h, ↓reduceDIte, Fin.val_castAdd, hlt]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · simp only
        rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p - 1), Nat.div_eq_of_lt h,
          zero_add]
      · simp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]
    · have hge : ¬ w * (p - 1) + i.1 < w * (p - 1) := by omega
      simp only [h, ↓reduceDIte, Fin.val_natAdd, hge]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  right_inv := by
    intro t
    dsimp only
    by_cases h : t.1 < w * (p - 1)
    · have hmod : t.1 % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
      simp only [h, ↓reduceDIte, hmod]
      apply Fin.ext
      simp only [Fin.val_castAdd]
      rw [mul_comm, Nat.div_add_mod]
    · have hnot : ¬ p - 1 < p - 1 := Nat.lt_irrefl _
      simp only [h, ↓reduceDIte, hnot]
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega

/-- Index equivalence `Fin w × Fin (p - 1) ≃ Fin (w * (p - 1))`. -/
private def prodSubIdx (w p : ℕ) (hp2 : 2 ≤ p) :
    Fin w × Fin (p - 1) ≃ Fin (w * (p - 1)) where
  toFun := fun ⟨i, j⟩ ↦
    ⟨i.1 * (p - 1) + j.1, by
      have h1 : (i.1 + 1) * (p - 1) ≤ w * (p - 1) := Nat.mul_le_mul_right _ i.2
      rw [add_mul, one_mul] at h1; omega⟩
  invFun := fun t ↦
    (⟨t.1 / (p - 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.2 (mul_comm _ _))⟩,
     ⟨t.1 % (p - 1), Nat.mod_lt _ (by omega)⟩)
  left_inv := by
    rintro ⟨i, j⟩
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < p - 1), Nat.div_eq_of_lt j.2,
        zero_add]
    · dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  right_inv := by
    intro t
    apply Fin.ext; dsimp only
    rw [mul_comm, Nat.div_add_mod]

/-- Block-triangular tensor equivalence `(K^w ⊗ K^p) ≃ₗ[K] K^(w*(p-1) + w)`. -/
private noncomputable def prodBlockEquiv (K : Type*) [Field K] (w p : ℕ) (hp2 : 2 ≤ p) :
    ((Fin w → K) ⊗[K] (Fin p → K)) ≃ₗ[K] (Fin (w * (p - 1) + w) → K) :=
  (prodFunEquivTensor K (Fin w) (Fin p)).symm.trans
    (LinearEquiv.funCongrLeft K K (prodBlockIdx w p hp2).symm)

/-- Subspace tensor equivalence `(K^w ⊗ K^(p-1)) ≃ₗ[K] K^(w*(p-1))`. -/
private noncomputable def prodSubEquiv (K : Type*) [Field K] (w p : ℕ) (hp2 : 2 ≤ p) :
    ((Fin w → K) ⊗[K] (Fin (p - 1) → K)) ≃ₗ[K] (Fin (w * (p - 1)) → K) :=
  (prodFunEquivTensor K (Fin w) (Fin (p - 1))).symm.trans
    (LinearEquiv.funCongrLeft K K (prodSubIdx w p hp2).symm)

private noncomputable def prodBlockOpP (K : Type*) [Field K] (w p : ℕ) (hp2 : 2 ≤ p) :
    Module.End K (Fin (w * (p - 1) + w) → K) :=
  (prodBlockEquiv K w p hp2).conj (TensorProduct.map 1 (jordanBlock K p))

private noncomputable def prodBlockOpA (K : Type*) [Field K] (w p : ℕ) (hp2 : 2 ≤ p) :
    Module.End K (Fin (w * (p - 1) + w) → K) :=
  (prodBlockEquiv K w p hp2).conj (TensorProduct.map (jordanBlock K w) 1)

private noncomputable def prodSubOpP (K : Type*) [Field K] (w p : ℕ) (hp2 : 2 ≤ p) :
    Module.End K (Fin (w * (p - 1)) → K) :=
  (prodSubEquiv K w p hp2).conj (TensorProduct.map 1 (jordanBlock K (p - 1)))

private noncomputable def prodSubOpA (K : Type*) [Field K] (w p : ℕ) (hp2 : 2 ≤ p) :
    Module.End K (Fin (w * (p - 1)) → K) :=
  (prodSubEquiv K w p hp2).conj (TensorProduct.map (jordanBlock K w) 1)

/-- Helper: conjugating `(f - 1) ^ k` along a linear equivalence. -/
private lemma pow_sub_one_conj {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N)
    {f : Module.End K M} {g : Module.End K N} (he : ∀ x, e (f x) = g (e x)) :
    ∀ (k : ℕ) (x : M), e (((f - 1) ^ k) x) = ((g - 1) ^ k) (e x) := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [pow_succ' (f - 1), pow_succ' (g - 1), Module.End.mul_apply, Module.End.mul_apply]
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, he, ih]

/-- Helper: `polyAct` is multiplicative in `Module.End`. -/
private lemma polyAct_comp_end {n : ℕ} (u₁ u₂ : Module.End K (Fin n → K)) :
    (polyAct K u₁).comp (polyAct K u₂) = polyAct K (u₁ * u₂) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, polyAct, MvPolynomial.aeval_X, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu₂ : u₂ (Pi.single i 1) = ∑ t, u₂ (Pi.single i 1) t • Pi.single t 1 := by
    funext s; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ t, u₂ (Pi.single i 1) t * u₁ (Pi.single t 1) j = (u₁ * u₂) (Pi.single i 1) j := by
    rw [Module.End.mul_apply]; conv_rhs => rw [hu₂]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ by rw [map_smul]; rfl
  rw [← hsum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul]

/-- Helper: `(Fin p → K) ≃ₗ[K] (ZMod p → K)` conjugating `jordanBlock K p` to `cycOp K p`. -/
private noncomputable def cycOpEquivPrime (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (Fin p → K) ≃ₗ[K] (ZMod p → K) :=
  ((LinearEquiv.funCongrLeft K K (finCongr (pow_one p))).trans (cycOpEquiv K p 1)).trans
    (LinearEquiv.funCongrLeft K K (ZMod.ringEquivCongr (pow_one p).symm).toEquiv)

private lemma cycOpEquivPrime_map (p : ℕ) [Fact p.Prime] [CharP K p] (v : Fin p → K) :
    cycOpEquivPrime K p (jordanBlock K p v) = cycOp K p (cycOpEquivPrime K p v) := by
  have h1 : ∀ {p₁ p₂ : ℕ} (hq : p₁ = p₂) (v : Fin p₁ → K),
      (LinearEquiv.funCongrLeft K K (finCongr hq.symm)) (jordanBlock K p₁ v) =
        jordanBlock K p₂ ((LinearEquiv.funCongrLeft K K (finCongr hq.symm)) v) := by
    rintro _ _ rfl _; rfl
  have h2 : ∀ (w : ZMod (p ^ 1) → K),
      LinearEquiv.funCongrLeft K K (ZMod.ringEquivCongr (pow_one p).symm).toEquiv
          (cycOp K (p ^ 1) w) =
        cycOp K p (LinearEquiv.funCongrLeft K K
          (ZMod.ringEquivCongr (pow_one p).symm).toEquiv w) := fun w ↦ by
    funext a
    change w ((ZMod.ringEquivCongr (pow_one p).symm) a - 1) =
      w ((ZMod.ringEquivCongr (pow_one p).symm) (a - 1))
    rw [map_sub, map_one]
  have h3 : LinearEquiv.funCongrLeft K K (finCongr (pow_one p)) (jordanBlock K p v) =
      jordanBlock K (p ^ 1) (LinearEquiv.funCongrLeft K K (finCongr (pow_one p)) v) :=
    h1 (pow_one p).symm v
  simp only [cycOpEquivPrime, LinearEquiv.trans_apply]
  rw [h3, cycOpEquiv_map]
  exact h2 _

private lemma cycOpEquivPrime_symm_top (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ c₀ : K, c₀ ≠ 0 ∧ ∀ a : ZMod p,
      (cycOpEquivPrime K p).symm (Pi.single a 1) ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos
        Nat.one_pos⟩ = c₀ := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have htop_lt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
  have hstep : ∀ a : ZMod p,
      (cycOpEquivPrime K p).symm (Pi.single (a + 1) 1) =
        jordanBlock K p ((cycOpEquivPrime K p).symm (Pi.single a 1)) := fun a ↦ by
    apply (cycOpEquivPrime K p).injective
    rw [LinearEquiv.apply_symm_apply, cycOpEquivPrime_map, LinearEquiv.apply_symm_apply]
    funext b
    change Pi.single (M := fun _ : ZMod p ↦ K) (a + 1) (1 : K) b =
      Pi.single (M := fun _ : ZMod p ↦ K) a (1 : K) (b - 1)
    simp only [Pi.single_apply]
    have hiff : b = a + 1 ↔ b - 1 = a := ⟨fun h ↦ by rw [h, add_sub_cancel_right],
      fun h ↦ by rw [← h, sub_add_cancel]⟩
    simp [hiff]
  have hjb_top : ∀ v : Fin p → K, jordanBlock K p v ⟨p - 1, htop_lt⟩ = v ⟨p - 1, htop_lt⟩ := by
    intro v
    have hnot : ¬ p - 1 + 1 < p := by omega
    simp [jordanBlock, shift, hnot]
  have hconst_nat : ∀ n : ℕ,
      (cycOpEquivPrime K p).symm (Pi.single (n : ZMod p) 1) ⟨p - 1, htop_lt⟩ =
        (cycOpEquivPrime K p).symm (Pi.single 0 1) ⟨p - 1, htop_lt⟩ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, hstep, hjb_top, ih]
  have hconst : ∀ a : ZMod p,
      (cycOpEquivPrime K p).symm (Pi.single a 1) ⟨p - 1, htop_lt⟩ =
        (cycOpEquivPrime K p).symm (Pi.single 0 1) ⟨p - 1, htop_lt⟩ := fun a ↦ by
    rw [← ZMod.natCast_zmod_val a]; exact hconst_nat a.val
  refine ⟨(cycOpEquivPrime K p).symm (Pi.single 0 1) ⟨p - 1, htop_lt⟩, ?_, hconst⟩
  intro h0
  have hall : ∀ v : Fin p → K, v ⟨p - 1, htop_lt⟩ = 0 := fun v ↦ by
    set w := cycOpEquivPrime K p v
    have hw : w = ∑ a : ZMod p, w a • Pi.single a (1 : K) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    have hv : v = ∑ a : ZMod p, w a • (cycOpEquivPrime K p).symm (Pi.single a 1) := by
      rw [← (cycOpEquivPrime K p).symm_apply_apply v]
      conv_lhs => rw [show cycOpEquivPrime K p v = w from rfl, hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
    rw [hv, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [hconst a, h0]
  have h1 := hall (Pi.single ⟨p - 1, htop_lt⟩ 1)
  simp at h1

/-- Product shift permutation `(i, a) ↦ (i, a + 1)` on `Fin w × ZMod p`. -/
private def prodShiftPerm (w p : ℕ) : Equiv.Perm (Fin w × ZMod p) where
  toFun x := (x.1, x.2 + 1)
  invFun x := (x.1, x.2 - 1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

/-- Coordinate equivalence `(Fin (w * (p - 1) + w) → K) ≃ₗ[K] (Fin w × ZMod p → K)` conjugating
`prodBlockOpP` to `permOp K (prodShiftPerm w p)`. -/
private noncomputable def prodCycEquiv (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (w : ℕ) (hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le) :
    (Fin (w * (p - 1) + w) → K) ≃ₗ[K] (Fin w × ZMod p → K) :=
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  (prodBlockEquiv K w p hp2).symm.trans
    ((TensorProduct.congr (LinearEquiv.refl K _) (cycOpEquivPrime K p)).trans
      (prodFunEquivTensor K (Fin w) (ZMod p)).symm)

private lemma prodCycEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (hp2 : 2 ≤ p)
    (v : Fin (w * (p - 1) + w) → K) :
    prodCycEquiv K p w hp2 (prodBlockOpP K w p hp2 v) =
      permOp K (prodShiftPerm w p) (prodCycEquiv K p w hp2 v) := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hpf_perm : prodFunOp (1 : Module.End K (Fin w → K)) (cycOp K p) =
      permOp K (prodShiftPerm w p) := by
    apply LinearMap.ext; intro u; funext ⟨i, a⟩
    change ∑ i' : Fin w, ∑ b : ZMod p,
        (1 : Module.End K (Fin w → K)) (Pi.single i' 1) i *
          cycOp K p (Pi.single b 1) a * u (i', b) = u (i, a - 1)
    rw [Finset.sum_eq_single i]
    · simp only [Module.End.one_apply, Pi.single_eq_same, one_mul]
      rw [Finset.sum_eq_single (a - 1)]
      · change Pi.single (M := fun _ : ZMod p ↦ K) (a - 1) (1 : K) (a - 1) * u (i, a - 1) =
          u (i, a - 1)
        simp
      · intro b _ hb
        change Pi.single (M := fun _ : ZMod p ↦ K) b (1 : K) (a - 1) * u (i, b) = 0
        simp [Pi.single_eq_of_ne (Ne.symm hb)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Module.End.one_apply, Pi.single_eq_of_ne (Ne.symm hi')]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hpf_perm]
  apply (prodFunEquivTensor K (Fin w) (ZMod p)).injective
  simp only [prodCycEquiv, prodBlockOpP, LinearEquiv.trans_apply, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, prodFunEquivTensor_map]
  induction (prodBlockEquiv K w p hp2).symm v using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      Module.End.one_apply, cycOpEquivPrime_map]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma prodCycEquiv_symm_top (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (hp2 : 2 ≤ p)
    {c₀ : K} (hc₀ : ∀ a : ZMod p,
      (cycOpEquivPrime K p).symm (Pi.single a 1) ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos
        Nat.one_pos⟩ = c₀)
    (i₀ j : Fin w) (a : ZMod p) :
    (prodCycEquiv K p w hp2).symm (Pi.single (i₀, a) 1) (Fin.natAdd (w * (p - 1)) j) =
      if j = i₀ then c₀ else 0 := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have htop_lt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
  have hsingle_ten : prodFunEquivTensor K (Fin w) (ZMod p) (Pi.single (i₀, a) 1) =
      Pi.single i₀ (1 : K) ⊗ₜ[K] Pi.single a (1 : K) := by
    apply (prodFunEquivTensor K (Fin w) (ZMod p)).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext ⟨i', b⟩
    change Pi.single (M := fun _ : Fin w × ZMod p ↦ K) (i₀, a) (1 : K) (i', b) =
      Pi.single (M := fun _ : Fin w ↦ K) i₀ (1 : K) i' *
        Pi.single (M := fun _ : ZMod p ↦ K) a (1 : K) b
    by_cases hi : i' = i₀ <;> by_cases hb : b = a <;> simp [hi, hb]
  have heIdx_top : prodBlockIdx w p hp2 (j, ⟨p - 1, htop_lt⟩) = Fin.natAdd (w * (p - 1)) j := by
    simp only [prodBlockIdx, Equiv.coe_fn_mk, show ¬ p - 1 < p - 1 from Nat.lt_irrefl _,
      ↓reduceDIte]
  have heIdx_symm : (prodBlockIdx w p hp2).symm (Fin.natAdd (w * (p - 1)) j) =
      (j, ⟨p - 1, htop_lt⟩) := by
    rw [← heIdx_top, Equiv.symm_apply_apply]
  have hval : (prodCycEquiv K p w hp2).symm (Pi.single (i₀, a) 1) =
      prodBlockEquiv K w p hp2
        (Pi.single i₀ (1 : K) ⊗ₜ[K] (cycOpEquivPrime K p).symm (Pi.single a 1)) := by
    simp only [prodCycEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hsingle_ten,
      TensorProduct.congr_symm, TensorProduct.congr_tmul, LinearEquiv.refl_symm,
      LinearEquiv.refl_apply]
  rw [hval]
  change (prodFunEquivTensor K (Fin w) (Fin p)).symm
      (Pi.single i₀ (1 : K) ⊗ₜ[K] (cycOpEquivPrime K p).symm (Pi.single a 1))
      ((prodBlockIdx w p hp2).symm (Fin.natAdd (w * (p - 1)) j)) = _
  rw [heIdx_symm]
  change Pi.single (M := fun _ : Fin w ↦ K) i₀ (1 : K) j *
      (cycOpEquivPrime K p).symm (Pi.single a 1) ⟨p - 1, htop_lt⟩ = _
  rw [hc₀ a]
  by_cases hj : j = i₀ <;> simp [hj]

/-- Algebra equivalence `K[Fin (m + w)] ≃ₐ[K] K[Fin w × ZMod p]` induced by `prodCycEquiv`. -/
private noncomputable def prodCycPolyAlgEquiv (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (w : ℕ) (hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le) :
    MvPolynomial (Fin (w * (p - 1) + w)) K ≃ₐ[K] MvPolynomial (Fin w × ZMod p) K := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e := prodCycEquiv K p w hp2
  let toA : MvPolynomial (Fin (w * (p - 1) + w)) K →ₐ[K] MvPolynomial (Fin w × ZMod p) K :=
    MvPolynomial.aeval fun t ↦ ∑ x : Fin w × ZMod p, e (Pi.single t 1) x • MvPolynomial.X x
  let invA : MvPolynomial (Fin w × ZMod p) K →ₐ[K] MvPolynomial (Fin (w * (p - 1) + w)) K :=
    MvPolynomial.aeval fun x ↦ ∑ t, e.symm (Pi.single x 1) t • MvPolynomial.X t
  refine AlgEquiv.ofAlgHom toA invA ?_ ?_
  · apply MvPolynomial.algHom_ext; intro x
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toA, invA, MvPolynomial.aeval_X, map_sum,
      map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ y : Fin w × ZMod p,
        ∑ t, e.symm (Pi.single x 1) t • e (Pi.single t 1) y •
            (MvPolynomial.X y : MvPolynomial (Fin w × ZMod p) K) =
          (Pi.single (M := fun _ : Fin w × ZMod p ↦ K) x (1 : K) y) • MvPolynomial.X y :=
      fun y ↦ by
        have hvec : e.symm (Pi.single x 1) = ∑ t, e.symm (Pi.single x 1) t • Pi.single t 1 := by
          funext s; simp [Finset.sum_apply, Pi.single_apply]
        have hev : ∑ t, e.symm (Pi.single x 1) t * e (Pi.single t 1) y =
            Pi.single (M := fun _ : Fin w × ZMod p ↦ K) x (1 : K) y := by
          have h1 := congrFun (e.apply_symm_apply (Pi.single x 1)) y
          conv_rhs => rw [← h1, hvec]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [map_smul]; rfl
        rw [← hev, Finset.sum_smul]
        refine Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro h; exact (h (Finset.mem_univ x)).elim
  · apply MvPolynomial.algHom_ext; intro t
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toA, invA, MvPolynomial.aeval_X, map_sum,
      map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ s : Fin (w * (p - 1) + w),
        ∑ x : Fin w × ZMod p, e (Pi.single t 1) x • e.symm (Pi.single x 1) s •
            (MvPolynomial.X s : MvPolynomial (Fin (w * (p - 1) + w)) K) =
          (Pi.single (M := fun _ : Fin (w * (p - 1) + w) ↦ K) t (1 : K) s) • MvPolynomial.X s :=
      fun s ↦ by
        have hvec : e (Pi.single t 1) = ∑ x, e (Pi.single t 1) x • Pi.single x 1 := by
          funext y; simp [Finset.sum_apply, Pi.single_apply]
        have hev : ∑ x, e (Pi.single t 1) x * e.symm (Pi.single x 1) s =
            Pi.single (M := fun _ : Fin (w * (p - 1) + w) ↦ K) t (1 : K) s := by
          have h1 := congrFun (e.symm_apply_apply (Pi.single t 1)) s
          conv_rhs => rw [← h1, hvec]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun x _ ↦ by rw [map_smul]; rfl
        rw [← hev, Finset.sum_smul]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro h; exact (h (Finset.mem_univ t)).elim

private lemma prodCycPolyAlgEquiv_apply (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (hp2 : 2 ≤ p)
    (g : MvPolynomial (Fin (w * (p - 1) + w)) K) :
    prodCycPolyAlgEquiv K p w hp2 g =
      MvPolynomial.aeval (fun t ↦ ∑ x : Fin w × ZMod p,
        prodCycEquiv K p w hp2 (Pi.single t 1) x • MvPolynomial.X x) g := rfl

private lemma prodCycPolyAlgEquiv_symm_apply (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ)
    (hp2 : 2 ≤ p) (g : MvPolynomial (Fin w × ZMod p) K) :
    (prodCycPolyAlgEquiv K p w hp2).symm g =
      MvPolynomial.aeval (fun x ↦ ∑ t,
        (prodCycEquiv K p w hp2).symm (Pi.single x 1) t • MvPolynomial.X t) g := rfl

private lemma prodCycPolyAlgEquiv_polyAct (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (hp2 : 2 ≤ p)
    (g : MvPolynomial (Fin (w * (p - 1) + w)) K) :
    prodCycPolyAlgEquiv K p w hp2 (polyAct K (prodBlockOpP K w p hp2) g) =
      MvPolynomial.rename (prodShiftPerm w p) (prodCycPolyAlgEquiv K p w hp2 g) := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcomp : (prodCycPolyAlgEquiv K p w hp2).toAlgHom.comp
        (polyAct K (prodBlockOpP K w p hp2)) =
      (MvPolynomial.rename (prodShiftPerm w p)).comp (prodCycPolyAlgEquiv K p w hp2).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro t
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, polyAct, MvPolynomial.aeval_X, map_sum,
      map_smul, prodCycPolyAlgEquiv, AlgEquiv.ofAlgHom_apply, Finset.smul_sum,
      MvPolynomial.rename_X]
    rw [Finset.sum_comm]
    have hL : ∀ x : Fin w × ZMod p,
        ∑ s, prodBlockOpP K w p hp2 (Pi.single t 1) s •
            prodCycEquiv K p w hp2 (Pi.single s 1) x •
            (MvPolynomial.X x : MvPolynomial (Fin w × ZMod p) K) =
          prodCycEquiv K p w hp2 (Pi.single t 1) ((prodShiftPerm w p).symm x) • MvPolynomial.X x :=
      fun x ↦ by
        have hvec : prodBlockOpP K w p hp2 (Pi.single t 1) =
            ∑ s, prodBlockOpP K w p hp2 (Pi.single t 1) s • Pi.single s 1 := by
          funext u; simp [Finset.sum_apply, Pi.single_apply]
        have hcoeff : ∑ s, prodBlockOpP K w p hp2 (Pi.single t 1) s *
              prodCycEquiv K p w hp2 (Pi.single s 1) x =
            prodCycEquiv K p w hp2 (Pi.single t 1) ((prodShiftPerm w p).symm x) := by
          have hmap := congrFun (prodCycEquiv_map (K := K) p w hp2 (Pi.single t 1)) x
          rw [permOp_apply] at hmap
          rw [← hmap]; conv_rhs => rw [hvec]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun s _ ↦ by rw [map_smul]; rfl
        rw [← hcoeff, Finset.sum_smul]
        refine Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]
    simp_rw [hL]
    exact Fintype.sum_equiv (prodShiftPerm w p).symm _ _ fun x ↦ by
      simp only [Equiv.apply_symm_apply]
  exact AlgHom.congr_fun hcomp g

private lemma prodCycPolyAlgEquiv_symm_quot (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ)
    (hp2 : 2 ≤ p) {c₀ : K} (hc₀ : ∀ a : ZMod p,
      (cycOpEquivPrime K p).symm (Pi.single a 1) ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos
        Nat.one_pos⟩ = c₀)
    (i₀ : Fin w) (a : ZMod p) :
    polyQuotAlgHom K (w * (p - 1)) w
      ((prodCycPolyAlgEquiv K p w hp2).symm (MvPolynomial.X (i₀, a))) =
      c₀ • MvPolynomial.X i₀ := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set m := w * (p - 1)
  rw [prodCycPolyAlgEquiv_symm_apply, MvPolynomial.aeval_X]
  rw [map_sum, Fin.sum_univ_add]
  have hleft : ∑ t : Fin m, polyQuotAlgHom K m w
      ((prodCycEquiv K p w hp2).symm (Pi.single (i₀, a) 1) (Fin.castAdd w t) •
        MvPolynomial.X (Fin.castAdd w t)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      rw [map_smul, polyQuotAlgHom, MvPolynomial.aeval_X]
      have hlt : ¬ m ≤ (Fin.castAdd w t).1 := Nat.not_le_of_lt t.2
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hlt, smul_zero]
  rw [hleft, zero_add]
  rw [Finset.sum_eq_single i₀]
  · rw [map_smul, polyQuotAlgHom, MvPolynomial.aeval_X,
      prodCycEquiv_symm_top p w hp2 hc₀ i₀ i₀ a]
    have hge : w * (p - 1) ≤ (Fin.natAdd (w * (p - 1)) i₀).1 := Nat.le_add_right _ _
    simp only [↓reduceIte, hge, ↓reduceDIte]
    have hidx : (⟨(Fin.natAdd (w * (p - 1)) i₀).1 - w * (p - 1),
        by have := i₀.2; dsimp [Fin.natAdd]; omega⟩ : Fin w) = i₀ :=
      Fin.ext (by simp [Fin.natAdd])
    rw [hidx]
  · intro j _ hj
    rw [map_smul, prodCycEquiv_symm_top p w hp2 hc₀ i₀ j a]
    simp only [hj, ↓reduceIte, zero_smul]
  · intro h; exact (h (Finset.mem_univ i₀)).elim

/-- Degree-`k` monomial exponents on `Fin w × ZMod p`. -/
private abbrev MonIdxProd (w p k : ℕ) [NeZero p] :=
  {α : Fin w × ZMod p → Fin (k + 1) // ∑ x, (α x).1 = k}

/-- Monomial-shift permutation `α ↦ (i, a) ↦ α (i, a - 1)` on `MonIdxProd w p k`. -/
private def monProdShiftPerm (w p k : ℕ) [NeZero p] : Equiv.Perm (MonIdxProd w p k) where
  toFun α := ⟨fun x ↦ α.1 ((prodShiftPerm w p).symm x),
    (Fintype.sum_equiv (prodShiftPerm w p).symm _ (fun x ↦ (α.1 x).1) fun _ ↦ rfl).trans α.2⟩
  invFun α := ⟨fun x ↦ α.1 (prodShiftPerm w p x),
    (Fintype.sum_equiv (prodShiftPerm w p) _ (fun x ↦ (α.1 x).1) fun _ ↦ rfl).trans α.2⟩
  left_inv α := Subtype.ext <| funext fun x ↦ by simp
  right_inv α := Subtype.ext <| funext fun x ↦ by simp

private lemma monProdShiftPerm_pow (w p k : ℕ) [NeZero p] (t : ℕ) (α : MonIdxProd w p k)
    (i : Fin w) (a : ZMod p) :
    ((monProdShiftPerm w p k ^ t) α).1 (i, a) = α.1 (i, a - t) := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((monProdShiftPerm w p k ^ t) α).1 (i, a - 1) = _
    rw [ih]
    exact congrArg (fun b ↦ α.1 (i, b)) (by push_cast; ring)

private lemma monProdShiftPerm_pow_self (w p k : ℕ) [NeZero p] :
    monProdShiftPerm w p k ^ p = 1 := by
  ext α ⟨i, a⟩
  exact congrArg Fin.val (by
    change ((monProdShiftPerm w p k ^ p) α).1 (i, a) = α.1 (i, a)
    rw [monProdShiftPerm_pow, ZMod.natCast_self, sub_zero])

private lemma monProdShiftPerm_stabilizer_eq (p : ℕ) [Fact p.Prime] (w k : ℕ)
    {t : ℕ} (ht0 : 0 < t) (htp : t < p)
    (α : MonIdxProd w p k)
    (hstab : (monProdShiftPerm w p k ^ t) α = α) :
    monProdShiftPerm w p k α = α := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hpow : ∀ n : ℕ, (monProdShiftPerm w p k ^ (n * t)) α = α := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hstab, ih]
  have ht_ne : (t : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
    exact absurd (Nat.le_of_dvd ht0 hdvd) (not_le_of_gt htp)
  set inv_t : ZMod p := (t : ZMod p)⁻¹
  have hmul : (inv_t.val : ZMod p) * (t : ZMod p) = 1 := by
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ ht_ne]
  apply Subtype.ext; funext ⟨i, a⟩
  have h1 := congrArg (fun β : MonIdxProd w p k ↦ β.1 (i, a)) (hpow inv_t.val)
  rw [monProdShiftPerm_pow] at h1
  have hcast : ((inv_t.val * t : ℕ) : ZMod p) = 1 := by rw [Nat.cast_mul]; exact hmul
  rw [hcast] at h1
  exact h1

/-- Linear equivalence `PolyDeg K (m + w) k ≃ₗ[K] (MonIdxProd w p k → K)` conjugating
`polyDegAct K (prodBlockOpP K w p hp2) k` to `permOp K (monProdShiftPerm w p k)`. -/
private noncomputable def polyDegProdCycModel (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (w k : ℕ) (hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    PolyDeg K (w * (p - 1) + w) k ≃ₗ[K] (MonIdxProd w p k → K) := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let eAlg := prodCycPolyAlgEquiv K p w hp2
  have hhom : ∀ {ι σ : Type} [Fintype ι] (L : ι → MvPolynomial σ K)
      (hL : ∀ i, (L i).IsHomogeneous 1) {f : MvPolynomial ι K} (hf : f.IsHomogeneous k),
      (MvPolynomial.aeval L f).IsHomogeneous k := by
    intro ι σ _ L hL f hf
    rw [f.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hwt : Finsupp.weight 1 m = k := hf (MvPolynomial.mem_support_iff.mp hm)
    have hsum : ∑ i : ι, m i = k := by
      rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hprod : (∏ i : ι, L i ^ m i).IsHomogeneous k := by
      rw [← hsum]
      refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
      simpa [one_mul] using (hL i).pow (m i)
    simpa using (MvPolynomial.isHomogeneous_C σ (f.coeff m)).mul hprod
  have hto_hom : ∀ f : PolyDeg K (w * (p - 1) + w) k, (eAlg f.1).IsHomogeneous k := fun f ↦ by
    rw [show eAlg f.1 = prodCycPolyAlgEquiv K p w hp2 f.1 from rfl, prodCycPolyAlgEquiv_apply]
    refine hhom (fun t ↦ ∑ x : Fin w × ZMod p,
        prodCycEquiv K p w hp2 (Pi.single t 1) x • MvPolynomial.X x)
      (fun t ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ ↦ ?_) f.2
    rw [← MvPolynomial.C_mul']
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K x)
  have hinv_hom : ∀ g : MvPolynomial.homogeneousSubmodule (Fin w × ZMod p) K k,
      (eAlg.symm g.1).IsHomogeneous k := fun g ↦ by
    rw [show eAlg.symm g.1 = (prodCycPolyAlgEquiv K p w hp2).symm g.1 from rfl,
      prodCycPolyAlgEquiv_symm_apply]
    refine hhom (fun x ↦ ∑ t, (prodCycEquiv K p w hp2).symm (Pi.single x 1) t • MvPolynomial.X t)
      (fun x ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun t _ ↦ ?_) g.2
    rw [← MvPolynomial.C_mul']
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K t)
  let eSub : PolyDeg K (w * (p - 1) + w) k ≃ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin w × ZMod p) K k :=
    { toFun := fun f ↦ ⟨eAlg f.1, hto_hom f⟩
      map_add' := fun f g ↦ Subtype.ext (map_add eAlg f.1 g.1)
      map_smul' := fun r f ↦ Subtype.ext (map_smul eAlg r f.1)
      invFun := fun g ↦ ⟨eAlg.symm g.1, hinv_hom g⟩
      left_inv := fun f ↦ Subtype.ext (eAlg.symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext (eAlg.apply_symm_apply g.1) }
  let eFun : MvPolynomial.homogeneousSubmodule (Fin w × ZMod p) K k ≃ₗ[K]
      (MonIdxProd w p k → K) :=
    LinearEquiv.ofLinearMap
      { toFun := fun f α ↦ f.1.coeff (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1)
        map_add' := fun f g ↦ by ext α; simp
        map_smul' := fun r f ↦ by ext α; exact MvPolynomial.coeff_smul _ r f.1 }
      { toFun := fun v ↦
          ⟨∑ α : MonIdxProd w p k,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1) (v α),
            MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦
              MvPolynomial.isHomogeneous_monomial (R := K) _ (by
                rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
                  (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx)]
                simpa using α.2)⟩
        map_add' := fun v u ↦ Subtype.ext <| by
          simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ Subtype.ext <| by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [MvPolynomial.smul_monomial, smul_eq_mul] }
      (by
        apply LinearMap.ext; intro v; ext β
        change (∑ α : MonIdxProd w p k,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1) (v α)).coeff
          (Finsupp.equivFunOnFinite.symm fun x ↦ (β.1 x).1) = v β
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β]
        · simp
        · intro α _ hne
          rw [MvPolynomial.coeff_monomial]
          have hne' : (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1) ≠
              (Finsupp.equivFunOnFinite.symm fun x ↦ (β.1 x).1) := fun h ↦ by
            apply hne; apply Subtype.ext; funext x; apply Fin.ext
            simpa using congrArg (fun g : Fin w × ZMod p →₀ ℕ ↦ g x) h
          simp [hne']
        · intro h; exact (h (Finset.mem_univ β)).elim)
      (by
        apply LinearMap.ext; intro f; apply Subtype.ext
        apply MvPolynomial.ext; intro m
        change (∑ α : MonIdxProd w p k,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1)
              (f.1.coeff (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1))).coeff m = f.1.coeff m
        rw [MvPolynomial.coeff_sum]
        by_cases hsum : ∑ x : Fin w × ZMod p, m x = k
        · have hlt : ∀ x, m x < k + 1 := fun x ↦ by
            have hle : m x ≤ ∑ y, m y :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
            omega
          let β : MonIdxProd w p k := ⟨fun x ↦ ⟨m x, hlt x⟩, hsum⟩
          have hmβ : (Finsupp.equivFunOnFinite.symm fun x ↦ (β.1 x).1) = m := by ext x; rfl
          rw [Finset.sum_eq_single β]
          · rw [hmβ, MvPolynomial.coeff_monomial]; simp
          · intro α _ hne
            rw [MvPolynomial.coeff_monomial]
            have hne' : (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1) ≠ m := fun h ↦ by
              apply hne; apply Subtype.ext; funext x; apply Fin.ext
              simpa [β] using congrArg (fun g : Fin w × ZMod p →₀ ℕ ↦ g x) h
            simp [hne']
          · intro h; exact (h (Finset.mem_univ β)).elim
        · have hf0 : f.1.coeff m = 0 := by
            by_contra hne
            have hwt : Finsupp.weight 1 m = k := f.2 hne
            have heq : ∑ x, m x = k := by
              rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
            exact hsum heq
          rw [hf0]
          refine Finset.sum_eq_zero fun α _ ↦ ?_
          rw [MvPolynomial.coeff_monomial]
          have hne' : (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1) ≠ m := fun h ↦ by
            apply hsum; rw [← h]; simpa using α.2
          simp [hne'])
  exact eSub.trans eFun

private lemma polyDegProdCycModel_map (p : ℕ) [Fact p.Prime] [CharP K p] (w k : ℕ) (hp2 : 2 ≤ p)
    (f : PolyDeg K (w * (p - 1) + w) k) :
    have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    polyDegProdCycModel K p w k hp2 (polyDegAct K (prodBlockOpP K w p hp2) k f) =
      permOp K (monProdShiftPerm w p k) (polyDegProdCycModel K p w k hp2 f) := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  funext α
  change (prodCycPolyAlgEquiv K p w hp2 (polyAct K (prodBlockOpP K w p hp2) f.1)).coeff
      (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1) =
    (prodCycPolyAlgEquiv K p w hp2 f.1).coeff
      (Finsupp.equivFunOnFinite.symm fun x ↦ (((monProdShiftPerm w p k).symm α).1 x).1)
  rw [prodCycPolyAlgEquiv_polyAct]
  set g := prodCycPolyAlgEquiv K p w hp2 f.1
  have hren : ∀ (h : MvPolynomial (Fin w × ZMod p) K) (m : Fin w × ZMod p →₀ ℕ),
      (MvPolynomial.rename (prodShiftPerm w p) h).coeff m =
        h.coeff (m.mapDomain (prodShiftPerm w p).symm) := fun h m ↦ by
    conv_lhs => rw [h.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ n : Fin w × ZMod p →₀ ℕ,
        (MvPolynomial.rename (prodShiftPerm w p) (MvPolynomial.monomial n (h.coeff n))).coeff m =
          if n = m.mapDomain (prodShiftPerm w p).symm then h.coeff n else 0 := fun n ↦ by
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
      have hiff : n.mapDomain (prodShiftPerm w p) = m ↔
          n = m.mapDomain (prodShiftPerm w p).symm := by
        constructor <;> intro heq
        · subst heq; ext x
          rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
        · subst heq; ext x
          rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
      simp only [hiff]
    simp_rw [hterm]
    by_cases hmem : m.mapDomain (prodShiftPerm w p).symm ∈ h.support
    · rw [Finset.sum_eq_single (m.mapDomain (prodShiftPerm w p).symm)]
      · simp
      · intro n _ hne; simp [hne]
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hne : n ≠ m.mapDomain (prodShiftPerm w p).symm := fun hEq ↦ hmem (hEq ▸ hn)
      simp [hne]
  rw [hren]
  congr 1; apply Finsupp.ext; intro x
  have hinj : Function.Injective (prodShiftPerm w p).symm := (prodShiftPerm w p).symm.injective
  have hx : x = (prodShiftPerm w p).symm (prodShiftPerm w p x) :=
    ((prodShiftPerm w p).symm_apply_apply x).symm
  conv_lhs => rw [hx]
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single (prodShiftPerm w p x)]
  · rw [Finsupp.single_eq_same]; rfl
  · intro y _ hy; exact Finsupp.single_eq_of_ne fun h ↦ hy (hinj h.symm)
  · intro _; simp

private lemma polyDegProdCycModel_symm_val (p : ℕ) [Fact p.Prime] [CharP K p] (w k : ℕ)
    (hp2 : 2 ≤ p)
    (v : (let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; MonIdxProd w p k → K)) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    ((polyDegProdCycModel K p w k hp2).symm v).1 =
      (prodCycPolyAlgEquiv K p w hp2).symm
        (∑ α : MonIdxProd w p k,
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun x ↦ (α.1 x).1) (v α)) := rfl

/-- Helper: `S^k(J_w ⊠ J_p^P)` is free over `P` for `1 ≤ k < p`, and at `k = p` splits
`P`-equivariantly as `(Fin w → K) × F` (`F` free over `P`) with `polyDegQuot` mapping
`(v, 0) ↦ κ • frobEmb K w p v` (`κ ≠ 0`). -/
private lemma polyDeg_tensor_prime_decomp {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le) :
    (∀ k, 1 ≤ k → k < p →
      ((polyDegAct K (prodBlockOpP K w p hp2) k - 1) ^ p = 0) ∧
      (∀ c, c ≠ p → blockCount (polyDegAct K (prodBlockOpP K w p hp2) k) c = 0)) ∧
    (((polyDegAct K (prodBlockOpP K w p hp2) p - 1) ^ p = 0) ∧
      ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module K F) (_ : FiniteDimensional K F)
        (fF : Module.End K F) (e : PolyDeg K (w * (p - 1) + w) p ≃ₗ[K] ((Fin w → K) × F)) (κ : K),
        κ ≠ 0 ∧
        (∀ z, e (polyDegAct K (prodBlockOpP K w p hp2) p z) = LinearMap.prodMap 1 fF (e z)) ∧
        ((fF - 1) ^ p = 0) ∧
        (∀ c, c ≠ p → blockCount fF c = 0) ∧
        (∀ v : Fin w → K, polyDegQuot K (w * (p - 1)) w p (e.symm (v, 0)) =
          κ • frobEmb K w p v)) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hpow_k : ∀ k, (polyDegAct K (prodBlockOpP K w p hp2) k - 1) ^ p = 0 := fun k ↦ by
    let eM := polyDegProdCycModel K p w k hp2
    have hperm_pow : (permOp K (monProdShiftPerm w p k) - 1) ^ p = 0 := by
      have h1 := sub_one_pow_prime_pow p (permOp K (monProdShiftPerm w p k)) 1
      rw [pow_one, permOp_pow, monProdShiftPerm_pow_self,
        show permOp K (1 : Equiv.Perm (MonIdxProd w p k)) = 1 from by ext v x; rfl, sub_self] at h1
      exact h1
    apply LinearMap.ext; intro z; apply eM.injective
    rw [pow_sub_one_conj eM (polyDegProdCycModel_map p w k hp2) p z, hperm_pow,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  have hfix_const : ∀ {k : ℕ} (α : MonIdxProd w p k),
      monProdShiftPerm w p k α = α → ∀ i a, α.1 (i, a) = α.1 (i, 0) := by
    intro k α hα i a
    have hnat : ∀ n : ℕ, α.1 (i, (n : ZMod p)) = α.1 (i, 0) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := congrArg (fun β : MonIdxProd w p k ↦ β.1 (i, ((n + 1 : ℕ) : ZMod p))) hα
        change α.1 (i, ((n + 1 : ℕ) : ZMod p) - 1) = α.1 (i, ((n + 1 : ℕ) : ZMod p)) at h1
        rw [Nat.cast_succ, add_sub_cancel_right] at h1
        rw [Nat.cast_succ, ← h1, ih]
    rw [← ZMod.natCast_zmod_val a]; exact hnat a.val
  have hfix_sum : ∀ {k : ℕ} (α : MonIdxProd w p k),
      monProdShiftPerm w p k α = α → p * (∑ i : Fin w, (α.1 (i, 0)).1) = k := by
    intro k α hα
    have hsum := α.2
    rw [Fintype.sum_prod_type] at hsum
    have hrow : ∀ i : Fin w, ∑ a : ZMod p, (α.1 (i, a)).1 = p * (α.1 (i, 0)).1 := fun i ↦ by
      simp_rw [hfix_const α hα i, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    simp_rw [hrow, ← Finset.mul_sum] at hsum
    exact hsum
  constructor
  · intro k hk1 hkp
    refine ⟨hpow_k k, fun c hcp ↦ ?_⟩
    rw [blockCount_conj' _ _ (polyDegProdCycModel K p w k hp2)
      (polyDegProdCycModel_map p w k hp2) c]
    have hnofix : ∀ α : MonIdxProd w p k, monProdShiftPerm w p k α ≠ α := fun α hα ↦ by
      have hdiv := hfix_sum α hα
      have hdvd : p ∣ k := ⟨∑ i : Fin w, (α.1 (i, 0)).1, hdiv.symm⟩
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hkp)
    have hmp := blockCount_monomial_perm (K := K) p 1 (monProdShiftPerm w p k)
      (by rw [pow_one]; exact monProdShiftPerm_pow_self w p k)
      (permOp K (monProdShiftPerm w p k))
      (by rw [pow_one, permOp_pow, monProdShiftPerm_pow_self]; ext v x; rfl)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
      (fun α ↦ by rw [one_smul]; exact permOp_single _ α 1)
      (fun _ _ ↦ rfl)
      (fun α ↦ Or.inl fun t ht ↦ fun hstab ↦ hnofix α
        (monProdShiftPerm_stabilizer_eq p w k ht (by simpa [pow_one] using t.2) α hstab)) c
    by_cases hc1 : c = 1
    · subst hc1
      have hcard0 : (Finset.univ.filter fun α : MonIdxProd w p k ↦
          monProdShiftPerm w p k α = α).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun α _ ↦ hnofix α)
      rw [hmp.2 (by rw [pow_one]; exact hp.one_lt), hcard0]
    · exact hmp.1 hc1 (by simpa [pow_one] using hcp)
  · refine ⟨hpow_k p, ?_⟩
    let σ := monProdShiftPerm w p p
    let normIdx (i₀ : Fin w) : MonIdxProd w p p :=
      ⟨fun x ↦ if x.1 = i₀ then ⟨1, by omega⟩ else ⟨0, Nat.succ_pos _⟩, by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
        · simp [ZMod.card]
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ i₀)).elim⟩
    have hnorm_fix : ∀ i₀ : Fin w, σ (normIdx i₀) = normIdx i₀ := fun i₀ ↦
      Subtype.ext <| funext fun ⟨i, a⟩ ↦ rfl
    have hnorm_inj : Function.Injective normIdx := fun i₁ i₂ h ↦ by
      have h1 := congrArg (fun α : MonIdxProd w p p ↦ (α.1 (i₁, 0)).1) h
      by_contra hne
      simp [normIdx, hne] at h1
    have hfix_exists : ∀ α : MonIdxProd w p p, σ α = α → ∃ i₀ : Fin w, normIdx i₀ = α := by
      intro α hα
      have hsum1 : ∑ i : Fin w, (α.1 (i, 0)).1 = 1 := by
        have h := hfix_sum α hα
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using h)
      have hex : ∃ i₀ : Fin w, (α.1 (i₀, 0)).1 ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin w, (α.1 (i, 0)).1 = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      have hle : (α.1 (i₀, 0)).1 ≤ 1 := by
        have h1 := Finset.single_le_sum (f := fun i : Fin w ↦ (α.1 (i, 0)).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        omega
      have hi₀_eq : (α.1 (i₀, 0)).1 = 1 := by omega
      have hother : ∀ i : Fin w, i ≠ i₀ → (α.1 (i, 0)).1 = 0 := fun i hi ↦ by
        have hle2 : (α.1 (i, 0)).1 + (α.1 (i₀, 0)).1 ≤ ∑ j : Fin w, (α.1 (j, 0)).1 := by
          have hsub : ({i, i₀} : Finset (Fin w)) ⊆ Finset.univ := Finset.subset_univ _
          calc (α.1 (i, 0)).1 + (α.1 (i₀, 0)).1
              = ∑ j ∈ ({i, i₀} : Finset (Fin w)), (α.1 (j, 0)).1 := by
                rw [Finset.sum_pair hi]
            _ ≤ ∑ j : Fin w, (α.1 (j, 0)).1 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
        omega
      refine ⟨i₀, Subtype.ext <| funext fun ⟨i, a⟩ ↦ Fin.ext ?_⟩
      rw [hfix_const α hα i a]
      by_cases hi : i = i₀
      · subst hi; simp [normIdx, hi₀_eq]
      · simp [normIdx, hi, hother i hi]
    let NonFix := {α : MonIdxProd w p p // σ α ≠ α}
    let σF : Equiv.Perm NonFix :=
      { toFun := fun x ↦ ⟨σ x.1, fun h ↦ x.2 (σ.injective h)⟩
        invFun := fun x ↦ ⟨σ.symm x.1, fun h ↦ x.2 (by
          rw [Equiv.apply_symm_apply] at h
          exact (congrArg σ h).trans (σ.apply_symm_apply x.1))⟩
        left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1) }
    have hσF_pow : ∀ t (x : NonFix), ((σF ^ t) x).1 = (σ ^ t) x.1 := by
      intro t; induction t with
      | zero => intro x; rfl
      | succ t ih =>
        intro x; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact congrArg σ (ih x)
    have hσF_p : σF ^ p = 1 :=
      Equiv.ext fun x ↦ Subtype.ext
        ((hσF_pow p x).trans (by rw [show σ ^ p = 1 from monProdShiftPerm_pow_self w p p]; rfl))
    have hσF_nofix : ∀ x : NonFix, σF x ≠ x := fun x h ↦
      x.2 (congrArg Subtype.val h)
    let eSplit : (MonIdxProd w p p → K) ≃ₗ[K] ((Fin w → K) × (NonFix → K)) :=
      { toFun := fun f ↦ (fun i₀ ↦ f (normIdx i₀), fun x ↦ f x.1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun vu α ↦
          if h : σ α = α then vu.1 (Classical.choose (hfix_exists α h)) else vu.2 ⟨α, h⟩
        left_inv := fun f ↦ funext fun α ↦ by
          by_cases h : σ α = α
          · simp only [h, ↓reduceDIte, Classical.choose_spec (hfix_exists α h)]
          · simp [h]
        right_inv := fun ⟨v, u⟩ ↦ Prod.ext
          (funext fun i₀ ↦ by
            simp only [hnorm_fix i₀, ↓reduceDIte]
            congr 1
            exact hnorm_inj (Classical.choose_spec (hfix_exists (normIdx i₀) (hnorm_fix i₀))))
          (funext fun ⟨α, hα⟩ ↦ by simp [hα]) }
    let eAll : PolyDeg K (w * (p - 1) + w) p ≃ₗ[K] ((Fin w → K) × (NonFix → K)) :=
      (polyDegProdCycModel K p w p hp2).trans eSplit
    have heAll_map : ∀ z, eAll (polyDegAct K (prodBlockOpP K w p hp2) p z) =
        LinearMap.prodMap 1 (permOp K σF) (eAll z) := fun z ↦ by
      have hmap := polyDegProdCycModel_map (K := K) p w p hp2 z
      simp only [eAll, LinearEquiv.trans_apply]
      rw [hmap]
      refine Prod.ext (funext fun i₀ ↦ ?_) (funext fun x ↦ ?_)
      · change polyDegProdCycModel K p w p hp2 z (σ.symm (normIdx i₀)) =
          polyDegProdCycModel K p w p hp2 z (normIdx i₀)
        have hsymm : σ.symm (normIdx i₀) = normIdx i₀ := by
          apply σ.injective; rw [Equiv.apply_symm_apply, hnorm_fix]
        rw [hsymm]
      · rfl
    have hfF_p : (permOp K σF - 1) ^ p = 0 := by
      rw [← pow_one p, sub_one_pow_prime_pow p _ 1, pow_one, permOp_pow, hσF_p,
        show permOp K (1 : Equiv.Perm NonFix) = 1 from by ext v x; rfl, sub_self]
    have hfF_free : ∀ c, c ≠ p → blockCount (permOp K σF) c = 0 := fun c hcp ↦ by
      have hmp := blockCount_monomial_perm (K := K) p 1 σF
        (by rw [pow_one]; exact hσF_p)
        (permOp K σF)
        (by rw [pow_one, permOp_pow, hσF_p]; ext v x; rfl)
        (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
        (fun x ↦ by rw [one_smul]; exact permOp_single _ x 1)
        (fun _ _ ↦ rfl)
        (fun x ↦ Or.inl fun t ht hstab ↦ x.2
          (monProdShiftPerm_stabilizer_eq p w p ht (by simpa [pow_one] using t.2) x.1
            ((hσF_pow t.1 x).symm.trans (congrArg Subtype.val hstab)))) c
      by_cases hc1 : c = 1
      · subst hc1
        have hcard0 : (Finset.univ.filter fun x : NonFix ↦ σF x = x).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ ↦ hσF_nofix x)
        rw [hmp.2 (by rw [pow_one]; exact hp.one_lt), hcard0]
      · exact hmp.1 hc1 (by simpa [pow_one] using hcp)
    obtain ⟨c₀, hc₀_ne, hc₀⟩ := cycOpEquivPrime_symm_top (K := K) p
    refine ⟨NonFix → K, inferInstance, inferInstance, inferInstance, permOp K σF, eAll,
      c₀ ^ p, pow_ne_zero p hc₀_ne, heAll_map, hfF_p, hfF_free, fun v ↦ ?_⟩
    apply Subtype.ext
    have hsplit_v : eSplit.symm (v, 0) = ∑ i₀ : Fin w, v i₀ • Pi.single (normIdx i₀) 1 := by
      funext α
      rw [Finset.sum_apply]
      by_cases h : σ α = α
      · obtain ⟨i₀, rfl⟩ := hfix_exists α h
        change (if h' : σ (normIdx i₀) = normIdx i₀ then
            v (Classical.choose (hfix_exists (normIdx i₀) h')) else 0) = _
        simp only [h, ↓reduceDIte, hnorm_inj (Classical.choose_spec (hfix_exists (normIdx i₀) h))]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne (fun h' ↦ hj (hnorm_inj h').symm)]
        · intro h'; exact (h' (Finset.mem_univ i₀)).elim
      · change (if h' : σ α = α then _ else (0 : NonFix → K) ⟨α, h'⟩) = _
        simp only [h, ↓reduceDIte, Pi.zero_apply]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : α ≠ normIdx j := fun h' ↦ h (h' ▸ hnorm_fix j)
        simp [Pi.single_eq_of_ne hne]
    have hmon_prod : ∀ i₀ : Fin w,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun x ↦ ((normIdx i₀).1 x).1) (1 : K) =
          ∏ a : ZMod p, (MvPolynomial.X (i₀, a) : MvPolynomial (Fin w × ZMod p) K) := fun i₀ ↦ by
      have hprod_fin : ∀ s : Finset (ZMod p),
          (∏ a ∈ s, (MvPolynomial.X (i₀, a) : MvPolynomial (Fin w × ZMod p) K)) =
            MvPolynomial.monomial (∑ a ∈ s, Finsupp.single (i₀, a) 1) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hprod_fin Finset.univ]
      refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : K)) (Finsupp.ext fun ⟨i, a⟩ ↦ ?_)
      change ((normIdx i₀).1 (i, a)).1 = (∑ b : ZMod p, Finsupp.single (i₀, b) 1) (i, a)
      rw [Finsupp.finsetSum_apply]
      by_cases hi : i = i₀
      · subst hi
        rw [Finset.sum_eq_single a]
        · simp [normIdx]
        · intro b _ hb; exact Finsupp.single_eq_of_ne fun h ↦ hb (Prod.mk.inj h).2.symm
        · intro h; exact (h (Finset.mem_univ a)).elim
      · simp only [normIdx, hi, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        exact Finsupp.single_eq_of_ne fun h ↦ hi (Prod.mk.inj h).1
    have hsingle_val : ∀ i₀ : Fin w,
        ((polyDegProdCycModel K p w p hp2).symm (Pi.single (normIdx i₀) 1)).1 =
          (prodCycPolyAlgEquiv K p w hp2).symm
            (∏ a : ZMod p, MvPolynomial.X (i₀, a)) := fun i₀ ↦ by
      rw [polyDegProdCycModel_symm_val]
      congr 1
      rw [Finset.sum_eq_single (normIdx i₀)]
      · rw [Pi.single_eq_same, hmon_prod]
      · intro α _ hne; rw [Pi.single_eq_of_ne hne, MvPolynomial.monomial_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsymm_v : (eAll.symm (v, 0)).1 =
        ∑ i₀ : Fin w, v i₀ • (prodCycPolyAlgEquiv K p w hp2).symm
          (∏ a : ZMod p, MvPolynomial.X (i₀, a)) := by
      change ((polyDegProdCycModel K p w p hp2).symm (eSplit.symm (v, 0))).1 = _
      rw [hsplit_v, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      rw [map_smul, SetLike.val_smul, hsingle_val]
    change polyQuotAlgHom K (w * (p - 1)) w (eAll.symm (v, 0)).1 =
      (c₀ ^ p) • ∑ i₀ : Fin w, v i₀ • (MvPolynomial.X i₀ : MvPolynomial (Fin w) K) ^ p
    rw [hsymm_v, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [map_smul, map_prod, map_prod]
    simp_rw [prodCycPolyAlgEquiv_symm_quot p w hp2 hc₀ i₀]
    rw [Finset.prod_const, Finset.card_univ, ZMod.card, smul_pow, smul_comm]

/-- Helper: conjugating `TensorProduct.map f g` along `(prodFunEquivTensor).symm` and a coordinate
reindexing `eIdx` agrees with conjugating `prodFunOp f g` along `eIdx`. -/
private lemma conj_prodFunEquivTensor {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (eIdx : A × B ≃ C) (f : Module.End K (A → K)) (g : Module.End K (B → K)) :
    ((prodFunEquivTensor K A B).symm.trans (LinearEquiv.funCongrLeft K K eIdx.symm)).conj
      (TensorProduct.map f g) =
      (LinearEquiv.funCongrLeft K K eIdx.symm).conj (prodFunOp f g) := by
  apply LinearMap.ext; intro v
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  congr 1
  apply (prodFunEquivTensor K A B).injective
  rw [LinearEquiv.apply_symm_apply, prodFunEquivTensor_map]

/-- Helper: under the block-triangular coordinate ordering `prodBlockIdx`/`prodSubIdx`, the
commuting operators `(1 ⊗ J_p, J_w ⊗ 1)` on `K^w ⊗ K^p` preserve `K^m` (`m = w * (p - 1)`)
restricting to `(1 ⊗ J_{p - 1}, J_w ⊗ 1)` and induce `(1, J_w)` on `K^w`. -/
private lemma prodBlock_blockTriangular (w p : ℕ) (hp2 : 2 ≤ p) :
    (∀ v, prodBlockOpP K w p hp2 (subIncl K (w * (p - 1)) w v) =
      subIncl K (w * (p - 1)) w (prodSubOpP K w p hp2 v)) ∧
    (∀ v, quotProj K (w * (p - 1)) w (prodBlockOpP K w p hp2 v) =
      (1 : Module.End K (Fin w → K)) (quotProj K (w * (p - 1)) w v)) ∧
    (∀ v, prodBlockOpA K w p hp2 (subIncl K (w * (p - 1)) w v) =
      subIncl K (w * (p - 1)) w (prodSubOpA K w p hp2 v)) ∧
    (∀ v, quotProj K (w * (p - 1)) w (prodBlockOpA K w p hp2 v) =
      jordanBlock K w (quotProj K (w * (p - 1)) w v)) ∧
    Commute (prodBlockOpP K w p hp2) (prodBlockOpA K w p hp2) ∧
    Commute (prodSubOpP K w p hp2) (prodSubOpA K w p hp2) := by
  set m := w * (p - 1)
  set uPB := prodBlockOpP K w p hp2
  set uAB := prodBlockOpA K w p hp2
  set uPA := prodSubOpP K w p hp2
  set uAA := prodSubOpA K w p hp2
  let eIdx := prodBlockIdx w p hp2
  let eIdxA := prodSubIdx w p hp2
  let eB := prodBlockEquiv K w p hp2
  let eA := prodSubEquiv K w p hp2
  have huPB_eq : uPB = (LinearEquiv.funCongrLeft K K eIdx.symm).conj
      (prodFunOp (1 : Module.End K (Fin w → K)) (jordanBlock K p)) :=
    conj_prodFunEquivTensor eIdx _ _
  have huAB_eq : uAB = (LinearEquiv.funCongrLeft K K eIdx.symm).conj
      (prodFunOp (jordanBlock K w) (1 : Module.End K (Fin p → K))) :=
    conj_prodFunEquivTensor eIdx _ _
  have huPA_eq : uPA = (LinearEquiv.funCongrLeft K K eIdxA.symm).conj
      (prodFunOp (1 : Module.End K (Fin w → K)) (jordanBlock K (p - 1))) :=
    conj_prodFunEquivTensor eIdxA _ _
  have huAA_eq : uAA = (LinearEquiv.funCongrLeft K K eIdxA.symm).conj
      (prodFunOp (jordanBlock K w) (1 : Module.End K (Fin (p - 1) → K))) :=
    conj_prodFunEquivTensor eIdxA _ _
  have hjb_single : ∀ (n : ℕ) (j₁ j₂ : Fin n),
      jordanBlock K n (Pi.single j₁ 1) j₂ =
        (if j₂ = j₁ then 1 else 0) + (if h : j₂.1 + 1 < n then
          if (⟨j₂.1 + 1, h⟩ : Fin n) = j₁ then 1 else 0 else 0) := fun n j₁ j₂ ↦ by
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
      LinearMap.pi_apply, Pi.single_apply]
    congr 1; split_ifs <;> simp [*]
  have h1_single : ∀ (n : ℕ) (i₁ i₂ : Fin n),
      (1 : Module.End K (Fin n → K)) (Pi.single i₁ 1) i₂ = if i₂ = i₁ then 1 else 0 :=
    fun n i₁ i₂ ↦ by simp [Pi.single_apply]
  have hPF_jb : ∀ (n : ℕ) (u : Fin w × Fin n → K) (i : Fin w) (j : Fin n),
      prodFunOp (1 : Module.End K (Fin w → K)) (jordanBlock K n) u (i, j) =
        u (i, j) + if h : j.1 + 1 < n then u (i, ⟨j.1 + 1, h⟩) else 0 := fun n u i j ↦ by
    change ∑ a : Fin w, ∑ b : Fin n,
        (1 : Module.End K (Fin w → K)) (Pi.single a 1) i *
          jordanBlock K n (Pi.single b 1) j * u (a, b) = _
    rw [Finset.sum_eq_single i]
    · simp_rw [h1_single, ite_true, one_mul, hjb_single, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hj : j.1 + 1 < n
        · simp only [hj, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hj]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [h1_single, ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA_eval : ∀ (n : ℕ) (u : Fin w × Fin n → K) (i : Fin w) (j : Fin n),
      prodFunOp (jordanBlock K w) (1 : Module.End K (Fin n → K)) u (i, j) =
        u (i, j) + if h : i.1 + 1 < w then u (⟨i.1 + 1, h⟩, j) else 0 := fun n u i j ↦ by
    change ∑ a : Fin w, ∑ b : Fin n,
        jordanBlock K w (Pi.single a 1) i *
          (1 : Module.End K (Fin n → K)) (Pi.single b 1) j * u (a, b) = _
    have hinner : ∀ a : Fin w,
        ∑ b : Fin n, jordanBlock K w (Pi.single a 1) i *
            (1 : Module.End K (Fin n → K)) (Pi.single b 1) j * u (a, b) =
          jordanBlock K w (Pi.single a 1) i * u (a, j) := fun a ↦ by
      rw [Finset.sum_eq_single j]
      · simp [h1_single]
      · intro b _ hb; simp [h1_single, hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, hjb_single, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hi : i.1 + 1 < w
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
        · simp
        · intro a _ ha; simp [ha.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hi]
  have hval_sub : ∀ (v : Fin m → K) (i' : Fin w) (j' : Fin (p - 1)),
      subIncl K m w v (eIdx (i', ⟨j'.1, lt_trans j'.2 (by omega)⟩)) = v (eIdxA (i', j')) := by
    intro v i' j'
    have hlt : i'.1 * (p - 1) + j'.1 < w * (p - 1) := by
      have h1' : (i'.1 + 1) * (p - 1) ≤ w * (p - 1) := Nat.mul_le_mul_right _ i'.2
      rw [add_mul, one_mul] at h1'; omega
    simp only [subIncl, LinearMap.coe_mk, AddHom.coe_mk, eIdx, eIdxA, prodBlockIdx, prodSubIdx,
      Equiv.coe_fn_mk, j'.2, ↓reduceDIte, Fin.val_castAdd, m, hlt]
  have hval_top0 : ∀ (v : Fin m → K) (i' : Fin w),
      subIncl K m w v (eIdx (i', ⟨p - 1, by omega⟩)) = 0 := by
    intro v i'
    have hge : ¬ w * (p - 1) + i'.1 < w * (p - 1) := by omega
    simp only [subIncl, LinearMap.coe_mk, AddHom.coe_mk, eIdx, prodBlockIdx, Equiv.coe_fn_mk,
      show ¬ p - 1 < p - 1 from Nat.lt_irrefl _, ↓reduceDIte, Fin.val_natAdd, m, hge]
  have heIdx_top : ∀ i : Fin w, eIdx (i, ⟨p - 1, by omega⟩) = Fin.natAdd m i := fun i ↦ by
    simp only [eIdx, prodBlockIdx, Equiv.coe_fn_mk, show ¬ p - 1 < p - 1 from Nat.lt_irrefl _,
      ↓reduceDIte]; rfl
  have heIdx_symm_top : ∀ i : Fin w, eIdx.symm (Fin.natAdd m i) = (i, ⟨p - 1, by omega⟩) :=
    fun i ↦ by rw [← heIdx_top i, eIdx.symm_apply_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; funext t
    rw [huPB_eq, huPA_eq]
    change prodFunOp 1 (jordanBlock K p) (subIncl K m w v ∘ eIdx) (eIdx.symm t) =
      subIncl K m w (fun s ↦ prodFunOp 1 (jordanBlock K (p - 1)) (v ∘ eIdxA) (eIdxA.symm s)) t
    rw [hPF_jb]
    by_cases ht : t.1 < m
    · set i : Fin w := ⟨t.1 / (p - 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ht (mul_comm _ _))⟩
      set j : Fin (p - 1) := ⟨t.1 % (p - 1), Nat.mod_lt _ (by omega)⟩
      have heIdx_t : eIdx.symm t = (i, ⟨j.1, lt_trans j.2 (by omega)⟩) := by
        simp only [eIdx, prodBlockIdx, Equiv.coe_fn_symm_mk, show t.1 < w * (p - 1) from ht,
          ↓reduceDIte, i, j]
      have heIdxA_t : eIdxA.symm ⟨t.1, ht⟩ = (i, j) := by
        simp only [eIdxA, prodSubIdx, Equiv.coe_fn_symm_mk, i, j]
      have hsub_t : subIncl K m w (fun s ↦ prodFunOp 1 (jordanBlock K (p - 1))
          (v ∘ eIdxA) (eIdxA.symm s)) t =
          prodFunOp 1 (jordanBlock K (p - 1)) (v ∘ eIdxA) (i, j) := by
        simp only [subIncl, LinearMap.coe_mk, AddHom.coe_mk, ht, ↓reduceDIte, heIdxA_t]
      rw [heIdx_t, hsub_t, hPF_jb]
      change subIncl K m w v (eIdx (i, ⟨j.1, _⟩)) + _ = v (eIdxA (i, j)) + _
      rw [hval_sub]
      congr 1
      have hj_p : j.1 + 1 < p := by omega
      simp only [hj_p, ↓reduceDIte]
      by_cases hj1 : j.1 + 1 < p - 1
      · simp only [hj1, ↓reduceDIte, Function.comp_apply]
        exact hval_sub v i ⟨j.1 + 1, hj1⟩
      · simp only [hj1, ↓reduceDIte, Function.comp_apply]
        have hjp1 : (⟨j.1 + 1, hj_p⟩ : Fin p) = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hjp1, hval_top0]
    · have heIdx_t : eIdx.symm t = (⟨t.1 - m, by omega⟩, ⟨p - 1, by omega⟩) := by
        simp only [eIdx, prodBlockIdx, Equiv.coe_fn_symm_mk, show ¬ t.1 < w * (p - 1) from ht,
          ↓reduceDIte, m]
      rw [heIdx_t]
      have hsub_0 : subIncl K m w (fun s ↦ prodFunOp 1 (jordanBlock K (p - 1))
          (v ∘ eIdxA) (eIdxA.symm s)) t = 0 := by simp [subIncl, ht]
      have hnot : ¬ p - 1 + 1 < p := by omega
      rw [hsub_0]
      simp only [hnot, ↓reduceDIte, add_zero, Function.comp_apply]
      exact hval_top0 v ⟨t.1 - m, by omega⟩
  · intro v; funext i
    rw [huPB_eq]
    change prodFunOp 1 (jordanBlock K p) (v ∘ eIdx) (eIdx.symm (Fin.natAdd m i)) =
      v (Fin.natAdd m i)
    rw [heIdx_symm_top, hPF_jb]
    have hnot : ¬ p - 1 + 1 < p := by omega
    simp only [hnot, ↓reduceDIte, add_zero, Function.comp_apply, heIdx_top]
  · intro v; funext t
    rw [huAB_eq, huAA_eq]
    change prodFunOp (jordanBlock K w) 1 (subIncl K m w v ∘ eIdx) (eIdx.symm t) =
      subIncl K m w (fun s ↦ prodFunOp (jordanBlock K w) 1 (v ∘ eIdxA) (eIdxA.symm s)) t
    rw [hA_eval]
    by_cases ht : t.1 < m
    · set i : Fin w := ⟨t.1 / (p - 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ht (mul_comm _ _))⟩
      set j : Fin (p - 1) := ⟨t.1 % (p - 1), Nat.mod_lt _ (by omega)⟩
      have heIdx_t : eIdx.symm t = (i, ⟨j.1, lt_trans j.2 (by omega)⟩) := by
        simp only [eIdx, prodBlockIdx, Equiv.coe_fn_symm_mk, show t.1 < w * (p - 1) from ht,
          ↓reduceDIte, i, j]
      have heIdxA_t : eIdxA.symm ⟨t.1, ht⟩ = (i, j) := by
        simp only [eIdxA, prodSubIdx, Equiv.coe_fn_symm_mk, i, j]
      have hsub_t : subIncl K m w (fun s ↦ prodFunOp (jordanBlock K w) 1
          (v ∘ eIdxA) (eIdxA.symm s)) t =
          prodFunOp (jordanBlock K w) 1 (v ∘ eIdxA) (i, j) := by
        simp only [subIncl, LinearMap.coe_mk, AddHom.coe_mk, ht, ↓reduceDIte, heIdxA_t]
      rw [heIdx_t, hsub_t, hA_eval]
      change subIncl K m w v (eIdx (i, ⟨j.1, _⟩)) + _ = v (eIdxA (i, j)) + _
      rw [hval_sub]
      congr 1
      split_ifs with hi
      · exact hval_sub v ⟨i.1 + 1, hi⟩ j
      · rfl
    · have heIdx_t : eIdx.symm t = (⟨t.1 - m, by omega⟩, ⟨p - 1, by omega⟩) := by
        simp only [eIdx, prodBlockIdx, Equiv.coe_fn_symm_mk, show ¬ t.1 < w * (p - 1) from ht,
          ↓reduceDIte, m]
      rw [heIdx_t]
      have hsub_0 : subIncl K m w (fun s ↦ prodFunOp (jordanBlock K w) 1
          (v ∘ eIdxA) (eIdxA.symm s)) t = 0 := by simp [subIncl, ht]
      rw [hsub_0]
      change subIncl K m w v (eIdx (⟨t.1 - m, _⟩, ⟨p - 1, _⟩)) + _ = 0
      rw [hval_top0, zero_add]
      split_ifs with hi
      · exact hval_top0 v ⟨t.1 - m + 1, hi⟩
      · rfl
  · intro v; funext i
    rw [huAB_eq]
    change prodFunOp (jordanBlock K w) 1 (v ∘ eIdx) (eIdx.symm (Fin.natAdd m i)) =
      jordanBlock K w (quotProj K m w v) i
    rw [heIdx_symm_top, hA_eval]
    simp only [jordanBlock, shift, quotProj, LinearMap.add_apply, Module.End.one_apply,
      Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, Function.comp_apply,
      heIdx_top]
    congr 1
    split_ifs <;> rfl
  · rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
    simp only [Module.End.mul_apply, uPB, uAB, prodBlockOpP, prodBlockOpA, LinearEquiv.conj_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    congr 1
    induction eB.symm v using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp [map_add, hx, hy]
  · rw [Commute, SemiconjBy]; apply LinearMap.ext; intro v
    simp only [Module.End.mul_apply, uPA, uAA, prodSubOpP, prodSubOpA, LinearEquiv.conj_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    congr 1
    induction eA.symm v using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp [map_add, hx, hy]

/-- Helper: middle Koszul term `SubWrap (⊤ : KoszulSubTerm K m w p b)` (`1 ≤ b < p`) is free over
`P` when `S^{p - b}` is free over `P` and `(uPA - 1) ^ p = 0`. -/
private lemma koszulSub_term_free_of_poly (p : ℕ) [Fact p.Prime] [CharP K p]
    {m w b : ℕ} (_hb1 : 1 ≤ b) (_hbp : b < p)
    {uPB : Module.End K (Fin (m + w) → K)} {uPA : Module.End K (Fin m → K)}
    (hpoly_pow : (polyDegAct K uPB (p - b) - 1) ^ p = 0)
    (hpoly_free : ∀ c, c ≠ p → blockCount (polyDegAct K uPB (p - b)) c = 0)
    (huPA_p : (uPA - 1) ^ p = 0)
    (htop_P : ∀ x ∈ (⊤ : Submodule K (KoszulSubTerm K m w p b)),
      koszulSubAct K uPB uPA p b x ∈ (⊤ : Submodule K (KoszulSubTerm K m w p b))) :
    ((subWrapEnd (koszulSubAct K uPB uPA p b) htop_P - 1) ^ p = 0) ∧
    (∀ c, c ≠ p → blockCount (subWrapEnd (koszulSubAct K uPB uPA p b) htop_P) c = 0) := by
  let PSub := MvPolynomial.homogeneousSubmodule (Fin (m + w)) K (p - b)
  have _ : FiniteDimensional K (SubWrap PSub) := Module.Finite.equiv (subWrapEquiv PSub).symm
  let fP : Module.End K (SubWrap PSub) :=
    (subWrapEquiv PSub).symm.conj (polyDegAct K uPB (p - b))
  have hfP_map : ∀ z, subWrapEquiv PSub (fP z) =
      polyDegAct K uPB (p - b) (subWrapEquiv PSub z) :=
    fun z ↦ (subWrapEquiv PSub).apply_symm_apply _
  have hfP_pow : (fP - 1) ^ p = 0 := by
    apply LinearMap.ext; intro z; apply (subWrapEquiv PSub).injective
    rw [pow_sub_one_conj (subWrapEquiv PSub) hfP_map p z, hpoly_pow, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  have hfP_free : ∀ c, c ≠ p → blockCount fP c = 0 := fun c hcp' ↦ by
    rw [blockCount_conj' fP (polyDegAct K uPB (p - b)) (subWrapEquiv PSub) hfP_map c]
    exact hpoly_free c hcp'
  have hMp' : (extMap b uPA - 1) ^ p = 0 := by
    have h := extMap_one_add_sub_one_pow_prime (K := K) p huPA_p b
    rwa [add_sub_cancel] at h
  obtain ⟨hten_pow, hten_free⟩ := free_tensor_of_free_left p hfP_pow hMp' hfP_free
  let eTopW : SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) ≃ₗ[K]
      (SubWrap PSub ⊗[K] (⋀[K]^b (Fin m → K))) :=
    ((subWrapEquiv _).trans Submodule.topEquiv).trans
      (TensorProduct.congr (subWrapEquiv PSub).symm (LinearEquiv.refl K _))
  have heTopW_map : ∀ z, eTopW (subWrapEnd (koszulSubAct K uPB uPA p b) htop_P z) =
      TensorProduct.map fP (extMap b uPA) (eTopW z) := fun z ↦ by
    obtain ⟨t, rfl⟩ := ((subWrapEquiv _).trans Submodule.topEquiv).symm.surjective z
    refine TensorProduct.inductionOn t (fun f ω ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
      simp only [map_add, h₁, h₂])
    change TensorProduct.congr (subWrapEquiv PSub).symm (LinearEquiv.refl K _)
        (polyDegAct K uPB (p - b) f ⊗ₜ[K] extMap b uPA ω) =
      TensorProduct.map fP (extMap b uPA)
        (TensorProduct.congr (subWrapEquiv PSub).symm (LinearEquiv.refl K _) (f ⊗ₜ[K] ω))
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.map_tmul]
    congr 1
  have hpow_tot : (subWrapEnd (koszulSubAct K uPB uPA p b) htop_P - 1) ^ p = 0 := by
    apply LinearMap.ext; intro z; apply eTopW.injective
    rw [pow_sub_one_conj eTopW heTopW_map p z, hten_pow, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  refine ⟨hpow_tot, fun c hcp' ↦ ?_⟩
  rw [blockCount_conj' _ _ eTopW heTopW_map c]
  exact hten_free c hcp'

/-- Helper: base step (`b = p`) of the Koszul Heller walk:
`BottomLayer (range d_p) c₀ ≃ₗ[K] BottomLayer (⋀^p K^m) c₀` intertwining `uA`. -/
private lemma koszulSub_walk_base (p : ℕ) [Fact p.Prime]
    {m w : ℕ} {uPB uAB : Module.End K (Fin (m + w) → K)} {uPA uAA : Module.End K (Fin m → K)}
    (hP_diff : ∀ x, koszulSubDiff K m w p p (Fact.out : p.Prime).pos le_rfl
        (koszulSubAct K uPB uPA p p x) =
      koszulSubAct K uPB uPA p (p - 1) (koszulSubDiff K m w p p (Fact.out : p.Prime).pos le_rfl x))
    (hA_diff : ∀ x, koszulSubDiff K m w p p (Fact.out : p.Prime).pos le_rfl
        (koszulSubAct K uAB uAA p p x) =
      koszulSubAct K uAB uAA p (p - 1) (koszulSubDiff K m w p p (Fact.out : p.Prime).pos le_rfl x))
    (hker_top : LinearMap.ker (koszulSubDiff K m w p p (Fact.out : p.Prime).pos le_rfl) = ⊥)
    (hinvP_r : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p p (Fact.out : p.Prime).pos le_rfl),
      koszulSubAct K uPB uPA p (p - 1) x ∈
        LinearMap.range (koszulSubDiff K m w p p (Fact.out : p.Prime).pos le_rfl))
    (hinvA_r : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p p (Fact.out : p.Prime).pos le_rfl),
      koszulSubAct K uAB uAA p (p - 1) x ∈
        LinearMap.range (koszulSubDiff K m w p p (Fact.out : p.Prime).pos le_rfl))
    (hcomm_r : Commute (subWrapEnd (koszulSubAct K uPB uPA p (p - 1)) hinvP_r - 1)
      (subWrapEnd (koszulSubAct K uAB uAA p (p - 1)) hinvA_r))
    (hcomm_ext : Commute (extMap p uPA - 1) (extMap p uAA))
    (c₀ : ℕ) :
    LayerEquiv (subWrapEnd (koszulSubAct K uPB uPA p (p - 1)) hinvP_r - 1)
      (subWrapEnd (koszulSubAct K uAB uAA p (p - 1)) hinvA_r) hcomm_r c₀
      (extMap p uPA - 1) (extMap p uAA) hcomm_ext c₀ := by
  have hp : p.Prime := Fact.out
  let dP := koszulSubDiff K m w p p hp.pos le_rfl
  let eTop : KoszulSubTerm K m w p p ≃ₗ[K] SubWrap (LinearMap.range dP) :=
    (LinearEquiv.ofBijective dP.rangeRestrict
      ⟨fun x y h ↦ by
        have hmem : x - y ∈ LinearMap.ker dP := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact congrArg Subtype.val h
        rw [hker_top, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp hmem,
       dP.surjective_rangeRestrict⟩).trans (subWrapEquiv _).symm
  let eExt : KoszulSubTerm K m w p p ≃ₗ[K] (⋀[K]^p (Fin m → K)) := koszulSubTopEquiv K m w p
  have htop_equiv : ∀ (uQ : Module.End K (Fin (m + w) → K)) (uM : Module.End K (Fin m → K)) x,
      eExt (koszulSubAct K uQ uM p p x) = extMap p uM (eExt x) := fun uQ uM x ↦ by
    refine TensorProduct.inductionOn x (fun f ω ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
      simp only [map_add, h₁, h₂])
    have hfC : f.1 = MvPolynomial.C (f.1.coeff 0) := by
      apply MvPolynomial.ext; intro α
      by_cases hα : α = 0
      · subst hα; simp [MvPolynomial.coeff_C]
      · simp only [MvPolynomial.coeff_C, Ne.symm hα, ↓reduceIte]
        by_contra hne
        have hwt : Finsupp.weight 1 α = 0 := by simpa using f.2 hne
        apply hα; ext i
        have hsum : ∑ j, α j = 0 := by
          rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
        exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
    have hact_f : polyDegAct K uQ (p - p) f = f := Subtype.ext <| by
      change polyAct K uQ f.1 = f.1
      rw [hfC, polyAct]; simp [MvPolynomial.algebraMap_eq]
    change koszulSubTopEquiv K m w p (polyDegAct K uQ (p - p) f ⊗ₜ[K] extMap p uM ω) =
      extMap p uM (koszulSubTopEquiv K m w p (f ⊗ₜ[K] ω))
    rw [hact_f]
    simp only [koszulSubTopEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.lid_tmul, map_smul]
  let eAll : SubWrap (LinearMap.range dP) ≃ₗ[K] (⋀[K]^p (Fin m → K)) := eTop.symm.trans eExt
  have heTopP : ∀ x, eTop (koszulSubAct K uPB uPA p p x) =
      subWrapEnd (koszulSubAct K uPB uPA p (p - 1)) hinvP_r (eTop x) := fun x ↦
    (subWrapEquiv _).injective (Subtype.ext (hP_diff x))
  have heTopA : ∀ x, eTop (koszulSubAct K uAB uAA p p x) =
      subWrapEnd (koszulSubAct K uAB uAA p (p - 1)) hinvA_r (eTop x) := fun x ↦
    (subWrapEquiv _).injective (Subtype.ext (hA_diff x))
  have heAll_P : ∀ y, eAll ((subWrapEnd (koszulSubAct K uPB uPA p (p - 1)) hinvP_r - 1) y) =
      (extMap p uPA - 1) (eAll y) := fun y ↦ by
    obtain ⟨x, rfl⟩ := eTop.surjective y
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, eAll,
      LinearEquiv.trans_apply, ← heTopP, LinearEquiv.symm_apply_apply]
    congr 1; exact htop_equiv uPB uPA x
  have heAll_A : ∀ y, eAll (subWrapEnd (koszulSubAct K uAB uAA p (p - 1)) hinvA_r y) =
      extMap p uAA (eAll y) := fun y ↦ by
    obtain ⟨x, rfl⟩ := eTop.surjective y
    simp only [eAll, LinearEquiv.trans_apply, ← heTopA, LinearEquiv.symm_apply_apply]
    exact htop_equiv uAB uAA x
  exact layerEquiv_of_equiv eAll heAll_P heAll_A c₀

/-- Helper: single Heller-shift step (`1 ≤ b < p`) of the Koszul walk:
`BottomLayer (range d_b) c₀ ≃ₗ[K] BottomLayer (range d_{b+1}) (p - c₀)` intertwining `uA`. -/
private lemma koszulSub_walk_step (p : ℕ) [Fact p.Prime] [CharP K p]
    {m w b : ℕ} (hb1 : 1 ≤ b) (hblt : b < p)
    {uPB uAB : Module.End K (Fin (m + w) → K)} {uPA uAA : Module.End K (Fin m → K)}
    (hP_diff : ∀ x, koszulSubDiff K m w p b hb1 (le_of_lt hblt) (koszulSubAct K uPB uPA p b x) =
      koszulSubAct K uPB uPA p (b - 1) (koszulSubDiff K m w p b hb1 (le_of_lt hblt) x))
    (hA_diff : ∀ x, koszulSubDiff K m w p b hb1 (le_of_lt hblt) (koszulSubAct K uAB uAA p b x) =
      koszulSubAct K uAB uAA p (b - 1) (koszulSubDiff K m w p b hb1 (le_of_lt hblt) x))
    (hker_mid : LinearMap.ker (koszulSubDiff K m w p b hb1 (le_of_lt hblt)) =
      LinearMap.range ((koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
        (koszulSubDiff K m w p (b + 1) (by omega) hblt)))
    (hcomm_b : Commute (koszulSubAct K uPB uPA p b) (koszulSubAct K uAB uAA p b))
    (hinvP_b : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p b hb1 (le_of_lt hblt)),
      koszulSubAct K uPB uPA p (b - 1) x ∈
        LinearMap.range (koszulSubDiff K m w p b hb1 (le_of_lt hblt)))
    (hinvA_b : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p b hb1 (le_of_lt hblt)),
      koszulSubAct K uAB uAA p (b - 1) x ∈
        LinearMap.range (koszulSubDiff K m w p b hb1 (le_of_lt hblt)))
    (hcomm_rb : Commute (subWrapEnd (koszulSubAct K uPB uPA p (b - 1)) hinvP_b - 1)
      (subWrapEnd (koszulSubAct K uAB uAA p (b - 1)) hinvA_b))
    (hinvP_next : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p (b + 1) (by omega) hblt),
      koszulSubAct K uPB uPA p (b + 1 - 1) x ∈
        LinearMap.range (koszulSubDiff K m w p (b + 1) (by omega) hblt))
    (hinvA_next : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p (b + 1) (by omega) hblt),
      koszulSubAct K uAB uAA p (b + 1 - 1) x ∈
        LinearMap.range (koszulSubDiff K m w p (b + 1) (by omega) hblt))
    (hcomm_rn : Commute (subWrapEnd (koszulSubAct K uPB uPA p (b + 1 - 1)) hinvP_next - 1)
      (subWrapEnd (koszulSubAct K uAB uAA p (b + 1 - 1)) hinvA_next))
    (hpoly_pow : (polyDegAct K uPB (p - b) - 1) ^ p = 0)
    (hpoly_free : ∀ c, c ≠ p → blockCount (polyDegAct K uPB (p - b)) c = 0)
    (huPA_p : (uPA - 1) ^ p = 0)
    {c₀ : ℕ} (hc₀1 : 1 ≤ c₀) (hc₀p : c₀ ≤ p - 1) :
    LayerEquiv (subWrapEnd (koszulSubAct K uPB uPA p (b - 1)) hinvP_b - 1)
      (subWrapEnd (koszulSubAct K uAB uAA p (b - 1)) hinvA_b) hcomm_rb c₀
      (subWrapEnd (koszulSubAct K uPB uPA p (b + 1 - 1)) hinvP_next - 1)
      (subWrapEnd (koszulSubAct K uAB uAA p (b + 1 - 1)) hinvA_next) hcomm_rn (p - c₀) := by
  let db := koszulSubDiff K m w p b hb1 (le_of_lt hblt)
  let htop_P : ∀ x ∈ (⊤ : Submodule K (KoszulSubTerm K m w p b)),
      koszulSubAct K uPB uPA p b x ∈ (⊤ : Submodule K (KoszulSubTerm K m w p b)) :=
    fun _ _ ↦ Submodule.mem_top
  let htop_A : ∀ x ∈ (⊤ : Submodule K (KoszulSubTerm K m w p b)),
      koszulSubAct K uAB uAA p b x ∈ (⊤ : Submodule K (KoszulSubTerm K m w p b)) :=
    fun _ _ ↦ Submodule.mem_top
  have hkerP : ∀ x ∈ LinearMap.ker db, koszulSubAct K uPB uPA p b x ∈ LinearMap.ker db :=
    fun x hx ↦ by rw [LinearMap.mem_ker, hP_diff x, LinearMap.mem_ker.mp hx, LinearMap.map_zero]
  have hkerA : ∀ x ∈ LinearMap.ker db, koszulSubAct K uAB uAA p b x ∈ LinearMap.ker db :=
    fun x hx ↦ by rw [LinearMap.mem_ker, hA_diff x, LinearMap.mem_ker.mp hx, LinearMap.map_zero]
  let ιB : SubWrap (LinearMap.ker db) →ₗ[K] SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) :=
    { toFun := fun x ↦ (subWrapEquiv _).symm ⟨(subWrapEquiv _ x).1, Submodule.mem_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let πB : SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) →ₗ[K]
      SubWrap (LinearMap.range db) :=
    { toFun := fun x ↦ (subWrapEquiv _).symm ⟨db (subWrapEquiv _ x).1, ⟨_, rfl⟩⟩
      map_add' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (LinearMap.map_add db _ _))
      map_smul' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (LinearMap.map_smul db _ _)) }
  have hπB_surj : Function.Surjective πB := fun y ↦ by
    rcases (subWrapEquiv _ y).2 with ⟨x, hx⟩
    exact ⟨(subWrapEquiv _).symm ⟨x, Submodule.mem_top⟩,
      (subWrapEquiv _).injective (Subtype.ext hx)⟩
  obtain ⟨hFpow, hFfree⟩ :=
    koszulSub_term_free_of_poly p hb1 hblt hpoly_pow hpoly_free huPA_p htop_P
  have hH : LayerEquiv (subWrapEnd (koszulSubAct K uPB uPA p (b - 1)) hinvP_b - 1)
      (subWrapEnd (koszulSubAct K uAB uAA p (b - 1)) hinvA_b) hcomm_rb c₀
      (subWrapEnd (koszulSubAct K uPB uPA p b) hkerP - 1)
      (subWrapEnd (koszulSubAct K uAB uAA p b) hkerA)
      (subWrapEnd_commute_sub_one hkerP hkerA hcomm_b) (p - c₀) :=
    bottomLayer_heller_equiv p
      (uAX := subWrapEnd (koszulSubAct K uAB uAA p b) hkerA)
      (uAF := subWrapEnd (koszulSubAct K uAB uAA p b) htop_A)
      (uAY := subWrapEnd (koszulSubAct K uAB uAA p (b - 1)) hinvA_b)
      (uPX := subWrapEnd (koszulSubAct K uPB uPA p b) hkerP)
      (uPF := subWrapEnd (koszulSubAct K uPB uPA p b) htop_P)
      (uPY := subWrapEnd (koszulSubAct K uPB uPA p (b - 1)) hinvP_b)
      (subWrapEnd_commute_sub_one hkerP hkerA hcomm_b)
      (subWrapEnd_commute_sub_one htop_P htop_A hcomm_b)
      hcomm_rb ιB πB
      (fun a₁ a₂ h ↦ (subWrapEquiv _).injective (Subtype.ext
        (congrArg (fun z : SubWrap (⊤ : Submodule K (KoszulSubTerm K m w p b)) ↦
          (subWrapEquiv _ z).1) h)))
      hπB_surj
      (by
        ext x; constructor
        · rintro ⟨y, rfl⟩
          rw [LinearMap.mem_ker]
          exact (subWrapEquiv _).injective (Subtype.ext (LinearMap.mem_ker.mp (subWrapEquiv _ y).2))
        · intro hx
          rw [LinearMap.mem_ker] at hx
          refine ⟨(subWrapEquiv _).symm ⟨(subWrapEquiv _ x).1,
            LinearMap.mem_ker.mpr (congrArg (fun t ↦ (subWrapEquiv _ t).1) hx)⟩,
            (subWrapEquiv _).injective (Subtype.ext rfl)⟩)
      (fun _ ↦ (subWrapEquiv _).injective (Subtype.ext rfl))
      (fun y ↦ (subWrapEquiv _).injective (Subtype.ext (hA_diff (subWrapEquiv _ y).1)))
      (fun _ ↦ (subWrapEquiv _).injective (Subtype.ext rfl))
      (fun y ↦ (subWrapEquiv _).injective (Subtype.ext (hP_diff (subWrapEquiv _ y).1)))
      hFpow hFfree hc₀1 hc₀p
  let eCong : KoszulSubTerm K m w p (b + 1 - 1) ≃ₗ[K] KoszulSubTerm K m w p b :=
    koszulSubCongr K (Nat.add_sub_cancel b 1)
  have hker_iff : ∀ y, y ∈ LinearMap.ker db ↔
      ∃ z ∈ LinearMap.range (koszulSubDiff K m w p (b + 1) (by omega) hblt), eCong z = y :=
    fun y ↦ by rw [hker_mid, LinearMap.range_comp, Submodule.mem_map]; rfl
  let eStep : SubWrap (LinearMap.ker db) ≃ₗ[K]
      SubWrap (LinearMap.range (koszulSubDiff K m w p (b + 1) (by omega) hblt)) :=
    { toFun := fun y ↦ (subWrapEquiv _).symm ⟨eCong.symm (subWrapEquiv _ y).1, by
        rcases (hker_iff _).mp (subWrapEquiv _ y).2 with ⟨z, hz, hzeq⟩
        rw [← hzeq, eCong.symm_apply_apply]; exact hz⟩
      invFun := fun x ↦ (subWrapEquiv _).symm ⟨eCong (subWrapEquiv _ x).1,
        (hker_iff _).mpr ⟨_, (subWrapEquiv _ x).2, rfl⟩⟩
      left_inv := fun y ↦ (subWrapEquiv _).injective (Subtype.ext (eCong.apply_symm_apply _))
      right_inv := fun x ↦ (subWrapEquiv _).injective (Subtype.ext (eCong.symm_apply_apply _))
      map_add' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_add eCong.symm _ _))
      map_smul' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_smul eCong.symm _ _)) }
  have hcongr_act : ∀ (uQ : Module.End K (Fin (m + w) → K)) (uM : Module.End K (Fin m → K))
      {b' : ℕ} (hb' : b' = b) (x : KoszulSubTerm K m w p b),
      (koszulSubCongr K hb').symm (koszulSubAct K uQ uM p b x) =
        koszulSubAct K uQ uM p b' ((koszulSubCongr K hb').symm x) := by
    intro uQ uM; rintro _ rfl _; rfl
  have heStep_P : ∀ y, eStep ((subWrapEnd (koszulSubAct K uPB uPA p b) hkerP - 1) y) =
      (subWrapEnd (koszulSubAct K uPB uPA p (b + 1 - 1)) hinvP_next - 1) (eStep y) := fun y ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    congr 1
  have heStep_A : ∀ y, eStep (subWrapEnd (koszulSubAct K uAB uAA p b) hkerA y) =
      subWrapEnd (koszulSubAct K uAB uAA p (b + 1 - 1)) hinvA_next (eStep y) := fun y ↦
    (subWrapEquiv _).injective
      (Subtype.ext (hcongr_act uAB uAA (Nat.add_sub_cancel b 1) (subWrapEquiv _ y).1))
  exact layerEquiv_trans hH (layerEquiv_of_equiv eStep heStep_P heStep_A (p - c₀))

/-- Helper: walking the exact degree-`p` Koszul complex (`p` odd prime) via
`bottomLayer_heller_equiv` yields a `uA`-equivariant isomorphism
`BottomLayer (uPKer - 1) c' ≃ₗ[K] BottomLayer (extMap p uPA - 1) c'` for all `1 ≤ c' ≤ p - 1`. -/
private lemma koszulSub_walk_equiv (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {m w : ℕ} {uPB uAB : Module.End K (Fin (m + w) → K)} {uPA uAA : Module.End K (Fin m → K)}
    (hP_AB : ∀ v, uPB (subIncl K m w v) = subIncl K m w (uPA v))
    (hP_BC : ∀ v, quotProj K m w (uPB v) = (1 : Module.End K (Fin w → K)) (quotProj K m w v))
    (hA_AB : ∀ v, uAB (subIncl K m w v) = subIncl K m w (uAA v))
    (hA_BC : ∀ v, quotProj K m w (uAB v) = jordanBlock K w (quotProj K m w v))
    (hcomm_B : Commute uPB uAB) (hcomm_A : Commute uPA uAA)
    (hfree_lt : ∀ k, 1 ≤ k → k < p →
      ((polyDegAct K uPB k - 1) ^ p = 0) ∧
      (∀ c, c ≠ p → blockCount (polyDegAct K uPB k) c = 0))
    (huPA_p : (uPA - 1) ^ p = 0)
    (hker_π_P : ∀ f ∈ LinearMap.ker (polyDegQuot K m w p),
      polyDegAct K uPB p f ∈ LinearMap.ker (polyDegQuot K m w p))
    (hker_π_A : ∀ f ∈ LinearMap.ker (polyDegQuot K m w p),
      polyDegAct K uAB p f ∈ LinearMap.ker (polyDegQuot K m w p))
    (hcomm_Ker : Commute (subWrapEnd (polyDegAct K uPB p) hker_π_P - 1)
      (subWrapEnd (polyDegAct K uAB p) hker_π_A))
    (hcomm_ext : Commute (extMap p uPA - 1) (extMap p uAA))
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    LayerEquiv (subWrapEnd (polyDegAct K uPB p) hker_π_P - 1)
      (subWrapEnd (polyDegAct K uAB p) hker_π_A) hcomm_Ker c'
      (extMap p uPA - 1) (extMap p uAA) hcomm_ext c' := by
  have hp : p.Prime := Fact.out
  obtain ⟨hP_diff, _, _, hker_quot, hker_mid, hker_top⟩ :=
    koszulSub_exact K hp.pos uPB uPA 1 hP_AB hP_BC
  obtain ⟨hA_diff, _, _, _, _, _⟩ :=
    koszulSub_exact K hp.pos uAB uAA (jordanBlock K w) hA_AB hA_BC
  have hcomm_koszul : ∀ b,
      Commute (koszulSubAct K uPB uPA p b) (koszulSubAct K uAB uAA p b) := fun b ↦ by
    have h1 : ∀ f : PolyDeg K (m + w) (p - b),
        polyDegAct K uPB (p - b) (polyDegAct K uAB (p - b) f) =
          polyDegAct K uAB (p - b) (polyDegAct K uPB (p - b) f) := fun f ↦ Subtype.ext <| by
      have hL := AlgHom.congr_fun (polyAct_comp_end uPB uAB) f.1
      have hR := AlgHom.congr_fun (polyAct_comp_end uAB uPB) f.1
      simp only [AlgHom.comp_apply] at hL hR
      change polyAct K uPB (polyAct K uAB f.1) = polyAct K uAB (polyAct K uPB f.1)
      rw [hL, hR, hcomm_B.eq]
    have h2 : ∀ ω : ⋀[K]^b (Fin m → K),
        extMap b uPA (extMap b uAA ω) = extMap b uAA (extMap b uPA ω) := fun ω ↦ by
      have h : extMap b uPA * extMap b uAA = extMap b uAA * extMap b uPA := by
        rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, extMap, extMap,
          ← exteriorPower.map_comp, ← exteriorPower.map_comp,
          ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hcomm_A.eq]
      exact LinearMap.congr_fun h ω
    rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro f ω
    simp only [koszulSubAct, Module.End.mul_apply, TensorProduct.map_tmul]
    rw [h1 f, h2 ω]
  let fPWrap (b : ℕ) {S : Submodule K (KoszulSubTerm K m w p b)}
      (hS : ∀ x ∈ S, koszulSubAct K uPB uPA p b x ∈ S) : Module.End K (SubWrap S) :=
    subWrapEnd (koszulSubAct K uPB uPA p b) hS
  let fAWrap (b : ℕ) {S : Submodule K (KoszulSubTerm K m w p b)}
      (hS : ∀ x ∈ S, koszulSubAct K uAB uAA p b x ∈ S) : Module.End K (SubWrap S) :=
    subWrapEnd (koszulSubAct K uAB uAA p b) hS
  have hcomm_sub : ∀ (b : ℕ) {S : Submodule K (KoszulSubTerm K m w p b)}
      (hPS : ∀ x ∈ S, koszulSubAct K uPB uPA p b x ∈ S)
      (hAS : ∀ x ∈ S, koszulSubAct K uAB uAA p b x ∈ S),
      Commute (fPWrap b hPS - 1) (fAWrap b hAS) :=
    fun b _ hPS hAS ↦ subWrapEnd_commute_sub_one hPS hAS (hcomm_koszul b)
  have hinvP : ∀ (b : ℕ) (hb1 : 1 ≤ b) (hbp : b ≤ p),
      ∀ x ∈ LinearMap.range (koszulSubDiff K m w p b hb1 hbp),
        koszulSubAct K uPB uPA p (b - 1) x ∈
          LinearMap.range (koszulSubDiff K m w p b hb1 hbp) := by
    rintro b hb1 hbp _ ⟨y, rfl⟩; exact ⟨koszulSubAct K uPB uPA p b y, hP_diff b hb1 hbp y⟩
  have hinvA : ∀ (b : ℕ) (hb1 : 1 ≤ b) (hbp : b ≤ p),
      ∀ x ∈ LinearMap.range (koszulSubDiff K m w p b hb1 hbp),
        koszulSubAct K uAB uAA p (b - 1) x ∈
          LinearMap.range (koszulSubDiff K m w p b hb1 hbp) := by
    rintro b hb1 hbp _ ⟨y, rfl⟩; exact ⟨koszulSubAct K uAB uAA p b y, hA_diff b hb1 hbp y⟩
  have hcast_b : ∀ {b₁ b₂ : ℕ} (hb : b₁ = b₂) (h1₁ : 1 ≤ b₁) (hp₁ : b₁ ≤ p)
      (h1₂ : 1 ≤ b₂) (hp₂ : b₂ ≤ p) {c₀ c₁ : ℕ},
      LayerEquiv (fPWrap (b₁ - 1) (hinvP b₁ h1₁ hp₁) - 1)
        (fAWrap (b₁ - 1) (hinvA b₁ h1₁ hp₁)) (hcomm_sub (b₁ - 1) _ _) c₀
        (extMap p uPA - 1) (extMap p uAA) hcomm_ext c₁ →
      LayerEquiv (fPWrap (b₂ - 1) (hinvP b₂ h1₂ hp₂) - 1)
        (fAWrap (b₂ - 1) (hinvA b₂ h1₂ hp₂)) (hcomm_sub (b₂ - 1) _ _) c₀
        (extMap p uPA - 1) (extMap p uAA) hcomm_ext c₁ := by
    rintro _ _ rfl _ _ _ _ _ _ h; exact h
  have hind : ∀ (d : ℕ) (hd : d ≤ p - 1) (c₀ : ℕ), 1 ≤ c₀ → c₀ ≤ p - 1 →
      LayerEquiv (fPWrap (p - d - 1) (hinvP (p - d) (by omega) (by omega)) - 1)
        (fAWrap (p - d - 1) (hinvA (p - d) _ _))
        (hcomm_sub (p - d - 1) _ _) c₀
        (extMap p uPA - 1) (extMap p uAA) hcomm_ext (if Even d then c₀ else p - c₀) := by
    intro d
    induction d with
    | zero =>
      intro _ c₀ _ _
      simp only [show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte]
      exact hcast_b (Nat.sub_zero p).symm hp.pos le_rfl (by omega) (by omega)
        (koszulSub_walk_base p (hP_diff p hp.pos le_rfl) (hA_diff p hp.pos le_rfl) hker_top
          (hinvP p hp.pos le_rfl) (hinvA p hp.pos le_rfl) (hcomm_sub (p - 1) _ _) hcomm_ext c₀)
    | succ d ih =>
      intro hd c₀ hc₀1 hc₀p
      set b := p - (d + 1)
      have hb1 : 1 ≤ b := by omega
      have hblt : b < p := by omega
      obtain ⟨hpoly_pow, hpoly_free⟩ := hfree_lt (p - b) (by omega) (by omega)
      have hS := koszulSub_walk_step p hb1 hblt
        (hP_diff b hb1 (le_of_lt hblt)) (hA_diff b hb1 (le_of_lt hblt)) (hker_mid b hb1 hblt)
        (hcomm_koszul b) (hinvP b hb1 (le_of_lt hblt)) (hinvA b hb1 (le_of_lt hblt))
        (hcomm_sub (b - 1) _ _) (hinvP (b + 1) (by omega) hblt) (hinvA (b + 1) (by omega) hblt)
        (hcomm_sub (b + 1 - 1) _ _) hpoly_pow hpoly_free huPA_p hc₀1 hc₀p
      have hIH := hcast_b (show p - d = b + 1 by omega) (by omega) (by omega)
        (by omega) hblt (ih (by omega) (p - c₀) (by omega) (by omega))
      have heq_idx : (if Even d then p - c₀ else p - (p - c₀)) =
          (if Even (d + 1) then c₀ else p - c₀) := by
        have hsub_sub : p - (p - c₀) = c₀ := Nat.sub_sub_self (by omega)
        by_cases hev : Even d
        · have hodd : ¬ Even (d + 1) := by obtain ⟨t, ht⟩ := hev; intro ⟨s, hs⟩; omega
          simp [hev, hodd]
        · have hev' : Even (d + 1) := by
            obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev; exact ⟨t + 1, by omega⟩
          simp [hev, hev', hsub_sub]
      rw [← heq_idx]
      exact layerEquiv_trans hS hIH
  have hfin := hind (p - 1) le_rfl c' hc1 hcp
  have hev_p1 : Even (p - 1) := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t, by omega⟩
  simp only [hev_p1, ↓reduceIte] at hfin
  have hR1 := hcast_b (show p - (p - 1) = 1 by have := hp.pos; omega) (by omega) (by omega)
    le_rfl hp.pos hfin
  let eZ := koszulSubZeroEquiv K m w p
  have hrange0_iff : ∀ y, y ∈ LinearMap.ker (polyDegQuot K m w p) ↔
      ∃ z ∈ LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.pos), eZ z = y := fun y ↦ by
    rw [hker_quot, LinearMap.mem_range]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  let e0 : SubWrap (LinearMap.ker (polyDegQuot K m w p)) ≃ₗ[K]
      SubWrap (LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.pos)) :=
    { toFun := fun y ↦ (subWrapEquiv _).symm ⟨eZ.symm (subWrapEquiv _ y).1, by
        rcases (hrange0_iff _).mp (subWrapEquiv _ y).2 with ⟨z, hz, hzeq⟩
        rw [← hzeq, eZ.symm_apply_apply]; exact hz⟩
      invFun := fun x ↦ (subWrapEquiv _).symm ⟨eZ (subWrapEquiv _ x).1,
        (hrange0_iff _).mpr ⟨_, (subWrapEquiv _ x).2, rfl⟩⟩
      left_inv := fun y ↦ (subWrapEquiv _).injective (Subtype.ext (eZ.apply_symm_apply _))
      right_inv := fun x ↦ (subWrapEquiv _).injective (Subtype.ext (eZ.symm_apply_apply _))
      map_add' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_add eZ.symm _ _))
      map_smul' := fun _ _ ↦ (subWrapEquiv _).injective (Subtype.ext (map_smul eZ.symm _ _)) }
  have hcz : ∀ (uQ : Module.End K (Fin (m + w) → K)) (uM : Module.End K (Fin m → K)) x,
      eZ (koszulSubAct K uQ uM p 0 x) = polyDegAct K uQ p (eZ x) := fun uQ uM x ↦ by
    refine TensorProduct.inductionOn x (fun f ω ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
      simp only [map_add, h₁, h₂])
    have hact0 : extMap 0 uM ω = ω := by rw [extMap_zero]; rfl
    simp only [koszulSubAct, TensorProduct.map_tmul, hact0, eZ, koszulSubZeroEquiv,
      LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      TensorProduct.rid_tmul, map_smul]
    rfl
  have he0_P : ∀ y, e0 ((subWrapEnd (polyDegAct K uPB p) hker_π_P - 1) y) =
      (fPWrap 0 (hinvP 1 le_rfl hp.pos) - 1) (e0 y) := fun y ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    congr 1
    apply (subWrapEquiv _).injective; apply Subtype.ext
    apply eZ.injective
    change eZ (eZ.symm (polyDegAct K uPB p (subWrapEquiv _ y).1)) =
      eZ (koszulSubAct K uPB uPA p 0 (eZ.symm (subWrapEquiv _ y).1))
    rw [eZ.apply_symm_apply, hcz, eZ.apply_symm_apply]
  have he0_A : ∀ y, e0 (subWrapEnd (polyDegAct K uAB p) hker_π_A y) =
      fAWrap 0 (hinvA 1 le_rfl hp.pos) (e0 y) := fun y ↦ by
    apply (subWrapEquiv _).injective; apply Subtype.ext
    apply eZ.injective
    change eZ (eZ.symm (polyDegAct K uAB p (subWrapEquiv _ y).1)) =
      eZ (koszulSubAct K uAB uAA p 0 (eZ.symm (subWrapEquiv _ y).1))
    rw [eZ.apply_symm_apply, hcz, eZ.apply_symm_apply]
  exact layerEquiv_trans (layerEquiv_of_equiv e0 he0_P he0_A c') hR1

/-- Helper: `frobEmb K w p : (Fin w → K) →ₗ[K] PolyDeg K w p` is injective for `p` prime. -/
private lemma frobEmb_injective (p : ℕ) [Fact p.Prime] (w : ℕ) :
    Function.Injective (frobEmb K w p) := by
  have hp : p.Prime := Fact.out
  rw [injective_iff_map_eq_zero]
  intro v hf0
  funext i
  have hcoeff := congrArg (fun g : PolyDeg K w p ↦ g.1.coeff (Finsupp.single i p)) hf0
  change (∑ j : Fin w, v j • (MvPolynomial.X j : MvPolynomial (Fin w) K) ^ p).coeff
      (Finsupp.single i p) = 0 at hcoeff
  rw [MvPolynomial.coeff_sum] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simp only [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, ↓reduceIte, smul_eq_mul, mul_one] at hcoeff
    exact hcoeff
  · intro j _ hj
    simp only [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial]
    have hne : Finsupp.single j p ≠ Finsupp.single i p := fun h ↦
      hj (by
        have := congrArg (fun α : Fin w →₀ ℕ ↦ α j) h
        simp only [Finsupp.single_eq_same] at this
        by_contra hne'
        rw [Finsupp.single_eq_of_ne hne'] at this
        exact hp.ne_zero this)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `(prodSubOpP - 1) ^ p = 0`. -/
private lemma uPA_sub_one_pow_prime (p : ℕ) [Fact p.Prime] (w : ℕ)
    (hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le) :
    (prodSubOpP K w p hp2 - 1) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  let eA := prodSubEquiv K w p hp2
  have h1 : (TensorProduct.map (1 : Module.End K (Fin w → K)) (jordanBlock K (p - 1)) - 1) ^ p =
      0 := by
    have heq : TensorProduct.map (1 : Module.End K (Fin w → K)) (jordanBlock K (p - 1)) - 1 =
        LinearMap.lTensor (Fin w → K) (shift K (p - 1)) := by
      apply TensorProduct.ext'; intro a b
      change a ⊗ₜ[K] (b + shift K (p - 1) b) - a ⊗ₜ[K] b = a ⊗ₜ[K] shift K (p - 1) b
      rw [TensorProduct.tmul_add, add_sub_cancel_left]
    rw [heq]
    have hlpow : ∀ t, (LinearMap.lTensor (Fin w → K) (shift K (p - 1))) ^ t =
        LinearMap.lTensor (Fin w → K) (shift K (p - 1) ^ t) := fun t ↦ by
      induction t with
      | zero => ext a b; simp
      | succ t iht => ext a b; simp [pow_succ, Module.End.mul_apply, iht]
    have hsh : shift K (p - 1) ^ p = 0 := by
      calc shift K (p - 1) ^ p
          = shift K (p - 1) ^ ((p - 1) + 1) := by congr 1; omega
        _ = shift K (p - 1) ^ (p - 1) * shift K (p - 1) := pow_succ _ _
        _ = 0 := by rw [shift_pow_self, zero_mul]
    rw [hlpow, hsh, LinearMap.lTensor_zero]
  apply LinearMap.ext; intro v
  apply eA.symm.injective
  have heA_symm : ∀ x, eA.symm (prodSubOpP K w p hp2 x) =
      TensorProduct.map 1 (jordanBlock K (p - 1)) (eA.symm x) := fun x ↦ by
    simp [prodSubOpP, eA, LinearEquiv.conj_apply]
  rw [pow_sub_one_conj eA.symm heA_symm p v, h1, LinearMap.zero_apply, LinearMap.zero_apply,
    map_zero]

/-- Helper: assembling `bottomLayer_extMap_p_sub_one` from opaque block-triangular operators
`(uPB, uAB, uPA, uAA)` and the `polyDeg_tensor_prime_decomp` splitting. -/
private lemma bottomLayer_extMap_p_sub_one_core {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {m w : ℕ}
    {uPB uAB : Module.End K (Fin (m + w) → K)} {uPA uAA : Module.End K (Fin m → K)}
    (hP_AB : ∀ v, uPB (subIncl K m w v) = subIncl K m w (uPA v))
    (hP_BC : ∀ v, quotProj K m w (uPB v) = (1 : Module.End K (Fin w → K)) (quotProj K m w v))
    (hA_AB : ∀ v, uAB (subIncl K m w v) = subIncl K m w (uAA v))
    (hA_BC : ∀ v, quotProj K m w (uAB v) = jordanBlock K w (quotProj K m w v))
    (hcomm_B : Commute uPB uAB) (hcomm_A : Commute uPA uAA) (huPA_p : (uPA - 1) ^ p = 0)
    (hfree_lt : ∀ k, 1 ≤ k → k < p →
      ((polyDegAct K uPB k - 1) ^ p = 0) ∧
      (∀ c, c ≠ p → blockCount (polyDegAct K uPB k) c = 0))
    {F : Type u} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (fF : Module.End K F) (ePoly : PolyDeg K (m + w) p ≃ₗ[K] ((Fin w → K) × F)) (κ : K)
    (hκ0 : κ ≠ 0) (hePoly_P : ∀ z, ePoly (polyDegAct K uPB p z) = LinearMap.prodMap 1 fF (ePoly z))
    (hfF_p : (fF - 1) ^ p = 0) (hfF_free : ∀ c, c ≠ p → blockCount fF c = 0)
    (hpoly_frob : ∀ v : Fin w → K, polyDegQuot K m w p (ePoly.symm (v, 0)) = κ • frobEmb K w p v)
    (hcomm_ext : Commute (extMap p uPA - 1) (extMap p uAA)) :
    (∀ c', 1 ≤ c' → c' ≤ p - 2 → finrank K (BottomLayer (extMap p uPA - 1) c') = 0) ∧
    (∃ e : BottomLayer (extMap p uPA - 1) (p - 1) ≃ₗ[K] SymPModFrob K w p,
      ∀ z, e (bottomLayerMap (extMap p uPA - 1) (extMap p uAA) hcomm_ext (p - 1) z) =
        symPModFrobAct p w (e z)) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  obtain ⟨_, hP_quot, hπ_surj, _, _, _⟩ := koszulSub_exact K hp.pos uPB uPA 1 hP_AB hP_BC
  obtain ⟨_, hA_quot', _, _, _, _⟩ :=
    koszulSub_exact K hp.pos uAB uAA (jordanBlock K w) hA_AB hA_BC
  have hcomm_E0 : Commute (polyDegAct K uPB p) (polyDegAct K uAB p) := by
    rw [Commute, SemiconjBy]; apply LinearMap.ext; intro f; apply Subtype.ext
    have hL := AlgHom.congr_fun (polyAct_comp_end uPB uAB) f.1
    have hR := AlgHom.congr_fun (polyAct_comp_end uAB uPB) f.1
    simp only [AlgHom.comp_apply] at hL hR
    change polyAct K uPB (polyAct K uAB f.1) = polyAct K uAB (polyAct K uPB f.1)
    rw [hL, hR, hcomm_B.eq]
  have hcomm_E : Commute (polyDegAct K uPB p - 1) (polyDegAct K uAB p) :=
    Commute.sub_left hcomm_E0 (Commute.one_left _)
  have hker_π_P : ∀ f ∈ LinearMap.ker (polyDegQuot K m w p),
      polyDegAct K uPB p f ∈ LinearMap.ker (polyDegQuot K m w p) := fun f hf ↦ by
    rw [LinearMap.mem_ker] at hf ⊢; rw [hP_quot, hf, LinearMap.map_zero]
  have hker_π_A : ∀ f ∈ LinearMap.ker (polyDegQuot K m w p),
      polyDegAct K uAB p f ∈ LinearMap.ker (polyDegQuot K m w p) := fun f hf ↦ by
    rw [LinearMap.mem_ker] at hf ⊢; rw [hA_quot', hf, LinearMap.map_zero]
  have hcomm_Ker : Commute (subWrapEnd (polyDegAct K uPB p) hker_π_P - 1)
      (subWrapEnd (polyDegAct K uAB p) hker_π_A) :=
    subWrapEnd_commute_sub_one hker_π_P hker_π_A hcomm_E0
  have h1_act : ∀ f : PolyDeg K w p, polyDegAct K (1 : Module.End K (Fin w → K)) p f = f :=
    fun f ↦ Subtype.ext (polyAct_one K f.1)
  have hπP' : ∀ f : PolyDeg K (m + w) p,
      polyDegQuot K m w p (polyDegAct K uPB p f) = polyDegQuot K m w p f := fun f ↦ by
    rw [hP_quot, h1_act]
  obtain ⟨hker_vanish, eQ, heQ⟩ := bottomLayer_ker_pi_of_split p hp3 hcomm_E hcomm_Ker
    (polyDegQuot K m w p) hπ_surj hπP' hA_quot'
    (subWrapEquiv (LinearMap.ker (polyDegQuot K m w p))) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (frobSub K w p) (fun q hq ↦ frobSub_invariant p w ⟨q, hq, rfl⟩) ePoly hePoly_P hfF_p hfF_free
    (fun v ↦ by
      rw [hpoly_frob, frobSub_eq_range_frobEmb]
      exact Submodule.smul_mem _ κ ⟨v, rfl⟩)
    (fun v hv ↦ by
      rw [hpoly_frob] at hv
      have hf0 : frobEmb K w p v = 0 := (smul_eq_zero.mp hv).resolve_left hκ0
      exact frobEmb_injective p w (hf0.trans (LinearMap.map_zero _).symm))
    (fun s hs ↦ by
      rw [frobSub_eq_range_frobEmb] at hs
      obtain ⟨v, rfl⟩ := hs
      refine ⟨κ⁻¹ • v, ?_⟩
      rw [hpoly_frob, map_smul, smul_smul, mul_inv_cancel₀ hκ0, one_smul])
  constructor
  · intro c' hc1 hc'le
    have hTop := koszulSub_walk_equiv p hp_odd hP_AB hP_BC hA_AB hA_BC hcomm_B hcomm_A
      hfree_lt huPA_p hker_π_P hker_π_A hcomm_Ker hcomm_ext hc1 (by omega)
    rw [← layerEquiv_finrank_eq hTop]
    exact hker_vanish c' hc1 hc'le
  · obtain ⟨eTop, heTop⟩ := layerEquiv_symm
      (koszulSub_walk_equiv p hp_odd hP_AB hP_BC hA_AB hA_BC hcomm_B hcomm_A
        hfree_lt huPA_p hker_π_P hker_π_A hcomm_Ker hcomm_ext (by omega) le_rfl)
    exact ⟨eTop.trans eQ, fun z ↦ by simp only [LinearEquiv.trans_apply, heTop, heQ]; rfl⟩

/-- **Exact `c = p - 1` Degree-`p` Layer Theorem**: for an odd prime `p`, field `K` of
characteristic `p`, and `M = J_w ⊠ J_{p - 1}^P` (`D = 1 ⊗ shift K (p - 1)`,
`x = jordanBlock K w ⊗ 1`), the non-free `P`-layers `F_{c'}^P(Λ^p M)` vanish for
`1 ≤ c' ≤ p - 2`, while `F_{p - 1}^P(Λ^p M) ≃ₗ[K] SymPModFrob K w p` intertwines `x` and
`symPModFrobAct p w`. -/
theorem bottomLayer_extMap_p_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (w : ℕ)
    (hcomm : Commute (LinearMap.lTensor (Fin w → K) (shift K (p - 1)))
      (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w))) :
    (∀ c', 1 ≤ c' → c' ≤ p - 2 →
      finrank K (BottomLayer
        (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1) c') = 0) ∧
    (∃ e : BottomLayer
        (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1) (p - 1) ≃ₗ[K]
        SymPModFrob K w p,
      ∀ z, e (bottomLayerMap
          (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1)
          (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w)))
          (commute_extMap_diff hcomm p) (p - 1) z) =
        symPModFrobAct p w (e z)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbt := prodBlock_blockTriangular (K := K) w p hp2
  have hcomm_ext : Commute (extMap p (prodSubOpP K w p hp2) - 1)
      (extMap p (prodSubOpA K w p hp2)) :=
    Commute.sub_left (by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp,
        ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hbt.2.2.2.2.2.eq]) (Commute.one_left _)
  have hCoreAll :
      (∀ c', 1 ≤ c' → c' ≤ p - 2 →
        finrank K (BottomLayer (extMap p (prodSubOpP K w p hp2) - 1) c') = 0) ∧
      (∃ e : BottomLayer (extMap p (prodSubOpP K w p hp2) - 1) (p - 1) ≃ₗ[K] SymPModFrob K w p,
        ∀ z, e (bottomLayerMap (extMap p (prodSubOpP K w p hp2) - 1)
            (extMap p (prodSubOpA K w p hp2)) hcomm_ext (p - 1) z) =
          symPModFrobAct p w (e z)) := by
    have hdec := polyDeg_tensor_prime_decomp (K := K) p w hp2
    rcases hdec.2.2 with ⟨F, _, _, _, fF, ePoly, κ, hκ⟩
    exact bottomLayer_extMap_p_sub_one_core p hp_odd
      hbt.1 hbt.2.1 hbt.2.2.1 hbt.2.2.2.1 hbt.2.2.2.2.1 hbt.2.2.2.2.2
      (uPA_sub_one_pow_prime p w hp2) hdec.1 fF ePoly κ
      hκ.1 hκ.2.1 hκ.2.2.1 hκ.2.2.2.1 hκ.2.2.2.2 hcomm_ext
  have heA_P : ∀ z, prodSubEquiv K w p hp2
      ((1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) z) =
      prodSubOpP K w p hp2 (prodSubEquiv K w p hp2 z) := by
    intro z
    have h1D : (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) =
        TensorProduct.map 1 (jordanBlock K (p - 1)) := by
      apply TensorProduct.ext'; intro a b
      change a ⊗ₜ[K] b + a ⊗ₜ[K] shift K (p - 1) b = a ⊗ₜ[K] (b + shift K (p - 1) b)
      rw [TensorProduct.tmul_add]
    rw [h1D]
    simp only [prodSubOpP, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  have heA_A : ∀ z, prodSubEquiv K w p hp2
      (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w) z) =
      prodSubOpA K w p hp2 (prodSubEquiv K w p hp2 z) := by
    intro z
    have hR : LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w) =
        TensorProduct.map (jordanBlock K w) (1 : Module.End K (Fin (p - 1) → K)) := by
      apply TensorProduct.ext'; intro a b; rfl
    rw [hR]
    simp only [prodSubOpA, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  refine ⟨fun c' hc1 hc'le ↦ ?_, layerEquiv_trans_any
    (layerEquiv_extMap_of_equiv p (commute_extMap_diff hcomm p) hcomm_ext
      (prodSubEquiv K w p hp2) heA_P heA_A (p - 1)) hCoreAll.2⟩
  rw [layerEquiv_finrank_eq (layerEquiv_extMap_of_equiv p (commute_extMap_diff hcomm p) hcomm_ext
    (prodSubEquiv K w p hp2) heA_P heA_A c')]
  exact hCoreAll.1 c' hc1 hc'le

end LayerPSubOne

/-! ### 2. Commuting Layer Parity (`HasLayerParity`) and Closure Laws -/

section CommutingLayerParity

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Commuting layer-parity property `HasLayerParity p D x hDx ε`: for every non-free `P`-layer
`1 ≤ c' ≤ p - 1`, `bottomLayerMap D x hDx c'` has parity `ε + c' + 1` modulo `2`. -/
def HasLayerParity [FiniteDimensional K M] (p : ℕ)
    (D x : Module.End K M) (hDx : Commute D x) (ε : ZMod 2) : Prop :=
  ∀ c', 1 ≤ c' → c' ≤ p - 1 → HasParity p (bottomLayerMap D x hDx c') (ε + (c' : ZMod 2) + 1)

/-- Conjugacy invariance of `HasLayerParity`. -/
lemma hasLayerParity_conj [FiniteDimensional K M] [FiniteDimensional K N]
    {p : ℕ} {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (e : M ≃ₗ[K] N)
    (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v))
    {ε : ZMod 2} (h : HasLayerParity p DN xN hN ε) :
    HasLayerParity p DM xM hM ε := fun c' hc1 hcp d hd hne ↦ by
  refine h c' hc1 hcp d hd ?_
  rwa [← blockCount_conj' _ _ (bottomLayerEquiv DM DN e heD c')
    (bottomLayerEquiv_map hM hN e heD hex c') d]

/-- Operator-equality congruence for `HasLayerParity`. -/
lemma hasLayerParity_congr_ops [FiniteDimensional K M] {p : ℕ}
    {D₁ D₂ x₁ x₂ : Module.End K M} (hD : D₁ = D₂) (hx : x₁ = x₂)
    (h₁ : Commute D₁ x₁) (h₂ : Commute D₂ x₂) {ε : ZMod 2}
    (h : HasLayerParity p D₂ x₂ h₂ ε) :
    HasLayerParity p D₁ x₁ h₁ ε := by
  subst hD; subst hx; exact h

/-- `HasLayerParity` holds vacuously on any subsingleton space. -/
lemma hasLayerParity_of_subsingleton [FiniteDimensional K M] [Subsingleton M]
    (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) (ε : ZMod 2) :
    HasLayerParity p D x hDx ε := fun c' _ _ d _ hne ↦ by
  have _ : Subsingleton (BottomLayer D c') := by
    refine ⟨fun a b ↦ ?_⟩
    rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨u, hu⟩, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨v, hv⟩, rfl⟩
    congr 1; exact Subtype.ext (Subsingleton.elim u v)
  exact absurd (blockCount_of_subsingleton _ d) hne

/-- `HasLayerParity` is preserved by finite direct sums (`LinearMap.piMap`). -/
lemma hasLayerParity_piMap {ι : Type*} [Finite ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    {p : ℕ} {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i))
    {ε : ZMod 2} (h : ∀ i, HasLayerParity p (D i) (x i) (hDx i) ε) :
    HasLayerParity p (LinearMap.piMap D) (LinearMap.piMap x) (commute_piMap hDx) ε := by
  have : Fintype ι := Fintype.ofFinite ι
  intro c' hc1 hcp d hd hne
  rw [blockCount_bottomLayerMap_piMap hDx c' d] at hne
  have hex : ∃ i : ι, blockCount (bottomLayerMap (D i) (x i) (hDx i) c') d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero fun i _ ↦ hall i)
  obtain ⟨i, hi⟩ := hex
  exact h i c' hc1 hcp d hd hi

/-- `HasLayerParity` is multiplicative under tensor products (shifts parity by `ε₁ + ε₂ + 1`). -/
lemma hasLayerParity_tensor [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN)
    (hxM : IsUnipotent xM) (hxN : IsUnipotent xN)
    {ε₁ ε₂ : ZMod 2} (h₁ : HasLayerParity p DM xM hM ε₁) (h₂ : HasLayerParity p DN xN hN ε₂) :
    HasLayerParity p (tensorDiff DM DN) (TensorProduct.map xM xN)
      (commute_tensorDiff_tensorMap hM hN) (ε₁ + ε₂ + 1) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hlaw := tensorParityLaw_unconditional (K := K) p hp_odd
  intro c hc1 hcp d hd hne
  rw [blockCount_bottomLayerMap_tensor p hDM hDN hM hN hc1 hcp d] at hne
  have hex : ∃ a ∈ Finset.Icc 1 (p - 1), ∃ b ∈ Finset.Icc 1 (p - 1),
      blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c *
        blockCount (TensorProduct.map (bottomLayerMap DM xM hM a)
          (bottomLayerMap DN xN hN b)) d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ hall a ha b hb)
  obtain ⟨a, ha, b, hb, hprod⟩ := hex
  rw [Finset.mem_Icc] at ha hb
  have h1pos : 0 < blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c :=
    Nat.pos_of_ne_zero (left_ne_zero_of_mul hprod)
  have h2ne : blockCount (TensorProduct.map (bottomLayerMap DM xM hM a)
      (bottomLayerMap DN xN hN b)) d ≠ 0 := right_ne_zero_of_mul hprod
  have handvd : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt ha.1 (by omega)
  have hbndvd : ¬ p ∣ b := Nat.not_dvd_of_pos_of_lt hb.1 (by omega)
  have hcndvd : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc1 (by omega)
  have hc_par : (c : ZMod 2) = ((a + b - 1 : ℕ) : ZMod 2) :=
    hlaw a b c handvd hbndvd hcndvd h1pos
  have hd_par := hasParity_tensor_unconditional p hp2
    (isUnipotent_bottomLayerMap hM hxM a) (isUnipotent_bottomLayerMap hN hxN b)
    (h₁ a ha.1 ha.2) (h₂ b hb.1 hb.2) d hd h2ne
  rw [hd_par, hc_par, Nat.cast_sub (by omega : 1 ≤ a + b), Nat.cast_add, Nat.cast_one]
  have hsub : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
  rw [hsub]
  ring

/-- `HasLayerParity` on exterior powers of a direct sum `M × N` sharing a common slope `σ`. -/
lemma hasLayerParity_extMap_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN)
    (hxM : IsUnipotent xM) (hxN : IsUnipotent xN)
    (σ : ZMod 2) (n : ℕ)
    (hExtM : ∀ a ≤ n, HasLayerParity p (extMap a (1 + DM) - 1) (extMap a xM)
      (commute_extMap_diff hM a) ((a : ZMod 2) * σ + 1))
    (hExtN : ∀ b ≤ n, HasLayerParity p (extMap b (1 + DN) - 1) (extMap b xN)
      (commute_extMap_diff hN b) ((b : ZMod 2) * σ + 1)) :
    HasLayerParity p (extMap n (1 + LinearMap.prodMap DM DN) - 1)
      (extMap n (LinearMap.prodMap xM xN))
      (commute_extMap_diff (commute_prodMap hM hN) n) ((n : ZMod 2) * σ + 1) := by
  let Q := fun i : Fin (n + 1) ↦ (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(n - i.1) N)
  let DQ : ∀ i, Module.End K (Q i) := fun i ↦
    tensorDiff (extMap i.1 (1 + DM) - 1) (extMap (n - i.1) (1 + DN) - 1)
  let xQ : ∀ i, Module.End K (Q i) := fun i ↦
    TensorProduct.map (extMap i.1 xM) (extMap (n - i.1) xN)
  have hQ_comm : ∀ i, Commute (DQ i) (xQ i) := fun i ↦
    commute_tensorDiff_tensorMap (commute_extMap_diff hM i.1) (commute_extMap_diff hN (n - i.1))
  have hpi : HasLayerParity p (LinearMap.piMap DQ) (LinearMap.piMap xQ)
      (commute_piMap hQ_comm) ((n : ZMod 2) * σ + 1) := by
    refine hasLayerParity_piMap hQ_comm fun i ↦ ?_
    have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    have hten := hasLayerParity_tensor p hp_odd
      (extMap_one_add_sub_one_pow_prime p hDM i.1)
      (extMap_one_add_sub_one_pow_prime p hDN (n - i.1))
      (commute_extMap_diff hM i.1) (commute_extMap_diff hN (n - i.1))
      (isUnipotent_extMap p hxM i.1) (isUnipotent_extMap p hxN (n - i.1))
      (hExtM i.1 hi_le) (hExtN (n - i.1) (Nat.sub_le n i.1))
    have hpar : (i.1 : ZMod 2) * σ + 1 + ((n - i.1 : ℕ) : ZMod 2) * σ + 1 + 1 =
        (n : ZMod 2) * σ + 1 := by
      have hsum : ((i.1 : ZMod 2) + ((n - i.1 : ℕ) : ZMod 2)) = (n : ZMod 2) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hi_le]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      calc (i.1 : ZMod 2) * σ + 1 + ((n - i.1 : ℕ) : ZMod 2) * σ + 1 + 1
          = ((i.1 : ZMod 2) + ((n - i.1 : ℕ) : ZMod 2)) * σ + 1 + (1 + 1) := by ring
        _ = (n : ZMod 2) * σ + 1 := by rw [hsum, h2, add_zero]
    have hpar' : ((i.1 : ZMod 2) * σ + 1) + (((n - i.1 : ℕ) : ZMod 2) * σ + 1) + 1 =
        (n : ZMod 2) * σ + 1 := by
      simpa [add_assoc] using hpar
    rwa [hpar'] at hten
  refine hasLayerParity_conj (commute_extMap_diff (commute_prodMap hM hN) n)
    (commute_piMap hQ_comm) (extProdEquiv K M N n).symm (fun z ↦ ?_) (fun z ↦ ?_) hpi
  · apply (extProdEquiv K M N n).injective
    rw [LinearEquiv.apply_symm_apply, ← extProdEquiv_diff DM DN n, LinearEquiv.apply_symm_apply]
  · apply (extProdEquiv K M N n).injective
    rw [LinearEquiv.apply_symm_apply, extProdEquiv_naturality, LinearEquiv.apply_symm_apply]

/-- Helper: if `(ι, π)` is a `(D, x)`-equivariant retraction (`π ∘ ι = id`), then every
`BottomLayer` block count of `M` is bounded above by that of `N`. -/
private lemma blockCount_bottomLayerMap_of_retract [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN)
    (ι : M →ₗ[K] N) (π : N →ₗ[K] M) (hπι : π.comp ι = LinearMap.id)
    (hιD : ∀ v, ι (DM v) = DN (ι v)) (hπD : ∀ w, π (DN w) = DM (π w))
    (hιx : ∀ v, ι (xM v) = xN (ι v)) (hπx : ∀ w, π (xN w) = xM (π w))
    (c' d : ℕ) :
    blockCount (bottomLayerMap DM xM hM c') d ≤ blockCount (bottomLayerMap DN xN hN c') d := by
  let ιL : BottomLayer DM c' →ₗ[K] BottomLayer DN c' := bottomLayerHom DM DN ι hιD c'
  let πL : BottomLayer DN c' →ₗ[K] BottomLayer DM c' := bottomLayerHom DN DM π hπD c'
  have hπιL : πL.comp ιL = LinearMap.id := by
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ιL, πL, bottomLayerHom_mkQ]
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun hπι v
  have hιL_x : ∀ z, ιL (bottomLayerMap DM xM hM c' z) = bottomLayerMap DN xN hN c' (ιL z) := by
    intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    simp only [ιL, bottomLayerHom_mkQ, bottomLayerMap_mkQ]
    congr 1; exact Subtype.ext (hιx v)
  have hπL_x : ∀ w, πL (bottomLayerMap DN xN hN c' w) = bottomLayerMap DM xM hM c' (πL w) := by
    intro w
    rcases Submodule.Quotient.mk_surjective _ w with ⟨⟨v, hv⟩, rfl⟩
    simp only [πL, bottomLayerHom_mkQ, bottomLayerMap_mkQ]
    congr 1; exact Subtype.ext (hπx v)
  let Kker := LinearMap.ker πL
  have hker_inv : ∀ w ∈ Kker, bottomLayerMap DN xN hN c' w ∈ Kker := fun w hw ↦ by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hπL_x, hw, map_zero]
  let fKer : Module.End K Kker := (bottomLayerMap DN xN hN c').restrict hker_inv
  have hπιL_app : ∀ z, πL (ιL z) = z := fun z ↦ LinearMap.congr_fun hπιL z
  let eSplit : (BottomLayer DM c' × Kker) ≃ₗ[K] BottomLayer DN c' :=
    LinearEquiv.ofBijective (ιL.coprod Kker.subtype)
      ⟨fun ⟨z₁, k₁⟩ ⟨z₂, k₂⟩ hab ↦ by
          change ιL z₁ + k₁.1 = ιL z₂ + k₂.1 at hab
          have hz : z₁ = z₂ := by
            have h := congrArg πL hab
            rw [map_add, map_add, hπιL_app, hπιL_app, LinearMap.mem_ker.mp k₁.2,
              LinearMap.mem_ker.mp k₂.2, add_zero, add_zero] at h
            exact h
          subst hz
          exact Prod.ext rfl (Subtype.ext (add_left_cancel hab)),
        fun w ↦ by
          have hk : w - ιL (πL w) ∈ Kker := by
            rw [LinearMap.mem_ker, map_sub, hπιL_app, sub_self]
          exact ⟨(πL w, ⟨w - ιL (πL w), hk⟩), by
            change ιL (πL w) + (w - ιL (πL w)) = w; abel⟩⟩
  have heSplit_x : ∀ p0 : BottomLayer DM c' × Kker,
      eSplit (LinearMap.prodMap (bottomLayerMap DM xM hM c') fKer p0) =
        bottomLayerMap DN xN hN c' (eSplit p0) := by
    rintro ⟨z, ⟨k, hk⟩⟩
    change ιL (bottomLayerMap DM xM hM c' z) + bottomLayerMap DN xN hN c' k =
      bottomLayerMap DN xN hN c' (ιL z + k)
    rw [map_add, hιL_x]
  have hbc := blockCount_conj' _ _ eSplit heSplit_x d
  rw [blockCount_prodMap] at hbc
  omega

/-- `HasLayerParity` on `TenPow K M r` follows from `HasLayerParity` on `M` by induction on `r`. -/
lemma hasLayerParity_tenPow [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} (hDM : DM ^ p = 0) (hM : Commute DM xM) (hxM : IsUnipotent xM)
    (σ : ZMod 2) (h1 : HasLayerParity p DM xM hM (σ + 1)) (r : ℕ) :
    HasLayerParity p (tenPowDiff DM r) (PiTensorProduct.map (fun _ : Fin r ↦ xM))
      (by
        rw [Commute, SemiconjBy]; apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
        simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, tenPowDiff,
          LinearMap.sub_apply, Module.End.one_apply, map_sub, PiTensorProduct.map_tprod]
        congr 1; congr 1; funext i
        have h1x : Commute (1 + DM) xM := Commute.add_left (Commute.one_left xM) hM
        exact LinearMap.congr_fun h1x.eq (v i))
      ((r : ZMod 2) * σ + 1) := by
  induction r with
  | zero =>
    intro c' hc1 hcp d hd hne
    have hD0 : tenPowDiff DM 0 = 0 := tenPowDiff_zero DM
    have hx0 : PiTensorProduct.map (fun _ : Fin 0 ↦ xM) = 1 := by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        Module.End.one_apply]
      congr 1; funext i; exact Fin.elim0 i
    have he0 : TenPow K M 0 ≃ₗ[K] K := PiTensorProduct.isEmptyEquiv (Fin 0)
    have hcomm0 : Commute (tenPowDiff DM 0) (PiTensorProduct.map (fun _ : Fin 0 ↦ xM)) := by
      rw [hD0, hx0]; exact Commute.zero_left 1
    have hbc0 : blockCount (bottomLayerMap (tenPowDiff DM 0)
        (PiTensorProduct.map (fun _ : Fin 0 ↦ xM)) hcomm0 c') d =
        blockCount (bottomLayerMap (0 : Module.End K K) (1 : Module.End K K)
          (Commute.zero_left 1) c') d :=
      blockCount_conj' _ _
        (bottomLayerEquiv _ _ he0 (fun v ↦ by rw [hD0]; simp) c')
        (bottomLayerEquiv_map hcomm0 (Commute.zero_left 1) he0
          (fun v ↦ by rw [hD0]; simp) (fun v ↦ by rw [hx0]; simp) c') d
    rw [hbc0] at hne
    by_cases hc1' : c' = 1
    · subst hc1'
      have hfin : finrank K (BottomLayer (0 : Module.End K K) 1) = 1 := by
        have hbl := finrank_bottomLayer_eq_blockCount (K := K) (u := (1 : Module.End K K)) le_rfl
        rw [sub_self] at hbl
        rw [hbl, blockCount_one, finrank_self]; simp
      have h1map : bottomLayerMap (0 : Module.End K K) (1 : Module.End K K)
          (Commute.zero_left 1) 1 = 1 := by
        apply LinearMap.ext; intro z
        rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
        simp [bottomLayerMap_mkQ]
      rw [h1map, blockCount_one, hfin] at hne
      have hd1 : d = 1 := by by_contra h; simp [h] at hne
      subst hd1
      simp only [Nat.cast_one, Nat.cast_zero, zero_mul, zero_add, right_eq_add]
      decide
    · have hfin : finrank K (BottomLayer (0 : Module.End K K) c') = 0 := by
        have hbl := finrank_bottomLayer_eq_blockCount (K := K) (u := (1 : Module.End K K)) hc1
        rw [sub_self] at hbl
        rw [hbl, blockCount_one]; simp [hc1']
      have _ : Subsingleton (BottomLayer (0 : Module.End K K) c') :=
        Module.finrank_zero_iff.mp hfin
      exact absurd (blockCount_of_subsingleton _ d) hne
  | succ r ih =>
    have hcomm_r : Commute (tenPowDiff DM r) (PiTensorProduct.map (fun _ : Fin r ↦ xM)) := by
      rw [Commute, SemiconjBy]; apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, tenPowDiff,
        LinearMap.sub_apply, Module.End.one_apply, map_sub, PiTensorProduct.map_tprod]
      congr 1; congr 1; funext i
      exact LinearMap.congr_fun (Commute.add_left (Commute.one_left xM) hM).eq (v i)
    have hx_ten_unip : IsUnipotent (PiTensorProduct.map (fun _ : Fin r ↦ xM)) := by
      clear ih h1 hcomm_r
      induction r with
      | zero =>
        refine ⟨1, ?_⟩
        apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
        simp only [pow_one, LinearMap.compMultilinearMap_apply, LinearMap.sub_apply,
          PiTensorProduct.map_tprod, Module.End.one_apply, LinearMap.zero_apply]
        have : (fun i : Fin 0 ↦ xM (v i)) = v := funext fun i ↦ Fin.elim0 i
        rw [this, sub_self]
      | succ k ihk =>
        refine isUnipotent_conj (tenPowSuccEquiv K M k) (fun z ↦ ?_)
          (IsUnipotent.tensorMap hxM ihk)
        induction z using PiTensorProduct.induction_on with
        | smul_tprod c f =>
          simp only [map_smul, PiTensorProduct.map_tprod, tenPowSuccEquiv_tprod,
            TensorProduct.map_tmul]
        | add a b ha hb => simp [map_add, ha, hb]
    have hten := hasLayerParity_tensor p hp_odd hDM (tenPowDiff_pow_prime p hDM r) hM hcomm_r
      hxM hx_ten_unip h1 ih
    have hpar : (σ + 1) + ((r : ZMod 2) * σ + 1) + 1 = (((r + 1 : ℕ) : ZMod 2) * σ + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      calc σ + 1 + ((r : ZMod 2) * σ + 1) + 1
          = ((r : ZMod 2) + 1) * σ + 1 + (1 + 1) := by ring
        _ = ((r : ZMod 2) + 1) * σ + 1 := by rw [h2, add_zero]
    rw [hpar] at hten
    refine hasLayerParity_conj _ (commute_tensorDiff_tensorMap hM hcomm_r)
      (tenPowSuccEquiv K M r) (tenPowSuccEquiv_tenPowDiff DM r) (fun z ↦ ?_) hten
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      simp only [map_smul, PiTensorProduct.map_tprod, tenPowSuccEquiv_tprod, TensorProduct.map_tmul]
    | add a b ha hb => simp [map_add, ha, hb]

/-- For `r < p`, `HasLayerParity` passes from `M` to `⋀^r M` via the `r!`-retraction into
`TenPow K M r`. -/
lemma hasLayerParity_extMap_lt_prime [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} (hDM : DM ^ p = 0) (hM : Commute DM xM) (hxM : IsUnipotent xM)
    (σ : ZMod 2) (h1 : HasLayerParity p DM xM hM (σ + 1)) {r : ℕ} (hr : r < p) :
    HasLayerParity p (extMap r (1 + DM) - 1) (extMap r xM) (commute_extMap_diff hM r)
      ((r : ZMod 2) * σ + 1) := by
  have hfac : (r.factorial : K) ≠ 0 := natCast_factorial_ne_zero p hr
  let π : TenPow K M r →ₗ[K] (⋀[K]^r M) := (r.factorial : K)⁻¹ • tensorPowToExt K M r
  have hπι : π.comp (extToTensorPow K M r) = LinearMap.id := by
    rw [LinearMap.smul_comp, tensorPowToExt_comp_extToTensorPow, smul_smul, inv_mul_cancel₀ hfac,
      one_smul]
  have hcomm_ten : Commute (tenPowDiff DM r) (PiTensorProduct.map (fun _ : Fin r ↦ xM)) := by
    rw [Commute, SemiconjBy]; apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, tenPowDiff,
      LinearMap.sub_apply, Module.End.one_apply, map_sub, PiTensorProduct.map_tprod]
    congr 1; congr 1; funext i
    exact LinearMap.congr_fun (Commute.add_left (Commute.one_left xM) hM).eq (v i)
  have hten := hasLayerParity_tenPow p hp_odd hDM hM hxM σ h1 r
  intro c' hc1 hcp d hd hne
  refine hten c' hc1 hcp d hd ?_
  have hle := blockCount_bottomLayerMap_of_retract (commute_extMap_diff hM r) hcomm_ten
    (extToTensorPow K M r) π hπι
    (extToTensorPow_comm_diff DM r)
    (fun w ↦ by simp only [π, LinearMap.smul_apply, tensorPowToExt_comm_diff, map_smul])
    (fun v ↦ (LinearMap.congr_fun (extToTensorPow_naturality r xM) v).symm)
    (fun w ↦ by
      simp only [π, LinearMap.smul_apply, map_smul]
      exact congrArg ((r.factorial : K)⁻¹ • ·)
        (LinearMap.congr_fun (tensorPowToExt_naturality r xM) w).symm)
    c' d
  omega

/-- Standard commuting pair `(1 ⊗ shift K c, jordanBlock K w ⊗ 1)` on `J_w ⊠ J_c^P`. -/
lemma commute_tensor_jordanBlock (w c : ℕ) :
    Commute (LinearMap.lTensor (Fin w → K) (shift K c))
      (LinearMap.rTensor (Fin c → K) (jordanBlock K w)) := by
  rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a b; simp

/-- `(1 ⊗ shift K c) ^ p = 0` whenever `c ≤ p`. -/
lemma lTensor_shift_pow_prime (p w c : ℕ) (hcp : c ≤ p) :
    (LinearMap.lTensor (Fin w → K) (shift K c)) ^ p = 0 := by
  have hlpow : ∀ t, (LinearMap.lTensor (Fin w → K) (shift K c)) ^ t =
      LinearMap.lTensor (Fin w → K) (shift K c ^ t) := fun t ↦ by
    induction t with
    | zero => ext a b; simp
    | succ t iht => ext a b; simp [pow_succ, Module.End.mul_apply, iht]
  rw [hlpow, show p = c + (p - c) by omega, pow_add, shift_pow_self, zero_mul,
    LinearMap.lTensor_zero]

/-- Degree-1 `HasLayerParity` for `J_w ⊠ J_c^P` (`c ≤ p`) with slope `w + c`. -/
lemma hasLayerParity_tensor_jordanBlock_one (p : ℕ) [Fact p.Prime] [CharP K p]
    (w c : ℕ) (hcp : c ≤ p) :
    HasLayerParity p (LinearMap.lTensor (Fin w → K) (shift K c))
      (LinearMap.rTensor (Fin c → K) (jordanBlock K w))
      (commute_tensor_jordanBlock w c) (((w + c : ℕ) : ZMod 2) + 1) := by
  intro c' hc1 hc'p d hd hne
  by_cases hc_eq : c' = c
  · subst hc_eq
    let he := bottomLayerTensorShiftEquiv (K := K) (Fin w → K) hc1
    have hnat : ∀ v, he (jordanBlock K w v) =
        bottomLayerMap (LinearMap.lTensor (Fin w → K) (shift K c'))
          (LinearMap.rTensor (Fin c' → K) (jordanBlock K w))
          (commute_tensor_jordanBlock w c') c' (he v) := fun v ↦
      (bottomLayerTensorShiftEquiv_naturality (K := K) (Fin w → K) (Fin w → K)
        hc1 (jordanBlock K w) v).symm
    rw [← blockCount_conj' _ _ he hnat d] at hne
    by_cases hw0 : w = 0
    · subst hw0
      exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [blockCount_jordanBlock K (by omega : 0 < w) d] at hne
      have hdw : d = w := by by_contra h; simp [h] at hne
      subst hdw
      have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> rfl
      rw [Nat.cast_add]
      calc (d : ZMod 2) = (d : ZMod 2) + ((c' : ZMod 2) + (c' : ZMod 2)) + (1 + 1) := by
            rw [h2, h2, add_zero, add_zero]
        _ = (d : ZMod 2) + (c' : ZMod 2) + 1 + (c' : ZMod 2) + 1 := by ring
  · have hfin : finrank K (BottomLayer (LinearMap.lTensor (Fin w → K) (shift K c)) c') = 0 := by
      have hbl := finrank_bottomLayer_eq_blockCount (K := K)
        (u := 1 + LinearMap.lTensor (Fin w → K) (shift K c)) hc1
      rw [add_sub_cancel_left] at hbl
      rw [hbl]
      have h1D : (1 + LinearMap.lTensor (Fin w → K) (shift K c)) =
          TensorProduct.map (1 : Module.End K (Fin w → K)) (jordanBlock K c) := by
        apply TensorProduct.ext'; intro a b
        simp [jordanBlock, TensorProduct.tmul_add]
      rw [h1D]
      have hbc : blockCount (TensorProduct.map (1 : Module.End K (Fin w → K))
          (jordanBlock K c)) c' = w * blockCount (jordanBlock K c) c' := by
        let eW : (Fin w → K) ≃ₗ[K] (Fin w → Fin 1 → K) :=
          { toFun := fun v i _ ↦ v i
            invFun := fun f i ↦ f i 0
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ funext fun i ↦ funext fun j ↦ by
              rw [Subsingleton.elim j 0] }
        have heq1 := blockCount_tensor_conj eW (LinearEquiv.refl K (Fin c → K))
          (f := (1 : Module.End K (Fin w → K)))
          (f' := LinearMap.piMap fun _ : Fin w ↦ jordanBlock K 1)
          (g := jordanBlock K c) (g' := jordanBlock K c)
          (fun v ↦ by funext i j; simp [eW, jordanBlock, shift]) (fun _ ↦ rfl) c'
        rw [heq1, blockCount_tensor_piMap_left]
        simp [blockCount_tensor_jordanBlock_one_left]
      rw [hbc]
      by_cases hc0 : c = 0
      · subst hc0; rw [blockCount_of_subsingleton, mul_zero]
      · rw [blockCount_jordanBlock K (by omega : 0 < c) c',
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc_eq), mul_zero]
    have _ : Subsingleton (BottomLayer (LinearMap.lTensor (Fin w → K) (shift K c)) c') :=
      Module.finrank_zero_iff.mp hfin
    exact absurd (blockCount_of_subsingleton _ d) hne

/-- Helper: for any `d : ℕ` and any field `K`, the contragredient `((jordanBlock K d)⁻¹)*` is
conjugate to `jordanBlock K d`. -/
private lemma exists_dual_inv_jordanBlock_equiv (d : ℕ) :
    ∃ (uInv : Module.End K (Fin d → K)) (θ : Module.Dual K (Fin d → K) ≃ₗ[K] (Fin d → K)),
      uInv * jordanBlock K d = 1 ∧ jordanBlock K d * uInv = 1 ∧
      ∀ φ, θ (uInv.dualMap φ) = jordanBlock K d (θ φ) := by
  classical
  obtain ⟨ux, hux⟩ := isUnit_of_isUnipotent (isUnipotent_jordanBlock K d)
  let u : Module.End K (Fin d → K) := jordanBlock K d
  let uInv : Module.End K (Fin d → K) := (ux⁻¹ : (Module.End K (Fin d → K))ˣ)
  have hl : uInv * u = 1 := by simp [uInv, u, ← hux]
  have hr : u * uInv = 1 := by simp [uInv, u, ← hux]
  have hcomm_inv : Commute (-uInv) (u - 1) := by
    rw [Commute, SemiconjBy, neg_mul, mul_neg, mul_sub, sub_mul, hl, hr, mul_one, one_mul]
  have hsub_eq : uInv - 1 = (-uInv) * (u - 1) := by
    rw [neg_mul, mul_sub, hl, mul_one]; abel
  have hpow_eq : ∀ k : ℕ, (uInv - 1) ^ k = (-uInv) ^ k * (u - 1) ^ k := fun k ↦ by
    rw [hsub_eq, hcomm_inv.mul_pow]
  have hdual_pow : ∀ k : ℕ, (uInv.dualMap - 1) ^ k = ((uInv - 1) ^ k).dualMap := fun k ↦ by
    induction k with
    | zero =>
      apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v; simp
    | succ k ih =>
      rw [pow_succ', pow_succ, ih]
      apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
      simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
        LinearMap.dualMap_apply, map_sub]
  have hrank : ∀ k : ℕ, rankSeq uInv.dualMap k = rankSeq u k := fun k ↦ by
    rw [rankSeq, rankSeq, hdual_pow, LinearMap.finrank_range_dualMap_eq_finrank_range, hpow_eq]
    have hunit : IsUnit ((-uInv) ^ k) := by
      refine IsUnit.pow k ⟨⟨-uInv, -u, ?_, ?_⟩, rfl⟩
      · rw [neg_mul_neg]; exact hl
      · rw [neg_mul_neg]; exact hr
    rcases hunit with ⟨g, hg⟩
    let eG : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
      LinearEquiv.ofLinearMap (g : Module.End K (Fin d → K))
        ((g⁻¹ : (Module.End K (Fin d → K))ˣ) : Module.End K (Fin d → K))
        (by rw [← Module.End.mul_eq_comp]; exact g.mul_inv)
        (by rw [← Module.End.mul_eq_comp]; exact g.inv_mul)
    have hcomp : (-uInv) ^ k * (u - 1) ^ k = eG.toLinearMap.comp ((u - 1) ^ k) := by
      rw [← hg]; rfl
    rw [hcomp, LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq eG _
  have hbc : ∀ m : ℕ, blockCount uInv.dualMap m = blockCount u m := fun m ↦ by
    cases m with
    | zero => simp [blockCount]
    | succ m => simp only [blockCount, hrank]
  have hunip : IsUnipotent uInv.dualMap := by
    refine ⟨d, ?_⟩
    rw [hdual_pow, hpow_eq, show (u - 1) ^ d = 0 from by rw [jordanBlock_sub_one, shift_pow_self],
      mul_zero]
    apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v; simp
  by_cases hd0 : d = 0
  · subst hd0
    let θ : Module.Dual K (Fin 0 → K) ≃ₗ[K] (Fin 0 → K) :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        left_inv := fun φ ↦ Subsingleton.elim _ _
        right_inv := fun v ↦ Subsingleton.elim _ _ }
    exact ⟨uInv, θ, hl, hr, fun _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨k, a, e, ha_pos, he, hcard⟩ := exists_piMap_jordanBlock hunip
    have hcard_d : (Finset.univ.filter fun i : Fin k ↦ a i = d).card = 1 := by
      rw [← hcard d (by omega : 0 < d), hbc d, blockCount_jordanBlock K (by omega : 0 < d) d]
      simp
    have hcard_ne : ∀ m, m ≠ d → (Finset.univ.filter fun i : Fin k ↦ a i = m).card = 0 := by
      intro m hne
      by_cases hm0 : m = 0
      · subst hm0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact (ha_pos i).ne'
      · rw [← hcard m (by omega : 0 < m), hbc m, blockCount_jordanBlock K (by omega : 0 < d) m,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    have ha_eq : ∀ i : Fin k, a i = d := fun i ↦ by
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦ a j = a i).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have h0 := hcard_ne (a i) hne
      omega
    have hk_eq : k = 1 := by
      have hfilt : (Finset.univ.filter fun i : Fin k ↦ a i = d) = Finset.univ := by
        ext i; simp [ha_eq i]
      rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcard_d
      exact hcard_d
    subst hk_eq
    have ha0 : a 0 = d := ha_eq 0
    let eFin : (∀ i : Fin 1, Fin (a i) → K) ≃ₗ[K] (Fin d → K) :=
      { toFun := fun f ↦ f 0 ∘ finCongr ha0.symm
        invFun := fun v i ↦ v ∘ finCongr (ha_eq i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun f ↦ funext fun i ↦ by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; funext j; simp
        right_inv := fun v ↦ funext fun j ↦ by simp }
    refine ⟨uInv, e.trans eFin, hl, hr, fun φ ↦ ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he φ]
    funext j
    change jordanBlock K (a 0) (e φ 0) (finCongr ha0.symm j) =
      jordanBlock K d (fun t ↦ e φ 0 (finCongr ha0.symm t)) j
    generalize e φ 0 = w
    cases ha0
    rfl

/-- Helper: canonical natural isomorphism `(⋀^k M)* ≃ₗ[K] ⋀^k (M*)` over any field `K`. -/
private lemma exists_extDualEquiv [FiniteDimensional K M] (k : ℕ) :
    ∃ e : Module.Dual K (⋀[K]^k M) ≃ₗ[K] (⋀[K]^k (Module.Dual K M)),
      ∀ (f : Module.End K M) (α : Module.Dual K (⋀[K]^k M)),
        e ((extMap k f).dualMap α) = extMap k f.dualMap (e α) := by
  let eP : (⋀[K]^k (Module.Dual K M)) ≃ₗ[K] Module.Dual K (⋀[K]^k M) :=
    LinearEquiv.ofBijective (exteriorPower.pairingDual K M k)
      (exteriorPower.bijective_pairingDual K M k)
  have hP_nat : ∀ (f : Module.End K M) (x : ⋀[K]^k (Module.Dual K M)),
      exteriorPower.pairingDual K M k (extMap k f.dualMap x) =
        (extMap k f).dualMap (exteriorPower.pairingDual K M k x) := by
    intro f
    suffices h : (exteriorPower.pairingDual K M k).comp (extMap k f.dualMap) =
        (extMap k f).dualMap.comp (exteriorPower.pairingDual K M k) from
      LinearMap.congr_fun h
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro φ
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.dualMap_apply,
      extMap, exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
    rfl
  refine ⟨eP.symm, fun f α ↦ ?_⟩
  apply eP.injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  change exteriorPower.pairingDual K M k (extMap k f.dualMap (eP.symm α)) =
    (extMap k f).dualMap α
  rw [hP_nat f (eP.symm α)]
  exact congrArg (extMap k f).dualMap (eP.apply_symm_apply α)

/-- **`(1 + D, x)`-equivariant Hodge duality on `J_w ⊠ J_c^P`**: for every `r ≤ w * c`,
`⋀^r(J_w ⊠ J_c^P) ≃ₗ[K] ⋀^(w * c - r)(J_w ⊠ J_c^P)` intertwining BOTH `extMap · (1 + D)` and
`extMap · x`. -/
theorem extMap_tensor_jordanBlock_dual_equiv (w c r : ℕ) (hr : r ≤ w * c) :
    let M := (Fin w → K) ⊗[K] (Fin c → K)
    let D := LinearMap.lTensor (Fin w → K) (shift K c)
    let x := LinearMap.rTensor (Fin c → K) (jordanBlock K w)
    ∃ e : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^(w * c - r) M),
      (∀ z, e (extMap r (1 + D) z) = extMap (w * c - r) (1 + D) (e z)) ∧
      (∀ z, e (extMap r x z) = extMap (w * c - r) x (e z)) := by
  dsimp only
  let M := (Fin w → K) ⊗[K] (Fin c → K)
  let D : Module.End K M := LinearMap.lTensor (Fin w → K) (shift K c)
  let x : Module.End K M := LinearMap.rTensor (Fin c → K) (jordanBlock K w)
  have hfinM : finrank K M = w * c := by
    rw [Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun]
  have hrs : r + (w * c - r) = finrank K M := by rw [hfinM]; exact Nat.add_sub_of_le hr
  let vol := (Module.finBasis K M).exteriorPowerTopEquiv
  have hW : (exteriorPower.wedgePairing vol hrs).IsPerfPair := inferInstance
  let W := exteriorPower.wedgePairing vol hrs
  let eW : (⋀[K]^r M) ≃ₗ[K] Module.Dual K (⋀[K]^(w * c - r) M) :=
    LinearEquiv.ofBijective W hW.bijective_left
  have hW_inv : ∀ (u uInv : Module.End K M), IsUnipotent u → u * uInv = 1 →
      ∀ z, eW (extMap r u z) = (extMap (w * c - r) uInv).dualMap (eW z) := by
    intro u uInv hu hur z
    have hcomp : W.compl₁₂ (extMap r u) (extMap (w * c - r) u) = W := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro a
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro b
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply, W,
        exteriorPower.wedgePairing, LinearMap.compr₂_apply, exteriorPower.wedge_ιMulti,
        extMap, exteriorPower.map_apply_ιMulti]
      have happ : Fin.append (u ∘ a) (u ∘ b) = u ∘ Fin.append a b := by
        funext t; refine Fin.addCases ?_ ?_ t <;> intro j <;> simp
      rw [happ]
      have hmap : ∀ {n : ℕ} (h : r + (w * c - r) = n) (vol' : (⋀[K]^n M) ≃ₗ[K] K)
          (h1 : extMap n u = 1),
          (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
            (exteriorPower.ιMulti K (r + (w * c - r)) (u ∘ Fin.append a b)) =
          (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
            (exteriorPower.ιMulti K (r + (w * c - r)) (Fin.append a b)) := by
        intro n h vol' h1; subst h
        change vol' (exteriorPower.ιMulti K (r + (w * c - r)) (u ∘ Fin.append a b)) =
          vol' (exteriorPower.ιMulti K (r + (w * c - r)) (Fin.append a b))
        rw [← exteriorPower.map_apply_ιMulti, ← extMap, h1, Module.End.one_apply]
      exact hmap hrs vol (extMap_finrank_eq_one hu)
    apply LinearMap.ext; intro b
    change W (extMap r u z) b = W z (extMap (w * c - r) uInv b)
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun hcomp z) (extMap (w * c - r) uInv b)
    simp only [LinearMap.compl₁₂_apply] at h1
    have hmul : extMap (w * c - r) u (extMap (w * c - r) uInv b) = b := by
      have hlin : (extMap (w * c - r) u).comp (extMap (w * c - r) uInv) = 1 := by
        rw [extMap, extMap, ← exteriorPower.map_comp, ← Module.End.mul_eq_comp, hur,
          Module.End.one_eq_id, exteriorPower.map_id]; rfl
      exact LinearMap.congr_fun hlin b
    rw [hmul] at h1
    exact h1
  obtain ⟨uW_inv, θW, hW_l, hW_r, hθW⟩ := exists_dual_inv_jordanBlock_equiv (K := K) w
  obtain ⟨uC_inv, θC, hC_l, hC_r, hθC⟩ := exists_dual_inv_jordanBlock_equiv (K := K) c
  let eDist : (Module.Dual K (Fin w → K) ⊗[K] Module.Dual K (Fin c → K)) ≃ₗ[K] Module.Dual K M :=
    TensorProduct.dualDistribEquiv K (Fin w → K) (Fin c → K)
  let θM : Module.Dual K M ≃ₗ[K] M := eDist.symm.trans (TensorProduct.congr θW θC)
  have h1D_eq : (1 + D : Module.End K M) = TensorProduct.map 1 (jordanBlock K c) := by
    apply TensorProduct.ext'; intro a b
    change a ⊗ₜ[K] b + a ⊗ₜ[K] shift K c b = a ⊗ₜ[K] (b + shift K c b)
    rw [TensorProduct.tmul_add]
  have hx_eq : x = TensorProduct.map (jordanBlock K w) 1 := rfl
  let uD_inv : Module.End K M := TensorProduct.map 1 uC_inv
  let uX_inv : Module.End K M := TensorProduct.map uW_inv 1
  have hD_inv_r : (1 + D) * uD_inv = 1 := by
    rw [h1D_eq]; apply TensorProduct.ext'; intro a b
    simp only [Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply, uD_inv]
    congr 1; exact LinearMap.congr_fun hC_r b
  have hX_inv_r : x * uX_inv = 1 := by
    rw [hx_eq]; apply TensorProduct.ext'; intro a b
    simp only [Module.End.mul_apply, TensorProduct.map_tmul, Module.End.one_apply, uX_inv]
    congr 1; exact LinearMap.congr_fun hW_r a
  have hdist_map : ∀ (f : Module.End K (Fin w → K)) (g : Module.End K (Fin c → K)) z,
      (TensorProduct.map f g).dualMap (eDist z) =
        eDist (TensorProduct.map f.dualMap g.dualMap z) := by
    intro f g z
    induction z using TensorProduct.inductionOn with
    | tmul φ ψ =>
      apply TensorProduct.ext'; intro a b
      simp only [LinearMap.dualMap_apply, TensorProduct.map_tmul, eDist]
      rfl
    | add u v hu hv => simp [map_add, hu, hv]
  have hθM_map : ∀ (f : Module.End K (Fin w → K)) (g : Module.End K (Fin c → K))
      (f' : Module.End K (Fin w → K)) (g' : Module.End K (Fin c → K))
      (hf : ∀ φ, θW (f.dualMap φ) = f' (θW φ)) (hg : ∀ ψ, θC (g.dualMap ψ) = g' (θC ψ))
      (α : Module.Dual K M),
      θM ((TensorProduct.map f g).dualMap α) = TensorProduct.map f' g' (θM α) := by
    intro f g f' g' hf hg α
    set z := eDist.symm α
    have hα : α = eDist z := (eDist.apply_symm_apply α).symm
    rw [hα, hdist_map]
    simp only [θM, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    induction z using TensorProduct.inductionOn with
    | tmul φ ψ =>
      rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
        TensorProduct.map_tmul, hf, hg]
    | add u v hu hv => simp [map_add, hu, hv]
  have hθM_D : ∀ α, θM (uD_inv.dualMap α) = (1 + D) (θM α) := fun α ↦ by
    rw [h1D_eq]
    exact hθM_map 1 uC_inv 1 (jordanBlock K c)
      (fun φ ↦ congrArg θW (by apply LinearMap.ext; intro v; rfl)) hθC α
  have hθM_x : ∀ α, θM (uX_inv.dualMap α) = x (θM α) := fun α ↦ by
    rw [hx_eq]
    exact hθM_map uW_inv 1 (jordanBlock K w) 1
      hθW (fun ψ ↦ congrArg θC (by apply LinearMap.ext; intro v; rfl)) α
  obtain ⟨eDual, heDual⟩ := exists_extDualEquiv (K := K) (M := M) (w * c - r)
  let e : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^(w * c - r) M) :=
    eW.trans (eDual.trans (extMapLinearEquiv (w * c - r) θM))
  have h1D_unip : IsUnipotent (1 + D) := by
    rw [h1D_eq]
    exact IsUnipotent.tensorMap (isUnipotent_one (K := K)) (isUnipotent_jordanBlock K c)
  have hx_unip : IsUnipotent x :=
    IsUnipotent.tensorMap (isUnipotent_jordanBlock K w) (isUnipotent_one (K := K))
  have hext_θ : ∀ (f g : Module.End K M), (∀ α, θM (f.dualMap α) = g (θM α)) →
      ∀ v, extMapLinearEquiv (w * c - r) θM (extMap (w * c - r) f.dualMap v) =
        extMap (w * c - r) g (extMapLinearEquiv (w * c - r) θM v) := by
    intro f g hfg v
    have hlin : (exteriorPower.map (w * c - r) θM.toLinearMap).comp
        (exteriorPower.map (w * c - r) f.dualMap) =
        (exteriorPower.map (w * c - r) g).comp
          (exteriorPower.map (w * c - r) θM.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; exact hfg
    exact LinearMap.congr_fun hlin v
  refine ⟨e, fun z ↦ ?_, fun z ↦ ?_⟩
  · change extMapLinearEquiv (w * c - r) θM (eDual (eW (extMap r (1 + D) z))) =
      extMap (w * c - r) (1 + D) (extMapLinearEquiv (w * c - r) θM (eDual (eW z)))
    rw [hW_inv (1 + D) uD_inv h1D_unip hD_inv_r z, heDual uD_inv, hext_θ uD_inv (1 + D) hθM_D]
  · change extMapLinearEquiv (w * c - r) θM (eDual (eW (extMap r x z))) =
      extMap (w * c - r) x (extMapLinearEquiv (w * c - r) θM (eDual (eW z)))
    rw [hW_inv x uX_inv hx_unip hX_inv_r z, heDual uX_inv, hext_θ uX_inv x hθM_x]

/-- Exterior `HasLayerParity` for `J_w ⊠ J_c^P` at `r < p`. -/
lemma hasLayerParity_extMap_tensor_lt_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (w c r : ℕ) (hcp : c ≤ p) (hr : r < p) :
    HasLayerParity p
      (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap r (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w c) r)
      ((r : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) :=
  hasLayerParity_extMap_lt_prime p hp_odd (lTensor_shift_pow_prime p w c hcp)
    (commute_tensor_jordanBlock w c)
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock K w) (isUnipotent_one (K := K)))
    ((w + c : ℕ) : ZMod 2) (hasLayerParity_tensor_jordanBlock_one p w c hcp) hr

/-- Exterior `HasLayerParity` for `J_w ⊠ J_c^P` when `w * c < r` (vanishing exterior power). -/
lemma hasLayerParity_extMap_tensor_of_gt (p : ℕ) [Fact p.Prime] [CharP K p]
    (w c r : ℕ) (hgt : w * c < r) (ε : ZMod 2) :
    HasLayerParity p
      (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap r (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w c) r) ε := by
  have hfin : finrank K (⋀[K]^r ((Fin w → K) ⊗[K] (Fin c → K))) = 0 := by
    rw [exteriorPower.finrank_eq, Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun]
    exact Nat.choose_eq_zero_of_lt hgt
  have _ : Subsingleton (⋀[K]^r ((Fin w → K) ⊗[K] (Fin c → K))) :=
    Module.finrank_zero_iff.mp hfin
  exact hasLayerParity_of_subsingleton p _ _ _ ε

/-- Duality symmetry `r ↔ w * c - r` of `HasLayerParity` on `J_w ⊠ J_c^P`. -/
lemma hasLayerParity_extMap_tensor_dual (p : ℕ) [Fact p.Prime] [CharP K p]
    (w c r : ℕ) (hr : r ≤ w * c)
    (hdual : HasLayerParity p
      (extMap (w * c - r) (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap (w * c - r) (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w c) (w * c - r))
      (((w * c - r : ℕ) : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1)) :
    HasLayerParity p
      (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap r (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w c) r)
      ((r : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) := by
  obtain ⟨e, heD, hex⟩ := extMap_tensor_jordanBlock_dual_equiv (K := K) w c r hr
  have hpar : (((w * c - r : ℕ) : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) =
      ((r : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) := by
    have hwc : ((w * c : ℕ) : ZMod 2) * ((w + c : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_mul, Nat.cast_add]
      generalize (w : ZMod 2) = a; generalize (c : ZMod 2) = b
      fin_cases a <;> fin_cases b <;> decide
    have hsub : (((w * c - r : ℕ) : ZMod 2)) = ((w * c : ℕ) : ZMod 2) + (r : ZMod 2) := by
      rw [Nat.cast_sub hr]
      have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
      rw [sub_eq_add_neg, hneg]
    rw [hsub, add_mul, hwc, zero_add]
  rw [hpar] at hdual
  exact hasLayerParity_conj _ _ e
    (fun z ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, heD]) hex hdual

/-- Degree-`p` `HasLayerParity` on `J_w ⊠ J_c^P` whenever `w * c < 2 * p` and `c ≤ p`. -/
lemma hasLayerParity_extMap_tensor_prime_of_mul_lt (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) (w c : ℕ) (hcp : c ≤ p) (hmul : w * c < 2 * p) :
    HasLayerParity p
      (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap p (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w c) p)
      ((p : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) := by
  by_cases hlt : w * c < p
  · exact hasLayerParity_extMap_tensor_of_gt p w c p hlt _
  · exact hasLayerParity_extMap_tensor_dual p w c p (by omega)
      (hasLayerParity_extMap_tensor_lt_prime p hp_odd w c (w * c - p) hcp (by omega))

/-- Degree-`r` `HasLayerParity` on `J_w ⊠ J_1^P` from `HasParity` on `Λ^r(J_w)`. -/
lemma hasLayerParity_extMap_tensor_c_one (p : ℕ) [Fact p.Prime] [CharP K p]
    (w r : ℕ)
    (hJw : HasParity p (extMap r (jordanBlock K w))
      ((r : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1)) :
    HasLayerParity p
      (extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1)
      (extMap r (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w 1) r)
      ((r : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  have hsh0 : shift K 1 = 0 := by
    apply LinearMap.ext; intro v; funext i
    simp [shift]
  have hD0 : extMap r (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1 = 0 := by
    rw [hsh0, LinearMap.lTensor_zero, add_zero]
    have h1 : extMap r (1 : Module.End K ((Fin w → K) ⊗[K] (Fin 1 → K))) = 1 := by
      rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
    rw [h1, sub_self]
  let e1 : ((Fin w → K) ⊗[K] (Fin 1 → K)) ≃ₗ[K] (Fin w → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.funUnique (Fin 1) K K)).trans
      (TensorProduct.rid K (Fin w → K))
  have he1_x : ∀ z, e1 (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w) z) =
      jordanBlock K w (e1 z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [e1]
    | add u v hu hv => simp [map_add, hu, hv]
  let eExt := extMapLinearEquiv r e1
  have heExt_x : ∀ z, eExt (extMap r (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w)) z) =
      extMap r (jordanBlock K w) (eExt z) := fun z ↦ by
    have hlin : (exteriorPower.map r e1.toLinearMap).comp
        (exteriorPower.map r (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w))) =
        (exteriorPower.map r (jordanBlock K w)).comp (exteriorPower.map r e1.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; exact he1_x
    exact LinearMap.congr_fun hlin z
  refine hasLayerParity_conj _ (Commute.zero_left _) eExt
    (fun z ↦ by rw [hD0]; simp) heExt_x ?_
  intro c' hc1 hcp d hd hne
  by_cases hc1' : c' = 1
  · subst hc1'
    let D0 : Module.End K (⋀[K]^r (Fin w → K)) := 0
    let mkL : (⋀[K]^r (Fin w → K)) →ₗ[K] layerNum D0 1 :=
      LinearMap.codRestrict (layerNum D0 1) LinearMap.id fun v ↦ ⟨by simp [D0], ⟨v, by simp [D0]⟩⟩
    let eBL : (⋀[K]^r (Fin w → K)) ≃ₗ[K] BottomLayer D0 1 :=
      LinearEquiv.ofBijective ((layerDen D0 1).mkQ.comp mkL)
        ⟨fun a b hab ↦ by
            have h0 : mkL (a - b) ∈ layerDen D0 1 := by
              rw [← Submodule.Quotient.mk_eq_zero]
              change (layerDen D0 1).mkQ (mkL (a - b)) = 0
              rw [map_sub, map_sub]
              exact sub_eq_zero.mpr hab
            obtain ⟨u, hu⟩ := h0.2
            change (D0 ^ 1) u = a - b at hu
            simp only [D0, pow_one, LinearMap.zero_apply] at hu
            exact sub_eq_zero.mp hu.symm,
          fun z ↦ by
            rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
            exact ⟨v, rfl⟩⟩
    have heBL_x : ∀ v, eBL (extMap r (jordanBlock K w) v) =
        bottomLayerMap D0 (extMap r (jordanBlock K w)) (Commute.zero_left _) 1 (eBL v) :=
      fun _ ↦ rfl
    rw [← blockCount_conj' _ _ eBL heBL_x d] at hne
    have hres := hJw d hd hne
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [hres, Nat.cast_one, add_assoc, h2, add_zero]
  · have hfin : finrank K (BottomLayer (0 : Module.End K (⋀[K]^r (Fin w → K))) c') = 0 := by
      have hbl := finrank_bottomLayer_eq_blockCount (K := K)
        (u := (1 : Module.End K (⋀[K]^r (Fin w → K)))) hc1
      rw [sub_self] at hbl
      rw [hbl, blockCount_one]; simp [hc1']
    have _ : Subsingleton (BottomLayer (0 : Module.End K (⋀[K]^r (Fin w → K))) c') :=
      Module.finrank_zero_iff.mp hfin
    exact absurd (blockCount_of_subsingleton _ d) hne

/-- Degree-`p` `HasLayerParity` on `J_w ⊠ J_p^P` holds unconditionally for every `w : ℕ`. -/
lemma hasLayerParity_extMap_tensor_c_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (w : ℕ) :
    HasLayerParity p
      (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
      (extMap p (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w p) p)
      ((p : ZMod 2) * ((w + p : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  have hp_zmod : (p : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hp_odd
    rw [ht]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  intro c' hc1 hcp d hd hne
  rw [blockCount_bottomLayer_extMap_jordanBlock_prime p hp_odd w p
    (commute_tensor_jordanBlock w p) hc1 hcp d] at hne
  by_cases hc1' : c' = 1
  · subst hc1'
    simp only [dvd_refl, and_self, ↓reduceIte] at hne
    rw [Nat.div_self hp.pos, blockCount_extMap_one (jordanBlock K w) d] at hne
    by_cases hw0 : w = 0
    · subst hw0
      exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [blockCount_jordanBlock K (by omega : 0 < w) d] at hne
      have hdw : d = w := by by_contra h; simp [h] at hne
      subst hdw
      rw [Nat.cast_add, hp_zmod, Nat.cast_one]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      calc (d : ZMod 2) = (d : ZMod 2) + (1 + 1) + (1 + 1) := by rw [h2, add_zero, add_zero]
        _ = 1 * ((d : ZMod 2) + 1) + 1 + 1 + 1 := by ring
  · simp [hc1'] at hne

/-- Degree-`p` `HasLayerParity` on `J_w ⊠ J_{p - 1}^P` reduced via `bottomLayer_extMap_p_sub_one`
and `symP_mod_frob_jordanBlock_blockCount` to degree-`p` parity of `J_{p^N - w}`. -/
lemma hasLayerParity_extMap_tensor_c_p_sub_one (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {N w : ℕ} (hN : 1 ≤ N) (hw_lo : p ^ N / p < w) (hw_hi : w ≤ p ^ N)
    (hsub : HasParity p (extMap p (jordanBlock K (p ^ N - w)))
      ((p : ZMod 2) * (((p ^ N - w) + 1 : ℕ) : ZMod 2) + 1)) :
    HasLayerParity p
      (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1)
      (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w (p - 1)) p)
      ((p : ZMod 2) * ((w + (p - 1) : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hp_zmod : (p : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hp_odd; rw [ht]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hodd_pow : ∀ k, ((p ^ k : ℕ) : ZMod 2) = 1 := fun k ↦ by
    rw [Nat.cast_pow, hp_zmod, one_pow]
  obtain ⟨hvanish, e, he⟩ := bottomLayer_extMap_p_sub_one (K := K) p hp_odd w
    (commute_tensor_jordanBlock w (p - 1))
  intro c' hc1 hcp d hd hne
  by_cases htop : c' = p - 1
  · subst htop
    rw [blockCount_conj' _ _ e he d] at hne
    have hq_pos : 0 < p ^ N := pow_pos hp.pos N
    have hd1 : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      exact hd (hd0 ▸ dvd_zero p)
    have hpow_q : (symPModFrobAct (K := K) p w - 1) ^ (p ^ N) = 0 := by
      have huq : (jordanBlock K w) ^ (p ^ N) = 1 := jordanBlock_pow_prime_pow p hw_hi
      have hpoly : (polyDegAct K (jordanBlock K w) p - 1) ^ (p ^ N) = 0 := by
        rw [sub_one_pow_prime_pow p _ N, polyDegAct_pow, huq]
        apply LinearMap.ext; intro f; apply Subtype.ext
        change polyAct K (1 : Module.End K (Fin w → K)) f.1 - f.1 = 0
        rw [polyAct_one, sub_self]
      apply LinearMap.ext; intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨f, rfl⟩
      let Tq : Module.End K (SymPModFrob K w p) := symPModFrobAct (K := K) p w - 1
      let Tp : Module.End K (PolyDeg K w p) := polyDegAct K (jordanBlock K w) p - 1
      have hpow_mk : ∀ t (g : PolyDeg K w p),
          (Tq ^ t) (Submodule.Quotient.mk g) = Submodule.Quotient.mk ((Tp ^ t) g) := fun t ↦ by
        induction t with
        | zero => intro g; rfl
        | succ t iht =>
          intro g
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, iht]
          rfl
      change (Tq ^ (p ^ N)) (Submodule.Quotient.mk f) = 0
      rw [hpow_mk, show Tp ^ (p ^ N) = 0 from hpoly, LinearMap.zero_apply]; rfl
    have hd_lt : d < p ^ N := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact hd (dvd_pow_self p (by omega))
      · exact hne (blockCount_eq_zero_of_sub_one_pow_eq_zero hpow_q hgt)
    rw [symP_mod_frob_jordanBlock_blockCount p hp_odd hN hw_lo hw_hi hd1 hd_lt] at hne
    have hrhs : (p : ZMod 2) * ((w + (p - 1) : ℕ) : ZMod 2) + 1 + ((p - 1 : ℕ) : ZMod 2) + 1 =
        (w : ZMod 2) := by
      have hpm1 : ((p - 1 : ℕ) : ZMod 2) = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), hp_zmod, Nat.cast_one, sub_self]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [Nat.cast_add, hp_zmod, hpm1]
      calc 1 * ((w : ZMod 2) + 0) + 1 + 0 + 1 = (w : ZMod 2) + (1 + 1) := by ring
        _ = (w : ZMod 2) := by rw [h2, add_zero]
    rw [hrhs]
    by_cases hspec : d = p ^ N + p ^ N / p - w
    · rw [hspec]
      have hqp : p ^ N / p = p ^ (N - 1) := by
        have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
        conv_lhs => rw [hN1, pow_succ]
        exact Nat.mul_div_cancel _ hp.pos
      have hle_sub : w ≤ p ^ N + p ^ N / p := by omega
      rw [Nat.cast_sub hle_sub, Nat.cast_add, hqp, hodd_pow N, hodd_pow (N - 1)]
      have hneg : ∀ z : ZMod 2, 1 + 1 - z = z := fun z ↦ by fin_cases z <;> rfl
      exact hneg (w : ZMod 2)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hspec), add_zero] at hne
      have hqd_ndvd : ¬ p ∣ (p ^ N - d) := fun hdiv ↦ by
        have hpdvd_q : p ∣ p ^ N := dvd_pow_self p (by omega)
        have hsub_dvd : p ∣ p ^ N - (p ^ N - d) := Nat.dvd_sub hpdvd_q hdiv
        rw [Nat.sub_sub_self (le_of_lt hd_lt)] at hsub_dvd
        exact hd hsub_dvd
      have hqd_par := hsub (p ^ N - d) hqd_ndvd hne
      rw [Nat.cast_sub (le_of_lt hd_lt), Nat.cast_add, Nat.cast_sub hw_hi,
        hodd_pow N, hp_zmod, Nat.cast_one] at hqd_par
      have hsolve : ∀ a b : ZMod 2, 1 - a = 1 * (1 - b + 1) + 1 → a = b := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
      exact hsolve (d : ZMod 2) (w : ZMod 2) hqd_par
  · have hfin := hvanish c' hc1 (by omega)
    have _ : Subsingleton (BottomLayer
        (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1) c') :=
      Module.finrank_zero_iff.mp hfin
    exact absurd (blockCount_of_subsingleton _ d) hne

/-- Specialized `c = p - 1` degree-`p` `HasLayerParity` for `w ≤ p` (unconditional!). -/
lemma hasLayerParity_extMap_tensor_c_p_sub_one_le_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hwp : w ≤ p) :
    HasLayerParity p
      (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1)
      (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w (p - 1)) p)
      ((p : ZMod 2) * ((w + (p - 1) : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  by_cases hw1 : w ≤ 1
  · exact hasLayerParity_extMap_tensor_prime_of_mul_lt p hp_odd w (p - 1) (Nat.sub_le p 1)
      (by
        have h1 : w * (p - 1) ≤ 1 * (p - 1) := Nat.mul_le_mul_right _ hw1
        have := hp.two_le; omega)
  · refine hasLayerParity_extMap_tensor_c_p_sub_one p hp_odd (N := 1) le_rfl
      (by rw [pow_one, Nat.div_self hp.pos]; omega) (by simpa using hwp) ?_
    intro c _ hne
    have hlt : p ^ 1 - w < p := by rw [pow_one]; omega
    exact absurd (blockCount_extMap_of_finrank_lt (jordanBlock K (p ^ 1 - w))
      (by rw [finrank_fin_fun]; exact hlt) c) hne

/-- Helper: `HasLayerParity` on `⋀^n` transfers across a `(D, x)`-equivariant equivalence. -/
private lemma hasLayerParity_extMap_conj [FiniteDimensional K M] [FiniteDimensional K N]
    {p : ℕ} {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (e : M ≃ₗ[K] N)
    (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v))
    (n : ℕ) {ε : ZMod 2}
    (h : HasLayerParity p (extMap n (1 + DN) - 1) (extMap n xN) (commute_extMap_diff hN n) ε) :
    HasLayerParity p (extMap n (1 + DM) - 1) (extMap n xM) (commute_extMap_diff hM n) ε := by
  let eExt := extMapLinearEquiv n e
  refine hasLayerParity_conj (commute_extMap_diff hM n) (commute_extMap_diff hN n) eExt
    (fun z ↦ ?_) (fun z ↦ ?_) h
  · have hlin : (exteriorPower.map n e.toLinearMap).comp (exteriorPower.map n (1 + DM)) =
        (exteriorPower.map n (1 + DN)).comp (exteriorPower.map n e.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
        Module.End.one_apply, map_add, heD]
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    congr 1; exact LinearMap.congr_fun hlin z
  · have hlin : (exteriorPower.map n e.toLinearMap).comp (exteriorPower.map n xM) =
        (exteriorPower.map n xN).comp (exteriorPower.map n e.toLinearMap) := by
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; apply LinearMap.ext; exact hex
    exact LinearMap.congr_fun hlin z

/-- Helper: `HasParity` on `Λ^n u` follows from `HasLayerParity` on `Λ^n(M^split)` for
`D = u^(p^i) - 1` when `(u - 1)^(p * p^i) = 0`. -/
private lemma hasParity_extMap_of_pSplit_layerParity [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i n : ℕ} (hi : 1 ≤ i) {u : Module.End K M} (hu : (u - 1) ^ (p * p ^ i) = 0)
    (ε : ZMod 2)
    (hsplit : HasLayerParity p
      (extMap n (1 + pSplitDiff p (u ^ (p ^ i) - 1)) - 1)
      (extMap n (pSplitOp p (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i))))
      (commute_extMap_diff (commute_pSplitDiff_pSplitOp p _ _ _) n) ε) :
    HasParity p (extMap n u) ε := by
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hps_eq : p * p ^ i = p ^ (i + 1) := by rw [pow_succ']
  have hext_pow : (extMap n u - 1) ^ (p * p ^ i) = 0 := by
    have hu1 : u ^ (p ^ (i + 1)) = 1 := by
      have h := sub_one_pow_prime_pow p u (i + 1)
      rw [← hps_eq, hu, hps_eq] at h
      exact sub_eq_zero.mp h.symm
    rw [hps_eq, sub_one_pow_prime_pow p _ (i + 1), extMap_pow, hu1]
    have h1 : extMap n (1 : Module.End K M) = 1 := by
      rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
    rw [h1, sub_self]
  have hD_p : (u ^ (p ^ i) - 1) ^ p = 0 := by
    have h1 := sub_one_pow_prime_pow p u i
    rw [← h1, ← pow_mul, mul_comm (p ^ i) p]
    exact hu
  have hu_unit : IsUnit u := isUnit_of_isUnipotent ⟨p * p ^ i, hu⟩
  rw [layer_parity_criterion p hp2 hi hext_pow]
  intro c' hc1 hc'p d hd hne
  have hpow_eq : extMap n u ^ (p ^ i) - 1 = extMap n (1 + (u ^ (p ^ i) - 1)) - 1 := by
    rw [add_sub_cancel, extMap_pow]
  have hcongr : ∀ {D₁ D₂ : Module.End K (⋀[K]^n M)} (hD : D₁ = D₂)
      (h₁ : Commute D₁ (extMap n u)) (h₂ : Commute D₂ (extMap n u)),
      blockCount (bottomLayerMap D₁ (extMap n u) h₁ c') d =
        blockCount (bottomLayerMap D₂ (extMap n u) h₂ c') d := by
    rintro D₁ _ rfl _ _; rfl
  rw [hcongr hpow_eq _ (commute_extMap_diff (commute_pow_sub_one u (p ^ i)) n),
    blockCount_bottomLayerMap_extMap_pSplit p hD_p
      (commute_pow_sub_one u (p ^ i)) hu_unit n hc1 hc'p d] at hne
  exact hsplit c' hc1 hc'p d hd hne

/-- **Layer-Split Parity Bridge**: if `m = k * p^i + r` (`i ≥ 1`, `1 ≤ k ≤ p - 1`, `r ≤ p^i`)
and both split summands `J_{s - r} ⊠ J_k^P` and `J_r ⊠ J_{k + 1}^P` satisfy `HasLayerParity`
in all degrees `≤ n`, then `Λ^n(J_m)` satisfies `HasParity` with parity `n * (m - 1) + 1`. -/
theorem hasParity_extMap_jordanBlock_of_layerSplit (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {i k r n : ℕ} (hi : 1 ≤ i) (hk1 : 1 ≤ k) (hkp : k ≤ p - 1)
    (hrs : r ≤ p ^ i)
    (hLeft : ∀ a ≤ n, HasLayerParity p
      (extMap a (1 + LinearMap.lTensor (Fin (p ^ i - r) → K) (shift K k)) - 1)
      (extMap a (LinearMap.rTensor (Fin k → K) (jordanBlock K (p ^ i - r))))
      (commute_extMap_diff (commute_tensor_jordanBlock (p ^ i - r) k) a)
      ((a : ZMod 2) * (((p ^ i - r) + k : ℕ) : ZMod 2) + 1))
    (hRight : ∀ b ≤ n, HasLayerParity p
      (extMap b (1 + LinearMap.lTensor (Fin r → K) (shift K (k + 1))) - 1)
      (extMap b (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)))
      (commute_extMap_diff (commute_tensor_jordanBlock r (k + 1)) b)
      ((b : ZMod 2) * ((r + (k + 1) : ℕ) : ZMod 2) + 1)) :
    HasParity p (extMap n (jordanBlock K (k * p ^ i + r)))
      ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hp_zmod : (p : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hp_odd; rw [ht]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hs_pos : 0 < p ^ i := pow_pos hp.pos i
  have hs_zmod : ((p ^ i : ℕ) : ZMod 2) = 1 := by rw [Nat.cast_pow, hp_zmod, one_pow]
  have hm_pos : 1 ≤ k * p ^ i + r := by
    have : 1 * p ^ i ≤ k * p ^ i := Nat.mul_le_mul_right (p ^ i) hk1
    omega
  have hm_le : k * p ^ i + r ≤ p * p ^ i := by
    have : (k + 1) * p ^ i ≤ p * p ^ i := Nat.mul_le_mul_right (p ^ i) (by omega)
    rw [add_mul, one_mul] at this; omega
  have hu_pow : (jordanBlock K (k * p ^ i + r) - 1) ^ (p * p ^ i) = 0 := by
    rw [jordanBlock_sub_one, show p * p ^ i = (k * p ^ i + r) + (p * p ^ i - (k * p ^ i + r))
      by omega, pow_add, shift_pow_self, zero_mul]
  obtain ⟨eAll, heAll_D, heAll_x⟩ := pSplit_jordanBlock_equiv (K := K) p hk1 hkp hrs
  let σ : ZMod 2 := ((k * p ^ i + r - 1 : ℕ) : ZMod 2)
  have hσ_left : (((p ^ i - r) + k : ℕ) : ZMod 2) = σ := by
    dsimp only [σ]
    rw [Nat.cast_add, Nat.cast_sub hrs, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul,
      hs_zmod, mul_one, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
    simp only [sub_eq_add_neg, hneg]; ring
  have hσ_right : ((r + (k + 1) : ℕ) : ZMod 2) = σ := by
    dsimp only [σ]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_mul,
      hs_zmod, mul_one, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
    simp only [sub_eq_add_neg, hneg]; ring
  have hprod := hasLayerParity_extMap_prodMap p hp_odd
    (lTensor_shift_pow_prime p (p ^ i - r) k (by omega))
    (lTensor_shift_pow_prime p r (k + 1) (by omega))
    (commute_tensor_jordanBlock (p ^ i - r) k) (commute_tensor_jordanBlock r (k + 1))
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock K (p ^ i - r)) (isUnipotent_one (K := K)))
    (IsUnipotent.tensorMap (isUnipotent_jordanBlock K r) (isUnipotent_one (K := K)))
    σ n
    (fun a ha ↦ by rw [← hσ_left]; exact hLeft a ha)
    (fun b hb ↦ by rw [← hσ_right]; exact hRight b hb)
  have hcast_eq : ((n * (k * p ^ i + r - 1) + 1 : ℕ) : ZMod 2) = (n : ZMod 2) * σ + 1 := by
    dsimp only [σ]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [hcast_eq]
  exact hasParity_extMap_of_pSplit_layerParity p hp_odd hi hu_pow _
    (hasLayerParity_extMap_conj (commute_pSplitDiff_pSplitOp p _ _ _)
      (commute_prodMap (commute_tensor_jordanBlock (p ^ i - r) k)
        (commute_tensor_jordanBlock r (k + 1)))
      eAll heAll_D heAll_x n hprod)

end CommutingLayerParity

/-! ### 3. Unconditional `(B_core)` Families and Extended `solve_thm69` -/

section UnconditionalBCoreFamilies

variable {K : Type*} [Field K]

/-- Helper: every `d > p` lies in `(p^i, p^(i+1)]` for some `i ≥ 1`. -/
private lemma exists_prime_pow_lt_le_mul {p d : ℕ} (hp : 2 ≤ p) (hd : p < d) :
    ∃ i : ℕ, 1 ≤ i ∧ p ^ i < d ∧ d ≤ p * p ^ i := by
  have hex : ∃ n : ℕ, d ≤ p ^ n := ⟨d, le_of_lt (Nat.lt_pow_self (by omega : 1 < p))⟩
  let N := Nat.find hex
  have hN_le : d ≤ p ^ N := Nat.find_spec hex
  have hN_ge2 : 2 ≤ N := by
    by_contra hlt
    have hcases : N = 0 ∨ N = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0, pow_zero] at hN_le; omega
    · rw [h1, pow_one] at hN_le; omega
  refine ⟨N - 1, by omega, ?_, ?_⟩
  · have hlt : N - 1 < N := by omega
    exact not_le.mp (Nat.find_min hex hlt)
  · rwa [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]

/-- Helper: every `1 ≤ w ≤ p^i` lies in `(p^N / p, p^N]` for some `1 ≤ N ≤ i` (when `w > 1`). -/
private lemma exists_prime_pow_bracket {p i w : ℕ} (hp : 2 ≤ p) (hw : 1 < w) (hwi : w ≤ p ^ i) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ i ∧ p ^ N / p < w ∧ w ≤ p ^ N := by
  have hex : ∃ n : ℕ, w ≤ p ^ n := ⟨i, hwi⟩
  let N := Nat.find hex
  have hN_le : w ≤ p ^ N := Nat.find_spec hex
  have hN_le_i : N ≤ i := Nat.find_min' hex hwi
  have hN1 : 1 ≤ N := by
    by_contra h0
    have : N = 0 := by omega
    rw [this, pow_zero] at hN_le; omega
  have hlt : p ^ (N - 1) < w := not_le.mp (Nat.find_min hex (by omega : N - 1 < N))
  have hdiv : p ^ N / p = p ^ (N - 1) := by
    have hN' : N = (N - 1) + 1 := (Nat.sub_add_cancel hN1).symm
    conv_lhs => rw [hN', pow_succ]
    exact Nat.mul_div_cancel _ (by omega)
  exact ⟨N, hN1, hN_le_i, by rwa [hdiv], hN_le⟩

/-- Helper: for any odd prime `p` and `w ≤ p`, degree-`p` parity of `J_w` holds unconditionally. -/
private lemma hasParity_extMap_jordanBlock_prime_of_le (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hwp : w ≤ p) :
    HasParity p (extMap p (jordanBlock K w)) ((p : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  by_cases hlt : w < p
  · intro c _ hne
    exact absurd (blockCount_extMap_of_finrank_lt (jordanBlock K w)
      (by rw [finrank_fin_fun]; exact hlt) c) hne
  · have hw_eq : w = p := by omega
    rw [hw_eq]
    intro c _ hne
    have hfin : finrank K (Fin p → K) = p := finrank_fin_fun K
    have hbc := blockCount_extMap_finrank (isUnipotent_jordanBlock K p) c
    rw [hfin] at hbc
    rw [hbc] at hne
    have hc1 : c = 1 := by by_contra h; simp [h] at hne
    subst hc1
    have hp_zmod : (p : ZMod 2) = 1 := by
      obtain ⟨t, ht⟩ := hp_odd; rw [ht]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    rw [Nat.cast_add, hp_zmod, Nat.cast_one]
    decide

/-- **Unconditional Degree-3 `(B_core)` for ALL `d : ℕ` in Characteristic `3`**:
for every field `K` of characteristic `3` and every `d : ℕ`, every non-3-divisible Jordan block
of `Λ^3(J_d)` has size parity `3 * (d + 1) + 1` mod 2 (equivalently `d` mod 2). -/
theorem bCore_deg3_all_d [CharP K 3] :
    ∀ d : ℕ, HasParity 3 (extMap 3 (jordanBlock K d))
      ((3 : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hle3 : d ≤ 3
    · exact hasParity_extMap_jordanBlock_prime_of_le 3 hodd3 hle3
    · obtain ⟨i, hi1, hs_lt, hd_le⟩ :=
        exists_prime_pow_lt_le_mul (p := 3) (d := d) (by omega) (by omega)
      set s := 3 ^ i
      have hs_pos : 0 < s := pow_pos (by decide : 0 < 3) i
      let k := (d - 1) / s
      let r := d - k * s
      have hk1 : 1 ≤ k := Nat.div_pos (by omega) hs_pos
      have hk2 : k ≤ 2 := by
        have hlt : d - 1 < 3 * s := by omega
        have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
        omega
      have hr1 : 1 ≤ r := by
        have hmul : k * s ≤ d - 1 := by
          rw [mul_comm]; exact Nat.mul_div_le (d - 1) s
        omega
      have hrs : r ≤ s := by
        have hlt : d - 1 < k * s + s := by
          have := Nat.lt_div_mul_add hs_pos (a := d - 1)
          simpa [k] using this
        omega
      have hd_eq : k * s + r = d := by
        have hmul : k * s ≤ d := by
          have : k * s ≤ d - 1 := by rw [mul_comm]; exact Nat.mul_div_le (d - 1) s
          omega
        omega
      have hlayer_p_sub_one : ∀ w, w ≤ s →
          HasLayerParity 3
            (extMap 3 (1 + LinearMap.lTensor (Fin w → K) (shift K (3 - 1))) - 1)
            (extMap 3 (LinearMap.rTensor (Fin (3 - 1) → K) (jordanBlock K w)))
            (commute_extMap_diff (commute_tensor_jordanBlock w (3 - 1)) 3)
            ((3 : ZMod 2) * ((w + (3 - 1) : ℕ) : ZMod 2) + 1) := fun w hws ↦ by
        by_cases hw1 : w ≤ 1
        · exact hasLayerParity_extMap_tensor_c_p_sub_one_le_prime 3 hodd3 (by omega)
        · obtain ⟨N, hN1, hNi, hlo, hhi⟩ := exists_prime_pow_bracket (p := 3) (by omega)
            (by omega) hws
          have hq_le : 3 ^ N ≤ s := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hNi
          have hsub_lt : 3 ^ N - w < d := by omega
          exact hasLayerParity_extMap_tensor_c_p_sub_one 3 hodd3 hN1 hlo hhi (ih _ hsub_lt)
      have hres := hasParity_extMap_jordanBlock_of_layerSplit (K := K) 3 hodd3 (n := 3)
        hi1 hk1 hk2 hrs
        (fun a ha ↦ by
          by_cases ha3 : a < 3
          · exact hasLayerParity_extMap_tensor_lt_prime 3 hodd3 (s - r) k a (by omega) ha3
          · have ha_eq : a = 3 := by omega
            subst ha_eq
            have hk_cases : k = 1 ∨ k = 2 := by omega
            rcases hk_cases with hk' | hk'
            · rw [hk']
              exact hasLayerParity_extMap_tensor_c_one 3 (s - r) 3 (ih (s - r) (by omega))
            · rw [hk']
              exact hlayer_p_sub_one (s - r) (Nat.sub_le s r))
        (fun b hb ↦ by
          by_cases hb3 : b < 3
          · exact hasLayerParity_extMap_tensor_lt_prime 3 hodd3 r (k + 1) b (by omega) hb3
          · have hb_eq : b = 3 := by omega
            subst hb_eq
            have hk_cases : k = 1 ∨ k = 2 := by omega
            rcases hk_cases with hk' | hk'
            · rw [hk']
              exact hlayer_p_sub_one r hrs
            · rw [hk']
              exact hasLayerParity_extMap_tensor_c_prime 3 hodd3 r)
      rw [hd_eq] at hres
      have hpar : ((3 * (d - 1) + 1 : ℕ) : ZMod 2) = (3 : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_add,
          Nat.cast_one]
        have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
        rw [hneg]; push_cast; rfl
      rwa [hpar] at hres

/-- Helper: for any odd prime `p` and even `d < 2 * p^2`, degree-`p` `(B_core)` implies full
`P(d)` for all degrees `r : ℕ`. -/
theorem hasParity_extMap_jordanBlock_of_degP_lt_two_sq (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {d : ℕ} (hd_even : Even d) (hd_lt : d < 2 * p ^ 2)
    (hb : HasParity p (extMap p (jordanBlock K d))
      ((p : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1)) (r : ℕ) :
    HasParity p (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  by_cases hd0 : d = 0
  · subst hd0
    cases r with
    | zero =>
      intro c _ hne; rw [blockCount_extMap_zero] at hne
      have : c = 1 := by by_contra h; simp [h] at hne
      rw [this]
    | succ r =>
      exact hasParity_of_inIp (fun c _ ↦ blockCount_extMap_of_finrank_lt _ (by simp) c) _
  · by_cases hr : r ≤ d
    · refine hasParity_extMap_of_bCore p hp_odd (tensorParityLaw_unconditional p hp_odd)
        (isUnipotent_jordanBlock K d) (by rw [finrank_fin_fun]; exact hd_even)
        (fun a ha _ ↦ by
          have h64 := solve_prop64 (K := K) p hp_odd (by omega : 1 ≤ d) ha
          have hpar : ((a * (d - 1) + 1 : ℕ) : ZMod 2) = ((a + 1 : ℕ) : ZMod 2) := by
            obtain ⟨t, ht⟩ := hd_even
            rw [show d - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul,
              Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]
            push_cast; ring
          rwa [hpar] at h64)
        (fun j hj hle ↦ by
          rw [finrank_fin_fun] at hle
          have hj1 : j = 1 := by
            by_contra hne
            have hj2 : 2 ≤ j := by omega
            have hpow : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
            omega
          subst hj1; rw [pow_one]
          have h0 : (p : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1 = 0 := by
            obtain ⟨t, ht⟩ := hd_even
            obtain ⟨s, hs⟩ := hp_odd
            rw [ht, hs]; push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            have htt : (t : ZMod 2) + (t : ZMod 2) = 0 := by
              generalize (t : ZMod 2) = x; fin_cases x <;> rfl
            have h11 : (1 + 1 : ZMod 2) = 0 := rfl
            simp [h2, htt, h11]
          rwa [h0] at hb)
        r (by rwa [finrank_fin_fun])
    · exact hasParity_of_inIp (fun c _ ↦
        blockCount_extMap_of_finrank_lt (jordanBlock K d) (by rw [finrank_fin_fun]; omega) c) _

/-- **Unconditional Full `P(d)` for ALL even `d < 18` in Characteristic `3`**
(settling `d = 14, 16`, and all `3^k * e` for even `e < 18` via `theorem6_mul_prime_pow`). -/
theorem hasParity_extMap_jordanBlock_char3_lt_18 [CharP K 3]
    {d : ℕ} (hd_even : Even d) (hd_lt : d < 18) (r : ℕ) :
    HasParity 3 (extMap r (jordanBlock K d)) ((r + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact hasParity_extMap_jordanBlock_of_degP_lt_two_sq 3 ⟨1, rfl⟩ hd_even (by omega)
    (bCore_deg3_all_d d) r

/-- Settled degree-`p` commuting pair predicate `IsSettledDegPPair p w c`:
every pair `(w, c)` with `c ≤ p` satisfying this predicate unconditionally obeys degree-`p`
`HasLayerParity` on `Λ^p(J_w ⊠ J_c^P)`. -/
def IsSettledDegPPair (p w c : ℕ) : Prop :=
  w * c < 2 * p ∨ c = 0 ∨ (c = 1 ∧ w ≤ p) ∨ c = p ∨ (c = p - 1 ∧ w ≤ p)

/-- Helper: `IsSettledDegPPair p w c` implies degree-`p` `HasLayerParity` on `J_w ⊠ J_c^P`. -/
lemma hasLayerParity_extMap_tensor_of_settled (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {w c : ℕ} (hcp : c ≤ p) (hset : IsSettledDegPPair p w c) :
    HasLayerParity p
      (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap p (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w c) p)
      ((p : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) := by
  rcases hset with hmul | hc0 | ⟨hc1, hwp⟩ | hcp' | ⟨hcm1, hwp⟩
  · exact hasLayerParity_extMap_tensor_prime_of_mul_lt p hp_odd w c hcp hmul
  · rw [hc0]
    exact hasLayerParity_extMap_tensor_of_gt p w 0 p
      (by simp [(Fact.out : p.Prime).pos]) _
  · rw [hc1]
    exact hasLayerParity_extMap_tensor_c_one p w p
      (hasParity_extMap_jordanBlock_prime_of_le p hp_odd hwp)
  · rw [hcp']
    exact hasLayerParity_extMap_tensor_c_prime p hp_odd w
  · rw [hcm1]
    exact hasLayerParity_extMap_tensor_c_p_sub_one_le_prime p hp_odd hwp

/-- **Unconditional Degree-`p` `(B_core)` for Settled Level-2 Splits `d = k * p + r`**:
for any odd prime `p`, `1 ≤ k ≤ p - 1`, `r ≤ p`, if both `(p - r, k)` and `(r, k + 1)` satisfy
`IsSettledDegPPair`, then `Λ^p(J_{k * p + r})` has parity `p * (k * p + r + 1) + 1`. -/
theorem bCore_degP_of_split (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k r : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrp : r ≤ p)
    (hL : IsSettledDegPPair p (p - r) k) (hR : IsSettledDegPPair p r (k + 1)) :
    HasParity p (extMap p (jordanBlock K (k * p + r)))
      ((p : ZMod 2) * ((k * p + r + 1 : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  have h1 := hasParity_extMap_jordanBlock_of_layerSplit (K := K) p hp_odd (i := 1) (n := p) le_rfl
    hk1 hkp (by simpa using hrp)
    (fun a ha ↦ by
      by_cases hap : a < p
      · exact hasLayerParity_extMap_tensor_lt_prime p hp_odd (p ^ 1 - r) k a (by omega) hap
      · have ha_eq : a = p := by omega
        rw [ha_eq]
        have hL' : IsSettledDegPPair p (p ^ 1 - r) k := by simpa [pow_one] using hL
        exact hasLayerParity_extMap_tensor_of_settled (K := K) p hp_odd
          (by omega : k ≤ p) hL')
    (fun b hb ↦ by
      by_cases hbp : b < p
      · exact hasLayerParity_extMap_tensor_lt_prime p hp_odd r (k + 1) b (by omega) hbp
      · have hb_eq : b = p := by omega
        rw [hb_eq]
        exact hasLayerParity_extMap_tensor_of_settled (K := K) p hp_odd
          (by omega : k + 1 ≤ p) hR)
  rw [pow_one] at h1
  have hm_pos : 1 ≤ k * p + r := by
    have : 1 * p ≤ k * p := Nat.mul_le_mul_right p hk1
    have := hp.pos; omega
  have hpar : ((p * (k * p + r - 1) + 1 : ℕ) : ZMod 2) =
      (p : ZMod 2) * ((k * p + r + 1 : ℕ) : ZMod 2) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
    rw [hneg]; push_cast; rfl
  rwa [hpar] at h1

/-- **Unconditional Degree-`p` `(B_core)` for ALL `d = p^2 - w` (`w ≤ p`)**:
holds for every odd prime `p` and every `w ≤ p` (both even and odd `d`). -/
theorem bCore_degP_sq_sub (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {w : ℕ} (hwp : w ≤ p) :
    HasParity p (extMap p (jordanBlock K (p ^ 2 - w)))
      ((p : ZMod 2) * ((p ^ 2 - w + 1 : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hd_eq : (p - 1) * p + (p - w) = p ^ 2 - w := by
    have h1 : (p - 1) * p + p = p ^ 2 := by
      rw [sq, ← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
  rw [← hd_eq]
  refine bCore_degP_of_split p hp_odd (k := p - 1) (r := p - w) (by omega) le_rfl
    (Nat.sub_le p w) ?_ ?_
  · right; right; right; right
    exact ⟨rfl, by omega⟩
  · right; right; right; left
    omega

/-- **Unconditional Degree-`p` `(B_core)` for ALL `d = p^2 + w` (`w < p`)**:
holds for every odd prime `p` and every `w < p` (both even and odd `d`). -/
theorem bCore_degP_sq_add (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {w : ℕ} (hwp : w < p) :
    HasParity p (extMap p (jordanBlock K (p ^ 2 + w)))
      ((p : ZMod 2) * ((p ^ 2 + w + 1 : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hwp2 : w ≤ p ^ 2 := le_trans (le_of_lt hwp) (by nlinarith)
  have h1 := hasParity_extMap_jordanBlock_of_layerSplit (K := K) p hp_odd (i := 2) (k := 1)
    (r := w) (n := p) (by omega) le_rfl (by omega) hwp2
    (fun a ha ↦ by
      by_cases hap : a < p
      · exact hasLayerParity_extMap_tensor_lt_prime p hp_odd (p ^ 2 - w) 1 a (by omega) hap
      · have ha_eq : a = p := by omega
        rw [ha_eq]
        exact hasLayerParity_extMap_tensor_c_one p (p ^ 2 - w) p
          (bCore_degP_sq_sub p hp_odd (le_of_lt hwp)))
    (fun b hb ↦ by
      by_cases hbp : b < p
      · exact hasLayerParity_extMap_tensor_lt_prime p hp_odd w 2 b (by omega) hbp
      · have hb_eq : b = p := by omega
        rw [hb_eq]
        exact hasLayerParity_extMap_tensor_prime_of_mul_lt p hp_odd w 2 (by omega) (by omega))
  rw [one_mul] at h1
  have hm_pos : 1 ≤ p ^ 2 + w := by have := pow_pos hp.pos 2; omega
  have hpar : ((p * (p ^ 2 + w - 1) + 1 : ℕ) : ZMod 2) =
      (p : ZMod 2) * ((p ^ 2 + w + 1 : ℕ) : ZMod 2) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm_pos, Nat.cast_add, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
    rw [hneg]
    push_cast; rfl
  rwa [hpar] at h1

/-- **Unconditional Full `P(d)` for Settled Level-2 Splits `d = k * p + r`** (even `d`). -/
theorem hasParity_extMap_jordanBlock_level2_settled (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {k r : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrp : r ≤ p)
    (heven : Even (k * p + r))
    (hL : IsSettledDegPPair p (p - r) k) (hR : IsSettledDegPPair p r (k + 1)) (n : ℕ) :
    HasParity p (extMap n (jordanBlock K (k * p + r))) ((n + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hlt : k * p + r < 2 * p ^ 2 := by
    have h1 : k * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hkp
    have h2 : (p - 1) * p + p = p ^ 2 := by
      rw [sq, ← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have h3 : 0 < p ^ 2 := pow_pos hp.pos 2
    omega
  exact hasParity_extMap_jordanBlock_of_degP_lt_two_sq p hp_odd heven hlt
    (bCore_degP_of_split p hp_odd hk1 hkp hrp hL hR) n

/-- **Unconditional Full `P(p^2 - w)`** for every odd prime `p` and every `w ≤ p` with
`p^2 - w` even. -/
theorem hasParity_extMap_jordanBlock_sq_sub (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hwp : w ≤ p) (heven : Even (p ^ 2 - w)) (n : ℕ) :
    HasParity p (extMap n (jordanBlock K (p ^ 2 - w))) ((n + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hlt : p ^ 2 - w < 2 * p ^ 2 := by have := pow_pos hp.pos 2; omega
  exact hasParity_extMap_jordanBlock_of_degP_lt_two_sq p hp_odd heven hlt
    (bCore_degP_sq_sub p hp_odd hwp) n

/-- **Unconditional Full `P(p^2 + w)`** for every odd prime `p` and every `w < p` with
`p^2 + w` even. -/
theorem hasParity_extMap_jordanBlock_sq_add (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hwp : w < p) (heven : Even (p ^ 2 + w)) (n : ℕ) :
    HasParity p (extMap n (jordanBlock K (p ^ 2 + w))) ((n + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hlt : p ^ 2 + w < 2 * p ^ 2 := by
    have : p ≤ p ^ 2 := by nlinarith [hp.two_le]
    omega
  exact hasParity_extMap_jordanBlock_of_degP_lt_two_sq p hp_odd heven hlt
    (bCore_degP_sq_add p hp_odd hwp) n

/-- **Unconditional Full `P(24)` in Characteristic `7`** (resolving the archive's first open
Level-2 block `d = 24 = 3 * 7 + 3` at `p = 7`). -/
theorem hasParity_extMap_jordanBlock_char7_24 [CharP K 7] (n : ℕ) :
    HasParity 7 (extMap n (jordanBlock K 24)) ((n + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact hasParity_extMap_jordanBlock_level2_settled (K := K) 7 ⟨3, rfl⟩ (k := 3) (r := 3)
    (by omega) (by omega) (by omega) ⟨12, rfl⟩ (Or.inl (by decide)) (Or.inl (by decide)) n

/-- Unified predicate for all unconditionally settled even Jordan block sizes `e` in
characteristic `p`. -/
def IsSettledEvenBlock (p e : ℕ) : Prop :=
  e < 2 * p ∨
  (∃ j, e = p ^ j - 1) ∨
  (∃ j, e = p ^ j + 1) ∨
  (p = 3 ∧ e < 18) ∨
  (∃ w, w ≤ p ∧ e = p ^ 2 - w) ∨
  (∃ w, w < p ∧ e = p ^ 2 + w) ∨
  (∃ k r, 1 ≤ k ∧ k ≤ p - 1 ∧ r ≤ p ∧ e = k * p + r ∧
    IsSettledDegPPair p (p - r) k ∧ IsSettledDegPPair p r (k + 1))

/-- **Extended Unconditional Multi-Block `solve_thm69`**: for any odd prime `p`, field `K` of
characteristic `p`, and very even Lagrangian `L = ⨁_{i : Fin k} J_{d_i}` (`2 ≤ ∑ d_i`) where
every block has the form `d_i = p^{k_i} * e_i` with `e_i` even and `IsSettledEvenBlock p e_i`,
all four conclusions of `solve_thm69` hold unconditionally:
full parity `(B)`, `n_1(Λ^odd L) = 0`, `2 ≤ n_1(Λ^ev L)`, and `S⁺ ≇ S⁻`. -/
theorem solve_thm69_extended (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ) (hdim2 : 2 ≤ ∑ i : Fin k, d i)
    (hform : ∀ i, ∃ (ki ei : ℕ), Even ei ∧ d i = p ^ ki * ei ∧ IsSettledEvenBlock p ei) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i ↦ jordanBlock K (d i)
    (∀ r, HasParity p (extMap r u) ((r + 1 : ℕ) : ZMod 2)) ∧
    n1 (extOdd u) = 0 ∧
    2 ≤ n1 (extEven u) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) := by
  have hd_even : ∀ i, Even (d i) := fun i ↦ by
    obtain ⟨ki, ei, hei, hdi, _⟩ := hform i
    rw [hdi]; exact hei.mul_left _
  refine solve_thm69 p hp_odd d hd_even hdim2 fun i j hj _ ↦ ?_
  obtain ⟨ki, ei, hei, hdi, hcase⟩ := hform i
  have hPar_ei : ∀ b, HasParity p (extMap b (jordanBlock K ei)) ((b + 1 : ℕ) : ZMod 2) := by
    intro b
    rcases hcase with hlt | ⟨j₀, rfl⟩ | ⟨j₀, rfl⟩ | ⟨rfl, hlt18⟩ |
      ⟨w, hwp, rfl⟩ | ⟨w, hwp, rfl⟩ | ⟨k₀, r₀, hk1, hkp, hrp, rfl, hL, hR⟩
    · exact hasParity_extMap_jordanBlock_lt_two_mul p hp_odd hei hlt b
    · exact theorem1_sub_one p hp_odd j₀ b
    · exact theorem1_add_one p hp_odd j₀ b
    · exact hasParity_extMap_jordanBlock_char3_lt_18 hei hlt18 b
    · exact hasParity_extMap_jordanBlock_sq_sub p hp_odd hwp hei b
    · exact hasParity_extMap_jordanBlock_sq_add p hp_odd hwp hei b
    · exact hasParity_extMap_jordanBlock_level2_settled p hp_odd hk1 hkp hrp hei hL hR b
  by_cases hei0 : ei = 0
  · rw [hdi, hei0, mul_zero]
    have hpj_pos : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    exact hasParity_of_inIp (fun c _ ↦
      blockCount_extMap_of_finrank_lt (jordanBlock K 0) (by simp; omega) c) _
  · have hP_ei : ∀ b, HasParity p (extMap b (jordanBlock K ei))
        ((b * (ei - 1) + 1 : ℕ) : ZMod 2) := fun b ↦ by
      have h1 := hPar_ei b
      have hpar : ((b * (ei - 1) + 1 : ℕ) : ZMod 2) = ((b + 1 : ℕ) : ZMod 2) := by
        obtain ⟨t, ht⟩ := hei
        rw [show ei - 1 = 2 * (t - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
          Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]
        push_cast; ring
      rwa [hpar]
    have hres := theorem6_mul_prime_pow p hp_odd (by omega : 1 ≤ ei) ki hP_ei (p ^ j)
    rw [← hdi] at hres
    have hpar0 : ((p ^ j * (d i - 1) + 1 : ℕ) : ZMod 2) = 0 := by
      have hdi_pos : 1 ≤ d i := by
        rw [hdi]; exact Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos ki) (by omega)
      obtain ⟨t, ht⟩ := hd_even i
      obtain ⟨s, hs⟩ := hp_odd.pow (n := j)
      rw [show d i - 1 = 2 * (t - 1) + 1 by omega, hs,
        show (2 * s + 1) * (2 * (t - 1) + 1) + 1 =
          2 * (2 * s * (t - 1) + s + (t - 1) + 1) by ring, Nat.cast_mul,
        show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    rwa [hpar0] at hres

end UnconditionalBCoreFamilies

end OddPJordan
