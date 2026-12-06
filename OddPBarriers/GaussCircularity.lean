module

public import JordanCore.Defs
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.LinearAlgebra.Matrix.ToLin
import JordanCore.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Gauss-Congruence Circularity Barrier and Frobenius-Twist Triviality

Formalizes **Gauss-congruence circularity** (`results/half-spin-oddp-gauss-reduction.md` §2–3:
`gauss_step1_even_nNeg`, `gauss_prop31_a/b/c/d`, `gauss_prop31_d_of_orbit`,
`gauss_cor32_circularity`) and **Frobenius-twist triviality** (`COD-340`:
`frobTwist_jordanBlock_matrix`, `blockCount_frobTwist_jordanBlock`,
`blockCount_frobTwist_piMap_jordanBlock`).
-/

namespace OddPBarriers

open Module JordanCore

section PrivateHelpers

private lemma multiset_split_pm_one {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (q : ℕ) (Z : Multiset K) (hZ : ∀ z ∈ Z, z ^ (2 * q) = 1) :
    Z = Z.filter (fun z ↦ z ^ q = 1) + Z.filter (fun z ↦ z ^ q = -1) := by
  have h := Multiset.filter_add_not (p := fun z : K ↦ z ^ q = 1) Z
  have hneg : Z.filter (fun z ↦ ¬ z ^ q = 1) = Z.filter (fun z ↦ z ^ q = -1) := by
    refine Multiset.filter_congr fun z hz ↦ ?_
    have hsq : (z ^ q) ^ 2 = 1 := by rw [← pow_mul, mul_comm q 2]; exact hZ z hz
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact ⟨fun hne ↦ absurd h1 hne, fun h1' ↦
        absurd (by linear_combination h1.symm.trans h1' : (2 : K) = 0) two_ne_zero⟩
    · exact ⟨fun _ ↦ hm1, fun _ h1 ↦
        two_ne_zero (α := K) (by linear_combination h1.symm.trans hm1)⟩
  rw [← hneg]; exact h.symm

private lemma multiset_sum_const_of_eq {K : Type*} [Field K] (S : Multiset K) (f : K → K) (c : K)
    (h : ∀ z ∈ S, f z = c) : (S.map f).sum = (S.card : K) * c := by
  rw [Multiset.map_congr rfl (g := fun _ ↦ c) h, Multiset.map_const', Multiset.sum_replicate,
    nsmul_eq_mul]

private lemma card_ker_unitsMap_two_mul_prime_pow {p N a : ℕ} [Fact p.Prime]
    (ha : 1 ≤ a) (haN : a ≤ N) :
    let hm : 2 * p ^ a ∣ 2 * p ^ N := Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p haN)
    let π : (ZMod (2 * p ^ N))ˣ →* (ZMod (2 * p ^ a))ˣ :=
      Units.map (ZMod.castHom hm (ZMod (2 * p ^ a))).toMonoidHom
    Nat.card (MonoidHom.ker π) = p ^ (N - a) := by
  intro hm π
  have hp : p.Prime := Fact.out
  have h2pa_gt1 : 1 < 2 * p ^ a := by have := hp.two_le; nlinarith [pow_pos hp.pos a]
  have hmul : 2 * p ^ N = (2 * p ^ a) * p ^ (N - a) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' haN]
  haveI : NeZero (2 * p ^ N) := ⟨mul_ne_zero (by decide) (pow_ne_zero N hp.ne_zero)⟩
  haveI : NeZero (2 * p ^ a) := ⟨mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)⟩
  have hcop_mk : ∀ k : Fin (p ^ (N - a)), Nat.Coprime (1 + k.1 * (2 * p ^ a)) (2 * p ^ N) := fun k ↦
    Nat.Coprime.mul_right
      (Nat.coprime_comm.mp <| Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
        absurd (Nat.le_of_dvd one_pos ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right 2 _) k.1)).mp h2))
          (by decide))
      (Nat.Coprime.pow_right N <| Nat.coprime_comm.mp <| hp.coprime_iff_not_dvd.mpr fun hpd ↦
        hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 2) k.1)).mp hpd))
  let e : MonoidHom.ker π ≃ Fin (p ^ (N - a)) :=
    { toFun := fun u ↦ ⟨(u.1 : ZMod (2 * p ^ N)).val / (2 * p ^ a),
        Nat.div_lt_of_lt_mul (mul_comm (2 * p ^ a) _ ▸ (hmul ▸ ZMod.val_lt (u.1 : ZMod (2 * p ^ N))))⟩
      invFun := fun k ↦ ⟨ZMod.unitOfCoprime (1 + k.1 * (2 * p ^ a)) (hcop_mk k), by
        rw [MonoidHom.mem_ker]; apply Units.ext
        change ZMod.castHom hm (ZMod (2 * p ^ a)) (((1 + k.1 * (2 * p ^ a) : ℕ) : ZMod (2 * p ^ N))) = 1
        rw [map_natCast]; simp [Nat.cast_add, Nat.cast_mul]⟩
      left_inv := fun u ↦ by
        apply Subtype.ext; apply Units.ext; simp only [ZMod.coe_unitOfCoprime]
        have hu_ker : ZMod.castHom hm (ZMod (2 * p ^ a)) (u.1 : ZMod (2 * p ^ N)) = 1 :=
          congrArg Units.val (MonoidHom.mem_ker.mp u.2)
        have hcast : (((u.1 : ZMod (2 * p ^ N)).val : ℕ) : ZMod (2 * p ^ a)) = 1 := by
          rw [← map_natCast (ZMod.castHom hm (ZMod (2 * p ^ a))), ZMod.natCast_zmod_val, hu_ker]
        have hmod : (u.1 : ZMod (2 * p ^ N)).val % (2 * p ^ a) = 1 := by
          have := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast, ← Nat.cast_one, ZMod.val_natCast_of_lt h2pa_gt1] at this
        have hdiv : 1 + (u.1 : ZMod (2 * p ^ N)).val / (2 * p ^ a) * (2 * p ^ a) =
            (u.1 : ZMod (2 * p ^ N)).val := by
          have h := Nat.div_add_mod (u.1 : ZMod (2 * p ^ N)).val (2 * p ^ a); linarith
        rw [hdiv, ZMod.natCast_zmod_val]
      right_inv := fun k ↦ by
        apply Fin.ext; dsimp only; rw [ZMod.coe_unitOfCoprime]
        have hlt : 1 + k.1 * (2 * p ^ a) < 2 * p ^ N := by rw [hmul]; have := k.2; nlinarith
        rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt h2pa_gt1, zero_add] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma count_map_of_injOn {α : Type*} [DecidableEq α] (Z : Multiset α) (f : α → α)
    (hinj : ∀ x ∈ Z, ∀ y ∈ Z, f x = f y → x = y) {z : α} (hz : z ∈ Z) :
    (Z.map f).count (f z) = Z.count z := by
  induction Z using Multiset.induction_on with
  | empty => simp at hz
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons]
    have hinj_s : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y :=
      fun x hx y hy ↦ hinj x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy)
    have hiff : f z = f a ↔ z = a := ⟨fun h ↦ hinj z hz a (Multiset.mem_cons_self a s) h, congrArg f⟩
    by_cases hzs : z ∈ s
    · rw [ih hinj_s hzs]; simp [hiff]
    · have hza : z = a := (Multiset.mem_cons.mp hz).resolve_right hzs; subst hza
      have hnot : f z ∉ s.map f := by
        rw [Multiset.mem_map]; rintro ⟨y, hys, hyf⟩
        exact hzs ((hinj y (Multiset.mem_cons_of_mem hys) z (Multiset.mem_cons_self z s) hyf) ▸ hys)
      rw [Multiset.count_eq_zero.mpr hzs, Multiset.count_eq_zero.mpr hnot]; simp

private lemma dvd_card_filter_orderOf_of_subgroup_stable {K : Type*} [Field K] [CharZero K]
    {p N a g m : ℕ} [Fact p.Prime] (hp_odd : Odd p) (ha : 1 ≤ a) (haN : a ≤ N)
    (hg_pos : 0 < g) (hg_dvd : g ∣ p - 1) (hm : m = p ^ a ∨ m = 2 * p ^ a)
    (H : Subgroup (ZMod (2 * p ^ N))ˣ) (hH : g * Nat.card H = (p - 1) * p ^ (N - 1))
    (Z : Multiset K) (hZ : ∀ z ∈ Z, z ^ (2 * p ^ N) = 1)
    (hH_stable : ∀ u ∈ H, Z.map (fun z ↦ z ^ (u : ZMod (2 * p ^ N)).val) = Z) :
    ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = m).card := by
  classical
  have hp : p.Prime := Fact.out
  haveI : NeZero (2 * p ^ N) := ⟨mul_ne_zero (by decide) (pow_ne_zero N hp.ne_zero)⟩
  haveI : NeZero (2 * p ^ a) := ⟨mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)⟩
  have hm_dvd_2pa : m ∣ 2 * p ^ a := by rcases hm with rfl | rfl <;> [exact dvd_mul_left _ _; exact dvd_rfl]
  have h2pa_dvd : 2 * p ^ a ∣ 2 * p ^ N := Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p haN)
  let π : (ZMod (2 * p ^ N))ˣ →* (ZMod (2 * p ^ a))ˣ :=
    Units.map (ZMod.castHom h2pa_dvd (ZMod (2 * p ^ a))).toMonoidHom
  let φ : H →* (ZMod (2 * p ^ a))ˣ := π.comp H.subtype
  have hcard_range_dvd : ((p - 1) / g * p ^ (a - 1)) ∣ Nat.card φ.range := by
    have hker_dvd : Nat.card φ.ker ∣ p ^ (N - a) := by
      let ψ : φ.ker →* π.ker := ⟨⟨fun u ↦ ⟨u.1.1, MonoidHom.mem_ker.mp u.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
      have hψ_inj : Function.Injective ψ := fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val h))
      rw [Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨ψ x, ⟨x, rfl⟩⟩)
            ⟨fun _ _ h ↦ hψ_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩),
        ← card_ker_unitsMap_two_mul_prime_pow (N := N) ha haN]
      exact Subgroup.card_subgroup_dvd_card ψ.range
    have hfit : Nat.card H = Nat.card φ.range * Nat.card φ.ker := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      rwa [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h1
    obtain ⟨d, hd⟩ := hker_dvd
    have hpow_split : p ^ (N - 1) = p ^ (a - 1) * p ^ (N - a) := by
      rw [← pow_add, show a - 1 + (N - a) = N - 1 by omega]
    have hker_pos : 0 < Nat.card φ.ker := Nat.card_pos_iff.mpr ⟨⟨1, one_mem _⟩, inferInstance⟩
    have hmul2 : g * Nat.card φ.range = (p - 1) * p ^ (a - 1) * d :=
      Nat.eq_of_mul_eq_mul_right hker_pos (by
        have h1 : g * (Nat.card φ.range * Nat.card φ.ker) = (p - 1) * p ^ (a - 1) * (Nat.card φ.ker * d) := by
          rw [← hfit, hH, hpow_split, hd]; ring
        linarith)
    have hgd : g * ((p - 1) / g) = p - 1 := Nat.mul_div_cancel' hg_dvd
    exact ⟨d, Nat.eq_of_mul_eq_mul_left hg_pos (by rw [hmul2]; nth_rw 1 [← hgd]; ring)⟩
  refine dvd_trans hcard_range_dvd ?_
  let S : Finset K := Z.toFinset.filter (fun z ↦ orderOf z = m)
  have hfilter_card : (Z.filter fun z ↦ orderOf z = m).card = ∑ z ∈ S, Z.count z := by
    rw [← Multiset.toFinset_sum_count_eq,
      show (Z.filter fun z ↦ orderOf z = m).toFinset = S by ext z; simp [S]]
    exact Finset.sum_congr rfl fun z hz ↦ Multiset.count_filter_of_pos (Finset.mem_filter.mp hz).2
  rw [hfilter_card]
  have hm_gt1 : 1 < m := by have := one_lt_pow₀ hp.one_lt (by omega : a ≠ 0); rcases hm with rfl | rfl <;> omega
  have hunit_pow : ∀ (z : K), z ≠ 0 → ∀ (k₁ k₂ : ℕ), z ^ k₁ = z ^ k₂ ↔ k₁ ≡ k₂ [MOD orderOf z] := fun z hz k₁ k₂ ↦ by
    let uz : Kˣ := Units.mk0 z hz
    rw [← (orderOf_units (y := uz)).symm, ← pow_eq_pow_iff_modEq, Units.ext_iff,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; rfl
  have hne0 : ∀ (z : K), orderOf z = m → z ≠ 0 := fun z hzm h0 ↦ by
    subst h0; have h1 : (0 : K) ^ m = 1 := hzm ▸ pow_orderOf_eq_one (0 : K)
    rw [zero_pow (by omega : m ≠ 0)] at h1; exact zero_ne_one h1
  have hpow_mod : ∀ (z : K), orderOf z = m → ∀ (k₁ k₂ : ℕ), k₁ ≡ k₂ [MOD 2 * p ^ a] → z ^ k₁ = z ^ k₂ :=
    fun z hzm k₁ k₂ hmod ↦ (hunit_pow z (hne0 z hzm) k₁ k₂).mpr (hzm ▸ hmod.of_dvd hm_dvd_2pa)
  have hval_mod : ∀ (u : H), (u.1 : ZMod (2 * p ^ N)).val ≡ ((φ u : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)).val [MOD 2 * p ^ a] := fun u ↦ by
    have hcast : ((u.1 : ZMod (2 * p ^ N)).val : ZMod (2 * p ^ a)) = ((φ u : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)) := by
      rw [← map_natCast (ZMod.castHom h2pa_dvd (ZMod (2 * p ^ a))), ZMod.natCast_zmod_val]; rfl
    rw [Nat.ModEq, ← ZMod.val_natCast, hcast, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  let act : φ.range → K → K := fun v z ↦ z ^ ((v.1 : ZMod (2 * p ^ a)).val)
  have hact_eq_u : ∀ (u : H) (z : K), orderOf z = m → act ⟨φ u, ⟨u, rfl⟩⟩ z = z ^ (u.1 : ZMod (2 * p ^ N)).val :=
    fun u z hzm ↦ (hpow_mod z hzm _ _ (hval_mod u)).symm
  have hact_mem : ∀ (v : φ.range) {z : K}, z ∈ S → act v z ∈ S := by
    rintro ⟨v, u, rfl⟩ z hz
    have hzZ : z ∈ Z := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
    have hzm : orderOf z = m := (Finset.mem_filter.mp hz).2
    rw [hact_eq_u u z hzm]
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (by rw [← hH_stable u.1 u.2]; exact Multiset.mem_map.mpr ⟨z, hzZ, rfl⟩), ?_⟩
    rw [← hact_eq_u u z hzm]
    have hcop_m := (ZMod.val_coe_unit_coprime (φ u)).coprime_dvd_right hm_dvd_2pa
    have hval_ne : ((φ u : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)).val ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hcop_m; omega
    dsimp only [act]; rw [orderOf_pow' z hval_ne, hzm, Nat.gcd_comm, hcop_m.gcd_eq_one, Nat.div_one]
  have hact_one : ∀ {z : K}, z ∈ S → act 1 z = z := fun _ ↦ by
    have hgt1 : 1 < 2 * p ^ a := by have := hp.two_le; nlinarith [pow_pos hp.pos a]
    change _ ^ (1 : ZMod (2 * p ^ a)).val = _
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt hgt1, pow_one]
  have hact_mul : ∀ (v₁ v₂ : φ.range) {z : K}, z ∈ S → act (v₁ * v₂) z = act v₁ (act v₂ z) := fun v₁ v₂ z hz ↦ by
    dsimp only [act]; rw [← pow_mul, mul_comm ((v₂.1 : ZMod (2 * p ^ a)).val)]
    refine hpow_mod z (Finset.mem_filter.mp hz).2 _ _ ?_
    change ((v₁.1 * v₂.1 : (ZMod (2 * p ^ a))ˣ) : ZMod (2 * p ^ a)).val ≡ _ [MOD 2 * p ^ a]
    rw [Units.val_mul, ZMod.val_mul, Nat.ModEq, Nat.mod_mod]
  have hact_inj : ∀ {z : K}, z ∈ S → Function.Injective (fun v : φ.range ↦ act v z) := fun {z} hz v₁ v₂ heq ↦ by
    have hzm : orderOf z = m := (Finset.mem_filter.mp hz).2
    have hmod_m : (v₁.1 : ZMod (2 * p ^ a)).val ≡ (v₂.1 : ZMod (2 * p ^ a)).val [MOD m] :=
      hzm ▸ (hunit_pow z (hne0 z hzm) _ _).mp heq
    have hmod_2pa : (v₁.1 : ZMod (2 * p ^ a)).val ≡ (v₂.1 : ZMod (2 * p ^ a)).val [MOD 2 * p ^ a] := by
      rcases hm with rfl | rfl
      · have hodd_v : ∀ w : (ZMod (2 * p ^ a))ˣ, (w : ZMod (2 * p ^ a)).val % 2 = 1 := fun w ↦ by
          have := Nat.prime_two.coprime_iff_not_dvd.mp ((ZMod.val_coe_unit_coprime w).coprime_dvd_right (dvd_mul_right 2 (p ^ a))).symm; omega
        have hcop2p : Nat.Coprime 2 (p ^ a) := Nat.Coprime.pow_right a (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p ↦ by rcases hp_odd with ⟨t, ht⟩; omega)
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2p).mp ⟨by rw [Nat.ModEq, hodd_v v₁.1, hodd_v v₂.1], hmod_m⟩
      · exact hmod_m
    apply Subtype.ext; apply Units.ext
    rw [← ZMod.natCast_zmod_val (v₁.1 : ZMod (2 * p ^ a)), ← ZMod.natCast_zmod_val (v₂.1 : ZMod (2 * p ^ a))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_2pa
  have hcount_inv : ∀ (v : φ.range) {z : K}, z ∈ S → Z.count (act v z) = Z.count z := by
    rintro ⟨v, u, rfl⟩ z hz
    have hzZ : z ∈ Z := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
    rw [hact_eq_u u z (Finset.mem_filter.mp hz).2]
    have hinj : ∀ x ∈ Z, ∀ y ∈ Z, x ^ (u.1 : ZMod (2 * p ^ N)).val = y ^ (u.1 : ZMod (2 * p ^ N)).val → x = y := by
      let k := ((u.1⁻¹ : (ZMod (2 * p ^ N))ˣ) : ZMod (2 * p ^ N)).val
      have hgt1 : 1 < 2 * p ^ N := by have := hp.two_le; nlinarith [pow_pos hp.pos N]
      have hmul1 : (u.1 : ZMod (2 * p ^ N)).val * k ≡ 1 [MOD 2 * p ^ N] := by
        rw [Nat.ModEq, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, ← Nat.cast_one, ZMod.val_natCast_of_lt hgt1,
          Nat.mod_eq_of_lt hgt1]
      have hinv : ∀ w ∈ Z, (w ^ (u.1 : ZMod (2 * p ^ N)).val) ^ k = w := fun w hw ↦ by
        have hw_ne : w ≠ 0 := fun h0 ↦ zero_ne_one <| by
          have h1 := hZ w hw; rwa [h0, zero_pow (by positivity : 2 * p ^ N ≠ 0)] at h1
        rw [← pow_mul]
        simpa only [pow_one] using (hunit_pow w hw_ne _ 1).mpr (hmul1.of_dvd (orderOf_dvd_of_pow_eq_one (hZ w hw)))
      intro x hx y hy hxy; rw [← hinv x hx, ← hinv y hy, hxy]
    have h1 := count_map_of_injOn Z (fun x ↦ x ^ (u.1 : ZMod (2 * p ^ N)).val) hinj hzZ
    rwa [hH_stable u.1 u.2] at h1
  have hgen : ∀ n : ℕ, ∀ T : Finset K, T.card = n → T ⊆ S →
      (∀ v : φ.range, ∀ z ∈ T, act v z ∈ T) → Nat.card φ.range ∣ ∑ z ∈ T, Z.count z := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hTS hTinv
      rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
      · simp
      let O : Finset K := Finset.univ.image (fun v : φ.range ↦ act v z₀)
      have hO_sub : O ⊆ T := fun z hz ↦ by rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩; exact hTinv v z₀ hz₀
      have hz₀S : z₀ ∈ S := hTS hz₀
      have hO_card : O.card = Nat.card φ.range := by
        rw [Finset.card_image_of_injective _ (hact_inj hz₀S), Finset.card_univ, Nat.card_eq_fintype_card]
      have hO_sum : ∑ z ∈ O, Z.count z = Nat.card φ.range * Z.count z₀ := by
        rw [Finset.sum_congr rfl fun z hz ↦ by rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩; exact hcount_inv v hz₀S,
          Finset.sum_const, smul_eq_mul, hO_card]
      have hrest_inv : ∀ v : φ.range, ∀ z ∈ T \ O, act v z ∈ T \ O := fun v z hz ↦ by
        rw [Finset.mem_sdiff] at hz ⊢
        refine ⟨hTinv v z hz.1, fun hmem ↦ hz.2 ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
        exact Finset.mem_image.mpr ⟨v⁻¹ * w, Finset.mem_univ _, by
          rw [hact_mul v⁻¹ w hz₀S, hw, ← hact_mul v⁻¹ v (hTS hz.1), inv_mul_cancel, hact_one (hTS hz.1)]⟩
      have hlt : (T \ O).card < n := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hO_sub]
        have : O.Nonempty := ⟨z₀, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hact_one hz₀S⟩⟩
        have := Finset.card_pos.mpr this; have := Finset.card_le_card hO_sub; omega
      rw [← Finset.sum_sdiff hO_sub, hO_sum]
      exact dvd_add (ih (T \ O).card hlt (T \ O) rfl (Finset.sdiff_subset.trans hTS) hrest_inv) (dvd_mul_right _ _)
  exact hgen S.card S rfl Finset.Subset.rfl (fun v _ hz ↦ hact_mem v hz)

end PrivateHelpers

public section

section GaussCircularity

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- For an element `w : K` with `w ^ (2 * p) = 1` (`p` odd), the `Gal(ℚ(ζ_p)/ℚ)`-trace of `w`. -/
@[expose] def cyclotomicTrace (p : ℕ) (w : K) : K :=
  w ^ p * ∑ j ∈ Finset.Ico 1 p, (w ^ (p + 1)) ^ j

omit [CharZero K] in
/-- Exact value of `cyclotomicTrace p w` for any `2p`-th root of unity `w` (`p` odd). -/
theorem cyclotomicTrace_eq_of_pow_two_mul_eq_one {p : ℕ} (hp_odd : Odd p) {w : K}
    (hw : w ^ (2 * p) = 1) :
    cyclotomicTrace p w =
      if w = 1 ∨ w = -1 then ((p - 1 : ℕ) : K) * w ^ p else -(w ^ p) := by
  have hp_pos : 1 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; omega
  have hwp_sq : (w ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm p 2]; exact hw
  set ω : K := w ^ (p + 1)
  have hω_pow : ω ^ p = 1 := by
    dsimp [ω]; rw [← pow_mul]
    have hmul : (p + 1) * p = 2 * p * ((p + 1) / 2) := by
      rcases hp_odd with ⟨k, rfl⟩; rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]; ring
    rw [hmul, pow_mul, hw, one_pow]
  have hω_iff : ω = 1 ↔ w = 1 ∨ w = -1 := by
    refine ⟨fun hω1 ↦ ?_, fun h ↦ by rcases h with rfl | rfl; · simp [ω]; · exact hp_odd.add_one.neg_one_pow⟩
    have hmul : w = w ^ p := by
      calc w = w * (w ^ p) ^ 2 := by rw [hwp_sq, mul_one]
        _ = ω * w ^ p := by dsimp [ω]; ring
        _ = w ^ p := by rw [hω1, one_mul]
    rw [hmul]; exact sq_eq_one_iff.mp hwp_sq
  by_cases hpm : w = 1 ∨ w = -1
  · simp only [hpm, ↓reduceIte, cyclotomicTrace, hω_iff.mpr hpm, one_pow, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, mul_one, mul_comm]
  · simp only [hpm, ↓reduceIte, cyclotomicTrace]
    have hsum0 : ∑ j ∈ Finset.range p, ω ^ j = 0 :=
      (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul, hω_pow, sub_self])).resolve_left
        (sub_ne_zero.mpr fun h ↦ hpm (hω_iff.mp h))
    have hsplit : ∑ j ∈ Finset.range p, ω ^ j = 1 + ∑ j ∈ Finset.Ico 1 p, ω ^ j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp_pos), pow_zero]
      congr 1; refine Finset.sum_congr (by ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega) (fun _ _ ↦ rfl)
    rw [eq_neg_of_add_eq_zero_right (hsplit ▸ hsum0), mul_neg_one]

/-- Integer count `Φ(Z) = #{z ∈ Z : z^q = 1} - #{z ∈ Z : z^q = -1}`. -/
@[expose] noncomputable def rootPhi (q : ℕ) (Z : Multiset K) : ℤ :=
  ((Z.filter fun z ↦ z ^ q = 1).card : ℤ) - ((Z.filter fun z ↦ z ^ q = -1).card : ℤ)

/-- Integer count `e_0(Z) = #{z ∈ Z : z^{q'} = 1} - #{z ∈ Z : z^{q'} = -1}`. -/
@[expose] noncomputable def rootE0 (q' : ℕ) (Z : Multiset K) : ℤ :=
  ((Z.filter fun z ↦ z ^ q' = 1).card : ℤ) - ((Z.filter fun z ↦ z ^ q' = -1).card : ℤ)

/-- Top-layer difference `D_N(Z) = #{z : z^q = 1, z^{q'} ≠ 1} - #{z : z^q = -1, z^{q'} ≠ -1}`. -/
@[expose] noncomputable def rootDN (q q' : ℕ) (Z : Multiset K) : ℤ :=
  ((Z.filter fun z ↦ z ^ q = 1 ∧ z ^ q' ≠ 1).card : ℤ) -
    ((Z.filter fun z ↦ z ^ q = -1 ∧ z ^ q' ≠ -1).card : ℤ)

/-- **Step 1 (sharper)**: if `Z.prod = 1`, then `n_- = #{z ∈ Z : z ^ q = -1}` is even and
`Φ(Z) ≡ |Z| [ZMOD 4]`. -/
theorem gauss_step1_even_nNeg {q : ℕ} (Z : Multiset K)
    (hZ : ∀ z ∈ Z, z ^ (2 * q) = 1) (hprod : Z.prod = 1) :
    Even (Z.filter fun z ↦ z ^ q = -1).card ∧
      rootPhi q Z ≡ (Z.card : ℤ) [ZMOD 4] := by
  have hsplit := multiset_split_pm_one q Z hZ
  have hpow : (Z.map fun z ↦ z ^ q).prod = 1 := by
    rw [Multiset.prod_map_pow, Multiset.map_id', hprod, one_pow]
  have hneg_pow : (-1 : K) ^ (Z.filter fun z ↦ z ^ q = -1).card = 1 := by
    rw [hsplit, Multiset.map_add, Multiset.prod_add] at hpow
    have h1 : ((Z.filter fun z ↦ z ^ q = 1).map fun z ↦ z ^ q).prod = 1 := by
      rw [Multiset.map_congr rfl (g := fun _ ↦ (1 : K)) fun _ hz ↦ (Multiset.mem_filter.mp hz).2,
        Multiset.map_const', Multiset.prod_replicate, one_pow]
    have h2 : ((Z.filter fun z ↦ z ^ q = -1).map fun z ↦ z ^ q).prod =
        (-1 : K) ^ (Z.filter fun z ↦ z ^ q = -1).card := by
      rw [Multiset.map_congr rfl (g := fun _ ↦ (-1 : K)) fun _ hz ↦ (Multiset.mem_filter.mp hz).2,
        Multiset.map_const', Multiset.prod_replicate]
    rwa [h1, h2, one_mul] at hpow
  have heven : Even (Z.filter fun z ↦ z ^ q = -1).card := by
    by_contra hnot
    rw [(Nat.not_even_iff_odd.mp hnot).neg_one_pow] at hneg_pow
    exact two_ne_zero (by linear_combination -hneg_pow : (2 : K) = 0)
  refine ⟨heven, ?_⟩
  obtain ⟨k, hk⟩ := heven
  have hcard : Z.card = (Z.filter fun z ↦ z ^ q = 1).card + (Z.filter fun z ↦ z ^ q = -1).card := by
    conv_lhs => rw [hsplit]
    rw [Multiset.card_add]
  rw [Int.modEq_iff_dvd]; refine ⟨(k : ℤ), ?_⟩
  dsimp [rootPhi]; rw [hcard, hk]; push_cast; ring

/-- **Proposition 3.1(a)**: `Φ(Z) = e_0(Z) + D_N(Z)` and `((Φ(Z) : ℤ) : K) = ∑_{z ∈ Z} z ^ q`. -/
theorem gauss_prop31_a {p q' : ℕ} (hp_odd : Odd p) (Z : Multiset K)
    (hZ : ∀ z ∈ Z, z ^ (2 * (p * q')) = 1) :
    rootPhi (p * q') Z = rootE0 q' Z + rootDN (p * q') q' Z ∧
      ((rootPhi (p * q') Z : ℤ) : K) = (Z.map fun z ↦ z ^ (p * q')).sum := by
  have hsplit_card : ∀ (c : K), (∀ z : K, z ^ q' = c → z ^ (p * q') = c) →
      (Z.filter fun z ↦ z ^ (p * q') = c).card =
        (Z.filter fun z ↦ z ^ q' = c).card + (Z.filter fun z ↦ z ^ (p * q') = c ∧ z ^ q' ≠ c).card := fun c hc ↦ by
    have h := Multiset.filter_add_not (p := fun z : K ↦ z ^ q' = c) (Z.filter fun z ↦ z ^ (p * q') = c)
    rw [Multiset.filter_filter, Multiset.filter_filter,
      Multiset.filter_congr (q := fun z ↦ z ^ q' = c) fun z _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hc z h⟩⟩,
      Multiset.filter_congr (q := fun z ↦ z ^ (p * q') = c ∧ z ^ q' ≠ c) fun _ _ ↦ and_comm] at h
    simpa [Multiset.card_add] using (congrArg Multiset.card h).symm
  refine ⟨?_, ?_⟩
  · dsimp [rootPhi, rootE0, rootDN]
    rw [hsplit_card 1 (fun z hz ↦ by rw [mul_comm, pow_mul, hz, one_pow]),
      hsplit_card (-1) (fun z hz ↦ by rw [mul_comm, pow_mul, hz, hp_odd.neg_one_pow])]
    push_cast; ring
  · conv_rhs => rw [multiset_split_pm_one (p * q') Z hZ]
    rw [Multiset.map_add, Multiset.sum_add,
      multiset_sum_const_of_eq _ _ 1 fun _ hz ↦ (Multiset.mem_filter.mp hz).2,
      multiset_sum_const_of_eq _ _ (-1) fun _ hz ↦ (Multiset.mem_filter.mp hz).2]
    dsimp [rootPhi]; push_cast; ring

/-- **Proposition 3.1(b) (Orbit divisibility)**: for an `H`-stable multiset `Z` of `2 p^N`-th roots
of unity (`|H| = (p - 1) p^(N - 1) / g`), `(p - 1) / g * p ^ (a - 1)` divides `n_a^±`, and
`((p - 1) * p ^ (N - 1)) ∣ g * D_N(Z)`. -/
theorem gauss_prop31_b {p N g : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hN : 1 ≤ N)
    (hg_pos : 0 < g) (hg_dvd : g ∣ p - 1)
    (H : Subgroup (ZMod (2 * p ^ N))ˣ) (hH : g * Nat.card H = (p - 1) * p ^ (N - 1))
    (Z : Multiset K) (hZ : ∀ z ∈ Z, z ^ (2 * p ^ N) = 1)
    (hH_stable : ∀ u ∈ H, Z.map (fun z ↦ z ^ (u : ZMod (2 * p ^ N)).val) = Z) :
    (∀ a, 1 ≤ a → a ≤ N →
      ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = p ^ a).card ∧
      ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = 2 * p ^ a).card) ∧
    (((p : ℤ) - 1) * (p : ℤ) ^ (N - 1)) ∣ ((g : ℤ) * rootDN (p ^ N) (p ^ (N - 1)) Z) := by
  have hp : p.Prime := Fact.out
  have hdiv : ∀ a, 1 ≤ a → a ≤ N →
      ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = p ^ a).card ∧
      ((p - 1) / g * p ^ (a - 1)) ∣ (Z.filter fun z ↦ orderOf z = 2 * p ^ a).card := fun a ha haN ↦
    ⟨dvd_card_filter_orderOf_of_subgroup_stable hp_odd ha haN hg_pos hg_dvd (Or.inl rfl) H hH Z hZ hH_stable,
     dvd_card_filter_orderOf_of_subgroup_stable hp_odd ha haN hg_pos hg_dvd (Or.inr rfl) H hH Z hZ hH_stable⟩
  refine ⟨hdiv, ?_⟩
  have hpow_lt : p ^ (N - 1) < p ^ N := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hpos_eq : (Z.filter fun z ↦ z ^ (p ^ N) = 1 ∧ z ^ (p ^ (N - 1)) ≠ 1) =
      Z.filter (fun z ↦ orderOf z = p ^ N) := Multiset.filter_congr fun z _ ↦
    ⟨fun ⟨h1, hne⟩ ↦ by
      obtain ⟨k, hkN, hord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
      by_cases hlt : k < N
      · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (hord ▸ Nat.pow_dvd_pow p (by omega))) hne
      · rw [hord, show k = N by omega],
     fun hord ↦ ⟨hord ▸ pow_orderOf_eq_one z, fun h1 ↦
      absurd (Nat.le_of_dvd (pow_pos hp.pos _) (hord ▸ orderOf_dvd_of_pow_eq_one h1)) (by omega)⟩⟩
  have hneg_eq : (Z.filter fun z ↦ z ^ (p ^ N) = -1 ∧ z ^ (p ^ (N - 1)) ≠ -1) =
      Z.filter (fun z ↦ orderOf z = 2 * p ^ N) := Multiset.filter_congr fun z hz ↦
    ⟨fun ⟨hm1, hne⟩ ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one (hZ z hz)
      have h2dvd : 2 ∣ orderOf z := by
        by_contra hnot2
        have h1 := orderOf_dvd_iff_pow_eq_one.mp ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm.dvd_of_dvd_mul_left hdvd)
        exact two_ne_zero (α := K) (by linear_combination h1.symm.trans hm1)
      obtain ⟨r, hr⟩ := h2dvd
      obtain ⟨k, hkN, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hr ▸ hdvd))
      by_cases hlt : k < N
      · exfalso
        have hsq : (z ^ (p ^ (N - 1))) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm _ 2]
          exact orderOf_dvd_iff_pow_eq_one.mp (hr ▸ Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow p (by omega)))
        rcases sq_eq_one_iff.mp hsq with h1 | hm1'
        · have hq1 : z ^ (p ^ N) = 1 := by
            rw [show p ^ N = p ^ (N - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hN], pow_mul, h1, one_pow]
          exact two_ne_zero (α := K) (by linear_combination hq1.symm.trans hm1)
        · exact hne hm1'
      · rw [hr, show k = N by omega],
     fun hord ↦ by
      have hsq : (z ^ (p ^ N)) ^ 2 = 1 := by rw [← pow_mul, mul_comm _ 2, ← hord]; exact pow_orderOf_eq_one z
      have hm1 : z ^ (p ^ N) = -1 := (sq_eq_one_iff.mp hsq).resolve_left fun h1 ↦ by
        have := Nat.le_of_dvd (pow_pos hp.pos N) (hord ▸ orderOf_dvd_of_pow_eq_one h1); have := pow_pos hp.pos N; omega
      refine ⟨hm1, fun hm1' ↦ ?_⟩
      have h1 : z ^ (2 * p ^ (N - 1)) = 1 := by rw [mul_comm, pow_mul, hm1', neg_one_sq]
      have := Nat.le_of_dvd (mul_pos (by decide) (pow_pos hp.pos (N - 1))) (hord ▸ orderOf_dvd_of_pow_eq_one h1); omega⟩
  obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := hdiv N hN le_rfl
  have hgdZ : (g : ℤ) * (((p - 1) / g : ℕ) : ℤ) = (p : ℤ) - 1 := by
    have h : ((g * ((p - 1) / g) : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := congrArg Nat.cast (Nat.mul_div_cancel' hg_dvd)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at h
  refine ⟨(c1 : ℤ) - (c2 : ℤ), ?_⟩
  dsimp [rootDN]; rw [hpos_eq, hneg_eq, hc1, hc2]; push_cast
  linear_combination ((p : ℤ) ^ (N - 1) * ((c1 : ℤ) - (c2 : ℤ))) * hgdZ

/-- **Proposition 3.1(c)**: `∑_{z ∈ Z} Tr_{ℚ(ζ_p)/ℚ}(z^{q'}) = p * e_0(Z) - Φ(Z)`. -/
theorem gauss_prop31_c {p q' : ℕ} (hp_odd : Odd p) (Z : Multiset K)
    (hZ : ∀ z ∈ Z, z ^ (2 * (p * q')) = 1) :
    (Z.map fun z ↦ cyclotomicTrace p (z ^ q')).sum =
      (((p : ℤ) * rootE0 q' Z - rootPhi (p * q') Z : ℤ) : K) := by
  have hp_pos : 1 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; omega
  let P (z : K) : Prop := z ^ q' = 1 ∨ z ^ q' = -1
  have hsplit : Z = Z.filter P + Z.filter (fun z ↦ ¬ P z) := (Multiset.filter_add_not P Z).symm
  have hterm : ∀ z ∈ Z, cyclotomicTrace p (z ^ q') =
      if P z then (p : K) * z ^ (p * q') - z ^ (p * q') else -(z ^ (p * q')) := fun z hz ↦ by
    have hpow : (z ^ q') ^ (2 * p) = 1 := by
      rw [← pow_mul, show q' * (2 * p) = 2 * (p * q') by ring]; exact hZ z hz
    have htr := cyclotomicTrace_eq_of_pow_two_mul_eq_one hp_odd hpow
    rw [← pow_mul, mul_comm q' p] at htr; rw [htr]
    by_cases hpm : P z
    · simp only [P] at hpm; simp only [hpm, ↓reduceIte, Nat.cast_sub hp_pos, Nat.cast_one]; ring
    · simp only [P] at hpm; simp only [hpm, ↓reduceIte]
  rw [Multiset.map_congr rfl hterm]
  have hsum_add : ∀ (S : Multiset K) (f g : K → K), (S.map fun z ↦ f z + g z).sum = (S.map f).sum + (S.map g).sum := fun S f g ↦ by
    induction S using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]; ring
  have hsum_neg : ∀ (S : Multiset K) (f : K → K), (S.map fun z ↦ -(f z)).sum = -(S.map f).sum := fun S f ↦ by
    induction S using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]; ring
  have hlin : (Z.map fun z ↦ if P z then (p : K) * z ^ (p * q') - z ^ (p * q') else -(z ^ (p * q'))).sum =
      (p : K) * ((Z.filter P).map fun z ↦ z ^ (p * q')).sum - (Z.map fun z ↦ z ^ (p * q')).sum := by
    have hrew : ∀ z : K, (if P z then (p : K) * z ^ (p * q') - z ^ (p * q') else -(z ^ (p * q'))) =
        (if P z then (p : K) * z ^ (p * q') else 0) + -(z ^ (p * q')) := fun z ↦ by by_cases h : P z <;> simp [h, sub_eq_add_neg]
    simp_rw [hrew]; rw [hsum_add, hsum_neg, ← sub_eq_add_neg]; congr 1
    conv_lhs => rw [hsplit]
    rw [Multiset.map_add, Multiset.sum_add,
      multiset_sum_const_of_eq (Z.filter fun z ↦ ¬ P z) _ 0 fun z hz ↦ if_neg (Multiset.mem_filter.mp hz).2,
      mul_zero, add_zero]
    rw [Multiset.map_congr rfl (g := fun z ↦ (p : K) * z ^ (p * q')) fun z hz ↦ if_pos (Multiset.mem_filter.mp hz).2,
      ← Multiset.map_map (fun x ↦ (p : K) * x) (fun z ↦ z ^ (p * q')), Multiset.sum_map_mul_left, Multiset.map_id']
  rw [hlin, ← (gauss_prop31_a hp_odd Z hZ).2]
  have hZ0 : Z.filter P = Z.filter (fun z ↦ z ^ q' = 1) + Z.filter (fun z ↦ z ^ q' = -1) := by
    have h := multiset_split_pm_one q' (Z.filter P) fun z hz ↦ by
      rw [mul_comm, pow_mul]; rcases (Multiset.mem_filter.mp hz).2 with h1 | hm1 <;> simp [h1, hm1]
    rw [Multiset.filter_filter, Multiset.filter_filter,
      Multiset.filter_congr (q := fun z ↦ z ^ q' = 1) fun _ _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl h⟩⟩,
      Multiset.filter_congr (q := fun z ↦ z ^ q' = -1) fun _ _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr h⟩⟩] at h
    exact h
  rw [hZ0, Multiset.map_add, Multiset.sum_add,
    multiset_sum_const_of_eq _ _ 1 fun z hz ↦ by rw [mul_comm, pow_mul, (Multiset.mem_filter.mp hz).2, one_pow],
    multiset_sum_const_of_eq _ _ (-1) fun z hz ↦ by rw [mul_comm, pow_mul, (Multiset.mem_filter.mp hz).2, hp_odd.neg_one_pow]]
  dsimp [rootE0]; push_cast; ring

/-- **Proposition 3.1(d) & Tautological Gauss Congruence**:
`(p - 1) * (g * Φ - S_{q/p}) = g * p * D_N`, and orbit divisibility
`((p - 1) * p^(N - 1)) ∣ g * D_N` automatically implies `p ^ N ∣ (g * Φ - S_{q/p})`. -/
theorem gauss_prop31_d {p N g : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N)
    {Φ e₀ D_N S_prev : ℤ} (hPhi : Φ = e₀ + D_N)
    (hS : ((p : ℤ) - 1) * S_prev = (g : ℤ) * ((p : ℤ) * e₀ - Φ)) :
    ((p : ℤ) - 1) * ((g : ℤ) * Φ - S_prev) = (g : ℤ) * (p : ℤ) * D_N ∧
      ((((p : ℤ) - 1) * (p : ℤ) ^ (N - 1)) ∣ ((g : ℤ) * D_N) →
        ((p : ℤ) ^ N) ∣ ((g : ℤ) * Φ - S_prev)) := by
  have hdiff : ((p : ℤ) - 1) * ((g : ℤ) * Φ - S_prev) = (g : ℤ) * (p : ℤ) * D_N := by
    linear_combination -hS + (g : ℤ) * (p : ℤ) * hPhi
  refine ⟨hdiff, fun ⟨c, hc⟩ ↦ ⟨c, mul_left_cancel₀ (by omega : ((p : ℤ) - 1) ≠ 0) ?_⟩⟩
  have hpow : (p : ℤ) * (p : ℤ) ^ (N - 1) = (p : ℤ) ^ N := by
    conv_rhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  linear_combination hdiff + (p : ℤ) * hc + ((p : ℤ) - 1) * c * hpow

/-- **Proposition 3.1(d) from orbit stability**: for any `H`-stable multiset `Z` of `2 p^N`-th roots
of unity, `p ^ N ∣ (g * Φ(Z) - S_prev)` unconditionally. -/
theorem gauss_prop31_d_of_orbit {p N g : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hN : 1 ≤ N)
    (hg_pos : 0 < g) (hg_dvd : g ∣ p - 1)
    (H : Subgroup (ZMod (2 * p ^ N))ˣ) (hH : g * Nat.card H = (p - 1) * p ^ (N - 1))
    (Z : Multiset K) (hZ : ∀ z ∈ Z, z ^ (2 * p ^ N) = 1)
    (hH_stable : ∀ u ∈ H, Z.map (fun z ↦ z ^ (u : ZMod (2 * p ^ N)).val) = Z)
    {S_prev : ℤ}
    (hS : ((p : ℤ) - 1) * S_prev = (g : ℤ) * ((p : ℤ) * rootE0 (p ^ (N - 1)) Z - rootPhi (p ^ N) Z)) :
    ((p : ℤ) ^ N) ∣ ((g : ℤ) * rootPhi (p ^ N) Z - S_prev) := by
  have hp : p.Prime := Fact.out
  have hpow : p * p ^ (N - 1) = p ^ N := by conv_rhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  have ha := (gauss_prop31_a hp_odd Z (by rwa [hpow] : ∀ z ∈ Z, z ^ (2 * (p * p ^ (N - 1))) = 1)).1
  rw [hpow] at ha
  exact (gauss_prop31_d hp.two_le hN ha hS).2 (gauss_prop31_b hp_odd hN hg_pos hg_dvd H hH Z hZ hH_stable).2

/-- **Corollary 3.2 (Circularity of the Gauss-congruence reduction)**:
`S_prev / g = (p * e_0 - Φ) / (p - 1)`, `S_prev / g = Φ ↔ D_N = 0`, and for fixed `e_0`,
`S₁ ≡ S₂ (mod p^N) ↔ Φ₁ ≡ Φ₂ (mod p^N)`. -/
theorem gauss_cor32_circularity {p N g : ℕ} (hp : p.Prime) (hg_pos : 0 < g) (hg_dvd : g ∣ p - 1)
    {Φ e₀ D_N S_prev : ℤ} (hPhi : Φ = e₀ + D_N)
    (hS : ((p : ℤ) - 1) * S_prev = (g : ℤ) * ((p : ℤ) * e₀ - Φ)) :
    ((S_prev : ℚ) / (g : ℚ) = ((p : ℚ) * (e₀ : ℚ) - (Φ : ℚ)) / ((p : ℚ) - 1)) ∧
      ((S_prev : ℚ) / (g : ℚ) = (Φ : ℚ) ↔ D_N = 0) ∧
      (∀ Φ₁ Φ₂ S₁ S₂ : ℤ,
        ((p : ℤ) - 1) * S₁ = (g : ℤ) * ((p : ℤ) * e₀ - Φ₁) →
        ((p : ℤ) - 1) * S₂ = (g : ℤ) * ((p : ℤ) * e₀ - Φ₂) →
        (((p : ℤ) ^ N) ∣ (S₁ - S₂) ↔ ((p : ℤ) ^ N) ∣ (Φ₁ - Φ₂))) := by
  have hp1_q : ((p : ℚ) - 1) ≠ 0 := by have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt; linarith
  have hg_q : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hS_q : ((p : ℚ) - 1) * (S_prev : ℚ) = (g : ℚ) * ((p : ℚ) * (e₀ : ℚ) - (Φ : ℚ)) := by exact_mod_cast hS
  have hT : (S_prev : ℚ) / (g : ℚ) = ((p : ℚ) * (e₀ : ℚ) - (Φ : ℚ)) / ((p : ℚ) - 1) := by
    rw [div_eq_div_iff hg_q hp1_q]; linarith
  refine ⟨hT, ?_, fun Φ₁ Φ₂ S₁ S₂ hS₁ hS₂ ↦ ?_⟩
  · rw [hT, div_eq_iff hp1_q]
    have hPhi_q : (Φ : ℚ) = (e₀ : ℚ) + (D_N : ℚ) := by exact_mod_cast hPhi
    have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact ⟨fun h ↦ by
        have h0 : (p : ℚ) * (D_N : ℚ) = 0 := by linear_combination -(h + (p : ℚ) * hPhi_q)
        exact_mod_cast (mul_eq_zero.mp h0).resolve_left hp_q,
      fun h0 ↦ by rw [h0, Int.cast_zero, add_zero] at hPhi_q; rw [hPhi_q]; ring⟩
  · have hsub : ((p : ℤ) - 1) * (S₁ - S₂) = -(g : ℤ) * (Φ₁ - Φ₂) := by linarith
    have hcop_p1 : IsCoprime ((p : ℤ) ^ N) ((p : ℤ) - 1) := (⟨1, -1, by ring⟩ : IsCoprime (p : ℤ) ((p : ℤ) - 1)).pow_left
    have hcop_g : IsCoprime ((p : ℤ) ^ N) (g : ℤ) := by
      obtain ⟨k, hk⟩ := hg_dvd; have hp2 := hp.two_le
      have hgk : (g : ℤ) * (k : ℤ) = (p : ℤ) - 1 := by have : g * k = p - 1 := hk.symm; omega
      exact (hgk ▸ hcop_p1 : IsCoprime ((p : ℤ) ^ N) ((g : ℤ) * (k : ℤ))).of_mul_right_left
    exact ⟨fun hd ↦ hcop_g.dvd_of_dvd_mul_left (dvd_neg.mp (by rw [← neg_mul, ← hsub]; exact dvd_mul_of_dvd_right hd _)),
      fun hd ↦ hcop_p1.dvd_of_dvd_mul_left (by rw [hsub]; exact dvd_mul_of_dvd_right hd _)⟩

end GaussCircularity

section FrobeniusTwist

variable {K : Type*} [Field K]

/-- Entrywise Frobenius twist of a square matrix over a field of characteristic `p`. -/
@[expose] def frobTwistMatrix (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  A.map (frobenius K p)

/-- **Frobenius-twist triviality on Jordan blocks (`COD-340`)**: `frobenius K p` fixes the
standard-basis matrix of `jordanBlock K d` identically, since every entry is `0` or `1`. -/
theorem frobTwist_jordanBlock_matrix (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    frobTwistMatrix p
        (LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d)) (jordanBlock K d)) =
      LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d)) (jordanBlock K d) := by
  ext i j
  simp only [frobTwistMatrix, Matrix.map_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  change frobenius K p (jordanBlock K d (Pi.single j 1) i) = jordanBlock K d (Pi.single j 1) i
  have hentry : jordanBlock K d (Pi.single j (1 : K)) i = 0 ∨
      jordanBlock K d (Pi.single j (1 : K)) i = 1 := by
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
      LinearMap.pi_apply]
    by_cases h1 : i = j
    · subst h1; by_cases hlt : i.1 + 1 < d
      · simp [hlt, Pi.single_eq_of_ne (show (⟨i.1 + 1, hlt⟩ : Fin d) ≠ i from fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      · simp [hlt]
    · simp only [Pi.single_eq_of_ne h1, zero_add]
      by_cases hlt : i.1 + 1 < d
      · simp only [hlt, ↓reduceDIte, LinearMap.proj_apply]
        by_cases h2 : (⟨i.1 + 1, hlt⟩ : Fin d) = j <;> simp [h2, Pi.single_eq_of_ne]
      · simp [hlt]
  rcases hentry with h0 | h1 <;> simp [h0, h1]

/-- Corollary: Frobenius twisting `jordanBlock K d` preserves `blockCount`. -/
theorem blockCount_frobTwist_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (d c : ℕ) :
    blockCount
        (Matrix.toLin (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d))
          (frobTwistMatrix p
            (LinearMap.toMatrix (Pi.basisFun K (Fin d)) (Pi.basisFun K (Fin d))
              (jordanBlock K d)))) c =
      blockCount (jordanBlock K d) c := by
  rw [frobTwist_jordanBlock_matrix p d, Matrix.toLin_toMatrix]

/-- **Frobenius-twist triviality on any direct sum of Jordan blocks (`COD-340`)**. -/
theorem blockCount_frobTwist_piMap_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p]
    {t : ℕ} (a : Fin t → ℕ) (c : ℕ) :
    blockCount
        (LinearMap.piMap fun j : Fin t ↦
          Matrix.toLin (Pi.basisFun K (Fin (a j))) (Pi.basisFun K (Fin (a j)))
            (frobTwistMatrix p
              (LinearMap.toMatrix (Pi.basisFun K (Fin (a j))) (Pi.basisFun K (Fin (a j)))
                (jordanBlock K (a j))))) c =
      blockCount (LinearMap.piMap fun j : Fin t ↦ jordanBlock K (a j)) c := by
  rw [blockCount_piMap, blockCount_piMap]
  exact Finset.sum_congr rfl fun j _ ↦ blockCount_frobTwist_jordanBlock p (a j) c

end FrobeniusTwist

end

end OddPBarriers
