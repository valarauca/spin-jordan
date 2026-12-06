module

public import JordanCore.Defs
public import JordanCore.Exterior
public import JordanCore.Layers
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.Orbit
import JordanCore.TensorJordan
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Semisimplification Barriers: B1, B10, and B13

Formalizes Barriers **B1** (semisimplification non-descent of `Λ^p`), **B10** (blindness below
degree `p`), and **B13** (bottom-layer functor `Φ` fails to commute with `Λ^p`) on top of
`JordanCore.{Exterior, Orbit, Layers, TensorJordan}`:
* `b10_ext_jordanBlock_prime_blockCount`, `b10_ext_jordanBlock_prime_inIp`,
  `inIp_tensor_extMap_jordanBlock_prime`: `Λ^r(J_p) ≅ (C(p, r) / p) · J_p ∈ I_p` for `0 < r < p`.
* `b1_ext_top_jordanBlock`, `b1_parity_failure_char3`: `J_p ∈ I_p` yet `Λ^p(J_p) ≅ J_1 ∉ I_p`;
  in char `3`, `J_2 ⊕ J_3 ≡ J_2 (mod I_3)` yet `Λ^3(J_2 ⊕ J_3)` has `n_1 = 1`.
* `b10_blindness_below_p`: adjoining `J_p` preserves `Λ^r mod I_p` for `r < p` while forcing
  `Λ^ev(f ⊕ J_p) ≅ Λ^odd(f ⊕ J_p)`.
* `b13_bottomLayer_jordanBlock_zero`, `b13_bottomLayer_ext_pos`: `Φ(J_{p s}) = 0` yet
  `dim F_1(Λ^p(J_{p s})) ≥ s > 0`.
-/

namespace OddPBarriers

open Module JordanCore

private def setPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    Equiv.Perm (Set.powersetCard (Fin n) r) where
  toFun S := ⟨S.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective, S.2]⟩
  invFun S := ⟨S.1.image σ.symm, by rw [Finset.card_image_of_injective _ σ.symm.injective, S.2]⟩
  left_inv S := Subtype.ext <| by
    rw [Finset.image_image]; convert Finset.image_id; ext x; exact σ.symm_apply_apply x
  right_inv S := Subtype.ext <| by
    rw [Finset.image_image]; convert Finset.image_id; ext x; exact σ.apply_symm_apply x

private lemma setPerm_pow_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (r t : ℕ)
    (S : Set.powersetCard (Fin n) r) :
    ((setPerm σ r ^ t) S).1 = S.1.image (σ ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((setPerm σ r ^ t) S).1.image σ = _
    rw [ih, Finset.image_image, pow_succ']; rfl

private lemma exists_sign_extMap_permOp_basis {K : Type*} [Field K] {n r : ℕ}
    (σ : Equiv.Perm (Fin n)) (S : Set.powersetCard (Fin n) r) :
    ∃ ε : ℤˣ, extMap r (permOp K σ) ((Pi.basisFun K (Fin n)).exteriorPower r S) =
      ((ε : ℤ) : K) • (Pi.basisFun K (Fin n)).exteriorPower r (setPerm σ r S) := by
  let b := Pi.basisFun K (Fin n)
  let T := setPerm σ r S
  let eS := S.1.orderIsoOfFin S.2
  let eT := T.1.orderIsoOfFin T.2
  let eImg : S.1 ≃ T.1 :=
    { toFun := fun x ↦ ⟨σ x.1, Finset.mem_image_of_mem σ x.2⟩
      invFun := fun y ↦ ⟨σ.symm y.1, by
        rcases Finset.mem_image.mp y.2 with ⟨a, ha, hay⟩
        rwa [← hay, σ.symm_apply_apply]⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
  let π : Equiv.Perm (Fin r) := eS.toEquiv.trans (eImg.trans eT.toEquiv.symm)
  refine ⟨Equiv.Perm.sign π, ?_⟩
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, extMap, exteriorPower.map_apply_ιMulti]
  have hfun : (permOp K σ ∘ (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm S))) =
      (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm T)) ∘ π := funext fun j ↦ by
    simp only [Function.comp_apply, b, Pi.basisFun_apply, permOp_single]
    congr 1
    have h1 : (eT (π j) : Fin n) = σ (eS j : Fin n) := by
      simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
    simpa only [Set.powersetCard.ofFinEmbEquiv_symm_apply, eS, eT,
      Finset.coe_orderIsoOfFin_apply] using h1.symm
  rw [hfun, (exteriorPower.ιMulti K r).map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K]

private lemma blockCount_extMap_permOp {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {k n r : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : σ ^ (p ^ k) = 1) (d : ℕ) :
    d * blockCount (extMap r (permOp K σ)) d =
      (Finset.univ.filter fun S : Set.powersetCard (Fin n) r ↦
        0 < d ∧ (setPerm σ r ^ d) S = S ∧
          ∀ t : Fin d, 0 < t.1 → (setPerm σ r ^ t.1) S ≠ S).card := by
  classical
  let B := (Pi.basisFun K (Fin n)).exteriorPower r
  let e := B.equivFun
  let M : Module.End K (Set.powersetCard (Fin n) r → K) :=
    e.toLinearMap.comp ((extMap r (permOp K σ)).comp e.symm.toLinearMap)
  have he : ∀ x, e (extMap r (permOp K σ) x) = M (e x) := fun x ↦ by simp [M]
  have hM_pow : M ^ (p ^ k) = 1 := by
    have hpow : ∀ m x, (M ^ m) (e x) = e ((extMap r (permOp K σ) ^ m) x) := fun m ↦ by
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, he]
    refine LinearMap.ext fun v ↦ ?_
    rw [← e.apply_symm_apply v, hpow (p ^ k), extMap_pow, permOp_pow, hσ, permOp_one, extMap_one,
      Module.End.one_apply, Module.End.one_apply]
  have hset_pow : setPerm σ r ^ (p ^ k) = 1 := Equiv.ext fun S ↦ Subtype.ext <| by
    rw [setPerm_pow_val, hσ]; simp
  choose ε hε using fun S ↦ exists_sign_extMap_permOp_basis (K := K) σ S
  have hc_ne : ∀ S, (((ε S : ℤ) : K)) ≠ 0 := fun S ↦ by
    rcases Int.units_eq_one_or (ε S) with h | h <;> simp [h]
  have hM_single : ∀ S, M (Pi.single S 1) = (((ε S : ℤ) : K)) • Pi.single (setPerm σ r S) 1 := by
    intro S
    have hB : e.symm (Pi.single S (1 : K)) = B S := by
      apply e.injective; rw [e.apply_symm_apply]; funext T
      simp [e, B, Module.Basis.equivFun_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
    have hBS : e (B (setPerm σ r S)) = Pi.single (setPerm σ r S) 1 := by
      funext T
      simp [e, B, Module.Basis.equivFun_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
    change e (extMap r (permOp K σ) (e.symm (Pi.single S 1))) = _
    rw [hB, hε S, map_smul, hBS]
  rw [blockCount_conj _ M e he d]
  exact blockCount_monomial_perm p k (setPerm σ r) hset_pow M hM_pow
    (fun S ↦ ((ε S : ℤ) : K)) hc_ne hM_single d

private lemma exists_equiv_jordanBlock_permCyc {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (k : ℕ) :
    ∃ e : (Fin (p ^ k) → K) ≃ₗ[K] (Fin (p ^ k) → K),
      ∀ v, e (jordanBlock K (p ^ k) v) =
        permOp K (cycPerm (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)) (e v) := by
  have hp : p.Prime := Fact.out
  have hq_pos : 0 < p ^ k := pow_pos hp.pos k
  haveI : NeZero (p ^ k) := ⟨hq_pos.ne'⟩
  let eqv : Fin (p ^ k) ≃ ZMod (p ^ k) :=
    { toFun := fun i ↦ (i.1 : ZMod (p ^ k))
      invFun := fun a ↦ ⟨a.val, a.val_lt⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2)
      right_inv := ZMod.natCast_zmod_val }
  let e2 : (ZMod (p ^ k) → K) ≃ₗ[K] (Fin (p ^ k) → K) :=
    { toFun := fun w i ↦ w (eqv i)
      invFun := fun v a ↦ v (eqv.symm a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ funext fun a ↦ congrArg w (eqv.apply_symm_apply a)
      right_inv := fun v ↦ funext fun i ↦ congrArg v (eqv.symm_apply_apply i) }
  have he2 : ∀ w, e2 (cycOp K (p ^ k) w) = permOp K (cycPerm (p ^ k) hq_pos) (e2 w) := by
    intro w; funext i
    change w ((i.1 : ZMod (p ^ k)) - 1) = w (((cycPerm (p ^ k) hq_pos).symm i).1 : ZMod (p ^ k))
    congr 1; rw [cycPerm_symm_val hq_pos]
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0, hi0, Nat.cast_zero, zero_sub]
      symm; exact eq_neg_of_add_eq_zero_left <| by
        rw [← Nat.cast_one (R := ZMod (p ^ k)), ← Nat.cast_add, Nat.sub_add_cancel hq_pos,
          ZMod.natCast_self]
    · rw [if_neg hi0, Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]
  exact ⟨(cycOpEquiv K p k).trans e2, fun v ↦ by
    simp only [LinearEquiv.trans_apply, cycOpEquiv_map, he2]⟩

public section

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **Barrier B10 core**: for prime `p` in characteristic `p` and `0 < r < p`,
`Λ^r(J_p)` is a direct sum of `C(p, r) / p` copies of `J_p`. -/
theorem b10_ext_jordanBlock_prime_blockCount (p : ℕ) [Fact p.Prime] [CharP K p]
    {r : ℕ} (hr0 : 0 < r) (hrp : r < p) (d : ℕ) :
    blockCount (extMap r (jordanBlock K p)) d = if d = p then p.choose r / p else 0 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨eJ, heJ⟩ := exists_equiv_jordanBlock_permCyc (K := K) p 1
  have hcast : ∀ {n : ℕ} (h : n = p ^ 1),
      blockCount (extMap r (jordanBlock K n)) d =
        blockCount (extMap r (permOp K (cycPerm (p ^ 1) (pow_pos hp.pos 1)))) d := by
    rintro _ rfl; exact blockCount_extMap_conj eJ heJ r d
  rw [hcast (pow_one p).symm]
  let σ := cycPerm (p ^ 1) (pow_pos hp.pos 1)
  have hσp : σ ^ (p ^ 1) = 1 := cycPerm_pow_self _ _
  have hfree : ∀ (S : Set.powersetCard (Fin (p ^ 1)) r) (t : ℕ),
      0 < t → t < p → (setPerm σ r ^ t) S ≠ S := fun S t ht0 htp hfix ↦ by
    have hS1 : S.1.image (σ ^ t) = S.1 := (setPerm_pow_val σ r t S).symm.trans (congrArg Subtype.val hfix)
    have hstep : ∀ k (x : Fin (p ^ 1)), x ∈ S.1 → (σ ^ (k * t)) x ∈ S.1 := fun k ↦ by
      induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx; rw [Nat.succ_mul, add_comm, pow_add, Equiv.Perm.mul_apply]
        rw [← hS1]; exact Finset.mem_image_of_mem _ (ih x hx)
    obtain ⟨a, ha⟩ := exists_mul_mod_prime_eq_one hp ht0 htp
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [S.2]; exact hr0)
    have hall : ∀ y : Fin (p ^ 1), y ∈ S.1 := fun y ↦ by
      have hm := hstep (((y.1 + p - x₀.1) % p) * a) x₀ hx₀
      have hpow_eq : (σ ^ ((((y.1 + p - x₀.1) % p) * a) * t)) x₀ = y := by
        apply Fin.ext; rw [cycPerm_pow, pow_one]
        have hxlt : x₀.1 < p := by simpa [pow_one] using x₀.2
        have hylt : y.1 < p := by simpa [pow_one] using y.2
        have hmod : (((y.1 + p - x₀.1) % p) * a * t) % p = (y.1 + p - x₀.1) % p := by
          rw [mul_assoc, Nat.mul_mod, ha, mul_one, Nat.mod_mod]
        rw [Nat.add_mod, hmod, ← Nat.add_mod,
          show x₀.1 + (y.1 + p - x₀.1) = y.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
      rwa [hpow_eq] at hm
    have hcard : S.1.card = p := by
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin, pow_one]
    rw [S.2] at hcard; omega
  have hmul := blockCount_extMap_permOp (K := K) p (k := 1) (r := r) σ hσp d
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp [hp.ne_zero]
  · by_cases hdp : d = p
    · subst hdp; simp only [↓reduceIte]
      have hfilt : (Finset.univ.filter fun S : Set.powersetCard (Fin (p ^ 1)) r ↦
          0 < p ∧ (setPerm σ r ^ p) S = S ∧
            ∀ t : Fin p, 0 < t.1 → (setPerm σ r ^ t.1) S ≠ S) = Finset.univ := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨hp.pos, ?_, fun t ht ↦ hfree S t.1 ht t.2⟩
        exact Subtype.ext <| by rw [setPerm_pow_val, show σ ^ p = 1 by simpa using hσp]; simp
      rw [hfilt, Finset.card_univ, Fintype.card_eq_nat_card, Set.powersetCard.card,
        ← Fintype.card_eq_nat_card, Fintype.card_fin, pow_one] at hmul
      rw [← hmul, Nat.mul_div_cancel_left _ hp.pos]
    · simp only [hdp, ↓reduceIte]
      have hemp : (Finset.univ.filter fun S : Set.powersetCard (Fin (p ^ 1)) r ↦
          0 < d ∧ (setPerm σ r ^ d) S = S ∧
            ∀ t : Fin d, 0 < t.1 → (setPerm σ r ^ t.1) S ≠ S) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun S _ ⟨_, hfix, hmin⟩ ↦ ?_
        rcases lt_or_gt_of_ne hdp with hlt | hgt
        · exact hfree S d hd0 hlt hfix
        · exact hmin ⟨p, hgt⟩ hp.pos (Subtype.ext <| by
            rw [setPerm_pow_val, show σ ^ p = 1 by simpa using hσp]; simp)
      rw [hemp, Finset.card_empty] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hd0.ne'

/-- In characteristic `p`, `Λ^r(J_p) ∈ I_p` for every `0 < r < p`. -/
theorem b10_ext_jordanBlock_prime_inIp (p : ℕ) [Fact p.Prime] [CharP K p]
    {r : ℕ} (hr0 : 0 < r) (hrp : r < p) :
    InIp p (extMap r (jordanBlock K p)) := fun c hc ↦ by
  rw [b10_ext_jordanBlock_prime_blockCount p hr0 hrp c, if_neg fun h ↦ hc (h ▸ dvd_refl p)]

/-- In characteristic `p`, `f ⊗ Λ^r(J_p) ∈ I_p` for any unipotent `f` and `0 < r < p`. -/
theorem inIp_tensor_extMap_jordanBlock_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f)
    {r : ℕ} (hr0 : 0 < r) (hrp : r < p) :
    InIp p (TensorProduct.map f (extMap r (jordanBlock K p))) :=
  inIp_tensor_right p hf (isUnipotent_extMap (isUnipotent_jordanBlock K p) r)
    (b10_ext_jordanBlock_prime_inIp p hr0 hrp)

/-- **Barrier B1 (Part 1)**: for every prime `p` and field `K`, `J_p ∈ I_p` (`sdim_p = 0`), yet
`Λ^p(J_p) ≅ J_1 ∉ I_p` (`sdim_p = 1`). -/
theorem b1_ext_top_jordanBlock (p : ℕ) [Fact p.Prime] :
    InIp p (jordanBlock K p) ∧
      ¬ InIp p (extMap p (jordanBlock K p)) ∧
      blockCount (extMap p (jordanBlock K p)) 1 = 1 ∧
      sdim p (jordanBlock K p) = 0 ∧
      sdim p (extMap p (jordanBlock K p)) = 1 := by
  have hp : p.Prime := Fact.out
  have h1 : blockCount (extMap p (jordanBlock K p)) 1 = 1 := by
    have h := blockCount_extMap_finrank (isUnipotent_jordanBlock K p) 1
    rwa [finrank_fin_fun, if_pos rfl] at h
  have hInIp : InIp p (jordanBlock K p) := fun c hc ↦ by
    rw [blockCount_jordanBlock K hp.pos c, if_neg fun h ↦ hc (h ▸ dvd_refl p)]
  refine ⟨hInIp, fun hIp ↦ by have := hIp 1 hp.not_dvd_one; omega, h1,
    sdim_eq_zero_of_inIp p hInIp, ?_⟩
  rw [sdim, exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_self, Finset.Icc_self,
    Finset.sum_singleton, h1]; simp

/-- **Barrier B1 (Part 2, char 3 parity failure)**: `J_2 ⊕ J_3 ≡ J_2 (mod I_3)` and `Λ^3(J_2) = 0`,
yet `Λ^3(J_2 ⊕ J_3)` has `n_1 = 1`, violating both `SameModIp` and even-block parity `ε = 0`. -/
theorem b1_parity_failure_char3 [CharP K 3] :
    let f := jordanBlock K 2
    let g := LinearMap.prodMap (jordanBlock K 2) (jordanBlock K 3)
    SameModIp 3 g f ∧
      (∀ d, blockCount (extMap 3 f) d = 0) ∧
      blockCount (extMap 3 g) 1 = 1 ∧
      ¬ SameModIp 3 (extMap 3 g) (extMap 3 f) ∧
      ¬ HasParity 3 (extMap 3 g) 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro f g
  have hsame : SameModIp 3 g f := fun c hc ↦ by
    rw [blockCount_prodMap, blockCount_jordanBlock K (by decide : 0 < 3) c,
      if_neg fun h ↦ hc (h ▸ dvd_refl 3), add_zero]
  have hzero : ∀ d, blockCount (extMap 3 f) d = 0 := fun d ↦
    blockCount_extMap_of_finrank_lt f (by rw [finrank_fin_fun]; decide) d
  have hJ2 := isUnipotent_jordanBlock K 2
  have hJ3 := isUnipotent_jordanBlock K 3
  have h1 : blockCount (extMap 3 g) 1 = 1 := by
    rw [blockCount_extMap_prodMap, Fin.sum_univ_four]
    have ht0 : blockCount (TensorProduct.map (extMap 0 (jordanBlock K 2))
        (extMap 3 (jordanBlock K 3))) 1 = 1 := by
      rw [extMap_zero, blockCount_tensor_id_left, exteriorPower.finrank_eq, finrank_fin_fun,
        Nat.choose_zero_right, one_mul]
      exact (b1_ext_top_jordanBlock (K := K) 3).2.2.1
    have ht1 : blockCount (TensorProduct.map (extMap 1 (jordanBlock K 2))
        (extMap 2 (jordanBlock K 3))) 1 = 0 :=
      inIp_tensor_extMap_jordanBlock_prime 3 (isUnipotent_extMap hJ2 1) (by decide) (by decide) 1 (by decide)
    have ht2 : blockCount (TensorProduct.map (extMap 2 (jordanBlock K 2))
        (extMap 1 (jordanBlock K 3))) 1 = 0 :=
      inIp_tensor_extMap_jordanBlock_prime 3 (isUnipotent_extMap hJ2 2) (by decide) (by decide) 1 (by decide)
    have ht3 : blockCount (TensorProduct.map (extMap 3 (jordanBlock K 2))
        (extMap 0 (jordanBlock K 3))) 1 = 0 := by
      rw [extMap_zero, blockCount_tensor_id_right, hzero 1, mul_zero]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_last, Nat.reduceSub]
    rw [ht0, ht1, ht2, ht3]
  refine ⟨hsame, hzero, h1, fun h ↦ by have := h 1 (by decide); rw [h1, hzero 1] at this; omega,
    fun h ↦ one_ne_zero (by simpa using h 1 (by decide) (by rw [h1]; decide) : (1 : ZMod 2) = 0)⟩

/-- **Barrier B10**: for any odd prime `p` in characteristic `p` and unipotent `f`, adjoining `J_p`
preserves `Λ^r mod I_p` for all `r < p`, yet forces `Λ^ev(f ⊕ J_p) ≅ Λ^odd(f ⊕ J_p)`. -/
theorem b10_blindness_below_p (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) :
    let X := LinearMap.prodMap f (jordanBlock K p)
    SameModIp p X f ∧
      (∀ r < p, SameModIp p (extMap r X) (extMap r f)) ∧
      (∀ d, blockCount (extEven X) d = blockCount (extOdd X) d) ∧
      SameModIp p (extEven X) (extOdd X) ∧
      sdim p (extEven X) = sdim p (extOdd X) := by
  have hp : p.Prime := Fact.out
  have hJp := isUnipotent_jordanBlock K p
  intro X
  have hsameX : SameModIp p X f := fun c hc ↦ by
    rw [blockCount_prodMap, blockCount_jordanBlock K hp.pos c,
      if_neg fun h ↦ hc (h ▸ dvd_refl p), add_zero]
  have hbelow : ∀ r < p, SameModIp p (extMap r X) (extMap r f) := fun r hr c hc ↦ by
    rw [blockCount_extMap_prodMap, Finset.sum_eq_single (⟨r, by omega⟩ : Fin (r + 1))]
    · change blockCount (TensorProduct.map (extMap r f) (extMap (r - r) (jordanBlock K p))) c = _
      rw [Nat.sub_self, extMap_zero, blockCount_tensor_id_right, exteriorPower.finrank_eq,
        Nat.choose_zero_right, one_mul]
    · intro i _ hi
      have hne : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
      exact inIp_tensor_extMap_jordanBlock_prime p (isUnipotent_extMap hf i.1)
        (by have := i.2; omega) (by omega) c hc
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have heq : ∀ d, blockCount (extEven X) d = blockCount (extOdd X) d :=
    blockCount_extEven_prodMap_eq_extOdd_of_odd_finrank hf hJp
      (by rw [finrank_fin_fun]; exact hp.odd_of_ne_two hp2)
  have hX_unip := isUnipotent_prodMap hf hJp
  exact ⟨hsameX, hbelow, heq, fun c _ ↦ heq c,
    sdim_eq_of_sameModIp p (isUnipotent_extEven hX_unip) (isUnipotent_extOdd hX_unip)
      fun c _ ↦ heq c⟩

/-- **Barrier B13 (Part 1)**: for `s = p^i` and `n = p * s`, the bottom-layer functor `Φ` vanishes
on `J_n` for all `1 ≤ c ≤ p - 1`. -/
theorem b13_bottomLayer_jordanBlock_zero (p : ℕ) [Fact p.Prime] [CharP K p] (i : ℕ)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p - 1) :
    let s := p ^ i
    let D := (jordanBlock K (p * s)) ^ s - 1
    finrank K (BottomLayer D c) = 0 := by
  have hp : p.Prime := Fact.out
  dsimp only; set s := p ^ i; set D := (jordanBlock K (p * s)) ^ s - 1
  have hD : D = shift K (p * s) ^ s := by
    have h := sub_one_pow_prime_pow p (jordanBlock K (p * s)) i
    rw [jordanBlock_sub_one] at h; exact h.symm
  rw [(bottomLayerEquiv D (shift K (p * s) ^ s) (LinearEquiv.refl K _)
        (fun v ↦ by simp [hD]) c).finrank_eq,
    (bottomLayerJordanBlockEquiv (p * s) s c).finrank_eq, finrank_fin_fun]
  have h1 : (c + 1) * s ≤ p * s := Nat.mul_le_mul_right s (by omega)
  have h2 : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (by omega)
  have h3 : (c + 1) * s = c * s + s := by ring
  omega

/-- **Barrier B13 (Part 2)**: for any odd prime `p` in characteristic `p`, `s = p^i`, `n = p * s`,
`dim F_1(Λ^p(J_n)) ≥ s > 0`, even though `Φ(J_n) = 0`. -/
theorem b13_bottomLayer_ext_pos (p : ℕ) [Fact p.Prime] [CharP K p] (_hp2 : p ≠ 2) (i : ℕ) :
    let s := p ^ i
    let D_ext := (extMap p (jordanBlock K (p * s))) ^ s - 1
    s ≤ finrank K (BottomLayer D_ext 1) ∧ 0 < finrank K (BottomLayer D_ext 1) := by
  classical
  have hp : p.Prime := Fact.out
  dsimp only; set s := p ^ i
  have hs_pos : 0 < s := pow_pos hp.pos i
  rw [finrank_bottomLayer_eq_blockCount _ le_rfl]
  have hrew : ∀ m, m = p ^ (i + 1) →
      blockCount ((extMap p (jordanBlock K m)) ^ s) 1 =
        blockCount ((extMap p (jordanBlock K (p ^ (i + 1)))) ^ s) 1 := by rintro _ rfl; rfl
  rw [hrew (p * s) (pow_succ' p i).symm]
  obtain ⟨eJ, heJ⟩ := exists_equiv_jordanBlock_permCyc (K := K) p (i + 1)
  have hn_pos : 0 < p ^ (i + 1) := pow_pos hp.pos (i + 1)
  let σ : Equiv.Perm (Fin (p ^ (i + 1))) := cycPerm (p ^ (i + 1)) hn_pos ^ s
  have hσp : σ ^ (p ^ 1) = 1 := by
    rw [pow_one, ← pow_mul, show s * p = p ^ (i + 1) by rw [mul_comm, ← pow_succ']]
    exact cycPerm_pow_self _ _
  have heJ_s : ∀ v, eJ ((jordanBlock K (p ^ (i + 1)) ^ s) v) = permOp K σ (eJ v) := by
    have hgen : ∀ k v, eJ ((jordanBlock K (p ^ (i + 1)) ^ k) v) =
        permOp K (cycPerm (p ^ (i + 1)) hn_pos ^ k) (eJ v) := fun k ↦ by
      induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v; rw [pow_succ', Module.End.mul_apply, ih, heJ, pow_succ', permOp_mul]; rfl
    exact hgen s
  rw [extMap_pow, blockCount_extMap_conj eJ heJ_s p 1]
  have hmul := blockCount_extMap_permOp (K := K) p (k := 1) (r := p) σ hσp 1
  rw [one_mul] at hmul; rw [hmul]
  let cosetFun (a : Fin s) (j : Fin p) : Fin (p ^ (i + 1)) :=
    ⟨a.1 + j.1 * s, by
      have : (j.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s j.2
      have : p * s = p ^ (i + 1) := (pow_succ' p i).symm
      nlinarith [a.2]⟩
  have hcoset_inj : ∀ a : Fin s, Function.Injective (cosetFun a) := fun a j₁ j₂ h ↦ by
    have hv : a.1 + j₁.1 * s = a.1 + j₂.1 * s := congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hs_pos (by omega))
  let C (a : Fin s) : Set.powersetCard (Fin (p ^ (i + 1))) p :=
    ⟨Finset.univ.image (cosetFun a), by
      rw [Finset.card_image_of_injective _ (hcoset_inj a), Finset.card_univ, Fintype.card_fin]⟩
  have hC_inj : Function.Injective C := fun a₁ a₂ h ↦ by
    have hmem : cosetFun a₁ ⟨0, hp.pos⟩ ∈ (C a₂).1 :=
      (congrArg Subtype.val h) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hv : a₂.1 + j.1 * s = a₁.1 := by simpa [cosetFun] using congrArg Fin.val hj
    have hj0 : j.1 = 0 := by
      by_contra hnz
      have := Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero hnz); linarith [a₁.2]
    exact Fin.ext (by rw [hj0, zero_mul, add_zero] at hv; exact hv.symm)
  have hstep : ∀ (a : Fin s) (j : Fin p), σ (cosetFun a j) = cosetFun a ⟨(j.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ := by
    intro a j; apply Fin.ext; rw [cycPerm_pow]; dsimp [cosetFun]
    have hps : p ^ (i + 1) = p * s := pow_succ' p i
    by_cases hj : j.1 + 1 = p
    · rw [hj, Nat.mod_self, zero_mul, add_zero, hps,
        show a.1 + j.1 * s + s = a.1 + p * s by nlinarith, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by nlinarith [a.2, hp.one_lt])]
    · have hlt : j.1 + 1 < p := by omega
      rw [Nat.mod_eq_of_lt hlt, show a.1 + j.1 * s + s = a.1 + (j.1 + 1) * s by ring,
        Nat.mod_eq_of_lt (by rw [hps]; nlinarith [a.2])]
  have hC_fix : ∀ a : Fin s, setPerm σ p (C a) = C a := fun a ↦ Subtype.ext <| by
    ext x; simp only [setPerm, Equiv.coe_fn_mk, C, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨⟨(j.1 + 1) % p, Nat.mod_lt _ hp.pos⟩, (hstep a j).symm⟩
    · rintro ⟨j, rfl⟩
      let j' : Fin p := ⟨(j.1 + p - 1) % p, Nat.mod_lt _ hp.pos⟩
      refine ⟨cosetFun a j', ⟨j', rfl⟩, ?_⟩
      rw [hstep a j']; congr 1; apply Fin.ext; dsimp [j']
      by_cases hj0 : j.1 = 0
      · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.sub_add_cancel hp.pos, Nat.mod_self]
      · rw [show j.1 + p - 1 = (j.1 - 1) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j.1 - 1 < p), Nat.sub_add_cancel (by omega : 1 ≤ j.1),
          Nat.mod_eq_of_lt j.2]
  have hle : s ≤ (Finset.univ.filter fun S : Set.powersetCard (Fin (p ^ (i + 1))) p ↦
      0 < 1 ∧ (setPerm σ p ^ 1) S = S ∧ ∀ t : Fin 1, 0 < t.1 → (setPerm σ p ^ t.1) S ≠ S).card := by
    calc s = (Finset.univ.image C).card := by
            rw [Finset.card_image_of_injective _ hC_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card fun S hS ↦ by
            rcases Finset.mem_image.mp hS with ⟨a, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pos, by simpa using hC_fix a,
              fun t ht ↦ by omega⟩
  exact ⟨hle, lt_of_lt_of_le hs_pos hle⟩

end

end OddPBarriers
