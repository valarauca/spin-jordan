module

public import JordanCore.KrullSchmidt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

set_option linter.style.header false

/-! # JordanCore.Exterior
Characteristic-free exterior-power toolkit: `extMap`, `ExtEven`/`ExtOdd`, `extProdEquiv`,
Hodge/dual equivalences, contractions, odd-prime `normWedgeLift`, Clifford contraction
intertwining, `derivationExt`, Gysin exact sequence, and half-spin separation utilities. -/

namespace JordanCore

open Module
open scoped TensorProduct

section PrivateHelpers
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private lemma sum_fin_subtype_eq_filter {n : ℕ} (P : ℕ → Prop) [DecidablePred P] {α : Type*} [AddCommMonoid α] (F : ℕ → α) :
    (∑ r : {r : Fin (n + 1) // P r.1}, F r.1.1) = ∑ r ∈ (Finset.range (n + 1)).filter P, F r :=
  Finset.sum_bij (fun r _ ↦ r.1.1) (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.1.2, r.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
    (fun k hk ↦ ⟨⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma isUnipotent_of_surjective {f : Module.End K M} {g : Module.End K N}
    (φ : M →ₗ[K] N) (hsurj : Function.Surjective φ) (hφ : ∀ x, φ (f x) = g (φ x)) (hf : IsUnipotent f) : IsUnipotent g := by
  obtain ⟨k, hk⟩ := hf
  have hpow : ∀ t x, φ (((f - 1) ^ t) x) = ((g - 1) ^ t) (φ x) := fun t ↦ by
    induction t with | zero => intro _; rfl | succ t ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; simp [hφ, ih]
  exact ⟨k, LinearMap.ext fun y ↦ by obtain ⟨x, rfl⟩ := hsurj y; rw [← hpow, hk]; simp⟩

private lemma add_pow_prime_end (p : ℕ) [Fact p.Prime] [CharP K p] {V : Type*} [AddCommGroup V] [Module K V]
    {A B : Module.End K V} (h : Commute A B) : (A + B) ^ p = A ^ p + B ^ p := by
  by_cases hV : Subsingleton V
  · exact Subsingleton.elim _ _
  · haveI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV; obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hinj : Function.Injective (algebraMap K (Module.End K V)) := fun a b hab ↦ sub_eq_zero.mp <|
      (smul_eq_zero.mp (by have h1 := LinearMap.congr_fun hab v; simp only [Module.algebraMap_end_apply] at h1; rw [sub_smul, h1, sub_self])).resolve_right hv
    haveI : CharP (Module.End K V) p := charP_of_injective_ringHom hinj p; exact add_pow_char_of_commute p h

private lemma sub_one_pow_pred_eq_sum {V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (A : Module.End (ZMod p) V) :
    (A - 1) ^ (p - 1) = ∑ k ∈ Finset.range p, A ^ k := by
  let X : Polynomial (ZMod p) := Polynomial.X
  have hne : X - 1 ≠ 0 := fun h ↦ by have := congrArg (Polynomial.eval 0) h; simp [X] at this
  have hpoly : (X - 1) ^ (p - 1) = ∑ k ∈ Finset.range p, X ^ k := mul_right_cancel₀ hne <| by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, sub_pow_char, one_pow, geom_sum_mul]
  simpa [X] using congrArg (Polynomial.aeval A) hpoly

private lemma update_comp_succAbove {r : ℕ} {α : Type*} (v : Fin (r + 1) → α) {i k : Fin (r + 1)} {j : Fin r} (hj : i.succAbove j = k) (z : α) :
    Function.update v k z ∘ i.succAbove = Function.update (v ∘ i.succAbove) j z := funext fun t ↦
  if htj : t = j then (by subst htj; simp [hj])
  else (by simp [Function.update_of_ne (show i.succAbove t ≠ k by rw [← hj]; exact fun h ↦ htj (Fin.succAbove_right_injective h)), Function.update_of_ne htj])
private lemma update_comp_succAbove_self {r : ℕ} {α : Type*} (v : Fin (r + 1) → α) (i : Fin (r + 1)) (z : α) :
    Function.update v i z ∘ i.succAbove = v ∘ i.succAbove := funext fun j ↦ Function.update_of_ne (Fin.succAbove_ne i j) _ _

private lemma shift_single (K : Type*) [Field K] {d : ℕ} (i : Fin d) :
    shift K d (Pi.single i (1 : K)) = if h : 1 ≤ i.1 then Pi.single ⟨i.1 - 1, by omega⟩ 1 else 0 := funext fun j ↦ by
  have := i.2; have := j.2; rw [shift_apply_val]
  by_cases hi : 1 ≤ i.1 <;> by_cases hj : j.1 + 1 < d <;>
    (simp only [hi, hj, ↓reduceDIte, Pi.single_apply, Pi.zero_apply, Fin.ext_iff, Fin.val_mk]; split_ifs <;> first | rfl | omega)

private lemma append_one_cast {α : Type*} {r : ℕ} (a : α) (u : Fin r → α) :
    Fin.append (fun _ : Fin 1 ↦ a) u ∘ Fin.cast (Nat.add_comm 1 r).symm = Fin.cons a u := funext <| Fin.cases
  (by change Fin.append _ _ (Fin.cast (Nat.add_comm 1 r).symm 0) = a
      rw [show Fin.cast (Nat.add_comm 1 r).symm 0 = Fin.castAdd r (0 : Fin 1) from Fin.ext rfl, Fin.append_left])
  (fun j ↦ by change Fin.append _ _ (Fin.cast (Nat.add_comm 1 r).symm j.succ) = u j
              rw [show Fin.cast (Nat.add_comm 1 r).symm j.succ = Fin.natAdd 1 j from Fin.ext (by simp [Nat.add_comm]), Fin.append_right])

private lemma exteriorPower_map_wedge (g : M →ₗ[K] N) (r s : ℕ) (x : ⋀[K]^r M) (y : ⋀[K]^s M) :
    exteriorPower.map (r + s) g (exteriorPower.wedge K M r s x y) = exteriorPower.wedge K N r s (exteriorPower.map r g x) (exteriorPower.map s g y) :=
  Subtype.ext (by simp [exteriorPower.wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul])

private noncomputable def extProdSummand (K M N : Type*) [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (r : ℕ) (i : Fin (r + 1)) :
    (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N) →ₗ[K] (⋀[K]^r (M × N)) :=
  TensorProduct.lift <| ((exteriorPower.wedge K (M × N) i.1 (r - i.1)).compl₁₂
    (exteriorPower.map i.1 (LinearMap.inl K M N)) (exteriorPower.map (r - i.1) (LinearMap.inr K M N))).compr₂
      (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M × N)) (by have := i.2; omega))).toLinearMap
private noncomputable def extProdTo (K M N : Type*) [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (r : ℕ) :
    (∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) →ₗ[K] (⋀[K]^r (M × N)) :=
  ∑ i : Fin (r + 1), (extProdSummand K M N r i).comp (LinearMap.proj i)

private lemma extProdTo_surjective (r : ℕ) : Function.Surjective (extProdTo K M N r) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span K r (M × N), Submodule.span_le]; rintro _ ⟨v, rfl⟩
  rw [show v = (fun k ↦ LinearMap.inl K M N (v k).1) + (fun k ↦ LinearMap.inr K M N (v k).2) from funext fun k ↦ by ext <;> simp]
  change (exteriorPower.ιMulti K r (M := M × N)).toMultilinearMap _ ∈ _
  rw [(exteriorPower.ιMulti K r (M := M × N)).toMultilinearMap.map_add_univ]; refine Submodule.sum_mem _ fun s _ ↦ ?_
  set i := s.card; have hi : i ≤ r := (Finset.card_le_univ s).trans (by simp)
  have hsc : sᶜ.card = r - i := by simpa [Fintype.card_fin] using Finset.card_compl s
  have hsum : i + (r - i) = r := Nat.add_sub_of_le hi
  let e₁ : Fin i ≃ {k : Fin r // k ∈ s} := s.equivFin.symm
  let e₂ : Fin (r - i) ≃ {k : Fin r // k ∉ s} := ((finCongr hsc.symm).trans (sᶜ).equivFin.symm).trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let σ : Equiv.Perm (Fin r) := ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
  let u : Fin i → M := fun j ↦ (v (e₁ j).1).1; let w : Fin (r - i) → N := fun j ↦ (v (e₂ j).1).2
  have hfun : (s.piecewise (fun k ↦ LinearMap.inl K M N (v k).1) (fun k ↦ LinearMap.inr K M N (v k).2)) ∘ σ =
      Fin.append (LinearMap.inl K M N ∘ u) (LinearMap.inr K M N ∘ w) ∘ Fin.cast hsum.symm := funext fun k ↦ by
    simp only [Function.comp_apply, σ, Equiv.trans_apply, finCongr_apply]; generalize Fin.cast hsum.symm k = k'
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k'
    · rw [Fin.append_left, show finSumFinEquiv.symm (Fin.castAdd (r - i) j) = Sum.inl j from finSumFinEquiv.injective (by simp)]; simpa using Finset.piecewise_eq_of_mem _ _ _ (e₁ j).2
    · rw [Fin.append_right, show finSumFinEquiv.symm (Fin.natAdd i j) = Sum.inr j from finSumFinEquiv.injective (by simp)]; simpa using Finset.piecewise_eq_of_notMem _ _ _ (e₂ j).2
  have hmem : extProdSummand K M N r ⟨i, by omega⟩ (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) ∈ LinearMap.range (extProdTo K M N r) :=
    ⟨Pi.single ⟨i, by omega⟩ _, by simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]; rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (r + 1)) (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩
  have hperm := (exteriorPower.ιMulti K r (M := M × N)).map_perm (s.piecewise (fun k ↦ LinearMap.inl K M N (v k).1) (fun k ↦ LinearMap.inr K M N (v k).2)) σ
  rw [hfun, (fun {a b : ℕ} (h : a = b) (f : Fin a → M × N) ↦ by subst h; rfl : ∀ {a b} (h : a = b) f, exteriorPower.ιMulti K b (f ∘ Fin.cast h.symm) = LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M × N)) h) (exteriorPower.ιMulti K a f)) hsum] at hperm
  have h1 : (Equiv.Perm.sign σ) • exteriorPower.ιMulti K r _ = extProdSummand K M N r ⟨i, by omega⟩ (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) := by rw [← hperm]; simp [extProdSummand, exteriorPower.wedge_ιMulti]
  change exteriorPower.ιMulti K r _ ∈ _
  rw [show exteriorPower.ιMulti K r _ = (Equiv.Perm.sign σ) • extProdSummand K M N r ⟨i, by omega⟩ (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) by rw [← h1, ← mul_smul, Int.units_mul_self, one_smul], Units.smul_def]
  exact Submodule.smul_of_tower_mem _ _ hmem

private def blockShiftEquiv (p n : ℕ) [NeZero p] : Fin (n * p) ≃ Fin n × ZMod p :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin n)) ⟨fun j ↦ (j.1 : ZMod p), fun a ↦ ⟨a.val, a.val_lt⟩, fun j ↦ Fin.ext (ZMod.val_natCast_of_lt j.2), ZMod.natCast_zmod_val⟩)
private def blockShiftPerm (p n : ℕ) [NeZero p] : Equiv.Perm (Fin (n * p)) :=
  (blockShiftEquiv p n).trans ((Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.addRight (1 : ZMod p))).trans (blockShiftEquiv p n).symm)
private lemma blockShiftPerm_pow_apply (p n : ℕ) [NeZero p] (k : ℕ) (t : Fin (n * p)) :
    blockShiftEquiv p n ((blockShiftPerm p n ^ k) t) = (t.divNat, (t.modNat.1 : ZMod p) + (k : ZMod p)) := by
  induction k with | zero => simp [blockShiftEquiv] | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]; change ((blockShiftEquiv p n ((blockShiftPerm p n ^ k) t)).1, (blockShiftEquiv p n ((blockShiftPerm p n ^ k) t)).2 + 1) = _; rw [ih, Nat.cast_succ, add_assoc]
private lemma blockShiftPerm_pow_card (p n : ℕ) [NeZero p] : blockShiftPerm p n ^ p = 1 :=
  Equiv.ext fun t ↦ (blockShiftEquiv p n).injective (by rw [blockShiftPerm_pow_apply, ZMod.natCast_self, add_zero]; rfl)
private lemma blockShiftPerm_divNat (p n : ℕ) [NeZero p] (t : Fin (n * p)) : (blockShiftPerm p n t).divNat = t.divNat := by
  simpa [blockShiftEquiv] using congrArg Prod.fst (blockShiftPerm_pow_apply p n 1 t)
private lemma pow_blockShiftPerm_modNat {V : Type*} [AddCommGroup V] {p n : ℕ} [NeZero p] [Module (ZMod p) V]
    {y : Module.End (ZMod p) V} (hy : y ^ p = 1) (t : Fin (n * p)) (x : V) : y ((y ^ t.modNat.1) x) = (y ^ (blockShiftPerm p n t).modNat.1) x := by
  have hmod : (blockShiftPerm p n t).modNat.1 = (t.modNat.1 + 1) % p := by
    have h := congrArg (fun q ↦ q.2.val) (blockShiftPerm_pow_apply p n 1 t)
    dsimp only [blockShiftEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.coe_fn_mk] at h
    rw [pow_one, ZMod.val_natCast_of_lt (blockShiftPerm p n t).modNat.2] at h; rw [h, ← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
  rw [hmod, ← Module.End.mul_apply, ← pow_succ']
  exact if hw : t.modNat.1 + 1 = p then (by rw [hw, Nat.mod_self, pow_zero, hy]) else (by rw [Nat.mod_eq_of_lt (by have := t.modNat.2; omega)])

private lemma normWedgeBlock_update {V : Type*} [AddCommGroup V] {p n : ℕ} [NeZero p] [Module (ZMod p) V]
    (y : Module.End (ZMod p) V) (w : Fin n → V) (i : Fin n) (f : ZMod p → V) (a : ZMod p) (z : V) :
    (fun t : Fin (n * p) ↦ if t.divNat = i then Function.update f a z (t.modNat.1 : ZMod p) else (y ^ t.modNat.1) (w t.divNat)) =
      Function.update (fun t : Fin (n * p) ↦ if t.divNat = i then f (t.modNat.1 : ZMod p) else (y ^ t.modNat.1) (w t.divNat)) ((blockShiftEquiv p n).symm (i, a)) z := by
  let e := blockShiftEquiv p n; funext t; by_cases ht : t = e.symm (i, a)
  · subst ht; have h1 := e.apply_symm_apply (i, a)
    simp [show (e.symm (i, a)).divNat = i from congrArg Prod.fst h1, show ((e.symm (i, a)).modNat.1 : ZMod p) = a from congrArg Prod.snd h1]
  · rw [Function.update_of_ne ht]; split_ifs with hdi
    · exact Function.update_of_ne (fun hma ↦ ht (e.injective (by rw [e.apply_symm_apply]; exact Prod.ext hdi hma))) _ _
    · rfl
private noncomputable def normWedgeBlock {V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (y : Module.End (ZMod p) V) (n : ℕ) (w : Fin n → V) (i : Fin n) : MultilinearMap (ZMod p) (fun _ : ZMod p ↦ V) (⋀[ZMod p]^(n * p) V) :=
  MultilinearMap.mk'
    (fun f ↦ exteriorPower.ιMulti (ZMod p) (n * p) fun t ↦ if t.divNat = i then f (t.modNat.1 : ZMod p) else (y ^ t.modNat.1) (w t.divNat))
    (fun f a u v ↦ by haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; rw [normWedgeBlock_update, normWedgeBlock_update, normWedgeBlock_update, (exteriorPower.ιMulti (ZMod p) (n * p)).map_update_add])
    (fun f a c u ↦ by haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; rw [normWedgeBlock_update, normWedgeBlock_update, (exteriorPower.ιMulti (ZMod p) (n * p)).map_update_smul])

private def gysinIncl (K : Type*) [Field K] (d : ℕ) : (Fin d → K) →ₗ[K] (Fin (d + 1) → K) where
  toFun v := Fin.snoc v 0
  map_add' _ _ := funext (Fin.lastCases (by simp) fun _ ↦ by simp)
  map_smul' _ _ := funext (Fin.lastCases (by simp) fun _ ↦ by simp)
private def gysinProj (K : Type*) [Field K] (d : ℕ) : (Fin (d + 1) → K) →ₗ[K] (Fin d → K) where
  toFun w i := w i.castSucc; map_add' _ _ := rfl; map_smul' _ _ := rfl
private lemma gysinIncl_shift (d : ℕ) (v : Fin d → K) : shift K (d + 1) (gysinIncl K d v) = gysinIncl K d (shift K d v) := funext fun j ↦ by
  rw [shift_apply_val]; refine Fin.lastCases (by simp [gysinIncl]) (fun i ↦ ?_) j
  simp only [gysinIncl, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, shift_apply_val]
  have h1 : i.castSucc.1 + 1 < d + 1 := Nat.succ_lt_succ i.2; rw [dif_pos h1]
  by_cases h : i.1 + 1 < d
  · rw [dif_pos h, show (⟨i.castSucc.1 + 1, h1⟩ : Fin (d + 1)) = (⟨i.1 + 1, h⟩ : Fin d).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
  · rw [dif_neg h, show (⟨i.castSucc.1 + 1, h1⟩ : Fin (d + 1)) = Fin.last d from Fin.ext (by simp; omega), Fin.snoc_last]

private noncomputable def dualShiftEquiv (K : Type*) [Field K] (d : ℕ) : Module.Dual K (Fin d → K) ≃ₗ[K] (Fin d → K) where
  toFun φ i := (-1 : K) ^ i.1 * φ (Pi.single i.rev 1)
  invFun v := ∑ i : Fin d, ((-1 : K) ^ i.1 * v i) • LinearMap.proj i.rev
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]
  left_inv φ := (Pi.basisFun K (Fin d)).ext fun k ↦ by
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.basisFun_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k.rev (fun _ _ hik ↦ by rw [Pi.single_eq_of_ne (fun h ↦ hik (by rw [← h, Fin.rev_rev])), mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Fin.rev_rev, Pi.single_eq_same, mul_one, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  right_inv v := funext fun j ↦ by
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun _ _ hij ↦ by rw [Pi.single_eq_of_ne (fun h ↦ hij (Fin.rev_injective h)), mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Pi.single_eq_same, mul_one, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
private lemma dualShiftEquiv_comm (K : Type*) [Field K] (d : ℕ) (φ : Module.Dual K (Fin d → K)) :
    dualShiftEquiv K d ((-shift K d).dualMap φ) = shift K d (dualShiftEquiv K d φ) := funext fun i ↦ by
  simp only [dualShiftEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.dualMap_apply, LinearMap.neg_apply, map_neg, shift_apply_val, shift_single]
  by_cases h : i.1 + 1 < d
  · have h1 : 1 ≤ i.rev.1 := by rw [Fin.val_rev]; omega
    rw [dif_pos h, dif_pos h1, show (⟨i.rev.1 - 1, by omega⟩ : Fin d) = (⟨i.1 + 1, h⟩ : Fin d).rev from Fin.ext (by simp [Fin.val_rev]; omega), pow_succ]; ring
  · have h1 : ¬ 1 ≤ i.rev.1 := (by rw [Fin.val_rev]; omega); rw [dif_neg h, dif_neg h1, map_zero, neg_zero, mul_zero]

end PrivateHelpers

public section

/-! ### 1 & 2. Basic Exterior Powers, Half-Spin Models, Direct-Sum Splitting, and Duals -/
section ExteriorBasicAndProd
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

@[expose] noncomputable def extMap (r : ℕ) (f : Module.End K M) : Module.End K (⋀[K]^r M) := exteriorPower.map r f
@[expose] abbrev ExtEven (K M : Type*) [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] : Type _ := ∀ r : {r : Fin (finrank K M + 1) // Even r.1}, ⋀[K]^r.1.1 M
@[expose] abbrev ExtOdd (K M : Type*) [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M] : Type _ := ∀ r : {r : Fin (finrank K M + 1) // Odd r.1}, ⋀[K]^r.1.1 M
@[expose] noncomputable def extEven [FiniteDimensional K M] (f : Module.End K M) : Module.End K (ExtEven K M) := LinearMap.piMap fun r ↦ extMap r.1.1 f
@[expose] noncomputable def extOdd [FiniteDimensional K M] (f : Module.End K M) : Module.End K (ExtOdd K M) := LinearMap.piMap fun r ↦ extMap r.1.1 f

noncomputable def extCastEquiv {r s : ℕ} (h : r = s) : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^s M) := LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h)
@[simp] theorem extCastEquiv_ιMulti {r s : ℕ} (h : r = s) (v : Fin r → M) : extCastEquiv h (exteriorPower.ιMulti K r v) = exteriorPower.ιMulti K s (v ∘ Fin.cast h.symm) := by subst h; rfl
theorem extCastEquiv_extMap (f : Module.End K M) {r s : ℕ} (h : r = s) (x : ⋀[K]^r M) : extCastEquiv h (extMap r f x) = extMap s f (extCastEquiv h x) := by subst h; rfl
noncomputable def extMapLinearEquiv (r : ℕ) (e : M ≃ₗ[K] N) : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^r N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map r e.toLinearMap) (exteriorPower.map r e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
theorem extMapLinearEquiv_naturality (r : ℕ) {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) (z : ⋀[K]^r M) :
    extMapLinearEquiv r e (extMap r f z) = extMap r g (extMapLinearEquiv r e z) :=
  LinearMap.congr_fun (by rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact LinearMap.ext he : (exteriorPower.map r e.toLinearMap).comp (extMap r f) = (extMap r g).comp (exteriorPower.map r e.toLinearMap)) z

@[simp] theorem extMap_zero (f : Module.End K M) : extMap 0 f = 1 := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, extMap, exteriorPower.map_apply_ιMulti, Module.End.one_apply]; congr 1; funext i; exact Fin.elim0 i
@[simp] theorem extMap_one (r : ℕ) : extMap r (1 : Module.End K M) = 1 := by rw [extMap, Module.End.one_eq_id, exteriorPower.map_id, Module.End.one_eq_id]
theorem extMap_comp (r : ℕ) (f g : Module.End K M) : extMap r (f.comp g) = (extMap r f).comp (extMap r g) := exteriorPower.map_comp g f
theorem extMap_mul (r : ℕ) (f g : Module.End K M) : extMap r (f * g) = extMap r f * extMap r g := exteriorPower.map_comp g f
theorem extMap_pow (r : ℕ) (f : Module.End K M) (k : ℕ) : extMap r f ^ k = extMap r (f ^ k) := by
  induction k with | zero => simp [extMap_one] | succ k ih => rw [pow_succ, pow_succ, ih, extMap_mul]
private lemma piMap_extMap_pow {ι : Type*} (deg : ι → ℕ) (f : Module.End K M) (k : ℕ) :
    (LinearMap.piMap fun i : ι ↦ extMap (deg i) f) ^ k = LinearMap.piMap fun i : ι ↦ extMap (deg i) (f ^ k) := by
  induction k with
  | zero => exact LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [extMap_one]
  | succ k ih => rw [pow_succ, ih]; exact LinearMap.ext fun v ↦ funext fun i ↦ by change extMap (deg i) (f ^ k) (extMap (deg i) f (v i)) = extMap (deg i) (f ^ k * f) (v i); rw [extMap_mul]; rfl
theorem extEven_pow [FiniteDimensional K M] (f : Module.End K M) (k : ℕ) : extEven f ^ k = extEven (f ^ k) := piMap_extMap_pow (fun r ↦ r.1.1) f k
theorem extOdd_pow [FiniteDimensional K M] (f : Module.End K M) (k : ℕ) : extOdd f ^ k = extOdd (f ^ k) := piMap_extMap_pow (fun r ↦ r.1.1) f k
theorem extMap_wedge (u : Module.End K M) (r s : ℕ) (x : ⋀[K]^r M) (y : ⋀[K]^s M) :
    extMap (r + s) u (exteriorPower.wedge K M r s x y) = exteriorPower.wedge K M r s (extMap r u x) (extMap s u y) := exteriorPower_map_wedge u r s x y
private lemma ιMulti_succ_eq_wedge (r : ℕ) (v : Fin (r + 1) → M) : exteriorPower.ιMulti K (r + 1) v =
    extCastEquiv (Nat.add_comm 1 r) (exteriorPower.wedge K M 1 r (exteriorPower.ιMulti K 1 (fun _ ↦ v 0)) (exteriorPower.ιMulti K r (v ∘ Fin.succ))) := by
  rw [exteriorPower.wedge_ιMulti, extCastEquiv_ιMulti, append_one_cast]; congr 1; exact funext (Fin.cases rfl fun _ ↦ rfl)

theorem isUnipotent_extMap {f : Module.End K M} (hf : IsUnipotent f) (r : ℕ) : IsUnipotent (extMap r f) := by
  induction r with
  | zero => rw [extMap_zero]; exact isUnipotent_one
  | succ r ih =>
    let φ : M ⊗[K] (⋀[K]^r M) →ₗ[K] ⋀[K]^(r + 1) M := TensorProduct.lift <|
      ((exteriorPower.wedge K M 1 r).compl₁₂ (exteriorPower.oneEquiv K M).symm.toLinearMap LinearMap.id).compr₂ (extCastEquiv (Nat.add_comm 1 r)).toLinearMap
    refine isUnipotent_of_surjective φ (by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span K (r + 1) M, Submodule.span_le]; rintro _ ⟨v, rfl⟩
      exact ⟨v 0 ⊗ₜ[K] exteriorPower.ιMulti K r (v ∘ Fin.succ), by simpa [φ, exteriorPower.oneEquiv_symm_apply] using (ιMulti_succ_eq_wedge r v).symm⟩) (fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul m x => simp only [φ, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearEquiv.coe_coe]; rw [← extCastEquiv_extMap, extMap_wedge]; congr 2; rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply, extMap, exteriorPower.map_apply_ιMulti]; rfl
      | add _ _ hx hy => simp [map_add, hx, hy]) (isUnipotent_tensorMap hf ih)
theorem isUnipotent_extEven [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) : IsUnipotent (extEven f) := isUnipotent_piMap fun r ↦ isUnipotent_extMap hf r.1.1
theorem isUnipotent_extOdd [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) : IsUnipotent (extOdd f) := isUnipotent_piMap fun r ↦ isUnipotent_extMap hf r.1.1
theorem blockCount_extMap_conj {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) (r d : ℕ) :
    blockCount (extMap r f) d = blockCount (extMap r g) d := blockCount_conj _ _ (extMapLinearEquiv r e) (extMapLinearEquiv_naturality r e he) d
private lemma blockCount_extFilter_conj [FiniteDimensional K M] [FiniteDimensional K N] (P : ℕ → Prop) [DecidablePred P]
    {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) (d : ℕ) :
    blockCount (LinearMap.piMap fun r : {r : Fin (finrank K M + 1) // P r.1} ↦ extMap r.1.1 f) d = blockCount (LinearMap.piMap fun r : {r : Fin (finrank K N + 1) // P r.1} ↦ extMap r.1.1 g) d := by
  rw [blockCount_piMap, blockCount_piMap]; have hdim : finrank K M = finrank K N := e.finrank_eq
  exact Fintype.sum_equiv ⟨fun r ↦ ⟨⟨r.1.1, by omega⟩, r.2⟩, fun r ↦ ⟨⟨r.1.1, by omega⟩, r.2⟩, fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Subtype.ext (Fin.ext rfl)⟩ _ _ fun r ↦ blockCount_extMap_conj e he r.1.1 d
theorem blockCount_extEven_conj [FiniteDimensional K M] [FiniteDimensional K N] {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) (d : ℕ) : blockCount (extEven f) d = blockCount (extEven g) d := blockCount_extFilter_conj Even e he d
theorem blockCount_extOdd_conj [FiniteDimensional K M] [FiniteDimensional K N] {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) (d : ℕ) : blockCount (extOdd f) d = blockCount (extOdd g) d := blockCount_extFilter_conj Odd e he d
theorem blockCount_extMap_zero (f : Module.End K M) (d : ℕ) : blockCount (extMap 0 f) d = if d = 1 then 1 else 0 := by
  rw [blockCount_conj (extMap 0 f) (1 : Module.End K K) (exteriorPower.zeroEquiv K M) (fun x ↦ by simpa [extMap] using LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality f) x) d, blockCount_one, finrank_self]
theorem blockCount_extMap_one (f : Module.End K M) (d : ℕ) : blockCount (extMap 1 f) d = blockCount f d :=
  blockCount_conj (extMap 1 f) f (exteriorPower.oneEquiv K M) (fun x ↦ LinearMap.congr_fun (exteriorPower.oneEquiv_naturality f) x) d
theorem extMap_finrank_eq_one [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) : extMap (finrank K M) f = 1 :=
  eq_one_of_isUnipotent_of_finrank_le_one (isUnipotent_extMap hf _) (by rw [exteriorPower.finrank_eq, Nat.choose_self])
theorem blockCount_extMap_finrank [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) (d : ℕ) : blockCount (extMap (finrank K M) f) d = if d = 1 then 1 else 0 := by
  rw [extMap_finrank_eq_one hf, blockCount_one, exteriorPower.finrank_eq, Nat.choose_self]
theorem blockCount_extMap_of_finrank_lt [FiniteDimensional K M] (f : Module.End K M) {r : ℕ} (hr : finrank K M < r) (d : ℕ) : blockCount (extMap r f) d = 0 := by
  haveI : Subsingleton (⋀[K]^r M) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hr]); exact blockCount_of_subsingleton (extMap r f) d
theorem finrank_extEven_eq_extOdd [FiniteDimensional K M] (hdim : 1 ≤ finrank K M) : finrank K (ExtEven K M) = finrank K (ExtOdd K M) := by
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]; simp only [exteriorPower.finrank_eq]; set n := finrank K M
  suffices ((∑ r : {r : Fin (n + 1) // Even r.1}, n.choose r.1.1 : ℕ) : ℤ) - ((∑ r : {r : Fin (n + 1) // Odd r.1}, n.choose r.1.1 : ℕ) : ℤ) = 0 by omega
  push_cast; rw [sum_fin_subtype_eq_filter Even, sum_fin_subtype_eq_filter Odd]
  have h := Int.alternating_sum_range_choose_of_ne (by omega : n ≠ 0)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even,
    show (Finset.range (n + 1)).filter (fun x ↦ ¬ Even x) = (Finset.range (n + 1)).filter Odd from by ext m; simp [Nat.not_even_iff_odd],
    Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2.neg_one_pow, one_mul],
    Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2.neg_one_pow, neg_one_mul], Finset.sum_neg_distrib, ← sub_eq_add_neg] at h; exact h

noncomputable def extProdEquiv (K M N : Type*) [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [FiniteDimensional K M] [FiniteDimensional K N] (r : ℕ) : (∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) ≃ₗ[K] (⋀[K]^r (M × N)) := by
  have hfin : finrank K (∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) = finrank K (⋀[K]^r (M × N)) := by
    rw [Module.finrank_pi_fintype, exteriorPower.finrank_eq, Module.finrank_prod, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Module.finrank_tensorProduct, exteriorPower.finrank_eq]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ (finrank K M).choose i * (finrank K N).choose (r - i))]
  have hsurj := extProdTo_surjective (K := K) (M := M) (N := N) r
  exact LinearEquiv.ofBijective (extProdTo K M N r) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

theorem extProdEquiv_naturality [FiniteDimensional K M] [FiniteDimensional K N] (f : Module.End K M) (g : Module.End K N) (r : ℕ)
    (x : ∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) :
    extProdEquiv K M N r (LinearMap.piMap (fun i : Fin (r + 1) ↦ TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g)) x) = extMap r (LinearMap.prodMap f g) (extProdEquiv K M N r x) := by
  change extProdTo K M N r _ = extMap r (LinearMap.prodMap f g) (extProdTo K M N r x)
  simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (LinearMap.congr_fun ?_ (x i)).symm
  have hi : i.1 + (r - i.1) = r := by have := i.2; omega
  have hL : ∀ a, extMap i.1 (LinearMap.prodMap f g) (exteriorPower.map i.1 (LinearMap.inl K M N) a) = exteriorPower.map i.1 (LinearMap.inl K M N) (extMap i.1 f a) :=
    LinearMap.congr_fun (by rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact LinearMap.ext fun _ ↦ by simp)
  have hR : ∀ b, extMap (r - i.1) (LinearMap.prodMap f g) (exteriorPower.map (r - i.1) (LinearMap.inr K M N) b) = exteriorPower.map (r - i.1) (LinearMap.inr K M N) (extMap (r - i.1) g b) :=
    LinearMap.congr_fun (by rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact LinearMap.ext fun _ ↦ by simp)
  apply TensorProduct.ext'; intro a b
  change extMap r (LinearMap.prodMap f g) (extCastEquiv hi (exteriorPower.wedge K (M × N) i.1 (r - i.1) _ _)) = extCastEquiv hi (exteriorPower.wedge K (M × N) i.1 (r - i.1) _ _)
  rw [← extCastEquiv_extMap, extMap_wedge, hL, hR]

theorem blockCount_extMap_prodMap [FiniteDimensional K M] [FiniteDimensional K N] (f : Module.End K M) (g : Module.End K N) (r d : ℕ) :
    blockCount (extMap r (LinearMap.prodMap f g)) d = ∑ i : Fin (r + 1), blockCount (TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g)) d := by
  rw [← blockCount_piMap (fun i : Fin (r + 1) ↦ TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g)) d]
  exact (blockCount_conj _ (extMap r (LinearMap.prodMap f g)) (extProdEquiv K M N r) (extProdEquiv_naturality f g r) d).symm

private lemma blockCount_extProd_split [FiniteDimensional K M] [FiniteDimensional K N] (f : Module.End K M) (g : Module.End K N)
    (P Q₁ Q₂ : ℕ → Prop) [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂] (hPQ : ∀ a b, P (a + b) ↔ (Even a ∧ Q₁ b) ∨ (Odd a ∧ Q₂ b)) (d : ℕ) :
    (∑ r : {r : Fin (finrank K (M × N) + 1) // P r.1}, blockCount (extMap r.1.1 (LinearMap.prodMap f g)) d) =
      (∑ a ∈ (Finset.range (finrank K M + 1)).filter Even, ∑ b ∈ (Finset.range (finrank K N + 1)).filter Q₁, blockCount (TensorProduct.map (extMap a f) (extMap b g)) d) +
      (∑ a ∈ (Finset.range (finrank K M + 1)).filter Odd, ∑ b ∈ (Finset.range (finrank K N + 1)).filter Q₂, blockCount (TensorProduct.map (extMap a f) (extMap b g)) d) := by
  classical; set m := finrank K M; set n := finrank K N; let F a b := blockCount (TensorProduct.map (extMap a f) (extMap b g)) d
  let S := (Finset.range (m + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ P (p.1 + p.2)
  have hRHS : ∑ p ∈ S, F p.1 p.2 = (∑ a ∈ (Finset.range (m + 1)).filter Even, ∑ b ∈ (Finset.range (n + 1)).filter Q₁, F a b) + (∑ a ∈ (Finset.range (m + 1)).filter Odd, ∑ b ∈ (Finset.range (n + 1)).filter Q₂, F a b) := by
    rw [show S = ((Finset.range (m + 1)).filter Even ×ˢ (Finset.range (n + 1)).filter Q₁) ∪ ((Finset.range (m + 1)).filter Odd ×ˢ (Finset.range (n + 1)).filter Q₂) by ext ⟨a, b⟩; simp [S, hPQ]; tauto,
      Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦ by simp only [Finset.mem_product, Finset.mem_filter] at h1 h2; exact (Nat.not_even_iff_odd.mpr h2.1.2) h1.1.2), Finset.sum_product, Finset.sum_product]
  simp_rw [blockCount_extMap_prodMap]; rw [sum_fin_subtype_eq_filter P, Module.finrank_prod, ← hRHS,
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 + p.2) (t := (Finset.range (m + n + 1)).filter P) (fun p hp ↦ by simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin (r + 1) ↦ i.1 ≤ m ∧ r - i.1 ≤ n) Finset.univ) (fun i _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hi
    haveI : Subsingleton ((⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) := Module.finrank_zero_iff.mp <| by
      rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq]
      exact hi.elim (fun ha ↦ by rw [Nat.choose_eq_zero_of_lt ha, zero_mul]) (fun hb ↦ by rw [Nat.choose_eq_zero_of_lt hb, mul_zero])
    exact blockCount_of_subsingleton _ d)]
  refine Finset.sum_bij (fun i _ ↦ (i.1, r - i.1))
    (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; have := i.2; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; exact ⟨⟨⟨by omega, by omega⟩, by rw [Nat.add_sub_of_le (by omega)]; exact (Finset.mem_filter.mp hr).2⟩, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg Prod.fst h))
    (fun p hp ↦ by simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp; exact ⟨⟨p.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, Prod.ext rfl (by omega)⟩) (fun _ _ ↦ rfl)

theorem blockCount_extEven_prodMap [FiniteDimensional K M] [FiniteDimensional K N] (f : Module.End K M) (g : Module.End K N) (d : ℕ) :
    blockCount (extEven (LinearMap.prodMap f g)) d = blockCount (TensorProduct.map (extEven f) (extEven g)) d + blockCount (TensorProduct.map (extOdd f) (extOdd g)) d := by
  rw [extEven, blockCount_piMap, blockCount_extProd_split f g Even Even Odd (fun a b ↦ by rw [Nat.even_add]; have := Nat.not_even_iff_odd (n := a); have := Nat.not_even_iff_odd (n := b); tauto),
    extEven, extEven, extOdd, extOdd, blockCount_tensor_piMap_left, blockCount_tensor_piMap_left]; simp_rw [blockCount_tensor_piMap_right, sum_fin_subtype_eq_filter]
theorem blockCount_extOdd_prodMap [FiniteDimensional K M] [FiniteDimensional K N] (f : Module.End K M) (g : Module.End K N) (d : ℕ) :
    blockCount (extOdd (LinearMap.prodMap f g)) d = blockCount (TensorProduct.map (extEven f) (extOdd g)) d + blockCount (TensorProduct.map (extOdd f) (extEven g)) d := by
  rw [extOdd, blockCount_piMap, blockCount_extProd_split f g Odd Odd Even (fun a b ↦ by rw [Nat.odd_add]; have := Nat.not_even_iff_odd (n := a); have := Nat.not_even_iff_odd (n := b); tauto),
    extEven, extEven, extOdd, extOdd, blockCount_tensor_piMap_left, blockCount_tensor_piMap_left]; simp_rw [blockCount_tensor_piMap_right, sum_fin_subtype_eq_filter]

theorem blockCount_extMap_compl [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) {r s : ℕ} (hrs : r + s = finrank K M) (d : ℕ) :
    blockCount (extMap r f) d = blockCount (extMap s f) d := by
  classical
  let vol := (Module.finBasis K M).exteriorPowerTopEquiv; let B := exteriorPower.wedgePairing vol hrs; have hB : B.IsPerfPair := inferInstance
  let e : (⋀[K]^r M) ≃ₗ[K] Module.Dual K (⋀[K]^s M) := LinearEquiv.ofBijective B hB.bijective_left
  have hinv : ∀ x y, B (extMap r f x) (extMap s f y) = B x y := fun x y ↦ by
    change (hrs ▸ vol.toLinearMap) (exteriorPower.wedge K M r s (extMap r f x) (extMap s f y)) = _; rw [← extMap_wedge]
    exact (fun {n} (h : r + s = n) (vol' : (⋀[K]^n M) ≃ₗ[K] K) (h1 : extMap n f = 1) (z : ⋀[K]^(r + s) M) ↦ by subst h; change vol' (extMap (r + s) f z) = vol' z; rw [h1, Module.End.one_apply]) hrs vol (extMap_finrank_eq_one hf) _
  let u := (isUnit_of_isUnipotent hf).unit; have hu : (u : Module.End K M) = f := (isUnit_of_isUnipotent hf).unit_spec; let fInv : Module.End K M := (u⁻¹ : (Module.End K M)ˣ)
  have hmul1 : extMap s f * extMap s fInv = 1 := by rw [← extMap_mul, ← hu, u.mul_inv, extMap_one]
  have hmul2 : extMap s fInv * extMap s f = 1 := by rw [← extMap_mul, ← hu, u.inv_mul, extMap_one]
  rw [blockCount_conj _ (extMap s fInv).dualMap e (fun x ↦ LinearMap.ext fun y ↦ ((congrArg (B (extMap r f x)) (LinearMap.congr_fun hmul1 y)).symm).trans (hinv x (extMap s fInv y))) d, blockCount_dual_inv_eq hmul1 hmul2 d]
theorem blockCount_extEven_eq_extOdd_of_odd_finrank [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) (hodd : Odd (finrank K M)) (d : ℕ) :
    blockCount (extEven f) d = blockCount (extOdd f) d := by
  rw [extEven, extOdd, blockCount_piMap, blockCount_piMap]; let n := finrank K M
  exact Fintype.sum_equiv ⟨fun r ↦ ⟨⟨n - r.1.1, by omega⟩, by obtain ⟨k, _⟩ := hodd; obtain ⟨m, _⟩ := r.2; have := r.1.2; exact ⟨k - m, by dsimp; omega⟩⟩,
    fun r ↦ ⟨⟨n - r.1.1, by omega⟩, by obtain ⟨k, _⟩ := hodd; obtain ⟨m, _⟩ := r.2; have := r.1.2; exact ⟨k - m, by dsimp; omega⟩⟩,
    fun r ↦ Subtype.ext (Fin.ext (by have := r.1.2; dsimp; omega)), fun r ↦ Subtype.ext (Fin.ext (by have := r.1.2; dsimp; omega))⟩ _ _ fun r ↦ blockCount_extMap_compl hf (by have := r.1.2; dsimp [n]; omega) d
theorem blockCount_extEven_prodMap_eq_extOdd_of_odd_finrank [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g) (hodd : Odd (finrank K N)) (d : ℕ) :
    blockCount (extEven (LinearMap.prodMap f g)) d = blockCount (extOdd (LinearMap.prodMap f g)) d := by
  rw [blockCount_extEven_prodMap, blockCount_extOdd_prodMap]; have heq := blockCount_extEven_eq_extOdd_of_odd_finrank hg hodd
  rw [blockCount_tensor_congr (isUnipotent_extEven hf) (isUnipotent_extEven hf) (isUnipotent_extEven hg) (isUnipotent_extOdd hg) (fun _ ↦ rfl) heq d,
    blockCount_tensor_congr (isUnipotent_extOdd hf) (isUnipotent_extOdd hf) (isUnipotent_extOdd hg) (isUnipotent_extEven hg) (fun _ ↦ rfl) (fun c ↦ (heq c).symm) d]
theorem exists_extDualEquiv [FiniteDimensional K M] (k : ℕ) :
    ∃ e : Module.Dual K (⋀[K]^k M) ≃ₗ[K] (⋀[K]^k (Module.Dual K M)), ∀ (f : Module.End K M) (α : Module.Dual K (⋀[K]^k M)), e ((extMap k f).dualMap α) = extMap k f.dualMap (e α) := by
  let eP := LinearEquiv.ofBijective (exteriorPower.pairingDual K M k) (exteriorPower.bijective_pairingDual K M k)
  refine ⟨eP.symm, fun f α ↦ eP.injective ?_⟩; rw [eP.apply_symm_apply]; symm
  have hP : (exteriorPower.pairingDual K M k).comp (extMap k f.dualMap) = (extMap k f).dualMap.comp (exteriorPower.pairingDual K M k) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro φ; apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.dualMap_apply, extMap, exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]; rfl
  change exteriorPower.pairingDual K M k (extMap k f.dualMap (eP.symm α)) = _; rw [LinearMap.congr_fun hP (eP.symm α)]; exact congrArg (extMap k f).dualMap (eP.apply_symm_apply α)

end ExteriorBasicAndProd

/-! ### 3. Contraction, Norm Wedge, and Clifford Bridge -/
section ContractionAndNormWedge
variable {K M W : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]

@[expose] def finShiftCycle {r : ℕ} (a : ℕ) : ∀ (m : ℕ), a + m < r → Equiv.Perm (Fin r)
  | 0, _ => 1
  | m + 1, hm => Equiv.swap (⟨a, by omega⟩ : Fin r) (⟨a + m + 1, hm⟩ : Fin r) * finShiftCycle a m (by omega)
theorem finShiftCycle_sign {r : ℕ} (a : ℕ) : ∀ (m : ℕ) (hm : a + m < r), (Equiv.Perm.sign (finShiftCycle a m hm) : ℤ) = (-1 : ℤ) ^ m
  | 0, _ => by simp [finShiftCycle]
  | m + 1, hm => by rw [finShiftCycle, map_mul, Units.val_mul, finShiftCycle_sign a m (by omega), Equiv.Perm.sign_swap (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]; simp [pow_succ']
theorem finShiftCycle_apply {r : ℕ} (a : ℕ) : ∀ (m : ℕ) (hm : a + m < r) (t : Fin r),
    (finShiftCycle a m hm t).1 = if t.1 < a then t.1 else if t.1 < a + m then t.1 + 1 else if t.1 = a + m then a else t.1
  | 0, _, t => by simp [finShiftCycle]; split_ifs <;> omega
  | m + 1, hm, t => by
      rw [finShiftCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; have hih := finShiftCycle_apply a m (by omega) t; set y := finShiftCycle a m (by omega) t
      simp only [apply_ite Fin.val, Fin.ext_iff, Fin.val_mk]
      exact if h1 : t.1 < a then (by simp [h1] at hih ⊢; split_ifs <;> omega)
        else if h2 : t.1 < a + m then (by simp [h1, h2, show t.1 < a + (m + 1) by omega] at hih ⊢; split_ifs <;> omega)
        else if h3 : t.1 = a + m then (by simp [h1, h2, h3, show t.1 < a + (m + 1) by omega] at hih ⊢; split_ifs <;> omega)
        else (by simp [h1, h2, h3, show ¬ t.1 < a + (m + 1) by omega] at hih ⊢; split_ifs <;> omega)

@[expose] noncomputable def extContractTensor (B : M →ₗ[K] W) (r : ℕ) : (⋀[K]^(r + 1) M) →ₗ[K] ((⋀[K]^r M) ⊗[K] W) :=
  exteriorPower.alternatingMapLinearEquiv <| AlternatingMap.mk (MultilinearMap.mk'
      (fun v ↦ ∑ i : Fin (r + 1), ((-1 : K) ^ i.1) • (exteriorPower.ιMulti K r (v ∘ i.succAbove) ⊗ₜ[K] B (v i)))
      (fun v k x y ↦ by
        classical; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact if hik : i = k then (by subst hik; simp only [update_comp_succAbove_self, Function.update_self, map_add, TensorProduct.tmul_add, smul_add])
          else (by obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik); simp only [update_comp_succAbove v hj, Function.update_of_ne hik, (exteriorPower.ιMulti K r).map_update_add, TensorProduct.add_tmul, smul_add]))
      (fun v k c x ↦ by
        classical; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact if hik : i = k then (by subst hik; simp only [update_comp_succAbove_self, Function.update_self, map_smul, TensorProduct.tmul_smul, smul_comm])
          else (by obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik); simp only [update_comp_succAbove v hj, Function.update_of_ne hik, (exteriorPower.ιMulti K r).map_update_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm])))
    (fun v i j hv hij ↦ by
      classical
      have hpair : ∀ (a b : Fin (r + 1)), a < b → v a = v b → ((-1 : K) ^ a.1) • (exteriorPower.ιMulti K r (v ∘ a.succAbove) ⊗ₜ[K] B (v a)) + ((-1 : K) ^ b.1) • (exteriorPower.ιMulti K r (v ∘ b.succAbove) ⊗ₜ[K] B (v b)) = 0 := fun a b hab hvab ↦ by
        have hab' : a.1 < b.1 := hab; have hbm : a.1 + (b.1 - a.1 - 1) < r := (by omega); let σ := finShiftCycle a.1 (b.1 - a.1 - 1) hbm
        have hcomp : (v ∘ b.succAbove) ∘ σ = v ∘ a.succAbove := funext fun t ↦ by
          have hσ := finShiftCycle_apply a.1 (b.1 - a.1 - 1) hbm t; rw [show a.1 + (b.1 - a.1 - 1) = b.1 - 1 by omega] at hσ; change v (b.succAbove (σ t)) = v (a.succAbove t)
          by_cases h3 : t.1 = b.1 - 1
          · have hst : (σ t).1 = a.1 := by split_ifs at hσ <;> omega
            rw [show b.succAbove (σ t) = a from Fin.ext (by simp only [Fin.succAbove, apply_ite Fin.val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega),
              show a.succAbove t = b from Fin.ext (by simp only [Fin.succAbove, apply_ite Fin.val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega), hvab]
          · exact congrArg v (Fin.ext (by simp only [Fin.succAbove, apply_ite Fin.val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; split_ifs at hσ ⊢ <;> omega))
        have hperm := (exteriorPower.ιMulti K r).map_perm (v ∘ b.succAbove) σ
        rw [hcomp, Units.smul_def, finShiftCycle_sign, ← Int.cast_smul_eq_zsmul K] at hperm; simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at hperm
        rw [hperm, hvab, ← TensorProduct.smul_tmul', smul_smul, ← pow_add, ← add_smul, show b.1 = a.1 + (b.1 - a.1 - 1) + 1 by omega, pow_succ, show (-1 : K) ^ (a.1 + (b.1 - a.1 - 1)) + (-1 : K) ^ (a.1 + (b.1 - a.1 - 1)) * -1 = 0 by ring, zero_smul]
      change ∑ k : Fin (r + 1), _ = 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.sum_eq_zero fun k hk ↦ by
          obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2).symm; obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hk).symm
          rw [(exteriorPower.ιMulti K r).map_eq_zero_of_eq (v ∘ k.succAbove) (by simpa [ha, hb] using hv) (fun h ↦ hij (by rw [← ha, ← hb, h])), TensorProduct.zero_tmul, smul_zero], add_zero]
      exact (lt_or_gt_of_ne hij).elim (fun hlt ↦ hpair i j hlt hv) (fun hgt ↦ by rw [add_comm]; exact hpair j i hgt hv.symm))
@[simp] theorem extContractTensor_ιMulti (B : M →ₗ[K] W) (r : ℕ) (v : Fin (r + 1) → M) :
    extContractTensor B r (exteriorPower.ιMulti K (r + 1) v) = ∑ i : Fin (r + 1), ((-1 : K) ^ i.1) • (exteriorPower.ιMulti K r (v ∘ i.succAbove) ⊗ₜ[K] B (v i)) := by simp [extContractTensor]
@[expose] noncomputable def extContract (φ : M →ₗ[K] K) (r : ℕ) : (⋀[K]^(r + 1) M) →ₗ[K] (⋀[K]^r M) := (TensorProduct.rid K (⋀[K]^r M)).toLinearMap.comp (extContractTensor φ r)
@[simp] theorem extContract_ιMulti (φ : M →ₗ[K] K) (r : ℕ) (v : Fin (r + 1) → M) :
    extContract φ r (exteriorPower.ιMulti K (r + 1) v) = ∑ i : Fin (r + 1), ((-1 : K) ^ i.1 * φ (v i)) • exteriorPower.ιMulti K r (v ∘ i.succAbove) := by
  simp only [extContract, LinearMap.comp_apply, LinearEquiv.coe_coe, extContractTensor_ιMulti, map_sum, map_smul, TensorProduct.rid_tmul, smul_smul]

@[expose] noncomputable def normWedge {V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (y : Module.End (ZMod p) V) (n : ℕ) (w : Fin n → V) : ⋀[ZMod p]^(n * p) V :=
  exteriorPower.ιMulti (ZMod p) (n * p) fun t ↦ (y ^ (t.1 % p)) (w ⟨t.1 / p, by exact (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr t.2⟩)
theorem normWedge_mem_ker {V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) [Module (ZMod p) V] (y : Module.End (ZMod p) V) (hy : y ^ p = 1) (n : ℕ) (w : Fin n → V) :
    normWedge p y n w ∈ LinearMap.ker (extMap (n * p) y - 1) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, normWedge, extMap, exteriorPower.map_apply_ιMulti]
  have hfun : (y ∘ fun t : Fin (n * p) ↦ (y ^ t.modNat.1) (w t.divNat)) = (fun t : Fin (n * p) ↦ (y ^ t.modNat.1) (w t.divNat)) ∘ blockShiftPerm p n :=
    funext fun t ↦ by simp only [Function.comp_apply, blockShiftPerm_divNat]; exact pow_blockShiftPerm_modNat hy t (w t.divNat)
  change exteriorPower.ιMulti (ZMod p) (n * p) (y ∘ fun t ↦ (y ^ t.modNat.1) (w t.divNat)) = _
  rw [hfun, (exteriorPower.ιMulti (ZMod p) (n * p)).map_perm, perm_sign_eq_one_of_pow_prime hp_odd (blockShiftPerm_pow_card p n), one_smul]
private lemma normWedgeBlock_orbit {V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (y : Module.End (ZMod p) V) (n : ℕ) (w : Fin n → V) (i : Fin n) (u : V) :
    normWedge p y n (Function.update w i u) = normWedgeBlock p y n w i (fun a ↦ (y ^ a.val) u) :=
  congrArg (exteriorPower.ιMulti (ZMod p) (n * p)) <| funext fun t ↦ by
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; change (y ^ t.modNat.1) (Function.update w i u t.divNat) = _
    exact if ht : t.divNat = i then (by simp [ht, ZMod.val_natCast_of_lt t.modNat.2]) else (by simp [ht, Function.update_of_ne ht])

private theorem normWedge_update_add_mem_range_tr {V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) [Module (ZMod p) V]
    (y : Module.End (ZMod p) V) (hy : y ^ p = 1) (n : ℕ) (w : Fin n → V) (i : Fin n) (u v : V) :
    normWedge p y n (Function.update w i (u + v)) - normWedge p y n (Function.update w i u) - normWedge p y n (Function.update w i v) ∈ LinearMap.range ((extMap (n * p) y - 1) ^ (p - 1)) := by
  classical; haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let G := normWedgeBlock p y n w i; let fU : ZMod p → V := fun a ↦ (y ^ a.val) u; let fV : ZMod p → V := fun a ↦ (y ^ a.val) v
  let term : Finset (ZMod p) → ⋀[ZMod p]^(n * p) V := fun S ↦ G (S.piecewise fU fV)
  let Proper := ((Finset.univ : Finset (Finset (ZMod p))).erase ∅).erase Finset.univ
  have hdiff : normWedge p y n (Function.update w i (u + v)) - normWedge p y n (Function.update w i u) - normWedge p y n (Function.update w i v) = ∑ S ∈ Proper, term S := by
    rw [normWedgeBlock_orbit, show (fun a : ZMod p ↦ (y ^ a.val) (u + v)) = fU + fV from funext fun _ ↦ map_add _ _ _, G.map_add_univ fU fV,
      normWedgeBlock_orbit, normWedgeBlock_orbit, show G fU = term Finset.univ by simp [term, Finset.piecewise_univ], show G fV = term ∅ by simp [term, Finset.piecewise_empty],
      ← Finset.add_sum_erase _ term (Finset.mem_univ ∅), ← Finset.add_sum_erase _ term (Finset.mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty, Finset.mem_univ _⟩)]; abel
  have hy_term : ∀ k S, (extMap (n * p) y ^ k) (term S) = term (S.image (· + (k : ZMod p))) := fun k ↦ by
    have h1 : ∀ S, extMap (n * p) y (term S) = term (S.image (· + 1)) := fun S ↦ by
      dsimp only [term, G, normWedgeBlock]; rw [extMap, exteriorPower.map_apply_ιMulti]
      have hfun : (y ∘ fun t : Fin (n * p) ↦ if t.divNat = i then S.piecewise fU fV (t.modNat.1 : ZMod p) else (y ^ t.modNat.1) (w t.divNat)) =
          (fun t : Fin (n * p) ↦ if t.divNat = i then (S.image (· + 1)).piecewise fU fV (t.modNat.1 : ZMod p) else (y ^ t.modNat.1) (w t.divNat)) ∘ blockShiftPerm p n := funext fun t ↦ by
        have hmod : ((blockShiftPerm p n t).modNat.1 : ZMod p) = (t.modNat.1 : ZMod p) + 1 := by simpa [blockShiftEquiv] using congrArg Prod.snd (blockShiftPerm_pow_apply p n 1 t)
        have hpow : ∀ x : V, y ((y ^ ((t.modNat.1 : ZMod p).val)) x) = (y ^ (((blockShiftPerm p n t).modNat.1 : ZMod p).val)) x := fun x ↦ by rw [ZMod.val_natCast_of_lt t.modNat.2, ZMod.val_natCast_of_lt (blockShiftPerm p n t).modNat.2]; exact pow_blockShiftPerm_modNat hy t x
        simp only [Function.comp_apply, blockShiftPerm_divNat]; split_ifs with ht
        · by_cases hS : (t.modNat.1 : ZMod p) ∈ S
          · rw [Finset.piecewise_eq_of_mem _ _ _ hS, Finset.piecewise_eq_of_mem _ _ _ (by rw [hmod]; exact Finset.mem_image_of_mem _ hS)]; exact hpow u
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hS, Finset.piecewise_eq_of_notMem _ _ _ (by rw [hmod, Finset.mem_image]; rintro ⟨a, ha, h⟩; exact hS (add_right_cancel h ▸ ha))]; exact hpow v
        · exact pow_blockShiftPerm_modNat hy t (w t.divNat)
      rw [hfun, (exteriorPower.ιMulti (ZMod p) (n * p)).map_perm, perm_sign_eq_one_of_pow_prime hp_odd (blockShiftPerm_pow_card p n), one_smul]
    induction k with | zero => intro _; simp | succ k ih => intro _; rw [pow_succ', Module.End.mul_apply, ih, h1, Finset.image_image]; congr 1; ext x; simp [Nat.cast_succ, add_assoc]
  have hshift_mem : ∀ (k : ZMod p) {S : Finset (ZMod p)}, S ∈ Proper → S.image (· + k) ∈ Proper := fun k {S} hS ↦ by
    simp only [Proper, Finset.mem_erase, Finset.mem_univ, and_true] at hS ⊢
    exact ⟨fun h ↦ hS.1 (Finset.eq_univ_iff_forall.mpr fun a ↦ by rcases Finset.mem_image.mp (h ▸ Finset.mem_univ (a + k)) with ⟨b, hb, hba⟩; rwa [← add_right_cancel hba]), Finset.nonempty_iff_ne_empty.mp ((Finset.nonempty_iff_ne_empty.mpr hS.2).image _)⟩
  have hfree : ∀ {S : Finset (ZMod p)}, S ∈ Proper → ∀ {k : ZMod p}, S.image (· + k) = S → k = 0 := fun {S} hS {k} hfix ↦ by
    by_contra hk; obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
    have hadd : ∀ r : ℕ, a + (r : ZMod p) * k ∈ S := fun r ↦ by induction r with | zero => simpa using ha | succ r ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← hfix]; exact Finset.mem_image_of_mem _ ih
    apply (Finset.mem_erase.mp hS).1; refine Finset.eq_univ_iff_forall.mpr fun b ↦ ?_; have hb := hadd ((b - a) * k⁻¹).val; rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hk, mul_one, add_sub_cancel] at hb
  let rel : Setoid {S : Finset (ZMod p) // S ∈ Proper} := ⟨fun A B ↦ ∃ k : ZMod p, B.1.image (· + k) = A.1,
    ⟨fun _ ↦ ⟨0, by simp⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by rw [← hk, Finset.image_image]; ext x; simp⟩, fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨k₂ + k₁, by rw [← h₁, ← h₂, Finset.image_image]; ext x; simp [add_assoc]⟩⟩⟩
  rw [hdiff, ← Finset.sum_coe_sort Proper term, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image (Quotient.mk rel)) (fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x))]
  refine Submodule.sum_mem _ fun q hq ↦ ?_; rcases Finset.mem_image.mp hq with ⟨S₀, _, rfl⟩; refine ⟨term S₀.1, ?_⟩
  rw [sub_one_pow_pred_eq_sum p, ← Fin.sum_univ_eq_sum_range, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_bij (fun k _ ↦ ⟨S₀.1.image (· + (k.1 : ZMod p)), hshift_mem _ S₀.2⟩) (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ⟨(k.1 : ZMod p), rfl⟩⟩)
    (fun k₁ _ k₂ _ hEq ↦ by
      have hv := congrArg (fun T : Finset (ZMod p) ↦ T.image (· + -(k₂.1 : ZMod p))) (congrArg Subtype.val hEq)
      have hk := sub_eq_zero.mp (hfree S₀.2 (by simpa [Finset.image_image, Function.comp_def, sub_eq_add_neg, add_assoc] using hv))
      exact Fin.ext (by simpa [ZMod.val_natCast_of_lt k₁.2, ZMod.val_natCast_of_lt k₂.2] using congrArg ZMod.val hk))
    (fun S hS ↦ by obtain ⟨k, hk⟩ := Quotient.exact (Finset.mem_filter.mp hS).2; exact ⟨⟨k.val, k.val_lt⟩, Finset.mem_univ _, Subtype.ext (by simpa [ZMod.natCast_zmod_val] using hk)⟩) (fun k _ ↦ hy_term k.1 S₀.1)

private theorem normWedge_update_zero_sum {V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (y : Module.End (ZMod p) V) (n : ℕ) (w : Fin n → V) (i : Fin n) (δ : V) (hδ : ∑ j : Fin p, (y ^ j.1) δ = 0) : normWedge p y n (Function.update w i δ) = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : Fin (n * p) → V := fun t ↦ (y ^ t.modNat.1) (Function.update w i δ t.divNat); let t₀ := finProdFinEquiv (i, (⟨0, hp⟩ : Fin p))
  have hδ0 : δ = - ∑ j ∈ Finset.univ.erase (⟨0, hp⟩ : Fin p), (y ^ j.1) δ := eq_neg_of_add_eq_zero_left (by simpa [hδ] using Finset.add_sum_erase Finset.univ (fun j : Fin p ↦ (y ^ j.1) δ) (Finset.mem_univ ⟨0, hp⟩))
  have hdiv : ∀ j : Fin p, (finProdFinEquiv (i, j)).divNat = i := fun j ↦ congrArg Prod.fst (finProdFinEquiv.left_inv (i, j))
  have hmod : ∀ j : Fin p, (finProdFinEquiv (i, j)).modNat = j := fun j ↦ congrArg Prod.snd (finProdFinEquiv.left_inv (i, j))
  change exteriorPower.ιMulti (ZMod p) (n * p) f = 0
  rw [show f = Function.update f t₀ (- ∑ j ∈ Finset.univ.erase (⟨0, hp⟩ : Fin p), (y ^ j.1) δ) from funext fun t ↦ if ht : t = t₀ then (by subst ht; simp [f, t₀, hdiv, hmod, hδ0]) else (by rw [Function.update_of_ne ht]),
    (exteriorPower.ιMulti (ZMod p) (n * p)).map_update_neg, (exteriorPower.ιMulti (ZMod p) (n * p)).map_update_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : t₀ ≠ finProdFinEquiv (i, j) := fun h ↦ (Finset.mem_erase.mp hj).1 (congrArg Prod.snd (finProdFinEquiv.injective h)).symm
  exact (exteriorPower.ιMulti (ZMod p) (n * p)).map_eq_zero_of_eq _ (i := t₀) (j := finProdFinEquiv (i, j)) (by rw [Function.update_self, Function.update_of_ne hne.symm]; simp [f, hdiv, hmod]) hne

@[expose] noncomputable def normWedgeLift {V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) [Module (ZMod p) V] (y : Module.End (ZMod p) V) (hy : y ^ p = 1) (n : ℕ) :
    (⋀[ZMod p]^n V) →ₗ[ZMod p] Subquot (LinearMap.ker (extMap (n * p) y - 1)) (LinearMap.range (extMap (n * p) y - 1)) :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun w ↦ Submodule.Quotient.mk ⟨normWedge p y n w, by exact normWedge_mem_ker p hp_odd y hy n w⟩
      map_update_add' := @fun dec w i u v ↦ by
        cases Subsingleton.elim dec (instDecidableEqFin n); rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        change normWedge p y n (Function.update w i (u + v)) - (normWedge p y n (Function.update w i u) + normWedge p y n (Function.update w i v)) ∈ _
        rw [← sub_sub]; obtain ⟨z, hz⟩ := normWedge_update_add_mem_range_tr p hp_odd y hy n w i u v
        exact ⟨((extMap (n * p) y - 1) ^ (p - 2)) z, by rw [← Module.End.mul_apply, ← pow_succ', show p - 2 + 1 = p - 1 by have := (Fact.out : p.Prime).two_le; omega, hz]⟩
      map_update_smul' := @fun dec w i c u ↦ by
        cases Subsingleton.elim dec (instDecidableEqFin n); haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
        rw [normWedgeBlock_orbit, normWedgeBlock_orbit, show (fun a : ZMod p ↦ (y ^ a.val) (c • u)) = fun a ↦ c • (y ^ a.val) u from funext fun _ ↦ map_smul _ _ _,
          (normWedgeBlock p y n w i).map_smul_univ (fun _ ↦ c), Finset.prod_const, Finset.card_univ, ZMod.card, ZMod.pow_card]
      map_eq_zero_of_eq' := fun w {i j} hw hij ↦ by
        have hp : 0 < p := (Fact.out : p.Prime).pos
        have h0 : normWedge p y n w = 0 := by
          refine (exteriorPower.ιMulti (ZMod p) (n * p)).map_eq_zero_of_eq _ (i := finProdFinEquiv (i, ⟨0, hp⟩)) (j := finProdFinEquiv (j, ⟨0, hp⟩)) ?_ (fun h ↦ hij (congrArg Prod.fst (finProdFinEquiv.injective h)))
          change (y ^ (finProdFinEquiv (i, ⟨0, hp⟩)).modNat.1) (w (finProdFinEquiv (i, ⟨0, hp⟩)).divNat) = (y ^ (finProdFinEquiv (j, ⟨0, hp⟩)).modNat.1) (w (finProdFinEquiv (j, ⟨0, hp⟩)).divNat)
          simp only [show ∀ a : Fin n, (finProdFinEquiv (a, (⟨0, hp⟩ : Fin p))).divNat = a from fun _ ↦ congrArg Prod.fst (finProdFinEquiv.left_inv _),
            show ∀ a : Fin n, (finProdFinEquiv (a, (⟨0, hp⟩ : Fin p))).modNat = ⟨0, hp⟩ from fun _ ↦ congrArg Prod.snd (finProdFinEquiv.left_inv _), hw]
        rw [Submodule.Quotient.mk_eq_zero]; change normWedge p y n w ∈ _; rw [h0]; exact Submodule.zero_mem _ }
@[simp] theorem normWedgeLift_ιMulti {V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) [Module (ZMod p) V] (y : Module.End (ZMod p) V) (hy : y ^ p = 1) (n : ℕ) (w : Fin n → V) :
    normWedgeLift p hp_odd y hy n (exteriorPower.ιMulti (ZMod p) n w) = Submodule.Quotient.mk ⟨normWedge p y n w, normWedge_mem_ker p hp_odd y hy n w⟩ := by simp [normWedgeLift]

theorem normWedgeLift_comp_equivariant {U V : Type*} [AddCommGroup U] [AddCommGroup V] (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    [Module (ZMod p) U] [Module (ZMod p) V] (yV xV : Module.End (ZMod p) V) (hyV : yV ^ p = 1) (hxyV : ∀ v, xV (yV v) = yV (xV v))
    (xU : Module.End (ZMod p) U) (sec : U →ₗ[ZMod p] V) (hsec_tr : ∀ u : U, ∑ j : Fin p, (yV ^ j.1) (sec (xU u) - xV (sec u)) = 0) (n : ℕ)
    (hker : ∀ v ∈ LinearMap.ker (extMap (n * p) yV - 1), extMap (n * p) xV v ∈ LinearMap.ker (extMap (n * p) yV - 1))
    (hrng : ∀ v ∈ LinearMap.range (extMap (n * p) yV - 1), extMap (n * p) xV v ∈ LinearMap.range (extMap (n * p) yV - 1)) (z : ⋀[ZMod p]^n U) :
    normWedgeLift p hp_odd yV hyV n (exteriorPower.map n sec (extMap n xU z)) = subquotEnd (extMap (n * p) xV) hker hrng (normWedgeLift p hp_odd yV hyV n (exteriorPower.map n sec z)) := by
  have hsub0 : ∀ w₁ w₂ : Fin n → V, (∀ i, ∑ j : Fin p, (yV ^ j.1) (w₁ i - w₂ i) = 0) →
      normWedgeLift p hp_odd yV hyV n (exteriorPower.ιMulti (ZMod p) n w₁) = normWedgeLift p hp_odd yV hyV n (exteriorPower.ιMulti (ZMod p) n w₂) := fun w₁ w₂ hd ↦ by
    have hind : ∀ r ≤ n, normWedgeLift p hp_odd yV hyV n (exteriorPower.ιMulti (ZMod p) n fun i ↦ if i.1 < r then w₁ i else w₂ i) = normWedgeLift p hp_odd yV hyV n (exteriorPower.ιMulti (ZMod p) n w₂) := fun r ↦ by
      induction r with | zero => intro _; simp | succ r ih =>
        intro hr; let idx : Fin n := ⟨r, hr⟩; let cur : Fin n → V := fun i ↦ if i.1 < r then w₁ i else w₂ i
        rw [show (fun i : Fin n ↦ if i.1 < r + 1 then w₁ i else w₂ i) = Function.update cur idx (cur idx + (w₁ idx - w₂ idx)) from funext fun i ↦
            if hi : i = idx then (by subst hi; simp [cur, idx]) else (by rw [Function.update_of_ne hi]; simp [cur, show i.1 < r + 1 ↔ i.1 < r by have : i.1 ≠ r := fun h ↦ hi (Fin.ext h); omega]),
          (exteriorPower.ιMulti (ZMod p) n).map_update_add, map_add, Function.update_eq_self, normWedgeLift_ιMulti,
          show (Submodule.Quotient.mk ⟨normWedge p yV n (Function.update cur idx (w₁ idx - w₂ idx)), _⟩ : Subquot (LinearMap.ker (extMap (n * p) yV - 1)) (LinearMap.range (extMap (n * p) yV - 1))) = 0 by
            rw [Submodule.Quotient.mk_eq_zero]; change normWedge p yV n _ ∈ _; rw [normWedge_update_zero_sum p yV n cur idx _ (hd idx)]; exact Submodule.zero_mem _, add_zero, ih (by omega)]
    simpa [show (fun i : Fin n ↦ if i.1 < n then w₁ i else w₂ i) = w₁ from funext fun i ↦ by simp [i.2]] using hind n le_rfl
  refine LinearMap.congr_fun ?_ z; apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, extMap, exteriorPower.map_apply_ιMulti, normWedgeLift_ιMulti, subquotEnd_mkQ]
  have hxpow : ∀ k v, xV ((yV ^ k) v) = (yV ^ k) (xV v) := fun k v ↦ by induction k with | zero => rfl | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hxyV, ih]
  have hact : extMap (n * p) xV (normWedge p yV n (sec ∘ w)) = normWedge p yV n (xV ∘ sec ∘ w) := by rw [normWedge, normWedge, extMap, exteriorPower.map_apply_ιMulti]; congr 1; funext t; exact hxpow (t.1 % p) _
  rw [show (Submodule.Quotient.mk ⟨extMap (n * p) xV (normWedge p yV n (sec ∘ w)), _⟩ : Subquot (LinearMap.ker (extMap (n * p) yV - 1)) (LinearMap.range (extMap (n * p) yV - 1))) =
      normWedgeLift p hp_odd yV hyV n (exteriorPower.ιMulti (ZMod p) n (xV ∘ sec ∘ w)) by rw [normWedgeLift_ιMulti]; congr 1; exact Subtype.ext hact, ← normWedgeLift_ιMulti]
  exact hsub0 (sec ∘ xU ∘ w) (xV ∘ sec ∘ w) fun i ↦ hsec_tr (w i)

theorem exteriorMap_contractLeft (h : W →ₗ[K] W) (d : Module.Dual K W) (s : ExteriorAlgebra K W) :
    ExteriorAlgebra.map h (CliffordAlgebra.contractLeft (d ∘ₗ h) s) = CliffordAlgebra.contractLeft d (ExteriorAlgebra.map h s) := by
  induction s using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap]
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | ι_mul _ m hx =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hx, map_mul,
      show ExteriorAlgebra.map h (CliffordAlgebra.ι (0 : QuadraticForm K W) m) = CliffordAlgebra.ι (0 : QuadraticForm K W) (h m) from ExteriorAlgebra.map_apply_ι h m, CliffordAlgebra.contractLeft_ι_mul]; rfl

end ContractionAndNormWedge

/-! ### 4 & 5. Lie Derivation, Hodge Duality, Gysin Exact Sequence, and Half-Spin Separation -/
section LieDerivationAndHalfSpin
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

@[expose] noncomputable def derivationExt (r : ℕ) (N : Module.End K M) : Module.End K (⋀[K]^r M) :=
  exteriorPower.alternatingMapLinearEquiv <| AlternatingMap.mk (MultilinearMap.mk'
      (fun v ↦ ∑ i : Fin r, exteriorPower.ιMulti K r (Function.update v i (N (v i))))
      (fun v j x y ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact if hij : i = j then (by subst hij; simp only [Function.update_self, Function.update_idem, map_add, (exteriorPower.ιMulti K r).map_update_add])
          else (by simp only [Function.update_of_ne hij]; rw [← Function.update_comm hij (N (v i)), ← Function.update_comm hij (N (v i)), ← Function.update_comm hij (N (v i)), (exteriorPower.ιMulti K r).map_update_add]))
      (fun v j c x ↦ by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact if hij : i = j then (by subst hij; simp only [Function.update_self, Function.update_idem, map_smul, (exteriorPower.ιMulti K r).map_update_smul])
          else (by simp only [Function.update_of_ne hij]; rw [← Function.update_comm hij (N (v i)), ← Function.update_comm hij (N (v i)), (exteriorPower.ιMulti K r).map_update_smul])))
    (fun v j k hv hjk ↦ by
      change ∑ i : Fin r, exteriorPower.ιMulti K r (Function.update v i (N (v i))) = 0
      rw [← Finset.sum_subset (Finset.subset_univ ({j, k} : Finset (Fin r)))]
      · rw [Finset.sum_pair hjk, show Function.update v k (N (v k)) = (Function.update v j (N (v j))) ∘ Equiv.swap j k from funext fun l ↦
            if hlj : l = j then (by subst hlj; simp [Function.update_of_ne hjk, Function.update_of_ne hjk.symm, hv])
            else if hlk : l = k then (by subst hlk; simp [hv]) else (by simp [Function.update_of_ne hlk, Function.update_of_ne hlj, Equiv.swap_apply_of_ne_of_ne hlj hlk]),
          (exteriorPower.ιMulti K r).map_swap _ hjk, add_neg_cancel]
      · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact (exteriorPower.ιMulti K r).map_eq_zero_of_eq _ (i := j) (j := k) (by rw [Function.update_of_ne (Ne.symm hi.1), Function.update_of_ne (Ne.symm hi.2), hv]) hjk)
@[simp] theorem derivationExt_ιMulti (r : ℕ) (N : Module.End K M) (v : Fin r → M) :
    derivationExt r N (exteriorPower.ιMulti K r v) = ∑ i : Fin r, exteriorPower.ιMulti K r (Function.update v i (N (v i))) := by simp [derivationExt]
theorem derivationExt_add (r : ℕ) (A B : Module.End K M) : derivationExt r (A + B) = derivationExt r A + derivationExt r B := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, derivationExt_ιMulti, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (exteriorPower.ιMulti K r).map_update_add _ _ _ _
theorem derivationExt_smul (r : ℕ) (c : K) (A : Module.End K M) : derivationExt r (c • A) = c • derivationExt r A := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, derivationExt_ιMulti, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (exteriorPower.ιMulti K r).map_update_smul _ _ _ _
theorem derivationExt_sub (r : ℕ) (A B : Module.End K M) : derivationExt r (A - B) = derivationExt r A - derivationExt r B := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul K B, derivationExt_add, derivationExt_smul, neg_one_smul]
private lemma derivationExt_one (A : Module.End K M) : derivationExt 1 A = extMap 1 A := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, derivationExt_ιMulti, Fin.sum_univ_one, extMap, exteriorPower.map_apply_ιMulti]; congr 1; funext i; fin_cases i; simp

theorem derivationExt_bracket (r : ℕ) (A B : Module.End K M) :
    derivationExt r A * derivationExt r B - derivationExt r B * derivationExt r A = derivationExt r (A * B - B * A) := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, Module.End.mul_apply, derivationExt_ιMulti, map_sum]
  have hcomp : ∀ P Q : Module.End K M, ∑ i : Fin r, ∑ j : Fin r, exteriorPower.ιMulti K r (Function.update (Function.update v i (Q (v i))) j (P (Function.update v i (Q (v i)) j))) =
      (∑ i : Fin r, exteriorPower.ιMulti K r (Function.update v i (P (Q (v i))))) + ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, exteriorPower.ιMulti K r (Function.update (Function.update v i (Q (v i))) j (P (v j))) := fun P Q ↦ by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hcross : ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, exteriorPower.ιMulti K r (Function.update (Function.update v i (B (v i))) j (A (v j))) =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, exteriorPower.ιMulti K r (Function.update (Function.update v i (A (v i))) j (B (v j))) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    exact Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun ⟨_, _⟩ hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase (Finset.mem_sigma.mp hp).2).symm, Finset.mem_univ _⟩⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨i, j⟩ hp ↦ ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase (Finset.mem_sigma.mp hp).2).symm, Finset.mem_univ _⟩⟩, rfl⟩)
      (fun ⟨i, j⟩ hp ↦ by congr 1; exact Function.update_comm (Finset.ne_of_mem_erase (Finset.mem_sigma.mp hp).2).symm (B (v i)) (A (v j)) v)
  rw [hcomp A B, hcomp B A, hcross, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ ((exteriorPower.ιMulti K r).map_update_sub _ _ _ _).symm

private lemma exteriorPower_map_derivationExt {M' : Type*} [AddCommGroup M'] [Module K M'] (g : M →ₗ[K] M') {A : Module.End K M} {B : Module.End K M'} (hg : ∀ x, g (A x) = B (g x)) (r : ℕ) :
    (exteriorPower.map r g).comp (derivationExt r A) = (derivationExt r B).comp (exteriorPower.map r g) := by
  apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, derivationExt_ιMulti, map_sum, exteriorPower.map_apply_ιMulti]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ <| funext fun j ↦ if hji : j = i then (by subst hji; simp [hg]) else (by simp [Function.update_of_ne hji])
theorem commute_derivationExt_extMap (r : ℕ) {E u : Module.End K M} (hcomm : Commute E u) : Commute (derivationExt r E) (extMap r u) :=
  (exteriorPower_map_derivationExt u (fun x ↦ (LinearMap.congr_fun hcomm x).symm) r).symm

private lemma derivationExt_wedge (N : Module.End K M) (a b : ℕ) (x : ⋀[K]^a M) (y : ⋀[K]^b M) :
    derivationExt (a + b) N (exteriorPower.wedge K M a b x y) = exteriorPower.wedge K M a b (derivationExt a N x) y + exteriorPower.wedge K M a b x (derivationExt b N y) := by
  have hEq : (exteriorPower.wedge K M a b).compr₂ (derivationExt (a + b) N) = (exteriorPower.wedge K M a b).compl₁₂ (derivationExt a N) LinearMap.id + (exteriorPower.wedge K M a b).compl₁₂ LinearMap.id (derivationExt b N) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u; apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    change derivationExt (a + b) N (exteriorPower.wedge K M a b (exteriorPower.ιMulti K a u) (exteriorPower.ιMulti K b v)) = _
    simp only [exteriorPower.wedge_ιMulti, derivationExt_ιMulti, map_sum, LinearMap.sum_apply, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ congrArg _ <| funext fun k ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k)
      (Finset.sum_congr rfl fun i _ ↦ congrArg _ <| funext fun k ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k)
    · exact if hji : j = i then (by subst hji; simp [Fin.append_left])
        else (by rw [Function.update_of_ne (fun h ↦ hji (Fin.ext (by have := congrArg Fin.val h; simpa using this))), Fin.append_left, Function.update_of_ne hji])
    · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega), Fin.append_right]
    · rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega), Fin.append_left]
    · exact if hji : j = i then (by subst hji; simp [Fin.append_right])
        else (by rw [Function.update_of_ne (fun h ↦ hji (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))), Fin.append_right, Function.update_of_ne hji])
  exact LinearMap.congr_fun (LinearMap.congr_fun hEq x) y
private lemma derivationExt_cast (A : Module.End K M) {a b : ℕ} (h : a = b) (k : ℕ) (z : ⋀[K]^a M) : (derivationExt b A ^ k) (extCastEquiv h z) = extCastEquiv h ((derivationExt a A ^ k) z) := by subst h; rfl

theorem derivationExt_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) (N : Module.End K M) : (derivationExt r N) ^ p = derivationExt r (N ^ p) := by
  induction r with
  | zero =>
    have h0 : ∀ A : Module.End K M, derivationExt 0 A = 0 := fun A ↦ by apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v; simp
    rw [h0 N, h0 (N ^ p), zero_pow (Fact.out : p.Prime).ne_zero]
  | succ r ih =>
    let L := TensorProduct.lift (exteriorPower.wedge K M 1 r); let D₁ : Module.End K ((⋀[K]^1 M) ⊗[K] (⋀[K]^r M)) := TensorProduct.map (derivationExt 1 N) 1; let D₂ : Module.End K ((⋀[K]^1 M) ⊗[K] (⋀[K]^r M)) := TensorProduct.map 1 (derivationExt r N)
    have hcomm : Commute D₁ D₂ := by rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro a b; simp [D₁, D₂]
    have hinter : ∀ k z, (derivationExt (1 + r) N ^ k) (L z) = L (((D₁ + D₂) ^ k) z) := fun k ↦ by
      induction k with | zero => intro _; rfl | succ k ihk =>
        intro z; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihk]; generalize ((D₁ + D₂) ^ k) z = w
        induction w using TensorProduct.inductionOn with | tmul a b => simpa [L, D₁, D₂] using derivationExt_wedge N 1 r a b | add _ _ hu hv => simp [map_add, hu, hv]
    have htp : ∀ {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] (f : Module.End K U) (g : Module.End K V) (k : ℕ), TensorProduct.map f g ^ k = TensorProduct.map (f ^ k) (g ^ k) := fun f g k ↦ by
      induction k with | zero => apply TensorProduct.ext'; intro _ _; simp | succ k ihk => rw [pow_succ', ihk, pow_succ', pow_succ']; apply TensorProduct.ext'; intro _ _; simp
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v; change (derivationExt (r + 1) N ^ p) (exteriorPower.ιMulti K (r + 1) v) = _
    rw [ιMulti_succ_eq_wedge r v, derivationExt_cast N (Nat.add_comm 1 r) p, ← pow_one (derivationExt (r + 1) (N ^ p)), derivationExt_cast (N ^ p) (Nat.add_comm 1 r) 1, pow_one]; congr 1
    have h := hinter p (exteriorPower.ιMulti K 1 (fun _ ↦ v 0) ⊗ₜ[K] exteriorPower.ιMulti K r (v ∘ Fin.succ))
    rw [add_pow_prime_end p hcomm, htp, htp, one_pow, one_pow, derivationExt_one N, extMap_pow, ← derivationExt_one (N ^ p), ih] at h; simpa [L, derivationExt_wedge] using h

theorem derivationExt_pow_of_sq_zero (r : ℕ) {E : Module.End K M} (hE2 : E ^ 2 = 0) :
    ∀ (j : ℕ) (v : Fin r → M), ((derivationExt r E) ^ j) (exteriorPower.ιMulti K r v) =
      (j.factorial : K) • ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j, exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i) := by
  classical; have hE0 : ∀ x : M, E (E x) = 0 := fun x ↦ by simpa [sq, Module.End.mul_apply] using LinearMap.congr_fun hE2 x
  intro j; induction j with | zero => intro v; simp [Finset.powersetCard_zero] | succ j ih =>
    intro v; rw [pow_succ', Module.End.mul_apply, ih v, map_smul, map_sum]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j, derivationExt r E (exteriorPower.ιMulti K r (fun i ↦ if i ∈ S then E (v i) else v i)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k ∉ S), exteriorPower.ιMulti K r (fun i ↦ if i ∈ insert k S then E (v i) else v i) := fun S _ ↦ by
      rw [derivationExt_ιMulti, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ S),
        Finset.sum_eq_zero fun k hk ↦ (exteriorPower.ιMulti K r).map_coord_zero k (by simp [show k ∈ S by simpa using (Finset.mem_filter.mp hk).2, hE0]), add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ congrArg _ <| funext fun i ↦ if hik : i = k then (by subst hik; simp [(Finset.mem_filter.mp hk).2]) else (by simp [hik])
    have hfib : ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j, ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k ∉ S), exteriorPower.ιMulti K r (fun i ↦ if i ∈ insert k S then E (v i) else v i) =
        ∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard (j + 1), ∑ _k ∈ T, exteriorPower.ιMulti K r (fun i ↦ if i ∈ T then E (v i) else v i) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      exact Finset.sum_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩)
        (fun ⟨S, k⟩ hp ↦ by rw [Finset.mem_sigma] at hp ⊢; exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hp.2).2, (Finset.mem_powersetCard.mp hp.1).2]⟩, Finset.mem_insert_self k S⟩)
        (fun ⟨S₁, k₁⟩ hp₁ ⟨S₂, k₂⟩ hp₂ heq ↦ by
          have hk1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2; have hk2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
          have h2 : k₁ = k₂ := (by simpa using congrArg Sigma.snd heq); subst h2
          have hS : S₁ = S₂ := (by simpa [Finset.erase_insert hk1, Finset.erase_insert hk2] using congrArg (·.erase k₁) (show insert k₁ S₁ = insert k₁ S₂ by simpa using congrArg Sigma.fst heq)); subst hS; rfl)
        (fun ⟨T, k⟩ hT ↦ by rw [Finset.mem_sigma] at hT; exact ⟨⟨T.erase k, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hT.2, (Finset.mem_powersetCard.mp hT.1).2]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase k T⟩⟩, by ext1; exact Finset.insert_erase hT.2; simp⟩) (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hterm, hfib,
      show ∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard (j + 1), ∑ _k ∈ T, _ = ((j + 1 : ℕ) : K) • ∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard (j + 1), _ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun T hT ↦ by rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, ← Nat.cast_smul_eq_nsmul K], smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]

noncomputable def derivationExtHodgeEquiv (K : Type*) [Field K] {d r : ℕ} (hr : r ≤ d) : (⋀[K]^r (Fin d → K)) ≃ₗ[K] (⋀[K]^(d - r) (Fin d → K)) := by
  have hrs : r + (d - r) = finrank K (Fin d → K) := by rw [finrank_fin_fun]; omega
  let vol := (extCastEquiv (finrank_fin_fun (R := K) (n := d))).trans (Pi.basisFun K (Fin d)).exteriorPowerTopEquiv
  have hB : (exteriorPower.wedgePairing vol hrs).IsPerfPair := inferInstance
  exact (LinearEquiv.ofBijective (exteriorPower.wedgePairing vol hrs) hB.bijective_left).trans
    ((LinearEquiv.ofBijective (exteriorPower.pairingDual K (Fin d → K) (d - r)) (exteriorPower.bijective_pairingDual K (Fin d → K) (d - r))).symm.trans (extMapLinearEquiv (d - r) (dualShiftEquiv K d)))

theorem derivationExtHodgeEquiv_comm {d r : ℕ} (hr : r ≤ d) (x : ⋀[K]^r (Fin d → K)) :
    derivationExtHodgeEquiv K hr (derivationExt r (shift K d) x) = derivationExt (d - r) (shift K d) (derivationExtHodgeEquiv K hr x) := by
  have hrs : r + (d - r) = finrank K (Fin d → K) := by rw [finrank_fin_fun]; omega
  let b := Pi.basisFun K (Fin d); let vol := (extCastEquiv (finrank_fin_fun (R := K) (n := d))).trans b.exteriorPowerTopEquiv
  let B := exteriorPower.wedgePairing vol hrs; have hB : B.IsPerfPair := inferInstance; let eW := LinearEquiv.ofBijective B hB.bijective_left
  let eP := LinearEquiv.ofBijective (exteriorPower.pairingDual K (Fin d → K) (d - r)) (exteriorPower.bijective_pairingDual K (Fin d → K) (d - r))
  have htop : derivationExt d (shift K d) = 0 := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v; change derivationExt d (shift K d) (exteriorPower.ιMulti K d v) = 0
    rw [b.exteriorPower_ιMulti_eq_det_smul v, map_smul, derivationExt_ιMulti, Finset.sum_eq_zero fun i _ ↦ by
      simp only [b, Pi.basisFun_apply, shift_single]; split_ifs with hi
      · exact (exteriorPower.ιMulti K d).map_eq_zero_of_eq _ (i := i) (j := ⟨i.1 - 1, by omega⟩) (by rw [Function.update_self, Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]; rfl) (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      · exact (exteriorPower.ιMulti K d).map_coord_zero i (Function.update_self i 0 _), smul_zero]
  have heW : eW (derivationExt r (shift K d) x) = (derivationExt (d - r) (-shift K d)).dualMap (eW x) := LinearMap.ext fun y ↦ by
    change B (derivationExt r (shift K d) x) y = B x (derivationExt (d - r) (-shift K d) y)
    rw [show (-shift K d : Module.End K (Fin d → K)) = (-1 : K) • shift K d by simp, derivationExt_smul, neg_one_smul, LinearMap.neg_apply, map_neg]; refine eq_neg_of_add_eq_zero_left ?_
    change (hrs ▸ vol.toLinearMap) (exteriorPower.wedge K _ r (d - r) (derivationExt r (shift K d) x) y) + (hrs ▸ vol.toLinearMap) (exteriorPower.wedge K _ r (d - r) x (derivationExt (d - r) (shift K d) y)) = 0
    rw [← map_add, ← derivationExt_wedge, (fun {m} (h : m = d) ↦ by subst h; exact htop : ∀ {m}, m = d → derivationExt m (shift K d) = 0) (Nat.add_sub_of_le hr), LinearMap.zero_apply, map_zero]
  have heDual : ∀ (A : Module.End K (Fin d → K)) α, eP.symm ((derivationExt (d - r) A).dualMap α) = derivationExt (d - r) A.dualMap (eP.symm α) := fun A α ↦ by
    have hP : (exteriorPower.pairingDual K (Fin d → K) (d - r)).comp (derivationExt (d - r) A.dualMap) = (derivationExt (d - r) A).dualMap.comp (exteriorPower.pairingDual K (Fin d → K) (d - r)) := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro φ; apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.dualMap_apply, derivationExt_ιMulti, map_sum, LinearMap.sum_apply, exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_apply, Matrix.of_apply]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← Finset.smul_sum, ← Finset.smul_sum]; congr 1
      refine Fintype.sum_equiv σ _ _ fun j ↦ Finset.prod_congr rfl fun i _ ↦ if hij : i = j then (by subst hij; simp) else (by simp [Function.update_of_ne hij, Function.update_of_ne (fun h ↦ hij (σ.injective h))])
    apply eP.injective; rw [eP.apply_symm_apply]; symm; change exteriorPower.pairingDual K (Fin d → K) (d - r) (derivationExt (d - r) A.dualMap (eP.symm α)) = _
    rw [LinearMap.congr_fun hP (eP.symm α)]; exact congrArg (derivationExt (d - r) A).dualMap (eP.apply_symm_apply α)
  change extMapLinearEquiv (d - r) (dualShiftEquiv K d) (eP.symm (eW (derivationExt r (shift K d) x))) = _
  rw [heW, heDual]; exact LinearMap.congr_fun (exteriorPower_map_derivationExt (dualShiftEquiv K d).toLinearMap (dualShiftEquiv_comm K d) (d - r)) (eP.symm (eW x))

theorem blockCount_one_add_derivationExt_sub {d r : ℕ} (hr : r ≤ d) (c : ℕ) : blockCount (1 + derivationExt r (shift K d)) c = blockCount (1 + derivationExt (d - r) (shift K d)) c :=
  blockCount_conj _ _ (derivationExtHodgeEquiv K hr) (fun x ↦ by simp [derivationExtHodgeEquiv_comm]) c
@[expose] def gradedOffset (w m a d : ℤ) : ℤ := 2 * w + m - 1 - a * (d - 1)
theorem graded_block_offset_parity (w m a d : ℤ) : gradedOffset w m a d ≡ m - (a * (d - 1) + 1) [ZMOD 2] ∧ (Even d → (Even (gradedOffset w m a d) ↔ (m % 2 = (a + 1) % 2))) := by
  refine ⟨Int.modEq_iff_dvd.mpr ⟨-w, by dsimp [gradedOffset]; ring⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  subst hk; dsimp [gradedOffset]; rw [show 2 * w + m - 1 - a * (k + k - 1) = 2 * (w - a * k) + m + a - 1 by ring]
  exact ⟨fun ⟨t, ht⟩ ↦ by omega, fun hmod ↦ ⟨w - a * k + (m + a - 1) / 2, by omega⟩⟩

theorem gysin_short_exact_jordanBlock (d r : ℕ) :
    ∃ (ι : (⋀[K]^(r + 1) (Fin d → K)) →ₗ[K] (⋀[K]^(r + 1) (Fin (d + 1) → K))) (π : (⋀[K]^(r + 1) (Fin (d + 1) → K)) →ₗ[K] (⋀[K]^r (Fin d → K))),
      Function.Injective ι ∧ Function.Surjective π ∧ LinearMap.range ι = LinearMap.ker π ∧
      (∀ x, ι (derivationExt (r + 1) (shift K d) x) = derivationExt (r + 1) (shift K (d + 1)) (ι x)) ∧ (∀ x, π (derivationExt (r + 1) (shift K (d + 1)) x) = derivationExt r (shift K d) (π x)) ∧
      (∀ x, ι (extMap (r + 1) (jordanBlock K d) x) = extMap (r + 1) (jordanBlock K (d + 1)) (ι x)) ∧ (∀ x, π (extMap (r + 1) (jordanBlock K (d + 1)) x) = extMap r (jordanBlock K d) (π x)) := by
  let ι := exteriorPower.map (r + 1) (gysinIncl K d); let φ : (Fin (d + 1) → K) →ₗ[K] K := LinearMap.proj (R := K) (Fin.last d)
  let π := (exteriorPower.map r (gysinProj K d)).comp (extContract φ r)
  let eLast : Fin (d + 1) → K := Pi.single (Fin.last d) 1; let wPrev : Fin d → K := if h : 1 ≤ d then Pi.single ⟨d - 1, by omega⟩ 1 else 0
  let s : (⋀[K]^r (Fin d → K)) →ₗ[K] (⋀[K]^(r + 1) (Fin (d + 1) → K)) := (extCastEquiv (Nat.add_comm 1 r)).toLinearMap.comp (((exteriorPower.wedge K (Fin (d + 1) → K) 1 r) (exteriorPower.ιMulti K 1 (fun _ ↦ eLast))).comp (exteriorPower.map r (gysinIncl K d)))
  have hpi : (gysinProj K d).comp (gysinIncl K d) = LinearMap.id := LinearMap.ext fun v ↦ funext fun i ↦ Fin.snoc_castSucc v 0 i
  have hι_inj : Function.Injective ι := exteriorPower.map_injective (gysinProj K d) hpi
  have hπι : π.comp ι = 0 := by apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u; simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.zero_apply, π, ι, exteriorPower.map_apply_ιMulti, extContract_ιMulti, map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [φ, gysinIncl]
  have hπs : π.comp s = LinearMap.id := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply, π, s, LinearEquiv.coe_coe, exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti, extCastEquiv_ιMulti, append_one_cast, extContract_ιMulti, map_sum, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero fun _ _ ↦ by simp [φ, gysinIncl], add_zero]
    simp only [φ, eLast, Fin.val_zero, pow_zero, one_mul, LinearMap.proj_apply, Fin.cons_zero, Pi.single_eq_same, one_smul, exteriorPower.map_apply_ιMulti]; congr 1; funext j; simp [Fin.succAbove_zero, LinearMap.congr_fun hpi (u j)]
  have hπ_surj : Function.Surjective π := fun y ↦ ⟨s y, LinearMap.congr_fun hπs y⟩
  have hexact : LinearMap.range ι = LinearMap.ker π := by
    refine Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun hπι x) ?_
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, exteriorPower.finrank_eq, exteriorPower.finrank_eq, finrank_fin_fun, finrank_fin_fun, Nat.choose_succ_succ] at hrn
    rw [LinearMap.finrank_range_of_inj hι_inj, exteriorPower.finrank_eq, finrank_fin_fun]; omega
  have hι_der : ∀ k x, exteriorPower.map k (gysinIncl K d) (derivationExt k (shift K d) x) = derivationExt k (shift K (d + 1)) (exteriorPower.map k (gysinIncl K d) x) := fun k x ↦ LinearMap.congr_fun (exteriorPower_map_derivationExt (gysinIncl K d) (gysinIncl_shift d) k) x
  have hι_ext : ∀ k x, exteriorPower.map k (gysinIncl K d) (extMap k (jordanBlock K d) x) = extMap k (jordanBlock K (d + 1)) (exteriorPower.map k (gysinIncl K d) x) := fun k ↦ LinearMap.congr_fun <| by rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact LinearMap.ext fun v ↦ by simp [jordanBlock, map_add, gysinIncl_shift]
  have hshLast : shift K (d + 1) eLast = gysinIncl K d wPrev := by
    rw [show eLast = Pi.single (Fin.last d) 1 from rfl, shift_single]; funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact if hd : 1 ≤ d then (by simp only [gysinIncl, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Fin.val_last, hd, ↓reduceDIte, Pi.single_apply, Fin.ext_iff, Fin.val_mk]; rw [if_neg (by omega)]) else (by simp [gysinIncl, hd])
    · have hd : 1 ≤ d := Nat.succ_le_of_lt i.2; simp only [gysinIncl, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, wPrev, hd, ↓reduceDIte, Fin.val_last, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_mk]; rfl
  have hder1 : derivationExt 1 (shift K (d + 1)) (exteriorPower.ιMulti K 1 (fun _ ↦ eLast)) = exteriorPower.map 1 (gysinIncl K d) (exteriorPower.ιMulti K 1 (fun _ ↦ wPrev)) := by rw [derivationExt_ιMulti, Fin.sum_univ_one, exteriorPower.map_apply_ιMulti]; congr 1; funext i; fin_cases i; exact hshLast
  have hwedge_mem : ∀ (u : ⋀[K]^1 (Fin d → K)) (v : ⋀[K]^r (Fin d → K)), π (extCastEquiv (Nat.add_comm 1 r) (exteriorPower.wedge K _ 1 r (exteriorPower.map 1 (gysinIncl K d) u) (exteriorPower.map r (gysinIncl K d) v))) = 0 := fun u v ↦ by
    rw [← exteriorPower_map_wedge, (fun {a b} (h : a = b) (w : ⋀[K]^a (Fin d → K)) ↦ by subst h; rfl : ∀ {a b} (h : a = b) w, extCastEquiv h (exteriorPower.map a (gysinIncl K d) w) = exteriorPower.map b (gysinIncl K d) (extCastEquiv h w)) (Nat.add_comm 1 r)]; exact LinearMap.congr_fun hπι _
  have hsplit : ∀ (T : Module.End K (⋀[K]^(r + 1) (Fin (d + 1) → K))) (Td : Module.End K (⋀[K]^(r + 1) (Fin d → K))) (Tq : Module.End K (⋀[K]^r (Fin d → K))), (∀ a, T (ι a) = ι (Td a)) → (∀ b, π (T (s b)) = Tq b) → ∀ x, π (T x) = Tq (π x) := fun T Td Tq hTι hTs x ↦ by
    obtain ⟨a, ha⟩ : x - s (π x) ∈ LinearMap.range ι := by rw [hexact, LinearMap.mem_ker, map_sub, LinearMap.congr_fun hπs, sub_self]
    rw [show x = ι a + s (π x) by rw [ha, sub_add_cancel], map_add, map_add, hTι, LinearMap.congr_fun hπι, zero_add, hTs, map_add, LinearMap.congr_fun hπι, zero_add, LinearMap.congr_fun hπs]
  refine ⟨ι, π, hι_inj, hπ_surj, hexact, hι_der (r + 1), ?_, hι_ext (r + 1), ?_⟩
  · refine hsplit _ (derivationExt (r + 1) (shift K d)) (derivationExt r (shift K d)) (fun a ↦ (hι_der (r + 1) a).symm) fun b ↦ ?_
    change π (derivationExt (r + 1) (shift K (d + 1)) (extCastEquiv (Nat.add_comm 1 r) _)) = _
    rw [← pow_one (derivationExt (r + 1) _), derivationExt_cast _ (Nat.add_comm 1 r) 1, pow_one, derivationExt_wedge, map_add, map_add, hder1, hwedge_mem, zero_add, ← hι_der r b]; exact LinearMap.congr_fun hπs _
  · refine hsplit _ (extMap (r + 1) (jordanBlock K d)) (extMap r (jordanBlock K d)) (fun a ↦ (hι_ext (r + 1) a).symm) fun b ↦ ?_
    change π (extMap (r + 1) (jordanBlock K (d + 1)) (extCastEquiv (Nat.add_comm 1 r) _)) = _
    rw [← extCastEquiv_extMap, extMap_wedge, ← derivationExt_one, jordanBlock, derivationExt_add, derivationExt_one, extMap_one, LinearMap.add_apply, Module.End.one_apply, hder1, map_add, LinearMap.add_apply, map_add, map_add, ← hι_ext r b, hwedge_mem, add_zero]; exact LinearMap.congr_fun hπs _

theorem half_spin_sep_of_hasParity_extMap (p : ℕ) [Fact p.Prime] [FiniteDimensional K M] (f : Module.End K M)
    (hpar : ∀ r, HasParity p (extMap r f) ((r + 1 : ℕ) : ZMod 2)) : HasParity p (extEven f) 1 ∧ HasParity p (extOdd f) 0 ∧ ¬ SameModIp p (extEven f) (extOdd f) := by
  have hp : p.Prime := Fact.out
  have hEven : HasParity p (extEven f) 1 := hasParity_piMap fun r ↦ by have := hpar r.1.1; rw [Nat.cast_add, zmod2_cast_even r.2, zero_add, Nat.cast_one] at this; exact this
  have hOdd : HasParity p (extOdd f) 0 := hasParity_piMap fun r ↦ by have := hpar r.1.1; rw [Nat.cast_add, zmod2_cast_odd r.2, Nat.cast_one, zmod2_add_self] at this; exact this
  refine ⟨hEven, hOdd, fun hsame ↦ ?_⟩
  have h1_ev : 1 ≤ blockCount (extEven f) 1 := by
    rw [extEven, blockCount_piMap]
    exact (by simp [blockCount_extMap_zero] : blockCount (extMap 0 f) 1 = 1) ▸ Finset.single_le_sum (f := fun r : {r : Fin (finrank K M + 1) // Even r.1} ↦ blockCount (extMap r.1.1 f) 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨⟨0, Nat.zero_lt_succ _⟩, Even.zero⟩)
  exact one_ne_zero (by simpa using hOdd 1 hp.not_dvd_one (by rw [← hsame 1 hp.not_dvd_one]; omega) : (1 : ZMod 2) = 0)
theorem n1_extEven_ge_two [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) (heven : Even (finrank K M)) (h2 : 2 ≤ finrank K M) : 2 ≤ n1 (extEven f) := by
  classical; dsimp [n1]; rw [extEven, blockCount_piMap]
  let r₀ : {r : Fin (finrank K M + 1) // Even r.1} := ⟨⟨0, by omega⟩, Even.zero⟩; let r₁ : {r : Fin (finrank K M + 1) // Even r.1} := ⟨⟨finrank K M, by omega⟩, heven⟩
  have hne : r₀ ≠ r₁ := fun h ↦ by have := congrArg (fun x ↦ x.1.1) h; dsimp [r₀, r₁] at this; omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({r₀, r₁} : Finset _)) (f := fun r : {r : Fin (finrank K M + 1) // Even r.1} ↦ blockCount (extMap r.1.1 f) 1) (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne, show blockCount (extMap r₀.1.1 f) 1 = 1 by simp [r₀, blockCount_extMap_zero], show blockCount (extMap r₁.1.1 f) 1 = 1 by simp [r₁, blockCount_extMap_finrank hf]] at hle; omega
theorem n1_extOdd_eq_zero_of_parity (p : ℕ) [Fact p.Prime] [FiniteDimensional K M] (f : Module.End K M)
    (hodd : ∀ r : Fin (finrank K M + 1), Odd r.1 → HasParity p (extMap r.1 f) 0) : n1 (extOdd f) = 0 := by
  dsimp [n1]; rw [extOdd, blockCount_piMap]; exact Finset.sum_eq_zero fun r _ ↦ by_contra fun hne ↦ by have := hodd r.1 r.2 1 (Fact.out : p.Prime).not_dvd_one hne; simp at this
theorem half_spin_sep_of_n1_extOdd_zero [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) (heven : Even (finrank K M)) (h2 : 2 ≤ finrank K M) (hn1 : n1 (extOdd f) = 0) :
    ¬ ∃ e : ExtEven K M ≃ₗ[K] ExtOdd K M, ∀ x, e (extEven f x) = extOdd f (e x) := fun ⟨e, he⟩ ↦ by have := blockCount_conj _ _ e he 1; have := n1_extEven_ge_two hf heven h2; dsimp [n1] at *; omega
theorem sdim_extEven_sub_extOdd [FiniteDimensional K M] (p : ℕ) {f : Module.End K M} (hf : IsUnipotent f) :
    sdim p (extEven f) - sdim p (extOdd f) = ∑ r ∈ Finset.range (finrank K M + 1), (-1 : ZMod p) ^ r * sdim p (extMap r f) := by
  classical
  rw [extEven, extOdd, sdim_piMap p _ (fun r ↦ isUnipotent_extMap hf r.1.1), sdim_piMap p _ (fun r ↦ isUnipotent_extMap hf r.1.1), sum_fin_subtype_eq_filter Even, sum_fin_subtype_eq_filter Odd,
    show (Finset.range (finrank K M + 1)).filter Odd = (Finset.range (finrank K M + 1)).filter (fun k ↦ ¬ Even k) from by ext k; simp [Nat.not_even_iff_odd], Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ if hev : Even r then (by simp [hev, hev.neg_one_pow]) else (by simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow])
theorem half_spin_sep_of_sdim_ne [FiniteDimensional K M] (p : ℕ) {f : Module.End K M} (hne : sdim p (extEven f) ≠ sdim p (extOdd f)) :
    ¬ ∃ e : ExtEven K M ≃ₗ[K] ExtOdd K M, ∀ x, e (extEven f x) = extOdd f (e x) := fun ⟨e, he⟩ ↦ hne (sdim_conj p (extEven f) (extOdd f) e he)
theorem half_spin_sep_of_sdim_extMap [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) {f : Module.End K M} (hf : IsUnipotent f)
    (hsdim : ∀ r ≤ finrank K M, sdim p (extMap r f) = (-1 : ZMod p) ^ r * ((finrank K M).choose r : ZMod p)) :
    sdim p (extEven f) - sdim p (extOdd f) = (2 : ZMod p) ^ (finrank K M) ∧ ¬ ∃ e : ExtEven K M ≃ₗ[K] ExtOdd K M, ∀ x, e (extEven f x) = extOdd f (e x) := by
  have hdiff : sdim p (extEven f) - sdim p (extOdd f) = (2 : ZMod p) ^ (finrank K M) := by
    rw [sdim_extEven_sub_extOdd p hf, Finset.sum_congr rfl fun r hr ↦ by rw [hsdim r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num,
      ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)); have := (Fact.out : p.Prime).two_le; rcases hp_odd with ⟨k, hk⟩; omega
  refine ⟨hdiff, half_spin_sep_of_sdim_ne p fun hEq ↦ ?_⟩; rw [hEq, sub_self] at hdiff; exact pow_ne_zero (finrank K M) h2ne hdiff.symm

end LieDerivationAndHalfSpin

end

end JordanCore
