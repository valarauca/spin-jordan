/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.SymmetricAlgebra.Comul
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.Comul
import ForMathlib.RepresentationTheory.CoinvariantRetract
import ForMathlib.RepresentationTheory.GroupAlgebraIdempotent
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.RingTheory.Congruence.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RepresentationTheory.CharacterTwist
import TauCeti.RepresentationTheory.Symmetric.SignCharacter

/-!
# Symmetric and Signed-Alternating Tensor-Power Coinvariant Equivalences

1. Over an arbitrary `[CommRing R]` and arbitrary `[AddCommGroup M] [Module R M]` (no freeness or
   characteristic hypothesis), proves `SymmetricAlgebra.fromTensorPower`,
   `SymmetricAlgebra.coinvariantsEquivHomogeneous : Coinvariants (M^{⊗ n}) ≃ₗ[R] Sym^n M`, and
   naturality `SymmetricAlgebra.coinvariantsEquivHomogeneous_natural`.
2. Over an arbitrary `[CommRing R]`, identifies `exteriorPower.ker_fromTensorPower` as the span of
   repeated-entry pure tensors, and under `IsUnit (2 : R)` constructs
   `exteriorPower.coinvariantsSignEquiv : Coinvariants (M^{⊗ n} ⊗ sgn) ≃ₗ[R] ⋀^n M` with
   naturality `exteriorPower.coinvariantsSignEquiv_natural`.
3. Universal `Representation.charTwist_asAlgebraHom` and `[CommRing R]`-general `Module.Finite`
   instances for homogeneous `SymmetricAlgebra`, `TruncatedSymmetricAlgebra`, and `exteriorPower`.
-/

open scoped DirectSum TensorProduct

/-! ### Section 1: `Sym^n M ≃ₗ[R] Coinvariants (M^{⊗ n})` over Arbitrary `[CommRing R]` -/

namespace SymmetricAlgebra

section CoinvariantsEquiv

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Canonical surjection `M^{⊗ n} →ₗ[R] Sym^n M` sending `⨂ x_i ↦ ∏ ι(x_i)`. -/
noncomputable def fromTensorPower (n : ℕ) :
    (⨂[R] _ : Fin n, M) →ₗ[R] ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) :=
  PiTensorProduct.lift
    { toFun := fun x => ⟨∏ i : Fin n, ι R M (x i), by
        have hcard : ∀ s : Finset (Fin n),
            ∏ i ∈ s, ι R M (x i) ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M s.card := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
            exact SetLike.mul_mem_graded
              (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]) ih
        simpa using hcard Finset.univ⟩
      map_update_add' := fun x i a b => Subtype.ext <| by
        classical
        have herase (z : M) : ∏ j ∈ Finset.univ.erase i, ι R M (Function.update x i z j) =
            ∏ j ∈ Finset.univ.erase i, ι R M (x j) :=
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [Submodule.coe_add, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          Function.update_self, herase, _root_.map_add, add_mul]
      map_update_smul' := fun x i r a => Subtype.ext <| by
        classical
        simp only [SetLike.val_smul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          Function.update_self, _root_.map_smul, smul_mul_assoc]
        exact congrArg (fun t => r • (ι R M a * t)) (Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
            Function.update_of_ne (Finset.ne_of_mem_erase hj)]) }

@[simp]
theorem coe_fromTensorPower_tprod (n : ℕ) (x : Fin n → M) :
    (fromTensorPower R M n (PiTensorProduct.tprod R x) : SymmetricAlgebra R M) =
      ∏ i : Fin n, ι R M (x i) := by
  simp [fromTensorPower]

theorem fromTensorPower_surjective (n : ℕ) : Function.Surjective (fromTensorPower R M n) := by
  rintro ⟨y, hy⟩
  obtain ⟨w, hw⟩ := Submodule.pow_induction_on_left' (LinearMap.range (ι R M))
    (C := fun d u _ => ∃ w : ⨂[R] _ : Fin d, M,
      (fromTensorPower R M d w : SymmetricAlgebra R M) = u)
    (fun r => ⟨r • PiTensorProduct.tprod R Fin.elim0, by
      simp [_root_.map_smul, Algebra.algebraMap_eq_smul_one]⟩)
    (fun _ _ _ _ _ ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, by simp [_root_.map_add, h₁, h₂]⟩)
    (fun _ ⟨v, hv⟩ d _ _ ⟨w, hw⟩ => by
      obtain ⟨w', hw'⟩ := PiTensorProduct.induction_on w
        (motive := fun u => ∃ u' : ⨂[R] _ : Fin (d + 1), M,
          (fromTensorPower R M (d + 1) u' : SymmetricAlgebra R M) =
            ι R M v * (fromTensorPower R M d u : SymmetricAlgebra R M))
        (fun r x => ⟨r • PiTensorProduct.tprod R (Fin.cons v x), by
          simp [_root_.map_smul, Fin.prod_univ_succ]⟩)
        (fun _ _ ⟨wa, ha⟩ ⟨wb, hb⟩ => ⟨wa + wb, by simp [_root_.map_add, ha, hb, mul_add]⟩)
      exact ⟨w', hw'.trans (by rw [hv, hw])⟩) hy
  exact ⟨w, Subtype.ext hw⟩

private theorem tensorPower_gMul_perm (m k : ℕ) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin k))
    (u : TensorPower R m M) (v : TensorPower R k M) :
    GradedMonoid.GMul.mul (A := fun d => TensorPower R d M)
        (PiTensorProduct.reindexRepresentation R M (Fin m) σ u)
        (PiTensorProduct.reindexRepresentation R M (Fin k) τ v) =
      PiTensorProduct.reindexRepresentation R M (Fin (m + k))
        (finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv))
        (GradedMonoid.GMul.mul (A := fun d => TensorPower R d M) u v) := by
  refine PiTensorProduct.induction_on u (fun r₁ x => ?_) (fun u₁ u₂ ha hb => by
    simp only [TensorPower.gMul_eq_coe_linearMap, _root_.map_add, LinearMap.add_apply] at ha hb ⊢
    rw [ha, hb])
  refine PiTensorProduct.induction_on v (fun r₂ y => ?_) (fun v₁ v₂ ha hb => by
    simp only [TensorPower.gMul_eq_coe_linearMap, _root_.map_add] at ha hb ⊢
    rw [ha, hb])
  have hsmul : ∀ (a : TensorPower R m M) (b : TensorPower R k M) (c₁ c₂ : R),
      GradedMonoid.GMul.mul (A := fun d => TensorPower R d M) (c₁ • a) (c₂ • b) =
        c₁ • c₂ • GradedMonoid.GMul.mul (A := fun d => TensorPower R d M) a b := fun _ _ _ _ => by
    rw [TensorPower.gMul_eq_coe_linearMap, TensorPower.gMul_eq_coe_linearMap]
    simp only [_root_.map_smul, LinearMap.smul_apply]
    rw [smul_comm]
  simp only [_root_.map_smul, PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, hsmul]
  congr 2
  rw [TensorPower.tprod_mul_tprod, TensorPower.tprod_mul_tprod, PiTensorProduct.reindex_tprod]
  exact congrArg (PiTensorProduct.tprod R) (funext fun i => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl a => simp [Fin.append_left]
    | inr b => simp [Fin.append_right])

/-- The graded coinvariants direct-sum projection `TensorAlgebra R M →ₗ[R] ⨁ k, Coinvariants`. -/
private noncomputable def coinvariantsDirectSumProj :
    TensorAlgebra R M →ₗ[R]
      ⨁ k : ℕ, Representation.Coinvariants (PiTensorProduct.reindexRepresentation R M (Fin k)) :=
  DirectSum.lmap (fun k =>
      Representation.Coinvariants.mk (PiTensorProduct.reindexRepresentation R M (Fin k))) ∘ₗ
    (TensorAlgebra.toDirectSum (R := R) (M := M)).toLinearMap

/-- Kernel congruence of `coinvariantsDirectSumProj R M` as a `RingCon` on `TensorAlgebra R M`. -/
private noncomputable def coinvariantsDirectSumRingCon : RingCon (TensorAlgebra R M) := by
  classical
  let ρ (k : ℕ) := PiTensorProduct.reindexRepresentation R M (Fin k)
  let π := coinvariantsDirectSumProj R M
  have hmk_inv {d : ℕ} (σ : Equiv.Perm (Fin d)) (w : TensorPower R d M) :
      Representation.Coinvariants.mk (ρ d) (ρ d σ w) = Representation.Coinvariants.mk (ρ d) w := by
    simp
  have hlift {d m : ℕ} (L : TensorPower R d M →ₗ[R] Representation.Coinvariants (ρ m))
      (hL : ∀ σ, L ∘ₗ ρ d σ = L) {w : TensorPower R d M}
      (hw : Representation.Coinvariants.mk (ρ d) w = 0) : L w = 0 := by
    simpa [hw] using (Representation.Coinvariants.lift_mk (ρ d) L hL w).symm
  have hker_mul : ∀ {a b : TensorAlgebra R M}, π a = 0 ∨ π b = 0 → π (a * b) = 0 := by
    intro a b hab
    set x := TensorAlgebra.toDirectSum (R := R) (M := M) a
    set y := TensorAlgebra.toDirectSum (R := R) (M := M) b
    have hmul : TensorAlgebra.toDirectSum (R := R) (M := M) (a * b) = x * y := _root_.map_mul _ a b
    change DirectSum.lmap (fun k => Representation.Coinvariants.mk (ρ k))
      (TensorAlgebra.toDirectSum (a * b)) = 0
    rw [hmul, ← DFinsupp.sum_single (f := x), ← DFinsupp.sum_single (f := y),
      DFinsupp.sum, DFinsupp.sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, _root_.map_sum]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
    change DirectSum.lmap (fun d => Representation.Coinvariants.mk (ρ d))
      (DirectSum.of (fun d => TensorPower R d M) m (x m) *
        DirectSum.of (fun d => TensorPower R d M) k (y k)) = 0
    rw [DirectSum.of_mul_of, DirectSum.lmap_of]
    have h0 : Representation.Coinvariants.mk (ρ (m + k))
        (GradedMonoid.GMul.mul (A := fun d => TensorPower R d M) (x m) (y k)) = 0 := by
      let gmulMap : TensorPower R m M →ₗ[R] TensorPower R k M →ₗ[R] TensorPower R (m + k) M :=
        (TensorProduct.mk R (TensorPower R m M) (TensorPower R k M)).compr₂
          TensorPower.mulEquiv.toLinearMap
      have hgmul_eq (u : TensorPower R m M) (v : TensorPower R k M) :
          gmulMap u v = GradedMonoid.GMul.mul (A := fun d => TensorPower R d M) u v :=
        (TensorPower.gMul_eq_coe_linearMap u v).symm
      have hinv_gmul (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin k))
          (u : TensorPower R m M) (v : TensorPower R k M) :
          Representation.Coinvariants.mk (ρ (m + k)) (gmulMap (ρ m σ u) (ρ k τ v)) =
            Representation.Coinvariants.mk (ρ (m + k)) (gmulMap u v) := by
        rw [hgmul_eq, hgmul_eq, tensorPower_gMul_perm, hmk_inv]
      rcases hab with ha | hb
      · exact hlift (Representation.Coinvariants.mk (ρ (m + k)) ∘ₗ gmulMap.flip (y k))
          (fun σ => LinearMap.ext fun w => by simpa using hinv_gmul σ 1 w (y k))
          (by simpa [π, coinvariantsDirectSumProj, x] using DirectSum.ext_iff.mp ha m)
      · exact hlift (Representation.Coinvariants.mk (ρ (m + k)) ∘ₗ gmulMap (x m))
          (fun τ => LinearMap.ext fun w => by simpa using hinv_gmul 1 τ (x m) w)
          (by simpa [π, coinvariantsDirectSumProj, y] using DirectSum.ext_iff.mp hb k)
    rw [h0, _root_.map_zero]
  exact
    { r := fun a b => π a = π b
      iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      add' := fun ha hb => by simp [_root_.map_add, ha, hb]
      mul' := fun {a₁ a₂ b₁ b₂} ha hb => sub_eq_zero.mp <| by
        rw [← _root_.map_sub, show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by
            rw [sub_mul, mul_sub]; abel,
          _root_.map_add, hker_mul (Or.inl (by rw [_root_.map_sub, ha, sub_self])),
          hker_mul (Or.inr (by rw [_root_.map_sub, hb, sub_self])), add_zero] }

private theorem coinvariantsDirectSumRingCon_comm
    (x y : (coinvariantsDirectSumRingCon R M).Quotient) : x * y = y * x := by
  let c := coinvariantsDirectSumRingCon R M
  let ρ (k : ℕ) := PiTensorProduct.reindexRepresentation R M (Fin k)
  let π := coinvariantsDirectSumProj R M
  have hι (u v : M) : Commute (c.mk' (TensorAlgebra.ι R u)) (c.mk' (TensorAlgebra.ι R v)) := by
    change _ * _ = _ * _
    rw [← _root_.map_mul c.mk', ← _root_.map_mul c.mk']
    refine Quotient.sound ?_
    change π (TensorAlgebra.ι R u * TensorAlgebra.ι R v) =
      π (TensorAlgebra.ι R v * TensorAlgebra.ι R u)
    have h2 (w₁ w₂ : M) :
        TensorAlgebra.toDirectSum (TensorAlgebra.ι R w₁ * TensorAlgebra.ι R w₂) =
        DirectSum.of (fun d => TensorPower R d M) 2 (PiTensorProduct.tprod R ![w₁, w₂]) := by
      rw [_root_.map_mul, TensorAlgebra.toDirectSum_ι, TensorAlgebra.toDirectSum_ι,
        DirectSum.of_mul_of]
      refine congrArg (DirectSum.of (fun d => TensorPower R d M) 2) ?_
      rw [TensorPower.tprod_mul_tprod]
      exact congrArg (PiTensorProduct.tprod R) (funext fun i => by fin_cases i <;> rfl)
    simp only [π, coinvariantsDirectSumProj, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h2,
      DirectSum.lmap_of]
    refine congrArg (DirectSum.of (fun d => Representation.Coinvariants (ρ d)) 2) ?_
    have hsw : PiTensorProduct.tprod R ![v, u] =
        ρ 2 (Equiv.swap (0 : Fin 2) 1) (PiTensorProduct.tprod R ![u, v]) := by
      rw [PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_coe,
        PiTensorProduct.reindex_tprod]
      exact congrArg (PiTensorProduct.tprod R) (funext fun i => by fin_cases i <;> rfl)
    rw [hsw]
    exact (show Representation.Coinvariants.mk (ρ 2) (ρ 2 (Equiv.swap (0 : Fin 2) 1) _) =
      Representation.Coinvariants.mk (ρ 2) _ by simp).symm
  have halg (r : R) (q : c.Quotient) : Commute (c.mk' (algebraMap R _ r)) q := Algebra.commutes r q
  have hcomm_ta (a b : TensorAlgebra R M) : Commute (c.mk' a) (c.mk' b) := by
    induction a using TensorAlgebra.induction generalizing b with
    | algebraMap r => exact halg r _
    | ι u =>
      induction b using TensorAlgebra.induction with
      | algebraMap r => exact (halg r _).symm
      | ι v => exact hι u v
      | mul _ _ h₁ h₂ => rw [_root_.map_mul]; exact h₁.mul_right h₂
      | add _ _ h₁ h₂ => rw [_root_.map_add]; exact h₁.add_right h₂
    | mul _ _ h₁ h₂ => rw [_root_.map_mul]; exact (h₁ b).mul_left (h₂ b)
    | add _ _ h₁ h₂ => rw [_root_.map_add]; exact (h₁ b).add_left (h₂ b)
  obtain ⟨a, rfl⟩ := c.mk'_surjective x
  obtain ⟨b, rfl⟩ := c.mk'_surjective y
  exact hcomm_ta a b

/-- Natural `Coinvariants (M^{⊗ n}) ≃ₗ[R] Sym^n M` over an arbitrary `[CommRing R]`. -/
noncomputable def coinvariantsEquivHomogeneous (n : ℕ) :
    Representation.Coinvariants (PiTensorProduct.reindexRepresentation R M (Fin n)) ≃ₗ[R]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) := by
  classical
  let ρ (k : ℕ) := PiTensorProduct.reindexRepresentation R M (Fin k)
  let c := coinvariantsDirectSumRingCon R M
  let π := coinvariantsDirectSumProj R M
  let φ : Representation.Coinvariants (ρ n) →ₗ[R]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) :=
    Representation.Coinvariants.lift (ρ n) (fromTensorPower R M n) fun σ =>
      PiTensorProduct.ext <| MultilinearMap.ext fun x => Subtype.ext <| by
        simpa [ρ, PiTensorProduct.reindexRepresentation_apply] using
          Equiv.prod_comp σ⁻¹ (fun i => ι R M (x i))
  letI : CommRing c.Quotient :=
    { (inferInstance : Ring c.Quotient) with mul_comm := coinvariantsDirectSumRingCon_comm R M }
  let F : SymmetricAlgebra R M →ₐ[R] c.Quotient :=
    SymmetricAlgebra.lift
      { toFun := fun v => c.mk' (TensorAlgebra.ι R v)
        map_add' := fun _ _ => by rw [_root_.map_add, _root_.map_add]
        map_smul' := fun _ _ => by rw [_root_.map_smul, Algebra.smul_def, _root_.map_mul]; rfl }
  let πbar : c.Quotient →ₗ[R] ⨁ k : ℕ, Representation.Coinvariants (ρ k) :=
    { toFun := fun q => Quotient.liftOn' q π fun _ _ h => h
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun _ _ => _root_.map_add π _ _
      map_smul' := fun r q => Quotient.inductionOn' q fun _ => _root_.map_smul π _ _ }
  let ψ : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) →ₗ[R]
      Representation.Coinvariants (ρ n) :=
    DirectSum.component R ℕ (fun k => Representation.Coinvariants (ρ k)) n ∘ₗ
      πbar ∘ₗ F.toLinearMap ∘ₗ (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n).subtype
  have hψφ : ψ ∘ₗ φ = LinearMap.id := Representation.Coinvariants.hom_ext <|
    PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        φ, Representation.Coinvariants.lift_mk, ψ, Submodule.coe_subtype, coe_fromTensorPower_tprod,
        AlgHom.toLinearMap_apply]
      rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
      have hFι : ∀ i, F (ι R M (x i)) = c.mk' (TensorAlgebra.ι R (x i)) := fun i =>
        SymmetricAlgebra.lift_ι_apply _ (x i)
      simp_rw [Function.comp_def, hFι]
      rw [show (List.ofFn fun i => c.mk' (TensorAlgebra.ι R (x i))) =
          List.map c.mk' (List.ofFn fun i => TensorAlgebra.ι R (x i)) by
        rw [List.map_ofFn]; rfl, ← map_list_prod c.mk']
      change DirectSum.component R ℕ _ n (π (List.ofFn fun i => TensorAlgebra.ι R (x i)).prod) = _
      have hlist : TensorAlgebra.toDirectSum (List.ofFn fun i => TensorAlgebra.ι R (x i)).prod =
          DirectSum.of (fun k => TensorPower R k M) n (PiTensorProduct.tprod R x) := by
        rw [← TensorAlgebra.tprod_apply, ← TensorAlgebra.ofDirectSum_of_tprod (R := R) (M := M) x,
          TensorAlgebra.toDirectSum_ofDirectSum]
      simp only [π, coinvariantsDirectSumProj, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        hlist, DirectSum.lmap_of]
      exact DirectSum.of_eq_same n _
  have hφsurj : Function.Surjective φ := fun y =>
    let ⟨z, hz⟩ := fromTensorPower_surjective R M n y
    ⟨Representation.Coinvariants.mk (ρ n) z, by simpa [φ] using hz⟩
  exact LinearEquiv.ofLinearMap φ ψ
    (LinearMap.ext fun y => by
      obtain ⟨z, rfl⟩ := hφsurj y
      exact congrArg φ (LinearMap.congr_fun hψφ z))
    hψφ

@[simp]
theorem coinvariantsEquivHomogeneous_mk (n : ℕ) (x : ⨂[R] _ : Fin n, M) :
    coinvariantsEquivHomogeneous R M n (Representation.Coinvariants.mk _ x) =
      fromTensorPower R M n x := by
  simp [coinvariantsEquivHomogeneous]

end CoinvariantsEquiv

section CoinvariantsNatural

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem mapDeg_comp_fromTensorPower (f : M →ₗ[R] N) (n : ℕ) :
    mapDeg R f n ∘ₗ fromTensorPower R M n =
      fromTensorPower R N n ∘ₗ PiTensorProduct.map (fun _ : Fin n => f) :=
  PiTensorProduct.ext <| MultilinearMap.ext fun x => Subtype.ext <| by
    change map R f (fromTensorPower R M n (PiTensorProduct.tprod R x)).1 = _
    simp [map_prod, map_apply_ι]

theorem coinvariantsEquivHomogeneous_natural (f : M →ₗ[R] N) (n : ℕ) :
    (coinvariantsEquivHomogeneous R N n).toLinearMap ∘ₗ
        Representation.Coinvariants.map _ _ (PiTensorProduct.mapIntertwining f) =
      mapDeg R f n ∘ₗ (coinvariantsEquivHomogeneous R M n).toLinearMap :=
  Representation.Coinvariants.hom_ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x => by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      Representation.Coinvariants.map_mk, LinearEquiv.coe_toLinearMap,
      coinvariantsEquivHomogeneous_mk]
    exact (LinearMap.congr_fun (mapDeg_comp_fromTensorPower f n) (PiTensorProduct.tprod R x)).symm

end CoinvariantsNatural

end SymmetricAlgebra

/-! ### Section 2: `exteriorPower` Kernel and Signed `Coinvariants` Equivalence -/

namespace exteriorPower

section SignCoinvariants

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Exact kernel of `exteriorPower.fromTensorPower R M n`: pure tensors with a repeated entry. -/
theorem ker_fromTensorPower (n : ℕ) :
    LinearMap.ker (exteriorPower.fromTensorPower R M n) =
      Submodule.span R { z : ⨂[R] _ : Fin n, M |
        ∃ (v : Fin n → M) (i j : Fin n), i ≠ j ∧ v i = v j ∧ z = PiTensorProduct.tprod R v } := by
  have hle : ∀ (K : Submodule R (⨂[R] _ : Fin n, M)),
      (∀ (v : Fin n → M) (i j : Fin n), i ≠ j → v i = v j → PiTensorProduct.tprod R v ∈ K) →
      LinearMap.ker (exteriorPower.fromTensorPower R M n) ≤ K := fun K hK => by
    let alt : M [⋀^Fin n]→ₗ[R] ((⨂[R] _ : Fin n, M) ⧸ K) :=
      { (K.mkQ).compMultilinearMap (PiTensorProduct.tprod R) with
        map_eq_zero_of_eq' := fun v i j hv hij =>
          (Submodule.Quotient.mk_eq_zero K).mpr (hK v i j hij hv) }
    have hg : (exteriorPower.alternatingMapLinearEquiv alt) ∘ₗ
        exteriorPower.fromTensorPower R M n = K.mkQ :=
      PiTensorProduct.ext <| MultilinearMap.ext fun x => by
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
          exteriorPower.fromTensorPower_tprod, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
        rfl
    intro z hz
    rw [← Submodule.Quotient.mk_eq_zero K]
    have h := LinearMap.congr_fun hg z
    simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero, Submodule.mkQ_apply] at h
    exact h.symm
  refine le_antisymm (hle _ fun v i j hij hv => Submodule.subset_span ⟨v, i, j, hij, hv, rfl⟩)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨v, i, j, hij, hv, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, exteriorPower.fromTensorPower_tprod]
  exact (exteriorPower.ιMulti R n).map_eq_zero_of_eq v hv hij

/-- Under `IsUnit (2 : R)`, signed coinvariants identify with the exterior power `⋀^n M`. -/
noncomputable def coinvariantsSignEquiv (n : ℕ) (h2 : IsUnit (2 : R)) :
    Representation.Coinvariants
      ((PiTensorProduct.reindexRepresentation R M (Fin n)).charTwist
        (TauCeti.signLinearCharacter R (Fin n))) ≃ₗ[R] ↥(⋀[R]^n M) := by
  let ρs := (PiTensorProduct.reindexRepresentation R M (Fin n)).charTwist
    (TauCeti.signLinearCharacter R (Fin n))
  have hinv : ∀ σ : Equiv.Perm (Fin n),
      exteriorPower.fromTensorPower R M n ∘ₗ ρs σ = exteriorPower.fromTensorPower R M n :=
    fun σ => PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp only [ρs, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        Representation.charTwist_apply, LinearMap.smul_apply, map_smul,
        PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_coe,
        PiTensorProduct.reindex_tprod, exteriorPower.fromTensorPower_tprod,
        TauCeti.coe_signLinearCharacter_apply]
      have hperm := (exteriorPower.ιMulti R n).map_perm x σ⁻¹
      rw [show (fun i => x (σ.symm i)) = x ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin n)) from rfl, hperm,
        Equiv.Perm.sign_inv, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
  have hker : Representation.Coinvariants.ker ρs =
      LinearMap.ker (exteriorPower.fromTensorPower R M n) := by
    refine le_antisymm ?_ ?_
    · intro z hz
      rw [LinearMap.mem_ker]
      have h := Representation.Coinvariants.lift_mk ρs (exteriorPower.fromTensorPower R M n) hinv z
      rw [(Representation.Coinvariants.mk_eq_zero ρs).mpr hz, map_zero] at h
      exact h.symm
    · rw [ker_fromTensorPower R M n]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, i, j, hij, hv, rfl⟩
      have hfix : PiTensorProduct.reindex R (fun _ => M) (Equiv.swap i j)
          (PiTensorProduct.tprod R v) = PiTensorProduct.tprod R v := by
        rw [PiTensorProduct.reindex_tprod]
        refine congrArg (PiTensorProduct.tprod R) (funext fun k => ?_)
        by_cases hki : k = i
        · subst hki; simp [hv]
        · by_cases hkj : k = j
          · subst hkj; simp [hv]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hdiff : ρs (Equiv.swap i j) (PiTensorProduct.tprod R v) - PiTensorProduct.tprod R v ∈
          Representation.Coinvariants.ker ρs := by
        rw [← Representation.Coinvariants.mk_eq_zero ρs, map_sub]
        simp
      have heq : ρs (Equiv.swap i j) (PiTensorProduct.tprod R v) - PiTensorProduct.tprod R v =
          (-(2 : R)) • PiTensorProduct.tprod R v := by
        simp only [ρs, Representation.charTwist_apply, LinearMap.smul_apply,
          TauCeti.signLinearCharacter_swap hij, PiTensorProduct.reindexRepresentation_apply,
          LinearEquiv.coe_coe, hfix]
        rw [Units.val_neg, Units.val_one, neg_smul, one_smul, neg_smul, two_smul, neg_add,
          sub_eq_add_neg]
      rw [heq] at hdiff
      have hsm := (Representation.Coinvariants.ker ρs).smul_mem (-(↑h2.unit⁻¹ : R)) hdiff
      rwa [smul_smul, neg_mul_neg, h2.val_inv_mul, one_smul] at hsm
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    ((exteriorPower.fromTensorPower R M n).quotKerEquivOfSurjective
      (exteriorPower.fromTensorPower_surjective n))

@[simp]
theorem coinvariantsSignEquiv_mk (n : ℕ) (h2 : IsUnit (2 : R)) (x : ⨂[R] _ : Fin n, M) :
    coinvariantsSignEquiv R M n h2 (Representation.Coinvariants.mk _ x) =
      exteriorPower.fromTensorPower R M n x := by
  dsimp only [coinvariantsSignEquiv]
  rfl

end SignCoinvariants

theorem coinvariantsSignEquiv_natural {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (n : ℕ) (h2 : IsUnit (2 : R)) (f : M →ₗ[R] N) :
    (coinvariantsSignEquiv R N n h2).toLinearMap ∘ₗ
        Representation.Coinvariants.map _ _
          { toLinearMap := PiTensorProduct.map (fun _ : Fin n => f)
            isIntertwining' := fun σ => LinearMap.ext fun x => by
              simp only [LinearMap.comp_apply, Representation.charTwist_apply, LinearMap.smul_apply,
                PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_coe, map_smul,
                ← PiTensorProduct.map_reindex] } =
      exteriorPower.map n f ∘ₗ (coinvariantsSignEquiv R M n h2).toLinearMap :=
  Representation.Coinvariants.hom_ext <| PiTensorProduct.ext <| MultilinearMap.ext fun x => by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      Representation.Coinvariants.map_mk, LinearEquiv.coe_toLinearMap,
      coinvariantsSignEquiv_mk]
    exact (LinearMap.congr_fun (exteriorPower.map_comp_fromTensorPower n f)
      (PiTensorProduct.tprod R x)).symm

end exteriorPower

/-! ### Section 3: Character-Twist `asAlgebraHom` and `[CommRing R]` `Module.Finite` Instances -/

/-- Universal `MonoidAlgebra` action identity for character twists over arbitrary `[CommRing R]`
and `[Monoid G]`. -/
theorem Representation.charTwist_asAlgebraHom {R G M : Type*} [CommRing R] [Monoid G]
    [AddCommGroup M] [Module R M] (ρ : Representation R G M) (χ : G →* Rˣ)
    (a : MonoidAlgebra R G) :
    (ρ.charTwist χ).asAlgebraHom a = ρ.asAlgebraHom (MonoidAlgebra.twistAlgEquiv χ a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single σ r =>
    ext x
    simp only [Representation.asAlgebraHom_single, MonoidAlgebra.twistAlgEquiv,
      AlgEquiv.ofAlgHom_apply, MonoidAlgebra.twistAlgHom_single, Units.coeHom_apply,
      MonoidHom.comp_apply, LinearMap.smul_apply]
    change r • ((χ σ : R) • ρ σ x) = _
    rw [smul_smul]

section GradedPowerFinite

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

instance SymmetricAlgebra.instModuleFiniteHomogeneous (m : ℕ) :
    Module.Finite R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M m) :=
  Module.Finite.of_surjective _ (SymmetricAlgebra.fromTensorPower_surjective R M m)

instance TruncatedSymmetricAlgebra.instModuleFiniteHomogeneous (n m : ℕ) :
    Module.Finite R ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R n M m) :=
  Module.Finite.of_surjective _ (TruncatedSymmetricAlgebra.mkDeg_surjective R n M m)

instance exteriorPower.instModuleFinite (m : ℕ) : Module.Finite R ↥(⋀[R]^m M) :=
  Module.Finite.of_surjective _ (exteriorPower.fromTensorPower_surjective m)

end GradedPowerFinite
