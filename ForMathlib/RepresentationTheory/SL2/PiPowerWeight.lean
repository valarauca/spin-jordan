/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.Comul
import ForMathlib.RepresentationTheory.SL2.PowerBidegree

/-!
# Composition Weights for `TruncSym^n(Trivial V ⊗ L(b₁))`

Constructs the canonical coordinate equivalence `StandardModule.trivialTensorStdPiEquiv` on
`Trivial V ⊗[R] StandardModule R b₁ ≃ₗ[R] (Fin (b₁ + 1) → V)`, defines the composition weight
`compWeight b₁ d = ∑ i, d i * (b₁ - 2i)` with the sharp upper bound `abs_compWeight_le_of_le`,
and proves `TruncatedSymmetricAlgebra.piHomogeneousEquiv_symm_mem_weightSpace` over any
`[CommRing R]` and any `n ≠ 0` with vanishing middle binomials.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

section CommRingPi

variable {R : Type*} [CommRing R]

/-- Canonical coordinate equivalence `Trivial V ⊗ L(b₁) ≃ₗ[R] (Fin (b₁ + 1) → V)`. -/
noncomputable def StandardModule.trivialTensorStdPiEquiv (R : Type*) [CommRing R]
    (V : Type*) [AddCommGroup V] [Module R V] (b₁ : ℕ) :
    (Trivial V ⊗[R] StandardModule R b₁) ≃ₗ[R] (Fin (b₁ + 1) → V) :=
  (TensorProduct.congr (Trivial.equiv R V).symm (StandardModule.equiv R b₁)).trans
    (TensorProduct.piScalarRight R R V (Fin (b₁ + 1)))

theorem StandardModule.trivialTensorStdPiEquiv_symm_single (R : Type*) [CommRing R]
    {V : Type*} [AddCommGroup V] [Module R V] (b₁ : ℕ) (k : Fin (b₁ + 1)) (v : V) :
    (StandardModule.trivialTensorStdPiEquiv R V b₁).symm (Pi.single k v) =
      Trivial.equiv R V v ⊗ₜ[R] StandardModule.single R b₁ k 1 :=
  (StandardModule.trivialTensorStdPiEquiv R V b₁).injective <| funext fun i => by
    simp [StandardModule.trivialTensorStdPiEquiv, StandardModule.equiv_single, Pi.single_apply]

theorem StandardModule.trivialTensorStdPiEquiv_rTensor {V W : Type*} [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (b₁ : ℕ) (f : V →ₗ[R] W) :
    (StandardModule.trivialTensorStdPiEquiv R W b₁).toLinearMap ∘ₗ
        (Trivial.map R f).rTensor (StandardModule R b₁) =
      LinearMap.piMap (fun _ => f) ∘ₗ
        (StandardModule.trivialTensorStdPiEquiv R V b₁).toLinearMap :=
  TensorProduct.ext' fun _ _ => funext fun _ => by
    simp [StandardModule.trivialTensorStdPiEquiv, Trivial.map]

/-- Total `SL₂`-weight `∑ i, d i * (b₁ - 2i)` of a composition `d : Fin (b₁ + 1) → ℕ`. -/
def compWeight (b₁ : ℕ) (d : Fin (b₁ + 1) → ℕ) : ℤ :=
  ∑ i : Fin (b₁ + 1), (d i : ℤ) * ((b₁ : ℤ) - 2 * (i.1 : ℤ))

theorem compWeight_single (b₁ : ℕ) (i₀ : Fin (b₁ + 1)) (m : ℕ) :
    compWeight b₁ (Pi.single i₀ m) = (m : ℤ) * ((b₁ : ℤ) - 2 * (i₀.1 : ℤ)) := by
  rw [compWeight, Finset.sum_eq_single i₀]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · exact fun hn => absurd (Finset.mem_univ _) hn

theorem abs_compWeight_le_of_le {b₁ m k : ℕ} {d : Fin (b₁ + 1) → ℕ}
    (hsum : ∑ i, d i = m) (hle : ∀ i, d i ≤ k) :
    |compWeight b₁ d| ≤ ((((b₁ + 1) * k : ℕ) : ℤ) - (m : ℤ)) * (b₁ : ℤ) := by
  let w : Fin (b₁ + 1) → ℤ := fun i => (b₁ : ℤ) - 2 * (i.1 : ℤ)
  have hsym : ∑ i : Fin (b₁ + 1), w i = 0 := by
    have hrev : ∑ i : Fin (b₁ + 1), w i = ∑ i : Fin (b₁ + 1), -w i := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, Fin.revPerm_apply, Fin.val_rev]
      have := i.2
      omega
    rw [Finset.sum_neg_distrib] at hrev
    omega
  let S : ℤ := ∑ i : Fin (b₁ + 1), ((k - d i : ℕ) : ℤ) * w i
  have hshift : compWeight b₁ d = -S := by
    have h0 : ∑ i : Fin (b₁ + 1), (k : ℤ) * w i = 0 := by
      rw [← Finset.mul_sum, hsym, mul_zero]
    have hsub : S = ∑ i : Fin (b₁ + 1), (k : ℤ) * w i - compWeight b₁ d := by
      rw [compWeight, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_sub (hle i), sub_mul]
    linarith
  rw [hshift, abs_neg]
  calc |S|
      ≤ ∑ i : Fin (b₁ + 1), |((k - d i : ℕ) : ℤ) * w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (b₁ + 1), ((k - d i : ℕ) : ℤ) * (b₁ : ℤ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have := i.2
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩)
          (Nat.cast_nonneg _)
    _ = ((((b₁ + 1) * k : ℕ) : ℤ) - (m : ℤ)) * (b₁ : ℤ) := by
        rw [← Finset.sum_mul]
        congr 1
        have hsum_sub : ∑ i : Fin (b₁ + 1), ((k - d i : ℕ) : ℤ) =
            ∑ i : Fin (b₁ + 1), ((k : ℤ) - (d i : ℤ)) :=
          Finset.sum_congr rfl fun i _ => Nat.cast_sub (hle i)
        rw [hsum_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, hsum]
        push_cast
        ring

/-- The Frobenius weight-gap interior condition for a composition `d` of `p` into `b₁ + 1` parts:
`|compWeight b₁ d| ≤ p - 1` and `compWeight b₁ d ≠ b₁ * p - 2`. -/
def IsCompWeightGap (p b₁ : ℕ) (d : Fin (b₁ + 1) → ℕ) : Prop :=
  |compWeight b₁ d| ≤ ((p - 1 : ℕ) : ℤ) ∧ compWeight b₁ d ≠ ((b₁ * p : ℕ) : ℤ) - 2

theorem compWeight_gap_of_mul_sub_le {p b₁ t : ℕ} (hp3 : 3 ≤ p) (hb₁ : 1 ≤ b₁)
    (ht : t + 1 < p) (hbound : ((b₁ + 1) * t - p) * b₁ ≤ p - 1)
    {d : Fin (b₁ + 1) → ℕ} (hsum : ∑ i, d i = p) (hle : ∀ i, d i ≤ t) :
    IsCompWeightGap p b₁ d := by
  have hsum_le : p ≤ (b₁ + 1) * t := by
    by_contra hlt
    obtain ⟨i, hi⟩ := Pi.exists_gt_of_sum_gt_mul hsum
      (by simpa using (show (b₁ + 1) * t < p by omega))
    exact absurd (hle i) (not_le.mpr hi)
  have habs_raw := abs_compWeight_le_of_le hsum hle
  have hcast : ((((b₁ + 1) * t : ℕ) : ℤ) - (p : ℤ)) * (b₁ : ℤ) =
      ((((b₁ + 1) * t - p) * b₁ : ℕ) : ℤ) := by
    rw [← Int.ofNat_sub hsum_le, Nat.cast_mul]
  have habs_nat : |compWeight b₁ d| ≤ ((((b₁ + 1) * t - p) * b₁ : ℕ) : ℤ) := by
    rwa [hcast] at habs_raw
  have habs : |compWeight b₁ d| ≤ ((p - 1 : ℕ) : ℤ) :=
    habs_nat.trans (Nat.cast_le.mpr hbound)
  refine ⟨habs, fun heq => ?_⟩
  have hle_wt : compWeight b₁ d ≤ ((((b₁ + 1) * t - p) * b₁ : ℕ) : ℤ) :=
    (le_abs_self _).trans habs_nat
  have hlt : ((b₁ + 1) * t - p) * b₁ + 2 < b₁ * p := by
    rcases eq_or_lt_of_le hb₁ with rfl | hb2
    · omega
    · have : 2 * p ≤ b₁ * p := Nat.mul_le_mul_right p hb2
      omega
  have : ((b₁ * p : ℕ) : ℤ) - 2 ≤ ((((b₁ + 1) * t - p) * b₁ : ℕ) : ℤ) := heq ▸ hle_wt
  omega

theorem IsHom.sub_one {S M : Type*} [Ring S] [AddCommGroup M] [Module S M] [DistSl2Module S M]
    {T : Module.End S M} (hT : IsHom S T) : IsHom S (T - 1) :=
  ⟨fun μ => by rw [LinearMap.sub_comp, LinearMap.comp_sub, hT.map_weightProj μ]; rfl,
   fun r => by rw [LinearMap.sub_comp, LinearMap.comp_sub, hT.map_E r]; rfl,
   fun r => by rw [LinearMap.sub_comp, LinearMap.comp_sub, hT.map_F r]; rfl⟩

theorem IsHom.bottomLayer_hasWeightParity {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]
    [DistSl2Module S M] {N : Module.End S M} (hN : IsHom S N) (k : ℕ) {c : ℤ}
    (hpar : HasWeightParity S M c) :
    letI := hN.distSl2ModuleBottomLayer k
    HasWeightParity S (Module.End.BottomLayer N k) c :=
  Submodule.subquotient_hasWeightParity
    (Submodule.ker hN ⊓ Submodule.range (hN.pow k))
    (Submodule.ker hN ⊓ Submodule.range (hN.pow (k + 1))) hpar

section TrivialTensorStdLayer

variable {V : Type*} [AddCommGroup V] [Module R V] {b₁ n : ℕ}
  (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- Every composition summand of `TruncSym^n(Trivial V ⊗ L(b₁))` lies in the `SL₂` weight space
of weight `compWeight b₁ d.1`. -/
theorem TruncatedSymmetricAlgebra.piHomogeneousEquiv_symm_mem_weightSpace
    (d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = n })
    (z : ⨂[R] i : Fin (b₁ + 1),
      _root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R n V (d.1 i)) :
    letI := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
      (R := R) (M := Trivial V ⊗[R] StandardModule R b₁) hn hchoose
    haveI := _root_.TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n
      (Fin (b₁ + 1) → V) hn hchoose
    ((_root_.TruncatedSymmetricAlgebra.mapDegEquiv n
        (StandardModule.trivialTensorStdPiEquiv R V b₁) n).trans
      (_root_.TruncatedSymmetricAlgebra.piHomogeneousEquiv R n (fun _ => V) n)).symm
      (DirectSum.lof R _ _ d z) ∈ weightSpace R _ (compWeight b₁ d.1) := by
  let _ := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
    (R := R) (M := Trivial V ⊗[R] StandardModule R b₁) hn hchoose
  have := _root_.TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n
    (Fin (b₁ + 1) → V) hn hchoose
  let eM := StandardModule.trivialTensorStdPiEquiv R V b₁
  let e := (_root_.TruncatedSymmetricAlgebra.mapDegEquiv n eM n).trans
    (_root_.TruncatedSymmetricAlgebra.piHomogeneousEquiv R n (fun _ => V) n)
  let q := _root_.TruncatedSymmetricAlgebra.mkDeg R n (Trivial V ⊗[R] StandardModule R b₁) n ∘ₗ
    _root_.SymmetricAlgebra.fromTensorPower R (Trivial V ⊗[R] StandardModule R b₁) n
  have hq : IsHom R q :=
    (TruncatedSymmetricAlgebra.mkDeg_isHom (R := R)
        (M := Trivial V ⊗[R] StandardModule R b₁) hn hchoose).comp
      (SymmetricAlgebra.fromTensorPower_isHom n)
  let qV (m : ℕ) := _root_.TruncatedSymmetricAlgebra.mkDeg R n V m ∘ₗ
    _root_.SymmetricAlgebra.fromTensorPower R V m
  have hqV (m : ℕ) : Function.Surjective (qV m) :=
    (_root_.TruncatedSymmetricAlgebra.mkDeg_surjective R n V m).comp
      (_root_.SymmetricAlgebra.fromTensorPower_surjective R V m)
  refine PiTensorProduct.induction_on z (fun r x => ?_) (fun _ _ ha hb => by
    rw [LinearMap.map_add, LinearEquiv.map_add]
    exact add_mem ha hb)
  rw [LinearMap.map_smul, LinearEquiv.map_smul]
  refine (weightSpace R _ _).smul_mem r ?_
  have hgen : ∀ s : Finset (Fin (b₁ + 1)),
      ∀ x : ∀ i, _root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R n V (d.1 i),
        (∀ i ∉ s, ∃ v : Fin (d.1 i) → V, x i = qV (d.1 i) (PiTensorProduct.tprod R v)) →
        e.symm (DirectSum.lof R _ _ d (PiTensorProduct.tprod R x)) ∈
          weightSpace R _ (compWeight b₁ d.1) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      choose v hv using fun i => hx i (Finset.notMem_empty i)
      let eSig : (Σ i : Fin (b₁ + 1), Fin (d.1 i)) ≃ Fin n :=
        Fintype.equivOfCardEq (by simp [Fintype.card_sigma, d.2])
      let u : Fin n → Trivial V ⊗[R] StandardModule R b₁ := fun k =>
        eM.symm (Pi.single (eSig.symm k).1 (v (eSig.symm k).1 (eSig.symm k).2))
      have heq : e.symm (DirectSum.lof R _ _ d (PiTensorProduct.tprod R x)) =
          q (PiTensorProduct.tprod R u) := Subtype.ext <| by
        change _root_.TruncatedSymmetricAlgebra.map R n eM.symm.toLinearMap
          ((_root_.TruncatedSymmetricAlgebra.piHomogeneousEquiv R n (fun _ => V) n).symm
            (DirectSum.lof R _ _ d (PiTensorProduct.tprod R x))).1 = _
        rw [_root_.TruncatedSymmetricAlgebra.coe_piHomogeneousEquiv_symm_lof_tprod, map_prod]
        simp only [hv, qV, q, LinearMap.comp_apply,
          _root_.TruncatedSymmetricAlgebra.coe_mkDeg_apply,
          _root_.SymmetricAlgebra.coe_fromTensorPower_tprod, map_prod,
          _root_.TruncatedSymmetricAlgebra.mk_ι, _root_.TruncatedSymmetricAlgebra.map_ι,
          LinearMap.single_apply, LinearEquiv.coe_toLinearMap]
        conv_rhs => rw [← Equiv.prod_comp eSig, Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        dsimp only [u]
        have hs : eSig.symm (eSig ⟨i, j⟩) = ⟨i, j⟩ := eSig.symm_apply_apply _
        generalize eSig.symm (eSig ⟨i, j⟩) = s at hs ⊢
        subst hs
        rfl
      rw [heq]
      refine hq.mapsTo_weightSpace ?_
      let wt : Fin n → ℤ := fun k => (b₁ : ℤ) - 2 * ((eSig.symm k).1.1 : ℤ)
      have hsum : ∑ k : Fin n, wt k = compWeight b₁ d.1 := by
        rw [← Equiv.sum_comp eSig]
        simp only [wt, Equiv.symm_apply_apply, Fintype.sum_sigma, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, compWeight]
      rw [← hsum]
      refine PiTensorProduct.tprod_mem_weightSpace wt u fun k => ?_
      dsimp only [u, wt, eM]
      rw [StandardModule.trivialTensorStdPiEquiv_symm_single]
      have h0 : Trivial.equiv R V (v (eSig.symm k).1 (eSig.symm k).2) ∈
          weightSpace R (Trivial V) 0 := by
        change _ ∈ (if (0 : ℤ) = 0 then ⊤ else ⊥)
        simp
      simpa using TensorProduct.tmul_mem_weightSpace h0
        (StandardModule.single_mem_weightSpace R b₁ (eSig.symm k).1 1)
    | @insert a s ha ih =>
      intro x hx
      obtain ⟨t, ht⟩ := hqV (d.1 a) (x a)
      have hupd : x = Function.update x a (qV (d.1 a) t) := by
        rw [ht, Function.update_eq_self]
      rw [hupd]
      refine PiTensorProduct.induction_on t (fun c w => ?_) (fun t₁ t₂ h₁ h₂ => by
        rw [LinearMap.map_add, MultilinearMap.map_update_add, LinearMap.map_add,
          LinearEquiv.map_add]
        exact add_mem h₁ h₂)
      rw [LinearMap.map_smul, MultilinearMap.map_update_smul, LinearMap.map_smul,
        LinearEquiv.map_smul]
      refine (weightSpace R _ _).smul_mem c (ih _ fun i hi => ?_)
      by_cases hia : i = a
      · subst hia
        exact ⟨w, by simp⟩
      · simpa [Function.update_of_ne hia] using hx i (by simp [hia, hi])
  exact hgen Finset.univ x (fun i hi => absurd (Finset.mem_univ i) hi)

theorem TruncatedSymmetricAlgebra.mapDeg_trivialTensorStd_sub_one_isHom (f : Module.End R V) :
    letI := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
      (R := R) (M := Trivial V ⊗[R] StandardModule R b₁) hn hchoose
    IsHom R (_root_.TruncatedSymmetricAlgebra.mapDeg R n
      ((Trivial.map R f).rTensor (StandardModule R b₁)) n - 1) :=
  letI := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
    (R := R) (M := Trivial V ⊗[R] StandardModule R b₁) hn hchoose
  (TruncatedSymmetricAlgebra.mapDeg_isHom hn hchoose
    (TensorProduct.map_isHom (Trivial.map_isHom f) IsHom.id)).sub_one

theorem TruncatedSymmetricAlgebra.weightBound_and_parity_trivialTensorStd :
    letI := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
      (R := R) (M := Trivial V ⊗[R] StandardModule R b₁) hn hchoose
    HasWeightBound R ↥(_root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R n
        (Trivial V ⊗[R] StandardModule R b₁) n) (n * b₁) ∧
      HasWeightParity R ↥(_root_.TruncatedSymmetricAlgebra.homogeneousSubmodule R n
        (Trivial V ⊗[R] StandardModule R b₁) n) ((n : ℤ) * (b₁ : ℤ)) :=
  letI := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
    (R := R) (M := Trivial V ⊗[R] StandardModule R b₁) hn hchoose
  ⟨(TruncatedSymmetricAlgebra.mkDeg_isHom hn hchoose).hasWeightBound_of_surjective
      (_root_.TruncatedSymmetricAlgebra.mkDeg_surjective R n _ n)
      (SymmetricAlgebra.hasWeightBound (trivialTensorStd_hasWeightBound b₁) n),
   (TruncatedSymmetricAlgebra.mkDeg_isHom hn hchoose).hasWeightParity_of_surjective
      (_root_.TruncatedSymmetricAlgebra.mkDeg_surjective R n _ n)
      (SymmetricAlgebra.hasWeightParity (trivialTensorStd_hasWeightParity b₁) n)⟩

/-- Ring-level composition intertwining on `TruncSym^n(Trivial V ⊗ L(b₁))` along
`mapDegEquiv n (trivialTensorStdPiEquiv R V b₁) n ≪≫ₗ piHomogeneousEquiv R n (fun _ => V) n`. -/
theorem TruncatedSymmetricAlgebra.trivialTensorStd_piDecompEquiv_intertwine (f : Module.End R V) :
    haveI := _root_.TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n
      (Fin (b₁ + 1) → V) hn hchoose
    let ePi := (_root_.TruncatedSymmetricAlgebra.mapDegEquiv n
        (StandardModule.trivialTensorStdPiEquiv R V b₁) n).trans
      (_root_.TruncatedSymmetricAlgebra.piHomogeneousEquiv R n (fun _ : Fin (b₁ + 1) => V) n)
    ePi.toLinearMap ∘ₗ
        (_root_.TruncatedSymmetricAlgebra.mapDeg R n
          ((Trivial.map R f).rTensor (StandardModule R b₁)) n - 1) =
      DirectSum.lmap (fun d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = n } =>
          PiTensorProduct.map (fun i : Fin (b₁ + 1) =>
            _root_.TruncatedSymmetricAlgebra.mapDeg R n f (d.1 i)) - 1) ∘ₗ ePi.toLinearMap := by
  have := _root_.TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n
    (Fin (b₁ + 1) → V) hn hchoose
  rw [DirectSum.lmap_sub_one]
  exact Module.End.trans_intertwine
    (Module.End.intertwine_sub_one_iff.mpr
      (_root_.TruncatedSymmetricAlgebra.mapDegEquiv_intertwine n n _
        (StandardModule.trivialTensorStdPiEquiv_rTensor b₁ f)))
    (by
      rw [LinearMap.comp_sub, LinearMap.sub_comp,
        _root_.TruncatedSymmetricAlgebra.piHomogeneousEquiv_naturality]
      rfl)

end TrivialTensorStdLayer

/-- Canonical equivalence `(Fin (b₁ + 1) → R) ⊗[R] V ≃ₗ[R] Trivial V ⊗[R] StandardModule R b₁`
intertwining `1 + D.lTensor _` with `(Trivial.map (1 + D)).rTensor _` and
`(JordanBlock.unip R (b₁ + 1)).rTensor V` with `1 + unipNilp R` whenever `b₁! ∈ Rˣ`. -/
noncomputable def StandardModule.commTrivialTensorJordanEquiv {V : Type*}
    [AddCommGroup V] [Module R V] {b₁ : ℕ} (hb₁ : IsUnit ((b₁.factorial : ℕ) : R)) :
    ((Fin (b₁ + 1) → R) ⊗[R] V) ≃ₗ[R] (Trivial V ⊗[R] StandardModule R b₁) :=
  (TensorProduct.comm R (Fin (b₁ + 1) → R) V).trans (trivialTensorJordanEquiv R V hb₁).symm

theorem StandardModule.commTrivialTensorJordanEquiv_lTensor {V : Type*}
    [AddCommGroup V] [Module R V] {b₁ : ℕ} (hb₁ : IsUnit ((b₁.factorial : ℕ) : R))
    (D : Module.End R V) :
    (StandardModule.commTrivialTensorJordanEquiv hb₁).toLinearMap ∘ₗ
        (1 + D.lTensor (Fin (b₁ + 1) → R)) =
      (Trivial.map R (1 + D)).rTensor (StandardModule R b₁) ∘ₗ
        (StandardModule.commTrivialTensorJordanEquiv hb₁).toLinearMap :=
  Module.End.trans_intertwine
    (TensorProduct.ext' fun _ _ => by simp)
    (Module.End.symm_comp_eq_comp_symm (trivialTensorJordanEquiv_rTensor hb₁ (1 + D)))

theorem StandardModule.commTrivialTensorJordanEquiv_rTensor_unip {V : Type*}
    [AddCommGroup V] [Module R V] {b₁ : ℕ} (hb₁ : IsUnit ((b₁.factorial : ℕ) : R)) :
    (StandardModule.commTrivialTensorJordanEquiv (V := V) hb₁).toLinearMap ∘ₗ
        (JordanBlock.unip R (b₁ + 1)).rTensor V =
      (1 + unipNilp R (M := Trivial V ⊗[R] StandardModule R b₁)) ∘ₗ
        (StandardModule.commTrivialTensorJordanEquiv (V := V) hb₁).toLinearMap :=
  Module.End.trans_intertwine (TensorProduct.ext' fun _ _ => rfl)
    (Module.End.symm_comp_eq_comp_symm (trivialTensorJordanEquiv_one_add_unipNilp hb₁))

/-- Ring-level simultaneous intertwining of
`TruncSym^n(J_{b₁+1} ⊗ V) ≃ₗ[R] TruncSym^n(Trivial V ⊗ L(b₁))` for both the vertical
`1 + D.lTensor _` operator and the horizontal `(JordanBlock.unip (b₁ + 1)).rTensor V` operator,
valid for arbitrary `[CommRing R]` and arbitrary `n ≠ 0` with vanishing middle binomials. -/
theorem TruncatedSymmetricAlgebra.commTrivialTensorJordan_mapDegEquiv_intertwine {V : Type*}
    [AddCommGroup V] [Module R V] {b₁ n : ℕ} (hn : n ≠ 0)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    (hb₁ : IsUnit ((b₁.factorial : ℕ) : R)) (D : Module.End R V) :
    letI := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
      (R := R) (M := Trivial V ⊗[R] StandardModule R b₁) hn hchoose
    let e := _root_.TruncatedSymmetricAlgebra.mapDegEquiv n
      (StandardModule.commTrivialTensorJordanEquiv (R := R) (V := V) hb₁) n
    (e.toLinearMap ∘ₗ (_root_.TruncatedSymmetricAlgebra.mapDeg R n
        (1 + D.lTensor (Fin (b₁ + 1) → R)) n - 1) =
      (_root_.TruncatedSymmetricAlgebra.mapDeg R n
        ((Trivial.map R (1 + D)).rTensor (StandardModule R b₁)) n - 1) ∘ₗ e.toLinearMap) ∧
    (e.toLinearMap ∘ₗ _root_.TruncatedSymmetricAlgebra.mapDeg R n
        ((JordanBlock.unip R (b₁ + 1)).rTensor V) n =
      (1 + unipNilp R) ∘ₗ e.toLinearMap) := by
  let _ := TruncatedSymmetricAlgebra.distSl2ModuleOfChooseEqZero
    (R := R) (M := Trivial V ⊗[R] StandardModule R b₁) hn hchoose
  refine ⟨Module.End.intertwine_sub_one_iff.mpr
      (_root_.TruncatedSymmetricAlgebra.mapDegEquiv_intertwine n n _
        (StandardModule.commTrivialTensorJordanEquiv_lTensor hb₁ D)), ?_⟩
  have hunip : (1 : Module.End R _) + unipNilp R =
      _root_.TruncatedSymmetricAlgebra.mapDeg R n
        (1 + unipNilp R (M := Trivial V ⊗[R] StandardModule R b₁)) n := by
    rw [TruncatedSymmetricAlgebra.unipNilp_eq hn hchoose (trivialTensorStd_hasWeightBound b₁),
      add_sub_cancel]
  rw [hunip]
  exact _root_.TruncatedSymmetricAlgebra.mapDegEquiv_intertwine n n _
    (StandardModule.commTrivialTensorJordanEquiv_rTensor_unip hb₁)

end CommRingPi

section CompWeightGap

/-- Uniform pure-summand isomorphism and non-pure vanishing/weight-gap dichotomy for a family `F`
indexed by compositions of `p` into `b₁ + 1` parts. -/
structure CompWeightGapHyp (K L : Type*) [Field K] [AddCommGroup L] [Module K L] (p b₁ : ℕ)
    (F : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p } → Type*)
    [∀ d, AddCommGroup (F d)] [∀ d, Module K (F d)] : Prop where
  pure : ∀ i₀ : Fin (b₁ + 1), Nonempty (F (Pi.singleComp p i₀) ≃ₗ[K] L)
  nonpure : ∀ d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p }, (∀ i, d.1 i < p) →
    Subsingleton (F d) ∨ IsCompWeightGap p b₁ d.1

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {p b₁ : ℕ} [Fact p.Prime]

/-- General `HasFrobWeightGap` criterion for any `DistSl2Module K M` whose weight spaces decompose
over compositions `d : Fin (b₁ + 1) → ℕ` summing to an odd prime `p`. -/
theorem HasFrobWeightGap.of_compWeightEquiv {M : Type*}
    [AddCommGroup M] [Module K M] [DistSl2Module K M]
    (hp2 : p ≠ 2) (hb₁ : 1 ≤ b₁) (hb₁p : b₁ < p)
    {F : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p } → Type*}
    [∀ d, AddCommGroup (F d)] [∀ d, Module K (F d)]
    (eW : ∀ μ : ℤ, ↥(weightSpace K M μ) ≃ₗ[K]
      ⨁ d : { d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p } // compWeight b₁ d.1 = μ }, F d.1)
    (hhyp : CompWeightGapHyp K L p b₁ F) :
    HasFrobWeightGap K M p b₁ := by
  classical
  have hp : p.Prime := Fact.out
  let hclass (d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p }) :=
    (Pi.eq_singleComp_or_lt d).imp_right (hhyp.nonpure d)
  have hfin_pure (i₀ : Fin (b₁ + 1))
      (hgt : ((p - 1 : ℕ) : ℤ) < |((b₁ : ℤ) - 2 * (i₀.1 : ℤ)) * (p : ℤ)|) :
      Module.finrank K (weightSpace K M (((b₁ : ℤ) - 2 * (i₀.1 : ℤ)) * (p : ℤ))) =
        Module.finrank K L := by
    obtain ⟨ePure⟩ := hhyp.pure i₀
    let μ : ℤ := ((b₁ : ℤ) - 2 * (i₀.1 : ℤ)) * (p : ℤ)
    let d₀ : { d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p } // compWeight b₁ d.1 = μ } :=
      ⟨Pi.singleComp p i₀, by rw [Pi.singleComp, compWeight_single]; ring⟩
    have hsub_ne : ∀ d : { d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p } //
        compWeight b₁ d.1 = μ }, (∀ _ : Unit, d ≠ d₀) → Subsingleton (F d.1) := fun d hd => by
      rcases hclass d.1 with ⟨i₁, hi₁⟩ | hsub | ⟨habs, _⟩
      · exfalso
        have hwt := d.2
        rw [hi₁, Pi.singleComp, compWeight_single] at hwt
        have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have heq : i₁ = i₀ := Fin.ext (by
          have hlin := mul_left_cancel₀ hp0 (show (p : ℤ) * ((b₁ : ℤ) - 2 * (i₁.1 : ℤ)) =
            (p : ℤ) * ((b₁ : ℤ) - 2 * (i₀.1 : ℤ)) by linarith)
          omega)
        subst heq
        exact hd () (Subtype.ext hi₁)
      · exact hsub
      · rw [d.2] at habs
        exact absurd habs (not_le.mpr hgt)
    exact (((eW μ).trans
      (DirectSum.equivPiOfSubsingleton (fun _ : Unit => d₀) (fun _ _ _ => rfl) hsub_ne)).trans
      ((LinearEquiv.funUnique Unit K _).trans ePure)).finrank_eq
  refine ⟨hb₁, hb₁p, ?_, ?_, ?_⟩
  · refine _root_.Submodule.subsingleton_iff_eq_bot.mp
      ((eW (((b₁ * p : ℕ) : ℤ) - 2)).toEquiv.subsingleton_congr.mpr ?_)
    have : ∀ d : { d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p } //
        compWeight b₁ d.1 = ((b₁ * p : ℕ) : ℤ) - 2 }, Subsingleton (F d.1) := fun d => by
      rcases hclass d.1 with ⟨i₀, hi₀⟩ | hsub | ⟨_, hne⟩
      · exfalso
        have hwt := d.2
        rw [hi₀, Pi.singleComp, compWeight_single] at hwt
        have h2 : p ∣ 2 := Int.natCast_dvd_natCast.mp
          ⟨2 * (i₀.1 : ℤ), by push_cast at hwt ⊢; linarith⟩
        have := Nat.le_of_dvd (by omega) h2
        have := hp.two_le
        omega
      · exact hsub
      · exact absurd d.2 hne
    exact inferInstance
  · intro μ hgt hne
    have hex : ∃ d : { d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p } //
        compWeight b₁ d.1 = μ }, ¬ Subsingleton (F d.1) := by
      by_contra hall
      push Not at hall
      exact hne (_root_.Submodule.subsingleton_iff_eq_bot.mp
        ((eW μ).toEquiv.subsingleton_congr.mpr inferInstance))
    obtain ⟨d, hd⟩ := hex
    rcases hclass d.1 with ⟨i₀, hi₀⟩ | hsub | ⟨habs, _⟩
    · refine ⟨i₀.1, Nat.lt_succ_iff.mp i₀.2, ?_⟩
      have hwt := d.2
      rw [hi₀, Pi.singleComp, compWeight_single] at hwt
      linarith
    · exact absurd hsub hd
    · exact absurd (d.2 ▸ habs) (not_le.mpr hgt)
  · intro j hj hgt
    have htop_eq : ((b₁ * p : ℕ) : ℤ) = ((b₁ : ℤ) - 2 * ((0 : Fin (b₁ + 1)).1 : ℤ)) * (p : ℤ) := by
      simp
    have htop_gt : ((p - 1 : ℕ) : ℤ) < |((b₁ : ℤ) - 2 * ((0 : Fin (b₁ + 1)).1 : ℤ)) * (p : ℤ)| := by
      rw [← htop_eq, Nat.abs_cast]
      have : p ≤ b₁ * p := Nat.le_mul_of_pos_left p hb₁
      omega
    rw [hfin_pure ⟨j, Nat.lt_succ_of_le hj⟩ hgt, htop_eq, hfin_pure 0 htop_gt]

/-- Lifts a composition-indexed direct-sum decomposition of a `DistSl2Module K W` intertwining
`hN : IsHom K N` with `DirectSum.lmap N_d` directly to `HasFrobWeightGap` on `BottomLayer N k`. -/
theorem HasFrobWeightGap.of_bottomLayer_directSum {W : Type*}
    [AddCommGroup W] [Module K W] [DistSl2Module K W]
    (hp2 : p ≠ 2) (hb₁ : 1 ≤ b₁) (hb₁p : b₁ < p)
    {N : Module.End K W} (hN : IsHom K N)
    {G : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p } → Type*}
    [∀ d, AddCommGroup (G d)] [∀ d, Module K (G d)]
    {N_d : ∀ d, Module.End K (G d)}
    (e : W ≃ₗ[K] ⨁ d : { d : Fin (b₁ + 1) → ℕ // ∑ i, d i = p }, G d)
    (heN : e.toLinearMap ∘ₗ N = DirectSum.lmap N_d ∘ₗ e.toLinearMap)
    (hmem : ∀ d x, e.symm (DirectSum.lof K _ G d x) ∈ weightSpace K W (compWeight b₁ d.1))
    (k : ℕ) (hhyp : CompWeightGapHyp K L p b₁ (fun d => Module.End.BottomLayer (N_d d) k)) :
    letI := hN.distSl2ModuleBottomLayer k
    HasFrobWeightGap K (Module.End.BottomLayer N k) p b₁ := by
  classical
  let _ := hN.distSl2ModuleBottomLayer k
  exact HasFrobWeightGap.of_compWeightEquiv hp2 hb₁ hb₁p
    (hN.bottomLayerWeightSpaceEquiv e heN (fun d => compWeight b₁ d.1) hmem k) hhyp

end CompWeightGap

end DistSl2
