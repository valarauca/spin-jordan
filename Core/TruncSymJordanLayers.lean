/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.ExteriorAlgebra.PoincareDuality
import ForMathlib.LinearAlgebra.SymmetricAlgebra.UnipMvPolynomial
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.PoincareDuality
import Core.ExteriorPrimeLayer
import Core.SymondsDuality
import Core.TruncSymLayer

/-!
# Truncated Symmetric Prime-Power Frobenius Layer and `BottomLayer` Dimensions

Instantiates the shared `Core.PrimePowCyclicAlg` engine (`Core.ExteriorPrimeLayer`) for
`TruncatedSymmetricAlgebra R q` (`truncSymPrimePowCyclicAlg`, for any `q ≠ 0` with vanishing middle
binomials) and derives:
* `Core.finrank_bottomLayer_truncSym_jordanTwo`: exact `BottomLayer` dimension of `S̄^a(J_2)` for
  every `a : ℕ` and every `k < p - 1`.
* `Core.finrank_bottomLayer_truncSym_jordanPrime`: exact `BottomLayer` dimension of
  `S̄_q^a(J_{p^r})` for every `r, a, k : ℕ` with `¬ p ∣ (k + 1)`.
-/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u v w

section TruncSymPrimePow

variable {R : Type u} [CommRing R] {q : ℕ} (hq : q ≠ 0)
  (hchoose : ∀ j, 0 < j → j < q → (q.choose j : R) = 0)

private noncomputable def truncSymFiber (M : Type v) [AddCommGroup M] [Module R M]
    (q n a : ℕ) (α : { α : Fin n → ℕ // ∑ i, α i = a }) :=
  (PiTensorProduct.reindex R
    (fun i : Fin n => ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R q M (α.1 i)))
    (finRotate n)).toLinearMap

private noncomputable def truncSymPiEquiv (M : Type v) [AddCommGroup M] [Module R M]
    (n a : ℕ) :
    ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R q (Fin n → M) a) ≃ₗ[R]
      ⨁ d : { d : Fin n → ℕ // ∑ i, d i = a },
        ⨂[R] i : Fin n, ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R q M (d.1 i)) :=
  letI := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R q (Fin n → M)
    hq hchoose
  TruncatedSymmetricAlgebra.piHomogeneousEquiv R q (fun _ : Fin n => M) a

private theorem truncSym_cyclicInd_twistedPerm_intertwine {M : Type v} [AddCommGroup M]
    [Module R M] (n a : ℕ) :
    (truncSymPiEquiv hq hchoose M n a).toLinearMap ∘ₗ
        TruncatedSymmetricAlgebra.mapDeg R q (cyclicInd n (1 : Module.End R M)) a =
      twistedPerm (extCompPerm n a) (truncSymFiber (R := R) M q n a) ∘ₗ
        (truncSymPiEquiv hq hchoose M n a).toLinearMap := by
  classical
  have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R q (Fin n → M)
    hq hchoose
  let E := truncSymPiEquiv hq hchoose M n a
  suffices hsymm : E.symm.toLinearMap ∘ₗ twistedPerm (extCompPerm n a)
        (truncSymFiber (R := R) M q n a) =
      TruncatedSymmetricAlgebra.mapDeg R q (cyclicInd n (1 : Module.End R M)) a ∘ₗ
        E.symm.toLinearMap from
    symm_comp_eq_comp_symm hsymm
  refine DirectSum.linearMap_ext R fun α => PiTensorProduct.ext <| MultilinearMap.ext fun x => ?_
  apply Subtype.ext
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    twistedPerm_lof, truncSymFiber, PiTensorProduct.reindex_tprod, E, truncSymPiEquiv]
  change ((TruncatedSymmetricAlgebra.piHomogeneousEquiv R q (fun _ : Fin n => M) a).symm
      (DirectSum.lof R _ _ (extCompPerm n a α) (PiTensorProduct.tprod R _)) :
        TruncatedSymmetricAlgebra R q (Fin n → M)) =
    TruncatedSymmetricAlgebra.map R q (cyclicInd n (1 : Module.End R M))
      ((TruncatedSymmetricAlgebra.piHomogeneousEquiv R q (fun _ : Fin n => M) a).symm
        (DirectSum.lof R _ _ α (PiTensorProduct.tprod R x))).1
  rw [TruncatedSymmetricAlgebra.coe_piHomogeneousEquiv_symm_lof_tprod,
    TruncatedSymmetricAlgebra.coe_piHomogeneousEquiv_symm_lof_tprod, map_prod]
  have hsingle : ∀ i : Fin n,
      cyclicInd n (1 : Module.End R M) ∘ₗ LinearMap.single R (fun _ : Fin n => M) i =
        LinearMap.single R (fun _ : Fin n => M) (finRotate n i) := fun i =>
    LinearMap.ext fun v => funext fun j => by
      simp only [LinearMap.comp_apply, LinearMap.single_apply, cyclicInd_apply,
        Module.End.one_apply, ite_self, Pi.single_apply, Equiv.symm_apply_eq]
  refine (Fintype.prod_equiv (finRotate n) _ _ fun i => ?_).symm
  change TruncatedSymmetricAlgebra.map R q (cyclicInd n 1)
      (TruncatedSymmetricAlgebra.map R q (LinearMap.single R (fun _ : Fin n => M) i) (x i).1) =
    TruncatedSymmetricAlgebra.map R q (LinearMap.single R (fun _ : Fin n => M) (finRotate n i))
      (x ((finRotate n).symm (finRotate n i))).1
  rw [← AlgHom.comp_apply, ← TruncatedSymmetricAlgebra.map_comp, hsingle i,
    Equiv.symm_apply_apply]

/-- `PrimePowCyclicAlg` instance for `TruncatedSymmetricAlgebra R q`. -/
noncomputable def truncSymPrimePowCyclicAlg (R : Type u) [CommRing R] (q : ℕ) (hq : q ≠ 0)
    (hchoose : ∀ j, 0 < j → j < q → (q.choose j : R) = 0) :
    PrimePowCyclicAlg.{u, v} R where
  obj V _ _ a := ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R q V a)
  addCommGroup _ _ _ _ := inferInstance
  module _ _ _ _ := inferInstance
  free V _ _ _ a :=
    .of_basis (TruncatedSymmetricAlgebra.monomialBasis R (Module.Free.chooseBasis R V) hq hchoose a)
  finite V _ _ _ a :=
    have : Module.Finite R ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R q V 0) :=
      Module.Finite.equiv (TruncatedSymmetricAlgebra.zeroEquiv R q V (Nat.pos_of_ne_zero hq)).symm
    have : Module.Finite R ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R q V 1) := by
      rw [TruncatedSymmetricAlgebra.homogeneousSubmodule_one_eq_range_ι]
      exact Module.Finite.range (TruncatedSymmetricAlgebra.ι R q V)
    GradedAlgebra.finite_of_eq_pow_one (TruncatedSymmetricAlgebra.homogeneousSubmodule R q V)
      (TruncatedSymmetricAlgebra.homogeneousSubmodule_eq_pow_one R q V) a
  map a f := TruncatedSymmetricAlgebra.mapDeg R q f a
  map_id a := TruncatedSymmetricAlgebra.mapDeg_id R q a
  map_comp a g f := TruncatedSymmetricAlgebra.mapDeg_comp R q g f a
  piEquiv V _ _ n a := truncSymPiEquiv hq hchoose V n a
  piEquiv_natural {V₁ V₂} _ _ _ _ n a f := by
    have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R q (Fin n → V₁)
      hq hchoose
    have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R q (Fin n → V₂)
      hq hchoose
    exact TruncatedSymmetricAlgebra.piHomogeneousEquiv_naturality R q (fun _ : Fin n => V₁)
      (fun _ => f) a
  fiber n a _ α := truncSymFiber (R := R) _ q n a α
  fiber_bijective n _ _ α :=
    (PiTensorProduct.reindex R
      (fun i : Fin n => ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R q _ (α.1 i)))
      (finRotate n)).bijective
  cyclicInd_intertwine n a _ := truncSym_cyclicInd_twistedPerm_intertwine hq hchoose n a
  fiber_const_one {V} _ _ {p} _ _ r b := PiTensorProduct.ext <| MultilinearMap.ext fun x => by
    change (PiTensorProduct.reindex R
        (fun _ : Fin (p ^ r) => ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R q V b))
        (finRotate (p ^ r))) (PiTensorProduct.tprod R x) =
      tenOp (p ^ r) (1 : Module.End R ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R q V b))
        (PiTensorProduct.tprod R x)
    rw [PiTensorProduct.reindex_tprod, tenOp_tprod]
    exact congrArg (PiTensorProduct.tprod R) (funext fun i => by simp [cyclicInd_apply])

end TruncSymPrimePow

section TruncSymJordanLayers

variable {K : Type u} [Field K] {p : ℕ} (hp : p.Prime) (hp0 : (p : K) = 0)
include hp hp0

private theorem finrank_truncSym_jordan_poincareDual {c a b : ℕ}
    (hab : a + b = c * (p - 1)) (k : ℕ) :
    Module.finrank K
        (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K c) a - 1) k) =
      Module.finrank K
        (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K c) b - 1) k) := by
  let u := (IsNilpotent.isUnit_one_add ⟨c, JordanBlock.shift_pow_self K c⟩).unit
  let g : (Fin c → K) ≃ₗ[K] (Fin c → K) := LinearEquiv.ofLinearMap u.1 u.2 u.mul_inv u.inv_mul
  exact TruncatedSymmetricAlgebra.finrank_bottomLayer_poincareDual hp.one_le
    (fun _ hj0 hjp => choose_prime_eq_zero_of_natCast_eq_zero hp hp0 hj0 hjp)
    (by rw [Module.finrank_fin_fun]; exact hab) g
    (by
      change LinearMap.det (JordanBlock.unip K c) ^ (p - 1) = 1
      rw [JordanBlock.det_unip, one_pow]) k

private theorem finrank_truncSym_jordan_of_lt_add {c a k : ℕ}
    (hc : c ≤ p) (ha : a < p) (hgt : p < c + a) (hk : k < p - 1) :
    Module.finrank K
        (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K c) a - 1) k) = 0 :=
  have := ((isFreeNilpotent_iff_subsingleton_bottomLayer _ p).mp
    (isFreeNilpotent_truncSym_jordan_of_lt_add hp hp0 hc ha hgt)).2 k hk
  Module.finrank_zero_of_subsingleton

private theorem finrank_truncSym_jordanTwo_of_lt {a k : ℕ} (ha : a < p - 1) :
    Module.finrank K
        (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K 2) a - 1) k) =
      if a = k then 1 else 0 := by
  have : CharP K p := ringChar.eq_iff.mp <|
    (hp.eq_one_or_self_of_dvd _ (ringChar.dvd hp0)).resolve_left fun h1 =>
      one_ne_zero (α := K) (by simpa using (ringChar.spec K 1).mpr (h1 ▸ dvd_rfl))
  have ha' : a < p := by omega
  have he : (TruncatedSymmetricAlgebra.lowDegEquiv K p (Fin 2 → K) ha').toLinearMap ∘ₗ
        (SymmetricAlgebra.mapDeg K (JordanBlock.unip K 2) a - 1) =
      (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K 2) a - 1) ∘ₗ
        (TruncatedSymmetricAlgebra.lowDegEquiv K p (Fin 2 → K) ha').toLinearMap :=
    intertwine_sub_one_iff.mpr
      (TruncatedSymmetricAlgebra.lowDegEquiv_naturality K p (JordanBlock.unip K 2) ha').symm
  rw [← (BottomLayer.equiv
    (TruncatedSymmetricAlgebra.lowDegEquiv K p (Fin 2 → K) ha') he k).finrank_eq]
  have hu : IsUnit ((a.factorial : ℕ) : K) := isUnit_iff_ne_zero.mpr fun h0 => by
    have := hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff K p a.factorial).mp h0)
    omega
  by_cases hka : a = k
  · subst hka
    rw [(JordanBlock.bottomLayer_symmetricAlgebra_unip_two_equiv hu).finrank_eq,
      Module.finrank_self]
    simp
  · have := JordanBlock.subsingleton_bottomLayer_symmetricAlgebra_unip_two_of_ne hu (Ne.symm hka)
    rw [Module.finrank_zero_of_subsingleton]
    simp [hka]

/-- All-primes `BottomLayer` dimension of `S̄^a(J_2)` for every `a : ℕ` and `k < p - 1`
(including `p = 2`, where `k = 0` and `a ∈ {0, 2}` give `1`). -/
theorem finrank_bottomLayer_truncSym_jordanTwo {a k : ℕ} (hk : k < p - 1) :
    Module.finrank K
        (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K 2) a - 1) k) =
      if a = k ∨ a = 2 * (p - 1) - k then 1 else 0 := by
  by_cases ha1 : a < p - 1
  · rw [finrank_truncSym_jordanTwo_of_lt hp hp0 ha1]
    exact if_congr (by omega) rfl rfl
  · by_cases ha2 : a = p - 1
    · subst ha2
      rw [finrank_truncSym_jordan_of_lt_add hp hp0 hp.two_le (by omega) (by omega) hk]
      simp [show ¬(p - 1 = k ∨ p - 1 = 2 * (p - 1) - k) by omega]
    · by_cases ha3 : a ≤ 2 * (p - 1)
      · rw [finrank_truncSym_jordan_poincareDual hp hp0 (b := 2 * (p - 1) - a) (by omega) k,
          finrank_truncSym_jordanTwo_of_lt hp hp0 (by omega)]
        exact if_congr (by omega) rfl rfl
      · have : Subsingleton (TruncatedSymmetricAlgebra.homogeneousSubmodule K p (Fin 2 → K) a) :=
          TruncatedSymmetricAlgebra.subsingleton_homogeneousSubmodule_pi K p (by simp; omega)
        rw [Module.finrank_zero_of_subsingleton]
        simp [show ¬(a = k ∨ a = 2 * (p - 1) - k) by omega]

/-- All-primes, all-prime-powers `BottomLayer` dimension of `S̄_q^a(J_{p^r})` for every
`r, a, k : ℕ` with `¬ p ∣ (k + 1)` and `q ≠ 0` with vanishing middle binomials in `K`. -/
theorem finrank_bottomLayer_truncSym_jordanPrime {q r a k : ℕ} (hq : q ≠ 0)
    (hchoose : ∀ j, 0 < j → j < q → (q.choose j : K) = 0) (hk : ¬ p ∣ (k + 1)) :
    Module.finrank K
        (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K q (JordanBlock.unip K (p ^ r)) a - 1) k) =
      if p ^ r ∣ a ∧ a ≤ p ^ r * (q - 1) ∧ k = 0 then 1 else 0 := by
  let eLid := TensorProduct.lid K (Fin (p ^ r) → K)
  have heD := TruncatedSymmetricAlgebra.mapDegEquiv_intertwine_one_add q a eLid (by
    change eLid.toLinearMap ∘ₗ (JordanBlock.shift K (p ^ r)).lTensor K =
      JordanBlock.shift K (p ^ r) ∘ₗ eLid.toLinearMap
    exact TensorProduct.ext' fun c v => by simp [eLid])
  rw [JordanBlock.unip,
    ← (BottomLayer.equiv (TruncatedSymmetricAlgebra.mapDegEquiv q eLid a) heD k).finrank_eq]
  by_cases hcond : p ^ r ∣ a ∧ k = 0
  · rcases hcond with ⟨⟨b, rfl⟩, rfl⟩
    have hEq : Module.finrank K (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K q
          (1 + (JordanBlock.shift K (p ^ r)).lTensor K) (p ^ r * b) - 1) 0) =
        Module.finrank K (TruncatedSymmetricAlgebra.frobTwist K
          ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule K q K b) (p ^ r)) :=
      ((truncSymPrimePowCyclicAlg K q hq hchoose).primePowLayerEquiv (V := K) hp hp0 r b).finrank_eq
    rw [hEq, TruncatedSymmetricAlgebra.finrank_frobTwist K (pow_ne_zero r hp.ne_zero)
        (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r)]
    have := TruncatedSymmetricAlgebra.fintypeTruncExponents Unit q b
    rw [Module.finrank_eq_card_basis
      (TruncatedSymmetricAlgebra.monomialBasis K (Module.Basis.singleton Unit K) hq hchoose b)]
    have hdegUnit : ∀ d : Unit →₀ ℕ, d.degree = d () := fun d => by
      rw [show d.degree = d.sum fun _ a => a from rfl,
        Finsupp.sum_fintype d (fun _ a => a) (fun _ => rfl), Finset.univ_unique,
        Finset.sum_singleton]
    by_cases hbq : b < q
    · have : Unique { d : Unit →₀ ℕ // d.degree = b ∧ ∀ i, d i < q } :=
        ⟨⟨⟨Finsupp.single () b, by rw [hdegUnit, Finsupp.single_eq_same],
            fun _ => by simpa using hbq⟩⟩,
          fun d => Subtype.ext (Finsupp.ext fun () => by
            change d.1 () = Finsupp.single () b ()
            rw [Finsupp.single_eq_same, ← hdegUnit, d.2.1])⟩
      rw [Fintype.card_unique]
      have hle : p ^ r * b ≤ p ^ r * (q - 1) := Nat.mul_le_mul_left _ (by omega)
      simp [hle]
    · have : IsEmpty { d : Unit →₀ ℕ // d.degree = b ∧ ∀ i, d i < q } :=
        ⟨fun d => hbq (by rw [← d.2.1, hdegUnit]; exact d.2.2 ())⟩
      rw [Fintype.card_eq_zero]
      have hgt : ¬ p ^ r * b ≤ p ^ r * (q - 1) := fun hle => by
        have := Nat.le_of_mul_le_mul_left hle (Nat.pow_pos hp.pos)
        omega
      simp [hgt]
  · have hdisj : ¬ p ^ r ∣ a ∨ 1 ≤ k := by
      by_cases ha : p ^ r ∣ a
      · exact Or.inr (by have : k ≠ 0 := fun hk0 => hcond ⟨ha, hk0⟩; omega)
      · exact Or.inl ha
    have : Subsingleton (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K q
        (1 + (JordanBlock.shift K (p ^ r)).lTensor K) a - 1) k) :=
      (truncSymPrimePowCyclicAlg K q hq hchoose).subsingleton_bottomLayer_tensor_primePow
        (V := K) hp hp0 hk hdisj
    rw [Module.finrank_zero_of_subsingleton]
    have : ¬ (p ^ r ∣ a ∧ a ≤ p ^ r * (q - 1) ∧ k = 0) := fun ⟨h1, _, h3⟩ => hcond ⟨h1, h3⟩
    simp [this]

end TruncSymJordanLayers

end Core
