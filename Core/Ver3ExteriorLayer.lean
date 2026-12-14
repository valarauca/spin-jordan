/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExteriorPrimeLayer
import Core.TruncSymLayer
import Core.Ver3Kunneth
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.PoincareDuality

/-!
# Shared `c = 2` `Ver₃` Engine and Char-`3` Exterior Layer `⋀^*(A ⊗ J₂)`

Shared `SignedPrimGenAlg` `c = 2` `Ver₃` base-case engine and Part (a) `c = 2` Exterior theorems
(`extC2LayerEquiv`, `subsingleton_extC2_otherLayer`, `extC2LayerEquiv_natural`,
`hasLayerParity_exterior_tensor_two_char3_iff`).
-/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace Core

attribute [local instance] SignedPrimGenAlg.ring SignedPrimGenAlg.algebra SignedPrimGenAlg.graded

universe u

section SharedVer3C2

variable {K : Type u} [Field K]

/-- A linear map between 1-dimensional `K`-vector spaces with a nonzero image is bijective. -/
theorem bijective_of_ne_zero_finrank_one {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (hM : Module.finrank K M = 1) (hN : Module.finrank K N = 1)
    (x : M) (hx : f x ≠ 0) : Function.Bijective f := by
  have := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K M)
  have := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K N)
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp <| Submodule.eq_top_of_finrank_eq
    <| le_antisymm (Submodule.finrank_le _) <| hN ▸
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨f x, ⟨x, rfl⟩⟩, fun h => hx (congrArg Subtype.val h)⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hM.trans hN.symm)).mpr hsurj,
    hsurj⟩

/-- Canonical identification `(Fin 1 → R) ⊗[R] (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)`. -/
noncomputable def fin1TensorTwoEquiv (R : Type u) [CommRing R] :
    ((Fin 1 → R) ⊗[R] (Fin 2 → R)) ≃ₗ[R] (Fin 2 → R) :=
  (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) R R) (LinearEquiv.refl R _)).trans
    (TensorProduct.lid R (Fin 2 → R))

theorem fin1TensorTwoEquiv_intertwine (R : Type u) [CommRing R] :
    (fin1TensorTwoEquiv R).toLinearMap ∘ₗ (JordanBlock.shift R 2).lTensor (Fin 1 → R) =
      JordanBlock.shift R 2 ∘ₗ (fin1TensorTwoEquiv R).toLinearMap :=
  TensorProduct.ext' fun _ _ => by simp [fin1TensorTwoEquiv]

theorem shift2_single (R : Type*) [CommRing R] (i : Fin 2) :
    JordanBlock.shift R 2 (Pi.single i (1 : R)) = if i = 0 then Pi.single 1 1 else 0 :=
  funext fun j => by fin_cases i <;> fin_cases j <;> simp [JordanBlock.shift_apply]

theorem fin1Ver3Shift_intertwine (S : SignedPrimGenAlg K) (b : ℕ) :
    (S.toGradedExpAlg.mapEquiv b (fin1TensorTwoEquiv K)).toLinearMap ∘ₗ
        ver3ShiftDeg S 2 (Fin 1 → K) b =
      (S.toGradedExpAlg.map b (JordanBlock.unip K 2) - 1) ∘ₗ
        (S.toGradedExpAlg.mapEquiv b (fin1TensorTwoEquiv K)).toLinearMap :=
  S.toGradedExpAlg.map_intertwine_sub_one (fin1TensorTwoEquiv_intertwine K) b

/-- Action of `ver3ShiftDeg S 2 A 1` on degree-`1` basis tensors `v ⊗ₜ Pi.single i 1`. -/
theorem ver3ShiftDeg_one_single (S : SignedPrimGenAlg K)
    {A : Type u} [AddCommGroup A] [Module K A] (v : A) (i : Fin 2) :
    ver3ShiftDeg S 2 A 1 ((S.oneEquiv (A ⊗[K] (Fin 2 → K))).symm (v ⊗ₜ[K] Pi.single i 1)) =
      if i = 0 then (S.oneEquiv _).symm (v ⊗ₜ[K] (Pi.single 1 1 : Fin 2 → K)) else 0 := by
  refine Subtype.ext ?_
  change S.algMap (1 + (JordanBlock.shift K 2).lTensor A)
      ((S.oneEquiv _).symm (v ⊗ₜ[K] (Pi.single i 1 : Fin 2 → K)) : S.alg _) -
      ((S.oneEquiv _).symm (v ⊗ₜ[K] (Pi.single i 1 : Fin 2 → K)) : S.alg _) = _
  rw [S.algMap_coe_oneEquiv_symm, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.lTensor_tmul, map_add, Submodule.coe_add, add_sub_cancel_left, shift2_single]
  split_ifs <;> simp

theorem ver3AlgOfVer3_even (S : SignedPrimGenAlg K) (A : Type u) [AddCommGroup A] [Module K A]
    (a : ℕ) (x : BottomLayer (ver3ShiftDeg S 2 A a) 0) :
    Ver3Alg.ofEvenDeg (S.piece _) (ver3Preserves S _) a x = ver3AlgOfVer3 S 2 A a (x, 0) :=
  Ver3Alg.ext rfl (map_zero _).symm

theorem ver3AlgOfVer3_odd (S : SignedPrimGenAlg K) (A : Type u) [AddCommGroup A] [Module K A]
    (a : ℕ) (y : BottomLayer (ver3ShiftDeg S 2 A a) 1) :
    Ver3Alg.ofOddDeg (S.piece _) (ver3Preserves S _) a y = ver3AlgOfVer3 S 2 A a (0, y) :=
  Ver3Alg.ext (map_zero _).symm rfl

/-- Degree-`1` odd `BottomLayer` generator `A →ₗ[K] BottomLayer (ver3ShiftDeg S 2 A 1) 1`. -/
noncomputable def ver3OddDegOneLayer (S : SignedPrimGenAlg K)
    (A : Type u) [AddCommGroup A] [Module K A] : A →ₗ[K] BottomLayer (ver3ShiftDeg S 2 A 1) 1 where
  toFun v := Submodule.Quotient.mk ⟨(S.oneEquiv _).symm (v ⊗ₜ[K] Pi.single 1 1),
    Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr (by simpa using ver3ShiftDeg_one_single S v 1),
      LinearMap.mem_range.mpr ⟨(S.oneEquiv _).symm (v ⊗ₜ[K] (Pi.single 0 1 : Fin 2 → K)), by
        rw [pow_one]
        simpa using ver3ShiftDeg_one_single S v 0⟩⟩⟩
  map_add' _ _ := congrArg Submodule.Quotient.mk <| Subtype.ext <| by simp [TensorProduct.add_tmul]
  map_smul' r v := congrArg Submodule.Quotient.mk <| Subtype.ext <| by
    change (S.oneEquiv _).symm ((r • v) ⊗ₜ[K] Pi.single 1 1) = _
    rw [← TensorProduct.smul_tmul', map_smul]
    rfl

/-- Canonical purely-odd degree-`1` generator `A →ₗ[K] Ver3Alg K (ver3AlgUnip S 2 A)`. -/
noncomputable def ver3OddDegOneGen (S : SignedPrimGenAlg K)
    (A : Type u) [AddCommGroup A] [Module K A] : A →ₗ[K] Ver3Alg K (ver3AlgUnip S 2 A) :=
  Ver3Alg.ofOddDeg (S.piece _) (ver3Preserves S _) 1 ∘ₗ ver3OddDegOneLayer S A

/-- Universal bijectivity when both `M` and `S.piece (A ⊗ J₂) a` are 1-dimensional, `D ^ n = 0`,
and `f x` equals `Ver3Alg.ofEvenDeg a [z]` for a nonzero `z` (no `[CharP K 3]` needed). -/
theorem ver3_bij_even_of_finrank_one (S : SignedPrimGenAlg K)
    {A M : Type u} [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M] {a n : ℕ}
    (f : M →ₗ[K] Ver3Alg K (ver3AlgUnip S 2 A)) (hM : Module.finrank K M = 1)
    (hdim : Module.finrank K (S.piece (A ⊗[K] (Fin 2 → K)) a) = 1)
    (hpow : ver3ShiftDeg S 2 A a ^ n = 0) (x : M) (z : S.piece (A ⊗[K] (Fin 2 → K)) a)
    (hz0 : z ≠ 0) (hfx : ∃ (hk : z ∈ ker (ver3ShiftDeg S 2 A a) ⊓ range (ver3ShiftDeg S 2 A a ^ 0)),
      f x = Ver3Alg.ofEvenDeg (S.piece _) (ver3Preserves S _) a (Submodule.Quotient.mk ⟨z, hk⟩)) :
    Function.Bijective (ver3AlgProj S 2 A a ∘ₗ f) := by
  have := Module.finite_of_finrank_pos (hdim ▸ zero_lt_one)
  have hZ : ver3ShiftDeg S 2 A a = 0 := eq_zero_of_isNilpotent_of_finrank_le_one hdim.le ⟨n, hpow⟩
  have hV : Module.finrank K (Ver3 (ver3ShiftDeg S 2 A a)) = 1 := by
    rw [hZ]
    have e : BottomLayer (0 : Module.End K (S.piece (A ⊗[K] (Fin 2 → K)) a)) 0 ≃ₗ[K] _ :=
      (Submodule.quotEquivOfEqBot _ (by ext ⟨y, _⟩; simp [Submodule.submoduleOf])).trans
        (LinearEquiv.ofTop _ (by ext y; simp))
    have := Module.Finite.equiv e.symm
    have : Subsingleton (BottomLayer (0 : Module.End K (S.piece (A ⊗[K] (Fin 2 → K)) a)) 1) := by
      rw [BottomLayer, show ker (0 : Module.End K _) ⊓ range ((0 : Module.End K _) ^ 1) = ⊥ by simp]
      infer_instance
    change Module.finrank K (BottomLayer (0 : Module.End K _) 0 × BottomLayer _ 1) = 1
    rw [Module.finrank_prod, e.finrank_eq, hdim, Module.finrank_zero_of_subsingleton, add_zero]
  obtain ⟨hk, hfx⟩ := hfx
  refine bijective_of_ne_zero_finrank_one _ hM hV x fun h0 => ?_
  let q : BottomLayer (ver3ShiftDeg S 2 A a) 0 := Submodule.Quotient.mk ⟨z, hk⟩
  have hev : q = 0 := congrArg Prod.fst <| (ver3AlgProj_ofVer3 S 2 A a (q, 0)).symm.trans <|
    (congrArg (ver3AlgProj S 2 A a) (hfx.trans (ver3AlgOfVer3_even S A a q))).symm.trans h0
  obtain ⟨y, hy⟩ := ((Submodule.Quotient.mk_eq_zero _).mp hev).2
  exact hz0 (((LinearMap.congr_fun hZ y).symm.trans (by simpa using hy)).symm)

/-- Universal degree-`1` base-case bijectivity on `Fin 1 → K` for `ver3OddDegOneGen`. -/
theorem ver3_bij_one_of_degOneGen (S : SignedPrimGenAlg K)
    {M : Type u} [AddCommGroup M] [Module K M]
    (f : M →ₗ[K] Ver3Alg K (ver3AlgUnip S 2 (Fin 1 → K))) (hM : Module.finrank K M = 1)
    (x : M) (hx : f x = ver3OddDegOneGen S (Fin 1 → K) (Pi.single 0 1)) :
    Function.Bijective (ver3AlgProj S 2 (Fin 1 → K) 1 ∘ₗ f) := by
  let e1 : S.piece ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 1 ≃ₗ[K] (Fin 2 → K) :=
    (S.toGradedExpAlg.mapEquiv 1 (fin1TensorTwoEquiv K)).trans
      (S.toGradedExpAlg.oneEquiv (Fin 2 → K))
  have hI1 : e1.toLinearMap ∘ₗ ver3ShiftDeg S 2 (Fin 1 → K) 1 =
      JordanBlock.shift K 2 ∘ₗ e1.toLinearMap :=
    trans_intertwine (fin1Ver3Shift_intertwine S 1) (by
      simpa [JordanBlock.unip] using
        intertwine_sub_one_iff.mpr (S.toGradedExpAlg.oneEquiv_natural (JordanBlock.unip K 2)))
  have hT : Module.finrank K (Ver3 (ver3ShiftDeg S 2 (Fin 1 → K) 1)) = 1 := by
    rw [(Ver3.equiv e1 hI1).finrank_eq]
    have := JordanBlock.subsingleton_bottomLayer K (d := 2) (k := 0) (by omega)
    change Module.finrank K (BottomLayer (JordanBlock.shift K 2) 0 × BottomLayer _ 1) = 1
    rw [Module.finrank_prod, Module.finrank_zero_of_subsingleton, zero_add,
      (JordanBlock.bottomLayerEquiv K (d := 2) (by omega)).finrank_eq, Module.finrank_self]
  refine bijective_of_ne_zero_finrank_one _ hM hT x fun h0 => ?_
  let q : BottomLayer (ver3ShiftDeg S 2 (Fin 1 → K) 1) 1 := ver3OddDegOneLayer S _ (Pi.single 0 1)
  have hq0 : q = 0 := congrArg Prod.snd <| (ver3AlgProj_ofVer3 S 2 _ 1 (0, q)).symm.trans <|
    (congrArg (ver3AlgProj S 2 _ 1) (hx.trans (ver3AlgOfVer3_odd S _ 1 q))).symm.trans h0
  have hod : BottomLayer.map hI1 1 q = 0 := (congrArg _ hq0).trans (map_zero _)
  change Submodule.Quotient.mk _ = 0 at hod
  rw [Submodule.Quotient.mk_eq_zero, JordanBlock.shift_pow_self K 2] at hod
  have hval : e1 ((S.oneEquiv _).symm ((Pi.single 0 (1 : K) : Fin 1 → K) ⊗ₜ[K] Pi.single 1 1)) =
      Pi.single 1 1 := (S.oneEquiv (Fin 2 → K)).symm.injective <|
    ((S.oneEquiv (Fin 2 → K)).symm_apply_apply _).trans <| Subtype.ext <| by
      change S.algMap (fin1TensorTwoEquiv K).toLinearMap _ = _
      simpa [fin1TensorTwoEquiv] using S.algMap_coe_oneEquiv_symm (fin1TensorTwoEquiv K).toLinearMap
        ((Pi.single 0 (1 : K) : Fin 1 → K) ⊗ₜ[K] Pi.single 1 1)
  exact one_ne_zero (α := K) (by simpa using congrFun (hval.symm.trans hod.2.choose_spec.symm) 1)

variable [CharP K 3]

/-- Universal degree-`0` base-case bijectivity whenever a 1-dim source hits `1`. -/
theorem ver3_bij_zero_of_one (S : SignedPrimGenAlg K)
    {A M : Type u} [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]
    (f : M →ₗ[K] Ver3Alg K (ver3AlgUnip S 2 A)) (hM : Module.finrank K M = 1)
    (x : M) (hx : f x = 1) : Function.Bijective (ver3AlgProj S 2 A 0 ∘ₗ f) :=
  ver3_bij_even_of_finrank_one S f hM (by rw [(S.zeroEquiv _).finrank_eq, Module.finrank_self])
    (ver3ShiftDeg_pow_three S (by decide) A 0) x ⟨1, SetLike.one_mem_graded _⟩
    (fun h10 => one_ne_zero (α := K)
      (by simpa [S.zeroEquiv_one] using congrArg (S.zeroEquiv _) h10))
    ⟨Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr (Subtype.ext (by simp)), by simp⟩,
     hx.trans (Ver3Alg.ext rfl rfl)⟩

section AbstractGradedVer3

variable {B : Type*} [Ring B] [Algebra K B] {ℬ : ℕ → Submodule K B}
  {P : B →ₐ[K] B} (hp : GradedAlgebra.PreservesGrading ℬ ℬ P.toLinearMap)

section TwoOdd

variable {d₁ d₂ : ℕ} {a y₁ : ℬ d₁} {b y₂ : ℬ d₂} {ha hb}
  (hy₁ : (GradedAlgebra.mapDeg ℬ ℬ P.toLinearMap hp d₁ - 1) y₁ = a)
  (hy₂ : (GradedAlgebra.mapDeg ℬ ℬ P.toLinearMap hp d₂ - 1) y₂ = b)
include hy₁ hy₂

/-- Commutativity of odd homogeneous `Ver₃` classes whose lifts anticommute. -/
theorem ver3Alg_oddDeg_comm_of_antiComm (h1 : (a : B) * (y₂ : B) + (y₂ : B) * (a : B) = 0)
    (h2 : (y₁ : B) * (b : B) + (b : B) * (y₁ : B) = 0) :
    Ver3Alg.ofOddDeg ℬ hp d₁ (Submodule.Quotient.mk ⟨a, ha⟩) *
        Ver3Alg.ofOddDeg ℬ hp d₂ (Submodule.Quotient.mk ⟨b, hb⟩) =
      Ver3Alg.ofOddDeg ℬ hp d₂ (Submodule.Quotient.mk ⟨b, hb⟩) *
        Ver3Alg.ofOddDeg ℬ hp d₁ (Submodule.Quotient.mk ⟨a, ha⟩) := by
  have hs {u v : B} (h : u * v + v * u = 0) : u * v = (-1 : K) • (v * u) :=
    (eq_neg_of_add_eq_zero_left h).trans (neg_one_smul K _).symm
  simpa [Ver3Alg.ofOddDeg, neg_neg, one_smul] using Ver3Alg.odd_mul_comm_of_signed (P := P) (-1 : K)
    (m := ⟨a.1, LinearMap.mem_ker.mpr (congrArg Subtype.val ha.1),
      ⟨y₁.1, by simpa [pow_one] using congrArg Subtype.val hy₁⟩⟩)
    (n := ⟨b.1, LinearMap.mem_ker.mpr (congrArg Subtype.val hb.1),
      ⟨y₂.1, by simpa [pow_one] using congrArg Subtype.val hy₂⟩⟩)
    (congrArg Subtype.val hy₁) (congrArg Subtype.val hy₂) (hs h1) (hs h2)

/-- Product of two odd homogeneous `Ver₃` classes `[a] * [b] = [a * y₂ - y₁ * b]` in any graded
algebra with degree-preserving endomorphism `P`. -/
theorem ver3Alg_ofOddDeg_mul_ofOddDeg_mk [GradedAlgebra ℬ] (z : ℬ (d₁ + d₂))
    (hz : (a : B) * (y₂ : B) - (y₁ : B) * (b : B) = (z : B)) :
    ∃ hk, Ver3Alg.ofOddDeg ℬ hp d₁ (Submodule.Quotient.mk ⟨a, ha⟩) *
        Ver3Alg.ofOddDeg ℬ hp d₂ (Submodule.Quotient.mk ⟨b, hb⟩) =
      Ver3Alg.ofEvenDeg ℬ hp (d₁ + d₂) (Submodule.Quotient.mk ⟨z, hk⟩) := by
  have hsub : Ver3Alg.mulDegBilin ℬ d₁ d₂ a y₂ - Ver3Alg.mulDegBilin ℬ d₁ d₂ y₁ b = z :=
    Subtype.ext hz
  refine ⟨⟨hsub ▸ (unipBilin11_mem (Ver3Alg.mulDegBilin ℬ d₁ d₂)
    (Ver3Alg.isUnipBilin_mulDeg ℬ hp d₁ d₂) ha.1 hb.1 hy₁ hy₂).1, by simp⟩, ?_⟩
  rw [Ver3Alg.ofOddDeg_mul_ofOddDeg, unipBilin11_mk _ _ hy₁ hy₂]
  exact congrArg (Ver3Alg.ofEvenDeg ℬ hp (d₁ + d₂))
    (congrArg Submodule.Quotient.mk (Subtype.ext hsub))

end TwoOdd

/-- Square representative and cube vanishing for an anticommuting square-zero odd `Ver₃` class. -/
theorem ver3Alg_oddDeg_sq_cube_of_antiComm [GradedAlgebra ℬ] {d : ℕ} {a y : ℬ d} {ha}
    (hy : (GradedAlgebra.mapDeg ℬ ℬ P.toLinearMap hp d - 1) y = a)
    (hswap : (a : B) * (y : B) + (y : B) * (a : B) = 0) (hsq0 : (a : B) * (a : B) = 0) :
    let w : ℬ (d + d) := ⟨(-2 : K) • ((y : B) * (a : B)),
      Submodule.smul_mem _ _ (SetLike.mul_mem_graded y.2 a.2)⟩
    (∃ hk, Ver3Alg.ofOddDeg ℬ hp d (Submodule.Quotient.mk ⟨a, ha⟩) *
        Ver3Alg.ofOddDeg ℬ hp d (Submodule.Quotient.mk ⟨a, ha⟩) =
      Ver3Alg.ofEvenDeg ℬ hp (d + d) (Submodule.Quotient.mk ⟨w, hk⟩)) ∧
    Ver3Alg.ofOddDeg ℬ hp d (Submodule.Quotient.mk ⟨a, ha⟩) ^ 3 = 0 := by
  intro w
  have hsq := ver3Alg_ofOddDeg_mul_ofOddDeg_mk hp (ha := ha) (hb := ha) hy hy w <| by
    simpa [w, neg_sub_left, ← two_smul K, ← neg_smul] using
      congrArg (· - (y : B) * (a : B)) (eq_neg_of_add_eq_zero_left hswap)
  refine ⟨hsq, ?_⟩
  obtain ⟨hk, hsqv⟩ := hsq
  refine (((pow_succ _ 2).trans (congrArg (· * _) (sq _))).trans (congrArg (· * _) hsqv)).trans <|
    (Ver3Alg.ofEvenDeg_mul_ofOddDeg ℬ hp (d + d) d _ _).trans ?_
  have hab : (w : B) * (a : B) = 0 := by
    simp only [w, smul_mul_assoc, mul_assoc, hsq0, mul_zero, smul_zero]
  exact (congrArg _ ((unipBilinLeft_mk _ _ _ _ _ _).trans
    ((congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext hab))).trans
      (Submodule.Quotient.mk_zero _)))).trans (map_zero _)

end AbstractGradedVer3

theorem ver3OddDegOneGen_natural (S : SignedPrimGenAlg K)
    {A B : Type u} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (v : A) :
    ver3AlgMap S 2 f (ver3OddDegOneGen S A v) = ver3OddDegOneGen S B (f v) := by
  refine Ver3Alg.ext (map_zero _) (congrArg Submodule.Quotient.mk <| Subtype.ext ?_)
  change S.algMap (f.rTensor (Fin 2 → K))
      ((S.oneEquiv (A ⊗[K] (Fin 2 → K))).symm (v ⊗ₜ[K] Pi.single 1 1) : S.alg _) = _
  rw [S.algMap_coe_oneEquiv_symm]
  rfl

/-- Homogeneous degree and pure mod-`2` parity preservation for algebra homs from a
degree-`1`-generated graded algebra into `Ver3Alg K (ver3AlgUnip S 2 A)`. -/
theorem ver3AlgHom_mem_and_pure (S : SignedPrimGenAlg K)
    {A B : Type u} [AddCommGroup A] [Module K A] [Ring B] [Algebra K B]
    (ℬ : ℕ → Submodule K B) (hpow : ∀ d, ℬ d = ℬ 1 ^ d)
    (φ : B →ₐ[K] Ver3Alg K (ver3AlgUnip S 2 A)) (s : ℕ)
    (h1 : ∀ w ∈ ℬ 1, φ w ∈ Ver3Alg.ver3DegPiece (S.piece _) (ver3Preserves S _) s ∧ (φ w).even = 0)
    {d : ℕ} {x : B} (hx : x ∈ ℬ d) :
    φ x ∈ Ver3Alg.ver3DegPiece (S.piece _) (ver3Preserves S _) (d * s) ∧
      (d % 2 = 0 → (φ x).odd = 0) ∧ (d % 2 = 1 → (φ x).even = 0) := by
  refine Submodule.pow_induction_on_left' (ℬ 1)
    (C := fun k z _ => φ z ∈ Ver3Alg.ver3DegPiece (S.piece _) (ver3Preserves S _) (k * s) ∧
      (k % 2 = 0 → (φ z).odd = 0) ∧ (k % 2 = 1 → (φ z).even = 0))
    (fun r => ⟨by rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, zero_mul]
                  exact Submodule.smul_mem _ _ (Ver3Alg.one_mem_ver3DegPiece _ _),
               fun _ => (congrArg Ver3Alg.odd (AlgHom.commutes φ r)).trans
                 ((Algebra.algebraMap_eq_smul_one (A := Ver3Alg K (ver3AlgUnip S 2 A)) r ▸
                   Ver3Alg.smul_odd r (1 : Ver3Alg K (ver3AlgUnip S 2 A))).trans (smul_zero r)),
               fun h => absurd h (by omega)⟩)
    (fun _ _ _ _ _ ha hb => ⟨by rw [map_add]; exact add_mem ha.1 hb.1,
      fun h => by rw [map_add, Ver3Alg.add_odd, ha.2.1 h, hb.2.1 h, add_zero],
      fun h => by rw [map_add, Ver3Alg.add_even, ha.2.2 h, hb.2.2 h, add_zero]⟩)
    (fun w hw k _ _ ih => by
      have hwg := h1 w hw
      rw [map_mul]
      exact ⟨(show s + k * s = k.succ * s by rw [Nat.succ_mul, add_comm]) ▸
          Ver3Alg.mul_mem_ver3DegPiece _ _ hwg.1 ih.1,
        fun _ => by simp [hwg.2, ih.2.2 (by omega)], fun _ => by simp [hwg.2, ih.2.1 (by omega)]⟩)
    (hpow d ▸ hx)

end SharedVer3C2

/-! ### Part (a): `c = 2` Exterior `⋀^*(A ⊗ J₂) ↔ S̄₃^*(A)` -/

section ExteriorC2

open TruncatedSymmetricAlgebra

variable {K : Type u} [Field K] [CharP K 3]

omit [CharP K 3] in
private theorem ext_oneEquiv_rel {A : Type u} [AddCommGroup A] [Module K A] :
    let e := (exteriorSignedPrimGenAlg K).oneEquiv (A ⊗[K] (Fin 2 → K))
    (∀ a b, (e.symm a).1 * (e.symm b).1 + (e.symm b).1 * (e.symm a).1 = 0) ∧
    (∀ a, (e.symm a).1 * (e.symm a).1 = 0) :=
  let c (x : A ⊗[K] (Fin 2 → K)) := ExteriorAlgebra.coe_oneEquiv_symm K x
  ⟨fun a b => show ((exteriorPower.oneEquiv K _).symm a).1 * ((exteriorPower.oneEquiv K _).symm b).1
      + ((exteriorPower.oneEquiv K _).symm b).1 * ((exteriorPower.oneEquiv K _).symm a).1 = 0 from
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) (c a) (c b))
        (congrArg₂ (· * ·) (c b) (c a))).trans (ExteriorAlgebra.ι_add_mul_swap a b),
   fun a => show ((exteriorPower.oneEquiv K _).symm a).1 * ((exteriorPower.oneEquiv K _).symm a).1 =
      0 from (congrArg₂ (· * ·) (c a) (c a)).trans (ExteriorAlgebra.ι_sq_zero a)⟩

private noncomputable def extC2AlgHom (A : Type u) [AddCommGroup A] [Module K A] :
    TruncatedSymmetricAlgebra K 3 A →ₐ[K]
      Ver3Alg K (ver3AlgUnip (exteriorSignedPrimGenAlg K) 2 A) :=
  let S := exteriorSignedPrimGenAlg K
  liftOfComm K 3 (ver3OddDegOneGen S A)
    (fun u v => show ver3OddDegOneGen S A u * ver3OddDegOneGen S A v = _ from
      ver3Alg_oddDeg_comm_of_antiComm (ver3Preserves S _)
        (by simpa using ver3ShiftDeg_one_single S u 0)
        (by simpa using ver3ShiftDeg_one_single S v 0)
        (ext_oneEquiv_rel.1 _ _) (ext_oneEquiv_rel.1 _ _))
    (fun v => show ver3OddDegOneGen S A v ^ 3 = 0 from
      (ver3Alg_oddDeg_sq_cube_of_antiComm (ver3Preserves S _)
        (by simpa using ver3ShiftDeg_one_single S v 0)
        (ext_oneEquiv_rel.1 _ _) (ext_oneEquiv_rel.2 _)).2)

private theorem extC2AlgHom_natural {A B : Type u} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (f : A →ₗ[K] B) :
    (ver3AlgMap (exteriorSignedPrimGenAlg K) 2 f).comp (extC2AlgHom A) =
      (extC2AlgHom B).comp (map K 3 f) :=
  algHom_ext K 3 <| LinearMap.ext fun v => by simp [extC2AlgHom, ver3OddDegOneGen_natural]

private theorem extC2AlgHom_mem_and_pure {A : Type u} [AddCommGroup A] [Module K A] {a : ℕ}
    {x : TruncatedSymmetricAlgebra K 3 A} (hx : x ∈ homogeneousSubmodule K 3 A a) :
    extC2AlgHom A x ∈ Ver3Alg.ver3DegPiece ((exteriorSignedPrimGenAlg K).piece _)
        (ver3Preserves (exteriorSignedPrimGenAlg K) _) a ∧
      (a % 2 = 0 → (extC2AlgHom A x).odd = 0) ∧ (a % 2 = 1 → (extC2AlgHom A x).even = 0) := by
  simpa only [mul_one] using ver3AlgHom_mem_and_pure (exteriorSignedPrimGenAlg K)
    (homogeneousSubmodule K 3 A) (homogeneousSubmodule_eq_pow_one K 3 A) (extC2AlgHom A) 1
    (fun w hw => by
      obtain ⟨v, rfl⟩ := homogeneousSubmodule_one_eq_range_ι K 3 A ▸ hw
      rw [extC2AlgHom, liftOfComm_ι]
      exact ⟨Submodule.mem_sup_right ⟨_, rfl⟩, rfl⟩) hx

private noncomputable def extC2System (K : Type u) [Field K] [CharP K 3] :
    Ver3KunnethSystem (exteriorSignedPrimGenAlg K) 2 where
  H A _ _ a := ⟨homogeneousSubmodule K 3 A a⟩
  map a f := mapDeg K 3 f a
  map_id a := mapDeg_id K 3 a
  map_comp a g f := mapDeg_comp K 3 g f a
  prodEquiv A₁ A₂ _ _ _ _ a := prodHomogeneousEquiv K 3 A₁ A₂ a
  hom A _ _ a := (extC2AlgHom A).toLinearMap ∘ₗ (homogeneousSubmodule K 3 A a).subtype
  hmem _ _ _ _ x := (extC2AlgHom_mem_and_pure x.2).1
  hnat f _ x := AlgHom.congr_fun (extC2AlgHom_natural f) x.1
  hprod A₁ A₂ _ _ _ _ a k x y := by
    change extC2AlgHom (A₁ × A₂) (((prodSplitting K 3 A₁ A₂).homogeneousEquiv a).symm
      (DirectSum.lof K _ _ k (x ⊗ₜ[K] y)) : TruncatedSymmetricAlgebra K 3 (A₁ × A₂)) = _
    rw [GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
      GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul, (prodSplitting K 3 A₁ A₂).symm_tmul,
      map_mul]
    exact congrArg₂ (· * ·) (AlgHom.congr_fun (extC2AlgHom_natural (inl K A₁ A₂)) x.1).symm
      (AlgHom.congr_fun (extC2AlgHom_natural (inr K A₁ A₂)) y.1).symm

private theorem extC2_bij_zero (n : ℕ) : (extC2System K).BijAt (Fin n → K) 0 :=
  ver3_bij_zero_of_one (exteriorSignedPrimGenAlg K) _
    (by change Module.finrank K (homogeneousSubmodule K 3 (Fin n → K) 0) = 1
        rw [(zeroEquiv K 3 (Fin n → K) (by decide)).finrank_eq, Module.finrank_self])
    ⟨1, SetLike.one_mem_graded _⟩ (map_one (extC2AlgHom _))

private theorem extC2_bij_fin_of_gt {n a : ℕ} (ha : 2 * n < a) :
    (extC2System K).BijAt (Fin n → K) a := by
  have : Subsingleton ((extC2System K).H (Fin n → K) a) :=
    subsingleton_homogeneousSubmodule_pi K 3 (by simp; omega)
  have : Subsingleton ((exteriorSignedPrimGenAlg K).piece ((Fin n → K) ⊗[K] (Fin 2 → K)) a) :=
    exteriorPower.subsingleton_of_finrank_lt (by simp [Module.finrank_tensorProduct]; omega)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

private theorem extC2_bij_fin1 (a : ℕ) : (extC2System K).BijAt (Fin 1 → K) a := by
  let S := exteriorSignedPrimGenAlg K
  let v₀ : Fin 1 → K := Pi.single 0 1
  have hch3 : ∀ k, 0 < k → k < 3 → ((3 : ℕ).choose k : K) = 0 := fun _ h0 h3 =>
    choose_prime_eq_zero_of_natCast_eq_zero (by decide) (CharP.cast_eq_zero K 3) h0 h3
  have h1v : ι K 3 (Fin 1 → K) v₀ ∈ homogeneousSubmodule K 3 (Fin 1 → K) 1 :=
    (homogeneousSubmodule_one_eq_range_ι K 3 (Fin 1 → K)).symm ▸ ⟨v₀, rfl⟩
  have hι : extC2AlgHom (Fin 1 → K) (ι K 3 (Fin 1 → K) v₀) = ver3OddDegOneGen S (Fin 1 → K) v₀ := by
    simp [extC2AlgHom, S]
  match a with
  | 0 => exact extC2_bij_zero 1
  | 1 =>
    exact ver3_bij_one_of_degOneGen S _
      (((truncSymSignedPrimGenAlg K 3 (by decide) hch3).oneEquiv (Fin 1 → K)).finrank_eq.trans
        (Module.finrank_fin_fun K)) ⟨ι K 3 _ v₀, h1v⟩ hι
  | 2 =>
    obtain ⟨hk, hsq⟩ := (ver3Alg_oddDeg_sq_cube_of_antiComm (ver3Preserves S _)
      (by simpa using ver3ShiftDeg_one_single S v₀ 0)
      (ext_oneEquiv_rel.1 _ _) (ext_oneEquiv_rel.2 _)).1
    refine ver3_bij_even_of_finrank_one S ((extC2System K).hom (Fin 1 → K) 2)
      ((topEquivOfBasis (n := 3) (by decide) hch3 (Pi.basisFun K (Fin 1))).finrank_eq.trans
        (Module.finrank_self K))
      (((S.toGradedExpAlg.mapEquiv 2 (fin1TensorTwoEquiv K)).trans (exteriorPower.topBasisEquiv
        (Pi.basisFun K (Fin 2)) (Fintype.card_fin 2))).finrank_eq.trans (Module.finrank_self K))
      (ver3ShiftDeg_pow_three S (by decide) _ 2)
      ⟨(ι K 3 _ v₀) ^ 2, by simpa using SetLike.pow_mem_graded 2 h1v⟩ _ (fun hrep0 => ?_)
      ⟨hk, show extC2AlgHom (Fin 1 → K) ((ι K 3 _ v₀) ^ 2) = _ from
        ((congrArg (extC2AlgHom _) (sq _)).trans (map_mul _ _ _)).trans
          ((congrArg₂ (· * ·) hι hι).trans hsq)⟩
    have h0 := congrArg (S.algMap (fin1TensorTwoEquiv K).toLinearMap ∘ Subtype.val) hrep0
    rw [Function.comp_apply, Function.comp_apply, Submodule.coe_zero, _root_.map_zero, map_smul,
      map_mul, S.algMap_coe_oneEquiv_symm, S.algMap_coe_oneEquiv_symm] at h0
    have he (i : Fin 2) : (((S.oneEquiv _).symm (fin1TensorTwoEquiv K (v₀ ⊗ₜ Pi.single i 1))).1 :
        ExteriorAlgebra K (Fin 2 → K)) = ExteriorAlgebra.ι K (Pi.single i 1) :=
      (ExteriorAlgebra.coe_oneEquiv_symm K _).trans (congrArg _ (by simp [fin1TensorTwoEquiv, v₀]))
    refine (smul_eq_zero.mp ((congrArg ((-2 : K) • ·) (congrArg₂ (· * ·) (he 0) (he 1))).symm.trans
      h0)).elim (fun h => (isUnit_two_of_char3 K).ne_zero (neg_eq_zero.mp h)) fun hbas => ?_
    let s : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (by simp)⟩
    have hg : ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = _root_.id := funext fun i => by
      have hlt := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide : (0 : Fin 2) < 1)
      fin_cases i <;> exact Fin.ext (by dsimp; omega)
    exact ((Pi.basisFun K (Fin 2)).exteriorPower 2).ne_zero s (Subtype.ext <|
      (show (((Pi.basisFun K (Fin 2)).exteriorPower 2 s : ExteriorAlgebra K (Fin 2 → K))) =
          ExteriorAlgebra.ι K (Pi.single 0 1) * ExteriorAlgebra.ι K (Pi.single 1 1) by
        simp [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe, hg,
          ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, Matrix.vecTail]).trans hbas)
  | _ + 3 => exact extC2_bij_fin_of_gt (by omega)

private theorem extC2_bij (A : Type u) [AddCommGroup A] [Module K A] [Module.Finite K A] (a : ℕ) :
    (extC2System K).BijAt A a :=
  (extC2System K).bijective_of_finOne (by decide)
    (fun | 0 => extC2_bij_zero 0 | _ + 1 => extC2_bij_fin_of_gt (by omega)) extC2_bij_fin1 A a

private theorem extC2_pure (A : Type u) [AddCommGroup A] [Module K A] (a : ℕ) :
    (extC2System K).PureAt A a a :=
  ⟨fun h0 x => (extC2AlgHom_mem_and_pure x.2).2.1 h0,
   fun h1 x => (extC2AlgHom_mem_and_pure x.2).2.2 h1⟩

omit [CharP K 3] in
private theorem extC2_shift_eq (A : Type u) [AddCommGroup A] [Module K A] (a : ℕ) :
    ver3ShiftDeg (exteriorSignedPrimGenAlg K) 2 A a =
      exteriorPower.map a (1 + (JordanBlock.shift K 2).lTensor A) - 1 :=
  congrArg (· - 1) (ExteriorAlgebra.mapDeg_eq_exteriorPower_map K _ a)

/-- Char-`3` `c = 2` exterior layer equivalence `S̄₃^a(A) ≃ₗ[K] BottomLayer (⋀^a(A ⊗ J₂))`. -/
noncomputable def extC2LayerEquiv (A : Type u) [AddCommGroup A] [Module K A] [Module.Finite K A]
    (a : ℕ) : homogeneousSubmodule K 3 A a ≃ₗ[K]
      BottomLayer (exteriorPower.map a (1 + (JordanBlock.shift K 2).lTensor A) - 1) (a % 2) :=
  ((extC2System K).bottomLayerEquiv (A := A) a a (extC2_bij A a) (extC2_pure A a)).trans
    (BottomLayer.equiv (LinearEquiv.refl K _) (by rw [extC2_shift_eq (K := K) A a]; rfl) (a % 2))

/-- Vanishing of the complementary `BottomLayer (1 - a % 2)` of `⋀^a(A ⊗ J₂)` in char `3`. -/
theorem subsingleton_extC2_otherLayer (A : Type u) [AddCommGroup A] [Module K A]
    [Module.Finite K A] (a : ℕ) : Subsingleton (BottomLayer
      (exteriorPower.map a (1 + (JordanBlock.shift K 2).lTensor A) - 1) (1 - a % 2)) :=
  extC2_shift_eq (K := K) A a ▸
    (extC2System K).subsingleton_otherLayer (A := A) a a (extC2_bij A a) (extC2_pure A a)

/-- Naturality of `extC2LayerEquiv` for an arbitrary linear map `f : A →ₗ[K] B`. -/
theorem extC2LayerEquiv_natural {A B : Type u} [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B] (f : A →ₗ[K] B) (a : ℕ) :
    BottomLayer.map (comm_exteriorPower_lTensor_rTensor a f (JordanBlock.shift K 2)) (a % 2) ∘ₗ
        (extC2LayerEquiv A a).toLinearMap =
      (extC2LayerEquiv B a).toLinearMap ∘ₗ mapDeg K 3 f a := by
  let eR (V : Type u) [AddCommGroup V] [Module K V] :=
    BottomLayer.equiv (.refl K ↥(⋀[K]^a (V ⊗[K] (Fin 2 → K))))
      ((id_comp _).trans ((extC2_shift_eq (K := K) V a).trans (comp_id _).symm)) (a % 2)
  have hcomm (z : BottomLayer (ver3ShiftDeg (exteriorSignedPrimGenAlg K) 2 A a) (a % 2)) :
      BottomLayer.map (comm_exteriorPower_lTensor_rTensor a f (JordanBlock.shift K 2)) (a % 2)
        (eR A z) = eR B (BottomLayer.map
          (ver3ShiftDeg_intertwine (exteriorSignedPrimGenAlg K) 2 f a) (a % 2) z) :=
    Quotient.inductionOn z fun m => congrArg Submodule.Quotient.mk <| Subtype.ext
      (LinearMap.congr_fun (ExteriorAlgebra.mapDeg_eq_exteriorPower_map K _ a) m.1).symm
  exact LinearMap.ext fun x => (hcomm _).trans (congrArg _ (LinearMap.congr_fun
    ((extC2System K).bottomLayerEquiv_natural (A := A) (B := B) f a a
      (extC2_bij A a) (extC2_pure A a) (extC2_bij B a) (extC2_pure B a)) x))

/-- Exact char-`3` `c = 2` exterior layer-parity criterion for arbitrary `[Module.Finite K A]`
and arbitrary `g : Module.End K A` (no nilpotency hypothesis required). -/
theorem hasLayerParity_exterior_tensor_two_char3_iff {A : Type u} [AddCommGroup A] [Module K A]
    [Module.Finite K A] (g : Module.End K A) (a ε : ℕ) :
    HasLayerParity 3 (exteriorPower.map a (1 + (JordanBlock.shift K 2).lTensor A) - 1)
        (exteriorPower.map a (g.rTensor (Fin 2 → K))) ε ↔
      HasParity 3 (mapDeg K 3 g a - 1) (ε + a % 2) := by
  have h := (extC2System K).hasLayerParity_iff g a a ε (extC2_bij A a) (extC2_pure A a)
  rwa [extC2_shift_eq (K := K) A a,
    show (exteriorSignedPrimGenAlg K).toGradedExpAlg.map a (g.rTensor (Fin 2 → K)) = _ from
      ExteriorAlgebra.mapDeg_eq_exteriorPower_map K _ a] at h

end ExteriorC2

end Core
