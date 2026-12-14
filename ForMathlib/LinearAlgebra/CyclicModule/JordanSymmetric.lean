/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.PrimePowerSymmetric
import ForMathlib.LinearAlgebra.End.JordanBlockSplit
import ForMathlib.LinearAlgebra.KoszulComplex.SymmetricExterior

/-!
# Frobenius-Twist Split Exactness and Prime-Power Jordan-Block Symmetric Infrastructure

General `ForMathlib` infrastructure bridging `CartierSplitting.frobTwist`, `JordanBlock`,
`KoszulComplex`, and `PrimePowerSymmetric` over an arbitrary `[CommRing R]`:
* `TruncatedSymmetricAlgebra.frobTwistEquiv`, `frobTwistKerEquivOfSplit`,
  `frobTwistMap_one_add_sub_one`, `frobTwistBasisEquiv`, and `frobTwistBasisEquiv_intertwine`
  over an arbitrary `[CommRing R]` under `(hn : n ≠ 0)` and vanishing middle binomials.
* `JordanBlock.unip_pow_prime_pow_eq_one`, `JordanBlock.exteriorPower_unip_pow_prime_pow_eq_one`,
  `JordanBlock.frobTwistZModEquivFin`, and `JordanBlock.isFreeNilpotent_koszulEnd`.
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace TruncatedSymmetricAlgebra

variable (R : Type*) [CommRing R]

section FrobTwistEquivSection

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Linear equivalence on `frobTwist` induced by `e : M ≃ₗ[R] N`. -/
noncomputable def frobTwistEquiv (n : ℕ) (e : M ≃ₗ[R] N) :
    frobTwist R M n ≃ₗ[R] frobTwist R N n :=
  LinearEquiv.ofLinearMap (frobTwistMap R n e.toLinearMap) (frobTwistMap R n e.symm.toLinearMap)
    (by rw [← frobTwistMap_comp, e.comp_symm, frobTwistMap_id])
    (by rw [← frobTwistMap_comp, e.symm_comp, frobTwistMap_id])

@[simp] theorem frobTwistEquiv_toLinearMap (n : ℕ) (e : M ≃ₗ[R] N) :
    (frobTwistEquiv R n e).toLinearMap = frobTwistMap R n e.toLinearMap := rfl

end FrobTwistEquivSection

section FrobTwistBinomial

variable {n : ℕ} (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- Functorial additivity of `frobTwistMap` transfers `1 + D - 1 = D`. -/
theorem frobTwistMap_one_add_sub_one {M : Type*} [AddCommGroup M] [Module R M]
    (D : Module.End R M) :
    frobTwistMap R n (1 + D) - 1 = frobTwistMap R n D := by
  rw [frobTwistMap_add R hn hchoose, show frobTwistMap R n (1 : Module.End R M) = 1 from
    frobTwistMap_id R n, add_sub_cancel_left]

/-- Basis identification `M ≃ₗ[R] frobTwist R M n` sending `b i ↦ (ι (b i))^n`. -/
noncomputable def frobTwistBasisEquiv {M I : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis I R M) :
    M ≃ₗ[R] frobTwist R M n :=
  b.equiv (powBasis R hn hchoose b) (Equiv.refl I)

@[simp] theorem frobTwistBasisEquiv_apply_basis {M I : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis I R M) (i : I) :
    frobTwistBasisEquiv R hn hchoose b (b i) = frobTwistPow R M n (b i) := by
  simp [frobTwistBasisEquiv]

/-- Any linear map `f : M →ₗ[R] N` whose matrix entries in bases `b₁, b₂` satisfy `a ^ n = a`
is intertwined with `frobTwistMap R n f` by `frobTwistBasisEquiv`. -/
theorem frobTwistBasisEquiv_intertwine {M N I J : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (b₁ : Module.Basis I R M) (b₂ : Module.Basis J R N)
    {f : M →ₗ[R] N} (hf : ∀ i j, (b₂.repr (f (b₁ i)) j) ^ n = b₂.repr (f (b₁ i)) j) :
    (frobTwistBasisEquiv R hn hchoose b₂).toLinearMap ∘ₗ f =
      frobTwistMap R n f ∘ₗ (frobTwistBasisEquiv R hn hchoose b₁).toLinearMap := by
  refine b₁.ext fun i => ?_
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, frobTwistBasisEquiv_apply_basis,
    frobTwistMap_pow, frobTwistPow_eq_sum R hn hchoose b₂ (f (b₁ i))]
  conv_lhs =>
    rw [← b₂.linearCombination_repr (f (b₁ i)), Finsupp.linearCombination_apply, Finsupp.sum,
      _root_.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.map_smul, frobTwistBasisEquiv_apply_basis, hf i j]

/-- Any product of Jordan shift blocks has `{0, 1}` matrix entries in the standard product basis,
so `frobTwistBasisEquiv` conjugates `piMap (shift)` to `frobTwistMap (piMap (shift))`. -/
theorem frobTwistBasisEquiv_intertwine_piShift {m : ℕ} (d : Fin m → ℕ) :
    let b := Pi.basis fun i : Fin m => Pi.basisFun R (Fin (d i))
    let S : Module.End R (∀ i : Fin m, Fin (d i) → R) :=
      LinearMap.piMap fun i => JordanBlock.shift R (d i)
    (frobTwistBasisEquiv R hn hchoose b).toLinearMap ∘ₗ S =
      frobTwistMap R n S ∘ₗ (frobTwistBasisEquiv R hn hchoose b).toLinearMap :=
  frobTwistBasisEquiv_intertwine R hn hchoose _ _ fun ⟨i, j⟩ ⟨i', j'⟩ => by
    simp only [Pi.basis_apply, Pi.basis_repr, Pi.basisFun_apply, Pi.basisFun_repr,
      LinearMap.coe_piMap, Pi.map_apply]
    rcases eq_or_ne i' i with rfl | hi
    · rw [Pi.single_eq_same, JordanBlock.shift_single]
      split_ifs
      · simp only [Pi.single_apply]
        split_ifs <;> simp [zero_pow hn]
      · simp [zero_pow hn]
    · simp [Pi.single_eq_of_ne hi, zero_pow hn]

/-- Any single Jordan shift block has `{0, 1}` matrix entries in the standard basis, so
`frobTwistBasisEquiv` conjugates `JordanBlock.shift R d` to `frobTwistMap R n (shift R d)`. -/
theorem frobTwistBasisEquiv_intertwine_shift (d : ℕ) :
    (frobTwistBasisEquiv R hn hchoose (Pi.basisFun R (Fin d))).toLinearMap ∘ₗ
        JordanBlock.shift R d =
      frobTwistMap R n (JordanBlock.shift R d) ∘ₗ
        (frobTwistBasisEquiv R hn hchoose (Pi.basisFun R (Fin d))).toLinearMap :=
  frobTwistBasisEquiv_intertwine R hn hchoose (Pi.basisFun R (Fin d)) (Pi.basisFun R (Fin d))
    fun i j => by
      simp only [Pi.basisFun_repr, Pi.basisFun_apply, JordanBlock.shift_single]
      split_ifs
      · simp only [Pi.single_apply]
        split_ifs <;> simp [zero_pow hn]
      · simp [zero_pow hn]

section FrobTwistSplit

variable {K V W : Type*}
  [AddCommGroup K] [Module R K] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (E : KoszulComplex.SplitShortExact R K V W)

/-- Under `n ≠ 0` and vanishing middle binomials, the additive functor `frobTwistMap R n` preserves
any right-split short exact sequence `E : SplitShortExact R K V W`, identifying
`frobTwist R K n ≃ₗ[R] ker (frobTwistMap R n E.π)`. -/
noncomputable def frobTwistKerEquivOfSplit :
    frobTwist R K n ≃ₗ[R] ↥(LinearMap.ker (frobTwistMap R n E.π)) :=
  let retract : V →ₗ[R] K := LinearMap.fst R K W ∘ₗ E.equiv.toLinearMap
  have hri : retract ∘ₗ E.i = LinearMap.id := LinearMap.ext fun k => by
    simp [retract, KoszulComplex.SplitShortExact.equiv]
  have hsplit : E.i ∘ₗ retract + E.s ∘ₗ E.π = LinearMap.id := LinearMap.ext fun v => by
    simpa only [LinearMap.add_apply, comp_apply, id_apply, retract, LinearEquiv.coe_toLinearMap,
      LinearMap.fst_apply, KoszulComplex.SplitShortExact.equiv,
      LinearEquiv.ofSplitExact_symm_apply, LinearEquiv.ofSplitExact_apply_snd] using
      E.equiv.symm_apply_apply v
  LinearEquiv.ofLinearMap
    ((frobTwistMap R n E.i).codRestrict _ fun z => LinearMap.mem_ker.mpr <| by
      rw [← comp_apply, ← frobTwistMap_comp, E.π_comp_i, frobTwistMap_zero R hn,
        LinearMap.zero_apply])
    (frobTwistMap R n retract ∘ₗ (LinearMap.ker (frobTwistMap R n E.π)).subtype)
    (LinearMap.ext fun z => Subtype.ext <| by
      have hid := LinearMap.congr_fun
        (by rw [← frobTwistMap_id R (M := V) n, ← hsplit, frobTwistMap_add R hn hchoose,
          frobTwistMap_comp R n E.i retract, frobTwistMap_comp R n E.s E.π] :
          frobTwistMap R n E.i ∘ₗ frobTwistMap R n retract +
            frobTwistMap R n E.s ∘ₗ frobTwistMap R n E.π = LinearMap.id) z.1
      simp only [LinearMap.add_apply, comp_apply, LinearMap.mem_ker.mp z.2, id_apply] at hid
      rw [LinearMap.map_zero, add_zero] at hid
      exact hid)
    (LinearMap.ext fun z => by
      simp only [comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype, id_apply]
      rw [← comp_apply, ← frobTwistMap_comp, hri, frobTwistMap_id, id_apply])

@[simp] theorem coe_frobTwistKerEquivOfSplit_apply (z : frobTwist R K n) :
    (frobTwistKerEquivOfSplit R hn hchoose E z).1 = frobTwistMap R n E.i z := rfl

end FrobTwistSplit
end FrobTwistBinomial

end TruncatedSymmetricAlgebra

namespace JordanBlock

section PrimePowJordan

variable {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

/-- `JordanBlock.unip R w ^ (p ^ N) = 1` whenever `w ≤ p ^ N` and `(p : R) = 0`. -/
theorem unip_pow_prime_pow_eq_one {N w : ℕ} (hw : w ≤ p ^ N) :
    unip R w ^ (p ^ N) = 1 := by
  have h1 := unip_pow_sub_one_of_choose_eq_zero R (d := w) (Nat.one_le_pow N p hp.pos)
    (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 N)
  have h0 : shift R w ^ (p ^ N) = 0 := by
    rw [show p ^ N = w + (p ^ N - w) by omega, pow_add, shift_pow_self, zero_mul]
  exact sub_eq_zero.mp (h1.trans h0)

/-- `exteriorPower.map r (JordanBlock.unip R w) ^ (p ^ N) = 1` for `w ≤ p ^ N`. -/
theorem exteriorPower_unip_pow_prime_pow_eq_one {N w : ℕ} (hw : w ≤ p ^ N) (r : ℕ) :
    exteriorPower.map r (unip R w) ^ (p ^ N) = 1 := by
  have hpow : ∀ m, exteriorPower.map r (unip R w) ^ m = exteriorPower.map r (unip R w ^ m) :=
    fun m => by
      induction m with
      | zero => simp [Module.End.one_eq_id, exteriorPower.map_id]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← exteriorPower.map_comp]
  rw [hpow, unip_pow_prime_pow_eq_one hp hp0 hw, Module.End.one_eq_id, exteriorPower.map_id]
  rfl

/-- Canonical `(Fin (p ^ k) → R) ≃ₗ[R] (ZMod (p ^ k) → R)` under `p.Prime` and `(p : R) = 0`. -/
noncomputable abbrev primePowRegEquiv (k : ℕ) : (Fin (p ^ k) → R) ≃ₗ[R] (ZMod (p ^ k) → R) :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  regularShiftEquivJordanBlock R (p ^ k) (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 k)

/-- Pure `p`-th power basis of `frobTwist R (ZMod (p ^ k) → R) p`. -/
noncomputable abbrev zmodPowBasis (k : ℕ) :
    Module.Basis (ZMod (p ^ k)) R
      (TruncatedSymmetricAlgebra.frobTwist R (ZMod (p ^ k) → R) p) :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  TruncatedSymmetricAlgebra.powBasis R hp.ne_zero
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0) (Pi.basisFun R (ZMod (p ^ k)))

/-- Functorial identification `frobTwist (ZMod (p ^ k) → R) ≃ₗ[R] (Fin (p ^ k) → R)` intertwining
`frobTwistMap (regularShift (p ^ k)) - 1` with `JordanBlock.shift R (p ^ k)`. -/
noncomputable def frobTwistZModEquivFin (k : ℕ) :
    TruncatedSymmetricAlgebra.frobTwist R (ZMod (p ^ k) → R) p ≃ₗ[R] (Fin (p ^ k) → R) :=
  (TruncatedSymmetricAlgebra.frobTwistEquiv R p (primePowRegEquiv hp hp0 k).symm).trans
    (TruncatedSymmetricAlgebra.frobTwistBasisEquiv R hp.ne_zero
      (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0) (Pi.basisFun R (Fin (p ^ k)))).symm

theorem frobTwistZModEquivFin_intertwine (k : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (frobTwistZModEquivFin hp hp0 k).toLinearMap ∘ₗ
        (TruncatedSymmetricAlgebra.frobTwistMap R p (regularShift R (p ^ k)) - 1) =
      shift R (p ^ k) ∘ₗ (frobTwistZModEquivFin hp hp0 k).toLinearMap := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hch : ∀ m, 0 < m → m < p → (p.choose m : R) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0
  have h1 : TruncatedSymmetricAlgebra.frobTwistMap R p
          (primePowRegEquiv hp hp0 k).symm.toLinearMap ∘ₗ
        (TruncatedSymmetricAlgebra.frobTwistMap R p (regularShift R (p ^ k)) - 1) =
      TruncatedSymmetricAlgebra.frobTwistMap R p (shift R (p ^ k)) ∘ₗ
        TruncatedSymmetricAlgebra.frobTwistMap R p
          (primePowRegEquiv hp hp0 k).symm.toLinearMap := by
    rw [← TruncatedSymmetricAlgebra.frobTwistMap_one_add_sub_one R hp.ne_zero hch (shift R (p ^ k)),
      show (1 + shift R (p ^ k) : Module.End R _) = unip R (p ^ k) by ext v i; simp [unip],
      comp_sub, sub_comp, Module.End.one_eq_id, comp_id, Module.End.one_eq_id, id_comp,
      ← TruncatedSymmetricAlgebra.frobTwistMap_comp, ← TruncatedSymmetricAlgebra.frobTwistMap_comp,
      symm_comp_eq_comp_symm (regularShiftEquivJordanBlock_intertwine_unip R (p ^ k) _)]
  have h2 := symm_comp_eq_comp_symm
    (TruncatedSymmetricAlgebra.frobTwistBasisEquiv_intertwine_shift R hp.ne_zero hch (p ^ k))
  exact trans_intertwine
    (by simpa only [TruncatedSymmetricAlgebra.frobTwistEquiv_toLinearMap] using h1) h2

/-- Ring-level Mackey freeness of every non-`p`-divisible Koszul term `⋀^r J_{q-w} ⊗ S^a J_q`. -/
theorem isFreeNilpotent_koszulEnd {N w a : ℕ} (hN : 1 ≤ N) (r : ℕ) (ha : ¬ p ∣ a) :
    IsFreeNilpotent
      (KoszulComplex.koszulEnd R (unip R (p ^ N - w)) (unip R (p ^ N)) r a - 1) (p ^ N) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let e := TensorProduct.congr (LinearEquiv.refl R (⋀[R]^r (Fin (p ^ N - w) → R)))
    (SymmetricAlgebra.mapDegEquiv R (primePowRegEquiv hp hp0 N) a)
  have hint : e.toLinearMap ∘ₗ
        (KoszulComplex.koszulEnd R (unip R (p ^ N - w)) (unip R (p ^ N)) r a - 1) =
      (TensorProduct.map (exteriorPower.map r (unip R (p ^ N - w)))
        (SymmetricAlgebra.mapDeg R (regularShift R (p ^ N)) a) - 1) ∘ₗ e.toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [comp_apply, LinearMap.sub_apply, Module.End.one_eq_id, id_apply, map_sub,
      LinearEquiv.coe_toLinearMap, e, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      KoszulComplex.koszulEnd, TensorProduct.map_tmul]
    congr 1
    refine congrArg (exteriorPower.map r (unip R (p ^ N - w)) x ⊗ₜ[R] ·) ?_
    simp only [← LinearEquiv.coe_toLinearMap, SymmetricAlgebra.mapDegEquiv_toLinearMap,
      ← comp_apply, ← SymmetricAlgebra.mapDeg_comp, regularShiftEquivJordanBlock_intertwine_unip]
  exact (isFreeNilpotent_iff_of_equiv e hint).mpr <|
    isFreeNilpotent_tensorMap_symmetricAlgebra_regularShift hp hp0 hN ha
      (exteriorPower_unip_pow_prime_pow_eq_one hp hp0 (Nat.sub_le (p ^ N) w) r)

/-- Equivariant Frobenius projection `Φ_w : S^p(J_w) →ₗ[R] frobTwist (ZMod q' → R)` (`q' ≤ w`). -/
noncomputable def symDegPProj {N w : ℕ} (_hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin w → R) p) →ₗ[R]
      TruncatedSymmetricAlgebra.frobTwist R (ZMod (p ^ (N - 1)) → R) p :=
  zmodPurePowProj R hp hp0 (N - 1) ((primePowRegEquiv hp hp0 (N - 1)).toLinearMap ∘ₗ proj R hw₁)

theorem symDegPProj_intertwine {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    symDegPProj hp hp0 hN hw₁ ∘ₗ SymmetricAlgebra.mapDeg R (unip R w) p =
      TruncatedSymmetricAlgebra.frobTwistMap R p (regularShift R (p ^ (N - 1))) ∘ₗ
        symDegPProj hp hp0 hN hw₁ :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  zmodPurePowProj_intertwine R hp hp0 (N - 1) <| by
    intro _
    have hq : proj R hw₁ ∘ₗ unip R w = unip R (p ^ (N - 1)) ∘ₗ proj R hw₁ :=
      (unipShortExact R hw₁).intertwine_q
    rw [comp_assoc, hq, ← comp_assoc, regularShiftEquivJordanBlock_intertwine_unip, comp_assoc]

theorem symDegPProj_comp_proj {N w₁ w₂ : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w₁)
    (hw₁₂ : w₁ ≤ w₂) :
    symDegPProj hp hp0 hN hw₁ ∘ₗ SymmetricAlgebra.mapDeg R (proj R hw₁₂) p =
      symDegPProj hp hp0 hN (hw₁.trans hw₁₂) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  dsimp only [symDegPProj, zmodPurePowProj]
  rw [comp_assoc, ← SymmetricAlgebra.mapDeg_comp, comp_assoc, proj_comp]

theorem primePowRegEquiv_comp_proj {N : ℕ} :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (primePowRegEquiv hp hp0 (N - 1)).toLinearMap ∘ₗ
        proj R (pow_le_pow_right₀ hp.pos (Nat.sub_le N 1)) =
      funPushforward R (ZMod.castHom (pow_dvd_pow p (Nat.sub_le N 1)) (ZMod (p ^ (N - 1)))) ∘ₗ
        (primePowRegEquiv hp hp0 N).toLinearMap := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hle : p ^ (N - 1) ≤ p ^ N := pow_le_pow_right₀ hp.pos (Nat.sub_le N 1)
  have hcast := regularShiftEquivJordanBlock_comp_of_intertwine
    (pow_dvd_pow p (Nat.sub_le N 1))
    (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 N)
    (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 (N - 1))
    (proj R hle) (unipShortExact R hle).intertwine_q (proj_single_zero R hle (pow_pos hp.pos _))
  rw [← hcast, comp_assoc, comp_assoc, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
    LinearEquiv.refl_toLinearMap, comp_id]

theorem symDegPProj_self {N : ℕ} (hN : 1 ≤ N) :
    symDegPProj hp hp0 hN (pow_le_pow_right₀ hp.pos (Nat.sub_le N 1)) =
      zmodCastDegPProj R (N := N) hp hp0 ∘ₗ
        SymmetricAlgebra.mapDeg R (primePowRegEquiv hp hp0 N).toLinearMap p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  dsimp only [symDegPProj, zmodCastDegPProj, zmodPurePowProj]
  rw [comp_assoc, ← SymmetricAlgebra.mapDeg_comp, ← primePowRegEquiv_comp_proj hp hp0]

theorem symDegPProj_comp_frobTwist_subtype {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    symDegPProj hp hp0 hN hw₁ ∘ₗ (TruncatedSymmetricAlgebra.frobTwist R (Fin w → R) p).subtype =
      TruncatedSymmetricAlgebra.frobTwistMap R p
        ((primePowRegEquiv hp hp0 (N - 1)).toLinearMap ∘ₗ proj R hw₁) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f := (primePowRegEquiv hp hp0 (N - 1)).toLinearMap ∘ₗ proj R hw₁
  refine TruncatedSymmetricAlgebra.frobTwist_linearMap_ext R fun v => ?_
  dsimp only [symDegPProj, zmodPurePowProj, comp_apply, Submodule.coe_subtype]
  have hval : SymmetricAlgebra.mapDeg R f p
      (TruncatedSymmetricAlgebra.frobTwistPow R (Fin w → R) p v).1 =
      (TruncatedSymmetricAlgebra.frobTwistPow R (ZMod (p ^ (N - 1)) → R) p (f v)).1 :=
    congrArg Subtype.val (TruncatedSymmetricAlgebra.frobTwistMap_pow R p f v)
  rw [hval, TruncatedSymmetricAlgebra.frobTwistMap_pow]
  exact LinearMap.congr_fun (purePowProj_comp_subtype hp.ne_zero
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0)
    (Pi.basisFun R (ZMod (p ^ (N - 1)))))
    (TruncatedSymmetricAlgebra.frobTwistPow R (ZMod (p ^ (N - 1)) → R) p (f v))

/-- Equivariant section `frobTwist (ZMod q' → R) →ₗ[R] S^p(J_w)` of `symDegPProj` (`q' ≤ w ≤ q`). -/
noncomputable def symDegPSection {N w : ℕ} (hN : 1 ≤ N) (hw₂ : w ≤ p ^ N) :
    TruncatedSymmetricAlgebra.frobTwist R (ZMod (p ^ (N - 1)) → R) p →ₗ[R]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin w → R) p) :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  SymmetricAlgebra.mapDeg R (proj R hw₂ ∘ₗ (primePowRegEquiv hp hp0 N).symm.toLinearMap) p ∘ₗ
    (cosetSubmodule R hp hN).subtype ∘ₗ (cosetSubmoduleEquiv R hp hN).toLinearMap ∘ₗ
    ((zmodPowBasis hp hp0 (N - 1)).equiv
      (Pi.basisFun R (ZMod (p ^ (N - 1)))) (Equiv.refl _)).toLinearMap

theorem symDegPProj_comp_section {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w)
    (hw₂ : w ≤ p ^ N) :
    symDegPProj hp hp0 hN hw₁ ∘ₗ symDegPSection hp hp0 hN hw₂ = LinearMap.id := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfac : symDegPProj hp hp0 hN hw₁ ∘ₗ
        SymmetricAlgebra.mapDeg R (proj R hw₂ ∘ₗ (primePowRegEquiv hp hp0 N).symm.toLinearMap) p =
      zmodCastDegPProj R (N := N) hp hp0 := by
    rw [SymmetricAlgebra.mapDeg_comp, ← comp_assoc, symDegPProj_comp_proj, symDegPProj_self,
      comp_assoc, ← SymmetricAlgebra.mapDeg_comp, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, SymmetricAlgebra.mapDeg_id,
      comp_id]
  refine (zmodPowBasis hp hp0 (N - 1)).ext fun a => ?_
  dsimp only [symDegPSection]
  rw [← comp_assoc, ← comp_assoc, ← comp_assoc, hfac]
  simp only [comp_apply, id_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
    Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply]
  rw [TruncatedSymmetricAlgebra.powBasis_apply, Pi.basisFun_apply]
  exact purePowProj_mapDeg_zmodCast_cosetSubmoduleEquiv R hp hN hp0 a

theorem symDegPSection_intertwine {N w : ℕ} (hN : 1 ≤ N) (hw₂ : w ≤ p ^ N) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    symDegPSection hp hp0 hN hw₂ ∘ₗ
        TruncatedSymmetricAlgebra.frobTwistMap R p (regularShift R (p ^ (N - 1))) =
      SymmetricAlgebra.mapDeg R (unip R w) p ∘ₗ symDegPSection hp hp0 hN hw₂ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hmap : SymmetricAlgebra.mapDeg R
          (proj R hw₂ ∘ₗ (primePowRegEquiv hp hp0 N).symm.toLinearMap) p ∘ₗ
        SymmetricAlgebra.mapDeg R (regularShift R (p ^ N)) p =
      SymmetricAlgebra.mapDeg R (unip R w) p ∘ₗ
        SymmetricAlgebra.mapDeg R
          (proj R hw₂ ∘ₗ (primePowRegEquiv hp hp0 N).symm.toLinearMap) p := by
    rw [← SymmetricAlgebra.mapDeg_comp, ← SymmetricAlgebra.mapDeg_comp]
    congr 1
    have hq : proj R hw₂ ∘ₗ unip R (p ^ N) = unip R w ∘ₗ proj R hw₂ :=
      (unipShortExact R hw₂).intertwine_q
    rw [comp_assoc, symm_comp_eq_comp_symm (regularShiftEquivJordanBlock_intertwine_unip R _ _),
      ← comp_assoc, hq, comp_assoc]
  refine (zmodPowBasis hp hp0 (N - 1)).ext fun a => ?_
  have hf : TruncatedSymmetricAlgebra.frobTwistMap R p (regularShift R (p ^ (N - 1)))
      (zmodPowBasis hp hp0 (N - 1) a) = zmodPowBasis hp hp0 (N - 1) (a + 1) := by
    simp only [zmodPowBasis, TruncatedSymmetricAlgebra.powBasis_apply,
      TruncatedSymmetricAlgebra.frobTwistMap_pow, Pi.basisFun_apply, regularShift_single]
  simp only [comp_apply, hf, symDegPSection, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
    Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply]
  have hc := LinearMap.congr_fun (cosetSubmoduleEquiv_intertwine R hp hN) (Pi.single a 1)
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
    regularShift_single] at hc
  rw [hc, ← comp_apply (f := SymmetricAlgebra.mapDeg R _ p), hmap, comp_apply]

/-- On the coset summand `J_{p^(N-1)} ⊆ S^p(J_v)`, `S^p(proj_w)` factors as
`frobTwistBasisEquiv ∘ proj_w` for `N ≥ 1`, `w ≤ p ^ (N - 1)`, and `w ≤ v ≤ p ^ N`. -/
theorem mapDeg_proj_comp_symDegPSection {N v w : ℕ} (hN : 1 ≤ N)
    (hw : w ≤ p ^ (N - 1)) (hwv : w ≤ v) (hv : v ≤ p ^ N) :
    SymmetricAlgebra.mapDeg R (proj R hwv) p ∘ₗ symDegPSection hp hp0 hN hv ∘ₗ
        (frobTwistZModEquivFin hp hp0 (N - 1)).symm.toLinearMap =
      (TruncatedSymmetricAlgebra.frobTwist R (Fin w → R) p).subtype ∘ₗ
        (TruncatedSymmetricAlgebra.frobTwistBasisEquiv R hp.ne_zero
          (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0)
          (Pi.basisFun R (Fin w))).toLinearMap ∘ₗ proj R hw := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hch : ∀ m, 0 < m → m < p → (p.choose m : R) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0
  have hle : p ^ (N - 1) ≤ p ^ N := pow_le_pow_right₀ hp.pos (Nat.sub_le N 1)
  have hproj : proj R hwv ∘ₗ proj R hv ∘ₗ (primePowRegEquiv hp hp0 N).symm.toLinearMap =
      (proj R hw ∘ₗ (primePowRegEquiv hp hp0 (N - 1)).symm.toLinearMap) ∘ₗ
        funPushforward R (ZMod.castHom (pow_dvd_pow p (Nat.sub_le N 1)) (ZMod (p ^ (N - 1)))) := by
    rw [← comp_assoc, proj_comp, show hwv.trans hv = hw.trans hle from rfl, ← proj_comp R hw hle,
      comp_assoc, comp_assoc]
    exact congrArg (proj R hw ∘ₗ ·) <| LinearMap.ext fun x =>
      (primePowRegEquiv hp hp0 (N - 1)).injective (by
        simpa [comp_apply] using
          LinearMap.congr_fun (primePowRegEquiv_comp_proj hp hp0)
            ((primePowRegEquiv hp hp0 N).symm x))
  have hsec : SymmetricAlgebra.mapDeg R (proj R hwv) p ∘ₗ symDegPSection hp hp0 hN hv =
      (TruncatedSymmetricAlgebra.frobTwist R (Fin w → R) p).subtype ∘ₗ
        TruncatedSymmetricAlgebra.frobTwistMap R p
          (proj R hw ∘ₗ (primePowRegEquiv hp hp0 (N - 1)).symm.toLinearMap) :=
    (zmodPowBasis hp hp0 (N - 1)).ext fun a => by
      dsimp only [symDegPSection]
      rw [← comp_assoc, ← comp_assoc, ← comp_assoc, ← SymmetricAlgebra.mapDeg_comp, hproj,
        SymmetricAlgebra.mapDeg_comp]
      simp only [comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype, Basis.equiv_apply,
        Equiv.refl_apply, Pi.basisFun_apply]
      rw [cosetSubmoduleEquiv_single, SymmetricAlgebra.mapDeg_funPushforward]
      refine congrArg (SymmetricAlgebra.mapDeg R _ p) (Subtype.ext ?_)
      rw [SymmetricAlgebra.coe_monomialBasis]
      dsimp only
      rw [mapDomain_castHom_cosetMonomial,
        Finsupp.prod_single_index (h := fun i e => (SymmetricAlgebra.ι R _ (Pi.basisFun R _ i)) ^ e)
          (pow_zero _), zmodPowBasis, TruncatedSymmetricAlgebra.powBasis_apply]
      rfl
  rw [← comp_assoc, hsec, comp_assoc,
    TruncatedSymmetricAlgebra.frobTwistBasisEquiv_intertwine R hp.ne_zero hch
      (Pi.basisFun R (Fin (p ^ (N - 1)))) (Pi.basisFun R (Fin w)) (f := proj R hw) fun j i => by
        simp only [Pi.basisFun_repr, Pi.basisFun_apply, proj_apply, Pi.single_apply]
        split_ifs <;> simp [zero_pow hp.ne_zero], ← comp_assoc, comp_assoc]
  refine congrArg ((TruncatedSymmetricAlgebra.frobTwist R (Fin w → R) p).subtype ∘ₗ ·) <|
    LinearMap.ext fun x => ?_
  rw [comp_apply, LinearEquiv.coe_toLinearMap, frobTwistZModEquivFin, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm]
  have hcancel : TruncatedSymmetricAlgebra.frobTwistMap R p
        (proj R hw ∘ₗ (primePowRegEquiv hp hp0 (N - 1)).symm.toLinearMap) ∘ₗ
      TruncatedSymmetricAlgebra.frobTwistMap R p (primePowRegEquiv hp hp0 (N - 1)).toLinearMap =
      TruncatedSymmetricAlgebra.frobTwistMap R p (proj R hw) := by
    rw [← TruncatedSymmetricAlgebra.frobTwistMap_comp, comp_assoc, LinearEquiv.symm_comp, comp_id]
  exact LinearMap.congr_fun hcancel _

/-- On `frobTwist R (Fin w → R) p`, vanishing under `symDegPProj` is equivalent to vanishing under
`frobTwistMap R p (JordanBlock.proj R hw₁)`. -/
theorem mem_ker_symDegPProj_iff_of_mem_frobTwist {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w)
    (z : TruncatedSymmetricAlgebra.frobTwist R (Fin w → R) p) :
    z.1 ∈ LinearMap.ker (symDegPProj hp hp0 hN hw₁) ↔
      TruncatedSymmetricAlgebra.frobTwistMap R p (proj R hw₁) z = 0 := by
  have hsub := LinearMap.congr_fun (symDegPProj_comp_frobTwist_subtype hp hp0 hN hw₁) z
  simp only [LinearMap.mem_ker, comp_apply, Submodule.coe_subtype] at hsub ⊢
  rw [hsub, TruncatedSymmetricAlgebra.frobTwistMap_comp, comp_apply]
  exact ⟨fun h => (TruncatedSymmetricAlgebra.frobTwistEquiv R p
      (primePowRegEquiv hp hp0 (N - 1))).injective (by
        rw [map_zero, ← LinearEquiv.coe_toLinearMap,
          TruncatedSymmetricAlgebra.frobTwistEquiv_toLinearMap]
        exact h),
    fun h => by rw [h, map_zero]⟩

/-- At `w = p ^ N`, the degree-`p` kernel `ker (symDegPProj)` is `p ^ N`-free. -/
theorem isFreeNilpotent_ker_symDegPProj_self {N : ℕ} (hN : 1 ≤ N) :
    IsFreeNilpotent ((SymmetricAlgebra.mapDeg R (unip R (p ^ N)) p - 1).restrict
      (p := LinearMap.ker (symDegPProj hp hp0 hN (pow_le_pow_right₀ hp.pos (Nat.sub_le N 1))))
      fun x hx => LinearMap.mem_ker.mpr <| by
        have : NeZero p := ⟨hp.ne_zero⟩
        have h1 := LinearMap.congr_fun
          (symDegPProj_intertwine hp hp0 hN (pow_le_pow_right₀ hp.pos (Nat.sub_le N 1))) x
        simp only [LinearMap.sub_apply, map_sub, Module.End.one_eq_id, id_apply, comp_apply,
          LinearMap.mem_ker.mp hx, map_zero, sub_zero] at h1 ⊢
        exact h1) (p ^ N) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hle : p ^ (N - 1) ≤ p ^ N := pow_le_pow_right₀ hp.pos (Nat.sub_le N 1)
  let eSym := SymmetricAlgebra.mapDegEquiv R (primePowRegEquiv hp hp0 N) p
  let eQ : ↥(LinearMap.ker (symDegPProj hp hp0 hN hle)) ≃ₗ[R]
      ↥(LinearMap.ker (zmodCastDegPProj R (N := N) hp hp0)) :=
    { toFun := fun x => ⟨eSym x.1, LinearMap.mem_ker.mpr <| by
        simpa [eSym, symDegPProj_self hp hp0 hN, ← SymmetricAlgebra.mapDegEquiv_toLinearMap] using
          LinearMap.mem_ker.mp x.2⟩
      invFun := fun x => ⟨eSym.symm x.1, LinearMap.mem_ker.mpr <| by
        have h1 := LinearMap.congr_fun (symDegPProj_self hp hp0 hN) (eSym.symm x.1)
        rw [comp_apply, ← SymmetricAlgebra.mapDegEquiv_toLinearMap,
          LinearEquiv.coe_toLinearMap, eSym.apply_symm_apply] at h1
        exact h1.trans (LinearMap.mem_ker.mp x.2)⟩
      map_add' := fun _ _ => Subtype.ext (map_add eSym _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul eSym _ _)
      left_inv := fun _ => Subtype.ext (eSym.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (eSym.apply_symm_apply _) }
  exact (isFreeNilpotent_iff_of_equiv eQ (LinearMap.ext fun x => Subtype.ext <| by
    simp only [comp_apply, eQ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.restrict_apply,
      regularShiftSymDegPSubOne, LinearMap.sub_apply, Module.End.one_eq_id, id_apply, map_sub,
      eSym]
    congr 1
    simp only [← LinearEquiv.coe_toLinearMap, SymmetricAlgebra.mapDegEquiv_toLinearMap,
      ← comp_apply, ← SymmetricAlgebra.mapDeg_comp,
      regularShiftEquivJordanBlock_intertwine_unip])).mpr
    (isFreeNilpotent_ker_purePowProj_zmodCast R hp hN hp0)

end PrimePowJordan

end JordanBlock
