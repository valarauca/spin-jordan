/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.TensorInd
import ForMathlib.LinearAlgebra.Derivation.CartierSplitting

/-!
# Prime-Power `tenOp (p ^ r) 1` Frobenius-Twist Identification

Over an arbitrary `[CommRing R]` with `hp : p.Prime`, `hp0 : (p : R) = 0`, arbitrary `r : ℕ`,
and arbitrary `[Module.Free R W] [Module.Finite R W]` (independent universes):
* `Module.End.tenOpDiagClass` and its additivity `tenOpDiagClass_add` (via the prime-power
  cyclic orbit-sum vanishing lemma `sum_nonconst_tenPerm_mem_range_tenOp_one`).
* `Module.End.tenOp_one_subsingleton_bottomLayer`: vanishing of
  `BottomLayer (tenOp (p ^ r) 1 - 1) j` for `1 ≤ j` and `¬ p ∣ (j + 1)`.
* `Module.End.tenOp_one_bottomLayerEquiv_frobTwist`, `_symm_pow`, and `_natural` (for arbitrary
  `T : W₁ →ₗ[R] W₂`).
-/

open LinearMap
open scoped TensorProduct

namespace Module.End

section OrbitSumAndDiag

universe u v w

variable {R : Type u} [CommRing R]

/-- If `(d : R) = 0`, then `∑ m ∈ Finset.range d, (T ^ m) u ∈ range (T - 1)` for every
endomorphism `T` and vector `u`. -/
theorem geomSum_mem_range_sub_one {M : Type*} [AddCommGroup M] [Module R M]
    (T : Module.End R M) (u : M) {d : ℕ} (hd : (d : R) = 0) :
    ∑ m ∈ Finset.range d, (T ^ m) u ∈ range (T - 1) := by
  have hstep : ∀ m : ℕ, (T ^ m) u - u = (T - 1) (∑ i ∈ Finset.range m, (T ^ i) u) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, map_add, ← ih, pow_succ', Module.End.mul_apply,
        LinearMap.sub_apply, Module.End.one_apply]
      abel
  refine ⟨∑ m ∈ Finset.range d, ∑ i ∈ Finset.range m, (T ^ i) u, ?_⟩
  rw [map_sum]
  have hsum : ∑ m ∈ Finset.range d, (T - 1) (∑ i ∈ Finset.range m, (T ^ i) u) =
      (∑ m ∈ Finset.range d, (T ^ m) u) - (d : R) • u := by
    rw [Finset.sum_congr rfl fun m _ => (hstep m).symm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul]
  rw [hsum, hd, zero_smul, sub_zero]

/-- Canonical identification `(⨂[R] (_ : Fin n), R) ≃ₗ[R] R` sending `tprod R v ↦ ∏ i, v i`. -/
noncomputable def piTensorBaseRingEquiv (R : Type u) [CommRing R] (n : ℕ) :
    (⨂[R] (_ : Fin n), R) ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift (MultilinearMap.mkPiRing R (Fin n) (1 : R)))
    (LinearMap.toSpanSingleton R _ (PiTensorProduct.tprod R fun _ : Fin n => (1 : R)))
    (LinearMap.ext fun r => by
      simp [LinearMap.toSpanSingleton_apply, PiTensorProduct.lift.tprod])
    (PiTensorProduct.ext <| MultilinearMap.ext fun v => by
      simp only [LinearMap.compMultilinearMap_apply, comp_apply, LinearMap.id_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one,
        LinearMap.toSpanSingleton_apply]
      rw [← (PiTensorProduct.tprod R).map_smul_univ]
      exact congrArg (PiTensorProduct.tprod R) (funext fun i => mul_one (v i)))

@[simp]
theorem piTensorBaseRingEquiv_tprod (n : ℕ) (v : Fin n → R) :
    piTensorBaseRingEquiv R n (PiTensorProduct.tprod R v) = ∏ i, v i := by
  simp [piTensorBaseRingEquiv, PiTensorProduct.lift.tprod]

/-- `tenOp n 1` acts as the identity on `⨂[R] (_ : Fin n), R`. -/
theorem tenOp_one_baseRing (R : Type u) [CommRing R] (n : ℕ) :
    tenOp n (1 : Module.End R R) = 1 :=
  PiTensorProduct.ext <| MultilinearMap.ext fun v => (piTensorBaseRingEquiv R n).injective <| by
    simp only [LinearMap.compMultilinearMap_apply, tenOp_tprod, Module.End.one_apply,
      piTensorBaseRingEquiv_tprod]
    rw [show cyclicInd n (1 : Module.End R R) v = v ∘ (finRotate n).symm from funext fun i => by
      rw [cyclicInd_apply]; split_ifs <;> rfl]
    exact Fintype.prod_equiv (finRotate n).symm _ _ fun _ => rfl

variable {W : Type v} {W₂ : Type w} [AddCommGroup W] [Module R W]
  [AddCommGroup W₂] [Module R W₂]

theorem tenOp_one_tprod_comp {ι : Type*} (n : ℕ) (v : ι → W) (s : Fin n → ι) :
    tenOp n (1 : Module.End R W) (PiTensorProduct.tprod R fun j => v (s j)) =
      PiTensorProduct.tprod R fun j => v (tenPerm n 1 s j) := by
  rw [tenOp_tprod]
  refine congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
  rw [cyclicInd_apply]
  change (if j.1 = 0 then _ else _) = v (if j.1 = 0 then _ else _)
  split_ifs <;> rfl

theorem tenOp_one_pow_tprod_comp {ι : Type*} (n m : ℕ) (v : ι → W) (s : Fin n → ι) :
    (tenOp n (1 : Module.End R W) ^ m) (PiTensorProduct.tprod R fun j => v (s j)) =
      PiTensorProduct.tprod R fun j => v ((tenPerm n 1 ^ m) s j) := by
  induction m with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, tenOp_one_tprod_comp, pow_succ', Equiv.Perm.mul_apply]

/-- For a prime power `p ^ r` with `(p : R) = 0`, any `tenPerm (p ^ r) 1`-invariant linear
combination of pure tensors `tprod R (v ∘ s)` agrees modulo `range (tenOp (p ^ r) 1 - 1)` with its
diagonal (constant-`s`) part. -/
theorem sum_nonconst_tenPerm_mem_range_tenOp_one {p r : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    {ι : Type*} [Fintype ι] (v : ι → W) (coeff : (Fin (p ^ r) → ι) → R)
    (hinv : ∀ s, coeff (tenPerm (p ^ r) 1 s) = coeff s) :
    (∑ s : Fin (p ^ r) → ι, coeff s • PiTensorProduct.tprod R (fun j => v (s j))) -
      ∑ i : ι, coeff (fun _ => i) • PiTensorProduct.tprod R (fun _ => v i) ∈
      range (tenOp (p ^ r) (1 : Module.End R W) - 1) := by
  classical
  let σ := tenPerm (p ^ r) (1 : Equiv.Perm ι)
  have hpos : 0 < p ^ r := Nat.pow_pos hp.pos
  have hpow : ∀ s, (σ ^ (p ^ r)) s = s := fun s => funext fun j => by simp [σ, tenPerm_pow_self]
  have hper : ∀ s, 0 < Function.minimalPeriod σ s := fun s =>
    Nat.pos_of_dvd_of_pos (minimalPeriod_dvd_of_pow_apply_eq (hpow s)) hpos
  have hinv_pow : ∀ (m : ℕ) (s : Fin (p ^ r) → ι), coeff ((σ ^ m) s) = coeff s := fun m => by
    induction m with
    | zero => intro s; simp
    | succ m ih => intro s; rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]
  let term : (Fin (p ^ r) → ι) → ⨂[R] (_ : Fin (p ^ r)), W :=
    fun s => coeff s • PiTensorProduct.tprod R (fun l => v (s l))
  have : ∀ c, NeZero (orbitSize σ c) := fun c => ⟨Nat.ne_of_gt (hper (Quotient.out c))⟩
  let orbSum : Quotient (sameCycleSetoid σ) → ⨂[R] (_ : Fin (p ^ r)), W :=
    fun c => ∑ z : ZMod (orbitSize σ c), term ((σ ^ z.val) (Quotient.out c))
  change (∑ s, term s) - (∑ i, term (fun _ => i)) ∈ _
  rw [← Fintype.sum_equiv (orbitSigmaEquiv hper) _ _ (fun _ => rfl), Fintype.sum_sigma]
  change (∑ c, orbSum c) - _ ∈ _
  let P : Quotient (sameCycleSetoid σ) → Prop := fun c => orbitSize σ c = 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hdiag : ∑ c ∈ Finset.univ.filter P, orbSum c = ∑ i : ι, term (fun _ => i) := by
    let eC : ι ≃ { c : Quotient (sameCycleSetoid σ) // P c } :=
      (tenPermOneFixEquiv hpos).trans (fixedOrbitEquiv σ).symm
    rw [Finset.sum_subtype (Finset.univ.filter P) (p := P) (fun _ => by simp)]
    refine (Fintype.sum_equiv eC.symm _ _ fun c => ?_).trans rfl
    dsimp only [orbSum]
    rw [Finset.sum_eq_single (0 : ZMod (orbitSize σ c.1))
      (fun z _ hne => absurd (ZMod.val_injective _ (by
        have hz := ZMod.val_lt z
        have hc : orbitSize σ c.1 = 1 := c.2
        rw [ZMod.val_zero]
        omega)) hne)
      (fun h => absurd (Finset.mem_univ _) h)]
    have hconst : Quotient.out c.1 = fun _ => eC.symm c := by
      have h1 : fixedOrbitEquiv σ c = tenPermOneFixEquiv hpos (eC.symm c) := by simp [eC]
      exact congrArg Subtype.val h1
    simp only [ZMod.val_zero, pow_zero, Equiv.Perm.one_apply, hconst]
  rw [hdiag, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun c hc => ?_
  have hne : orbitSize σ c ≠ 1 := (Finset.mem_filter.mp hc).2
  have hdvd : p ∣ orbitSize σ c := by
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp
      (minimalPeriod_dvd_of_pow_apply_eq (hpow (Quotient.out c)))
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => hne (by simpa [orbitSize, h0] using ht)
    exact (dvd_pow_self p (Nat.ne_of_gt ht1)).trans (ht ▸ dvd_refl _)
  have hd0 : (orbitSize σ c : R) = 0 := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.cast_mul, hp0, zero_mul]
  have hsum : orbSum c = coeff (Quotient.out c) • ∑ m ∈ Finset.range (orbitSize σ c),
      (tenOp (p ^ r) (1 : Module.End R W) ^ m)
        (PiTensorProduct.tprod R fun l => v (Quotient.out c l)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_nbij (fun z : ZMod (orbitSize σ c) => z.val)
      (fun z _ => Finset.mem_range.mpr (ZMod.val_lt z))
      (fun z₁ _ z₂ _ h => ZMod.val_injective _ h)
      (fun m hm => ⟨(m : ZMod (orbitSize σ c)), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
      (fun z _ => by dsimp only [term]; rw [hinv_pow, tenOp_one_pow_tprod_comp])
  rw [hsum]
  exact Submodule.smul_mem _ _ (geomSum_mem_range_sub_one _ _ hd0)

theorem tprod_const_mem_layer_zero (n : ℕ) (w : W) :
    PiTensorProduct.tprod R (fun _ : Fin n => w) ∈
      ker (tenOp n (1 : Module.End R W) - 1) ⊓ range ((tenOp n (1 : Module.End R W) - 1) ^ 0) :=
  Submodule.mem_inf.mpr
    ⟨by
      rw [mem_ker, LinearMap.sub_apply, tenOp_tprod, Module.End.one_apply,
        show cyclicInd n (1 : Module.End R W) (fun _ => w) = fun _ => w from funext fun i => by
          rw [cyclicInd_apply]; split_ifs <;> rfl, sub_self],
     by simp⟩

/-- The diagonal class `[w ⊗ ⋯ ⊗ w] ∈ BottomLayer (tenOp n 1 - 1) 0`. -/
noncomputable def tenOpDiagClass (n : ℕ) (w : W) :
    BottomLayer (tenOp n (1 : Module.End R W) - 1) 0 :=
  Submodule.Quotient.mk ⟨PiTensorProduct.tprod R (fun _ : Fin n => w),
    tprod_const_mem_layer_zero n w⟩

theorem tenOpDiagClass_zero {n : ℕ} (hn : 0 < n) :
    tenOpDiagClass (R := R) (W := W) n 0 = 0 :=
  congrArg Submodule.Quotient.mk (Subtype.ext
    ((PiTensorProduct.tprod R (s := fun _ : Fin n => W)).map_coord_zero ⟨0, hn⟩ rfl))

theorem tenOpDiagClass_smul (n : ℕ) (c : R) (w : W) :
    tenOpDiagClass (R := R) n (c • w) = c ^ n • tenOpDiagClass (R := R) n w := by
  rw [tenOpDiagClass, tenOpDiagClass, ← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change PiTensorProduct.tprod R (fun _ : Fin n => c • w) =
    c ^ n • PiTensorProduct.tprod R (fun _ : Fin n => w)
  rw [(PiTensorProduct.tprod R : MultilinearMap R (fun _ : Fin n => W) _).map_smul_univ
      (fun _ : Fin n => c) (fun _ : Fin n => w),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem tenOpDiagClass_map (n : ℕ) (T : W →ₗ[R] W₂) (w : W) :
    BottomLayer.map (intertwine_sub_one_iff.mpr (piTensorMap_comp_tenOp n (f := T) rfl)) 0
        (tenOpDiagClass n w) =
      tenOpDiagClass n (T w) := by
  rw [tenOpDiagClass, tenOpDiagClass, BottomLayer.map_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (PiTensorProduct.map_tprod _ _))

/-- Additivity of `tenOpDiagClass (p ^ r)` over any `[CommRing R]` with `(p : R) = 0`. -/
theorem tenOpDiagClass_add {p r : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) (w₁ w₂ : W) :
    tenOpDiagClass (R := R) (p ^ r) (w₁ + w₂) =
      tenOpDiagClass (R := R) (p ^ r) w₁ + tenOpDiagClass (R := R) (p ^ r) w₂ := by
  rw [tenOpDiagClass, tenOpDiagClass, tenOpDiagClass, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.eq]
  change PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => w₁ + w₂) -
      (PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => w₁) +
        PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => w₂)) ∈
    ker (tenOp (p ^ r) (1 : Module.End R W) - 1) ⊓
      range ((tenOp (p ^ r) (1 : Module.End R W) - 1) ^ (0 + 1))
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · exact Submodule.sub_mem _ (tprod_const_mem_layer_zero (p ^ r) (w₁ + w₂)).1
      (Submodule.add_mem _ (tprod_const_mem_layer_zero (p ^ r) w₁).1
        (tprod_const_mem_layer_zero (p ^ r) w₂).1)
  · rw [pow_one]
    let v : Bool → W := fun b => if b then w₁ else w₂
    have hexp : PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => w₁ + w₂) =
        ∑ s : Fin (p ^ r) → Bool, (1 : R) • PiTensorProduct.tprod R (fun j => v (s j)) := by
      have hsum : (fun _ : Fin (p ^ r) => w₁ + w₂) =
          fun _ => ∑ b ∈ (Finset.univ : Finset Bool), v b :=
        funext fun _ => by simp [v]
      rw [hsum, (PiTensorProduct.tprod R).map_sum_finset, Fintype.piFinset_univ]
      simp
    have hdiag : ∑ b : Bool, (1 : R) • PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => v b) =
        PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => w₁) +
          PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => w₂) := by
      simp [v]
    rw [hexp, ← hdiag]
    exact sum_nonconst_tenPerm_mem_range_tenOp_one hp hp0 v (fun _ => 1) (fun _ => rfl)

end OrbitSumAndDiag

section TenOpOneFrobTwist

universe u v w

variable {R : Type u} [CommRing R]

/-- Vanishing of `BottomLayer (tenOp (p ^ r) 1 - 1) j` for `1 ≤ j` and `¬ p ∣ (j + 1)` over any
`[CommRing R]` with `(p : R) = 0` and any finitely generated free `R`-module `W`. -/
theorem tenOp_one_subsingleton_bottomLayer {p r j : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (hj : 1 ≤ j) (hndvd : ¬ p ∣ (j + 1))
    {W : Type v} [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W] :
    Subsingleton (BottomLayer (tenOp (p ^ r) (1 : Module.End R W) - 1) j) := by
  by_cases hR : Nontrivial R
  · have : Nontrivial R := hR
    have : StrongRankCondition R := commRing_strongRankCondition R
    have h0 : tenOp (p ^ r) (1 : Module.End R R) - 1 = 0 := by
      rw [tenOp_one_baseRing, sub_self]
    have : Subsingleton (BottomLayer (tenOp (p ^ r) (1 : Module.End R R) - 1) j) :=
      h0 ▸ BottomLayer.subsingleton_zero hj
    let e := (tenOp_sub_one_bottomLayerEquiv_of_equiv (n := p ^ r) (g₁ := 1)
        (Module.finBasis R W).equivFun (LinearMap.ext fun _ => rfl) j).trans
      (tenOp_piMap_bottomLayerEquiv (r := r) hp hp0 (F := fun _ => R) (fun _ => 1)
        (fun _ => isUnit_one) hndvd)
    exact e.toEquiv.subsingleton_congr.mpr inferInstance
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact Module.subsingleton R _

section BasisEquiv

variable {p : ℕ} {W : Type v} [AddCommGroup W] [Module R W] {d : ℕ}

private noncomputable def tenOpBasisEquivFrobTwist (hp : p.Prime) (hp0 : (p : R) = 0) (r : ℕ)
    (b : Module.Basis (Fin d) R W) :
    BottomLayer (tenOp (p ^ r) (1 : Module.End R W) - 1) 0 ≃ₗ[R]
      TruncatedSymmetricAlgebra.frobTwist R W (p ^ r) := by
  have hch := choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r
  let pb := TruncatedSymmetricAlgebra.powBasis R (pow_ne_zero r hp.ne_zero) hch b
  let ψ : (Fin (p ^ r) → Fin d) → (⨂[R] (_ : Fin (p ^ r)), W) →ₗ[R] R := fun s =>
    PiTensorProduct.lift <|
      (MultilinearMap.mkPiRing R (Fin (p ^ r)) (1 : R)).compLinearMap fun j => b.coord (s j)
  have hψ_tprod : ∀ s x, ψ s (PiTensorProduct.tprod R x) = ∏ j, b.repr (x j) (s j) := fun s x => by
    dsimp only [ψ]
    rw [PiTensorProduct.lift.tprod]
    change (∏ j, b.repr (x j) (s j)) • (1 : R) = _
    rw [smul_eq_mul, mul_one]
  have hψ_rot : ∀ s z, ψ (tenPerm (p ^ r) 1 s) (tenOp (p ^ r) (1 : Module.End R W) z) = ψ s z := by
    intro s z
    refine PiTensorProduct.induction_on' z (fun c x => ?_)
      (fun a c ha hc => by simp [map_add, ha, hc])
    simp only [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, tenOp_tprod, hψ_tprod]
    refine congrArg (c • ·) ?_
    rw [show cyclicInd (p ^ r) (1 : Module.End R W) x = x ∘ (finRotate (p ^ r)).symm from
      funext fun j => by rw [cyclicInd_apply]; split_ifs <;> rfl]
    rw [show tenPerm (p ^ r) (1 : Equiv.Perm (Fin d)) s = s ∘ (finRotate (p ^ r)).symm from
      funext fun j => by change (if j.1 = 0 then _ else _) = _; split_ifs <;> rfl]
    exact Fintype.prod_equiv (finRotate (p ^ r)).symm _ _ fun _ => rfl
  let coordMap : (⨂[R] (_ : Fin (p ^ r)), W) →ₗ[R] (Fin d → R) :=
    LinearMap.pi fun i => ψ (fun _ => i)
  have hcoord_vanish : coordMap ∘ₗ (tenOp (p ^ r) (1 : Module.End R W) - 1) = 0 :=
    LinearMap.ext fun z => funext fun i => by
      simp only [comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
        LinearMap.zero_apply, Pi.zero_apply]
      have hfix : tenPerm (p ^ r) (1 : Equiv.Perm (Fin d)) (fun _ => i) = fun _ => i :=
        funext fun j => by change (if j.1 = 0 then i else i) = i; split_ifs <;> rfl
      have h := hψ_rot (fun _ => i) z
      rw [hfix] at h
      exact sub_eq_zero.mpr h
  let fwd : BottomLayer (tenOp (p ^ r) (1 : Module.End R W) - 1) 0 →ₗ[R]
      TruncatedSymmetricAlgebra.frobTwist R W (p ^ r) :=
    pb.equivFun.symm.toLinearMap ∘ₗ Submodule.liftQ _ (coordMap ∘ₗ Submodule.subtype _)
      (fun ⟨z, _⟩ hz => by
        obtain ⟨y, hy⟩ := (Submodule.mem_inf.mp hz).2
        rw [pow_one] at hy
        change (tenOp (p ^ r) (1 : Module.End R W) - 1) y = z at hy
        change coordMap z = 0
        rw [← hy, ← LinearMap.comp_apply, hcoord_vanish, LinearMap.zero_apply])
  let bwd : TruncatedSymmetricAlgebra.frobTwist R W (p ^ r) →ₗ[R]
      BottomLayer (tenOp (p ^ r) (1 : Module.End R W) - 1) 0 :=
    pb.constr R fun i => tenOpDiagClass (p ^ r) (b i)
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine pb.ext fun i => ?_
    simp only [comp_apply, LinearMap.id_apply, bwd, Module.Basis.constr_basis, fwd,
      LinearEquiv.coe_toLinearMap]
    apply pb.equivFun.injective
    rw [LinearEquiv.apply_symm_apply, tenOpDiagClass, Submodule.liftQ_apply, comp_apply,
      Submodule.coe_subtype]
    funext j
    rw [LinearMap.pi_apply, hψ_tprod]
    change ∏ _ : Fin (p ^ r), b.repr (b i) j = pb.repr (pb i) j
    rw [Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, zero_pow (pow_ne_zero r hp.ne_zero)]
  · refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun ⟨z, hz⟩ => ?_
    have hz_ker : tenOp (p ^ r) (1 : Module.End R W) z = z := sub_eq_zero.mp (mem_ker.mp hz.1)
    have hdecomp : z = ∑ s : Fin (p ^ r) → Fin d,
        ψ s z • PiTensorProduct.tprod R (fun j => b (s j)) := by
      refine PiTensorProduct.induction_on' z (fun c x => ?_)
        (fun u v hu hv => by
          conv_lhs => rw [hu, hv]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by rw [map_add, add_smul])
      rw [PiTensorProduct.tprodCoeff_eq_smul_tprod,
        Finset.sum_congr rfl fun s _ => by rw [LinearMap.map_smul, smul_eq_mul, mul_smul],
        ← Finset.smul_sum]
      refine congrArg (c • ·) ?_
      have hx : x = fun j => ∑ i : Fin d, b.repr (x j) i • b i := funext fun j => by
        rw [← b.linearCombination_repr (x j)]
        simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      conv_lhs => rw [hx, (PiTensorProduct.tprod R).map_sum_finset]
      rw [Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [(PiTensorProduct.tprod R : MultilinearMap R (fun _ : Fin (p ^ r) => W) _).map_smul_univ
        (fun j => b.repr (x j) (s j)) (fun j => b (s j)), hψ_tprod]
    have hbwd_fwd : bwd (fwd (Submodule.Quotient.mk ⟨z, hz⟩)) =
        Submodule.Quotient.mk ⟨∑ i : Fin d, ψ (fun _ => i) z •
          PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => b i),
          Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (tprod_const_mem_layer_zero (p ^ r) (b i))⟩ := by
      have h1 : fwd (Submodule.Quotient.mk ⟨z, hz⟩) = ∑ i : Fin d, ψ (fun _ => i) z • pb i := by
        apply pb.equivFun.injective
        simp only [fwd, comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
          Submodule.liftQ_apply, Submodule.coe_subtype, map_sum, map_smul]
        funext j
        simp [coordMap, Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]
      rw [h1, map_sum]
      let f : ↥(ker (tenOp (p ^ r) (1 : Module.End R W) - 1) ⊓
          range ((tenOp (p ^ r) (1 : Module.End R W) - 1) ^ 0)) →ₗ[R]
          BottomLayer (tenOp (p ^ r) (1 : Module.End R W) - 1) 0 := Submodule.mkQ _
      have hterm : ∀ i : Fin d, bwd (ψ (fun _ => i) z • pb i) =
          f (ψ (fun _ => i) z • ⟨PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => b i),
            tprod_const_mem_layer_zero (p ^ r) (b i)⟩) := fun i => by
        rw [LinearMap.map_smul, LinearMap.map_smul]
        simp only [bwd, Module.Basis.constr_basis, tenOpDiagClass]
        rfl
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum]
      refine congrArg f (Subtype.ext ?_)
      simp
    rw [comp_apply, LinearMap.id_apply, hbwd_fwd, Submodule.Quotient.eq]
    change (∑ i : Fin d, ψ (fun _ => i) z • PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => b i)) -
        z ∈ ker _ ⊓ range _
    refine Submodule.mem_inf.mpr ⟨Submodule.sub_mem _
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (tprod_const_mem_layer_zero (p ^ r) (b i)).1) hz.1, ?_⟩
    rw [pow_one, ← neg_mem_iff, neg_sub,
      show z - ∑ i : Fin d, ψ (fun _ => i) z •
            PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => b i) =
          (∑ s : Fin (p ^ r) → Fin d, ψ s z • PiTensorProduct.tprod R (fun j => b (s j))) -
            ∑ i : Fin d, ψ (fun _ => i) z • PiTensorProduct.tprod R (fun _ : Fin (p ^ r) => b i)
        from congrArg (· - _) hdecomp]
    exact sum_nonconst_tenPerm_mem_range_tenOp_one hp hp0 b (fun s => ψ s z)
      (fun s => by conv_lhs => rw [← hz_ker]; exact hψ_rot s z)

private theorem tenOpBasisEquivFrobTwist_symm_pow (hp : p.Prime) (hp0 : (p : R) = 0) (r : ℕ)
    (b : Module.Basis (Fin d) R W) (w : W) :
    (tenOpBasisEquivFrobTwist hp hp0 r b).symm
        (TruncatedSymmetricAlgebra.frobTwistPow R W (p ^ r) w) =
      tenOpDiagClass (p ^ r) w := by
  have hch := choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r
  rw [TruncatedSymmetricAlgebra.frobTwistPow_eq_sum R (pow_ne_zero r hp.ne_zero) hch b w,
    map_sum]
  have hsum : ∀ s : Finset (Fin d),
      tenOpDiagClass (R := R) (p ^ r) (∑ i ∈ s, b.repr w i • b i) =
        ∑ i ∈ s, b.repr w i ^ p ^ r • tenOpDiagClass (R := R) (p ^ r) (b i) := fun s => by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact tenOpDiagClass_zero (Nat.pow_pos hp.pos)
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, tenOpDiagClass_add hp hp0, tenOpDiagClass_smul, ih]
  conv_rhs => rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← TruncatedSymmetricAlgebra.powBasis_apply R (pow_ne_zero r hp.ne_zero) hch b i]
  change b.repr w i ^ p ^ r •
    ((TruncatedSymmetricAlgebra.powBasis R (pow_ne_zero r hp.ne_zero) hch b).constr R
      fun j => tenOpDiagClass (p ^ r) (b j)) _ = _
  rw [Module.Basis.constr_basis]

end BasisEquiv

/-- Ring-level identification `BottomLayer (tenOp (p ^ r) 1 - 1) 0 ≃ₗ[R] frobTwist R W (p ^ r)`
for all primes `p`, all `r : ℕ`, arbitrary `[CommRing R]` with `(p : R) = 0`, and any finitely
generated free `R`-module `W` (independent universes). -/
noncomputable def tenOp_one_bottomLayerEquiv_frobTwist {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (r : ℕ) (W : Type v) [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W] :
    BottomLayer (tenOp (p ^ r) (1 : Module.End R W) - 1) 0 ≃ₗ[R]
      TruncatedSymmetricAlgebra.frobTwist R W (p ^ r) := by
  classical
  exact if hR : Nontrivial R then
    letI : Nontrivial R := hR
    letI : StrongRankCondition R := commRing_strongRankCondition R
    tenOpBasisEquivFrobTwist hp hp0 r (Module.finBasis R W)
  else
    letI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    letI := Module.subsingleton R (BottomLayer (tenOp (p ^ r) (1 : Module.End R W) - 1) 0)
    letI := Module.subsingleton R (TruncatedSymmetricAlgebra.frobTwist R W (p ^ r))
    { toFun := 0, invFun := 0,
      map_add' := fun _ _ => Subsingleton.elim _ _,
      map_smul' := fun _ _ => Subsingleton.elim _ _,
      left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => Subsingleton.elim _ _ }

/-- On pure powers `frobTwistPow`, `(tenOp_one_bottomLayerEquiv_frobTwist).symm` sends
`⟨(ι w)^(p ^ r), _⟩` to the diagonal class `tenOpDiagClass (p ^ r) w`. -/
theorem tenOp_one_bottomLayerEquiv_frobTwist_symm_pow {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (r : ℕ) {W : Type v} [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    (w : W) :
    (tenOp_one_bottomLayerEquiv_frobTwist hp hp0 r W).symm
        (TruncatedSymmetricAlgebra.frobTwistPow R W (p ^ r) w) =
      tenOpDiagClass (p ^ r) w := by
  by_cases hR : Nontrivial R
  · have : Nontrivial R := hR
    have : StrongRankCondition R := commRing_strongRankCondition R
    simp only [tenOp_one_bottomLayerEquiv_frobTwist, dite_eq_left hR]
    exact tenOpBasisEquivFrobTwist_symm_pow hp hp0 r (Module.finBasis R W) w
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have := Module.subsingleton R (BottomLayer (tenOp (p ^ r) (1 : Module.End R W) - 1) 0)
    exact Subsingleton.elim _ _

/-- Naturality of `tenOp_one_bottomLayerEquiv_frobTwist` for an arbitrary `R`-linear map
`T : W₁ →ₗ[R] W₂`. -/
theorem tenOp_one_bottomLayerEquiv_frobTwist_natural {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (r : ℕ) {W₁ : Type v} {W₂ : Type w} [AddCommGroup W₁] [Module R W₁] [Module.Free R W₁]
    [Module.Finite R W₁] [AddCommGroup W₂] [Module R W₂] [Module.Free R W₂] [Module.Finite R W₂]
    (T : W₁ →ₗ[R] W₂) :
    (tenOp_one_bottomLayerEquiv_frobTwist hp hp0 r W₂).toLinearMap ∘ₗ
        BottomLayer.map
          (intertwine_sub_one_iff.mpr (piTensorMap_comp_tenOp (p ^ r) (f := T) rfl)) 0 =
      TruncatedSymmetricAlgebra.frobTwistMap R (p ^ r) T ∘ₗ
        (tenOp_one_bottomLayerEquiv_frobTwist hp hp0 r W₁).toLinearMap := by
  have hsymm :
      BottomLayer.map
          (intertwine_sub_one_iff.mpr (piTensorMap_comp_tenOp (p ^ r) (f := T) rfl)) 0 ∘ₗ
          (tenOp_one_bottomLayerEquiv_frobTwist hp hp0 r W₁).symm.toLinearMap =
        (tenOp_one_bottomLayerEquiv_frobTwist hp hp0 r W₂).symm.toLinearMap ∘ₗ
          TruncatedSymmetricAlgebra.frobTwistMap R (p ^ r) T :=
    TruncatedSymmetricAlgebra.frobTwist_linearMap_ext R fun w => by
      simp only [comp_apply, LinearEquiv.coe_toLinearMap,
        TruncatedSymmetricAlgebra.frobTwistMap_pow,
        tenOp_one_bottomLayerEquiv_frobTwist_symm_pow, tenOpDiagClass_map]
  refine LinearMap.ext fun z => (tenOp_one_bottomLayerEquiv_frobTwist hp hp0 r W₂).symm.injective ?_
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have h := LinearMap.congr_fun hsymm (tenOp_one_bottomLayerEquiv_frobTwist hp hp0 r W₁ z)
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h
  exact h

end TenOpOneFrobTwist

end Module.End
