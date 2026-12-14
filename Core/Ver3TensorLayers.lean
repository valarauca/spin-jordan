/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.TruncSymJordanLayers
import Core.Ver3ExteriorLayer
import ForMathlib.LinearAlgebra.Derivation.CartierHomology
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WeightedTensor

/-!
# Characteristic-`3` `c = 2` Tensor-Layer Isomorphisms via `Ver₃` Künneth Induction

* **Part (a)** (`Core.Ver3ExteriorLayer`, re-exported): `⋀^*(A ⊗ J₂) ↔ S̄₃^*(A)`.
* **Part (b)** (here): `S̄₃^*(A ⊗ J₂) ↔ ⋀^*(A[1]) ⊗ ⋀^*(frobTwist R A 3 [3])` (`[CommRing R]`).
* `c = 3` TruncSym is subsumed for all primes/prime powers by `Core.TruncSymJordanLayers`.
-/

open LinearMap Module Module.End TruncatedSymmetricAlgebra
open ExteriorAlgebra (WeightedTensor)
open scoped DirectSum TensorProduct

namespace Core

universe u

/-- Graded model `⨁_{3 j ≤ a} ⋀^{a - 3 j}(A) ⊗ ⋀^j(frobTwist R A 3)` over any `[CommRing R]`. -/
abbrev TruncSymC2Model (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module R A]
    (a : ℕ) : Type u := WeightedTensor R 3 A (frobTwist R A 3) a

/-- Functorial action of `f : A →ₗ[R] B` on `TruncSymC2Model R A a` over any `[CommRing R]`. -/
noncomputable def truncSymC2ModelMap {R : Type u} [CommRing R]
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (a : ℕ) (f : A →ₗ[R] B) : TruncSymC2Model R A a →ₗ[R] TruncSymC2Model R B a :=
  WeightedTensor.map 3 a f (frobTwistMap R 3 f)

section TruncSymC2

variable {K : Type u} [Field K] [CharP K 3]

/-- Middle binomial coefficients of `3` vanish in any field of characteristic `3`. -/
theorem char3_choose_zero (k : ℕ) (h0 : 0 < k) (h3 : k < 3) : ((3 : ℕ).choose k : K) = 0 := by
  interval_cases k <;> simpa using CharP.cast_eq_zero K 3

private theorem ts_xy2_mem :
    let x := ι K 3 (Fin 2 → K) (Pi.single 0 1)
    let y := ι K 3 (Fin 2 → K) (Pi.single 1 1)
    ∃ (h1 : x * y ^ 2 ∈ homogeneousSubmodule K 3 (Fin 2 → K) 3)
      (h2 : (2 : K) • (x ^ 2 * y) ∈ homogeneousSubmodule K 3 (Fin 2 → K) 3),
      (mapDeg K 3 (JordanBlock.unip K 2) 3 - 1) ⟨x * y ^ 2, h1⟩ = 0 ∧
      (mapDeg K 3 (JordanBlock.unip K 2) 3 - 1) ⟨(2 : K) • (x ^ 2 * y), h2⟩ = ⟨x * y ^ 2, h1⟩ := by
  intro x y
  let φ := TruncatedSymmetricAlgebra.map K 3 (JordanBlock.unip K 2)
  have hι (v) := homogeneousSubmodule_one_eq_range_ι K 3 (Fin 2 → K) ▸ LinearMap.mem_range_self _ v
  have hPx : φ x = x + y := by simp [φ, x, y, JordanBlock.unip, shift2_single]
  have hPy : φ y = y := by simp [φ, y, JordanBlock.unip, shift2_single]
  have hy3 : y ^ 3 = 0 := ι_pow_eq_zero K 3 (Fin 2 → K) _
  have h4 : (2 : K) * 2 = 1 := by linear_combination CharP.cast_eq_zero K 3
  have hm3 {a b c} : ι K 3 _ a * ι K 3 _ b * ι K 3 _ c ∈ homogeneousSubmodule K 3 (Fin 2 → K) 3 :=
    SetLike.mul_mem_graded (SetLike.mul_mem_graded (hι a) (hι b)) (hι c)
  refine ⟨by rw [sq, ← mul_assoc]; exact hm3, Submodule.smul_mem _ _ (by rw [sq]; exact hm3),
    Subtype.ext ?_, Subtype.ext ?_⟩
  · change φ (x * y ^ 2) - x * y ^ 2 = 0
    rw [map_mul, map_pow, hPx, hPy, add_mul, ← pow_succ', hy3, add_zero, sub_self]
  · change φ ((2 : K) • (x ^ 2 * y)) - (2 : K) • (x ^ 2 * y) = x * y ^ 2
    rw [map_smul, map_mul, map_pow, hPx, hPy, ← smul_sub,
      show (x + y) ^ 2 * y - x ^ 2 * y = (2 : K) • (x * y ^ 2) + y ^ 3 by
        rw [Algebra.smul_def, map_ofNat]
        ring, hy3, add_zero, smul_smul, h4, one_smul]

private noncomputable def xy2Layer (K : Type u) [Field K] [CharP K 3] :
    BottomLayer (mapDeg K 3 (JordanBlock.unip K 2) 3 - 1) 1 :=
  let h := ts_xy2_mem (K := K)
  Submodule.Quotient.mk ⟨⟨_, h.choose⟩, Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr
    h.choose_spec.choose_spec.1, LinearMap.mem_range.mpr ⟨⟨_, h.choose_spec.choose⟩,
      by simpa [pow_one] using h.choose_spec.choose_spec.2⟩⟩⟩

private noncomputable def genTS3Layer (A : Type u) [AddCommGroup A] [Module K A] :
    frobTwist K A 3 →ₗ[K]
      BottomLayer (mapDeg K 3 (1 + (JordanBlock.shift K 2).lTensor A) 3 - 1) 1 :=
  frobTwistLift K (n := 3) (by decide) (char3_choose_zero (K := K))
    (fun v => BottomLayer.map (truncSymDegP_mk_intertwine 3 3 v (JordanBlock.shift K 2)) 1
      (xy2Layer K))
    (fun v₁ v₂ => LinearMap.congr_fun (bottomLayer_map_mk_add (K := K) (n := 3) (t := 1) (j := 1)
      (by decide) char3_choose_zero (JordanBlock.shift_pow_eq_zero_of_le K (d := 2) (by decide))
      (by decide) (fun m hm1 hm2 => by
        obtain rfl : m = 2 := by omega
        exact isFreeNilpotent_truncSym_jordan_of_lt_add Nat.prime_three (CharP.cast_eq_zero K 3)
          (by decide) (by decide) (by decide)) (by decide) v₁ v₂) (xy2Layer K))
    (fun r v => LinearMap.congr_fun
      (bottomLayer_map_mk_smul 3 3 1 r v (JordanBlock.shift K 2)) (xy2Layer K))

private theorem tsC2_fin1_z4_arith :
    let mk0 := TensorProduct.mk K (Fin 1 → K) (Fin 2 → K) (Pi.single 0 1)
    ∃ z : homogeneousSubmodule K 3 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 4, z ≠ 0 ∧
      ι K 3 _ (mk0 (Pi.single 1 1)) * TruncatedSymmetricAlgebra.map K 3 mk0 ((2 : K) •
          (ι K 3 (Fin 2 → K) (Pi.single 0 1) ^ 2 * ι K 3 (Fin 2 → K) (Pi.single 1 1))) -
        ι K 3 _ (mk0 (Pi.single 0 1)) * TruncatedSymmetricAlgebra.map K 3 mk0
          (ι K 3 (Fin 2 → K) (Pi.single 0 1) * ι K 3 (Fin 2 → K) (Pi.single 1 1) ^ 2) = z.1 := by
  intro mk0
  let b := Pi.basisFun K (Fin 2)
  let tm : homogeneousSubmodule K 3 (Fin 2 → K) 4 :=
    ⟨(topMonomial 3 b).1, by simpa using (topMonomial 3 b).2⟩
  refine ⟨mapDeg K 3 mk0 4 tm, fun h0 => zero_ne_one (α := K) <| by
      have h1 : mapDeg K 3 (fin1TensorTwoEquiv K).toLinearMap 4 (mapDeg K 3 mk0 4 tm) = tm := by
        rw [← LinearMap.comp_apply, ← mapDeg_comp, show (fin1TensorTwoEquiv K).toLinearMap.comp
          mk0 = LinearMap.id from LinearMap.ext fun _ => by simp [mk0, fin1TensorTwoEquiv],
          mapDeg_id, LinearMap.id_apply]
      have htm : topMonomial 3 b = 0 := Subtype.ext <| by
        simpa [tm] using congrArg Subtype.val (h1.symm.trans ((congrArg _ h0).trans (map_zero _)))
      exact (LinearEquiv.map_zero _).symm.trans (htm ▸ topEquivOfBasis_topMonomial (R := K)
        (n := 3) (by decide) (char3_choose_zero (K := K)) b), ?_⟩
  change _ = TruncatedSymmetricAlgebra.map K 3 mk0 (topMonomial 3 b).1
  rw [← map_ι, ← map_ι, ← map_mul, ← map_mul, ← map_sub, coe_topMonomial, Fin.prod_univ_two,
    Pi.basisFun_apply, Pi.basisFun_apply, mul_smul_comm, Algebra.smul_def, map_ofNat]
  exact congrArg _ (by ring)

section Ver3System

attribute [local instance low] SignedPrimGenAlg.ring SignedPrimGenAlg.algebra
attribute [local instance low] SignedPrimGenAlg.graded

variable (K)

private noncomputable abbrev tsS : SignedPrimGenAlg K :=
  truncSymSignedPrimGenAlg K 3 (by decide) (char3_choose_zero (K := K))

private theorem tsS_oneEquiv_coe {V : Type u} [AddCommGroup V] [Module K V] (v : V) :
    (((tsS K).oneEquiv V).symm v).1 = ι K 3 V v :=
  congrArg (TruncatedSymmetricAlgebra.mk K 3 V)
    (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply K V v)

private noncomputable def genTS3 (A : Type u) [AddCommGroup A] [Module K A] :
    frobTwist K A 3 →ₗ[K] Ver3Alg K (ver3AlgUnip (tsS K) 2 A) :=
  Ver3Alg.ofOddDeg (P := TruncatedSymmetricAlgebra.map K 3 (1 + (JordanBlock.shift K 2).lTensor A))
    (homogeneousSubmodule K 3 _) (preservesGrading_map K 3 _) 3 ∘ₗ genTS3Layer A

private noncomputable def tsC2AlgHom (A : Type u) [AddCommGroup A] [Module K A] :
    ExteriorAlgebra K (A × frobTwist K A 3) →ₐ[K] Ver3Alg K (ver3AlgUnip (tsS K) 2 A) :=
  ExteriorAlgebra.lift K ⟨(ver3OddDegOneGen (tsS K) A).coprod (genTS3 K A), fun ⟨a, w⟩ =>
    have hx : ((ver3OddDegOneGen (tsS K) A).coprod (genTS3 K A) (a, w)).even = 0 :=
      (congrArg Ver3Alg.even (LinearMap.coprod_apply _ _ _)).trans
        ((Ver3Alg.add_even _ _).trans (add_zero 0))
    Ver3Alg.odd_sq_zero (B := TruncatedSymmetricAlgebra K 3 _) (Q := ver3AlgUnip (tsS K) 2 A) _ hx⟩

private noncomputable def tsC2Hom (A : Type u) [AddCommGroup A] [Module K A] (a : ℕ) :
    TruncSymC2Model K A a →ₗ[K] Ver3Alg K (ver3AlgUnip (tsS K) 2 A) :=
  (tsC2AlgHom K A).toLinearMap ∘ₗ WeightedTensor.toExteriorAlg 3 A (frobTwist K A 3) a

variable {K}

private theorem tsC2AlgHom_ι (A : Type u) [AddCommGroup A] [Module K A] (x : A × frobTwist K A 3) :
    tsC2AlgHom K A (ExteriorAlgebra.ι K x) = ver3OddDegOneGen (tsS K) A x.1 + genTS3 K A x.2 := by
  simp only [tsC2AlgHom, ExteriorAlgebra.lift_ι_apply, LinearMap.coprod_apply]

private theorem tsC2Hom_lof (A : Type u) [AddCommGroup A] [Module K A] {a : ℕ}
    (j : Fin (a / 3 + 1)) (u : ⋀[K]^(a - 3 * j.1) A) (v : ⋀[K]^j.1 (frobTwist K A 3)) :
    tsC2Hom K A a (WeightedTensor.lof j (u ⊗ₜ[K] v)) =
      tsC2AlgHom K A (ExteriorAlgebra.map (inl K A (frobTwist K A 3)) u.1) *
        tsC2AlgHom K A (ExteriorAlgebra.map (inr K A (frobTwist K A 3)) v.1) :=
  (congrArg (tsC2AlgHom K A) (WeightedTensor.toExteriorAlg_lof_tmul 3 a j u v)).trans
    (map_mul _ _ _)

variable {A B : Type u} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

private theorem genTS3_pow (A : Type u) [AddCommGroup A] [Module K A] (v : A) :
    genTS3 K A (frobTwistPow K A 3 v) =
      Ver3Alg.ofOddDeg ((tsS K).piece _) (ver3Preserves (tsS K) _) 3
        (BottomLayer.map (truncSymDegP_mk_intertwine 3 3 v (JordanBlock.shift K 2)) 1
          (xy2Layer K)) := by
  have h : genTS3Layer (K := K) A (frobTwistPow K A 3 v) = _ := frobTwistLift_pow ..
  exact congrArg (Ver3Alg.ofOddDeg ((tsS K).piece _) (ver3Preserves (tsS K) _) 3) h

private theorem genTS3_natural (f : A →ₗ[K] B) :
    (ver3AlgMap (tsS K) 2 f).toLinearMap ∘ₗ genTS3 K A = genTS3 K B ∘ₗ frobTwistMap K 3 f :=
  frobTwist_linearMap_ext K fun v => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, frobTwistMap_pow, genTS3_pow]
    let w := ι K 3 (Fin 2 → K) (Pi.single 0 1) * ι K 3 (Fin 2 → K) (Pi.single 1 1) ^ 2
    exact Ver3Alg.ext (_root_.map_zero _) (congrArg Submodule.Quotient.mk <| Subtype.ext <| by
      change TruncatedSymmetricAlgebra.map K 3 (f.rTensor (Fin 2 → K))
          (TruncatedSymmetricAlgebra.map K 3 (TensorProduct.mk K A (Fin 2 → K) v) w) =
        TruncatedSymmetricAlgebra.map K 3 (TensorProduct.mk K B (Fin 2 → K) (f v)) w
      rw [← AlgHom.comp_apply, ← TruncatedSymmetricAlgebra.map_comp]
      exact congrArg (fun T => TruncatedSymmetricAlgebra.map K 3 T w) (LinearMap.ext fun _ => rfl))

private theorem tsC2AlgHom_nat (f : A →ₗ[K] B) :
    (ver3AlgMap (tsS K) 2 f).comp (tsC2AlgHom K A) =
      (tsC2AlgHom K B).comp (ExteriorAlgebra.map (f.prodMap (frobTwistMap K 3 f))) :=
  ExteriorAlgebra.hom_ext <| LinearMap.ext fun ⟨_, w⟩ => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      ExteriorAlgebra.map_apply_ι, tsC2AlgHom_ι, _root_.map_add, LinearMap.prodMap_apply,
      ver3OddDegOneGen_natural]
    exact congrArg (_ + ·) (LinearMap.congr_fun (genTS3_natural f) w)

private theorem tsC2Hom_mem_and_pure (A : Type u) [AddCommGroup A] [Module K A] (a : ℕ)
    (z : TruncSymC2Model K A a) :
    tsC2Hom K A a z ∈ Ver3Alg.ver3DegPiece ((tsS K).piece _) (ver3Preserves (tsS K) _) a ∧
      (a % 2 = 0 → (tsC2Hom K A a z).odd = 0) ∧ (a % 2 = 1 → (tsC2Hom K A a z).even = 0) := by
  let P (x : Ver3Alg K (ver3AlgUnip (tsS K) 2 A)) : Prop :=
    x ∈ Ver3Alg.ver3DegPiece ((tsS K).piece _) (ver3Preserves (tsS K) _) a ∧
      (a % 2 = 0 → x.odd = 0) ∧ (a % 2 = 1 → x.even = 0)
  have hadd {x y} (hx : P x) (hy : P y) : P (x + y) :=
    ⟨add_mem hx.1 hy.1, fun h => by rw [Ver3Alg.add_odd, hx.2.1 h, hy.2.1 h, add_zero],
      fun h => by rw [Ver3Alg.add_even, hx.2.2 h, hy.2.2 h, add_zero]⟩
  refine DirectSum.induction_on z
    (by simpa only [LinearMap.map_zero] using (⟨zero_mem _, fun _ => rfl, fun _ => rfl⟩ : P 0))
    (fun j t => ?_) fun _ _ hx hy =>
      Eq.subst (motive := P) ((tsC2Hom K A a).map_add _ _).symm (hadd hx hy)
  refine TensorProduct.inductionOn t (fun u v => ?_) fun _ _ hx hy =>
    Eq.subst (motive := P) ((congrArg (tsC2Hom K A a) ((WeightedTensor.lof j).map_add _ _)).trans
      ((tsC2Hom K A a).map_add _ _)).symm (hadd hx hy)
  have hside {V : Type u} [AddCommGroup V] [Module K V] (inc : V →ₗ[K] A × frobTwist K A 3)
      (s m : ℕ) {w : ExteriorAlgebra K V} (hw : w ∈ ⋀[K]^m V) (hι : ∀ v, tsC2AlgHom K A
        (ExteriorAlgebra.ι K (inc v)) ∈ Ver3Alg.ver3DegPiece ((tsS K).piece _) _ s ∧
        (tsC2AlgHom K A (ExteriorAlgebra.ι K (inc v))).even = 0) :=
    ver3AlgHom_mem_and_pure (tsS K) (fun n => ⋀[K]^n V)
      (fun n => congrArg (· ^ n) (pow_one (ExteriorAlgebra.ι K).range).symm)
      ((tsC2AlgHom K A).comp (ExteriorAlgebra.map inc)) s (fun _ hw1 => by
        obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp
          ((SetLike.ext_iff.mp (pow_one (ExteriorAlgebra.ι K).range) _).mp hw1)
        simpa only [AlgHom.comp_apply, ExteriorAlgebra.map_apply_ι] using hι v) hw
  have hA := hside (inl K A _) 1 _ u.2 fun _ => by
    simp only [tsC2AlgHom_ι, inl_apply, _root_.map_zero, add_zero]
    exact ⟨Submodule.mem_sup_right ⟨_, rfl⟩, rfl⟩
  have hB := hside (inr K A _) 3 _ v.2 fun _ => by
    simp only [tsC2AlgHom_ι, inr_apply, _root_.map_zero, zero_add]
    exact ⟨Submodule.mem_sup_right ⟨_, rfl⟩, rfl⟩
  simp only [AlgHom.comp_apply] at hA hB
  refine Eq.subst (motive := P) (tsC2Hom_lof A j u v).symm ?_
  refine ⟨Eq.subst (motive := fun n => _ ∈ Ver3Alg.ver3DegPiece _ _ n)
    (show _ = a by omega) (Ver3Alg.mul_mem_ver3DegPiece _ _ hA.1 hB.1), ?_⟩
  by_cases hj : j.1 % 2 = 0
  · exact ⟨fun _ => by simp [hA.2.1 (by omega), hB.2.1 hj],
      fun _ => by simp [hA.2.2 (by omega), hB.2.1 hj]⟩
  · exact ⟨fun _ => by simp [hA.2.2 (by omega), hB.2.2 (by omega)],
      fun _ => by simp [hA.2.1 (by omega), hB.2.2 (by omega)]⟩

private noncomputable def tsC2System (K : Type u) [Field K] [CharP K 3] :
    Ver3KunnethSystem (tsS K) 2 where
  H A _ _ a := ⟨TruncSymC2Model K A a⟩
  map a f := truncSymC2ModelMap a f
  map_id {A} _ _ a := by simp [truncSymC2ModelMap, frobTwistMap_id, WeightedTensor.map_id]
  map_comp {A B C} _ _ _ _ _ _ a g f := LinearMap.ext fun x => by
    simp only [truncSymC2ModelMap, frobTwistMap_comp, WeightedTensor.map_comp, LinearMap.comp_apply]
  prodEquiv A₁ A₂ _ _ _ _ a :=
    (WeightedTensor.equiv 3 a (.refl K _) (frobTwistProdEquiv K (n := 3) (by decide)
      (char3_choose_zero (K := K)))).trans
      (WeightedTensor.prodEquiv A₁ A₂ (frobTwist K A₁ 3) (frobTwist K A₂ 3) (by decide) a)
  hom A _ _ a := tsC2Hom K A a
  hmem A _ _ a z := (tsC2Hom_mem_and_pure A a z).1
  hnat {A B} _ _ _ _ f a z := (AlgHom.congr_fun (tsC2AlgHom_nat f) _).trans <|
    congrArg (tsC2AlgHom K B) (LinearMap.congr_fun (WeightedTensor.toExteriorAlg_natural 3 a f _) z)
  hprod A₁ A₂ _ _ _ _ a k x y := by
    let eF := frobTwistProdEquiv K (M := A₁) (N := A₂) (n := 3) (by decide) char3_choose_zero
    let g := (LinearMap.id (M := A₁ × A₂)).prodMap eF.symm.toLinearMap
    have hSide {C : Type u} [AddCommGroup C] [Module K C] (iA : C →ₗ[K] A₁ × A₂)
        (iF : frobTwist K C 3 →ₗ[K] frobTwist K A₁ 3 × frobTwist K A₂ 3)
        (hi : ∀ v, eF (frobTwistMap K 3 iA (frobTwistPow K C 3 v)) = iF (frobTwistPow K C 3 v))
        (z : ExteriorAlgebra K (C × frobTwist K C 3)) :
        tsC2AlgHom K (A₁ × A₂) (ExteriorAlgebra.map g (ExteriorAlgebra.map (iA.prodMap iF) z)) =
          ver3AlgMap (tsS K) 2 iA (tsC2AlgHom K C z) := by
      have hfg : g ∘ₗ iA.prodMap iF = iA.prodMap (frobTwistMap K 3 iA) := by
        refine LinearMap.ext fun ⟨_, w⟩ => Prod.ext rfl (eF.injective ?_)
        change eF (eF.symm (iF w)) = eF (frobTwistMap K 3 iA w)
        exact (eF.apply_symm_apply _).trans (LinearMap.congr_fun (frobTwist_linearMap_ext K
          (g₁ := eF.toLinearMap ∘ₗ frobTwistMap K 3 iA) (g₂ := iF) hi) w).symm
      exact (congrArg (tsC2AlgHom K (A₁ × A₂)) <| (AlgHom.comp_apply _ _ z).symm.trans <|
        (AlgHom.congr_fun (ExteriorAlgebra.map_comp_map (iA.prodMap iF) g) z).trans <|
          congrArg (fun T => ExteriorAlgebra.map T z) hfg).trans
        (AlgHom.congr_fun (tsC2AlgHom_nat iA) z).symm
    have h0 {C : Type u} [AddCommGroup C] [Module K C] : frobTwistPow K C 3 0 = 0 :=
      Subtype.ext <| Subtype.ext <| by simp [frobTwistPow]
    change tsC2AlgHom K (A₁ × A₂) (WeightedTensor.toExteriorAlg 3 _ _ a
      (WeightedTensor.map 3 a LinearMap.id eF.symm.toLinearMap _)) =
      ver3AlgMap (tsS K) 2 (inl K A₁ A₂) (tsC2AlgHom K A₁ _) *
      ver3AlgMap (tsS K) 2 (inr K A₁ A₂) (tsC2AlgHom K A₂ _)
    exact ((congrArg (tsC2AlgHom K (A₁ × A₂)) (WeightedTensor.toExteriorAlg_map_prodEquiv_symm A₁ A₂
      (frobTwist K A₁ 3) (frobTwist K A₂ 3) (LinearMap.id (M := A₁ × A₂)) eF.symm.toLinearMap
      (by decide) a k x y)).trans ((tsC2AlgHom K (A₁ × A₂)).map_mul _ _)).trans <| congrArg₂ (· * ·)
        (hSide (inl K A₁ A₂) (inl K _ _) (fun v => (congrArg eF (frobTwistMap_pow K 3 _ v)).trans <|
          (frobTwistProdEquiv_pow K (by decide) _ v 0).trans (Prod.ext rfl h0)) _)
        (hSide (inr K A₁ A₂) (inr K _ _) (fun v => (congrArg eF (frobTwistMap_pow K 3 _ v)).trans <|
          (frobTwistProdEquiv_pow K (by decide) _ 0 v).trans (Prod.ext h0 rfl)) _)

private theorem tsC2_fin1_ver3_finrank (a : ℕ) :
    Module.finrank K (Ver3 (ver3ShiftDeg (tsS K) 2 (Fin 1 → K) a)) =
      if a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 then 1 else 0 := by
  have := (tsS K).toGradedExpAlg.finite (Fin 2 → K) a
  refine (Ver3.equiv ((tsS K).toGradedExpAlg.mapEquiv a (fin1TensorTwoEquiv K))
    (fin1Ver3Shift_intertwine (tsS K) a)).finrank_eq.trans ?_
  have hf (k) (hk : k < 2) :
      Module.finrank K (BottomLayer ((tsS K).toGradedExpAlg.map a (JordanBlock.unip K 2) - 1) k) =
      if a = k ∨ a = 4 - k then 1 else 0 :=
    finrank_bottomLayer_truncSym_jordanTwo (p := 3) (by decide) (CharP.cast_eq_zero K 3) hk
  rw [Module.finrank_prod, hf 0 (by decide), hf 1 (by decide)]
  split_ifs <;> omega

private theorem tsC2_fin1_z4 :
    Module.finrank K ((tsS K).piece ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 4) = 1 ∧
      ∃ (z : (tsS K).piece ((Fin 1 → K) ⊗[K] (Fin 2 → K)) 4), z ≠ 0 ∧ ∃ hk,
        ver3OddDegOneGen (tsS K) (Fin 1 → K) (Pi.single 0 1) *
            Ver3Alg.ofOddDeg ((tsS K).piece _) (ver3Preserves (tsS K) _) 3
              (BottomLayer.map (truncSymDegP_mk_intertwine 3 3 (Pi.single 0 1 : Fin 1 → K)
                (JordanBlock.shift K 2)) 1 (xy2Layer K)) =
          Ver3Alg.ofEvenDeg ((tsS K).piece ((Fin 1 → K) ⊗[K] (Fin 2 → K)))
            (ver3Preserves (tsS K) _) 4 (Submodule.Quotient.mk ⟨z, hk⟩) := by
  let mk0 := TensorProduct.mk K (Fin 1 → K) (Fin 2 → K) (Pi.single 0 1)
  let h3 := ts_xy2_mem (K := K)
  refine (tsC2_fin1_z4_arith (K := K)).elim fun z hz => ?_
  have h4 : Fintype.card (Fin 2) * (3 - 1) = 4 := by decide
  refine ⟨(mapDegEquiv 3 (fin1TensorTwoEquiv K) 4).finrank_eq.trans <|
      (h4 ▸ (topEquivOfBasis (R := K) (n := 3) (by decide) (char3_choose_zero (K := K))
        (Pi.basisFun K (Fin 2))).finrank_eq).trans (Module.finrank_self K), z, hz.1, ?_⟩
  have hstep (w : homogeneousSubmodule K 3 (Fin 2 → K) 3) :
      ver3ShiftDeg (tsS K) 2 (Fin 1 → K) 3 (mapDeg K 3 mk0 3 w : (tsS K).piece _ 3) =
        mapDeg K 3 mk0 3 ((mapDeg K 3 (JordanBlock.unip K 2) 3 - 1) w) :=
    (LinearMap.congr_fun (truncSymDegP_mk_intertwine 3 3 _ (JordanBlock.shift K 2)) w).symm
  have hy2 := (hstep ⟨_, h3.choose_spec.choose⟩).trans
    (congrArg (mapDeg K 3 mk0 3) h3.choose_spec.choose_spec.2)
  have h1s (k) := ver3ShiftDeg_one_single (tsS K) (Pi.single 0 1 : Fin 1 → K) k
  have ha := Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ((h1s 1).trans (by simp)),
    LinearMap.mem_range.mpr ⟨_, pow_one (ver3ShiftDeg (tsS K) 2 (Fin 1 → K) 1) ▸
      (h1s 0).trans (by simp)⟩⟩
  have hb := Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ((hstep _).trans
      ((congrArg (mapDeg K 3 mk0 3) h3.choose_spec.choose_spec.1).trans (_root_.map_zero _))),
    LinearMap.mem_range.mpr ⟨_, pow_one (ver3ShiftDeg (tsS K) 2 (Fin 1 → K) 3) ▸ hy2⟩⟩
  refine (ver3Alg_ofOddDeg_mul_ofOddDeg_mk (ver3Preserves (tsS K) _) (ha := ha) (hb := hb)
    ((h1s 0).trans (by simp)) hy2 z ((congrArg₂ (· - ·) (congrArg₂ (· * ·) (tsS_oneEquiv_coe K _)
      rfl) (congrArg₂ (· * ·) (tsS_oneEquiv_coe K _) rfl)).trans hz.2)).imp fun hk heq => ?_
  exact (congrArg₂ (· * ·) (congrArg _ (congrArg Submodule.Quotient.mk (Subtype.ext rfl)))
    (congrArg _ (congrArg Submodule.Quotient.mk (Subtype.ext rfl)))).trans heq

private theorem tsC2_bij_zero (V : Type u) [AddCommGroup V] [Module K V] :
    Function.Bijective (ver3AlgProj (tsS K) 2 V 0 ∘ₗ tsC2Hom K V 0) :=
  ver3_bij_zero_of_one (tsS K) _ (WeightedTensor.finrank_zero 3)
    (WeightedTensor.lof ⟨0, by decide⟩ (⟨1, SetLike.one_mem_graded (fun i => ⋀[K]^i _)⟩ ⊗ₜ[K]
      ⟨1, SetLike.one_mem_graded (fun i => ⋀[K]^i _)⟩))
    ((tsC2Hom_lof V _ _ _).trans (by simp only [map_one, mul_one]))

private theorem tsC2_bij_fin1 (m : ℕ) :
    Function.Bijective (ver3AlgProj (tsS K) 2 (Fin 1 → K) m ∘ₗ tsC2Hom K (Fin 1 → K) m) := by
  let one (V : Type u) [AddCommGroup V] [Module K V] : ⋀[K]^0 V :=
    ⟨1, SetLike.one_mem_graded (fun i => ⋀[K]^i V)⟩
  let ι1 {V : Type u} [AddCommGroup V] [Module K V] (v : V) : ⋀[K]^1 V :=
    ⟨ExteriorAlgebra.ι K v, ExteriorAlgebra.ι_mem_exteriorPower_one K v⟩
  have hfr1 : Module.finrank K (Fin 1 → K) = 1 := Module.finrank_fin_fun K
  have hfrF : Module.finrank K (frobTwist K (Fin 1 → K) 3) = 1 := by
    simp [finrank_frobTwist K (n := 3) (by decide) (char3_choose_zero (K := K))]
  have h34 (hm3 : 3 ≤ m) (hm4 : m ≤ 4) : Module.finrank K (TruncSymC2Model K (Fin 1 → K) m) = 1 :=
    WeightedTensor.finrank_single_of_finrank_one hfr1 hfrF ⟨1, by omega⟩
      ⟨by dsimp; omega, le_rfl⟩ fun j hne =>
        Or.inl (by have := j.isLt; have : j.1 ≠ 1 := Fin.val_ne_of_ne hne; omega)
  by_cases hm : m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4
  · have hdim := (tsC2_fin1_z4 (K := K)).1
    refine (tsC2_fin1_z4 (K := K)).2.elim fun z hz => hz.2.elim fun hk heq => ?_
    rcases hm with rfl | rfl | rfl | rfl
    · exact tsC2_bij_zero (Fin 1 → K)
    · exact ver3_bij_one_of_degOneGen (tsS K) _
        (WeightedTensor.finrank_single_of_finrank_one hfr1 hfrF ⟨0, by decide⟩
          ⟨by decide, by decide⟩ fun j hne => absurd (Fin.ext (by omega)) hne)
        (WeightedTensor.lof ⟨0, by decide⟩ (ι1 (Pi.single 0 1) ⊗ₜ[K] one _))
        ((tsC2Hom_lof (Fin 1 → K) _ _ _).trans (by
          simp only [one, ι1, ExteriorAlgebra.map_apply_ι, map_one, mul_one, tsC2AlgHom_ι,
            inl_apply, _root_.map_zero, add_zero]))
    · let q3 := BottomLayer.map (truncSymDegP_mk_intertwine 3 3 (Pi.single 0 1 : Fin 1 → K)
          (JordanBlock.shift K 2)) 1 (xy2Layer K)
      have hq3 : q3 ≠ 0 := fun hq0 => by
        have hmk0 := congrArg Prod.fst <| (ver3AlgProj_ofVer3 (tsS K) 2 _ 4 (_, 0)).symm.trans <|
          ((congrArg (ver3AlgProj (tsS K) 2 _ 4) (ver3AlgOfVer3_even (tsS K) _ 4 _)).symm.trans
            (congrArg _ (heq.symm.trans <| (congrArg (_ * ·) <| (congrArg _ hq0).trans
              (_root_.map_zero _)).trans (mul_zero _)))).trans (_root_.map_zero _)
        obtain ⟨w, hw⟩ := ((Submodule.Quotient.mk_eq_zero _).mp hmk0).2
        have := Module.finite_of_finrank_pos (hdim ▸ zero_lt_one)
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ((Submodule.eq_top_of_finrank_eq
          ((finrank_span_singleton hz.1).trans hdim.symm)).symm ▸ Submodule.mem_top (x := w))
        exact hz.1 (by simpa [pow_one, map_smul, LinearMap.mem_ker.mp hk.1] using hw.symm)
      let x3 : TruncSymC2Model K (Fin 1 → K) 3 :=
        WeightedTensor.lof ⟨1, by decide⟩ (one _ ⊗ₜ[K] ι1 (frobTwistPow K _ 3 (Pi.single 0 1)))
      have h3 : tsC2Hom K (Fin 1 → K) 3 x3 = genTS3 K _ (frobTwistPow K _ 3 (Pi.single 0 1)) :=
        (tsC2Hom_lof (Fin 1 → K) _ _ _).trans (by
          simp only [one, ι1, ExteriorAlgebra.map_apply_ι, map_one, one_mul, tsC2AlgHom_ι,
            inr_apply, _root_.map_zero, zero_add])
      exact bijective_of_ne_zero_finrank_one _ (h34 (by decide) (by decide))
        ((tsC2_fin1_ver3_finrank (K := K) 3).trans (ite_eq_left (by decide))) x3 fun h0 => hq3 <|
          (Ver3Alg.toOddDeg_ofOddDeg _ (ver3Preserves (tsS K) _) 3 q3).symm.trans <|
          (congrArg (Ver3Alg.toOddDeg (P := ver3AlgUnip (tsS K) 2 (Fin 1 → K)) _
            (ver3Preserves _ _) 3) (h3.trans (genTS3_pow (Fin 1 → K) (Pi.single 0 1)))).symm.trans
            (congrArg Prod.snd h0)
    · exact ver3_bij_even_of_finrank_one (tsS K) _ (h34 (by decide) (by decide)) hdim
        (ver3ShiftDeg_pow_three (tsS K) (by decide) _ 4) (WeightedTensor.lof ⟨1, by decide⟩
          (ι1 (Pi.single 0 1) ⊗ₜ[K] ι1 (frobTwistPow K _ 3 (Pi.single 0 1)))) z hz.1
        ⟨hk, (((tsC2Hom_lof (Fin 1 → K) _ _ _).trans (by
          simp only [ι1, ExteriorAlgebra.map_apply_ι, tsC2AlgHom_ι, inl_apply, inr_apply,
            _root_.map_zero, add_zero, zero_add])).trans
          (congrArg (_ * ·) (genTS3_pow (Fin 1 → K) (Pi.single 0 1)))).trans heq⟩
  · have : Subsingleton (TruncSymC2Model K (Fin 1 → K) m) :=
      WeightedTensor.subsingleton_of_finrank_lt fun j => by omega
    have : Module.Finite K ((tsS K).piece ((Fin 1 → K) ⊗[K] (Fin 2 → K)) m) :=
      (tsS K).toGradedExpAlg.finite _ m
    have : Subsingleton (Ver3 (ver3ShiftDeg (tsS K) 2 (Fin 1 → K) m)) :=
      Module.finrank_zero_iff.mp ((tsC2_fin1_ver3_finrank m).trans (ite_eq_right hm))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

private theorem tsC2_bij (A : Type u) [AddCommGroup A] [Module K A] [Module.Finite K A] (a : ℕ) :
    (tsC2System K).BijAt A a := by
  have : Subsingleton ((Fin 0 → K) ⊗[K] (Fin 2 → K)) :=
    Module.finrank_zero_iff (R := K).mp (by simp [Module.finrank_tensorProduct])
  refine (tsC2System K).bijective_of_finOne (by decide)
    (fun m => Nat.casesOn m (tsC2_bij_zero (Fin 0 → K)) fun n => by
      have : Subsingleton ((tsC2System K).H (Fin 0 → K) (n + 1)) :=
        WeightedTensor.subsingleton_of_finrank_lt fun j => by
          rw [finrank_frobTwist K (by decide) (char3_choose_zero (K := K)), Module.finrank_fin_fun]
          omega
      have : Subsingleton ((tsS K).piece ((Fin 0 → K) ⊗[K] (Fin 2 → K)) (n + 1)) :=
        (tsS K).toGradedExpAlg.subsingleton_of_subsingleton_of_pos (Nat.succ_pos n)
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩)
    tsC2_bij_fin1 A a

private theorem tsC2_pure (A : Type u) [AddCommGroup A] [Module K A] (a : ℕ) :
    (tsC2System K).PureAt A a a :=
  ⟨fun h x => (tsC2Hom_mem_and_pure A a x).2.1 h, fun h x => (tsC2Hom_mem_and_pure A a x).2.2 h⟩

variable [Module.Finite K A] [Module.Finite K B]

/-- Char-`3` `c = 2` isomorphism `⋀^*(A[1]) ⊗ ⋀^*(frobTwist A [3]) ≃ₗ BottomLayer S̄₃^*(A⊗J₂)`. -/
noncomputable def tsC2LayerEquiv (A : Type u) [AddCommGroup A] [Module K A] [Module.Finite K A]
    (a : ℕ) : TruncSymC2Model K A a ≃ₗ[K]
      BottomLayer (mapDeg K 3 (1 + (JordanBlock.shift K 2).lTensor A) a - 1) (a % 2) :=
  (tsC2System K).bottomLayerEquiv (A := A) a a (tsC2_bij A a) (tsC2_pure A a)

/-- Vanishing of the complementary `BottomLayer (1 - a % 2)` of `S̄₃^a(A ⊗ J₂)` in char `3`. -/
theorem subsingleton_tsC2_otherLayer (A : Type u) [AddCommGroup A] [Module K A] [Module.Finite K A]
    (a : ℕ) : Subsingleton (BottomLayer
      (mapDeg K 3 (1 + (JordanBlock.shift K 2).lTensor A) a - 1) (1 - a % 2)) :=
  (tsC2System K).subsingleton_otherLayer (A := A) a a (tsC2_bij A a) (tsC2_pure A a)

/-- Naturality of `tsC2LayerEquiv` for an arbitrary linear map `f : A →ₗ[K] B`. -/
theorem tsC2LayerEquiv_natural (f : A →ₗ[K] B) (a : ℕ) :
    BottomLayer.map (comm_truncSymDegP_lTensor_rTensor 3 a f (JordanBlock.shift K 2)) (a % 2) ∘ₗ
        (tsC2LayerEquiv (K := K) A a).toLinearMap =
      (tsC2LayerEquiv (K := K) B a).toLinearMap ∘ₗ truncSymC2ModelMap (R := K) a f :=
  (tsC2System K).bottomLayerEquiv_natural (A := A) (B := B) f a a
    (tsC2_bij A a) (tsC2_pure A a) (tsC2_bij B a) (tsC2_pure B a)

/-- Exact char-`3` `c = 2` truncated-symmetric layer-parity iff for arbitrary `g`. -/
theorem hasLayerParity_truncSym_tensor_two_char3_iff (g : Module.End K A) (a ε : ℕ) :
    HasLayerParity 3 (mapDeg K 3 (1 + (JordanBlock.shift K 2).lTensor A) a - 1)
        (mapDeg K 3 (g.rTensor (Fin 2 → K)) a) ε ↔
      HasParity 3 (truncSymC2ModelMap a g - 1) (ε + a % 2) :=
  (tsC2System K).hasLayerParity_iff g a a ε (tsC2_bij A a) (tsC2_pure A a)

end Ver3System

variable {A : Type u} [AddCommGroup A] [Module K A] [Module.Finite K A]

/-- Char-`3` `HasParity` transfer on `WeightedTensor K 3 A B a` for `B ≃ₗ[K] A` intertwining. -/
theorem hasParity_weightedTensor_char3 {B : Type u} [AddCommGroup B] [Module K B]
    {g : Module.End K A} {h : Module.End K B} (hg : IsNilpotent (g - 1))
    (eF : B ≃ₗ[K] A) (heF : eF.toLinearMap ∘ₗ h = g ∘ₗ eF.toLinearMap)
    {a δ : ℕ} (hpar : ∀ m ≤ a, HasParity 3 (exteriorPower.map m g - 1) (m * δ + 1)) :
    HasParity 3 (WeightedTensor.map 3 a g h - 1) (a * (δ + 1) + 1 + a % 2) := by
  have : Module.Finite K B := Module.Finite.equiv eF.symm
  rw [WeightedTensor.map_sub_one, hasParity_directSum_iff]
  have hN (m : ℕ) : IsNilpotent (exteriorPower.map m g - 1) := by
    have h1 := (exteriorExpAlg K).isNilpotent_map_one_add_sub_one Nat.prime_three
      (CharP.cast_eq_zero K 3) hg m
    rwa [add_comm 1 (g - 1), sub_add_cancel, exteriorExpAlg_map] at h1
  intro j
  have hgt : TensorProduct.map (exteriorPower.map (a - 3 * j.1) g) (exteriorPower.map j.1 h) - 1 =
      groupTensor (exteriorPower.map (a - 3 * j.1) g - 1) (exteriorPower.map j.1 h - 1) := by
    rw [← add_sub_cancel_left 1 (groupTensor _ _), one_add_groupTensor, add_comm 1 (_ - 1),
      sub_add_cancel, add_comm 1 (_ - 1), sub_add_cancel]
  let hej := (exteriorExpAlg K).mapEquiv j.1 eF
  have hIj : hej.toLinearMap ∘ₗ (exteriorPower.map j.1 h - 1) =
      (exteriorPower.map j.1 g - 1) ∘ₗ hej.toLinearMap :=
    intertwine_sub_one_iff.mpr <| by
      rw [← exteriorExpAlg_map j.1 h, ← exteriorExpAlg_map j.1 g]
      exact ((exteriorExpAlg K).map_comp j.1 eF.toLinearMap h).symm.trans <|
        (congrArg _ heF).trans ((exteriorExpAlg K).map_comp j.1 g eF.toLinearMap)
  exact hgt.symm ▸ (hasParity_groupTensor (p := 3) (hN _)
    ((isNilpotent_iff_of_equiv hej hIj).mpr (hN _)) (hpar (a - 3 * j.1) (by omega))
    ((hasParity_iff_of_equiv hej hIj).mpr (hpar j.1 (by omega)))).congr_mod <| by
      have : a * (δ + 1) = (a - 3 * j.1) * δ + 3 * (j.1 * δ) + a := by
        rw [← mul_assoc, ← add_mul, Nat.sub_add_cancel (by omega), mul_add, mul_one]
      omega

/-- Char-`3` `c = 2` truncated-symmetric `HasLayerParity` transfer from exterior parity. -/
theorem hasLayerParity_truncSym_tensor_two_char3 {g : Module.End K A} (hg : IsNilpotent (g - 1))
    {a δ : ℕ} (hpar : ∀ m ≤ a, HasParity 3 (exteriorPower.map m g - 1) (m * δ + 1)) :
    HasLayerParity 3 (mapDeg K 3 (1 + (JordanBlock.shift K 2).lTensor A) a - 1)
      (mapDeg K 3 (g.rTensor (Fin 2 → K)) a) (a * (δ + 1) + 1) :=
  (hasLayerParity_truncSym_tensor_two_char3_iff g a _).mpr <|
    (exists_equiv_frobTwistMap_of_isNilpotent (K := K) (n := 3) (by decide)
      (char3_choose_zero (K := K)) hg).elim fun eF heF => by
    have hfg := frobTwistMap_one_add_sub_one (R := K) (n := 3) (by decide) char3_choose_zero (g - 1)
    rw [add_comm 1 (g - 1), sub_add_cancel] at hfg
    exact hasParity_weightedTensor_char3 hg eF (intertwine_sub_one_iff.mp (hfg.symm ▸ heF)) hpar

end TruncSymC2

end Core
