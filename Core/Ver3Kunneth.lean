/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExpAlgInstances
import Core.ParityClosure
import Core.Ver3Engine
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Generic `Ver₃` Künneth Product-Induction Engine
Ring-level `Ver₃` monoidal/direct-sum assembly (`[Ring R]` / `[CommRing R] [CharP R 3]`), bundled
functorial `Core.Ver3KunnethSystem` with arbitrary-parity (`p % 2`) `BottomLayer`/`HasLayerParity`
extraction, and `Core.Ver3KunnethSystem.bijective_of_finOne` (`c ≤ 3`). -/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u v w

/-- Prefer `Ver3Alg.instAddCommGroup.toAddCommMonoid` over `Ring.toSemiring` on `Ver3Alg`. -/
instance (priority := high) ver3AlgAddCommMonoid {R : Type*} [CommRing R] {A : Type*} [Ring A]
    [Algebra R A] {P : A →ₐ[R] A} : AddCommMonoid (Ver3Alg R P) :=
  Ver3Alg.instAddCommGroup.toAddCommMonoid

section RingVer3

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Linear equivalence on `Ver3` induced by an intertwining linear equivalence. -/
def Ver3.equiv {D₁ : Module.End R M} {D₂ : Module.End R N} (e : M ≃ₗ[R] N)
    (he : e.toLinearMap ∘ₗ D₁ = D₂ ∘ₗ e.toLinearMap) : Ver3 D₁ ≃ₗ[R] Ver3 D₂ :=
  (BottomLayer.equiv e he 0).prodCongr (BottomLayer.equiv e he 1)

/-- Select the `q`-th component (`q < 2`) of `Ver3 D`. -/
def ver3Comp (D : Module.End R M) : (q : ℕ) → q < 2 → Ver3 D →ₗ[R] BottomLayer D q
  | 0, _ => fst R _ _ | 1, _ => snd R _ _ | _ + 2, h => absurd h (by omega)

theorem ver3Comp_natural {D_M : Module.End R M} {D_N : Module.End R N} {f : M →ₗ[R] N}
    (hf : f ∘ₗ D_M = D_N ∘ₗ f) : ∀ (q : ℕ) (hq : q < 2),
    BottomLayer.map hf q ∘ₗ ver3Comp D_M q hq = ver3Comp D_N q hq ∘ₗ Ver3.map hf
  | 0, _ => rfl | 1, _ => rfl | _ + 2, h => absurd h (by omega)

/-- Extract `BottomLayer q` bijectivity and `Subsingleton (BottomLayer (1 - q))` for `q < 2`. -/
theorem ver3_extract_mod2 {D : Module.End R M} {φ : N →ₗ[R] Ver3 D}
    (hbij : Function.Bijective φ) : ∀ (q : ℕ) (hq : q < 2),
    ((q = 0 → ∀ x, (φ x).2 = 0) ∧ (q = 1 → ∀ x, (φ x).1 = 0)) →
    Function.Bijective (ver3Comp D q hq ∘ₗ φ) ∧ Subsingleton (BottomLayer D (1 - q))
  | 0, _, hkill =>
    have hsub : Subsingleton (BottomLayer D 1) := subsingleton_of_forall_eq 0 fun y =>
      let ⟨x, hx⟩ := hbij.2 (0, y); (congrArg Prod.snd hx).symm.trans (hkill.1 rfl x)
    ⟨⟨fun _ _ h => hbij.1 (Prod.ext h (hsub.elim _ _)), fun a =>
      let ⟨x, hx⟩ := hbij.2 (a, 0); ⟨x, congrArg Prod.fst hx⟩⟩, hsub⟩
  | 1, _, hkill =>
    have hsub : Subsingleton (BottomLayer D 0) := subsingleton_of_forall_eq 0 fun y =>
      let ⟨x, hx⟩ := hbij.2 (y, 0); (congrArg Prod.fst hx).symm.trans (hkill.2 rfl x)
    ⟨⟨fun _ _ h => hbij.1 (Prod.ext (hsub.elim _ _) h), fun b =>
      let ⟨x, hx⟩ := hbij.2 (0, b); ⟨x, congrArg Prod.snd hx⟩⟩, hsub⟩
  | _ + 2, h, _ => absurd h (by omega)

variable {ι : Type*} {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]

/-- Ring-level equivalence `((⨁ i, F i) × (⨁ i, G i)) ≃ₗ[R] ⨁ i, F i × G i`. -/
noncomputable def directSumProdEquiv [DecidableEq ι] :
    ((⨁ i, F i) × (⨁ i, G i)) ≃ₗ[R] ⨁ i, F i × G i :=
  LinearEquiv.ofLinearMap
    ((DirectSum.lmap fun i => inl R (F i) (G i)).coprod (DirectSum.lmap fun i => inr R (F i) (G i)))
    ((DirectSum.lmap fun i => fst R (F i) (G i)).prod (DirectSum.lmap fun i => snd R (F i) (G i)))
    (DirectSum.linearMap_ext R fun _ => LinearMap.ext fun ⟨_, _⟩ => by
      simp [DirectSum.lmap_lof, ← map_add])
    (by
      rw [LinearMap.comp_coprod]
      refine (congrArg₂ coprod ?_ ?_ : _ = (inl R _ _).coprod (inr R _ _)).trans
        (LinearMap.ext fun ⟨_, _⟩ => Prod.ext (add_zero _) (zero_add _)) <;>
        exact DirectSum.linearMap_ext R fun _ =>
          LinearMap.ext fun _ => by simp [DirectSum.lmap_lof])

/-- Componentwise bijective `DirectSum.lmap` is bijective over arbitrary `[Ring R]`. -/
theorem directSum_lmap_bijective (f : ∀ i, F i →ₗ[R] G i)
    (hf : ∀ i, Function.Bijective (f i)) : Function.Bijective (DirectSum.lmap f) := by
  classical
  exact (LinearEquiv.ofLinearMap (DirectSum.lmap f)
    (DirectSum.lmap fun i => (LinearEquiv.ofBijective (f i) (hf i)).symm.toLinearMap)
    (DirectSum.linearMap_ext R fun _ => LinearMap.ext fun _ => by simp [DirectSum.lmap_lof])
    (DirectSum.linearMap_ext R fun _ => LinearMap.ext fun _ => by simp [DirectSum.lmap_lof]) :
      (⨁ i, F i) ≃ₗ[R] (⨁ i, G i)).bijective

variable [DecidableEq ι] {D : Module.End R M} {D_F : ∀ i, Module.End R (F i)}
  {e : M ≃ₗ[R] ⨁ i, F i} (he : e.toLinearMap ∘ₗ D = DirectSum.lmap D_F ∘ₗ e.toLinearMap)

include he in
/-- Intertwining of `e.symm ∘ₗ DirectSum.lof` induced by `e : M ≃ₗ[R] ⨁ i, F i`. -/
theorem directSum_symm_lof_intertwine (i : ι) :
    (e.symm.toLinearMap ∘ₗ DirectSum.lof R ι F i) ∘ₗ D_F i =
      D ∘ₗ (e.symm.toLinearMap ∘ₗ DirectSum.lof R ι F i) := by
  rw [comp_assoc, show DirectSum.lof R ι F i ∘ₗ D_F i = DirectSum.lmap D_F ∘ₗ DirectSum.lof R ι F i
    from LinearMap.ext fun _ => by simp [DirectSum.lmap_lof],
    ← comp_assoc, symm_comp_eq_comp_symm he, comp_assoc]

/-- Ring-level direct-sum `Ver₃` assembly bijectivity over `[Ring R]` and `[DecidableEq ι]`. -/
theorem ver3DirectSumAssemble_bijective (e : M ≃ₗ[R] ⨁ i, F i)
    (he : e.toLinearMap ∘ₗ D = DirectSum.lmap D_F ∘ₗ e.toLinearMap)
    (φ : ∀ i, G i →ₗ[R] Ver3 (D_F i)) (hφ : ∀ i, Function.Bijective (φ i)) :
    Function.Bijective (DirectSum.toModule R ι (Ver3 D) fun i =>
      Ver3.map (directSum_symm_lof_intertwine he i) ∘ₗ φ i) := by
  let hlof := directSum_symm_lof_intertwine he
  let eV := (Ver3.equiv e he).trans (((BottomLayer.directSumEquiv D_F 0).prodCongr
    (BottomLayer.directSumEquiv D_F 1)).trans (directSumProdEquiv (R := R)))
  have hfac : eV.toLinearMap ∘ₗ DirectSum.toModule R ι (Ver3 D)
      (fun i => Ver3.map (hlof i) ∘ₗ φ i) = DirectSum.lmap φ :=
    DirectSum.linearMap_ext R fun i => LinearMap.ext fun t => by
      have hl (q : ℕ) (w : BottomLayer (D_F i) q) : BottomLayer.directSumEquiv D_F q
          (BottomLayer.equiv e he q (BottomLayer.map (hlof i) q w)) = DirectSum.lof R ι _ i w :=
        (congrArg _ <| (BottomLayer.directSumEquiv_symm_lof D_F q i w).symm ▸ w.induction_on
          fun _ => congrArg Submodule.Quotient.mk <| Subtype.ext <| e.apply_symm_apply _).trans
          ((BottomLayer.directSumEquiv D_F q).apply_symm_apply _)
      refine (congrArg eV (DirectSum.toModule_lof R i t)).trans ?_
      change directSumProdEquiv (R := R) (BottomLayer.directSumEquiv D_F 0 (BottomLayer.equiv e he 0
        (BottomLayer.map (hlof i) 0 _)), BottomLayer.directSumEquiv D_F 1 (BottomLayer.equiv e he 1
        (BottomLayer.map (hlof i) 1 _))) = _
      rw [hl 0, hl 1]
      simp [directSumProdEquiv, DirectSum.lmap_lof, ← map_add]
  exact (Function.Bijective.of_comp_iff' eV.bijective _).mp
    ((show (eV : _ → _) ∘ _ = _ from funext fun x => LinearMap.congr_fun hfac x).symm ▸
      directSum_lmap_bijective φ hφ)

end RingVer3

section Ver3Mul

/-- Distributivity equivalence `((A₀ × A₁) ⊗ (B₀ × B₁)) ≃ₗ[R] ...` over `[CommRing R]`. -/
noncomputable def ver3TensorDistEquiv {R : Type*} [CommRing R] (A₀ A₁ B₀ B₁ : Type*)
    [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₀] [Module R B₀]
    [AddCommGroup B₁] [Module R B₁] : ((A₀ × A₁) ⊗[R] (B₀ × B₁)) ≃ₗ[R]
      (((A₀ ⊗[R] B₀) × (A₁ ⊗[R] B₁)) × ((A₀ ⊗[R] B₁) × (A₁ ⊗[R] B₀))) :=
  ((TensorProduct.prodLeft R R A₀ A₁ _).trans ((TensorProduct.prodRight R R A₀ B₀ B₁).prodCongr
    (TensorProduct.prodRight R R A₁ B₀ B₁))).trans
    (LinearEquiv.mk ⟨⟨fun p => ((p.1.1, p.2.2), (p.1.2, p.2.1)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
      (fun q => ((q.1.1, q.2.1), (q.2.2, q.1.2))) (fun _ => rfl) (fun _ => rfl))

variable {R : Type*} [CommRing R] [CharP R 3]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Ring-level monoidal product `Ver3 D_M ⊗ Ver3 D_N →ₗ[R] Ver3 (groupTensor D_M D_N)`. -/
noncomputable def ver3MulMap (D_M : Module.End R M) (D_N : Module.End R N) :
    Ver3 D_M ⊗[R] Ver3 D_N →ₗ[R] Ver3 (groupTensor D_M D_N) :=
  (Ver3.tensorMapEven D_M D_N).prodMap (Ver3.tensorMapOdd (isUnit_two_of_char3 R) D_M D_N) ∘ₗ
    (ver3TensorDistEquiv (R := R) _ _ _ _).toLinearMap

@[simp] theorem ver3MulMap_tmul (D_M : Module.End R M) (D_N : Module.End R N) :
    ∀ (x : Ver3 D_M) (y : Ver3 D_N), ver3MulMap D_M D_N (x ⊗ₜ[R] y) =
      (unipBilinLeft _ (IsUnipBilin.tensorMk D_M D_N) 0 (by simp) x.1 y.1 +
          unipBilin11 _ (IsUnipBilin.tensorMk D_M D_N) x.2 y.2,
        unipBilinLeft _ (IsUnipBilin.tensorMk D_M D_N) 1 (by simpa using isUnit_two_of_char3 R)
          x.1 y.2 + unipBilinRight _ (IsUnipBilin.tensorMk D_M D_N) 1
          (by simpa using isUnit_two_of_char3 R) x.2 y.1)
  | ⟨_, _⟩, ⟨_, _⟩ => by
    simp [ver3MulMap, ver3TensorDistEquiv, Ver3.tensorMapEven, Ver3.tensorMapOdd,
      TensorProduct.prodLeft_tmul, TensorProduct.prodRight_tmul]

/-- Abstract ring-level compatibility between multiplication in `Ver3Alg R P` and `ver3MulMap`. -/
theorem ver3Alg_mul_ofBottomLayer {M₁ M₂ M₁₂ A : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₁₂] [Module R M₁₂] [Ring A] [Algebra R A]
    {P : A →ₐ[R] A} {D₁ : Module.End R M₁} {D₂ : Module.End R M₂} {D₁₂ : Module.End R M₁₂}
    {j₁ : M₁ →ₗ[R] A} {j₂ : M₂ →ₗ[R] A} {j₁₂ : M₁₂ →ₗ[R] A} {g : M₁ ⊗[R] M₂ →ₗ[R] M₁₂}
    (hj₁ : j₁ ∘ₗ D₁ = (P.toLinearMap - 1) ∘ₗ j₁) (hj₂ : j₂ ∘ₗ D₂ = (P.toLinearMap - 1) ∘ₗ j₂)
    (hj₁₂ : j₁₂ ∘ₗ D₁₂ = (P.toLinearMap - 1) ∘ₗ j₁₂) (hg : g ∘ₗ groupTensor D₁ D₂ = D₁₂ ∘ₗ g)
    (hmul : ∀ u v, j₁₂ (g (u ⊗ₜ[R] v)) = j₁ u * j₂ v) (x : Ver3 D₁) (y : Ver3 D₂) :
    (⟨BottomLayer.map hj₁ 0 x.1, BottomLayer.map hj₁ 1 x.2⟩ : Ver3Alg R P) *
        ⟨BottomLayer.map hj₂ 0 y.1, BottomLayer.map hj₂ 1 y.2⟩ =
      ⟨BottomLayer.map hj₁₂ 0 (Ver3.map hg (ver3MulMap D₁ D₂ (x ⊗ₜ[R] y))).1,
       BottomLayer.map hj₁₂ 1 (Ver3.map hg (ver3MulMap D₁ D₂ (x ⊗ₜ[R] y))).2⟩ := by
  have hfg : (j₁₂ ∘ₗ g) ∘ₗ groupTensor D₁ D₂ = (P.toLinearMap - 1) ∘ₗ (j₁₂ ∘ₗ g) := by
    rw [comp_assoc, hg, ← comp_assoc, hj₁₂, comp_assoc]
  let hB := IsUnipBilin.tensorMk D₁ D₂; let hA := IsUnipBilin.algMul P
  let hu2 : IsUnit ((1 + 1 : ℕ) : R) := by simpa using isUnit_two_of_char3 R
  rw [ver3MulMap_tmul]
  exact Ver3Alg.ext
    ((Ver3Alg.mul_even _ _).trans <| ((congrArg₂ (· + ·)
      (unipBilinLeft_comp _ hB hA hj₁ hj₂ hfg hmul 0 (by simp) x.1 y.1).symm
      (unipBilin11_comp _ hB hA hj₁ hj₂ hfg hmul x.2 y.2).symm).trans (map_add _ _ _).symm).trans
      (LinearMap.congr_fun (BottomLayer.map_comp hg hj₁₂ hfg 0) _))
    ((Ver3Alg.mul_odd _ _).trans <| ((congrArg₂ (· + ·)
      (unipBilinLeft_comp _ hB hA hj₁ hj₂ hfg hmul 1 hu2 x.1 y.2).symm
      (unipBilinRight_comp _ hB hA hj₁ hj₂ hfg hmul 1 hu2 x.2 y.1).symm).trans
      (map_add _ _ _).symm).trans (LinearMap.congr_fun (BottomLayer.map_comp hg hj₁₂ hfg 1) _))

theorem ver3MulMap_bijective {K : Type u} [Field K] [CharP K 3] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {D_V : Module.End K V} {D_W : Module.End K W} (hV : D_V ^ 3 = 0)
    (hW : D_W ^ 3 = 0) : Function.Bijective (ver3MulMap D_V D_W) :=
  ((Ver3.tensorMap_bijective hV hW).1.prodMap (Ver3.tensorMap_bijective hV hW).2).comp
    (ver3TensorDistEquiv (R := K) _ _ _ _).bijective

end Ver3Mul

/-- Bundled `R`-module for fast typeclass search in functor APIs. -/
structure RMod (R : Type u) [Ring R] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]

instance (R : Type u) [Ring R] : CoeSort (RMod R) (Type u) := ⟨RMod.carrier⟩
attribute [instance] RMod.addCommGroup RMod.module

section ProductInduction

variable {R : Type u} [CommRing R] (S : SignedPrimGenAlg R) (c : ℕ)

attribute [local instance] SignedPrimGenAlg.ring SignedPrimGenAlg.algebra SignedPrimGenAlg.graded

theorem ver3Preserves {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) :
    GradedAlgebra.PreservesGrading (S.piece V) (S.piece W) (S.algMap f).toLinearMap :=
  S.preserves f

/-- Unipotent algebra automorphism `S.algMap (1 + J_c.lTensor A)` on `S.alg (A ⊗ J_c)`. -/
noncomputable abbrev ver3AlgUnip (A : Type u) [AddCommGroup A] [Module R A] :
    S.alg (A ⊗[R] (Fin c → R)) →ₐ[R] S.alg (A ⊗[R] (Fin c → R)) :=
  S.algMap (1 + (JordanBlock.shift R c).lTensor A)

/-- Degree-`a` unipotent shift `mapDeg (ver3AlgUnip S c A) a - 1` on `S.piece (A ⊗ J_c) a`. -/
noncomputable abbrev ver3ShiftDeg (A : Type u) [AddCommGroup A] [Module R A] (a : ℕ) :
    Module.End R (S.piece (A ⊗[R] (Fin c → R)) a) :=
  GradedAlgebra.mapDeg (S.piece _) (S.piece _) (ver3AlgUnip S c A).toLinearMap
    (ver3Preserves S _) a - 1

/-- Inclusion of `Ver3 (ver3ShiftDeg S c A a)` into `Ver3Alg R (ver3AlgUnip S c A)`. -/
noncomputable def ver3AlgOfVer3 (A : Type u) [AddCommGroup A] [Module R A] (a : ℕ) :
    Ver3 (ver3ShiftDeg S c A a) →ₗ[R] Ver3Alg R (ver3AlgUnip S c A) where
  toFun z := ⟨(Ver3Alg.ofEvenDeg (P := ver3AlgUnip S c A) (S.piece _) _ a z.1).even,
    (Ver3Alg.ofOddDeg (P := ver3AlgUnip S c A) (S.piece _) _ a z.2).odd⟩
  map_add' _ _ := Ver3Alg.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Ver3Alg.ext (map_smul _ _ _) (map_smul _ _ _)

/-- Degree-`a` `Ver₃` projection for `ver3AlgUnip S c A`. -/
noncomputable def ver3AlgProj (A : Type u) [AddCommGroup A] [Module R A] (a : ℕ) :
    Ver3Alg R (ver3AlgUnip S c A) →ₗ[R] Ver3 (ver3ShiftDeg S c A a) :=
  LinearMap.prod (Ver3Alg.toEvenDeg (P := ver3AlgUnip S c A) (S.piece _) (ver3Preserves S _) a)
    (Ver3Alg.toOddDeg (P := ver3AlgUnip S c A) (S.piece _) (ver3Preserves S _) a)

@[simp] theorem ver3AlgProj_ofVer3 (A : Type u) [AddCommGroup A] [Module R A] (a : ℕ) :
    ∀ x, ver3AlgProj S c A a (ver3AlgOfVer3 S c A a x) = x
  | ⟨_, _⟩ => Prod.ext (Ver3Alg.toEvenDeg_ofEvenDeg _ _ _ _) (Ver3Alg.toOddDeg_ofOddDeg _ _ _ _)

variable {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

theorem ver3AlgUnip_intertwine (f : A →ₗ[R] B) (x : S.alg (A ⊗[R] (Fin c → R))) :
    S.algMap (f.rTensor (Fin c → R)) (ver3AlgUnip S c A x) =
      ver3AlgUnip S c B (S.algMap (f.rTensor (Fin c → R)) x) := by
  rw [ver3AlgUnip, ver3AlgUnip, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← S.algMap_comp,
    ← S.algMap_comp, show f.rTensor (Fin c → R) ∘ₗ (1 + (JordanBlock.shift R c).lTensor A) =
      (1 + (JordanBlock.shift R c).lTensor B) ∘ₗ f.rTensor (Fin c → R) from
      TensorProduct.ext' fun _ _ => by simp]

theorem ver3ShiftDeg_intertwine (f : A →ₗ[R] B) (a : ℕ) :
    GradedAlgebra.mapDeg (S.piece _) (S.piece _) (S.algMap (f.rTensor (Fin c → R))).toLinearMap
        (ver3Preserves S _) a ∘ₗ ver3ShiftDeg S c A a =
      ver3ShiftDeg S c B a ∘ₗ GradedAlgebra.mapDeg (S.piece _) (S.piece _)
        (S.algMap (f.rTensor (Fin c → R))).toLinearMap (ver3Preserves S _) a :=
  intertwine_sub_one_iff.mpr (LinearMap.ext fun y => Subtype.ext (ver3AlgUnip_intertwine S c f y.1))

variable (A₁ A₂ : Type u) [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] (a : ℕ)

private noncomputable def prodSplitEquiv :
    S.piece ((A₁ × A₂) ⊗[R] (Fin c → R)) a ≃ₗ[R] ⨁ k : Fin (a + 1),
      S.piece (A₁ ⊗[R] (Fin c → R)) k.1 ⊗[R] S.piece (A₂ ⊗[R] (Fin c → R)) (a - k.1) :=
  (S.toGradedExpAlg.mapEquiv a (TensorProduct.prodLeft R R A₁ A₂ (Fin c → R))).trans
    ((S.prodSplit _ _).homogeneousEquiv a)

private theorem prodSplit_intertwine :
    (prodSplitEquiv S c A₁ A₂ a).toLinearMap ∘ₗ ver3ShiftDeg S c (A₁ × A₂) a =
      DirectSum.lmap (fun k : Fin (a + 1) =>
        groupTensor (ver3ShiftDeg S c A₁ k.1) (ver3ShiftDeg S c A₂ (a - k.1))) ∘ₗ
        (prodSplitEquiv S c A₁ A₂ a).toLinearMap :=
  trans_intertwine (S.toGradedExpAlg.map_intertwine_sub_one
      (TensorProduct.ext' fun ⟨_, _⟩ _ => by simp [TensorProduct.prodLeft_tmul]) a)
    (S.toGradedExpAlg.prodEquiv_intertwine_sub_one
      ((JordanBlock.shift R c).lTensor A₁) ((JordanBlock.shift R c).lTensor A₂) a)

private theorem prodSplit_symm_lof_tmul (k : Fin (a + 1))
    (x : S.piece (A₁ ⊗[R] (Fin c → R)) k.1) (y : S.piece (A₂ ⊗[R] (Fin c → R)) (a - k.1)) :
    ((prodSplitEquiv S c A₁ A₂ a).symm (DirectSum.lof R _ _ k (x ⊗ₜ[R] y)) : S.alg _) =
      S.algMap ((inl R A₁ A₂).rTensor _) x.1 * S.algMap ((inr R A₁ A₂).rTensor _) y.1 := by
  let eL := TensorProduct.prodLeft R R A₁ A₂ (Fin c → R)
  change S.algMap eL.symm.toLinearMap (((S.prodSplit _ _).homogeneousEquiv a).symm
    (DirectSum.lof R _ _ k (x ⊗ₜ[R] y)) : _) = _
  rw [GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
    GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul, (S.prodSplit _ _).symm_tmul, map_mul,
    S.prodSplit_inl, S.prodSplit_inr, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← S.algMap_comp, ← S.algMap_comp]
  congr 1 <;> exact congrArg (fun φ => S.algMap φ _)
    (TensorProduct.ext' fun _ _ => eL.injective (by simp [eL, TensorProduct.prodLeft_tmul]))

variable [CharP R 3]

theorem ver3ShiftDeg_pow_three {c : ℕ} (hc : c ≤ 3) (A : Type u) [AddCommGroup A] [Module R A]
    (a : ℕ) : ver3ShiftDeg S c A a ^ 3 = 0 :=
  S.toGradedExpAlg.map_one_add_sub_one_pow_eq_zero (by omega)
    (fun k hk0 hk3 => by interval_cases k <;> simpa using CharP.cast_eq_zero R 3)
    (by rw [lTensor_pow, JordanBlock.shift_pow_eq_zero_of_le R hc, LinearMap.lTensor_zero]) a

/-- Functorial algebra hom `Ver3Alg R (ver3AlgUnip S c A) →ₐ[R] Ver3Alg R (ver3AlgUnip S c B)`. -/
noncomputable def ver3AlgMap (f : A →ₗ[R] B) :
    Ver3Alg R (ver3AlgUnip S c A) →ₐ[R] Ver3Alg R (ver3AlgUnip S c B) :=
  Ver3Alg.map (S.algMap (f.rTensor (Fin c → R))) (ver3AlgUnip_intertwine S c f)

theorem ver3AlgProj_map (f : A →ₗ[R] B) (a : ℕ) (x : Ver3Alg R (ver3AlgUnip S c A)) :
    ver3AlgProj S c B a (ver3AlgMap S c f x) =
      Ver3.map (ver3ShiftDeg_intertwine S c f a) (ver3AlgProj S c A a x) :=
  Prod.ext (Ver3Alg.toEvenDeg_map _ _ _ _ _ (ver3AlgUnip_intertwine S c f) (ver3Preserves S _) a x)
    (Ver3Alg.toOddDeg_map _ _ _ _ _ (ver3AlgUnip_intertwine S c f) (ver3Preserves S _) a x)

private theorem ofVer3_ver3Mul (k : Fin (a + 1))
    (x : Ver3 (ver3ShiftDeg S c A₁ k.1)) (y : Ver3 (ver3ShiftDeg S c A₂ (a - k.1))) :
    ver3AlgMap S c (inl R A₁ A₂) (ver3AlgOfVer3 S c A₁ k.1 x) *
        ver3AlgMap S c (inr R A₁ A₂) (ver3AlgOfVer3 S c A₂ (a - k.1) y) =
      ver3AlgOfVer3 S c (A₁ × A₂) a
        (Ver3.map (directSum_symm_lof_intertwine (prodSplit_intertwine S c A₁ A₂ a) k)
          (ver3MulMap (ver3ShiftDeg S c A₁ k.1) (ver3ShiftDeg S c A₂ (a - k.1)) (x ⊗ₜ[R] y))) := by
  have hsub {M : Type u} [AddCommGroup M] [Module R M] (f : M →ₗ[R] A₁ × A₂) (j : ℕ) :
      ((S.algMap (f.rTensor _)).toLinearMap ∘ₗ (S.piece _ j).subtype) ∘ₗ ver3ShiftDeg S c M j =
        ((ver3AlgUnip S c (A₁ × A₂)).toLinearMap - 1) ∘ₗ _ :=
    intertwine_sub_one_iff.mpr (LinearMap.ext fun u => ver3AlgUnip_intertwine S c f u.1)
  have hmap {M : Type u} [AddCommGroup M] [Module R M] (f : M →ₗ[R] A₁ × A₂) (j : ℕ) (z) :
      ver3AlgMap S c f (ver3AlgOfVer3 S c M j z) =
        ⟨BottomLayer.map (hsub f j) 0 z.1, BottomLayer.map (hsub f j) 1 z.2⟩ :=
    have hf := (intertwine_sub_one_iff (f := (ver3AlgUnip S c M).toLinearMap)).mpr
      (LinearMap.ext (ver3AlgUnip_intertwine S c f))
    Ver3Alg.ext (LinearMap.congr_fun (BottomLayer.map_comp _ hf (hsub f j) 0).symm z.1)
      (LinearMap.congr_fun (BottomLayer.map_comp _ hf (hsub f j) 1).symm z.2)
  have hofV (hj : (S.piece _ a).subtype ∘ₗ ver3ShiftDeg S c (A₁ × A₂) a = _) (w) :
      ⟨BottomLayer.map hj 0 w.1, BottomLayer.map hj 1 w.2⟩ = ver3AlgOfVer3 S c (A₁ × A₂) a w := rfl
  exact (congrArg₂ (· * ·) (hmap _ _ x) (hmap _ _ y)).trans <| (ver3Alg_mul_ofBottomLayer
    (hsub _ k.1) (hsub _ (a - k.1)) (j₁₂ := (S.piece _ a).subtype) (intertwine_sub_one_iff.mpr <|
      LinearMap.ext fun _ => rfl) (directSum_symm_lof_intertwine (prodSplit_intertwine S c A₁ A₂ a)
        k) (prodSplit_symm_lof_tmul S c A₁ A₂ a k) x y).trans (hofV _ _)

private noncomputable def ver3ProdAssemble :
    (⨁ k : Fin (a + 1), Ver3 (ver3ShiftDeg S c A₁ k.1) ⊗[R]
      Ver3 (ver3ShiftDeg S c A₂ (a - k.1))) →ₗ[R] Ver3 (ver3ShiftDeg S c (A₁ × A₂) a) :=
  DirectSum.toModule R (Fin (a + 1)) _ fun k =>
    Ver3.map (directSum_symm_lof_intertwine (prodSplit_intertwine S c A₁ A₂ a) k) ∘ₗ
      ver3MulMap (ver3ShiftDeg S c A₁ k.1) (ver3ShiftDeg S c A₂ (a - k.1))

/-- Bundled ring-level functorial `Ver₃` Künneth product-induction system over `[CommRing R]`. -/
structure Ver3KunnethSystem {R : Type u} [CommRing R] [CharP R 3]
    (S : SignedPrimGenAlg R) (c : ℕ) where
  H : (A : Type u) → [AddCommGroup A] → [Module R A] → ℕ → RMod R
  map : ∀ {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (a : ℕ),
    (A →ₗ[R] B) → (H A a →ₗ[R] H B a)
  map_id : ∀ {A : Type u} [AddCommGroup A] [Module R A] (a : ℕ),
    map a (LinearMap.id : A →ₗ[R] A) = LinearMap.id
  map_comp : ∀ {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (a : ℕ) (g : B →ₗ[R] C) (f : A →ₗ[R] B),
    map a (g ∘ₗ f) = map a g ∘ₗ map a f
  prodEquiv : ∀ (A₁ A₂ : Type u) [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    (a : ℕ), H (A₁ × A₂) a ≃ₗ[R] ⨁ k : Fin (a + 1), H A₁ k.1 ⊗[R] H A₂ (a - k.1)
  hom : ∀ (A : Type u) [AddCommGroup A] [Module R A] (a : ℕ),
    H A a →ₗ[R] Ver3Alg R (ver3AlgUnip S c A)
  hmem : ∀ (A : Type u) [AddCommGroup A] [Module R A] (a : ℕ) (x : H A a),
    hom A a x ∈ Ver3Alg.ver3DegPiece (S.piece _) (ver3Preserves S _) a
  hnat : ∀ {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (a : ℕ) (x : H A a), ver3AlgMap S c f (hom A a x) = hom B a (map a f x)
  hprod : ∀ (A₁ A₂ : Type u) [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    (a : ℕ) (k : Fin (a + 1)) (x : H A₁ k.1) (y : H A₂ (a - k.1)),
    hom (A₁ × A₂) a ((prodEquiv A₁ A₂ a).symm (DirectSum.lof R _ _ k (x ⊗ₜ[R] y))) =
      ver3AlgMap S c (inl R A₁ A₂) (hom A₁ k.1 x) * ver3AlgMap S c (inr R A₁ A₂) (hom A₂ _ y)

namespace Ver3KunnethSystem

variable {S c} (sys : Ver3KunnethSystem S c)

/-- Bijectivity of `ver3AlgProj ∘ₗ sys.hom` at module `A` and degree `a`. -/
abbrev BijAt (A : Type u) [AddCommGroup A] [Module R A] (a : ℕ) : Prop :=
  Function.Bijective (ver3AlgProj S c A a ∘ₗ sys.hom A a)

/-- Pure parity `p % 2` predicate on `sys.hom A a`. -/
abbrev PureAt (A : Type u) [AddCommGroup A] [Module R A] (a p : ℕ) : Prop :=
  (p % 2 = 0 → ∀ x, (sys.hom A a x).odd = 0) ∧ (p % 2 = 1 → ∀ x, (sys.hom A a x).even = 0)

/-- Functorial linear equivalence on `sys.H _ a` induced by `e : A ≃ₗ[R] B`. -/
def equiv (a : ℕ) (e : A ≃ₗ[R] B) : sys.H A a ≃ₗ[R] sys.H B a :=
  LinearEquiv.ofLinearMap (sys.map a e.toLinearMap) (sys.map a e.symm.toLinearMap)
    (by rw [← sys.map_comp, e.comp_symm, sys.map_id])
    (by rw [← sys.map_comp, e.symm_comp, sys.map_id])

/-- Combined pure-parity extraction: `BottomLayer (p % 2)` bijectivity and other-layer vanishing. -/
theorem extract_mod2 (a p : ℕ) (hbij : sys.BijAt A a) (hpure : sys.PureAt A a p) :
    Function.Bijective (ver3Comp (ver3ShiftDeg S c A a) (p % 2) (Nat.mod_lt p two_pos) ∘ₗ
        (ver3AlgProj S c A a ∘ₗ sys.hom A a)) ∧
      Subsingleton (BottomLayer (ver3ShiftDeg S c A a) (1 - p % 2)) :=
  ver3_extract_mod2 hbij (p % 2) (Nat.mod_lt p two_pos)
    ⟨fun h0 x => by simp [ver3AlgProj, Ver3Alg.toOddDeg, hpure.1 h0 x],
     fun h1 x => by simp [ver3AlgProj, Ver3Alg.toEvenDeg, hpure.2 h1 x]⟩

/-- Ring-level `BottomLayer (p % 2)` equivalence extracted from a pure-parity bijection. -/
noncomputable def bottomLayerEquiv (a p : ℕ) (hbij : sys.BijAt A a) (hpure : sys.PureAt A a p) :
    sys.H A a ≃ₗ[R] BottomLayer (ver3ShiftDeg S c A a) (p % 2) :=
  LinearEquiv.ofBijective _ (sys.extract_mod2 a p hbij hpure).1

/-- Ring-level vanishing of the complementary `BottomLayer (1 - p % 2)`. -/
theorem subsingleton_otherLayer (a p : ℕ) (hbij : sys.BijAt A a) (hpure : sys.PureAt A a p) :
    Subsingleton (BottomLayer (ver3ShiftDeg S c A a) (1 - p % 2)) :=
  (sys.extract_mod2 a p hbij hpure).2

/-- Naturality of `bottomLayerEquiv` for an arbitrary linear map `f : A →ₗ[R] B`. -/
theorem bottomLayerEquiv_natural (f : A →ₗ[R] B) (a p : ℕ) (hbijA : sys.BijAt A a)
    (hpureA : sys.PureAt A a p) (hbijB : sys.BijAt B a) (hpureB : sys.PureAt B a p) :
    BottomLayer.map (ver3ShiftDeg_intertwine S c f a) (p % 2) ∘ₗ
        (sys.bottomLayerEquiv a p hbijA hpureA).toLinearMap =
      (sys.bottomLayerEquiv a p hbijB hpureB).toLinearMap ∘ₗ sys.map a f :=
  LinearMap.ext fun x => (LinearMap.congr_fun (ver3Comp_natural (ver3ShiftDeg_intertwine S c f a)
      (p % 2) (Nat.mod_lt p two_pos)) (ver3AlgProj S c A a (sys.hom A a x))).trans <|
    congrArg (ver3Comp (ver3ShiftDeg S c B a) (p % 2) (Nat.mod_lt p two_pos)) <|
      (ver3AlgProj_map S c f a (sys.hom A a x)).symm.trans <|
        congrArg (ver3AlgProj S c B a) (sys.hnat f a x)

/-- Exact ring-level `HasLayerParity 3` characterization for arbitrary `g : Module.End R A`. -/
theorem hasLayerParity_iff (g : Module.End R A) (a p ε : ℕ) (hbij : sys.BijAt A a)
    (hpure : sys.PureAt A a p) :
    HasLayerParity 3 (ver3ShiftDeg S c A a) (S.toGradedExpAlg.map a (g.rTensor (Fin c → R))) ε ↔
      HasParity 3 (sys.map a g - 1) (ε + p % 2) := by
  have : Nontrivial R := ⟨⟨0, 1, fun h => by
    have := (CharP.cast_eq_zero_iff R 3 1).mp (by simpa using h.symm); omega⟩⟩
  exact Module.End.hasLayerParity_iff_of_single_layer (j₀ := p % 2) (by omega)
    (ver3ShiftDeg_intertwine S c g a) (fun j hj1 hj3 hne => (show j - 1 = 1 - p % 2 by omega) ▸
      sys.subsingleton_otherLayer a p hbij hpure) (sys.bottomLayerEquiv a p hbij hpure).symm
    (symm_comp_eq_comp_symm (sys.bottomLayerEquiv_natural g a p hbij hpure hbij hpure).symm)

variable {K : Type u} [Field K] [CharP K 3] {S : SignedPrimGenAlg K} {c : ℕ}
  (sys : Ver3KunnethSystem S c) {A₁ A₂ : Type u} [AddCommGroup A₁] [Module K A₁]
  [Module.Finite K A₁] [AddCommGroup A₂] [Module K A₂] [Module.Finite K A₂]

private theorem ver3ProdAssemble_bijective (hc : c ≤ 3) (a : ℕ) :
    Function.Bijective (ver3ProdAssemble S c A₁ A₂ a) :=
  ver3DirectSumAssemble_bijective (prodSplitEquiv S c A₁ A₂ a) (prodSplit_intertwine S c A₁ A₂ a) _
    fun k =>
      have : Module.Finite K (S.piece _ k.1) := S.toGradedExpAlg.finite (A₁ ⊗[K] (Fin c → K)) k.1
      have : Module.Finite K (S.piece _ (a - k.1)) :=
        S.toGradedExpAlg.finite (A₂ ⊗[K] (Fin c → K)) (a - k.1)
      ver3MulMap_bijective (ver3ShiftDeg_pow_three S hc A₁ k.1)
        (ver3ShiftDeg_pow_three S hc A₂ (a - k.1))

private theorem bijective_prod (hc : c ≤ 3) (a : ℕ)
    (h₁ : ∀ j ≤ a, sys.BijAt A₁ j) (h₂ : ∀ j ≤ a, sys.BijAt A₂ j) : sys.BijAt (A₁ × A₂) a := by
  let g (k : Fin (a + 1)) := TensorProduct.map (ver3AlgProj S c A₁ k.1 ∘ₗ sys.hom A₁ k.1)
    (ver3AlgProj S c A₂ (a - k.1) ∘ₗ sys.hom A₂ (a - k.1))
  have hof {M : Type u} [AddCommGroup M] [Module K M] (j : ℕ) {u}
      (hu : u ∈ Ver3Alg.ver3DegPiece (S.piece _) (ver3Preserves S _) j) :
      ver3AlgOfVer3 S c M j (ver3AlgProj S c M j u) = u := (Ver3Alg.ext (add_zero _).symm
    (zero_add _).symm).trans (Ver3Alg.eq_ofEvenDeg_add_ofOddDeg _ _ hu).symm
  have heq : (ver3AlgProj S c (A₁ × A₂) a ∘ₗ sys.hom (A₁ × A₂) a) ∘ₗ
        (sys.prodEquiv A₁ A₂ a).symm.toLinearMap =
      ver3ProdAssemble S c A₁ A₂ a ∘ₗ DirectSum.lmap g :=
    DirectSum.linearMap_ext K fun k => TensorProduct.ext' fun x y =>
      (congrArg (ver3AlgProj S c (A₁ × A₂) a) <| (sys.hprod A₁ A₂ a k x y).trans <|
        (congrArg₂ (· * ·) (congrArg _ (hof k.1 (sys.hmem A₁ k.1 x)).symm) (congrArg _
          (hof (a - k.1) (sys.hmem A₂ (a - k.1) y)).symm)).trans (ofVer3_ver3Mul S c A₁ A₂ a k _ _))
      |>.trans <| (ver3AlgProj_ofVer3 S c (A₁ × A₂) a _).trans <| ((congrArg (ver3ProdAssemble S c
        A₁ A₂ a) (DirectSum.lmap_lof g k (x ⊗ₜ[K] y))).trans <| (DirectSum.toModule_lof K k _).trans
          (congrArg _ (TensorProduct.map_tmul _ _ x y))).symm
  exact (Function.Bijective.of_comp_iff _ (sys.prodEquiv A₁ A₂ a).symm.bijective).mp <| (show (
    (ver3AlgProj S c _ a ∘ₗ sys.hom _ a) : _ → _) ∘ _ = _ from funext fun z => LinearMap.congr_fun
      heq z).symm ▸ (ver3ProdAssemble_bijective (S := S) (A₁ := A₁) (A₂ := A₂) hc a).comp (
    directSum_lmap_bijective g fun k => (TensorProduct.congr (LinearEquiv.ofBijective _ (h₁ _ (
      Nat.lt_succ_iff.mp k.2))) (LinearEquiv.ofBijective _ (h₂ _ (Nat.sub_le _ _)))).bijective)

/-- Master `Ver₃` Künneth product-induction theorem (`Fin 0 → K`, `Fin 1 → K` ⇒ all finite `A`). -/
theorem bijective_of_finOne (hc : c ≤ 3) (h0 : ∀ a, sys.BijAt (Fin 0 → K) a)
    (h1 : ∀ a, sys.BijAt (Fin 1 → K) a)
    (A : Type u) [AddCommGroup A] [Module K A] [Module.Finite K A] (a : ℕ) : sys.BijAt A a := by
  have hEq {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
      (e : M ≃ₗ[K] N) (j : ℕ) (hN : sys.BijAt N j) : sys.BijAt M j :=
    let eS := S.toGradedExpAlg.mapEquiv j (e.rTensor (Fin c → K))
    let eL := Ver3.equiv eS (ver3ShiftDeg_intertwine S c e.toLinearMap j)
    (Function.Bijective.of_comp_iff' eL.bijective _).mp <| (funext fun x =>
      (Prod.ext (BottomLayer.equiv_apply eS (ver3ShiftDeg_intertwine S c e.toLinearMap j) 0 _)
        (BottomLayer.equiv_apply eS (ver3ShiftDeg_intertwine S c e.toLinearMap j) 1 _)).trans
        ((ver3AlgProj_map S c e.toLinearMap j (sys.hom M j x)).symm.trans
          (congrArg (ver3AlgProj S c N j) (sys.hnat e.toLinearMap j x))) :
      (eL : _ → _) ∘ _ = (ver3AlgProj S c N j ∘ₗ sys.hom N j) ∘ sys.equiv j e).symm ▸
      hN.comp (sys.equiv j e).bijective
  have hfin (n : ℕ) : ∀ a, sys.BijAt (Fin n → K) a :=
    Nat.rec (motive := fun n => ∀ a, sys.BijAt (Fin n → K) a) h0 (fun m ih a =>
      hEq (LinearEquiv.mk ⟨⟨fun f => (fun _ : Fin 1 => f 0, fun i => f i.succ), fun _ _ => rfl⟩,
        fun _ _ => rfl⟩ (fun p => Fin.cons (p.1 0) p.2) (fun _ => funext <| Fin.cases rfl fun _ =>
          rfl) (fun ⟨_, _⟩ => Prod.ext (funext fun i => congrArg _ (Fin.eq_zero i).symm) rfl) :
          (Fin (m + 1) → K) ≃ₗ[K] (Fin 1 → K) × (Fin m → K))
        a (sys.bijective_prod hc a (fun j _ => h1 j) fun j _ => ih j)) n
  exact hEq (Module.finBasis K A).equivFun a (hfin (Module.finrank K A) a)

end Ver3KunnethSystem

end ProductInduction

end Core
