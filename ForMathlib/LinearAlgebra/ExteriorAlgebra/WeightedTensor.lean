/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.ExteriorAlgebra.Comul
import ForMathlib.LinearAlgebra.ExteriorAlgebra.PoincareDuality

/-!
# Weighted Graded Tensor Product of Exterior Algebras

For any `[CommRing R]`, positive weight `0 < w`, and `R`-modules `A, B`, defines the weighted
degree-`a` graded tensor product

`WeightedTensor R w A B a := ⨁ j : Fin (a / w + 1), ↥(⋀[R]^(a - w * j.1) A) ⊗[R] ↥(⋀[R]^j.1 B)`

(modeling `⋀^*(A[1]) ⊗ ⋀^*(B[w])`), together with functorial `map`, `equiv`, canonical realization
`toExteriorAlg : WeightedTensor R w A B a →ₗ[R] ExteriorAlgebra R (A × B)`, Koszul-signed
exponential product splitting `prodEquiv`, multiplicativity `toExteriorAlg_prodEquiv_symm`, and
finite-dimensional vanishing / 1-dimensional `finrank` helpers.
-/

open LinearMap Module
open scoped DirectSum TensorProduct

namespace ExteriorAlgebra

universe u v

/-- Weighted degree-`a` graded tensor product `⨁_{w * j ≤ a} ⋀^{a - w * j}(A) ⊗ ⋀^j(B)`
modeling `⋀^*(A[1]) ⊗ ⋀^*(B[w])` over an arbitrary `[CommRing R]`. -/
abbrev WeightedTensor (R : Type u) [CommRing R] (w : ℕ)
    (A : Type v) [AddCommGroup A] [Module R A]
    (B : Type v) [AddCommGroup B] [Module R B] (a : ℕ) : Type (max u v) :=
  ⨁ j : Fin (a / w + 1), ↥(⋀[R]^(a - w * j.1) A) ⊗[R] ↥(⋀[R]^j.1 B)

namespace WeightedTensor

section Helpers

variable {R : Type u} [CommRing R]

private noncomputable def mulTensorLift {M₁ M₂ E : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [Ring E] [Algebra R E]
    (f₁ : M₁ →ₗ[R] E) (f₂ : M₂ →ₗ[R] E) : M₁ ⊗[R] M₂ →ₗ[R] E :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun x y => f₁ x * f₂ y)
    (fun _ _ _ => by rw [map_add, add_mul]) (fun _ _ _ => by rw [map_smul, smul_mul_assoc])
    (fun _ _ _ => by rw [map_add, mul_add]) (fun _ _ _ => by rw [map_smul, mul_smul_comm])

section DirectSumPair

variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {A : ι₁ → Type*} {B : ι₂ → Type*} {W : Type*}
  [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
  [∀ j, AddCommMonoid (B j)] [∀ j, Module R (B j)] [AddCommMonoid W] [Module R W]

private noncomputable def directSumPairLift (f : ∀ i j, A i →ₗ[R] B j →ₗ[R] W) :
    (⨁ i, A i) ⊗[R] (⨁ j, B j) →ₗ[R] W :=
  TensorProduct.lift <| DirectSum.toModule R _ _ fun i =>
    (DirectSum.toModule R _ _ fun j => (f i j).flip).flip

@[simp] private theorem directSumPairLift_lof_tmul (f : ∀ i j, A i →ₗ[R] B j →ₗ[R] W)
    (i : ι₁) (a : A i) (j : ι₂) (b : B j) :
    directSumPairLift f (DirectSum.lof R _ _ i a ⊗ₜ[R] DirectSum.lof R _ _ j b) = f i j a b := by
  simp [directSumPairLift]

end DirectSumPair

private theorem directSumPair_ext {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {P Q : ι₁ → Type*} {S T : ι₂ → Type*} {W : Type*}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    [∀ i, AddCommMonoid (Q i)] [∀ i, Module R (Q i)]
    [∀ j, AddCommMonoid (S j)] [∀ j, Module R (S j)]
    [∀ j, AddCommMonoid (T j)] [∀ j, Module R (T j)]
    [AddCommMonoid W] [Module R W]
    {f g : (⨁ i, P i ⊗[R] Q i) ⊗[R] (⨁ j, S j ⊗[R] T j) →ₗ[R] W}
    (h : ∀ i p q j s t,
      f (DirectSum.lof R _ _ i (p ⊗ₜ[R] q) ⊗ₜ[R] DirectSum.lof R _ _ j (s ⊗ₜ[R] t)) =
      g (DirectSum.lof R _ _ i (p ⊗ₜ[R] q) ⊗ₜ[R] DirectSum.lof R _ _ j (s ⊗ₜ[R] t))) :
    f = g :=
  TensorProduct.ext <| DirectSum.linearMap_ext R fun i => TensorProduct.ext <|
    LinearMap.ext fun p => LinearMap.ext fun q =>
      DirectSum.linearMap_ext R fun j => TensorProduct.ext' (h i p q j)

private def castExt {M : Type*} [AddCommGroup M] [Module R M] {m n : ℕ} (h : m = n) :
    ↥(⋀[R]^m M) ≃ₗ[R] ↥(⋀[R]^n M) :=
  LinearEquiv.ofEq _ _ (by subst h; rfl)

@[simp] private theorem castExt_val {M : Type*} [AddCommGroup M] [Module R M] {m n : ℕ} (h : m = n)
    (x : ↥(⋀[R]^m M)) : (castExt h x : ExteriorAlgebra R M) = x.1 := by
  subst h
  rfl

@[simp] private theorem castExt_self {M : Type*} [AddCommGroup M] [Module R M] {m : ℕ}
    (h : m = m) (x : ↥(⋀[R]^m M)) : castExt h x = x :=
  Subtype.ext (castExt_val h x)

@[simp] private theorem castExt_comp {M : Type*} [AddCommGroup M] [Module R M] {m n : ℕ}
    (h₁ : m = n) (h₂ : n = m) (x : ↥(⋀[R]^m M)) : castExt h₂ (castExt h₁ x) = x :=
  Subtype.ext ((castExt_val h₂ _).trans (castExt_val h₁ x))

private theorem sign_sq_smul {M : Type*} [AddCommMonoid M] [Module R M] (n : ℕ) (x : M) :
    (-1 : R) ^ n • ((-1 : R) ^ n • x) = x := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

private theorem lof_pair_tmul_eq {N : ℕ} {F G : ℕ → Type*}
    [∀ m, AddCommMonoid (F m)] [∀ m, Module R (F m)]
    [∀ m, AddCommMonoid (G m)] [∀ m, Module R (G m)]
    {m : ℕ} (hm : m < N) (j : Fin N) (h : m = j.1)
    {x : F m} {x' : F j.1} {y : G m} {y' : G j.1}
    (hx : HEq x x') (hy : HEq y y') :
    DirectSum.lof R (Fin N) (fun k => F k.1 ⊗[R] G k.1) ⟨m, hm⟩ (x ⊗ₜ[R] y) =
      DirectSum.lof R (Fin N) (fun k => F k.1 ⊗[R] G k.1) j (x' ⊗ₜ[R] y') := by
  cases j with
  | mk n hn =>
    subst h
    cases hx
    cases hy
    rfl

private theorem lof_ext_tmul_heq {M N' : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N'] [Module R N'] {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    {f₁ f₂ g₁ g₂ : ℕ → ℕ} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {i₁ : Fin N₁} {i₂ : Fin N₂} (hi : i₁.1 = i₂.1)
    {u₁ : ↥(⋀[R]^(f₁ i₁.1) M)} {u₂ : ↥(⋀[R]^(f₂ i₂.1) M)}
    {v₁ : ↥(⋀[R]^(g₁ i₁.1) N')} {v₂ : ↥(⋀[R]^(g₂ i₂.1) N')}
    (hu : (u₁ : ExteriorAlgebra R M) = u₂) (hv : (v₁ : ExteriorAlgebra R N') = v₂) :
    HEq (DirectSum.lof R (Fin N₁) (fun k => ↥(⋀[R]^(f₁ k.1) M) ⊗[R] ↥(⋀[R]^(g₁ k.1) N'))
          i₁ (u₁ ⊗ₜ[R] v₁))
        (DirectSum.lof R (Fin N₂) (fun k => ↥(⋀[R]^(f₂ k.1) M) ⊗[R] ↥(⋀[R]^(g₂ k.1) N'))
          i₂ (u₂ ⊗ₜ[R] v₂)) := by
  subst hN
  subst hf
  subst hg
  cases Fin.ext hi
  rw [Subtype.ext hu, Subtype.ext hv]

end Helpers

section Functor

variable {R : Type u} [CommRing R] {A A' A'' B B' B'' : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup A''] [Module R A'']
  [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] [AddCommGroup B''] [Module R B'']

/-- Canonical summand inclusion into `WeightedTensor R w A B a`. -/
noncomputable abbrev lof {w a : ℕ} (j : Fin (a / w + 1)) :
    ↥(⋀[R]^(a - w * j.1) A) ⊗[R] ↥(⋀[R]^j.1 B) →ₗ[R] WeightedTensor R w A B a :=
  DirectSum.lof R (Fin (a / w + 1))
    (fun j : Fin (a / w + 1) => ↥(⋀[R]^(a - w * j.1) A) ⊗[R] ↥(⋀[R]^j.1 B)) j

/-- Functorial action of `(f, g)` on `WeightedTensor R w A B a`. -/
noncomputable def map (w a : ℕ) (f : A →ₗ[R] A') (g : B →ₗ[R] B') :
    WeightedTensor R w A B a →ₗ[R] WeightedTensor R w A' B' a :=
  DirectSum.lmap fun j : Fin (a / w + 1) =>
    TensorProduct.map (exteriorPower.map (a - w * j.1) f) (exteriorPower.map j.1 g)

theorem map_sub_one (w a : ℕ) (f : Module.End R A) (g : Module.End R B) :
    map w a f g - 1 = DirectSum.lmap fun j : Fin (a / w + 1) =>
      TensorProduct.map (exteriorPower.map (a - w * j.1) f) (exteriorPower.map j.1 g) - 1 :=
  DirectSum.linearMap_ext R fun _ => TensorProduct.ext' fun _ _ => by simp [map]

theorem map_id (w a : ℕ) :
    map w a (LinearMap.id : A →ₗ[R] A) (LinearMap.id : B →ₗ[R] B) = LinearMap.id :=
  DirectSum.linearMap_ext R fun _ => TensorProduct.ext' fun _ _ => by
    simp [map, exteriorPower.map_id]

theorem map_comp (w a : ℕ) (f₂ : A' →ₗ[R] A'') (f₁ : A →ₗ[R] A')
    (g₂ : B' →ₗ[R] B'') (g₁ : B →ₗ[R] B') :
    map w a (f₂ ∘ₗ f₁) (g₂ ∘ₗ g₁) = map w a f₂ g₂ ∘ₗ map w a f₁ g₁ :=
  DirectSum.linearMap_ext R fun _ => TensorProduct.ext' fun _ _ => by
    simp [map, exteriorPower.map_comp]

/-- Functorial linear equivalence on `WeightedTensor R w A B a`. -/
noncomputable def equiv (w a : ℕ) (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') :
    WeightedTensor R w A B a ≃ₗ[R] WeightedTensor R w A' B' a :=
  LinearEquiv.ofLinearMap (map w a eA.toLinearMap eB.toLinearMap)
    (map w a eA.symm.toLinearMap eB.symm.toLinearMap)
    (by rw [← map_comp]; simp [map_id]) (by rw [← map_comp]; simp [map_id])

/-- Canonical linear realization `WeightedTensor R w A B a →ₗ[R] ExteriorAlgebra R (A × B)`. -/
noncomputable def toExteriorAlg (w : ℕ) (A B : Type v) [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (a : ℕ) :
    WeightedTensor R w A B a →ₗ[R] ExteriorAlgebra R (A × B) :=
  DirectSum.toModule R _ _ fun j =>
    mulTensorLift ((ExteriorAlgebra.map (inl R A B)).toLinearMap ∘ₗ (⋀[R]^(a - w * j.1) A).subtype)
      ((ExteriorAlgebra.map (inr R A B)).toLinearMap ∘ₗ (⋀[R]^j.1 B).subtype)

@[simp] theorem toExteriorAlg_lof_tmul (w a : ℕ) (j : Fin (a / w + 1))
    (u : ↥(⋀[R]^(a - w * j.1) A)) (v : ↥(⋀[R]^j.1 B)) :
    toExteriorAlg w A B a (DirectSum.lof R _ _ j (u ⊗ₜ[R] v)) =
      ExteriorAlgebra.map (inl R A B) u.1 * ExteriorAlgebra.map (inr R A B) v.1 := by
  simp [toExteriorAlg, mulTensorLift]

theorem toExteriorAlg_natural (w a : ℕ) (f : A →ₗ[R] A') (g : B →ₗ[R] B') :
    (ExteriorAlgebra.map (f.prodMap g)).toLinearMap ∘ₗ toExteriorAlg w A B a =
      toExteriorAlg w A' B' a ∘ₗ map w a f g :=
  DirectSum.linearMap_ext R fun _ => TensorProduct.ext' fun _ _ => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toExteriorAlg_lof_tmul, map,
      DirectSum.lmap_lof, TensorProduct.map_tmul, map_mul, exteriorPower.coe_map,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rw [show f.prodMap g ∘ₗ inl R A B = inl R A' B' ∘ₗ f from LinearMap.ext fun _ => by simp,
      show f.prodMap g ∘ₗ inr R A B = inr R A' B' ∘ₗ g from LinearMap.ext fun _ => by simp]

end Functor

section ProdSplitting

variable {R : Type u} [CommRing R] {w : ℕ} (A₁ A₂ B₁ B₂ : Type v)
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]

private theorem mul_le_of_lt_div_succ {a j : ℕ} (hj : j < a / w + 1) : w * j ≤ a :=
  le_trans (Nat.mul_le_mul_left w (Nat.le_of_lt_succ hj)) (Nat.mul_div_le a w)

private theorem lt_div_succ_of_mul_le {a j : ℕ} (hw : 0 < w) (h : w * j ≤ a) : j < a / w + 1 :=
  Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hw).mpr (mul_comm w j ▸ h))

private noncomputable def prodFwd (hw : 0 < w) (a : ℕ) :
    WeightedTensor R w (A₁ × A₂) (B₁ × B₂) a →ₗ[R]
      ⨁ k : Fin (a + 1), WeightedTensor R w A₁ B₁ k.1 ⊗[R] WeightedTensor R w A₂ B₂ (a - k.1) :=
  DirectSum.toModule R _ _ fun j =>
    (directSumPairLift fun (i₁ : Fin (a - w * j.1 + 1)) (j₁ : Fin (j.1 + 1)) =>
      have hwj : w * j.1 ≤ a := mul_le_of_lt_div_succ j.2
      have h1 : w * j₁.1 ≤ w * j.1 := Nat.mul_le_mul_left w (Nat.le_of_lt_succ j₁.2)
      have h2 : i₁.1 + w * j₁.1 ≤ a := by
        have := Nat.le_of_lt_succ i₁.2
        omega
      have h3 : w * (j.1 - j₁.1) ≤ a - (i₁.1 + w * j₁.1) := by
        rw [Nat.mul_sub]
        have := Nat.le_of_lt_succ i₁.2
        omega
      let kIdx : Fin (a + 1) := ⟨i₁.1 + w * j₁.1, Nat.lt_succ_of_le h2⟩
      let j1Idx : Fin (kIdx.1 / w + 1) := ⟨j₁.1, lt_div_succ_of_mul_le hw (Nat.le_add_left _ _)⟩
      let j2Idx : Fin ((a - kIdx.1) / w + 1) := ⟨j.1 - j₁.1, lt_div_succ_of_mul_le hw h3⟩
      let sw := TensorProduct.tensorTensorTensorComm R ↥(⋀[R]^i₁.1 A₁)
        ↥(⋀[R]^(a - w * j.1 - i₁.1) A₂) ↥(⋀[R]^j₁.1 B₁) ↥(⋀[R]^(j.1 - j₁.1) B₂)
      TensorProduct.curry <| (-1 : R) ^ (j₁.1 * (a - w * j.1 - i₁.1)) •
        (DirectSum.lof R (Fin (a + 1))
            (fun k => WeightedTensor R w A₁ B₁ k.1 ⊗[R] WeightedTensor R w A₂ B₂ (a - k.1)) kIdx ∘ₗ
          TensorProduct.map
            (DirectSum.lof R (Fin (kIdx.1 / w + 1))
                (fun j => ↥(⋀[R]^(kIdx.1 - w * j.1) A₁) ⊗[R] ↥(⋀[R]^j.1 B₁)) j1Idx ∘ₗ
              TensorProduct.map (castExt (m := i₁.1) (n := kIdx.1 - w * j1Idx.1)
                (by
                  change i₁.1 = i₁.1 + w * j₁.1 - w * j₁.1
                  omega)).toLinearMap LinearMap.id)
            (DirectSum.lof R (Fin ((a - kIdx.1) / w + 1))
                (fun j => ↥(⋀[R]^(a - kIdx.1 - w * j.1) A₂) ⊗[R] ↥(⋀[R]^j.1 B₂)) j2Idx ∘ₗ
              TensorProduct.map (castExt (m := a - w * j.1 - i₁.1)
                (n := a - kIdx.1 - w * j2Idx.1)
                (by
                  change a - w * j.1 - i₁.1 = a - (i₁.1 + w * j₁.1) - w * (j.1 - j₁.1)
                  rw [Nat.mul_sub]
                  omega)).toLinearMap LinearMap.id) ∘ₗ
          sw.toLinearMap)) ∘ₗ
      TensorProduct.map (prodHomogeneousEquiv R A₁ A₂ (a - w * j.1)).toLinearMap
        (prodHomogeneousEquiv R B₁ B₂ j.1).toLinearMap

private noncomputable def prodBwd (hw : 0 < w) (a : ℕ) :
    (⨁ k : Fin (a + 1), WeightedTensor R w A₁ B₁ k.1 ⊗[R] WeightedTensor R w A₂ B₂ (a - k.1)) →ₗ[R]
      WeightedTensor R w (A₁ × A₂) (B₁ × B₂) a :=
  DirectSum.toModule R _ _ fun k => directSumPairLift fun (j₁ : Fin (k.1 / w + 1))
      (j₂ : Fin ((a - k.1) / w + 1)) =>
    have h1 : w * j₁.1 ≤ k.1 := mul_le_of_lt_div_succ j₁.2
    have h2 : w * j₂.1 ≤ a - k.1 := mul_le_of_lt_div_succ j₂.2
    have hk : k.1 ≤ a := Nat.le_of_lt_succ k.2
    have hj : w * (j₁.1 + j₂.1) ≤ a := by
      rw [mul_add]
      omega
    let jIdx : Fin (a / w + 1) := ⟨j₁.1 + j₂.1, lt_div_succ_of_mul_le hw hj⟩
    let i1Idx : Fin (a - w * jIdx.1 + 1) := ⟨k.1 - w * j₁.1, by
      change k.1 - w * j₁.1 < a - w * (j₁.1 + j₂.1) + 1
      rw [mul_add]
      omega⟩
    let j1Idx : Fin (jIdx.1 + 1) := ⟨j₁.1, by
      change j₁.1 < j₁.1 + j₂.1 + 1
      omega⟩
    let sw := TensorProduct.tensorTensorTensorComm R ↥(⋀[R]^(k.1 - w * j₁.1) A₁) ↥(⋀[R]^j₁.1 B₁)
      ↥(⋀[R]^(a - k.1 - w * j₂.1) A₂) ↥(⋀[R]^j₂.1 B₂)
    TensorProduct.curry <| (-1 : R) ^ (j₁.1 * (a - k.1 - w * j₂.1)) •
      (DirectSum.lof R _ _ jIdx ∘ₗ
        TensorProduct.map
          ((prodHomogeneousEquiv R A₁ A₂ (a - w * jIdx.1)).symm.toLinearMap ∘ₗ
            DirectSum.lof R _ _ i1Idx ∘ₗ
            TensorProduct.map LinearMap.id (castExt (m := a - k.1 - w * j₂.1)
              (n := a - w * jIdx.1 - i1Idx.1)
              (by
                change a - k.1 - w * j₂.1 = a - w * (j₁.1 + j₂.1) - (k.1 - w * j₁.1)
                rw [mul_add]
                omega)).toLinearMap)
          ((prodHomogeneousEquiv R B₁ B₂ jIdx.1).symm.toLinearMap ∘ₗ
            DirectSum.lof R _ _ j1Idx ∘ₗ
            TensorProduct.map LinearMap.id (castExt (m := j₂.1) (n := jIdx.1 - j1Idx.1)
              (by
                change j₂.1 = j₁.1 + j₂.1 - j₁.1
                omega)).toLinearMap) ∘ₗ
        sw.toLinearMap)

/-- Koszul-signed exponential product splitting for `WeightedTensor R w` over any `[CommRing R]`
and any positive weight `0 < w`. -/
noncomputable def prodEquiv (hw : 0 < w) (a : ℕ) :
    WeightedTensor R w (A₁ × A₂) (B₁ × B₂) a ≃ₗ[R]
      ⨁ k : Fin (a + 1), WeightedTensor R w A₁ B₁ k.1 ⊗[R] WeightedTensor R w A₂ B₂ (a - k.1) :=
  LinearEquiv.ofLinearMap (prodFwd A₁ A₂ B₁ B₂ hw a) (prodBwd A₁ A₂ B₁ B₂ hw a)
    (DirectSum.linearMap_ext R fun k => directSumPair_ext fun j₁ u₁ v₁ j₂ u₂ v₂ => by
      have h1 : w * j₁.1 ≤ k.1 := mul_le_of_lt_div_succ j₁.2
      have h2 : w * j₂.1 ≤ a - k.1 := mul_le_of_lt_div_succ j₂.2
      have hk_le : k.1 ≤ a := Nat.le_of_lt_succ k.2
      simp only [LinearMap.comp_apply, LinearMap.id_apply, prodBwd, prodFwd, DirectSum.toModule_lof,
        directSumPairLift_lof_tmul, TensorProduct.curry_apply, LinearMap.smul_apply, map_smul,
        TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      have hexp : a - w * (j₁.1 + j₂.1) - (k.1 - w * j₁.1) = a - k.1 - w * j₂.1 := by
        rw [mul_add]
        omega
      rw [congrArg (j₁.1 * ·) hexp, sign_sq_smul]
      have hmk : k.1 - w * j₁.1 + w * j₁.1 = k.1 := by omega
      exact lof_pair_tmul_eq
        (F := fun m => WeightedTensor R w A₁ B₁ m)
        (G := fun m => WeightedTensor R w A₂ B₂ (a - m)) _ k hmk
        (lof_ext_tmul_heq (congrArg (fun t => t / w + 1) hmk)
          (congrArg (fun t i => t - w * i) hmk) (rfl : (fun i : ℕ => i) = (fun i => i)) rfl
          (castExt_val _ u₁) rfl)
        (lof_ext_tmul_heq (congrArg (fun t => (a - t) / w + 1) hmk)
          (congrArg (fun t i => a - t - w * i) hmk) (rfl : (fun i : ℕ => i) = (fun i => i))
          (Nat.add_sub_cancel_left j₁.1 j₂.1)
          ((castExt_val _ _).trans (castExt_val _ u₂)) (castExt_val _ v₂)))
    (DirectSum.linearMap_ext R fun j => by
      let eUV := TensorProduct.congr (prodHomogeneousEquiv R A₁ A₂ (a - w * j.1))
        (prodHomogeneousEquiv R B₁ B₂ j.1)
      have hcomp := directSumPair_ext (f := (prodBwd A₁ A₂ B₁ B₂ hw a ∘ₗ
          prodFwd A₁ A₂ B₁ B₂ hw a ∘ₗ DirectSum.lof R _ _ j) ∘ₗ eUV.symm.toLinearMap)
        (g := DirectSum.lof R _ _ j ∘ₗ eUV.symm.toLinearMap) fun i₁ u₁ u₂ j₁ v₁ v₂ => by
          have hwj : w * j.1 ≤ a := mul_le_of_lt_div_succ j.2
          have hi1_le : i₁.1 ≤ a - w * j.1 := Nat.le_of_lt_succ i₁.2
          have hj1_le : j₁.1 ≤ j.1 := Nat.le_of_lt_succ j₁.2
          have hwj1 : w * j₁.1 ≤ w * j.1 := Nat.mul_le_mul_left w hj1_le
          simp only [eUV, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.congr_symm, TensorProduct.congr_tmul, prodFwd, DirectSum.toModule_lof,
            TensorProduct.map_tmul, LinearEquiv.apply_symm_apply, directSumPairLift_lof_tmul,
            TensorProduct.curry_apply, LinearMap.smul_apply, map_smul,
            TensorProduct.tensorTensorTensorComm_tmul, LinearMap.id_apply]
          simp only [prodBwd, DirectSum.toModule_lof, directSumPairLift_lof_tmul,
            TensorProduct.curry_apply, LinearMap.smul_apply,
            TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          have hexp : a - (i₁.1 + w * j₁.1) - w * (j.1 - j₁.1) = a - w * j.1 - i₁.1 := by
            rw [Nat.mul_sub]
            omega
          rw [congrArg (j₁.1 * ·) hexp, sign_sq_smul]
          have hmj : j₁.1 + (j.1 - j₁.1) = j.1 := by omega
          refine eq_of_heq (lof_ext_tmul_heq (N₁ := a / w + 1) (N₂ := a / w + 1) rfl
            (f₁ := fun i => a - w * i) (f₂ := fun i => a - w * i) rfl
            (g₁ := fun i => i) (g₂ := fun i => i) rfl hmj ?_ ?_)
          · simp only [prodHomogeneousEquiv, GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
              GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul, castExt_val]
          · simp only [prodHomogeneousEquiv, GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
              GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul, castExt_val]
      exact LinearMap.ext fun z => by
        have hz := LinearMap.congr_fun hcomp (eUV z)
        simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply] using hz)

/-- Multiplicativity of `toExteriorAlg` composed with a functorial map `(f, g)` on the product,
with respect to the Koszul-signed `prodEquiv`. -/
theorem toExteriorAlg_map_prodEquiv_symm {A' B' : Type v} [AddCommGroup A'] [Module R A']
    [AddCommGroup B'] [Module R B'] (f : A₁ × A₂ →ₗ[R] A') (g : B₁ × B₂ →ₗ[R] B')
    (hw : 0 < w) (a : ℕ) (k : Fin (a + 1))
    (x : WeightedTensor R w A₁ B₁ k.1) (y : WeightedTensor R w A₂ B₂ (a - k.1)) :
    toExteriorAlg w A' B' a (map w a f g ((prodEquiv A₁ A₂ B₁ B₂ hw a).symm
        (DirectSum.lof R _ _ k (x ⊗ₜ[R] y)))) =
      ExteriorAlgebra.map (f.prodMap g) (ExteriorAlgebra.map
        ((inl R A₁ A₂).prodMap (inl R B₁ B₂)) (toExteriorAlg w A₁ B₁ k.1 x)) *
      ExteriorAlgebra.map (f.prodMap g) (ExteriorAlgebra.map
        ((inr R A₁ A₂).prodMap (inr R B₁ B₂)) (toExteriorAlg w A₂ B₂ (a - k.1) y)) := by
  refine (LinearMap.congr_fun (toExteriorAlg_natural (R := R) w a f g) _).symm.trans
    ((congrArg (ExteriorAlgebra.map (f.prodMap g)) ?_).trans (map_mul _ _ _))
  refine LinearMap.congr_fun (directSumPair_ext
    (f := toExteriorAlg w (A₁ × A₂) (B₁ × B₂) a ∘ₗ prodBwd A₁ A₂ B₁ B₂ hw a ∘ₗ
      DirectSum.lof R (Fin (a + 1))
        (fun k => WeightedTensor R w A₁ B₁ k.1 ⊗[R] WeightedTensor R w A₂ B₂ (a - k.1)) k)
    (g := mulTensorLift
      ((ExteriorAlgebra.map ((inl R A₁ A₂).prodMap (inl R B₁ B₂))).toLinearMap ∘ₗ
        toExteriorAlg w A₁ B₁ k.1)
      ((ExteriorAlgebra.map ((inr R A₁ A₂).prodMap (inr R B₁ B₂))).toLinearMap ∘ₗ
        toExteriorAlg w A₂ B₂ (a - k.1)))
    fun j₁ u₁ v₁ j₂ u₂ v₂ => ?_) (x ⊗ₜ[R] y)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, prodBwd,
    toExteriorAlg, DirectSum.toModule_lof, directSumPairLift_lof_tmul, TensorProduct.curry_apply,
    LinearMap.smul_apply, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    map_smul, mulTensorLift, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    AlgHom.toLinearMap_apply, Submodule.coe_subtype, prodHomogeneousEquiv,
    GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
    GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul, prodSplitting, prodLinearEquiv_symm_tmul,
    castExt_val, map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rw [show (inl R A₁ A₂).prodMap (inl R B₁ B₂) ∘ₗ inl R A₁ B₁ =
        inl R (A₁ × A₂) (B₁ × B₂) ∘ₗ inl R A₁ A₂ from LinearMap.ext fun _ => by simp,
    show (inl R A₁ A₂).prodMap (inl R B₁ B₂) ∘ₗ inr R A₁ B₁ =
        inr R (A₁ × A₂) (B₁ × B₂) ∘ₗ inl R B₁ B₂ from LinearMap.ext fun _ => by simp,
    show (inr R A₁ A₂).prodMap (inr R B₁ B₂) ∘ₗ inl R A₂ B₂ =
        inl R (A₁ × A₂) (B₁ × B₂) ∘ₗ inr R A₁ A₂ from LinearMap.ext fun _ => by simp,
    show (inr R A₁ A₂).prodMap (inr R B₁ B₂) ∘ₗ inr R A₂ B₂ =
        inr R (A₁ × A₂) (B₁ × B₂) ∘ₗ inr R B₁ B₂ from LinearMap.ext fun _ => by simp]
  have hswap := gradedComm R
    (map_mem_exteriorPower R ((inl R (A₁ × A₂) (B₁ × B₂)).comp (inr R A₁ A₂)) _ u₂.2)
    (map_mem_exteriorPower R ((inr R (A₁ × A₂) (B₁ × B₂)).comp (inl R B₁ B₂)) _ v₁.2)
  rw [mul_comm (a - k.1 - w * j₂.1) j₁.1] at hswap
  simp only [mul_assoc]
  rw [← mul_assoc (ExteriorAlgebra.map ((inl R (A₁ × A₂) (B₁ × B₂)).comp (inr R A₁ A₂)) u₂.1),
    hswap, smul_mul_assoc, mul_smul_comm, sign_sq_smul, mul_assoc]

end ProdSplitting

/-- `WeightedTensor K w A B 0` is 1-dimensional for any `w` and arbitrary `K`-modules `A, B`. -/
theorem finrank_zero {K : Type u} [Field K] {A B : Type v} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (w : ℕ) : Module.finrank K (WeightedTensor K w A B 0) = 1 := by
  have h0 : ∀ j : Fin (0 / w + 1), j.1 = 0 := fun j => by
    have hj := j.2
    simp only [Nat.zero_div, zero_add, Nat.lt_one_iff] at hj
    exact hj
  let i0 : Fin (0 / w + 1) := ⟨0, by simp⟩
  let lof0 := DirectSum.lof K (Fin (0 / w + 1))
    (fun j : Fin (0 / w + 1) => ↥(⋀[K]^(0 - w * j.1) A) ⊗[K] ↥(⋀[K]^j.1 B)) i0
  let e : WeightedTensor K w A B 0 ≃ₗ[K] ↥(⋀[K]^0 A) ⊗[K] ↥(⋀[K]^0 B) :=
    LinearEquiv.ofLinearMap
      (DirectSum.toModule K _ _ fun j =>
        TensorProduct.map (castExt (Nat.zero_sub _)).toLinearMap (castExt (h0 j)).toLinearMap)
      lof0
      (TensorProduct.ext' fun x y => by
        simp only [lof0, LinearMap.comp_apply, DirectSum.toModule_lof, TensorProduct.map_tmul,
          LinearEquiv.coe_coe, LinearMap.id_apply]
        exact congrArg₂ (· ⊗ₜ[K] ·) (Subtype.ext (castExt_val _ _))
          (Subtype.ext (castExt_val _ _)))
      (DirectSum.linearMap_ext _ fun j => TensorProduct.ext' fun x y => by
        obtain ⟨j, hj⟩ := j
        have hj0 : j = 0 := by
          simp only [Nat.zero_div, zero_add, Nat.lt_one_iff] at hj
          exact hj
        subst hj0
        simp only [lof0, LinearMap.comp_apply, DirectSum.toModule_lof, TensorProduct.map_tmul,
          LinearEquiv.coe_coe, LinearMap.id_apply]
        exact congrArg lof0 (congrArg₂ (· ⊗ₜ[K] ·) (Subtype.ext (castExt_val _ _))
          (Subtype.ext (castExt_val _ _))))
  exact (e.trans ((TensorProduct.congr (exteriorPower.zeroEquiv K A)
    (exteriorPower.zeroEquiv K B)).trans (TensorProduct.lid K K))).finrank_eq.trans
    (Module.finrank_self K)

section Finrank

variable {K : Type u} [Field K] {A B : Type v} [AddCommGroup A] [Module K A] [Module.Finite K A]
  [AddCommGroup B] [Module K B] [Module.Finite K B]

/-- `WeightedTensor K w A B a` is subsingleton whenever every summand exceeds `finrank K A`
or `finrank K B`. -/
theorem subsingleton_of_finrank_lt {w a : ℕ}
    (h : ∀ j : Fin (a / w + 1), Module.finrank K A < a - w * j.1 ∨ Module.finrank K B < j.1) :
    Subsingleton (WeightedTensor K w A B a) := by
  have : ∀ j : Fin (a / w + 1),
      Subsingleton (↥(⋀[K]^(a - w * j.1) A) ⊗[K] ↥(⋀[K]^j.1 B)) := fun j =>
    (h j).elim
      (fun hA => have := _root_.exteriorPower.subsingleton_of_finrank_lt (R := K) hA; inferInstance)
      (fun hB => have := _root_.exteriorPower.subsingleton_of_finrank_lt (R := K) hB; inferInstance)
  exact (DirectSum.linearEquivFunOnFintype K _ _).symm.surjective.subsingleton

/-- `WeightedTensor K w A B a` is 1-dimensional when `finrank K A = finrank K B = 1` and a unique
summand `j₀` survives with both exterior degrees `≤ 1`. -/
theorem finrank_single_of_finrank_one {w a : ℕ} (hA : Module.finrank K A = 1)
    (hB : Module.finrank K B = 1) (j₀ : Fin (a / w + 1)) (hj0 : a - w * j₀.1 ≤ 1 ∧ j₀.1 ≤ 1)
    (hother : ∀ j : Fin (a / w + 1), j ≠ j₀ → 1 < a - w * j.1 ∨ 1 < j.1) :
    Module.finrank K (WeightedTensor K w A B a) = 1 := by
  have h1 (m : ℕ) (hm : m ≤ 1) (V : Type v) [AddCommGroup V] [Module K V]
      (hV : Module.finrank K V = 1) : Module.finrank K ↥(⋀[K]^m V) = 1 := by
    interval_cases m
    · rw [(exteriorPower.zeroEquiv K V).finrank_eq, Module.finrank_self]
    · rw [(exteriorPower.oneEquiv K V).finrank_eq, hV]
  rw [(DirectSum.linearEquivFunOnFintype K _ _).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_eq_single j₀ (fun j _ hne => by
      rcases hother j hne with h | h
      · have hlt : Module.finrank K A < a - w * j.1 := by omega
        have := _root_.exteriorPower.subsingleton_of_finrank_lt (R := K) hlt
        exact Module.finrank_zero_of_subsingleton
      · have hlt : Module.finrank K B < j.1 := by omega
        have := _root_.exteriorPower.subsingleton_of_finrank_lt (R := K) hlt
        exact Module.finrank_zero_of_subsingleton) (fun h => absurd (Finset.mem_univ _) h),
    Module.finrank_tensorProduct, h1 _ hj0.1 A hA, h1 _ hj0.2 B hB, mul_one]

end Finrank

end WeightedTensor

end ExteriorAlgebra
