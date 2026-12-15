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
exponential product splitting `prodEquiv`, multiplicativity `toExteriorAlg_map_prodEquiv_symm`,
ring-level `finrank_zero`, `subsingleton_of_finrank_lt`, and the general binomial rank formula
`finrank_eq_sum_choose`.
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

private theorem lof_tmul_heq {F G : ℕ → Type*}
    [∀ m, AddCommMonoid (F m)] [∀ m, Module R (F m)]
    [∀ m, AddCommMonoid (G m)] [∀ m, Module R (G m)]
    {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    {f₁ f₂ g₁ g₂ : ℕ → ℕ} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {i₁ : Fin N₁} {i₂ : Fin N₂} (hi : i₁.1 = i₂.1)
    {u₁ : F (f₁ i₁.1)} {u₂ : F (f₂ i₂.1)}
    {v₁ : G (g₁ i₁.1)} {v₂ : G (g₂ i₂.1)}
    (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) :
    HEq (DirectSum.lof R (Fin N₁) (fun k => F (f₁ k.1) ⊗[R] G (g₁ k.1)) i₁ (u₁ ⊗ₜ[R] v₁))
        (DirectSum.lof R (Fin N₂) (fun k => F (f₂ k.1) ⊗[R] G (g₂ k.1)) i₂ (u₂ ⊗ₜ[R] v₂)) := by
  subst hN
  subst hf
  subst hg
  cases Fin.ext hi
  cases hu
  cases hv
  rfl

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
    (by
      rw [← map_comp]
      simp [map_id])
    (by
      rw [← map_comp]
      simp [map_id])

/-- Canonical linear realization `WeightedTensor R w A B a →ₗ[R] ExteriorAlgebra R (A × B)`. -/
noncomputable def toExteriorAlg (w : ℕ) (A B : Type v) [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (a : ℕ) :
    WeightedTensor R w A B a →ₗ[R] ExteriorAlgebra R (A × B) :=
  DirectSum.toModule R _ _ fun j =>
    LinearMap.mul' R (ExteriorAlgebra R (A × B)) ∘ₗ
      TensorProduct.map
        ((ExteriorAlgebra.map (inl R A B)).toLinearMap ∘ₗ (⋀[R]^(a - w * j.1) A).subtype)
        ((ExteriorAlgebra.map (inr R A B)).toLinearMap ∘ₗ (⋀[R]^j.1 B).subtype)

@[simp] theorem toExteriorAlg_lof_tmul (w a : ℕ) (j : Fin (a / w + 1))
    (u : ↥(⋀[R]^(a - w * j.1) A)) (v : ↥(⋀[R]^j.1 B)) :
    toExteriorAlg w A B a (DirectSum.lof R _ _ j (u ⊗ₜ[R] v)) =
      ExteriorAlgebra.map (inl R A B) u.1 * ExteriorAlgebra.map (inr R A B) v.1 := by
  simp [toExteriorAlg]

theorem toExteriorAlg_natural (w a : ℕ) (f : A →ₗ[R] A') (g : B →ₗ[R] B') :
    (ExteriorAlgebra.map (f.prodMap g)).toLinearMap ∘ₗ toExteriorAlg w A B a =
      toExteriorAlg w A' B' a ∘ₗ map w a f g :=
  DirectSum.linearMap_ext R fun _ => TensorProduct.ext' fun _ _ => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toExteriorAlg_lof_tmul, map,
      DirectSum.lmap_lof, TensorProduct.map_tmul, map_mul, exteriorPower.coe_map,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, prodMap_comp_inl, prodMap_comp_inr]

end Functor

section ProdSplitting

variable {R : Type u} [CommRing R] {w : ℕ} (A₁ A₂ B₁ B₂ : Type v)
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]

private noncomputable def prodFwd (hw : 0 < w) (a : ℕ) :
    WeightedTensor R w (A₁ × A₂) (B₁ × B₂) a →ₗ[R]
      ⨁ k : Fin (a + 1), WeightedTensor R w A₁ B₁ k.1 ⊗[R] WeightedTensor R w A₂ B₂ (a - k.1) :=
  DirectSum.toModule R _ _ fun j =>
    (DirectSum.toModule R _ _ fun p : Fin (a - w * j.1 + 1) × Fin (j.1 + 1) =>
      let i₁ := p.1
      let j₁ := p.2
      have hwj : w * j.1 ≤ a :=
        mul_comm _ w ▸ (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ j.2)
      have h1 : w * j₁.1 ≤ w * j.1 := Nat.mul_le_mul_left w (Nat.le_of_lt_succ j₁.2)
      have h2 : i₁.1 + w * j₁.1 ≤ a := by
        have := Nat.le_of_lt_succ i₁.2
        omega
      have h3 : w * (j.1 - j₁.1) ≤ a - (i₁.1 + w * j₁.1) := by
        rw [Nat.mul_sub]
        have := Nat.le_of_lt_succ i₁.2
        omega
      let kIdx : Fin (a + 1) := ⟨i₁.1 + w * j₁.1, Nat.lt_succ_of_le h2⟩
      let j1Idx : Fin (kIdx.1 / w + 1) := ⟨j₁.1, Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hw).mpr (mul_comm w _ ▸ Nat.le_add_left _ _))⟩
      let j2Idx : Fin ((a - kIdx.1) / w + 1) :=
        ⟨j.1 - j₁.1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hw).mpr (mul_comm w _ ▸ h3))⟩
      let sw := TensorProduct.tensorTensorTensorComm R ↥(⋀[R]^i₁.1 A₁)
        ↥(⋀[R]^(a - w * j.1 - i₁.1) A₂) ↥(⋀[R]^j₁.1 B₁) ↥(⋀[R]^(j.1 - j₁.1) B₂)
      (-1 : R) ^ (j₁.1 * (a - w * j.1 - i₁.1)) •
        (DirectSum.lof R (Fin (a + 1))
            (fun k => WeightedTensor R w A₁ B₁ k.1 ⊗[R] WeightedTensor R w A₂ B₂ (a - k.1)) kIdx ∘ₗ
          TensorProduct.map
            (DirectSum.lof R (Fin (kIdx.1 / w + 1))
                (fun j => ↥(⋀[R]^(kIdx.1 - w * j.1) A₁) ⊗[R] ↥(⋀[R]^j.1 B₁)) j1Idx ∘ₗ
              TensorProduct.map (LinearEquiv.ofEq _ _ (congrArg (fun d => ⋀[R]^d A₁) (by
                  change i₁.1 = i₁.1 + w * j₁.1 - w * j₁.1
                  omega))).toLinearMap LinearMap.id)
            (DirectSum.lof R (Fin ((a - kIdx.1) / w + 1))
                (fun j => ↥(⋀[R]^(a - kIdx.1 - w * j.1) A₂) ⊗[R] ↥(⋀[R]^j.1 B₂)) j2Idx ∘ₗ
              TensorProduct.map (LinearEquiv.ofEq _ _ (congrArg (fun d => ⋀[R]^d A₂) (by
                  change a - w * j.1 - i₁.1 = a - (i₁.1 + w * j₁.1) - w * (j.1 - j₁.1)
                  rw [Nat.mul_sub]
                  omega))).toLinearMap LinearMap.id) ∘ₗ
          sw.toLinearMap)) ∘ₗ
      (TensorProduct.directSum R R _ _).toLinearMap ∘ₗ
      TensorProduct.map (prodHomogeneousEquiv R A₁ A₂ (a - w * j.1)).toLinearMap
        (prodHomogeneousEquiv R B₁ B₂ j.1).toLinearMap

private noncomputable def prodBwd (hw : 0 < w) (a : ℕ) :
    (⨁ k : Fin (a + 1), WeightedTensor R w A₁ B₁ k.1 ⊗[R] WeightedTensor R w A₂ B₂ (a - k.1)) →ₗ[R]
      WeightedTensor R w (A₁ × A₂) (B₁ × B₂) a :=
  DirectSum.toModule R _ _ fun k =>
    (DirectSum.toModule R _ _ fun ⟨j₁, j₂⟩ =>
      have h1 : w * j₁.1 ≤ k.1 :=
        mul_comm _ w ▸ (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ j₁.2)
      have h2 : w * j₂.1 ≤ a - k.1 :=
        mul_comm _ w ▸ (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ j₂.2)
      have hk : k.1 ≤ a := Nat.le_of_lt_succ k.2
      have hj : w * (j₁.1 + j₂.1) ≤ a := by
        rw [mul_add]
        omega
      let jIdx : Fin (a / w + 1) :=
        ⟨j₁.1 + j₂.1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hw).mpr (mul_comm w _ ▸ hj))⟩
      let i1Idx : Fin (a - w * jIdx.1 + 1) := ⟨k.1 - w * j₁.1, by
        change k.1 - w * j₁.1 < a - w * (j₁.1 + j₂.1) + 1
        rw [mul_add]
        omega⟩
      let j1Idx : Fin (jIdx.1 + 1) := ⟨j₁.1, by
        change j₁.1 < j₁.1 + j₂.1 + 1
        omega⟩
      let sw := TensorProduct.tensorTensorTensorComm R ↥(⋀[R]^(k.1 - w * j₁.1) A₁) ↥(⋀[R]^j₁.1 B₁)
        ↥(⋀[R]^(a - k.1 - w * j₂.1) A₂) ↥(⋀[R]^j₂.1 B₂)
      (-1 : R) ^ (j₁.1 * (a - k.1 - w * j₂.1)) •
        (DirectSum.lof R _ _ jIdx ∘ₗ
          TensorProduct.map
            ((prodHomogeneousEquiv R A₁ A₂ (a - w * jIdx.1)).symm.toLinearMap ∘ₗ
              DirectSum.lof R _ _ i1Idx ∘ₗ
              TensorProduct.map (LinearMap.id : ↥(⋀[R]^(k.1 - w * j₁.1) A₁) →ₗ[R] _)
                (LinearEquiv.ofEq (⋀[R]^(a - k.1 - w * j₂.1) A₂)
                  (⋀[R]^(a - w * jIdx.1 - i1Idx.1) A₂) (congrArg (fun d => ⋀[R]^d A₂) (by
                    change a - k.1 - w * j₂.1 = a - w * (j₁.1 + j₂.1) - (k.1 - w * j₁.1)
                    rw [mul_add]
                    omega))).toLinearMap)
            ((prodHomogeneousEquiv R B₁ B₂ jIdx.1).symm.toLinearMap ∘ₗ
              DirectSum.lof R _ _ j1Idx ∘ₗ
              TensorProduct.map (LinearMap.id : ↥(⋀[R]^j₁.1 B₁) →ₗ[R] _)
                (LinearEquiv.ofEq (⋀[R]^j₂.1 B₂) (⋀[R]^(jIdx.1 - j1Idx.1) B₂)
                  (congrArg (fun d => ⋀[R]^d B₂) (by
                    change j₂.1 = j₁.1 + j₂.1 - j₁.1
                    omega))).toLinearMap) ∘ₗ
          sw.toLinearMap)) ∘ₗ
      (TensorProduct.directSum R R _ _).toLinearMap

/-- Koszul-signed exponential product splitting for `WeightedTensor R w` over any `[CommRing R]`
and any positive weight `0 < w`. -/
noncomputable def prodEquiv (hw : 0 < w) (a : ℕ) :
    WeightedTensor R w (A₁ × A₂) (B₁ × B₂) a ≃ₗ[R]
      ⨁ k : Fin (a + 1), WeightedTensor R w A₁ B₁ k.1 ⊗[R] WeightedTensor R w A₂ B₂ (a - k.1) :=
  have hsign {M : Type (max u v)} [AddCommMonoid M] [Module R M] {m n : ℕ} (h : m = n) (x : M) :
      (-1 : R) ^ n • (-1 : R) ^ m • x = x :=
    (smul_smul _ _ _).trans
      ((congrArg (· • x) (h ▸ GradedAlgebra.eps_pow_mul_self (ε := (-1 : R)) (by simp) m)).trans
        (one_smul _ _))
  LinearEquiv.ofLinearMap (prodFwd A₁ A₂ B₁ B₂ hw a) (prodBwd A₁ A₂ B₁ B₂ hw a)
    (DirectSum.linearMap_ext R fun k => directSumPair_ext fun j₁ u₁ v₁ j₂ u₂ v₂ => by
      have h1 : w * j₁.1 ≤ k.1 := (Nat.mul_le_mul_left w (Nat.le_of_lt_succ j₁.2)).trans
        (Nat.mul_div_le _ _)
      have h2 : w * j₂.1 ≤ a - k.1 := (Nat.mul_le_mul_left w (Nat.le_of_lt_succ j₂.2)).trans
        (Nat.mul_div_le _ _)
      have hk_le : k.1 ≤ a := Nat.le_of_lt_succ k.2
      simp only [LinearMap.comp_apply, LinearMap.id_apply, prodBwd, prodFwd, DirectSum.toModule_lof,
        LinearMap.smul_apply, map_smul, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        TensorProduct.directSum_lof_tmul_lof]
      have hexp : a - w * (j₁.1 + j₂.1) - (k.1 - w * j₁.1) = a - k.1 - w * j₂.1 := by
        rw [mul_add]
        omega
      apply Eq.trans (hsign (congrArg (j₁.1 * ·) hexp) _)
      have hmk : k.1 - w * j₁.1 + w * j₁.1 = k.1 := by omega
      exact eq_of_heq (lof_tmul_heq
        (F := fun m => WeightedTensor R w A₁ B₁ m) (G := fun m => WeightedTensor R w A₂ B₂ m)
        (f₁ := fun m => m) (f₂ := fun m => m) (g₁ := fun m => a - m) (g₂ := fun m => a - m)
        rfl rfl rfl hmk
        (lof_tmul_heq (F := fun d => ↥(⋀[R]^d A₁)) (G := fun d => ↥(⋀[R]^d B₁))
          (congrArg (fun t => t / w + 1) hmk) (congrArg (fun t i => t - w * i) hmk)
          (rfl : (fun i : ℕ => i) = (fun i => i)) rfl
          ((Subtype.heq_iff_coe_eq fun _ => by rw [hmk]).mpr rfl) HEq.rfl)
        (lof_tmul_heq (F := fun d => ↥(⋀[R]^d A₂)) (G := fun d => ↥(⋀[R]^d B₂))
          (congrArg (fun t => (a - t) / w + 1) hmk) (congrArg (fun t i => a - t - w * i) hmk)
          (rfl : (fun i : ℕ => i) = (fun i => i)) (Nat.add_sub_cancel_left j₁.1 j₂.1)
          ((Subtype.heq_iff_coe_eq fun _ => by rw [hmk, Nat.add_sub_cancel_left]).mpr rfl)
          ((Subtype.heq_iff_coe_eq fun _ => by rw [Nat.add_sub_cancel_left]).mpr rfl))))
    (DirectSum.linearMap_ext R fun j => by
      let eUV := TensorProduct.congr (prodHomogeneousEquiv R A₁ A₂ (a - w * j.1))
        (prodHomogeneousEquiv R B₁ B₂ j.1)
      have hcomp := directSumPair_ext (f := (prodBwd A₁ A₂ B₁ B₂ hw a ∘ₗ
          prodFwd A₁ A₂ B₁ B₂ hw a ∘ₗ DirectSum.lof R _ _ j) ∘ₗ eUV.symm.toLinearMap)
        (g := DirectSum.lof R _ _ j ∘ₗ eUV.symm.toLinearMap) fun i₁ u₁ u₂ j₁ v₁ v₂ => by
          have hwj : w * j.1 ≤ a := (Nat.mul_le_mul_left w (Nat.le_of_lt_succ j.2)).trans
            (Nat.mul_div_le _ _)
          have hi1_le : i₁.1 ≤ a - w * j.1 := Nat.le_of_lt_succ i₁.2
          have hj1_le : j₁.1 ≤ j.1 := Nat.le_of_lt_succ j₁.2
          have hwj1 : w * j₁.1 ≤ w * j.1 := Nat.mul_le_mul_left w hj1_le
          simp only [eUV, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.congr_symm, TensorProduct.congr_tmul, prodFwd, DirectSum.toModule_lof,
            TensorProduct.map_tmul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, map_smul,
            TensorProduct.tensorTensorTensorComm_tmul, LinearMap.id_apply,
            TensorProduct.directSum_lof_tmul_lof]
          simp only [prodBwd, DirectSum.toModule_lof, LinearMap.smul_apply,
            TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.directSum_lof_tmul_lof]
          have hexp : a - (i₁.1 + w * j₁.1) - w * (j.1 - j₁.1) = a - w * j.1 - i₁.1 := by
            rw [Nat.mul_sub]
            omega
          apply Eq.trans (hsign (congrArg (j₁.1 * ·) hexp) _)
          have hmj : j₁.1 + (j.1 - j₁.1) = j.1 := by omega
          refine eq_of_heq (lof_tmul_heq (F := fun d => ↥(⋀[R]^d (A₁ × A₂)))
            (G := fun d => ↥(⋀[R]^d (B₁ × B₂))) (N₁ := a / w + 1) (N₂ := a / w + 1) rfl
            (f₁ := fun i => a - w * i) (f₂ := fun i => a - w * i) rfl
            (g₁ := fun i => i) (g₂ := fun i => i) rfl hmj
            ((Subtype.heq_iff_coe_eq fun _ => by rw [hmj]).mpr ?_)
            ((Subtype.heq_iff_coe_eq fun _ => by rw [hmj]).mpr ?_))
          · simp only [prodHomogeneousEquiv, GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
              GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul, LinearEquiv.coe_ofEq_apply]
          · simp only [prodHomogeneousEquiv, GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
              GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul, LinearEquiv.coe_ofEq_apply]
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
    (g := LinearMap.mul' R _ ∘ₗ TensorProduct.map
      ((ExteriorAlgebra.map ((inl R A₁ A₂).prodMap (inl R B₁ B₂))).toLinearMap ∘ₗ
        toExteriorAlg w A₁ B₁ k.1)
      ((ExteriorAlgebra.map ((inr R A₁ A₂).prodMap (inr R B₁ B₂))).toLinearMap ∘ₗ
        toExteriorAlg w A₂ B₂ (a - k.1)))
    fun j₁ u₁ v₁ j₂ u₂ v₂ => ?_) (x ⊗ₜ[R] y)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap, prodBwd,
    toExteriorAlg, DirectSum.toModule_lof, LinearMap.smul_apply,
    TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    TensorProduct.directSum_lof_tmul_lof, map_smul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, Submodule.coe_subtype, prodHomogeneousEquiv,
    GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
    GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul, prodSplitting, prodLinearEquiv_symm_tmul,
    LinearEquiv.coe_ofEq_apply, map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    prodMap_comp_inl, prodMap_comp_inr]
  have hswap := gradedComm R
    (map_mem_exteriorPower R ((inl R (A₁ × A₂) (B₁ × B₂)).comp (inr R A₁ A₂)) _ u₂.2)
    (map_mem_exteriorPower R ((inr R (A₁ × A₂) (B₁ × B₂)).comp (inl R B₁ B₂)) _ v₁.2)
  rw [mul_comm (a - k.1 - w * j₂.1) j₁.1] at hswap
  simp only [mul_assoc]
  rw [← mul_assoc (ExteriorAlgebra.map ((inl R (A₁ × A₂) (B₁ × B₂)).comp (inr R A₁ A₂)) u₂.1),
    hswap, smul_mul_assoc, mul_smul_comm, smul_smul,
    GradedAlgebra.eps_pow_mul_self (ε := (-1 : R)) (by simp), one_smul, mul_assoc]

end ProdSplitting

/-- `WeightedTensor R w A B 0` has rank `1` for any `w` and arbitrary `R`-modules `A, B`. -/
theorem finrank_zero {R : Type u} [CommRing R] [Nontrivial R] {A B : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (w : ℕ) :
    Module.finrank R (WeightedTensor R w A B 0) = 1 := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  have hdeg (j : Fin (0 / w + 1)) : ↥(⋀[R]^(0 - w * j.1) A) ⊗[R] ↥(⋀[R]^j.1 B) ≃ₗ[R] R := by
    have hj0 : j.1 = 0 := by simpa using j.2
    exact (TensorProduct.congr
      (LinearEquiv.ofEq _ _ (congrArg (fun d => ⋀[R]^d A) (Nat.zero_sub _)))
      (LinearEquiv.ofEq _ _ (congrArg (fun d => ⋀[R]^d B) hj0))).trans <|
      (TensorProduct.congr (exteriorPower.zeroEquiv R A) (exteriorPower.zeroEquiv R B)).trans
        (TensorProduct.lid R R)
  have : Unique (Fin (0 / w + 1)) :=
    { default := ⟨0, by simp⟩, uniq := fun j => Fin.ext (by simpa using j.2) }
  exact (((DirectSum.linearEquivFunOnFintype R _ _).trans
    (LinearEquiv.piCongrRight hdeg)).trans (LinearEquiv.funUnique _ R R)).finrank_eq.trans
    (Module.finrank_self R)

section Finrank

variable {R : Type u} [CommRing R] {A B : Type v}
  [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
  [AddCommGroup B] [Module R B] [Module.Free R B] [Module.Finite R B]

/-- `WeightedTensor R w A B a` is subsingleton whenever every summand exceeds `finrank R A`
or `finrank R B`. -/
theorem subsingleton_of_finrank_lt {w a : ℕ}
    (h : ∀ j : Fin (a / w + 1), Module.finrank R A < a - w * j.1 ∨ Module.finrank R B < j.1) :
    Subsingleton (WeightedTensor R w A B a) := by
  have : ∀ j : Fin (a / w + 1),
      Subsingleton (↥(⋀[R]^(a - w * j.1) A) ⊗[R] ↥(⋀[R]^j.1 B)) := fun j => by
    rcases h j with hA | hB
    · have := _root_.exteriorPower.subsingleton_of_finrank_lt (R := R) hA
      infer_instance
    · have := _root_.exteriorPower.subsingleton_of_finrank_lt (R := R) hB
      infer_instance
  exact (DirectSum.linearEquivFunOnFintype R _ _).symm.surjective.subsingleton

/-- Binomial rank formula for `WeightedTensor R w A B a` over any nontrivial commutative ring
and finite free modules `A, B`. -/
theorem finrank_eq_sum_choose [Nontrivial R] (w a : ℕ) :
    Module.finrank R (WeightedTensor R w A B a) =
      ∑ j : Fin (a / w + 1),
        (Module.finrank R A).choose (a - w * j.1) * (Module.finrank R B).choose j.1 := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  let b (j : Fin (a / w + 1)) :=
    ((Module.finBasis R A).exteriorPower (a - w * j.1)).tensorProduct
      ((Module.finBasis R B).exteriorPower j.1)
  have (j : Fin (a / w + 1)) := Module.Free.of_basis (b j)
  have (j : Fin (a / w + 1)) := Module.Finite.of_basis (b j)
  have hcard (n k : ℕ) : Fintype.card (Set.powersetCard (Fin n) k) = n.choose k := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := (· ∈ Finset.powersetCard k Finset.univ))
      fun s => by simp [Set.powersetCard.mem_iff]), Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [(DirectSum.linearEquivFunOnFintype R _ _).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.finrank_eq_card_basis (b j), Fintype.card_prod, hcard, hcard]

end Finrank

end WeightedTensor

end ExteriorAlgebra
