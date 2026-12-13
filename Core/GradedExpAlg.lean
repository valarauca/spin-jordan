/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.NegligibleIdeal

/-!
# Ring-Level Graded Exponential Algebras, Convolution Perturbation, and Tensor Retracts

Over an arbitrary `[CommRing R]`, this file defines the minimal bundled graded exponential algebra
functor `Core.GradedExpAlg R` (6 data fields + 7 laws) together with its universal ring-level API:

* Right-associated iterated tensor powers `Core.iterTensor`, `Core.iterTensorMap`, and
  `Core.iterGroupTensor`, with unipotent shift identity `iterTensorMap_one_add_sub_one` and
  binomial-vanishing nilpotency `iterGroupTensor_pow_eq_zero`.
* Canonical comultiplication/multiplication components `GradedExpAlg.comulComponent` and
  `GradedExpAlg.mulComponent` (+ naturality, convolution-sandwich `VanishesBelow` preservation
  `GradedExpAlg.vanishesBelow_mulComponent_comp_comulComponent`, and all-bidegree operator
  Vandermonde identity `GradedExpAlg.choose_smul_map`), driving exact additive convolution
  expansions `GradedExpAlg.map_add` and `GradedExpAlg.map_add_sub` without commutativity or
  bialgebra axioms.
* Universal degree-`1` transport `GradedExpAlg.vanishesBelow_map_one_iff`, unipotent power law
  `GradedExpAlg.map_one_add_sub_one_pow`, and nilpotency bound
  `GradedExpAlg.map_one_add_sub_one_pow_eq_zero` under vanishing middle binomial coefficients.
* Natural factorial-unit tensor retract `GradedExpAlg.iterTensorRetract` into `iterTensor R V a`
  whenever `IsUnit (a.factorial : R)` via `GradedExpAlg.iterMul_comp_iterComul`.
* Ring-level single-block radical splitting predicate `Core.HasSingleBlockSplitting`.
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u

section IterTensor

variable {R V W : Type u} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Right-associated iterated tensor bundle `(V^{⊗ a}, AddCommGroup, Module)`. -/
@[reducible] def iterTensorAux (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V]
    [Module R V] : ℕ → Σ (M : Type u), Σ (_ : AddCommGroup M), Module R M
  | 0 => ⟨R, inferInstance, inferInstance⟩
  | a + 1 =>
    letI := (iterTensorAux R V a).2.1
    letI := (iterTensorAux R V a).2.2
    ⟨V ⊗[R] (iterTensorAux R V a).1, inferInstance, inferInstance⟩

/-- Right-associated `a`-fold tensor power `V^{⊗ a}` (`iterTensor R V 0 = R`). -/
abbrev iterTensor (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V]
    (a : ℕ) : Type u := (iterTensorAux R V a).1

@[reducible] instance iterTensorAddCommGroup (a : ℕ) : AddCommGroup (iterTensor R V a) :=
  (iterTensorAux R V a).2.1

@[reducible] instance iterTensorModule (a : ℕ) : Module R (iterTensor R V a) :=
  (iterTensorAux R V a).2.2

instance iterTensorFinite [Module.Finite R V] : ∀ a, Module.Finite R (iterTensor R V a)
  | 0 => Module.Finite.self R
  | a + 1 =>
    letI := iterTensorFinite a
    Module.Finite.tensorProduct R V (iterTensor R V a)

/-- Functorial `a`-fold tensor power map `f^{⊗ a} : iterTensor R V a →ₗ[R] iterTensor R W a`. -/
noncomputable def iterTensorMap (f : V →ₗ[R] W) : ∀ a, iterTensor R V a →ₗ[R] iterTensor R W a
  | 0 => LinearMap.id
  | a + 1 => TensorProduct.map f (iterTensorMap f a)

/-- Iterated group-algebra tensor shift on `iterTensor R V a` (`(1 + D)^{⊗ a} - 1`). -/
noncomputable def iterGroupTensor (D : Module.End R V) : ∀ a, Module.End R (iterTensor R V a)
  | 0 => 0
  | a + 1 => groupTensor D (iterGroupTensor D a)

/-- Exact identification `(1 + D)^{⊗ a} - 1 = iterGroupTensor D a`. -/
theorem iterTensorMap_one_add_sub_one (D : Module.End R V) :
    ∀ a, iterTensorMap (1 + D) a - 1 = iterGroupTensor D a
  | 0 => sub_self (1 : Module.End R R)
  | a + 1 => by
    have h := one_add_groupTensor D (iterGroupTensor D a)
    conv_rhs at h => rw [← iterTensorMap_one_add_sub_one D a, add_sub_cancel]
    exact (eq_sub_of_add_eq' h).symm

/-- Intertwining compatibility of `iterTensorMap` with `iterGroupTensor`. -/
theorem iterTensorMap_comp_iterGroupTensor {D_V : Module.End R V} {D_W : Module.End R W}
    {f : V →ₗ[R] W} (hf : f ∘ₗ D_V = D_W ∘ₗ f) :
    ∀ a, iterTensorMap f a ∘ₗ iterGroupTensor D_V a = iterGroupTensor D_W a ∘ₗ iterTensorMap f a
  | 0 => by rw [iterTensorMap, iterGroupTensor, iterGroupTensor, id_comp, comp_id]
  | a + 1 => tensorMap_comp_groupTensor hf (iterTensorMap_comp_iterGroupTensor hf a)

/-- Nilpotency propagation `D ^ q = 0 → iterGroupTensor D a ^ q = 0` under vanishing middle
binomial coefficients. -/
theorem iterGroupTensor_pow_eq_zero {D : Module.End R V} {q : ℕ} (hq : 1 ≤ q)
    (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0) (hD : D ^ q = 0) :
    ∀ a, iterGroupTensor D a ^ q = 0
  | 0 => zero_pow (Nat.ne_of_gt hq)
  | a + 1 => by
    change groupTensor D (iterGroupTensor D a) ^ q = 0
    rw [groupTensor_pow_of_choose_eq_zero hq hchoose, hD,
      iterGroupTensor_pow_eq_zero hq hchoose hD a, groupTensor_zero_zero]

instance iterTensorFree [Module.Free R V] : ∀ a, Module.Free R (iterTensor R V a)
  | 0 => Module.Free.self R
  | a + 1 =>
    letI := iterTensorFree a
    Module.Free.tensor

theorem iterTensorMap_id : ∀ a, iterTensorMap (LinearMap.id : V →ₗ[R] V) a = LinearMap.id
  | 0 => rfl
  | a + 1 => by rw [iterTensorMap, iterTensorMap_id a, TensorProduct.map_id]

theorem iterTensorMap_comp {U : Type u} [AddCommGroup U] [Module R U]
    (g : V →ₗ[R] W) (f : U →ₗ[R] V) :
    ∀ a, iterTensorMap (g ∘ₗ f) a = iterTensorMap g a ∘ₗ iterTensorMap f a
  | 0 => (LinearMap.id_comp _).symm
  | a + 1 => by
    rw [iterTensorMap, iterTensorMap_comp g f a, TensorProduct.map_comp]
    rfl

/-- Functorial equivalence on `iterTensor R _ a`. -/
noncomputable def iterTensorEquiv (e : V ≃ₗ[R] W) (a : ℕ) :
    iterTensor R V a ≃ₗ[R] iterTensor R W a :=
  LinearEquiv.ofLinearMap (iterTensorMap e.toLinearMap a) (iterTensorMap e.symm.toLinearMap a)
    (by rw [← iterTensorMap_comp, e.comp_symm, iterTensorMap_id])
    (by rw [← iterTensorMap_comp, e.symm_comp, iterTensorMap_id])

theorem iterTensorEquiv_natural {V' W' : Type u} [AddCommGroup V'] [Module R V']
    [AddCommGroup W'] [Module R W'] (e₁ : V ≃ₗ[R] W) (e₂ : V' ≃ₗ[R] W')
    {f : V →ₗ[R] V'} {g : W →ₗ[R] W'} (h : e₂.toLinearMap ∘ₗ f = g ∘ₗ e₁.toLinearMap) (a : ℕ) :
    (iterTensorEquiv e₂ a).toLinearMap ∘ₗ iterTensorMap f a =
      iterTensorMap g a ∘ₗ (iterTensorEquiv e₁ a).toLinearMap := by
  change iterTensorMap _ a ∘ₗ iterTensorMap _ a = iterTensorMap _ a ∘ₗ iterTensorMap _ a
  rw [← iterTensorMap_comp, ← iterTensorMap_comp, h]

/-- Distributivity `iterTensor R (V ⊗ W) a ≃ₗ[R] iterTensor R V a ⊗ iterTensor R W a`. -/
noncomputable def iterTensorTensorDistrib (R V W : Type u) [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] :
    ∀ a, iterTensor R (V ⊗[R] W) a ≃ₗ[R] iterTensor R V a ⊗[R] iterTensor R W a
  | 0 => (TensorProduct.lid R R).symm
  | a + 1 =>
    (TensorProduct.congr (LinearEquiv.refl R (V ⊗[R] W)) (iterTensorTensorDistrib R V W a)).trans
      (TensorProduct.tensorTensorTensorComm R V W (iterTensor R V a) (iterTensor R W a))

theorem iterTensorTensorDistrib_natural {V' W' : Type u} [AddCommGroup V'] [Module R V']
    [AddCommGroup W'] [Module R W'] (f : V →ₗ[R] V') (g : W →ₗ[R] W') :
    ∀ a, (iterTensorTensorDistrib R V' W' a).toLinearMap ∘ₗ
        iterTensorMap (TensorProduct.map f g) a =
      TensorProduct.map (iterTensorMap f a) (iterTensorMap g a) ∘ₗ
        (iterTensorTensorDistrib R V W a).toLinearMap
  | 0 => LinearMap.ext fun _ => by simp [iterTensorTensorDistrib, iterTensorMap]
  | a + 1 => TensorProduct.ext' fun x y => TensorProduct.inductionOn x
      (fun v w => by
        have ih := LinearMap.congr_fun (iterTensorTensorDistrib_natural f g a) y
        change TensorProduct.tensorTensorTensorComm R _ _ _ _
            ((f v ⊗ₜ[R] g w) ⊗ₜ[R] iterTensorTensorDistrib R V' W' a
              (iterTensorMap (TensorProduct.map f g) a y)) =
          TensorProduct.map (iterTensorMap f (a + 1)) (iterTensorMap g (a + 1))
            (TensorProduct.tensorTensorTensorComm R _ _ _ _
              ((v ⊗ₜ[R] w) ⊗ₜ[R] iterTensorTensorDistrib R V W a y))
        rw [show iterTensorTensorDistrib R V' W' a (iterTensorMap (TensorProduct.map f g) a y) =
            TensorProduct.map (iterTensorMap f a) (iterTensorMap g a)
              (iterTensorTensorDistrib R V W a y) from ih]
        generalize iterTensorTensorDistrib R V W a y = z
        exact TensorProduct.inductionOn z (fun _ _ => rfl) (fun _ _ h₁ h₂ => by
          simp only [map_add, TensorProduct.tmul_add, h₁, h₂]))
      (fun _ _ h₁ h₂ => by simp only [TensorProduct.add_tmul, map_add, h₁, h₂])

end IterTensor

/-- Minimal bundled graded exponential algebra functor over an arbitrary `[CommRing R]`. -/
structure GradedExpAlg (R : Type u) [CommRing R] where
  obj : (V : Type u) → [AddCommGroup V] → [Module R V] → ℕ → Type u
  [addCommGroup : ∀ (V : Type u) [AddCommGroup V] [Module R V] (n : ℕ), AddCommGroup (obj V n)]
  [module : ∀ (V : Type u) [AddCommGroup V] [Module R V] (n : ℕ), Module R (obj V n)]
  [finite : ∀ (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V] (n : ℕ),
    Module.Finite R (obj V n)]
  map : ∀ {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (n : ℕ),
    (V →ₗ[R] W) → (obj V n →ₗ[R] obj W n)
  map_id : ∀ {V : Type u} [AddCommGroup V] [Module R V] (n : ℕ),
    map n (LinearMap.id : V →ₗ[R] V) = LinearMap.id
  map_comp : ∀ {U V W : Type u} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (n : ℕ) (g : V →ₗ[R] W) (f : U →ₗ[R] V),
    map n (g ∘ₗ f) = map n g ∘ₗ map n f
  map_zero_of_pos : ∀ {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {n : ℕ}, 1 ≤ n → map n (0 : V →ₗ[R] W) = 0
  zeroEquiv : ∀ (V : Type u) [AddCommGroup V] [Module R V], obj V 0 ≃ₗ[R] R
  zeroEquiv_natural : ∀ {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W), (zeroEquiv W).toLinearMap ∘ₗ map 0 f = (zeroEquiv V).toLinearMap
  oneEquiv : ∀ (V : Type u) [AddCommGroup V] [Module R V], obj V 1 ≃ₗ[R] V
  oneEquiv_natural : ∀ {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W), (oneEquiv W).toLinearMap ∘ₗ map 1 f = f ∘ₗ (oneEquiv V).toLinearMap
  prodEquiv : ∀ (V W : Type u) [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (n : ℕ),
    obj (V × W) n ≃ₗ[R] ⨁ k : Fin (n + 1), obj V k.1 ⊗[R] obj W (n - k.1)
  prodEquiv_natural : ∀ {V V' W W' : Type u} [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module R W'] (f : V →ₗ[R] V') (g : W →ₗ[R] W') (n : ℕ),
    (prodEquiv V' W' n).toLinearMap ∘ₗ map n (f.prodMap g) =
      DirectSum.lmap (fun k : Fin (n + 1) =>
        TensorProduct.map (map k.1 f) (map (n - k.1) g)) ∘ₗ (prodEquiv V W n).toLinearMap
  mul_comp_comul : ∀ (V : Type u) [AddCommGroup V] [Module R V] (n : ℕ) (k : Fin (n + 1)),
    (map n (LinearMap.id.coprod LinearMap.id) ∘ₗ (prodEquiv V V n).symm.toLinearMap ∘ₗ
      DirectSum.lof R (Fin (n + 1)) (fun j => obj V j.1 ⊗[R] obj V (n - j.1)) k) ∘ₗ
    (DirectSum.component R (Fin (n + 1)) (fun j => obj V j.1 ⊗[R] obj V (n - j.1)) k ∘ₗ
      (prodEquiv V V n).toLinearMap ∘ₗ
      map n (LinearMap.prod LinearMap.id LinearMap.id)) = (n.choose k.1) • LinearMap.id

attribute [instance] GradedExpAlg.addCommGroup GradedExpAlg.module GradedExpAlg.finite

section RingAPI

variable {R : Type u} [CommRing R] (F : GradedExpAlg R)
  {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Functorial linear equivalence `F.obj V n ≃ₗ[R] F.obj W n` induced by `e : V ≃ₗ[R] W`. -/
def GradedExpAlg.mapEquiv (n : ℕ) (e : V ≃ₗ[R] W) : F.obj V n ≃ₗ[R] F.obj W n :=
  LinearEquiv.ofLinearMap (F.map n e.toLinearMap) (F.map n e.symm.toLinearMap)
    (by rw [← F.map_comp, e.comp_symm, F.map_id]) (by rw [← F.map_comp, e.symm_comp, F.map_id])

/-- Functoriality of `F.map n` with respect to endomorphism powers. -/
theorem GradedExpAlg.map_pow (n : ℕ) (f : Module.End R V) : ∀ k, F.map n (f ^ k) = F.map n f ^ k
  | 0 => F.map_id n
  | k + 1 => by rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      F.map_comp, map_pow n f k]

/-- Unipotent power identity `(F.map n (1 + D) - 1) ^ q = F.map n (1 + D ^ q) - 1` under vanishing
middle binomial coefficients. -/
theorem GradedExpAlg.map_one_add_sub_one_pow {q : ℕ} (hq : 1 ≤ q)
    (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0) (D : Module.End R V) (n : ℕ) :
    (F.map n (1 + D) - 1) ^ q = F.map n (1 + D ^ q) - 1 := by
  rw [sub_one_pow_eq_pow_sub_one_of_choose_eq_zero _ hq
      (fun k hk0 hk => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k hk0 hk)),
    ← F.map_pow, ← one_add_pow_sub_one_of_choose_eq_zero hq hchoose D, add_sub_cancel]

/-- Universal unipotent nilpotency bound `(F.map n (1 + D) - 1) ^ q = 0` from `D ^ q = 0`. -/
theorem GradedExpAlg.map_one_add_sub_one_pow_eq_zero {q : ℕ} (hq : 1 ≤ q)
    (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0) {D : Module.End R V}
    (hD : D ^ q = 0) (n : ℕ) : (F.map n (1 + D) - 1) ^ q = 0 := by
  rw [F.map_one_add_sub_one_pow hq hchoose D n, hD, add_zero, Module.End.one_eq_id, F.map_id,
    ← Module.End.one_eq_id, sub_self]

/-- In degree `0`, `F.map 0 f` is independent of `f : V →ₗ[R] W`. -/
theorem GradedExpAlg.map_zero_eq (f g : V →ₗ[R] W) : F.map 0 f = F.map 0 g :=
  LinearMap.ext fun x => (F.zeroEquiv W).injective <| by
    simpa using (LinearMap.congr_fun (F.zeroEquiv_natural f) x).trans
      (LinearMap.congr_fun (F.zeroEquiv_natural g) x).symm

/-- Positive-degree pieces of a subsingleton module are subsingleton. -/
theorem GradedExpAlg.subsingleton_of_subsingleton_of_pos [Subsingleton V] {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (F.obj V n) := by
  have h1 : (LinearMap.id : F.obj V n →ₗ[R] F.obj V n) = 0 := by
    rw [← F.map_id n, Subsingleton.elim (LinearMap.id : V →ₗ[R] V) 0, F.map_zero_of_pos hn]
  exact ⟨fun x y => (congrArg (· x) h1).trans (congrArg (· y) h1).symm⟩

/-- Functorial intertwining of `F.map n f` with unipotent shifts `F.map n (1 + D) - 1`. -/
theorem GradedExpAlg.map_intertwine_sub_one {D₁ : Module.End R V} {D₂ : Module.End R W}
    {f : V →ₗ[R] W} (hf : f ∘ₗ D₁ = D₂ ∘ₗ f) (n : ℕ) :
    F.map n f ∘ₗ (F.map n (1 + D₁) - 1) = (F.map n (1 + D₂) - 1) ∘ₗ F.map n f :=
  intertwine_sub_one_iff.mpr <| by
    simp only [← F.map_comp, comp_add, add_comp, Module.End.one_eq_id, comp_id, id_comp, hf]

/-- Exponential splitting `F.prodEquiv V W n` intertwines the block-diagonal unipotent shift with
the direct sum of `groupTensor` shifts. -/
theorem GradedExpAlg.prodEquiv_intertwine_sub_one (D₁ : Module.End R V) (D₂ : Module.End R W)
    (n : ℕ) :
    (F.prodEquiv V W n).toLinearMap ∘ₗ (F.map n (1 + D₁.prodMap D₂) - 1) =
      DirectSum.lmap (fun k : Fin (n + 1) =>
        groupTensor (F.map k.1 (1 + D₁) - 1) (F.map (n - k.1) (1 + D₂) - 1)) ∘ₗ
      (F.prodEquiv V W n).toLinearMap := by
  convert intertwine_sub_one_iff.mpr ((show (1 + D₁.prodMap D₂ : Module.End R (V × W)) =
    (1 + D₁).prodMap (1 + D₂) from ext fun ⟨_, _⟩ => rfl).symm ▸
      F.prodEquiv_natural (1 + D₁) (1 + D₂) n) using 2
  exact DirectSum.linearMap_ext R fun k => ext fun z => by simp [← tensorMap_sub_one, map_sub]

/-- Canonical bidegree `(k, n - k)` comultiplication component induced by diagonal + `prodEquiv`. -/
noncomputable def GradedExpAlg.comulComponent (n : ℕ) (k : Fin (n + 1)) :
    F.obj V n →ₗ[R] F.obj V k.1 ⊗[R] F.obj V (n - k.1) :=
  DirectSum.component R (Fin (n + 1)) _ k ∘ₗ
    (F.prodEquiv V V n).toLinearMap ∘ₗ F.map n (LinearMap.prod LinearMap.id LinearMap.id)

/-- Canonical bidegree `(k, n - k)` multiplication component via `prodEquiv.symm` + codiagonal. -/
noncomputable def GradedExpAlg.mulComponent (n : ℕ) (k : Fin (n + 1)) :
    F.obj V k.1 ⊗[R] F.obj V (n - k.1) →ₗ[R] F.obj V n :=
  F.map n (LinearMap.id.coprod LinearMap.id) ∘ₗ (F.prodEquiv V V n).symm.toLinearMap ∘ₗ
    DirectSum.lof R (Fin (n + 1)) (fun j => F.obj V j.1 ⊗[R] F.obj V (n - j.1)) k

/-- Naturality of `comulComponent` with respect to every `f : V →ₗ[R] W`. -/
theorem GradedExpAlg.comulComponent_natural (f : V →ₗ[R] W) (n : ℕ) (k : Fin (n + 1)) :
    TensorProduct.map (F.map k.1 f) (F.map (n - k.1) f) ∘ₗ F.comulComponent (V := V) n k =
      F.comulComponent (V := W) n k ∘ₗ F.map n f := ext fun x => by
  have hd : F.map n (prod id id) (F.map n f x) = F.map n (f.prodMap f) (F.map n (prod id id) x) :=
    LinearMap.congr_fun ((F.map_comp n (prod id id) f).symm.trans
      (F.map_comp n (f.prodMap f) (prod id id))) x
  simpa [comulComponent, hd, ← DirectSum.apply_eq_component] using
    congrArg (· k) (LinearMap.congr_fun (F.prodEquiv_natural f f n) (F.map n (prod id id) x)).symm

/-- Naturality of `mulComponent` with respect to every `f : V →ₗ[R] W`. -/
theorem GradedExpAlg.mulComponent_natural (f : V →ₗ[R] W) (n : ℕ) (k : Fin (n + 1)) :
    F.map n f ∘ₗ F.mulComponent (V := V) n k =
      F.mulComponent (V := W) n k ∘ₗ TensorProduct.map (F.map k.1 f) (F.map (n - k.1) f) :=
  ext fun z => by
    have h := LinearMap.congr_fun (symm_comp_eq_comp_symm (F.prodEquiv_natural f f n))
      (DirectSum.lof R (Fin (n + 1)) (fun j => F.obj V j.1 ⊗[R] F.obj V (n - j.1)) k z)
    change F.map n f (F.map n (id.coprod id) _) = _
    rw [← comp_apply (F.map n f), ← F.map_comp, show f ∘ₗ id.coprod id = id.coprod id ∘ₗ f.prodMap f
      from ext fun ⟨_, _⟩ => by simp, F.map_comp, comp_apply]
    simpa [mulComponent] using congrArg (F.map n (id.coprod id)) h.symm

/-- Convolution sandwich `mulComponent ∘ Φ ∘ comulComponent` preserves `VanishesBelow m` over
arbitrary `[CommRing R]`. -/
theorem GradedExpAlg.vanishesBelow_mulComponent_comp_comulComponent {m : ℕ}
    {D₁ : Module.End R V} {D₂ : Module.End R W} (n : ℕ) (k : Fin (n + 1))
    {Φ : F.obj V k.1 ⊗[R] F.obj V (n - k.1) →ₗ[R] F.obj W k.1 ⊗[R] F.obj W (n - k.1)}
    (hΦ : VanishesBelow m
      (groupTensor (F.map k.1 (1 + D₁) - 1) (F.map (n - k.1) (1 + D₁) - 1))
      (groupTensor (F.map k.1 (1 + D₂) - 1) (F.map (n - k.1) (1 + D₂) - 1)) Φ) :
    VanishesBelow m (F.map n (1 + D₁) - 1) (F.map n (1 + D₂) - 1)
      (F.mulComponent (V := W) n k ∘ₗ Φ ∘ₗ F.comulComponent (V := V) n k) :=
  (hΦ.comp_right (tensorMap_sub_one (F.map k.1 (1 + D₁)) (F.map (n - k.1) (1 + D₁)) ▸
      intertwine_sub_one_iff.mpr (F.comulComponent_natural (1 + D₁) n k).symm)).comp_left
    (tensorMap_sub_one (F.map k.1 (1 + D₂)) (F.map (n - k.1) (1 + D₂)) ▸
      intertwine_sub_one_iff.mpr (F.mulComponent_natural (1 + D₂) n k).symm)

/-- Universal operator Vandermonde identity over `[CommRing R]`. -/
theorem GradedExpAlg.choose_smul_map (f : V →ₗ[R] W) (n : ℕ) (k : Fin (n + 1)) :
    (n.choose k.1) • F.map n f =
      F.mulComponent (V := W) n k ∘ₗ
        TensorProduct.map (F.map k.1 f) (F.map (n - k.1) f) ∘ₗ
        F.comulComponent (V := V) n k := by
  symm
  rw [F.comulComponent_natural f n k, ← comp_assoc]
  dsimp only [mulComponent, comulComponent]
  rw [F.mul_comp_comul W n k, smul_comp, id_comp]

/-- Degree-`1` transport of `VanishesBelow n` via `F.oneEquiv`. -/
theorem GradedExpAlg.vanishesBelow_map_one_iff {n : ℕ} {D₁ : Module.End R V}
    {D₂ : Module.End R W} {T : V →ₗ[R] W} :
    VanishesBelow n (F.map 1 (1 + D₁) - 1) (F.map 1 (1 + D₂) - 1) (F.map 1 T) ↔
      VanishesBelow n D₁ D₂ T := by
  have h1 : ∀ {U : Type u} [AddCommGroup U] [Module R U] (D : Module.End R U),
      (F.oneEquiv U).toLinearMap ∘ₗ (F.map 1 (1 + D) - 1) = D ∘ₗ (F.oneEquiv U).toLinearMap :=
    fun D => by
      have h := intertwine_sub_one_iff.mpr (F.oneEquiv_natural (1 + D))
      rwa [show (1 + D : Module.End R _) - 1 = D by abel] at h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h.of_equiv (F.oneEquiv V) (F.oneEquiv W) (h1 D₁) (h1 D₂)
    rwa [← comp_assoc, F.oneEquiv_natural T, comp_assoc, (F.oneEquiv V).comp_symm, comp_id] at h'
  · have h' := h.of_equiv (F.oneEquiv V).symm (F.oneEquiv W).symm
      (symm_comp_eq_comp_symm (h1 D₁)) (symm_comp_eq_comp_symm (h1 D₂))
    rwa [LinearEquiv.symm_symm, ← comp_assoc, symm_comp_eq_comp_symm (F.oneEquiv_natural T),
      comp_assoc, (F.oneEquiv V).symm_comp, comp_id] at h'

/-- Exact additive convolution expansion `F.map n (f + g)` over `[CommRing R]`. -/
theorem GradedExpAlg.map_add (f g : V →ₗ[R] W) (n : ℕ) :
    F.map n (f + g) = ∑ k : Fin (n + 1),
      F.mulComponent (V := W) n k ∘ₗ TensorProduct.map (F.map k.1 f) (F.map (n - k.1) g) ∘ₗ
        F.comulComponent (V := V) n k := ext fun x => by
  rw [show f + g = id.coprod id ∘ₗ f.prodMap g ∘ₗ prod id id from rfl, F.map_comp, F.map_comp,
    comp_apply, comp_apply, ← (F.prodEquiv W W n).symm_apply_apply (F.map n _ _),
    show (F.prodEquiv W W n) (F.map n (f.prodMap g) _) = DirectSum.lmap _ (F.prodEquiv V V n _)
      from LinearMap.congr_fun (F.prodEquiv_natural f g n) _,
    ← DirectSum.sum_univ_of (F.prodEquiv V V n _), map_sum, map_sum, map_sum]
  simp [mulComponent, comulComponent, DirectSum.lof_eq_of, ← DirectSum.apply_eq_component]

/-- Exact additive perturbation expansion `F.map n (f + g) - F.map n f` over `[CommRing R]`. -/
theorem GradedExpAlg.map_add_sub (f g : V →ₗ[R] W) (n : ℕ) :
    F.map n (f + g) - F.map n f = ∑ k : Fin n,
      F.mulComponent (V := W) n k.castSucc ∘ₗ
        TensorProduct.map (F.map k.1 f) (F.map (n - k.1) g) ∘ₗ
        F.comulComponent (V := V) n k.castSucc := by
  have h0 : F.map n f = F.mulComponent (V := W) n (Fin.last n) ∘ₗ
      TensorProduct.map (F.map (Fin.last n).1 f) (F.map (n - (Fin.last n).1) g) ∘ₗ
      F.comulComponent (V := V) n (Fin.last n) := by
    conv_lhs => rw [← add_zero f, F.map_add f 0 n, Fin.sum_univ_castSucc]
    simp [((Nat.sub_self n).symm ▸ F.map_zero_eq 0 g : F.map (n - n) (0 : V →ₗ[R] W) = _),
      fun k : Fin n => F.map_zero_of_pos (V := V) (W := W) (by omega : 1 ≤ n - k.1)]
  rw [F.map_add f g n, Fin.sum_univ_castSucc, ← h0, add_sub_cancel_right]
  simp only [Fin.val_castSucc]

/-- Middle-term `VanishesBelow m` transfer for `F.map n (f + g) - F.map n f - F.map n g` over
arbitrary `[CommRing R]`. -/
theorem GradedExpAlg.vanishesBelow_map_add_sub_sub {m : ℕ} {D₁ : Module.End R V}
    {D₂ : Module.End R W} {f g : V →ₗ[R] W} {n : ℕ} (hn : 1 ≤ n)
    (hmid : ∀ k : ℕ, 0 < k → k < n →
      VanishesBelow m (groupTensor (F.map k (1 + D₁) - 1) (F.map (n - k) (1 + D₁) - 1))
        (groupTensor (F.map k (1 + D₂) - 1) (F.map (n - k) (1 + D₂) - 1))
        (TensorProduct.map (F.map k f) (F.map (n - k) g))) :
    VanishesBelow m (F.map n (1 + D₁) - 1) (F.map n (1 + D₂) - 1)
      (F.map n (f + g) - F.map n f - F.map n g) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hzero : F.map (n' + 1) g = F.mulComponent (V := W) (n' + 1) (0 : Fin (n' + 2)) ∘ₗ
      TensorProduct.map (F.map (0 : Fin (n' + 2)).1 f) (F.map (n' + 1 - (0 : Fin (n' + 2)).1) g) ∘ₗ
      F.comulComponent (V := V) (n' + 1) (0 : Fin (n' + 2)) := by
    conv_lhs => rw [← zero_add g, F.map_add 0 g (n' + 1), Fin.sum_univ_succ]
    have hsum0 : ∑ k : Fin (n' + 1), F.mulComponent (V := W) (n' + 1) k.succ ∘ₗ
        TensorProduct.map (F.map k.succ.1 (0 : V →ₗ[R] W)) (F.map (n' + 1 - k.succ.1) g) ∘ₗ
        F.comulComponent (V := V) (n' + 1) k.succ = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [F.map_zero_of_pos (V := V) (W := W) (show 1 ≤ k.succ.1 by simp)]
        simp
    rw [hsum0, add_zero,
      show F.map (0 : Fin (n' + 2)).1 (0 : V →ₗ[R] W) = F.map (0 : Fin (n' + 2)).1 f from
        F.map_zero_eq 0 f]
  rw [F.map_add_sub f g (n' + 1), Fin.sum_univ_succ]
  have h0eq : F.mulComponent (V := W) (n' + 1) (0 : Fin (n' + 1)).castSucc ∘ₗ
      TensorProduct.map (F.map (0 : Fin (n' + 1)).1 f) (F.map (n' + 1 - (0 : Fin (n' + 1)).1) g) ∘ₗ
      F.comulComponent (V := V) (n' + 1) (0 : Fin (n' + 1)).castSucc = F.map (n' + 1) g :=
    hzero.symm
  rw [h0eq, add_sub_cancel_left]
  refine VanishesBelow.sum fun k _ => ?_
  simpa [Fin.val_castSucc, Fin.val_succ] using
    F.vanishesBelow_mulComponent_comp_comulComponent (n' + 1) k.succ.castSucc
      (hmid (k.1 + 1) (Nat.succ_pos _) (by omega))

/-- Iterated comultiplication `F.obj V a →ₗ[R] iterTensor R V a`. -/
noncomputable def GradedExpAlg.iterComul (V : Type u) [AddCommGroup V] [Module R V] :
    ∀ a, F.obj V a →ₗ[R] iterTensor R V a
  | 0 => (F.zeroEquiv V).toLinearMap
  | a + 1 => TensorProduct.map (F.oneEquiv V).toLinearMap (iterComul V a) ∘ₗ
      F.comulComponent (V := V) (a + 1) ⟨1, by omega⟩

/-- Iterated multiplication `iterTensor R V a →ₗ[R] F.obj V a`. -/
noncomputable def GradedExpAlg.iterMul (V : Type u) [AddCommGroup V] [Module R V] :
    ∀ a, iterTensor R V a →ₗ[R] F.obj V a
  | 0 => (F.zeroEquiv V).symm.toLinearMap
  | a + 1 => F.mulComponent (V := V) (a + 1) ⟨1, by omega⟩ ∘ₗ
      TensorProduct.map (F.oneEquiv V).symm.toLinearMap (iterMul V a)

/-- Naturality of `iterComul` with respect to every `f : V →ₗ[R] W`. -/
theorem GradedExpAlg.iterComul_natural (f : V →ₗ[R] W) :
    ∀ a, iterTensorMap f a ∘ₗ F.iterComul V a = F.iterComul W a ∘ₗ F.map a f
  | 0 => (F.zeroEquiv_natural f).symm
  | a + 1 => by
    rw [iterComul, iterComul, iterTensorMap, ← comp_assoc, ← TensorProduct.map_comp,
      ← F.oneEquiv_natural, iterComul_natural f a, TensorProduct.map_comp, comp_assoc, comp_assoc]
    exact congrArg _ (F.comulComponent_natural f (a + 1) ⟨1, by omega⟩)

/-- Naturality of `iterMul` with respect to every `f : V →ₗ[R] W`. -/
theorem GradedExpAlg.iterMul_natural (f : V →ₗ[R] W) :
    ∀ a, F.map a f ∘ₗ F.iterMul V a = F.iterMul W a ∘ₗ iterTensorMap f a
  | 0 => (symm_comp_eq_comp_symm (e₁ := F.zeroEquiv V) (e₂ := F.zeroEquiv W)
      (by simpa [iterTensorMap] using F.zeroEquiv_natural f)).symm
  | a + 1 => by
    rw [iterMul, iterMul, iterTensorMap, ← comp_assoc, F.mulComponent_natural, comp_assoc,
      comp_assoc, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      (symm_comp_eq_comp_symm (F.oneEquiv_natural f)).symm]
    exact congrArg _ (congrArg (TensorProduct.map _) (iterMul_natural f a))

/-- Factorial retraction identity `iterMul V a ∘ₗ iterComul V a = a! • id`. -/
theorem GradedExpAlg.iterMul_comp_iterComul (V : Type u) [AddCommGroup V] [Module R V] :
    ∀ a, F.iterMul V a ∘ₗ F.iterComul V a = a.factorial • LinearMap.id
  | 0 => by simp [iterMul, iterComul]
  | a + 1 => by
    change F.mulComponent (V := V) (a + 1) ⟨1, by omega⟩ ∘ₗ
      ((TensorProduct.map _ (F.iterMul V a) ∘ₗ TensorProduct.map _ (F.iterComul V a)) ∘ₗ
        F.comulComponent (V := V) (a + 1) ⟨1, by omega⟩) = _
    rw [← TensorProduct.map_comp, (F.oneEquiv V).symm_comp, iterMul_comp_iterComul V a,
      (TensorProduct.ext' fun _ _ => by
        simp only [TensorProduct.map_tmul, id_apply, LinearMap.smul_apply,
          ← Nat.cast_smul_eq_nsmul R, TensorProduct.tmul_smul] :
        TensorProduct.map _ _ = a.factorial • LinearMap.id), smul_comp, comp_smul, id_comp,
      Nat.factorial_succ, mul_comm, mul_smul]
    simpa only [mulComponent, comulComponent, Nat.choose_one_right] using
      congrArg (a.factorial • ·) (F.mul_comp_comul V (a + 1) ⟨1, by omega⟩)

/-- Equivariant retract of `F.obj V a` into `iterTensor R V a` whenever `a! ∈ Rˣ`. -/
noncomputable def GradedExpAlg.iterTensorRetract {D : Module.End R V} {a : ℕ}
    (hfact : IsUnit (a.factorial : R)) :
    SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R)
      (F.map a (1 + D) - 1) (iterGroupTensor D a) where
  i := F.iterComul V a
  r := (hfact.unit⁻¹ : Rˣ) • F.iterMul V a
  retract := by
    rw [smul_comp, F.iterMul_comp_iterComul V a, Units.smul_def, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, show ((hfact.unit⁻¹ : Rˣ) : R) * (a.factorial : R) = 1 by simp, one_smul]
  intertwine_i := iterTensorMap_one_add_sub_one D a ▸
    intertwine_sub_one_iff.mpr (F.iterComul_natural (1 + D) a).symm
  intertwine_r := iterTensorMap_one_add_sub_one D a ▸
    intertwine_sub_one_iff.mpr (by rw [smul_comp, comp_smul, F.iterMul_natural])

/-- Ring-level single-block-to-single-block radical-map negligibility in degrees `p ≤ m ≤ d`. -/
def HasSingleBlockSplitting (p d : ℕ) : Prop :=
  ∀ {a b : ℕ}, 1 ≤ a → a ≤ p → 1 ≤ b → b ≤ p →
    ∀ {T : (Fin a → R) →ₗ[R] (Fin b → R)},
      IsInRad p (JordanBlock.shift R a) (JordanBlock.shift R b) T → ∀ {m : ℕ}, p ≤ m → m ≤ d →
      IsNegligible p (F.map m (JordanBlock.unip R a) - 1)
        (F.map m (JordanBlock.unip R b) - 1) (F.map m T)

/-- `HasSingleBlockSplitting F p d` holds vacuously whenever `d < p`. -/
theorem HasSingleBlockSplitting.of_lt {p d : ℕ} (hd : d < p) : HasSingleBlockSplitting F p d :=
  fun _ _ _ _ _ _ _ hpm hmd => absurd (le_trans hpm hmd) (not_le.mpr hd)

end RingAPI

end Core
