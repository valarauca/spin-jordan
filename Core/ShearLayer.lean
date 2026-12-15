/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.GradedExpAlg
import ForMathlib.RingTheory.GradedAlgebra.ComulShift
import ForMathlib.RepresentationTheory.SL2.GradedPower
import ForMathlib.LinearAlgebra.End.LayerSplit

/-!
# Ring-Level Shear-Layer Functor and Cross-Term Retract for `GradedExpAlg`

Universal `[CommRing R]` shear-layer functor (`shearEnd`, `shearLayer`, `shearLayerMap`,
`shearLayerProdEquiv`, `shearLayerZero{Left,Right}Equiv`) and factorial-unit cross-term retract
`GradedExpAlg.shearLayer_crossTerm_retract`.
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u

section Helpers

variable {R : Type u} [CommRing R]
  {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]

/-- Vertical pasting of two commuting linear-map squares. -/
theorem comp_square {M₃ N₃ : Type*} [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]
    {f₁ : M₁ →ₗ[R] M₂} {g₁ : M₂ →ₗ[R] M₃} {f₂ : N₁ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] N₃}
    {a : M₁ →ₗ[R] N₁} {b : M₂ →ₗ[R] N₂} {c : M₃ →ₗ[R] N₃}
    (h₁ : f₂ ∘ₗ a = b ∘ₗ f₁) (h₂ : g₂ ∘ₗ b = c ∘ₗ g₁) :
    (g₂ ∘ₗ f₂) ∘ₗ a = c ∘ₗ (g₁ ∘ₗ f₁) := by
  rw [comp_assoc, h₁, ← comp_assoc, h₂, comp_assoc]

theorem bottomLayer_equiv_natural {D₁ : Module.End R M₁} {D₂ : Module.End R M₂}
    {E₁ : Module.End R N₁} {E₂ : Module.End R N₂}
    (e₁ : M₁ ≃ₗ[R] M₂) (he₁ : e₁.toLinearMap ∘ₗ D₁ = D₂ ∘ₗ e₁.toLinearMap)
    (e₂ : N₁ ≃ₗ[R] N₂) (he₂ : e₂.toLinearMap ∘ₗ E₁ = E₂ ∘ₗ e₂.toLinearMap)
    {T : M₁ →ₗ[R] N₁} {T' : M₂ →ₗ[R] N₂}
    (hT : T ∘ₗ D₁ = E₁ ∘ₗ T) (hT' : T' ∘ₗ D₂ = E₂ ∘ₗ T')
    (hsq : e₂.toLinearMap ∘ₗ T = T' ∘ₗ e₁.toLinearMap) (k : ℕ) :
    (BottomLayer.equiv e₂ he₂ k).toLinearMap ∘ₗ BottomLayer.map hT k =
      BottomLayer.map hT' k ∘ₗ (BottomLayer.equiv e₁ he₁ k).toLinearMap :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hsq v))

/-- Permute `((M₁ × M₂) × (M₁ × M₂))` to `(M₁ × M₁) × (M₂ × M₂)`. -/
def prodProdProdComm (R M₁ M₂ : Type*) [Semiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] :
    ((M₁ × M₂) × (M₁ × M₂)) ≃ₗ[R] (M₁ × M₁) × (M₂ × M₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
theorem directSumEquiv_natural {ι : Type*}
    {G₁ G₂ : ι → Type*} [∀ i, AddCommGroup (G₁ i)] [∀ i, Module R (G₁ i)]
    [∀ i, AddCommGroup (G₂ i)] [∀ i, Module R (G₂ i)]
    {N₁ : ∀ i, Module.End R (G₁ i)} {N₂ : ∀ i, Module.End R (G₂ i)}
    {T : ∀ i, G₁ i →ₗ[R] G₂ i} (hT : ∀ i, T i ∘ₗ N₁ i = N₂ i ∘ₗ T i) (k : ℕ) :
    (BottomLayer.directSumEquiv N₂ k).toLinearMap ∘ₗ
        BottomLayer.map (DirectSum.linearMap_ext R fun i => LinearMap.ext fun v => by
          simpa only [comp_apply, DirectSum.lmap_lof] using
            congrArg (DirectSum.lof R ι G₂ i) (LinearMap.congr_fun (hT i) v) :
          DirectSum.lmap T ∘ₗ DirectSum.lmap N₁ = DirectSum.lmap N₂ ∘ₗ DirectSum.lmap T) k =
      DirectSum.lmap (fun i => BottomLayer.map (hT i) k) ∘ₗ
        (BottomLayer.directSumEquiv N₁ k).toLinearMap := by
  refine (LinearMap.cancel_right (BottomLayer.directSumEquiv N₁ k).symm.surjective).mp ?_
  refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
  apply (BottomLayer.directSumEquiv N₂ k).symm.injective
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, DirectSum.lmap_lof]
  rw [BottomLayer.directSumEquiv_symm_lof, BottomLayer.directSumEquiv_symm_lof]
  induction x using Submodule.Quotient.induction_on with | _ v =>
  exact congrArg Submodule.Quotient.mk (Subtype.ext (DirectSum.lmap_lof T i v.1))

theorem bottomLayer_lTensorEquiv_rTensor [Module.Free R M₁] [Module.Free R M₂]
    (f : M₁ →ₗ[R] M₂) (D : Module.End R N₁) (k : ℕ) :
    BottomLayer.map (TensorProduct.ext' fun _ _ => rfl :
        f.rTensor N₁ ∘ₗ D.lTensor M₁ = D.lTensor M₂ ∘ₗ f.rTensor N₁) k ∘ₗ
        (BottomLayer.lTensorEquiv M₁ D k).toLinearMap =
      (BottomLayer.lTensorEquiv M₂ D k).toLinearMap ∘ₗ f.rTensor (BottomLayer D k) := by
  simpa [BottomLayer.map_id, LinearMap.rTensor] using BottomLayer.lTensorEquiv_natural f
    ((LinearMap.id_comp D).trans (LinearMap.comp_id D).symm) k

theorem tensorTensorTensorComm_rTensor_map {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]
    (f₁ : M₁ →ₗ[R] N₁) (f₂ : M₂ →ₗ[R] N₂) :
    (TensorProduct.tensorTensorTensorComm R N₁ W₁ N₂ W₂).toLinearMap ∘ₗ
        TensorProduct.map (f₁.rTensor W₁) (f₂.rTensor W₂) =
      (TensorProduct.map f₁ f₂).rTensor (W₁ ⊗[R] W₂) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R M₁ W₁ M₂ W₂).toLinearMap := by
  ext m₁ w₁ m₂ w₂
  simp

end Helpers

section ShearFunctor

variable {R : Type u} [CommRing R] (F : GradedExpAlg R)
  {M N P M₁ M₂ N₁ N₂ : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]

/-- Shear nilpotent shift `F.map n (prodShear R M) - 1` on `F.obj (M × M) n`. -/
noncomputable def GradedExpAlg.shearEnd (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) :
    Module.End R (F.obj (M × M) n) :=
  F.map n (LinearMap.prodShear R M) - 1

theorem GradedExpAlg.shearEnd_zero : F.shearEnd M 0 = 0 := by
  rw [shearEnd, F.map_zero_eq _ LinearMap.id, F.map_id, ← Module.End.one_eq_id, sub_self]

theorem GradedExpAlg.shearEnd_natural (f : M →ₗ[R] N) (n : ℕ) :
    F.map n (f.prodMap f) ∘ₗ F.shearEnd M n = F.shearEnd N n ∘ₗ F.map n (f.prodMap f) :=
  intertwine_sub_one_iff.mpr <| by
    rw [← F.map_comp, ← F.map_comp, LinearMap.prodMap_comp_prodShear]

/-- `k`-th bottom layer of the shear shift `F.shearEnd M n` on `F.obj (M × M) n`. -/
abbrev GradedExpAlg.shearLayer (M : Type u) [AddCommGroup M] [Module R M] (n k : ℕ) : Type u :=
  BottomLayer (F.shearEnd M n) k

/-- Functorial action of `f : M →ₗ[R] N` on `F.shearLayer _ n k`. -/
noncomputable def GradedExpAlg.shearLayerMap (f : M →ₗ[R] N) (n k : ℕ) :
    F.shearLayer M n k →ₗ[R] F.shearLayer N n k :=
  BottomLayer.map (F.shearEnd_natural f n) k

/-- Functorial action of `(f₁, f₂)` on the `(a, b, k)` product shear-layer summand. -/
noncomputable def GradedExpAlg.shearProdSummandMap (f₁ : M₁ →ₗ[R] N₁) (f₂ : M₂ →ₗ[R] N₂)
    (a b k : ℕ) :
    BottomLayer (groupTensor (F.shearEnd M₁ a) (F.shearEnd M₂ b)) k →ₗ[R]
      BottomLayer (groupTensor (F.shearEnd N₁ a) (F.shearEnd N₂ b)) k :=
  BottomLayer.map (tensorMap_comp_groupTensor (F.shearEnd_natural f₁ a)
    (F.shearEnd_natural f₂ b)) k

theorem GradedExpAlg.shearLayerMap_id (n k : ℕ) :
    F.shearLayerMap (LinearMap.id : M →ₗ[R] M) n k = LinearMap.id :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext (by
      change F.map n (LinearMap.id.prodMap LinearMap.id) v = v
      rw [LinearMap.prodMap_id, F.map_id, id_apply]))

theorem GradedExpAlg.shearLayerMap_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) (n k : ℕ) :
    F.shearLayerMap (g ∘ₗ f) n k = F.shearLayerMap g n k ∘ₗ F.shearLayerMap f n k := by
  have hcomp : F.map n ((g ∘ₗ f).prodMap (g ∘ₗ f)) =
      F.map n (g.prodMap g) ∘ₗ F.map n (f.prodMap f) := by
    rw [← F.map_comp]
    exact congrArg (F.map n) (LinearMap.ext fun ⟨_, _⟩ => rfl)
  exact (BottomLayer.map_congr hcomp (F.shearEnd_natural (g ∘ₗ f) n)
    (comp_square (F.shearEnd_natural f n) (F.shearEnd_natural g n)) k).trans
    (BottomLayer.map_comp (F.shearEnd_natural f n) (F.shearEnd_natural g n) _ k)

theorem GradedExpAlg.shearLayerMap_intertwine_sub_one {D₁ : Module.End R M} {D₂ : Module.End R N}
    {f : M →ₗ[R] N} (hf : f ∘ₗ D₁ = D₂ ∘ₗ f) (n k : ℕ) :
    F.shearLayerMap f n k ∘ₗ (F.shearLayerMap (1 + D₁) n k - 1) =
      (F.shearLayerMap (1 + D₂) n k - 1) ∘ₗ F.shearLayerMap f n k :=
  intertwine_sub_one_iff.mpr <| by
    simp only [← F.shearLayerMap_comp, comp_add, add_comp, Module.End.one_eq_id, comp_id, id_comp,
      hf]

theorem GradedExpAlg.shearLayerMap_one_add_sub_one_pow {q : ℕ} (hq : 1 ≤ q)
    (hchoose : ∀ j, 0 < j → j < q → (q.choose j : R) = 0) (D : Module.End R M) (n k : ℕ) :
    (F.shearLayerMap (1 + D) n k - 1) ^ q = F.shearLayerMap (1 + D ^ q) n k - 1 := by
  have hi (A : Module.End R M) :
      (F.map n ((1 + A).prodMap (1 + A)) - 1) ∘ₗ F.shearEnd M n =
        F.shearEnd M n ∘ₗ (F.map n ((1 + A).prodMap (1 + A)) - 1) := by
    rw [sub_comp, comp_sub, F.shearEnd_natural,
      show (1 : Module.End R _) ∘ₗ F.shearEnd M n = F.shearEnd M n ∘ₗ 1 from rfl]
  have hs (A : Module.End R M) : F.shearLayerMap (1 + A) n k - 1 = BottomLayer.map (hi A) k := by
    change BottomLayer.map (F.shearEnd_natural (1 + A) n) k - LinearMap.id = _
    rw [← BottomLayer.map_id (F.shearEnd M n) k, ← BottomLayer.map_sub]
  have hpow_prod : ∀ r, (D.prodMap D) ^ r = (D ^ r).prodMap (D ^ r) := fun r => by
    induction r with
    | zero => exact LinearMap.ext fun _ => rfl
    | succ r ih => exact (pow_succ (D.prodMap D) r).trans <| ih ▸ (pow_succ D r).symm ▸
        LinearMap.ext fun _ => rfl
  have hpow : (F.map n ((1 + D).prodMap (1 + D)) - 1) ^ q =
      F.map n ((1 + D ^ q).prodMap (1 + D ^ q)) - 1 := by
    rw [show (1 + D).prodMap (1 + D) = (1 : Module.End R (M × M)) + D.prodMap D from
        LinearMap.ext fun ⟨_, _⟩ => rfl,
      F.map_one_add_sub_one_pow hq hchoose (D.prodMap D) n, hpow_prod q]
    exact congrArg (fun g => F.map n g - 1) (LinearMap.ext fun ⟨_, _⟩ => rfl)
  rw [hs D, hs (D ^ q), BottomLayer.map_pow]
  exact BottomLayer.map_congr hpow _ _ k

/-- Functorial linear equivalence `F.shearLayer M n k ≃ₗ[R] F.shearLayer N n k`. -/
noncomputable def GradedExpAlg.shearLayerEquiv (e : M ≃ₗ[R] N) (n k : ℕ) :
    F.shearLayer M n k ≃ₗ[R] F.shearLayer N n k :=
  LinearEquiv.ofFunctorComp (F₁ := (F.shearLayerMap · n k)) (F₂ := (F.shearLayerMap · n k)) e
    (F.shearLayerMap e.toLinearMap n k) (F.shearLayerMap e.symm.toLinearMap n k)
    (F.shearLayerMap_comp _ _ n k) (F.shearLayerMap_comp _ _ n k)
    (F.shearLayerMap_id n k) (F.shearLayerMap_id n k)

theorem GradedExpAlg.subsingleton_shearLayer_of_subsingleton [Subsingleton M] {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) : Subsingleton (F.shearLayer M n k) := by
  have : Subsingleton (F.obj (M × M) n) := F.subsingleton_of_subsingleton_of_pos hn
  exact ⟨fun a b => Submodule.Quotient.induction_on _ a fun _ =>
    Submodule.Quotient.induction_on _ b fun _ =>
      congrArg Submodule.Quotient.mk (Subtype.ext (Subsingleton.elim _ _))⟩

/-- Product splitting of `F.shearLayer (M₁ × M₂) n k` into a direct sum of `groupTensor`
bottom layers. -/
noncomputable def GradedExpAlg.shearLayerProdEquiv (n k : ℕ) :
    F.shearLayer (M₁ × M₂) n k ≃ₗ[R]
      ⨁ j : Fin (n + 1),
        BottomLayer (groupTensor (F.shearEnd M₁ j.1) (F.shearEnd M₂ (n - j.1))) k :=
  have h1 : (F.mapEquiv n (prodProdProdComm R M₁ M₂)).toLinearMap ∘ₗ F.shearEnd (M₁ × M₂) n =
      (F.map n ((LinearMap.prodShear R M₁).prodMap (LinearMap.prodShear R M₂)) - 1) ∘ₗ
        (F.mapEquiv n (prodProdProdComm R M₁ M₂)).toLinearMap :=
    intertwine_sub_one_iff.mpr <| by
      change F.map n _ ∘ₗ F.map n _ = F.map n _ ∘ₗ F.map n _
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg (F.map n) (LinearMap.ext fun _ => rfl)
  have h2 : (F.prodEquiv (M₁ × M₁) (M₂ × M₂) n).toLinearMap ∘ₗ
        (F.map n ((LinearMap.prodShear R M₁).prodMap (LinearMap.prodShear R M₂)) - 1) =
      DirectSum.lmap (fun j : Fin (n + 1) =>
        groupTensor (F.shearEnd M₁ j.1) (F.shearEnd M₂ (n - j.1))) ∘ₗ
        (F.prodEquiv (M₁ × M₁) (M₂ × M₂) n).toLinearMap := by
    convert intertwine_sub_one_iff.mpr (F.prodEquiv_natural (LinearMap.prodShear R M₁)
      (LinearMap.prodShear R M₂) n) using 2
    exact DirectSum.linearMap_ext R fun j => LinearMap.ext fun z => by
      simp [shearEnd, ← tensorMap_sub_one, map_sub]
  (BottomLayer.equiv
    ((F.mapEquiv n (prodProdProdComm R M₁ M₂)).trans (F.prodEquiv (M₁ × M₁) (M₂ × M₂) n))
    (trans_intertwine h1 h2) k).trans (BottomLayer.directSumEquiv _ k)

theorem GradedExpAlg.shearLayerProdEquiv_natural (f₁ : M₁ →ₗ[R] N₁) (f₂ : M₂ →ₗ[R] N₂) (n k : ℕ) :
    (F.shearLayerProdEquiv (M₁ := N₁) (M₂ := N₂) n k).toLinearMap ∘ₗ
        F.shearLayerMap (f₁.prodMap f₂) n k =
      DirectSum.lmap (fun j : Fin (n + 1) => F.shearProdSummandMap f₁ f₂ j.1 (n - j.1) k) ∘ₗ
        (F.shearLayerProdEquiv (M₁ := M₁) (M₂ := M₂) n k).toLinearMap :=
  comp_square
    (bottomLayer_equiv_natural _ _ _ _ _ _
      (comp_square (by
        change F.map n _ ∘ₗ F.map n _ = F.map n _ ∘ₗ F.map n _
        rw [← F.map_comp, ← F.map_comp]
        exact congrArg (F.map n) (LinearMap.ext fun _ => rfl) :
        (F.mapEquiv n (prodProdProdComm R N₁ N₂)).toLinearMap ∘ₗ
          F.map n ((f₁.prodMap f₂).prodMap (f₁.prodMap f₂)) =
        F.map n ((f₁.prodMap f₁).prodMap (f₂.prodMap f₂)) ∘ₗ
          (F.mapEquiv n (prodProdProdComm R M₁ M₂)).toLinearMap)
        (F.prodEquiv_natural (f₁.prodMap f₁) (f₂.prodMap f₂) n)) k)
    (directSumEquiv_natural (fun j : Fin (n + 1) =>
      tensorMap_comp_groupTensor (F.shearEnd_natural f₁ j.1) (F.shearEnd_natural f₂ (n - j.1))) k)

theorem GradedExpAlg.shearLayerProdEquiv_intertwine_sub_one (D₁ : Module.End R M₁)
    (D₂ : Module.End R M₂) (n k : ℕ) :
    (F.shearLayerProdEquiv (M₁ := M₁) (M₂ := M₂) n k).toLinearMap ∘ₗ
        (F.shearLayerMap (1 + D₁.prodMap D₂) n k - 1) =
      DirectSum.lmap (fun j : Fin (n + 1) =>
        F.shearProdSummandMap (1 + D₁) (1 + D₂) j.1 (n - j.1) k - 1) ∘ₗ
        (F.shearLayerProdEquiv (M₁ := M₁) (M₂ := M₂) n k).toLinearMap := by
  convert intertwine_sub_one_iff.mpr ((show (1 + D₁.prodMap D₂ : Module.End R (M₁ × M₂)) =
    (1 + D₁).prodMap (1 + D₂) from LinearMap.ext fun ⟨_, _⟩ => rfl).symm ▸
      F.shearLayerProdEquiv_natural (1 + D₁) (1 + D₂) n k) using 2
  exact DirectSum.linearMap_ext R fun j => LinearMap.ext fun z => by simp [map_sub]

/-- Left degree-`0` equivalence identifying the `j = 0` summand with `F.shearLayer M₂ n k`. -/
noncomputable def GradedExpAlg.shearLayerZeroLeftEquiv (n k : ℕ) :
    BottomLayer (groupTensor (F.shearEnd M₁ 0) (F.shearEnd M₂ n)) k ≃ₗ[R]
      F.shearLayer M₂ n k :=
  BottomLayer.equiv
    ((TensorProduct.congr (F.zeroEquiv (M₁ × M₁)) (LinearEquiv.refl R _)).trans
      (TensorProduct.lid R _))
    (TensorProduct.ext' fun x y => by simp [F.shearEnd_zero (M := M₁), groupTensor, lieTensor]) k

theorem GradedExpAlg.shearLayerZeroLeftEquiv_natural (f₁ : M₁ →ₗ[R] N₁) (f₂ : M₂ →ₗ[R] N₂)
    (n k : ℕ) :
    (F.shearLayerZeroLeftEquiv (M₁ := N₁) (M₂ := N₂) n k).toLinearMap ∘ₗ
        F.shearProdSummandMap f₁ f₂ 0 n k =
      F.shearLayerMap f₂ n k ∘ₗ
        (F.shearLayerZeroLeftEquiv (M₁ := M₁) (M₂ := M₂) n k).toLinearMap :=
  bottomLayer_equiv_natural _ _ _ _ _ _ (TensorProduct.ext' fun x y => by
    simpa [map_smul] using congrArg (· • F.map n (f₂.prodMap f₂) y)
      (LinearMap.congr_fun (F.zeroEquiv_natural (f₁.prodMap f₁)) x)) k

/-- Right degree-`0` equivalence identifying the `j = n` summand with `F.shearLayer M₁ n k`. -/
noncomputable def GradedExpAlg.shearLayerZeroRightEquiv (n k : ℕ) :
    BottomLayer (groupTensor (F.shearEnd M₁ n) (F.shearEnd M₂ 0)) k ≃ₗ[R]
      F.shearLayer M₁ n k :=
  (BottomLayer.equiv (TensorProduct.comm R _ _) (comm_comp_groupTensor _ _) k).trans
    (F.shearLayerZeroLeftEquiv (M₁ := M₂) (M₂ := M₁) n k)

theorem GradedExpAlg.shearLayerZeroRightEquiv_natural (f₁ : M₁ →ₗ[R] N₁) (f₂ : M₂ →ₗ[R] N₂)
    (n k : ℕ) :
    (F.shearLayerZeroRightEquiv (M₁ := N₁) (M₂ := N₂) n k).toLinearMap ∘ₗ
        F.shearProdSummandMap f₁ f₂ n 0 k =
      F.shearLayerMap f₁ n k ∘ₗ
        (F.shearLayerZeroRightEquiv (M₁ := M₁) (M₂ := M₂) n k).toLinearMap :=
  comp_square
    (bottomLayer_equiv_natural _ _ _ _ _ _ (TensorProduct.ext' fun _ _ => by simp) k)
    (F.shearLayerZeroLeftEquiv_natural f₂ f₁ n k)

end ShearFunctor

section CrossTermRetract

variable {R : Type u} [CommRing R]

/-- Equivalence `iterTensor R (M × M) a ≃ₗ[R] iterTensor R M a ⊗ iterTensor R (Fin 2 → R) a`. -/
noncomputable def iterTensorProdEquiv (R M : Type u) [CommRing R]
    [AddCommGroup M] [Module R M] (a : ℕ) :
    iterTensor R (M × M) a ≃ₗ[R] iterTensor R M a ⊗[R] iterTensor R (Fin 2 → R) a :=
  (iterTensorEquiv (tensorFinTwoEquivProd R M).symm a).trans
    (iterTensorTensorDistrib R M (Fin 2 → R) a)

theorem iterTensorProdEquiv_natural {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a : ℕ) :
    (iterTensorProdEquiv R N a).toLinearMap ∘ₗ iterTensorMap (f.prodMap f) a =
      (iterTensorMap f a).rTensor (iterTensor R (Fin 2 → R) a) ∘ₗ
        (iterTensorProdEquiv R M a).toLinearMap := by
  have h2 := iterTensorTensorDistrib_natural f (LinearMap.id : Module.End R (Fin 2 → R)) a
  rw [iterTensorMap_id] at h2
  exact comp_square (iterTensorEquiv_natural (tensorFinTwoEquivProd R M).symm
    (tensorFinTwoEquivProd R N).symm (symm_comp_eq_comp_symm (tensorFinTwoEquivProd_rTensor f)).symm
    a) h2

theorem iterTensorProdEquiv_shear (M : Type u) [AddCommGroup M] [Module R M] (a : ℕ) :
    (iterTensorProdEquiv R M a).toLinearMap ∘ₗ (iterTensorMap (LinearMap.prodShear R M) a - 1) =
      (iterGroupTensor (JordanBlock.shift R 2) a).lTensor (iterTensor R M a) ∘ₗ
        (iterTensorProdEquiv R M a).toLinearMap := by
  have h2 :=
    iterTensorTensorDistrib_natural (LinearMap.id : Module.End R M) (JordanBlock.unip R 2) a
  rw [iterTensorMap_id] at h2
  have hunip := intertwine_sub_one_iff.mpr <| comp_square (iterTensorEquiv_natural
    (tensorFinTwoEquivProd R M).symm (tensorFinTwoEquivProd R M).symm
    (symm_comp_eq_comp_symm (tensorFinTwoEquivProd_lTensor_unip R M)) a) h2
  rwa [show TensorProduct.map LinearMap.id (iterTensorMap (JordanBlock.unip R 2) a) - 1 =
      (iterGroupTensor (JordanBlock.shift R 2) a).lTensor (iterTensor R M a) from
    TensorProduct.ext' fun x y => by
      simp [← iterTensorMap_one_add_sub_one (JordanBlock.shift R 2) a, JordanBlock.unip]] at hunip

/-- Fixed multiplicity space of the `(a, b, k)` shear-layer cross-term. -/
abbrev shearCrossTermMult (R : Type u) [CommRing R] (a b k : ℕ) : Type u :=
  BottomLayer (groupTensor (iterGroupTensor (JordanBlock.shift R 2) a)
    (iterGroupTensor (JordanBlock.shift R 2) b)) k

section RetractDefs

variable (F : GradedExpAlg R) {M N M₁ M₂ N₁ N₂ : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₁] [Module R M₁] [Module.Free R M₁]
  [AddCommGroup M₂] [Module R M₂] [Module.Free R M₂]
  [AddCommGroup N₁] [Module R N₁] [Module.Free R N₁]
  [AddCommGroup N₂] [Module R N₂] [Module.Free R N₂]

/-- Single-slot shear inclusion `F.obj (M × M) a →ₗ[R] iterTensor R M a ⊗ (Fin 2 → R)^{⊗ a}`. -/
noncomputable def GradedExpAlg.shearIterIncl (a : ℕ) :
    F.obj (M × M) a →ₗ[R] iterTensor R M a ⊗[R] iterTensor R (Fin 2 → R) a :=
  (iterTensorProdEquiv R M a).toLinearMap ∘ₗ F.iterComul (M × M) a

/-- Single-slot shear retraction `iterTensor R M a ⊗ (Fin 2 → R)^{⊗ a} →ₗ[R] F.obj (M × M) a`. -/
noncomputable def GradedExpAlg.shearIterRetr {a : ℕ} (ha : IsUnit (a.factorial : R)) :
    iterTensor R M a ⊗[R] iterTensor R (Fin 2 → R) a →ₗ[R] F.obj (M × M) a :=
  ((ha.unit⁻¹ : Rˣ) • F.iterMul (M × M) a) ∘ₗ (iterTensorProdEquiv R M a).symm.toLinearMap

theorem GradedExpAlg.shearIterIncl_shear (a : ℕ) :
    F.shearIterIncl (M := M) a ∘ₗ F.shearEnd M a =
      (iterGroupTensor (JordanBlock.shift R 2) a).lTensor (iterTensor R M a) ∘ₗ
        F.shearIterIncl (M := M) a :=
  comp_square (intertwine_sub_one_iff.mpr (F.iterComul_natural (LinearMap.prodShear R M) a).symm)
    (iterTensorProdEquiv_shear M a)

theorem GradedExpAlg.shearIterRetr_shear {a : ℕ} (ha : IsUnit (a.factorial : R)) :
    F.shearIterRetr (M := M) ha ∘ₗ
        (iterGroupTensor (JordanBlock.shift R 2) a).lTensor (iterTensor R M a) =
      F.shearEnd M a ∘ₗ F.shearIterRetr (M := M) ha :=
  comp_square (symm_comp_eq_comp_symm (iterTensorProdEquiv_shear M a))
    (intertwine_sub_one_iff.mpr <| by
      change ((ha.unit⁻¹ : Rˣ) • F.iterMul (M × M) a) ∘ₗ _ = _
      rw [smul_comp, comp_smul, F.iterMul_natural])

theorem GradedExpAlg.shearIterIncl_natural (f : M →ₗ[R] N) (a : ℕ) :
    F.shearIterIncl (M := N) a ∘ₗ F.map a (f.prodMap f) =
      (iterTensorMap f a).rTensor _ ∘ₗ F.shearIterIncl (M := M) a :=
  comp_square (F.iterComul_natural (f.prodMap f) a).symm (iterTensorProdEquiv_natural f a)

theorem GradedExpAlg.shearIterRetr_natural (f : M →ₗ[R] N) {a : ℕ}
    (ha : IsUnit (a.factorial : R)) :
    F.shearIterRetr (M := N) ha ∘ₗ (iterTensorMap f a).rTensor _ =
      F.map a (f.prodMap f) ∘ₗ F.shearIterRetr (M := M) ha :=
  comp_square (symm_comp_eq_comp_symm (iterTensorProdEquiv_natural f a)) <| by
    change ((ha.unit⁻¹ : Rˣ) • F.iterMul (N × N) a) ∘ₗ _ = _
    rw [smul_comp, comp_smul, F.iterMul_natural]

theorem GradedExpAlg.shearIterRetr_comp_incl {a : ℕ} (ha : IsUnit (a.factorial : R)) :
    F.shearIterRetr (M := M) ha ∘ₗ F.shearIterIncl (M := M) a = LinearMap.id := by
  rw [shearIterRetr, shearIterIncl, comp_assoc, ← comp_assoc (F.iterComul (M × M) a),
    (iterTensorProdEquiv R M a).symm_comp, id_comp, smul_comp, F.iterMul_comp_iterComul,
    Units.smul_def, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    show ((ha.unit⁻¹ : Rˣ) : R) * (a.factorial : R) = 1 by simp, one_smul]

/-- Canonical inclusion of a shear-layer cross-term into `(M₁^{⊗ a} ⊗ M₂^{⊗ b}) ⊗ W_{a,b,k}`. -/
noncomputable def GradedExpAlg.shearCrossTermIncl (a b k : ℕ) :
    BottomLayer (groupTensor (F.shearEnd M₁ a) (F.shearEnd M₂ b)) k →ₗ[R]
      (iterTensor R M₁ a ⊗[R] iterTensor R M₂ b) ⊗[R] shearCrossTermMult R a b k :=
  (BottomLayer.lTensorEquiv (iterTensor R M₁ a ⊗[R] iterTensor R M₂ b) _ k).symm.toLinearMap ∘ₗ
    BottomLayer.map (comp_square
      (tensorMap_comp_groupTensor (F.shearIterIncl_shear (M := M₁) a)
        (F.shearIterIncl_shear (M := M₂) b))
      (tensorTensorTensorComm_comp_groupTensor _ _)) k

/-- Canonical retraction of `(M₁^{⊗ a} ⊗ M₂^{⊗ b}) ⊗ W_{a,b,k}` onto the cross-term when
`a!, b! ∈ Rˣ`. -/
noncomputable def GradedExpAlg.shearCrossTermRetr {a b : ℕ}
    (ha : IsUnit (a.factorial : R)) (hb : IsUnit (b.factorial : R)) (k : ℕ) :
    (iterTensor R M₁ a ⊗[R] iterTensor R M₂ b) ⊗[R] shearCrossTermMult R a b k →ₗ[R]
      BottomLayer (groupTensor (F.shearEnd M₁ a) (F.shearEnd M₂ b)) k :=
  BottomLayer.map (comp_square
      (symm_comp_eq_comp_symm (tensorTensorTensorComm_comp_groupTensor _ _))
      (tensorMap_comp_groupTensor (F.shearIterRetr_shear (M := M₁) ha)
        (F.shearIterRetr_shear (M := M₂) hb))) k ∘ₗ
    (BottomLayer.lTensorEquiv (iterTensor R M₁ a ⊗[R] iterTensor R M₂ b) _ k).toLinearMap

theorem GradedExpAlg.shearCrossTermRetr_comp_incl {a b : ℕ}
    (ha : IsUnit (a.factorial : R)) (hb : IsUnit (b.factorial : R)) (k : ℕ) :
    F.shearCrossTermRetr (M₁ := M₁) (M₂ := M₂) ha hb k ∘ₗ
        F.shearCrossTermIncl (M₁ := M₁) (M₂ := M₂) a b k = LinearMap.id := by
  rw [shearCrossTermRetr, shearCrossTermIncl, comp_assoc, ← comp_assoc (BottomLayer.map _ k),
    (BottomLayer.lTensorEquiv _ _ k).comp_symm, id_comp]
  refine LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change TensorProduct.map (F.shearIterRetr ha) (F.shearIterRetr hb)
    ((TensorProduct.tensorTensorTensorComm R _ _ _ _).symm
      (TensorProduct.tensorTensorTensorComm R _ _ _ _
        (TensorProduct.map (F.shearIterIncl a) (F.shearIterIncl b) v))) = v
  rw [LinearEquiv.symm_apply_apply, ← comp_apply, ← TensorProduct.map_comp,
    F.shearIterRetr_comp_incl ha, F.shearIterRetr_comp_incl hb, TensorProduct.map_id, id_apply]

theorem GradedExpAlg.shearCrossTermIncl_natural (f₁ : M₁ →ₗ[R] N₁) (f₂ : M₂ →ₗ[R] N₂)
    (a b k : ℕ) :
    F.shearCrossTermIncl (M₁ := N₁) (M₂ := N₂) a b k ∘ₗ F.shearProdSummandMap f₁ f₂ a b k =
      (TensorProduct.map (iterTensorMap f₁ a) (iterTensorMap f₂ b)).rTensor
        (shearCrossTermMult R a b k) ∘ₗ F.shearCrossTermIncl (M₁ := M₁) (M₂ := M₂) a b k := by
  have hpre := comp_square
    ((TensorProduct.map_comp _ _ _ _).symm.trans
      ((congrArg₂ TensorProduct.map (F.shearIterIncl_natural f₁ a)
        (F.shearIterIncl_natural f₂ b)).trans (TensorProduct.map_comp _ _ _ _)))
    (tensorTensorTensorComm_rTensor_map (iterTensorMap f₁ a) (iterTensorMap f₂ b))
  refine comp_square ?_ (symm_comp_eq_comp_symm (bottomLayer_lTensorEquiv_rTensor
    (TensorProduct.map (iterTensorMap f₁ a) (iterTensorMap f₂ b)) _ k).symm)
  exact LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hpre v))

theorem GradedExpAlg.shearCrossTermRetr_natural (f₁ : M₁ →ₗ[R] N₁) (f₂ : M₂ →ₗ[R] N₂) {a b : ℕ}
    (ha : IsUnit (a.factorial : R)) (hb : IsUnit (b.factorial : R)) (k : ℕ) :
    F.shearCrossTermRetr (M₁ := N₁) (M₂ := N₂) ha hb k ∘ₗ
        (TensorProduct.map (iterTensorMap f₁ a) (iterTensorMap f₂ b)).rTensor
          (shearCrossTermMult R a b k) =
      F.shearProdSummandMap f₁ f₂ a b k ∘ₗ F.shearCrossTermRetr (M₁ := M₁) (M₂ := M₂) ha hb k := by
  have hpre := comp_square
    (symm_comp_eq_comp_symm (tensorTensorTensorComm_rTensor_map (iterTensorMap f₁ a)
      (iterTensorMap f₂ b)))
    ((TensorProduct.map_comp _ _ _ _).symm.trans
      ((congrArg₂ TensorProduct.map (F.shearIterRetr_natural f₁ ha)
        (F.shearIterRetr_natural f₂ hb)).trans (TensorProduct.map_comp _ _ _ _)))
  refine comp_square (bottomLayer_lTensorEquiv_rTensor
    (TensorProduct.map (iterTensorMap f₁ a) (iterTensorMap f₂ b)) _ k).symm ?_
  exact LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨v, _⟩ =>
    congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hpre v))

/-- Natural factorial-unit retract of a shear-layer cross-term shift into
`(groupTensor (iterGroupTensor D₁ a) (iterGroupTensor D₂ b)).rTensor W_{a,b,k}`. -/
noncomputable def GradedExpAlg.shearLayer_crossTerm_retract
    {D₁ : Module.End R M₁} {D₂ : Module.End R M₂} {a b : ℕ}
    (ha : IsUnit (a.factorial : R)) (hb : IsUnit (b.factorial : R)) (k : ℕ) :
    SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R)
      (F.shearProdSummandMap (1 + D₁) (1 + D₂) a b k - 1)
      ((groupTensor (iterGroupTensor D₁ a) (iterGroupTensor D₂ b)).rTensor
        (shearCrossTermMult R a b k)) :=
  have hsub : (TensorProduct.map (iterTensorMap (1 + D₁) a) (iterTensorMap (1 + D₂) b)).rTensor
        (shearCrossTermMult R a b k) - 1 =
      (groupTensor (iterGroupTensor D₁ a) (iterGroupTensor D₂ b)).rTensor _ :=
    TensorProduct.ext' fun x y => by
      have hgt : TensorProduct.map (iterTensorMap (1 + D₁) a) (iterTensorMap (1 + D₂) b) - 1 =
          groupTensor (iterGroupTensor D₁ a) (iterGroupTensor D₂ b) := by
        rw [← iterTensorMap_one_add_sub_one D₁ a, ← iterTensorMap_one_add_sub_one D₂ b,
          tensorMap_sub_one]
      simpa [TensorProduct.sub_tmul] using congrArg (· ⊗ₜ[R] y) (LinearMap.congr_fun hgt x)
  { i := F.shearCrossTermIncl (M₁ := M₁) (M₂ := M₂) a b k
    r := F.shearCrossTermRetr (M₁ := M₁) (M₂ := M₂) ha hb k
    retract := F.shearCrossTermRetr_comp_incl ha hb k
    intertwine_i := hsub ▸ intertwine_sub_one_iff.mpr
      (F.shearCrossTermIncl_natural (1 + D₁) (1 + D₂) a b k)
    intertwine_r := hsub ▸ intertwine_sub_one_iff.mpr
      (F.shearCrossTermRetr_natural (1 + D₁) (1 + D₂) ha hb k) }

end RetractDefs

end CrossTermRetract

end Core
