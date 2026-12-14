/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.Ver3Alg
import ForMathlib.LinearAlgebra.End.JordanBlockLieTensor
import ForMathlib.LinearAlgebra.End.JordanBlockTensor
import ForMathlib.LinearAlgebra.End.JordanNormalForm

/-!
# `Ver₃` Monoidal Functor and Künneth Equivalences
Ring-level `Ver3`/`Ver3.map`/`Ver3.tensorMapEven`/`Odd` (`IsUnit (2 : R)` for odd), char-`3`
Künneth equivalences `Ver3.tensorEquiv*` (+ naturality), and re-exported `Core.Ver3Alg`. -/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Core

private theorem bijective_of_conj {α β γ δ : Type*} {eT : β ≃ δ} {eS : α ≃ γ}
    {f : α → β} {g : γ → δ} (hcomm : ∀ x, eT (f x) = g (eS x))
    (hg : Function.Bijective g) : Function.Bijective f :=
  (Function.Bijective.of_comp_iff' eT.bijective f).mp
    ((show eT ∘ f = g ∘ eS from funext hcomm).symm ▸ hg.comp eS.bijective)

local instance subsingleton_tensor_of_left {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Subsingleton A] :
    Subsingleton (A ⊗[R] B) :=
  subsingleton_of_forall_eq 0 fun t => TensorProduct.inductionOn t
    (fun a _ => by rw [Subsingleton.elim a 0, TensorProduct.zero_tmul])
    (fun _ _ h1 h2 => by rw [h1, h2, add_zero])

local instance subsingleton_tensor_of_right {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Subsingleton B] :
    Subsingleton (A ⊗[R] B) :=
  (TensorProduct.comm R A B).injective.subsingleton

/-! ### Section 1: Ring-level `Ver3` functor and monoidal maps -/

section Ver3Def

variable {R : Type*} [Ring R]

/-- The `Ver₃` pair `(BottomLayer D 0, BottomLayer D 1)` over an arbitrary `[Ring R]`. -/
abbrev Ver3 {M : Type*} [AddCommGroup M] [Module R M] (D : Module.End R M) : Type _ :=
  BottomLayer D 0 × BottomLayer D 1

/-- Functorial action of an intertwining linear map on `Ver3` over `[Ring R]`. -/
def Ver3.map {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {D_M : Module.End R M} {D_N : Module.End R N} {f : M →ₗ[R] N}
    (hf : f ∘ₗ D_M = D_N ∘ₗ f) : Ver3 D_M →ₗ[R] Ver3 D_N :=
  (BottomLayer.map hf 0).prodMap (BottomLayer.map hf 1)

end Ver3Def

section RingTensorMaps

variable {R M N M' N' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- Even Künneth map `((L₀ M ⊗ L₀ N) × (L₁ M ⊗ L₁ N)) →ₗ[R] L₀ (M ⊗ N)` over `[CommRing R]`
with zero characteristic or unit assumptions. -/
noncomputable def Ver3.tensorMapEven (D_M : Module.End R M) (D_N : Module.End R N) :
    ((BottomLayer D_M 0 ⊗[R] BottomLayer D_N 0) ×
      (BottomLayer D_M 1 ⊗[R] BottomLayer D_N 1)) →ₗ[R] BottomLayer (groupTensor D_M D_N) 0 :=
  (TensorProduct.lift (unipBilinLeft _ (IsUnipBilin.tensorMk D_M D_N) 0 (by simp))).coprod
    (TensorProduct.lift (unipBilin11 _ (IsUnipBilin.tensorMk D_M D_N)))

/-- Odd Künneth map `((L₀ M ⊗ L₁ N) × (L₁ M ⊗ L₀ N)) →ₗ[R] L₁ (M ⊗ N)` over `[CommRing R]`
requiring only `hu2 : IsUnit (2 : R)`. -/
noncomputable def Ver3.tensorMapOdd (hu2 : IsUnit (2 : R))
    (D_M : Module.End R M) (D_N : Module.End R N) :
    ((BottomLayer D_M 0 ⊗[R] BottomLayer D_N 1) ×
      (BottomLayer D_M 1 ⊗[R] BottomLayer D_N 0)) →ₗ[R] BottomLayer (groupTensor D_M D_N) 1 :=
  (TensorProduct.lift
    (unipBilinLeft _ (IsUnipBilin.tensorMk D_M D_N) 1 (by simpa using hu2))).coprod
    (TensorProduct.lift
      (unipBilinRight _ (IsUnipBilin.tensorMk D_M D_N) 1 (by simpa using hu2)))

section Nat

variable {D_M : Module.End R M} {D_N : Module.End R N}
  {D_M' : Module.End R M'} {D_N' : Module.End R N'}
  {f₁ : M →ₗ[R] M'} {f₂ : N →ₗ[R] N'}
  (hf₁ : f₁ ∘ₗ D_M = D_M' ∘ₗ f₁) (hf₂ : f₂ ∘ₗ D_N = D_N' ∘ₗ f₂)

private theorem ver3_coprod_natural {k a₁ b₁ a₂ b₂ : ℕ} {B₁ B₁' B₂ B₂'}
    (h₁ : ∀ x y, BottomLayer.map (tensorMap_comp_groupTensor hf₁ hf₂) k (B₁ x y) =
      B₁' (BottomLayer.map hf₁ a₁ x) (BottomLayer.map hf₂ b₁ y))
    (h₂ : ∀ x y, BottomLayer.map (tensorMap_comp_groupTensor hf₁ hf₂) k (B₂ x y) =
      B₂' (BottomLayer.map hf₁ a₂ x) (BottomLayer.map hf₂ b₂ y)) :
    BottomLayer.map (tensorMap_comp_groupTensor hf₁ hf₂) k ∘ₗ
        ((TensorProduct.lift B₁).coprod (TensorProduct.lift B₂)) =
      ((TensorProduct.lift B₁').coprod (TensorProduct.lift B₂')) ∘ₗ
        (TensorProduct.map (BottomLayer.map hf₁ a₁) (BottomLayer.map hf₂ b₁)).prodMap
          (TensorProduct.map (BottomLayer.map hf₁ a₂) (BottomLayer.map hf₂ b₂)) :=
  LinearMap.ext fun ⟨u, v⟩ => by
    let m := BottomLayer.map (tensorMap_comp_groupTensor hf₁ hf₂) k
    let t (a b : ℕ) := TensorProduct.map (BottomLayer.map hf₁ a) (BottomLayer.map hf₂ b)
    have hL₁ : m ∘ₗ TensorProduct.lift B₁ = TensorProduct.lift B₁' ∘ₗ t a₁ b₁ :=
      TensorProduct.ext' fun x y => by simpa [m, t] using h₁ x y
    have hL₂ : m ∘ₗ TensorProduct.lift B₂ = TensorProduct.lift B₂' ∘ₗ t a₂ b₂ :=
      TensorProduct.ext' fun x y => by simpa [m, t] using h₂ x y
    simpa [m, t] using congrArg₂ (· + ·) (LinearMap.congr_fun hL₁ u) (LinearMap.congr_fun hL₂ v)

private theorem tensorMk_unipBilinLeft_comp (k : ℕ) (huk : IsUnit ((k + 1 : ℕ) : R))
    (x : BottomLayer D_M 0) (y : BottomLayer D_N k) :
    BottomLayer.map (tensorMap_comp_groupTensor hf₁ hf₂) k
        (unipBilinLeft _ (IsUnipBilin.tensorMk D_M D_N) k huk x y) =
      unipBilinLeft _ (IsUnipBilin.tensorMk D_M' D_N') k huk
        (BottomLayer.map hf₁ 0 x) (BottomLayer.map hf₂ k y) :=
  unipBilinLeft_comp (TensorProduct.mk R M N) (IsUnipBilin.tensorMk D_M D_N)
    (IsUnipBilin.tensorMk D_M' D_N') hf₁ hf₂ (tensorMap_comp_groupTensor hf₁ hf₂)
    (fun _ _ => rfl) k huk x y

theorem Ver3.tensorMapEven_natural :
    BottomLayer.map (tensorMap_comp_groupTensor hf₁ hf₂) 0 ∘ₗ Ver3.tensorMapEven D_M D_N =
      Ver3.tensorMapEven D_M' D_N' ∘ₗ
        (TensorProduct.map (BottomLayer.map hf₁ 0) (BottomLayer.map hf₂ 0)).prodMap
          (TensorProduct.map (BottomLayer.map hf₁ 1) (BottomLayer.map hf₂ 1)) :=
  ver3_coprod_natural hf₁ hf₂ (tensorMk_unipBilinLeft_comp hf₁ hf₂ 0 (by simp))
    (unipBilin11_comp (TensorProduct.mk R M N) (IsUnipBilin.tensorMk D_M D_N)
      (IsUnipBilin.tensorMk D_M' D_N') hf₁ hf₂ (tensorMap_comp_groupTensor hf₁ hf₂)
      (fun _ _ => rfl))

theorem Ver3.tensorMapOdd_natural (hu2 : IsUnit (2 : R)) :
    BottomLayer.map (tensorMap_comp_groupTensor hf₁ hf₂) 1 ∘ₗ Ver3.tensorMapOdd hu2 D_M D_N =
      Ver3.tensorMapOdd hu2 D_M' D_N' ∘ₗ
        (TensorProduct.map (BottomLayer.map hf₁ 0) (BottomLayer.map hf₂ 1)).prodMap
          (TensorProduct.map (BottomLayer.map hf₁ 1) (BottomLayer.map hf₂ 0)) :=
  ver3_coprod_natural hf₁ hf₂ (tensorMk_unipBilinLeft_comp hf₁ hf₂ 1 (by simpa using hu2))
    (unipBilinRight_comp (TensorProduct.mk R M N) (IsUnipBilin.tensorMk D_M D_N)
      (IsUnipBilin.tensorMk D_M' D_N') hf₁ hf₂ (tensorMap_comp_groupTensor hf₁ hf₂)
      (fun _ _ => rfl) 1 (by simpa using hu2))

end Nat

end RingTensorMaps

/-! ### Section 2: `Ver3` monoidal Künneth equivalences in characteristic `3` -/

private def Ver3TensorBij {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hu2 : IsUnit (2 : R))
    (D_M : Module.End R M) (D_N : Module.End R N) : Prop :=
  Function.Bijective (Ver3.tensorMapEven D_M D_N) ∧
    Function.Bijective (Ver3.tensorMapOdd hu2 D_M D_N)

section BijectivityTransfers

variable {R : Type u} [CommRing R]

private theorem ver3_bijective_of_equiv {M N M' N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {D_M : Module.End R M} {D_N : Module.End R N}
    {D_M' : Module.End R M'} {D_N' : Module.End R N'}
    (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (he₁ : e₁.toLinearMap ∘ₗ D_M = D_M' ∘ₗ e₁.toLinearMap)
    (he₂ : e₂.toLinearMap ∘ₗ D_N = D_N' ∘ₗ e₂.toLinearMap) (hu2 : IsUnit (2 : R))
    (h : Ver3TensorBij hu2 D_M' D_N') : Ver3TensorBij hu2 D_M D_N := by
  let eM : (M ⊗[R] N) ≃ₗ[R] (M' ⊗[R] N') := LinearEquiv.ofLinearMap (TensorProduct.map ↑e₁ ↑e₂)
    (TensorProduct.map ↑e₁.symm ↑e₂.symm)
    (TensorProduct.ext' fun _ _ => by simp) (TensorProduct.ext' fun _ _ => by simp)
  let eT (k : ℕ) := (BottomLayer.equiv eM (tensorMap_comp_groupTensor he₁ he₂) k).toEquiv
  let eS (a b : ℕ) := TensorProduct.congr (BottomLayer.equiv e₁ he₁ a) (BottomLayer.equiv e₂ he₂ b)
  have heT : ∀ k z, eT k z = BottomLayer.map (tensorMap_comp_groupTensor he₁ he₂) k z := fun k z =>
    Submodule.Quotient.induction_on _ z fun _ => congrArg Submodule.Quotient.mk (Subtype.ext rfl)
  have heS : ∀ a b u, eS a b u =
      TensorProduct.map (BottomLayer.map he₁ a) (BottomLayer.map he₂ b) u := fun a b u =>
    TensorProduct.inductionOn u (fun _ _ => by simp [eS, BottomLayer.equiv_apply])
      (fun _ _ ha hb => by rw [map_add, map_add, ha, hb])
  exact ⟨bijective_of_conj (eT := eT 0) (eS := (eS 0 0).toEquiv.prodCongr (eS 1 1).toEquiv)
      (g := Ver3.tensorMapEven D_M' D_N') (fun ⟨u, v⟩ => by
        simpa [heT, heS] using
          LinearMap.congr_fun (Ver3.tensorMapEven_natural he₁ he₂) (u, v)) h.1,
    bijective_of_conj (eT := eT 1) (eS := (eS 0 1).toEquiv.prodCongr (eS 1 0).toEquiv)
      (g := Ver3.tensorMapOdd hu2 D_M' D_N') (fun ⟨u, v⟩ => by
        simpa [heT, heS] using
          LinearMap.congr_fun (Ver3.tensorMapOdd_natural he₁ he₂ hu2) (u, v)) h.2⟩

private theorem ver3_bijective_comm {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {D_M : Module.End R M} {D_N : Module.End R N}
    (hu2 : IsUnit (2 : R)) (h : Ver3TensorBij hu2 D_N D_M) : Ver3TensorBij hu2 D_M D_N := by
  let tMN := IsUnipBilin.tensorMk D_M D_N
  let tNM := IsUnipBilin.tensorMk D_N D_M
  let eT (k : ℕ) := BottomLayer.equiv (TensorProduct.comm R M N) (comm_comp_groupTensor D_M D_N) k
  let eS0 := (TensorProduct.comm R (BottomLayer D_M 0) (BottomLayer D_N 0)).prodCongr
    ((TensorProduct.comm R (BottomLayer D_M 1) (BottomLayer D_N 1)).trans (LinearEquiv.neg R))
  let eS1 := ((TensorProduct.comm R (BottomLayer D_M 0) (BottomLayer D_N 1)).prodCongr
    (TensorProduct.comm R (BottomLayer D_M 1) (BottomLayer D_N 0))).trans
      (LinearEquiv.prodComm R _ _)
  have h11 : (eT 0).toLinearMap ∘ₗ TensorProduct.lift (unipBilin11 _ tMN) =
      TensorProduct.lift (unipBilin11 _ tNM) ∘ₗ
        ((TensorProduct.comm R _ _).trans (LinearEquiv.neg R)).toLinearMap :=
    TensorProduct.ext' fun x y => by
      have hc := unipBilin11_comp (TensorProduct.mk R M N) tMN tNM.flip
        (rfl : LinearMap.id ∘ₗ D_M = D_M ∘ₗ LinearMap.id)
        (rfl : LinearMap.id ∘ₗ D_N = D_N ∘ₗ LinearMap.id) (comm_comp_groupTensor D_M D_N)
        (fun _ _ => rfl) x y
      rw [BottomLayer.map_id, BottomLayer.map_id, LinearMap.id_apply, LinearMap.id_apply,
        unipBilin11_flip (TensorProduct.mk R N M) tNM y x] at hc
      simpa [eT] using hc
  have hL0 : (eT 0).toLinearMap ∘ₗ TensorProduct.lift (unipBilinLeft _ tMN 0 (by simp)) =
      TensorProduct.lift (unipBilinLeft _ tNM 0 (by simp)) ∘ₗ
        (TensorProduct.comm R _ _).toLinearMap :=
    TensorProduct.ext' fun x y => Quotient.inductionOn₂ x y fun _ _ => rfl
  have hL1 : (eT 1).toLinearMap ∘ₗ TensorProduct.lift (unipBilinLeft _ tMN 1 (by simpa using hu2)) =
      TensorProduct.lift (unipBilinRight _ tNM 1 (by simpa using hu2)) ∘ₗ
        (TensorProduct.comm R _ _).toLinearMap :=
    TensorProduct.ext' fun x y => Quotient.inductionOn₂ x y fun _ _ => rfl
  have hR1 : (eT 1).toLinearMap ∘ₗ
        TensorProduct.lift (unipBilinRight _ tMN 1 (by simpa using hu2)) =
      TensorProduct.lift (unipBilinLeft _ tNM 1 (by simpa using hu2)) ∘ₗ
        (TensorProduct.comm R _ _).toLinearMap :=
    TensorProduct.ext' fun x y => Quotient.inductionOn₂ x y fun _ _ => rfl
  exact ⟨bijective_of_conj (eT := (eT 0).toEquiv) (eS := eS0.toEquiv)
      (g := Ver3.tensorMapEven D_N D_M) (fun ⟨u, v⟩ => by
        simp only [LinearEquiv.coe_toEquiv, Ver3.tensorMapEven, LinearMap.coprod_apply, map_add]
        exact congrArg₂ (· + ·) (LinearMap.congr_fun hL0 u) (LinearMap.congr_fun h11 v)) h.1,
    bijective_of_conj (eT := (eT 1).toEquiv) (eS := eS1.toEquiv)
      (g := Ver3.tensorMapOdd hu2 D_N D_M) (fun ⟨u, v⟩ => by
        simp only [LinearEquiv.coe_toEquiv, Ver3.tensorMapOdd, LinearMap.coprod_apply, map_add]
        rw [add_comm]
        exact congrArg₂ (· + ·) (LinearMap.congr_fun hR1 v) (LinearMap.congr_fun hL1 u)) h.2⟩

private theorem ver3_bijective_piLeft {ι : Type v} {W : Type w} [Finite ι] [AddCommGroup W]
    [Module R W] {F : ι → Type z} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    (A : ∀ i, Module.End R (F i)) (B : Module.End R W) (hu2 : IsUnit (2 : R))
    (h : ∀ i, Ver3TensorBij hu2 (A i) B) : Ver3TensorBij hu2 (LinearMap.piMap A) B := by
  have := Fintype.ofFinite ι
  let eT (k : ℕ) := (BottomLayer.equiv (tensorPiLeftEquiv (R := R) (F := F) (W := W))
    (tensorPiLeftEquiv_comp_groupTensor A B) k).trans (BottomLayer.piEquiv _ k)
  let eS (k l : ℕ) := (TensorProduct.congr (BottomLayer.piEquiv A k)
    (LinearEquiv.refl R (BottomLayer B l))).trans tensorPiLeftEquiv
  let prodPi (α β : ι → Type (max w z)) : ((∀ i, α i) × (∀ i, β i)) ≃ ∀ i, α i × β i :=
    ⟨fun p i => (p.1 i, p.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
      fun _ => rfl, fun _ => rfl⟩
  have hpA : ∀ i, LinearMap.proj i ∘ₗ LinearMap.piMap A = A i ∘ₗ LinearMap.proj i := fun _ => rfl
  have hidB : LinearMap.id ∘ₗ B = B ∘ₗ LinearMap.id := rfl
  have hT : ∀ k z i, eT k z i = BottomLayer.map (tensorMap_comp_groupTensor (hpA i) hidB) k z :=
    fun k z i => by
      have hpi : LinearMap.proj i ∘ₗ (tensorPiLeftEquiv (R := R) (F := F) (W := W)).toLinearMap =
          TensorProduct.map (LinearMap.proj i) LinearMap.id :=
        TensorProduct.ext' fun _ _ => by simp [tensorPiLeftEquiv, tensorPiRightEquiv]
      exact Quotient.inductionOn z fun x => congrArg Submodule.Quotient.mk <|
        Subtype.ext (LinearMap.congr_fun hpi x.1)
  have hS : ∀ k l u i, eS k l u i =
      TensorProduct.map (BottomLayer.map (hpA i) k) (BottomLayer.map hidB l) u := fun k l u i =>
    TensorProduct.inductionOn u (fun _ _ => by
      simp [eS, tensorPiLeftEquiv, tensorPiRightEquiv, BottomLayer.piEquiv_apply,
        BottomLayer.map_id])
      (fun _ _ ha hb => by simp [map_add, ha, hb])
  exact ⟨bijective_of_conj (eT := (eT 0).toEquiv)
      (eS := ((eS 0 0).toEquiv.prodCongr (eS 1 1).toEquiv).trans (prodPi _ _))
      (g := fun (f : ∀ i, _) i => Ver3.tensorMapEven (A i) B (f i))
      (fun p => funext fun i => by
        rw [LinearEquiv.coe_toEquiv, hT 0 _ i]
        simpa [prodPi, hS] using LinearMap.congr_fun (Ver3.tensorMapEven_natural (hpA i) hidB) p)
      (Equiv.piCongrRight fun i => Equiv.ofBijective _ (h i).1).bijective,
    bijective_of_conj (eT := (eT 1).toEquiv)
      (eS := ((eS 0 1).toEquiv.prodCongr (eS 1 0).toEquiv).trans (prodPi _ _))
      (g := fun (f : ∀ i, _) i => Ver3.tensorMapOdd hu2 (A i) B (f i))
      (fun p => funext fun i => by
        rw [LinearEquiv.coe_toEquiv, hT 1 _ i]
        simpa [prodPi, hS] using
          LinearMap.congr_fun (Ver3.tensorMapOdd_natural (hpA i) hidB hu2) p)
      (Equiv.piCongrRight fun i => Equiv.ofBijective _ (h i).2).bijective⟩

private theorem ver3_bijective_shift_one {N : Type v} [AddCommGroup N] [Module R N]
    (D : Module.End R N) (hu2 : IsUnit (2 : R)) :
    Ver3TensorBij hu2 (JordanBlock.shift R 1) D := by
  let J1 := JordanBlock.shift R 1
  let e : ((Fin 1 → R) ⊗[R] N) ≃ₗ[R] N :=
    (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) R R) (LinearEquiv.refl R N)).trans
      (TensorProduct.lid R N)
  have hs0 : J1 = 0 := LinearMap.ext fun _ => funext fun i => by
    simp [J1, JordanBlock.shift_apply, Fin.eq_zero i]
  have he : e.toLinearMap ∘ₗ groupTensor J1 D = D ∘ₗ e.toLinearMap :=
    TensorProduct.ext' fun _ _ => by simp [e, groupTensor, lieTensor, hs0, map_smul]
  have := JordanBlock.subsingleton_bottomLayer R (d := 1) (k := 1) (Or.inr (by omega))
  let eL (k : ℕ) := (TensorProduct.congr (JordanBlock.bottomLayerEquiv R le_rfl)
    (LinearEquiv.refl R (BottomLayer D k))).trans (TensorProduct.lid R _)
  have hstep : ∀ k (huk : IsUnit ((k + 1 : ℕ) : R)), (BottomLayer.equiv e he k).toLinearMap ∘ₗ
        TensorProduct.lift (unipBilinLeft _ (IsUnipBilin.tensorMk J1 D) k huk) =
      (eL k).toLinearMap := fun k huk =>
    TensorProduct.ext' fun x y => Quotient.inductionOn₂ x y fun m n => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lift.tmul,
        eL, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, TensorProduct.lid_tmul]
      change Submodule.Quotient.mk _ = _ • Submodule.Quotient.mk n
      rw [← Submodule.Quotient.mk_smul]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change e (m.1 ⊗ₜ[R] n.1) =
        (JordanBlock.bottomLayerEquiv R le_rfl (Submodule.Quotient.mk m)) • n.1
      simp [e, JordanBlock.bottomLayerEquiv, BottomLayer.equivRangeOfPowEqZero]
  have hfst : ∀ {α β : Type (max u v)} [Zero β] [Subsingleton β],
      Function.Bijective (Prod.fst : α × β → α) := fun {_ _} _ _ =>
    ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _), fun a => ⟨(a, 0), rfl⟩⟩
  exact ⟨bijective_of_conj (eT := (BottomLayer.equiv e he 0).toEquiv) (eS := Equiv.refl _)
      (g := fun p => eL 0 p.1) (fun ⟨u, v⟩ => by
        simpa [Ver3.tensorMapEven, Subsingleton.elim v 0] using
          LinearMap.congr_fun (hstep 0 (by simp)) u) ((eL 0).bijective.comp hfst),
    bijective_of_conj (eT := (BottomLayer.equiv e he 1).toEquiv) (eS := Equiv.refl _)
      (g := fun p => eL 1 p.1) (fun ⟨u, v⟩ => by
        simpa [Ver3.tensorMapOdd, Subsingleton.elim v 0] using
          LinearMap.congr_fun (hstep 1 (by simpa using hu2)) u) ((eL 1).bijective.comp hfst)⟩

end BijectivityTransfers

section Char3Monoidal

variable {K : Type u} [Field K] [CharP K 3]

private theorem ver3_bijective_shift_three {N : Type*} [AddCommGroup N] [Module K N]
    {D : Module.End K N} (hD : D ^ 3 = 0) :
    Ver3TensorBij (isUnit_two_of_char3 K) (JordanBlock.shift K 3) D := by
  have := JordanBlock.subsingleton_bottomLayer K (d := 3) (k := 0) (Or.inr (by omega))
  have := JordanBlock.subsingleton_bottomLayer K (d := 3) (k := 1) (Or.inr (by omega))
  have hfree := isFreeNilpotent_groupTensor_shift_left (R := K) hD (by omega : 1 ≤ 3)
    fun k hk0 hk3 => by
      have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
      interval_cases k <;> simpa using h3
  have := ((isFreeNilpotent_iff_subsingleton_bottomLayer _ 3).mp hfree).2 0 (by omega)
  have := ((isFreeNilpotent_iff_subsingleton_bottomLayer _ 3).mp hfree).2 1 (by omega)
  exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩,
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

private theorem ver3_bijective_shift_two_two :
    Ver3TensorBij (isUnit_two_of_char3 K) (JordanBlock.shift K 2) (JordanBlock.shift K 2) := by
  have hu2 := isUnit_two_of_char3 K
  let J2 := JordanBlock.shift K 2
  let eCG := groupTensorShiftTwoEquiv (R := K) (b := 2) (by omega) hu2
  have heCG := groupTensorShiftTwoEquiv_intertwine (R := K) (b := 2) (by omega) hu2
  have := JordanBlock.subsingleton_bottomLayer K (d := 2) (k := 0) (Or.inr (by omega))
  have := JordanBlock.subsingleton_bottomLayer K (d := 2 + 1) (k := 0) (Or.inr (by omega))
  have := JordanBlock.subsingleton_bottomLayer K (d := 2 + 1) (k := 1) (Or.inr (by omega))
  have := JordanBlock.subsingleton_bottomLayer K (d := 2 - 1) (k := 1) (Or.inr (by omega))
  refine ⟨?_, ?_⟩
  · let e0 := (BottomLayer.equiv eCG heCG 0).trans (BottomLayer.prodEquiv _ _ 0)
    have : Module.Finite K (BottomLayer J2 1) :=
      Module.Finite.equiv (JordanBlock.bottomLayerEquiv K (d := 2) (by omega)).symm
    have : Module.Finite K (BottomLayer (groupTensor J2 J2) 0) :=
      Module.Finite.equiv (e0.trans ((LinearEquiv.refl K _).prodCongr
        (JordanBlock.bottomLayerEquiv K (d := 2 - 1) (by omega)))).symm
    have hdim_src : Module.finrank K ((BottomLayer J2 0 ⊗[K] BottomLayer J2 0) ×
        (BottomLayer J2 1 ⊗[K] BottomLayer J2 1)) = 1 := by
      rw [Module.finrank_prod, Module.finrank_zero_of_subsingleton, zero_add,
        Module.finrank_tensorProduct,
        (JordanBlock.bottomLayerEquiv K (d := 2) (by omega)).finrank_eq,
        Module.finrank_self, one_mul]
    have hdim_tgt : Module.finrank K (BottomLayer (groupTensor J2 J2) 0) = 1 := by
      rw [e0.finrank_eq, Module.finrank_prod, Module.finrank_zero_of_subsingleton, zero_add,
        (JordanBlock.bottomLayerEquiv K (d := 2 - 1) (by omega)).finrank_eq, Module.finrank_self]
    have hshift : J2 (Pi.single 0 (1 : K)) = Pi.single 1 1 := by
      simpa [J2] using JordanBlock.shift_single K (d := 2) 0 1
    let x₀ : BottomLayer J2 1 := Submodule.Quotient.mk ⟨Pi.single 1 1,
      LinearMap.mem_ker.mpr (by simpa [J2] using JordanBlock.shift_single K (d := 2) 1 1),
      ⟨Pi.single 0 1, by simpa [pow_one] using hshift⟩⟩
    have hne : Ver3.tensorMapEven J2 J2 (0, x₀ ⊗ₜ[K] x₀) ≠ 0 := by
      let ψ : ((Fin 2 → K) ⊗[K] (Fin 2 → K)) →ₗ[K] K := TensorProduct.lift
        (LinearMap.mk₂ K (fun u v => u 1 * v 0 - u 0 * v 1)
          (fun _ _ _ => by simp only [Pi.add_apply]; ring)
          (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
          (fun _ _ _ => by simp only [Pi.add_apply]; ring)
          (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      have hψ : ∀ z, ψ (groupTensor J2 J2 z) = 0 := fun z => TensorProduct.inductionOn z
        (fun u v => by simp [ψ, J2, groupTensor, lieTensor, JordanBlock.shift_apply])
        (fun _ _ h1 h2 => by rw [map_add, map_add, h1, h2, add_zero])
      intro hzero
      have hmk : unipBilin11 _ (IsUnipBilin.tensorMk J2 J2) x₀ x₀ = 0 := by
        simpa [Ver3.tensorMapEven] using hzero
      rw [unipBilin11_mk _ _ hshift hshift, Submodule.Quotient.mk_eq_zero] at hmk
      obtain ⟨w, hw⟩ := hmk.2
      have h0 := congrArg ψ hw
      rw [pow_one, hψ w] at h0
      have h2v : ψ ((Pi.single 1 (1 : K)) ⊗ₜ[K] Pi.single 0 1 -
          (Pi.single 0 (1 : K)) ⊗ₜ[K] Pi.single 1 1) = 2 := by
        simp only [map_sub, ψ, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        ring
      exact hu2.ne_zero (h2v.symm.trans h0.symm)
    have hinj : Function.Injective (Ver3.tensorMapEven J2 J2) :=
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp <| by
        have hpos : 0 < Module.finrank K (LinearMap.range (Ver3.tensorMapEven J2 J2)) :=
          Module.finrank_pos_iff_exists_ne_zero.mpr
            ⟨⟨_, ⟨(0, x₀ ⊗ₜ[K] x₀), rfl⟩⟩, fun h => hne (congrArg Subtype.val h)⟩
        have := LinearMap.finrank_range_add_finrank_ker (Ver3.tensorMapEven J2 J2)
        omega)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim_src.trans hdim_tgt.symm)).mp hinj⟩
  · have := ((BottomLayer.equiv eCG heCG 1).trans
      (BottomLayer.prodEquiv _ _ 1)).injective.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

private theorem ver3_bijective_block {a b : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    Ver3TensorBij (isUnit_two_of_char3 K) (JordanBlock.shift K a) (JordanBlock.shift K b) := by
  have hu2 := isUnit_two_of_char3 K
  by_cases ha : a = 3
  · subst ha
    exact ver3_bijective_shift_three (JordanBlock.shift_pow_eq_zero_of_le K hb3)
  · by_cases hb : b = 3
    · subst hb
      exact ver3_bijective_comm hu2
        (ver3_bijective_shift_three (JordanBlock.shift_pow_eq_zero_of_le K ha3))
    · by_cases ha' : a = 1
      · subst ha'
        exact ver3_bijective_shift_one (JordanBlock.shift K b) hu2
      · by_cases hb' : b = 1
        · subst hb'
          exact ver3_bijective_comm hu2
            (ver3_bijective_shift_one (JordanBlock.shift K a) hu2)
        · obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 2 := by omega
          exact ver3_bijective_shift_two_two

section EquivAPI

variable {M : Type v} {N : Type w}
  [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [Module.Finite K N]

theorem Ver3.tensorMap_bijective {D_M : Module.End K M} {D_N : Module.End K N}
    (hM : D_M ^ 3 = 0) (hN : D_N ^ 3 = 0) :
    Function.Bijective (Ver3.tensorMapEven D_M D_N) ∧
      Function.Bijective (Ver3.tensorMapOdd (isUnit_two_of_char3 K) D_M D_N) := by
  have hu2 := isUnit_two_of_char3 K
  obtain ⟨m, d₁, hd₁, e₁, he₁⟩ := JordanBlock.exists_jordanDecomposition hM
  obtain ⟨n, d₂, hd₂, e₂, he₂⟩ := JordanBlock.exists_jordanDecomposition hN
  refine ver3_bijective_of_equiv e₁ e₂ he₁ he₂ hu2 <|
    ver3_bijective_piLeft (fun i => JordanBlock.shift K (d₁ i))
      (LinearMap.piMap fun j => JordanBlock.shift K (d₂ j)) hu2 fun i =>
    ver3_bijective_comm hu2 <| ver3_bijective_piLeft (fun j => JordanBlock.shift K (d₂ j))
      (JordanBlock.shift K (d₁ i)) hu2 fun j =>
    ver3_bijective_block (hd₂ j).1 (hd₂ j).2 (hd₁ i).1 (hd₁ i).2

/-- Even `Ver₃` Künneth equivalence over `[Field K] [CharP K 3]`. -/
noncomputable def Ver3.tensorEquivEven {D_M : Module.End K M} {D_N : Module.End K N}
    (hM : D_M ^ 3 = 0) (hN : D_N ^ 3 = 0) :
    BottomLayer (groupTensor D_M D_N) 0 ≃ₗ[K]
      (BottomLayer D_M 0 ⊗[K] BottomLayer D_N 0) × (BottomLayer D_M 1 ⊗[K] BottomLayer D_N 1) :=
  (LinearEquiv.ofBijective (Ver3.tensorMapEven D_M D_N) (Ver3.tensorMap_bijective hM hN).1).symm

/-- Odd `Ver₃` Künneth equivalence over `[Field K] [CharP K 3]`. -/
noncomputable def Ver3.tensorEquivOdd {D_M : Module.End K M} {D_N : Module.End K N}
    (hM : D_M ^ 3 = 0) (hN : D_N ^ 3 = 0) :
    BottomLayer (groupTensor D_M D_N) 1 ≃ₗ[K]
      (BottomLayer D_M 0 ⊗[K] BottomLayer D_N 1) × (BottomLayer D_M 1 ⊗[K] BottomLayer D_N 0) :=
  (LinearEquiv.ofBijective (Ver3.tensorMapOdd (isUnit_two_of_char3 K) D_M D_N)
    (Ver3.tensorMap_bijective hM hN).2).symm

/-- Combined `Ver₃` monoidal Künneth equivalence over `[Field K] [CharP K 3]`. -/
noncomputable def Ver3.tensorEquiv {D_M : Module.End K M} {D_N : Module.End K N}
    (hM : D_M ^ 3 = 0) (hN : D_N ^ 3 = 0) :
    Ver3 (groupTensor D_M D_N) ≃ₗ[K]
      ((BottomLayer D_M 0 ⊗[K] BottomLayer D_N 0) × (BottomLayer D_M 1 ⊗[K] BottomLayer D_N 1)) ×
      ((BottomLayer D_M 0 ⊗[K] BottomLayer D_N 1) × (BottomLayer D_M 1 ⊗[K] BottomLayer D_N 0)) :=
  (Ver3.tensorEquivEven hM hN).prodCongr (Ver3.tensorEquivOdd hM hN)

section EquivNat

variable {M' : Type v'} {N' : Type w'}
  [AddCommGroup M'] [Module K M'] [Module.Finite K M']
  [AddCommGroup N'] [Module K N'] [Module.Finite K N']
  {D_M : Module.End K M} {D_N : Module.End K N}
  {D_M' : Module.End K M'} {D_N' : Module.End K N'}
  (hM : D_M ^ 3 = 0) (hN : D_N ^ 3 = 0) (hM' : D_M' ^ 3 = 0) (hN' : D_N' ^ 3 = 0)
  {f₁ : M →ₗ[K] M'} {f₂ : N →ₗ[K] N'}
  (hf₁ : f₁ ∘ₗ D_M = D_M' ∘ₗ f₁) (hf₂ : f₂ ∘ₗ D_N = D_N' ∘ₗ f₂)

theorem Ver3.tensorEquivEven_natural :
    (Ver3.tensorEquivEven hM' hN').toLinearMap ∘ₗ
        BottomLayer.map (tensorMap_comp_groupTensor hf₁ hf₂) 0 =
      (TensorProduct.map (BottomLayer.map hf₁ 0) (BottomLayer.map hf₂ 0)).prodMap
        (TensorProduct.map (BottomLayer.map hf₁ 1) (BottomLayer.map hf₂ 1)) ∘ₗ
        (Ver3.tensorEquivEven hM hN).toLinearMap :=
  LinearMap.ext fun z => (Ver3.tensorEquivEven hM' hN').symm.injective <| by
    simpa [Ver3.tensorEquivEven] using
      LinearMap.congr_fun (Ver3.tensorMapEven_natural hf₁ hf₂) (Ver3.tensorEquivEven hM hN z)

theorem Ver3.tensorEquivOdd_natural :
    (Ver3.tensorEquivOdd hM' hN').toLinearMap ∘ₗ
        BottomLayer.map (tensorMap_comp_groupTensor hf₁ hf₂) 1 =
      (TensorProduct.map (BottomLayer.map hf₁ 0) (BottomLayer.map hf₂ 1)).prodMap
        (TensorProduct.map (BottomLayer.map hf₁ 1) (BottomLayer.map hf₂ 0)) ∘ₗ
        (Ver3.tensorEquivOdd hM hN).toLinearMap :=
  LinearMap.ext fun z => (Ver3.tensorEquivOdd hM' hN').symm.injective <| by
    simpa [Ver3.tensorEquivOdd] using
      LinearMap.congr_fun (Ver3.tensorMapOdd_natural hf₁ hf₂ (isUnit_two_of_char3 K))
        (Ver3.tensorEquivOdd hM hN z)

end EquivNat

end EquivAPI

end Char3Monoidal

end Core
