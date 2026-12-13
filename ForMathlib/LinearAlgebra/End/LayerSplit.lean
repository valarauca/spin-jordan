/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.Layer
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Functorial Splittings of Bigraded Endomorphism Layers

This file proves that the bigraded endomorphism layer functor `Module.End.Layer` commutes with
binary products, arbitrary direct sums (without `[DecidableEq ι]`), arbitrary products,
complementary invariant submodules, and internal direct sums of invariant submodules.

## Main definitions

* `Module.End.Layer.prodEquiv`: binary product splitting `Layer (N₁.prodMap N₂) a b`.
* `Module.End.Layer.directSumEquiv`: direct-sum splitting `Layer (DirectSum.lmap N) a b`
  without `[DecidableEq ι]`.
* `Module.End.Layer.piEquiv`: arbitrary product splitting `Layer (LinearMap.piMap N) a b`
  without `[Fintype ι]` or `[DecidableEq ι]`.
* `Module.End.Layer.equivProdOfIsCompl`: splitting along complementary `N`-invariant submodules.
* `Module.End.Layer.equivDirectSumOfIsInternal`: splitting along an internal direct sum of
  `N`-invariant submodules.
* `Module.End.BottomLayer.equivProdOfIsCompl`, `Module.End.BottomLayer.equivDirectSumOfIsInternal`:
  corresponding splittings for `BottomLayer`.
-/

namespace Module.End

open LinearMap
open scoped DirectSum

section Splittings

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

section ProdSplit

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁] [Module R M₂]
  (N₁ : Module.End R M₁) (N₂ : Module.End R M₂) (a b : ℕ)

/-- Functorial splitting of `Layer` across a binary product of endomorphisms. -/
def Layer.prodEquiv : Layer (N₁.prodMap N₂) a b ≃ₗ[R] Layer N₁ a b × Layer N₂ a b :=
  have hfst : fst R M₁ M₂ ∘ₗ N₁.prodMap N₂ = N₁ ∘ₗ fst R M₁ M₂ := rfl
  have hsnd : snd R M₁ M₂ ∘ₗ N₁.prodMap N₂ = N₂ ∘ₗ snd R M₁ M₂ := rfl
  have hinl : inl R M₁ M₂ ∘ₗ N₁ = N₁.prodMap N₂ ∘ₗ inl R M₁ M₂ := by ext <;> simp
  have hinr : inr R M₁ M₂ ∘ₗ N₂ = N₁.prodMap N₂ ∘ₗ inr R M₁ M₂ := by ext <;> simp
  LinearEquiv.ofLinearMap (prod (Layer.map hfst a b) (Layer.map hsnd a b))
    ((Layer.map hinl a b).coprod (Layer.map hinr a b))
    (LinearMap.ext fun ⟨x, y⟩ => by
      have h1 : fst R M₁ M₂ ∘ₗ inl R M₁ M₂ = LinearMap.id := by ext; rfl
      have h2 : snd R M₁ M₂ ∘ₗ inl R M₁ M₂ = 0 := by ext; rfl
      have h3 : fst R M₁ M₂ ∘ₗ inr R M₁ M₂ = 0 := by ext; rfl
      have h4 : snd R M₁ M₂ ∘ₗ inr R M₁ M₂ = LinearMap.id := by ext; rfl
      ext
      · change Layer.map hfst a b (Layer.map hinl a b x + Layer.map hinr a b y) = x
        rw [map_add, ← comp_apply, ← Layer.map_comp hinl hfst (by rw [h1]; rfl),
          ← comp_apply, ← Layer.map_comp hinr hfst (by rw [h3]; ext; simp)]
        simp [h1, h3]
      · change Layer.map hsnd a b (Layer.map hinl a b x + Layer.map hinr a b y) = y
        rw [map_add, ← comp_apply, ← Layer.map_comp hinl hsnd (by rw [h2]; ext; simp),
          ← comp_apply, ← Layer.map_comp hinr hsnd (by rw [h4]; rfl)]
        simp [h2, h4])
    (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨⟨x₁, x₂⟩, _⟩ => by
      change Submodule.Quotient.mk _ + Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_add]
      refine congrArg Submodule.Quotient.mk (Subtype.ext (Prod.ext ?_ ?_))
      · change x₁ + 0 = x₁; rw [add_zero]
      · change 0 + x₂ = x₂; rw [zero_add])

@[simp]
theorem Layer.prodEquiv_fst (x : Layer (N₁.prodMap N₂) a b) :
    (Layer.prodEquiv N₁ N₂ a b x).1 =
      Layer.map (rfl : fst R M₁ M₂ ∘ₗ N₁.prodMap N₂ = N₁ ∘ₗ fst R M₁ M₂) a b x :=
  rfl

@[simp]
theorem Layer.prodEquiv_snd (x : Layer (N₁.prodMap N₂) a b) :
    (Layer.prodEquiv N₁ N₂ a b x).2 =
      Layer.map (rfl : snd R M₁ M₂ ∘ₗ N₁.prodMap N₂ = N₂ ∘ₗ snd R M₁ M₂) a b x :=
  rfl

@[simp]
theorem Layer.prodEquiv_symm_mk (x : Layer N₁ a b) (y : Layer N₂ a b) :
    (Layer.prodEquiv N₁ N₂ a b).symm (x, y) =
      Layer.map (by ext <;> simp : inl R M₁ M₂ ∘ₗ N₁ = N₁.prodMap N₂ ∘ₗ inl R M₁ M₂) a b x +
      Layer.map (by ext <;> simp : inr R M₁ M₂ ∘ₗ N₂ = N₁.prodMap N₂ ∘ₗ inr R M₁ M₂) a b y :=
  rfl

/-- Functorial splitting of `BottomLayer` across a binary product of endomorphisms. -/
def BottomLayer.prodEquiv (k : ℕ) :
    BottomLayer (N₁.prodMap N₂) k ≃ₗ[R] BottomLayer N₁ k × BottomLayer N₂ k :=
  ((Layer.equivBottomLayer (N₁.prodMap N₂) k).symm.trans (Layer.prodEquiv N₁ N₂ 0 k)).trans
    ((Layer.equivBottomLayer N₁ k).prodCongr (Layer.equivBottomLayer N₂ k))

@[simp]
theorem BottomLayer.prodEquiv_mk (k : ℕ) {x : M₁ × M₂}
    (hx : x ∈ ker (N₁.prodMap N₂) ⊓ range (N₁.prodMap N₂ ^ k)) :
    BottomLayer.prodEquiv N₁ N₂ k (Submodule.Quotient.mk ⟨x, hx⟩) =
      (BottomLayer.map (rfl : fst R M₁ M₂ ∘ₗ N₁.prodMap N₂ = N₁ ∘ₗ fst R M₁ M₂) k
          (Submodule.Quotient.mk ⟨x, hx⟩),
       BottomLayer.map (rfl : snd R M₁ M₂ ∘ₗ N₁.prodMap N₂ = N₂ ∘ₗ snd R M₁ M₂) k
          (Submodule.Quotient.mk ⟨x, hx⟩)) :=
  rfl

end ProdSplit

section IndexedSplits

variable {ι : Type*} {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
  (N : ∀ i, Module.End R (F i)) (a b : ℕ)

theorem Layer.map_component_lof [DecidableEq ι] (j i : ι) (x : Layer (N i) a b) :
    Layer.map (LinearMap.ext fun v => by simp [← DirectSum.apply_eq_component] :
      DirectSum.component R ι F j ∘ₗ DirectSum.lmap N = N j ∘ₗ DirectSum.component R ι F j) a b
      (Layer.map (by ext v; simp :
        DirectSum.lof R ι F i ∘ₗ N i = DirectSum.lmap N ∘ₗ DirectSum.lof R ι F i) a b x) =
      DirectSum.lof R ι (fun k => Layer (N k) a b) i x j := by
  have hc : DirectSum.component R ι F j ∘ₗ DirectSum.lmap N = N j ∘ₗ DirectSum.component R ι F j :=
    LinearMap.ext fun v => by simp [← DirectSum.apply_eq_component]
  have hl : DirectSum.lof R ι F i ∘ₗ N i = DirectSum.lmap N ∘ₗ DirectSum.lof R ι F i := by
    ext v; simp
  rw [← comp_apply, ← Layer.map_comp hl hc (by rw [comp_assoc, hl, ← comp_assoc, hc, comp_assoc])]
  by_cases hij : j = i
  · subst hij
    have hid : DirectSum.component R ι F j ∘ₗ DirectSum.lof R ι F j = LinearMap.id := by
      ext v; simp
    simp [hid, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · have h0 : DirectSum.component R ι F j ∘ₗ DirectSum.lof R ι F i = 0 := by
      ext v; rw [comp_apply, DirectSum.lof_eq_of, ← DirectSum.apply_eq_component,
        DirectSum.of_eq_of_ne _ _ _ hij]; rfl
    simp [h0, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hij]

/-- `DirectSum.linearEquivFunOnFintype` intertwines `DirectSum.lmap` with `LinearMap.piMap`. -/
theorem directSumEquiv_intertwine [Fintype ι] {G : ι → Type*}
    [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)] (T : ∀ i, F i →ₗ[R] G i) :
    (DirectSum.linearEquivFunOnFintype R ι G).toLinearMap ∘ₗ DirectSum.lmap T =
      LinearMap.piMap T ∘ₗ (DirectSum.linearEquivFunOnFintype R ι F).toLinearMap := by
  classical
  refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => funext fun j => ?_
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.lmap_lof]
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of]
  change (DirectSum.of G i (T i x)) j = T j ((DirectSum.of F i x) j)
  by_cases hij : j = i
  · subst hij
    simp [DirectSum.of_eq_same]
  · simp [DirectSum.of_eq_of_ne _ _ _ hij]

/-- Functorial splitting of `Layer` across an arbitrary direct sum (without `[DecidableEq ι]`). -/
noncomputable def Layer.directSumEquiv :
    Layer (DirectSum.lmap N) a b ≃ₗ[R] ⨁ i, Layer (N i) a b := by
  classical
  have hlof : ∀ i, DirectSum.lof R ι F i ∘ₗ N i = DirectSum.lmap N ∘ₗ DirectSum.lof R ι F i :=
    fun i => by ext v; simp
  have hcomp : ∀ i, DirectSum.component R ι F i ∘ₗ DirectSum.lmap N =
      N i ∘ₗ DirectSum.component R ι F i :=
    fun i => LinearMap.ext fun v => by simp [← DirectSum.apply_eq_component]
  let inv : (⨁ i, Layer (N i) a b) →ₗ[R] Layer (DirectSum.lmap N) a b :=
    DirectSum.toModule R ι _ fun i => Layer.map (hlof i) a b
  have hleft : ∀ j (y : ⨁ i, Layer (N i) a b), Layer.map (hcomp j) a b (inv y) = y j :=
    fun j y => DirectSum.induction_on y (by simp)
      (fun i x => by
        rw [← DirectSum.lof_eq_of R]
        simpa [inv] using Layer.map_component_lof N a b j i x)
      (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
  refine (LinearEquiv.ofBijective inv ⟨fun y₁ y₂ h => DFinsupp.ext fun j => ?_, fun z => ?_⟩).symm
  · rw [← hleft j y₁, ← hleft j y₂, h]
  · refine Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ => ?_
    refine ⟨∑ i ∈ x.support, DirectSum.lof R ι _ i
      (Layer.map (hcomp i) a b (Submodule.Quotient.mk ⟨x, hx⟩)), ?_⟩
    let q := (ker (DirectSum.lmap N ^ a) ⊔ range (DirectSum.lmap N ^ (b + 1))).submoduleOf
      (ker (DirectSum.lmap N ^ (a + 1)) ⊓ range (DirectSum.lmap N ^ b))
    have hterm : ∀ i, inv (DirectSum.lof R ι _ i
        (Layer.map (hcomp i) a b (Submodule.Quotient.mk ⟨x, hx⟩))) =
        q.mkQ ⟨DirectSum.lof R ι F i (DirectSum.component R ι F i x),
          ⟨mapsTo_ker_pow (hlof i) (a + 1) (mapsTo_ker_pow (hcomp i) (a + 1) hx.1),
           mapsTo_range_pow (hlof i) b (mapsTo_range_pow (hcomp i) b hx.2)⟩⟩ :=
      fun i => by simp only [inv, DirectSum.toModule_lof]; rfl
    rw [map_sum, Finset.sum_congr rfl fun i _ => hterm i, ← map_sum]
    refine congrArg q.mkQ (Subtype.ext ?_)
    simpa [DirectSum.lof_eq_of, ← DirectSum.apply_eq_component] using DirectSum.sum_support_of x

@[simp]
theorem Layer.directSumEquiv_symm_lof [inst : DecidableEq ι] (i : ι) (x : Layer (N i) a b) :
    (Layer.directSumEquiv N a b).symm (DirectSum.lof R ι _ i x) =
      Layer.map (by ext v; simp :
        DirectSum.lof R ι F i ∘ₗ N i = DirectSum.lmap N ∘ₗ DirectSum.lof R ι F i) a b x := by
  obtain rfl : inst = Classical.decEq ι := Subsingleton.elim _ _
  classical
  unfold Layer.directSumEquiv
  exact DirectSum.toModule_lof (M := fun j => Layer (N j) a b) R i x

@[simp]
theorem Layer.directSumEquiv_apply (x : Layer (DirectSum.lmap N) a b) (i : ι) :
    Layer.directSumEquiv N a b x i =
      Layer.map (LinearMap.ext fun v => by simp [← DirectSum.apply_eq_component] :
        DirectSum.component R ι F i ∘ₗ DirectSum.lmap N = N i ∘ₗ DirectSum.component R ι F i)
        a b x := by
  classical
  generalize hy : Layer.directSumEquiv N a b x = y
  rw [← (Layer.directSumEquiv N a b).symm_apply_apply x, hy]
  exact DirectSum.induction_on y (by simp)
    (fun j z => by
      rw [← DirectSum.lof_eq_of R, Layer.directSumEquiv_symm_lof]
      exact (Layer.map_component_lof N a b i j z).symm)
    (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])

/-- Functorial splitting of `Layer` across an arbitrary product `∀ i, F i`. -/
noncomputable def Layer.piEquiv : Layer (piMap N) a b ≃ₗ[R] ∀ i, Layer (N i) a b := by
  have hproj : ∀ i, proj i ∘ₗ piMap N = N i ∘ₗ proj i := fun _ => rfl
  have hpow : ∀ i k (v : ∀ i, F i), (piMap N ^ k) v i = (N i ^ k) (v i) :=
    fun i k v => LinearMap.congr_fun (comp_pow_eq_pow_comp (hproj i) k) v
  refine LinearEquiv.ofBijective (pi fun i => Layer.map (hproj i) a b) ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    induction z using Submodule.Quotient.induction_on with | _ x =>
    have hmem : ∀ i, ∃ u ∈ ker (N i ^ a), ∃ w, u + (N i ^ (b + 1)) w = x.1 i := fun i => by
      have hi := (Submodule.Quotient.mk_eq_zero
        ((ker (N i ^ a) ⊔ range (N i ^ (b + 1))).submoduleOf _)).mp (congrFun hz i)
      rcases Submodule.mem_sup.mp hi with ⟨u, hu, _, ⟨w, rfl⟩, huv⟩
      exact ⟨u, hu, w, huv⟩
    choose u hu w huw using hmem
    refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup.mpr ⟨u, ?_,
      (piMap N ^ (b + 1)) w, ⟨w, rfl⟩, ?_⟩)
    · rw [mem_ker]
      exact funext fun i => (hpow i a u).trans (mem_ker.mp (hu i))
    · exact funext fun i => by rw [Pi.add_apply, hpow]; exact huw i
  · intro f
    have hlift : ∀ i, ∃ y, ∃ hx : (N i ^ b) y ∈ ker (N i ^ (a + 1)) ⊓ range (N i ^ b),
        Submodule.Quotient.mk ⟨(N i ^ b) y, hx⟩ = f i := fun i => by
      obtain ⟨⟨_, hv⟩, hvf⟩ := Submodule.Quotient.mk_surjective _ (f i)
      obtain ⟨y, rfl⟩ := hv.2
      exact ⟨y, hv, hvf⟩
    choose y hx hf using hlift
    have hmem : (piMap N ^ b) y ∈ ker (piMap N ^ (a + 1)) ⊓ range (piMap N ^ b) :=
      ⟨funext fun i => by rw [hpow, hpow]; exact mem_ker.mp (hx i).1, ⟨y, rfl⟩⟩
    refine ⟨Submodule.Quotient.mk ⟨(piMap N ^ b) y, hmem⟩, funext fun i => ?_⟩
    exact (congrArg Submodule.Quotient.mk (Subtype.ext (hpow i b y))).trans (hf i)

@[simp]
theorem Layer.piEquiv_apply (x : Layer (piMap N) a b) (i : ι) :
    Layer.piEquiv N a b x i = Layer.map (rfl : proj i ∘ₗ piMap N = N i ∘ₗ proj i) a b x :=
  rfl

/-- Functorial splitting of `BottomLayer` across an arbitrary direct sum. -/
noncomputable def BottomLayer.directSumEquiv (k : ℕ) :
    BottomLayer (DirectSum.lmap N) k ≃ₗ[R] ⨁ i, BottomLayer (N i) k :=
  ((Layer.equivBottomLayer (DirectSum.lmap N) k).symm.trans (Layer.directSumEquiv N 0 k)).trans
    (DFinsupp.mapRange.linearEquiv fun i => Layer.equivBottomLayer (N i) k)

/-- Functorial splitting of `BottomLayer` across an arbitrary product `∀ i, F i`. -/
noncomputable def BottomLayer.piEquiv (k : ℕ) :
    BottomLayer (piMap N) k ≃ₗ[R] ∀ i, BottomLayer (N i) k :=
  ((Layer.equivBottomLayer (piMap N) k).symm.trans (Layer.piEquiv N 0 k)).trans
    (LinearEquiv.piCongrRight fun i => Layer.equivBottomLayer (N i) k)

@[simp]
theorem BottomLayer.piEquiv_apply (k : ℕ) (x : BottomLayer (piMap N) k) (i : ι) :
    BottomLayer.piEquiv N k x i =
      BottomLayer.map (rfl : proj i ∘ₗ piMap N = N i ∘ₗ proj i) k x :=
  Submodule.Quotient.induction_on _ x fun ⟨_, _⟩ => rfl

end IndexedSplits

section ComplSplit

variable (N : Module.End R M) {S T : Submodule R M}
  (hST : IsCompl S T) (hS : ∀ x ∈ S, N x ∈ S) (hT : ∀ x ∈ T, N x ∈ T)

/-- Decomposition of `Layer` along a pair of complementary `N`-invariant submodules. -/
noncomputable def Layer.equivProdOfIsCompl (a b : ℕ) :
    Layer N a b ≃ₗ[R] Layer (N.restrict hS) a b × Layer (N.restrict hT) a b :=
  let e := Submodule.prodEquivOfIsCompl S T hST
  have he : e.toLinearMap ∘ₗ (N.restrict hS).prodMap (N.restrict hT) = N ∘ₗ e.toLinearMap := by
    ext ⟨x, y⟩ <;> simp [e]
  (Layer.equiv e.symm (symm_comp_eq_comp_symm he) a b).trans
    (Layer.prodEquiv (N.restrict hS) (N.restrict hT) a b)

/-- Decomposition of `BottomLayer` along a pair of complementary `N`-invariant submodules. -/
noncomputable def BottomLayer.equivProdOfIsCompl (k : ℕ) :
    BottomLayer N k ≃ₗ[R] BottomLayer (N.restrict hS) k × BottomLayer (N.restrict hT) k :=
  (Layer.equivBottomLayer N k).symm.trans <|
    (Layer.equivProdOfIsCompl N hST hS hT 0 k).trans <|
      (Layer.equivBottomLayer (N.restrict hS) k).prodCongr
        (Layer.equivBottomLayer (N.restrict hT) k)

end ComplSplit

section InternalSplit

variable {ι : Type*} [DecidableEq ι] (N : Module.End R M) {S : ι → Submodule R M}
  (hS : DirectSum.IsInternal S) (hN : ∀ i, ∀ x ∈ S i, N x ∈ S i)

/-- Decomposition of `Layer` along an internal direct sum of `N`-invariant submodules. -/
noncomputable def Layer.equivDirectSumOfIsInternal (a b : ℕ) :
    Layer N a b ≃ₗ[R] ⨁ i, Layer (N.restrict (hN i)) a b :=
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS
  have he : e.toLinearMap ∘ₗ DirectSum.lmap (fun i => N.restrict (hN i)) = N ∘ₗ e.toLinearMap := by
    ext i x
    simp only [comp_apply, DirectSum.lmap_lof]
    change DirectSum.coeLinearMap S (DirectSum.lof R ι _ i (N.restrict (hN i) x)) =
      N (DirectSum.coeLinearMap S (DirectSum.lof R ι _ i x))
    simp
  (Layer.equiv e.symm (symm_comp_eq_comp_symm he) a b).trans
    (Layer.directSumEquiv (fun i => N.restrict (hN i)) a b)

/-- Decomposition of `BottomLayer` along an internal direct sum of `N`-invariant submodules. -/
noncomputable def BottomLayer.equivDirectSumOfIsInternal (k : ℕ) :
    BottomLayer N k ≃ₗ[R] ⨁ i, BottomLayer (N.restrict (hN i)) k :=
  (Layer.equivBottomLayer N k).symm.trans <|
    (Layer.equivDirectSumOfIsInternal N hS hN 0 k).trans <|
      DFinsupp.mapRange.linearEquiv fun i => Layer.equivBottomLayer (N.restrict (hN i)) k

end InternalSplit

end Splittings

section LTensorSplit

open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- Basis-induced splitting `W ⊗[R] X ≃ₗ[R] ⨁ _ : ι, X` for any `R`-basis `b`. -/
noncomputable def basisTensorEquivDirectSum {W ι : Type*} (X : Type*)
    [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
    (b : Module.Basis ι R W) : W ⊗[R] X ≃ₗ[R] ⨁ _ : ι, X := by
  classical
  let fwd : W ⊗[R] X →ₗ[R] ⨁ _ : ι, X :=
    TensorProduct.lift (b.constr R fun i => DirectSum.lof R ι (fun _ => X) i)
  let inv : (⨁ _ : ι, X) →ₗ[R] W ⊗[R] X :=
    DirectSum.toModule R ι (W ⊗[R] X) fun i => TensorProduct.mk R W X (b i)
  exact LinearEquiv.ofLinearMap fwd inv
    (DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => by simp [fwd, inv])
    (TensorProduct.ext (b.ext fun i => LinearMap.ext fun x => by simp [fwd, inv]))

section FreeLTensor

variable (W : Type*) {M : Type*} [AddCommGroup W] [Module R W] [Module.Free R W]
  [AddCommGroup M] [Module R M] (D : Module.End R M)

/-- Functorial splitting `W ⊗[R] Layer D a b ≃ₗ[R] Layer (D.lTensor W) a b` for any free module
`W`. -/
noncomputable def Layer.lTensorEquiv (a b : ℕ) :
    W ⊗[R] Layer D a b ≃ₗ[R] Layer (D.lTensor W) a b := by
  classical
  let bas := Module.Free.chooseBasis R W
  let eM := basisTensorEquivDirectSum M bas
  have heM : eM.toLinearMap ∘ₗ D.lTensor W =
      DirectSum.lmap (fun _ => D) ∘ₗ eM.toLinearMap :=
    TensorProduct.ext (bas.ext fun i => LinearMap.ext fun x => by
      simp [eM, basisTensorEquivDirectSum])
  exact (basisTensorEquivDirectSum (Layer D a b) bas).trans
    ((Layer.directSumEquiv (fun _ => D) a b).symm.trans (Layer.equiv eM heM a b).symm)

@[simp]
theorem Layer.lTensorEquiv_tmul (a b : ℕ) (w : W) (z : Layer D a b) :
    Layer.lTensorEquiv W D a b (w ⊗ₜ[R] z) =
      Layer.map (LinearMap.ext fun _ => rfl :
        TensorProduct.mk R W M w ∘ₗ D = D.lTensor W ∘ₗ _) a b z := by
  classical
  induction z using Submodule.Quotient.induction_on with | _ x =>
  let bas := Module.Free.chooseBasis R W
  let hmk : ∀ u : W, TensorProduct.mk R W M u ∘ₗ D = D.lTensor W ∘ₗ TensorProduct.mk R W M u :=
    fun _ => LinearMap.ext fun _ => rfl
  let rhs : W →ₗ[R] Layer (D.lTensor W) a b :=
    { toFun := fun u => Layer.map (hmk u) a b (Submodule.Quotient.mk x)
      map_add' := fun u₁ u₂ => congrArg Submodule.Quotient.mk
        (Subtype.ext (TensorProduct.add_tmul u₁ u₂ x.1))
      map_smul' := fun r u => congrArg Submodule.Quotient.mk
        (Subtype.ext (TensorProduct.smul_tmul' r u x.1)) }
  let lhs : W →ₗ[R] Layer (D.lTensor W) a b :=
    (Layer.lTensorEquiv W D a b).toLinearMap.comp
      ((TensorProduct.mk R W (Layer D a b)).flip (Submodule.Quotient.mk x))
  refine LinearMap.congr_fun (bas.ext (f₁ := lhs) (f₂ := rhs) fun i => ?_) w
  change Layer.lTensorEquiv W D a b (bas i ⊗ₜ[R] Submodule.Quotient.mk x) = _
  unfold Layer.lTensorEquiv
  dsimp only [LinearEquiv.trans_apply]
  rw [show basisTensorEquivDirectSum (Layer D a b) bas (bas i ⊗ₜ[R] Submodule.Quotient.mk x) =
        DirectSum.lof R _ _ i (Submodule.Quotient.mk x) by
      simp [basisTensorEquivDirectSum],
    Layer.directSumEquiv_symm_lof]
  apply (Layer.equiv (basisTensorEquivDirectSum M bas) _ a b).injective
  rw [LinearEquiv.apply_symm_apply]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change DirectSum.lof R _ (fun _ => M) i x.1 = basisTensorEquivDirectSum M bas (bas i ⊗ₜ[R] x.1)
  simp [basisTensorEquivDirectSum]

/-- Functorial splitting `W ⊗[R] BottomLayer D k ≃ₗ[R] BottomLayer (D.lTensor W) k` for any free
module `W`. -/
noncomputable def BottomLayer.lTensorEquiv (k : ℕ) :
    W ⊗[R] BottomLayer D k ≃ₗ[R] BottomLayer (D.lTensor W) k :=
  (TensorProduct.congr (LinearEquiv.refl R W) (Layer.equivBottomLayer D k).symm).trans
    ((Layer.lTensorEquiv W D 0 k).trans (Layer.equivBottomLayer (D.lTensor W) k))

@[simp]
theorem BottomLayer.lTensorEquiv_tmul (k : ℕ) (w : W) (z : BottomLayer D k) :
    BottomLayer.lTensorEquiv W D k (w ⊗ₜ[R] z) =
      BottomLayer.map (LinearMap.ext fun _ => rfl :
        TensorProduct.mk R W M w ∘ₗ D = D.lTensor W ∘ₗ _) k z := by
  induction z using Submodule.Quotient.induction_on with | _ x =>
  change Layer.equivBottomLayer (D.lTensor W) k
    (Layer.lTensorEquiv W D 0 k (w ⊗ₜ[R] (Layer.equivBottomLayer D k).symm
      (Submodule.Quotient.mk x))) = _
  rw [Layer.lTensorEquiv_tmul]
  rfl

end FreeLTensor

section LTensorNatural

variable {W₁ W₂ M₁ M₂ : Type*}
  [AddCommGroup W₁] [Module R W₁] [Module.Free R W₁]
  [AddCommGroup W₂] [Module R W₂] [Module.Free R W₂]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {D₁ : Module.End R M₁} {D₂ : Module.End R M₂}
  (f : W₁ →ₗ[R] W₂) {g : M₁ →ₗ[R] M₂} (hg : g ∘ₗ D₁ = D₂ ∘ₗ g)

theorem Layer.lTensorEquiv_natural (a b : ℕ) :
    Layer.map (TensorProduct.ext' fun w x => congrArg (f w ⊗ₜ[R] ·) (LinearMap.congr_fun hg x) :
        TensorProduct.map f g ∘ₗ D₁.lTensor W₁ = D₂.lTensor W₂ ∘ₗ TensorProduct.map f g) a b ∘ₗ
        (Layer.lTensorEquiv W₁ D₁ a b).toLinearMap =
      (Layer.lTensorEquiv W₂ D₂ a b).toLinearMap ∘ₗ TensorProduct.map f (Layer.map hg a b) :=
  TensorProduct.ext' fun _ y => Submodule.Quotient.induction_on _ y fun _ => by
    simp [Layer.lTensorEquiv_tmul]
    rfl

theorem BottomLayer.lTensorEquiv_natural (k : ℕ) :
    BottomLayer.map (TensorProduct.ext' fun w x =>
        congrArg (f w ⊗ₜ[R] ·) (LinearMap.congr_fun hg x) :
        TensorProduct.map f g ∘ₗ D₁.lTensor W₁ = D₂.lTensor W₂ ∘ₗ TensorProduct.map f g) k ∘ₗ
        (BottomLayer.lTensorEquiv W₁ D₁ k).toLinearMap =
      (BottomLayer.lTensorEquiv W₂ D₂ k).toLinearMap ∘ₗ
        TensorProduct.map f (BottomLayer.map hg k) :=
  TensorProduct.ext' fun _ y => Submodule.Quotient.induction_on _ y fun _ => by
    simp [BottomLayer.lTensorEquiv_tmul]
    rfl

end LTensorNatural

end LTensorSplit

section SplitIntertwine

variable {R : Type*} [Semiring R]

theorem prodMap_intertwine_iff {M₁ M₂ M₁' M₂' : Type*}
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₁'] [Module R M₁'] [AddCommMonoid M₂'] [Module R M₂']
    {D₁ : Module.End R M₁} {D₂ : Module.End R M₂}
    {D₁' : Module.End R M₁'} {D₂' : Module.End R M₂'}
    (T₁ : M₁ →ₗ[R] M₁') (T₂ : M₂ →ₗ[R] M₂') :
    T₁.prodMap T₂ ∘ₗ D₁.prodMap D₂ = D₁'.prodMap D₂' ∘ₗ T₁.prodMap T₂ ↔
      T₁ ∘ₗ D₁ = D₁' ∘ₗ T₁ ∧ T₂ ∘ₗ D₂ = D₂' ∘ₗ T₂ :=
  ⟨fun h => ⟨LinearMap.ext fun v => congrArg Prod.fst (LinearMap.congr_fun h (v, 0)),
      LinearMap.ext fun v => congrArg Prod.snd (LinearMap.congr_fun h (0, v))⟩,
    fun ⟨h₁, h₂⟩ => LinearMap.ext fun ⟨v₁, v₂⟩ =>
      Prod.ext (LinearMap.congr_fun h₁ v₁) (LinearMap.congr_fun h₂ v₂)⟩

theorem piMap_intertwine_iff {ι : Type*} {F G : ι → Type*}
    [∀ i, AddCommMonoid (F i)] [∀ i, Module R (F i)]
    [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
    (D₁ : ∀ i, Module.End R (F i)) (D₂ : ∀ i, Module.End R (G i)) (T : ∀ i, F i →ₗ[R] G i) :
    LinearMap.piMap T ∘ₗ LinearMap.piMap D₁ = LinearMap.piMap D₂ ∘ₗ LinearMap.piMap T ↔
      ∀ i, T i ∘ₗ D₁ i = D₂ i ∘ₗ T i := by
  classical
  exact ⟨fun h i => LinearMap.ext fun v => by
      simpa [Pi.single_eq_same] using congrFun (LinearMap.congr_fun h (Pi.single i v)) i,
    fun h => LinearMap.ext fun v => funext fun i => LinearMap.congr_fun (h i) (v i)⟩

end SplitIntertwine

theorem BottomLayer.piEquiv_natural {R ι : Type*} [Ring R] {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    {N T : ∀ i, Module.End R (F i)} (hT : ∀ i, T i ∘ₗ N i = N i ∘ₗ T i) (k : ℕ) :
    (BottomLayer.piEquiv N k).toLinearMap ∘ₗ
        BottomLayer.map ((piMap_intertwine_iff N N T).mpr hT) k =
      LinearMap.piMap (fun i => BottomLayer.map (hT i) k) ∘ₗ
        (BottomLayer.piEquiv N k).toLinearMap :=
  LinearMap.ext fun z => funext fun _ => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl

end Module.End
