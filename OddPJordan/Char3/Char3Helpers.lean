module

public import OddPJordan.Engine.GradedExpAlg
public import OddPJordan.Engine.TruncSym
public import JordanCore.Exterior
public import JordanCore.PolySym
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.TensorJordan
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.IntervalCases
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

set_option linter.style.header false

/-! # OddPJordan.Char3.Char3Helpers
Transparent graded `Ver3Alg` product-bijectivity machinery, exterior product equivalences,
and the characteristic-`3` core formula `(TS)`:
`F_1(⋀^a(A ⊠ J_2^P)) ≃ₗ T^a(A)` (`F_2 = 0`) for even `a`, and
`F_2(⋀^a(A ⊠ J_2^P)) ≃ₗ T^a(A)` (`F_1 = 0`) for odd `a`
(`bottomLayer_extMap_tensor_J2_char3`, `hasLayerParity_extMap_tensor_J2_char3`). -/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable {K : Type*} [Field K]

private def blEquiv {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {DM : Module.End K M} {DN : Module.End K N} (e : M ≃ₗ[K] N)
    (he : ∀ x, e (DM x) = DN (e x)) (c : ℕ) : BottomLayer DM c ≃ₗ[K] BottomLayer DN c :=
  LinearEquiv.ofLinearMap (bottomLayerHom DM DN e.toLinearMap he c)
    (bottomLayerHom DN DM e.symm.toLinearMap (fun y ↦ e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])) c)
    (LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; simp only [LinearMap.comp_apply, LinearMap.id_apply, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (e.apply_symm_apply v.1)))
    (LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; simp only [LinearMap.comp_apply, LinearMap.id_apply, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (e.symm_apply_apply v.1)))

private def blPiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] (DQ : ∀ i, Module.End K (Q i)) (c : ℕ) :
    BottomLayer (LinearMap.piMap DQ) c ≃ₗ[K] ∀ i, BottomLayer (DQ i) c :=
  have hsI : ∀ i v, LinearMap.single K Q i (DQ i v) = LinearMap.piMap DQ (LinearMap.single K Q i v) :=
    fun i v ↦ funext fun j ↦ by by_cases h : j = i <;> [(subst h; simp); simp [Pi.single_eq_of_ne h]]
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ bottomLayerHom (LinearMap.piMap DQ) (DQ i) (LinearMap.proj i) (fun _ ↦ rfl) c)
    (∑ i : ι, (bottomLayerHom (DQ i) (LinearMap.piMap DQ) (LinearMap.single K Q i) (hsI i) c).comp (LinearMap.proj i))
    (LinearMap.ext fun f ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · rcases Submodule.Quotient.mk_surjective _ (f j) with ⟨v, hv⟩; rw [← hv, bottomLayerHom_mkQ, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (Pi.single_eq_same j v.1))
      · intro i _ hij; rcases Submodule.Quotient.mk_surjective _ (f i) with ⟨v, hv⟩; rw [← hv, bottomLayerHom_mkQ, bottomLayerHom_mkQ, Submodule.Quotient.mk_eq_zero]
        exact (show (⟨Pi.single i v.1 j, _⟩ : layerNum (DQ j) c) = 0 from Subtype.ext (Pi.single_eq_of_ne (Ne.symm hij) v.1)) ▸ Submodule.zero_mem _
      · intro h; exact absurd (Finset.mem_univ j) h)
    (LinearMap.ext fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply, bottomLayerHom_mkQ]
      have ht : ∀ i : ι, (Submodule.Quotient.mk ⟨Pi.single i (v.1 i),
            mapsTo_ker_inf_range_pow_hom (LinearMap.single K Q i) (hsI i) (c - 1)
              ⟨v.1 i, mapsTo_ker_inf_range_pow_hom (LinearMap.proj i) (fun _ ↦ rfl) (c - 1) ⟨v.1, v.2, rfl⟩, rfl⟩⟩ :
            BottomLayer (LinearMap.piMap DQ) c) = (layerDen (LinearMap.piMap DQ) c).mkQ ⟨Pi.single i (v.1 i), _⟩ := fun _ ↦ rfl
      rw [Finset.sum_congr rfl fun i _ ↦ ht i, ← map_sum, Submodule.mkQ_apply]; congr 1; apply Subtype.ext; ext j
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne (Ne.symm hkj)]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp)

private lemma blEquiv_trans_piSymm_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] {W : Type*} [AddCommGroup W] [Module K W]
    (DQ : ∀ i, Module.End K (Q i)) (DW : Module.End K W) (e : (∀ i, Q i) ≃ₗ[K] W)
    (he : ∀ w, e (LinearMap.piMap DQ w) = DW (e w)) (c : ℕ) (i : ι) (m : Q i →ₗ[K] W)
    (hm : ∀ x, m x = e (LinearMap.single K Q i x)) (hsingle : ∀ x, m (DQ i x) = DW (m x)) (w : BottomLayer (DQ i) c) :
    ((blPiEquiv DQ c).symm.trans (blEquiv e he c)) (LinearMap.single K (fun k ↦ BottomLayer (DQ k) c) i w) =
      bottomLayerHom (DQ i) DW m hsingle c w := by
  have hsI : ∀ j v, LinearMap.single K Q j (DQ j v) = LinearMap.piMap DQ (LinearMap.single K Q j v) :=
    fun j v ↦ funext fun k ↦ by by_cases h : k = j <;> [(subst h; simp); simp [Pi.single_eq_of_ne h]]
  have hsymm : (blPiEquiv DQ c).symm (LinearMap.single K (fun k ↦ BottomLayer (DQ k) c) i w) =
      bottomLayerHom (DQ i) (LinearMap.piMap DQ) (LinearMap.single K Q i) (hsI i) c w := by
    simp only [blPiEquiv, LinearEquiv.ofLinearMap_symm_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
  dsimp only [LinearEquiv.trans_apply]; rw [hsymm]; rcases Submodule.Quotient.mk_surjective _ w with ⟨u, rfl⟩
  simp only [blEquiv, LinearEquiv.ofLinearMap_apply, bottomLayerHom_mkQ]; exact congrArg Submodule.Quotient.mk (Subtype.ext (hm u.1).symm)

private lemma bijective_prod_left_zero {U X₁ X₂ Y : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup X₁] [Module K X₁] [AddCommGroup X₂] [Module K X₂] [Subsingleton X₂]
    [AddCommGroup Y] [Module K Y] (e : (X₁ × X₂) ≃ₗ[K] Y) (f₁ : U →ₗ[K] X₁) (hf₁ : Function.Bijective f₁) (f₂ : U →ₗ[K] X₂) :
    Function.Bijective (e.toLinearMap.comp (LinearMap.prod f₁ f₂)) := by
  let eFst : X₁ ≃ₗ[K] (X₁ × X₂) :=
    { toFun := fun x ↦ (x, 0), invFun := Prod.fst, map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm
      map_smul' := fun _ _ ↦ Prod.ext rfl (smul_zero _).symm, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y) }
  let e1 := (LinearEquiv.ofBijective f₁ hf₁).trans eFst
  rw [show (e.toLinearMap.comp (LinearMap.prod f₁ f₂) : U → Y) = e.toEquiv ∘ e1.toEquiv from
    funext fun z ↦ congrArg e (Prod.ext rfl (Subsingleton.elim _ _))]
  exact e.bijective.comp e1.bijective

private lemma bijective_prod_right_zero {U X₁ X₂ Y : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup X₁] [Module K X₁] [Subsingleton X₁] [AddCommGroup X₂] [Module K X₂]
    [AddCommGroup Y] [Module K Y] (e : (X₁ × X₂) ≃ₗ[K] Y) (f₁ : U →ₗ[K] X₁) (f₂ : U →ₗ[K] X₂) (hf₂ : Function.Bijective f₂) :
    Function.Bijective (e.toLinearMap.comp (LinearMap.prod f₁ f₂)) := by
  let eSnd : X₂ ≃ₗ[K] (X₁ × X₂) :=
    { toFun := fun y ↦ (0, y), invFun := Prod.snd, map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
      map_smul' := fun _ _ ↦ Prod.ext (smul_zero _).symm rfl, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, _⟩ ↦ Prod.ext (Subsingleton.elim 0 x) rfl }
  let e2 := (LinearEquiv.ofBijective f₂ hf₂).trans eSnd
  rw [show (e.toLinearMap.comp (LinearMap.prod f₁ f₂) : U → Y) = e.toEquiv ∘ e2.toEquiv from
    funext fun z ↦ congrArg e (Prod.ext (Subsingleton.elim _ _) rfl)]
  exact e.bijective.comp e2.bijective

private lemma finrank_ver3Tensor₁_eq_zero [CharP K 3] {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ 3 = 0) (hDN : DN ^ 3 = 0)
    (h1 : finrank K (BottomLayer DM 1) = 0 ∨ finrank K (BottomLayer DN 1) = 0)
    (h2 : finrank K (BottomLayer DM 2) = 0 ∨ finrank K (BottomLayer DN 2) = 0) :
    finrank K (BottomLayer (tensorDiff DM DN) 1) = 0 := by
  rw [← (ver3TensorEquiv₁ hDM hDN).finrank_eq, Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

private lemma finrank_ver3Tensor₂_eq_zero [CharP K 3] {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ 3 = 0) (hDN : DN ^ 3 = 0)
    (h1 : finrank K (BottomLayer DM 1) = 0 ∨ finrank K (BottomLayer DN 2) = 0)
    (h2 : finrank K (BottomLayer DM 2) = 0 ∨ finrank K (BottomLayer DN 1) = 0) :
    finrank K (BottomLayer (tensorDiff DM DN) 2) = 0 := by
  rw [← (ver3TensorEquiv₂ hDM hDN).finrank_eq, Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

private lemma exteriorAlgebra_map_ιMulti {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (n : ℕ) (v : Fin n → M) :
    ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti K n v) = ExteriorAlgebra.ιMulti K n (f ∘ v) := by
  simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]; congr 1; ext i; exact ExteriorAlgebra.map_apply_ι f (v i)

private lemma extMap_one_add_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] {D : Module.End K M} (hD : D ^ p = 0) (n : ℕ) :
    (extMap n (1 + D) - 1) ^ p = 0 := by
  have h1 : (1 + D) ^ p = 1 := by
    have h := sub_one_pow_prime_pow (K := K) p (1 + D) 1; rw [pow_one, add_sub_cancel_left] at h; exact sub_eq_zero.mp (h.symm.trans hD)
  have h2 := sub_one_pow_prime_pow (K := K) p (extMap n (1 + D)) 1
  rw [pow_one, extMap_pow, h1, extMap_one, sub_self] at h2; exact h2

private lemma lTensor_shift_pow_eq_zero {A : Type*} [AddCommGroup A] [Module K A] {c m : ℕ} (h : c ≤ m) :
    (LinearMap.lTensor A (shift K c)) ^ m = 0 := by
  have hpow : ∀ k, (LinearMap.lTensor A (shift K c)) ^ k = LinearMap.lTensor A (shift K c ^ k) := fun k ↦ by
    induction k with
    | zero => exact TensorProduct.ext' fun _ _ ↦ by simp
    | succ k ih => rw [pow_succ', ih, pow_succ']; exact TensorProduct.ext' fun _ _ ↦ by simp
  rw [hpow, shift_pow_eq_zero_of_le K h, LinearMap.lTensor_zero]

private lemma blHom_eq_blMap {V : Type*} [AddCommGroup V] [Module K V]
    {D f : Module.End K V} (hcomm : Commute D f) (hcomm' : ∀ x, f (D x) = D (f x)) (c : ℕ) (z : BottomLayer D c) :
    bottomLayerHom D D f hcomm' c z = bottomLayerMap D f hcomm c z := rfl

end PrivateHelpers

public section

/-! ### 1. Transparent Exterior and Linear-Algebra Utilities -/

section CoreUtils

variable {K : Type*} [Field K]

theorem exteriorPower_map_coe {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (n : ℕ) (x : ⋀[K]^n M) :
    (exteriorPower.map n f x : ExteriorAlgebra K N) = ExteriorAlgebra.map f x.1 := by
  let L₁ : (⋀[K]^n M) →ₗ[K] ExteriorAlgebra K N := (⋀[K]^n N).subtype.comp (exteriorPower.map n f)
  let L₂ : (⋀[K]^n M) →ₗ[K] ExteriorAlgebra K N := (ExteriorAlgebra.map f).toLinearMap.comp (⋀[K]^n M).subtype
  exact LinearMap.congr_fun (exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ by
    change (exteriorPower.map n f (exteriorPower.ιMulti K n v) : ExteriorAlgebra K N) = ExteriorAlgebra.map f (exteriorPower.ιMulti K n v : ExteriorAlgebra K M)
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, exteriorAlgebra_map_ιMulti])) x

theorem exteriorAlgebra_map_mem {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (n : ℕ) (x : ⋀[K]^n M) : ExteriorAlgebra.map f x.1 ∈ ⋀[K]^n N :=
  exteriorPower_map_coe f n x ▸ (exteriorPower.map n f x).2

theorem exteriorAlgebra_mul_anticomm {M : Type*} [AddCommGroup M] [Module K M] {a b : ℕ} (x : ⋀[K]^a M) (y : ⋀[K]^b M) :
    x.1 * y.1 = ((-1 : ℤˣ) ^ (b * a)) • (y.1 * x.1) := by
  let L₁ : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) →ₗ[K] ExteriorAlgebra K M := LinearMap.mk₂ K (fun u v ↦ u.1 * v.1)
    (fun _ _ _ ↦ by rw [Submodule.coe_add, add_mul]) (fun _ _ _ ↦ by rw [SetLike.val_smul, smul_mul_assoc])
    (fun _ _ _ ↦ by rw [Submodule.coe_add, mul_add]) (fun _ _ _ ↦ by rw [SetLike.val_smul, mul_smul_comm])
  let L₂ : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) →ₗ[K] ExteriorAlgebra K M := LinearMap.mk₂ K (fun u v ↦ ((-1 : ℤˣ) ^ (b * a)) • (v.1 * u.1))
    (fun _ _ _ ↦ by rw [Submodule.coe_add, mul_add, smul_add]) (fun _ _ _ ↦ by rw [SetLike.val_smul, mul_smul_comm, smul_comm])
    (fun _ _ _ ↦ by rw [Submodule.coe_add, add_mul, smul_add]) (fun _ _ _ ↦ by rw [SetLike.val_smul, smul_mul_assoc, smul_comm])
  exact LinearMap.congr_fun (LinearMap.congr_fun (exteriorPower.linearMap_ext <| AlternatingMap.ext fun u ↦
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm K u v) x) y

noncomputable def extLinearEquiv {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (a : ℕ) (e : M ≃ₗ[K] N) : (⋀[K]^a M) ≃ₗ[K] (⋀[K]^a N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map a e.toLinearMap) (exteriorPower.map a e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, exteriorPower.map_id])

theorem extLinearEquiv_coe {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (a : ℕ) (e : M ≃ₗ[K] N) (z : ⋀[K]^a M) :
    (extLinearEquiv a e z : ExteriorAlgebra K N) = ExteriorAlgebra.map e.toLinearMap z.1 :=
  exteriorPower_map_coe e.toLinearMap a z

/-- Transparent direct-sum equivalence `(∀ i : Fin (r+1), ⋀^i M ⊗ ⋀^(r-i) N) ≃ₗ ⋀^r(M × N)`. -/
noncomputable def extAlgProdEquiv (M N : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (r : ℕ) :
    (∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) ≃ₗ[K] (⋀[K]^r (M × N)) := by
  let piece (k : ℕ) (i : Fin (k + 1)) : (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(k - i.1) N) →ₗ[K] ⋀[K]^k (M × N) :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun x y ↦ ⟨ExteriorAlgebra.map (LinearMap.inl K M N) x.1 * ExteriorAlgebra.map (LinearMap.inr K M N) y.1, by
        have hm := SetLike.GradedMul.mul_mem (exteriorAlgebra_map_mem (LinearMap.inl K M N) i.1 x)
          (exteriorAlgebra_map_mem (LinearMap.inr K M N) (k - i.1) y)
        rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)] at hm⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp [add_mul])) (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp [mul_add])) (fun _ _ _ ↦ Subtype.ext (by simp)))
  let toF (k : ℕ) : (∀ i : Fin (k + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(k - i.1) N)) →ₗ[K] ⋀[K]^k (M × N) :=
    ∑ i : Fin (k + 1), (piece k i).comp (LinearMap.proj i)
  have hpiece_mem : ∀ k (i : Fin (k + 1)) z, piece k i z ∈ LinearMap.range (toF k) := fun k i z ↦
    ⟨Pi.single i z, Subtype.ext <| by
      simp only [toF, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum]
      rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩
  have hsurj : ∀ k (x : ExteriorAlgebra K (M × N)) (hx : x ∈ ⋀[K]^k (M × N)),
      (⟨x, hx⟩ : ⋀[K]^k (M × N)) ∈ LinearMap.range (toF k) := fun k x hx ↦ by
    rw [ExteriorAlgebra.exteriorPower] at hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      convert hpiece_mem 0 0 (⟨algebraMap K _ r, by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem⟩ ⊗ₜ[K] ⟨1, SetLike.GradedOne.one_mem⟩) using 1
      apply Subtype.ext; simp [piece, AlgHom.commutes]
    | add _ _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    | mem_mul u hu k y hy ih =>
      obtain ⟨⟨m, n'⟩, rfl⟩ := hu; obtain ⟨g, hg⟩ := ih
      have hsplit : ExteriorAlgebra.ι K (m, n') = ExteriorAlgebra.map (LinearMap.inl K M N) (ExteriorAlgebra.ι K m) +
          ExteriorAlgebra.map (LinearMap.inr K M N) (ExteriorAlgebra.ι K n') := by
        rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ← map_add]; rfl
      have hιM : ExteriorAlgebra.ι K m ∈ ⋀[K]^1 M := by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ m
      have hιN : ExteriorAlgebra.ι K n' ∈ ⋀[K]^1 N := by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ n'
      have hterm : ∀ i : Fin (k + 1), ∀ z,
          (⟨ExteriorAlgebra.ι K (m, n') * (piece k i z).1, by
            simpa [Nat.succ_eq_add_one, add_comm] using SetLike.GradedMul.mul_mem
              (by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ (m, n')) (piece k i z).2⟩ :
            ⋀[K]^(k + 1) (M × N)) ∈ LinearMap.range (toF (k + 1)) := fun i z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          let i₁ : Fin (k + 2) := ⟨i.1 + 1, by omega⟩; let i₂ : Fin (k + 2) := ⟨i.1, by omega⟩; let sgn : K := (-1 : K) ^ i.1
          have hanticomm : ExteriorAlgebra.map (LinearMap.inr K M N) (ExteriorAlgebra.ι K n') * ExteriorAlgebra.map (LinearMap.inl K M N) a.1 =
              sgn • (ExteriorAlgebra.map (LinearMap.inl K M N) a.1 * ExteriorAlgebra.map (LinearMap.inr K M N) (ExteriorAlgebra.ι K n')) := by
            have hc := exteriorAlgebra_mul_anticomm (K := K) (M := M × N) ⟨_, exteriorAlgebra_map_mem (LinearMap.inr K M N) 1 ⟨_, hιN⟩⟩ ⟨_, exteriorAlgebra_map_mem (LinearMap.inl K M N) i.1 a⟩
            rw [mul_one] at hc; rw [hc]; rcases Nat.even_or_odd i.1 with he | ho
            · simp [sgn, he.neg_one_pow]; rfl
            · simp [sgn, ho.neg_one_pow, Units.smul_def]; rfl
          convert Submodule.add_mem _
            (hpiece_mem (k + 1) i₁ (⟨ExteriorAlgebra.ι K m * a.1, by simpa [i₁, add_comm] using SetLike.GradedMul.mul_mem hιM a.2⟩ ⊗ₜ[K] ⟨b.1, by convert b.2 using 2; dsimp [i₁]; omega⟩))
            (Submodule.smul_mem _ sgn (hpiece_mem (k + 1) i₂ (a ⊗ₜ[K] ⟨ExteriorAlgebra.ι K n' * b.1, by have := SetLike.GradedMul.mul_mem hιN b.2; convert this using 2; dsimp [i₂]; omega⟩))) using 1
          apply Subtype.ext; change ExteriorAlgebra.ι K (m, n') * (ExteriorAlgebra.map (LinearMap.inl K M N) a.1 * ExteriorAlgebra.map (LinearMap.inr K M N) b.1) = _
          rw [hsplit, add_mul, mul_assoc, ← mul_assoc (ExteriorAlgebra.map (LinearMap.inr K M N) _), hanticomm]
          simp only [piece, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Submodule.coe_add, SetLike.val_smul, map_mul, mul_assoc, smul_mul_assoc]
        | add u v hu hv => convert Submodule.add_mem _ hu hv using 1; apply Subtype.ext; change _ * ((piece k i u).1 + (piece k i v).1) = _; rw [mul_add]; rfl
      convert Submodule.sum_mem (LinearMap.range (toF (k + 1))) fun i (_ : i ∈ Finset.univ) ↦ hterm i (g i) using 1
      apply Subtype.ext; rw [← hg]; simp only [toF, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum, Finset.mul_sum]
  have hsurj_r : Function.Surjective (toF r) := fun y ↦ hsurj r y.1 y.2
  exact LinearEquiv.ofBijective (toF r) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (extProdEquiv K M N r).finrank_eq).mpr hsurj_r, hsurj_r⟩

theorem extAlgProdEquiv_single_coe {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (r : ℕ) (i : Fin (r + 1)) (x : ⋀[K]^i.1 M) (y : ⋀[K]^(r - i.1) N) :
    (extAlgProdEquiv (K := K) M N r (LinearMap.single K _ i (x ⊗ₜ[K] y)) : ExteriorAlgebra K (M × N)) =
      ExteriorAlgebra.map (LinearMap.inl K M N) x.1 * ExteriorAlgebra.map (LinearMap.inr K M N) y.1 := by
  simp only [extAlgProdEquiv, LinearEquiv.ofBijective_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp

theorem extAlgProdEquiv_diff {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (DM : Module.End K M) (DN : Module.End K N) (r : ℕ)
    (w : ∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) :
    extAlgProdEquiv (K := K) M N r (LinearMap.piMap (fun i : Fin (r + 1) ↦ tensorDiff (extMap i.1 (1 + DM) - 1) (extMap (r - i.1) (1 + DN) - 1)) w) =
      (extMap r (1 + LinearMap.prodMap DM DN) - 1) (extAlgProdEquiv (K := K) M N r w) := by
  have h1 : ∀ z, extAlgProdEquiv (K := K) M N r (LinearMap.piMap (fun i : Fin (r + 1) ↦ TensorProduct.map (extMap i.1 (1 + DM)) (extMap (r - i.1) (1 + DN))) z) =
      extMap r (1 + LinearMap.prodMap DM DN) (extAlgProdEquiv (K := K) M N r z) := fun z ↦ by
    have hz : z = ∑ i : Fin (r + 1), LinearMap.single K _ i (z i) := funext fun j ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj.symm]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
    conv_lhs => rw [hz, map_sum, map_sum]
    conv_rhs => rw [hz, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    induction z i using TensorProduct.inductionOn with
    | tmul x y =>
      rw [show LinearMap.piMap (fun k : Fin (r + 1) ↦ TensorProduct.map (extMap k.1 (1 + DM)) (extMap (r - k.1) (1 + DN))) (LinearMap.single K _ i (x ⊗ₜ[K] y)) =
          LinearMap.single K _ i (extMap i.1 (1 + DM) x ⊗ₜ[K] extMap (r - i.1) (1 + DN) y) from
          funext fun j ↦ by by_cases hj : j = i <;> [(subst hj; simp); simp [LinearMap.piMap, Pi.single_eq_of_ne hj]]]
      apply Subtype.ext
      rw [extAlgProdEquiv_single_coe, extMap, exteriorPower_map_coe, extAlgProdEquiv_single_coe, map_mul, exteriorPower_map_coe, exteriorPower_map_coe,
        ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      congr 1 <;> [congr 2; congr 2] <;> (apply LinearMap.ext; intro _; ext <;> simp)
    | add _ _ hu hv => simp only [map_add, hu, hv]
  have hsub : LinearMap.piMap (fun i : Fin (r + 1) ↦ tensorDiff (extMap i.1 (1 + DM) - 1) (extMap (r - i.1) (1 + DN) - 1)) w =
      LinearMap.piMap (fun i : Fin (r + 1) ↦ TensorProduct.map (extMap i.1 (1 + DM)) (extMap (r - i.1) (1 + DN))) w - w :=
    funext fun i ↦ by simp [tensorDiff]
  rw [hsub, map_sub, h1]; rfl

noncomputable def prodTensorRightEquiv (A B R : Type*) [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup R] [Module K R] :
    ((A ⊗[K] R) × (B ⊗[K] R)) ≃ₗ[K] ((A × B) ⊗[K] R) :=
  LinearEquiv.ofLinearMap
    ((LinearMap.rTensor R (LinearMap.inl K A B)).comp (LinearMap.fst K _ _) + (LinearMap.rTensor R (LinearMap.inr K A B)).comp (LinearMap.snd K _ _))
    (LinearMap.prod (LinearMap.rTensor R (LinearMap.fst K A B)) (LinearMap.rTensor R (LinearMap.snd K A B)))
    (TensorProduct.ext' fun ⟨a, b⟩ r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.rTensor_tmul, LinearMap.inl_apply, LinearMap.inr_apply]
      rw [← TensorProduct.add_tmul, Prod.mk_add_mk, add_zero, zero_add])
    (LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.prod_apply, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_add]
          rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
          change LinearMap.rTensor R LinearMap.id x + LinearMap.rTensor R 0 y = x
          rw [LinearMap.rTensor_id, LinearMap.rTensor_zero, LinearMap.id_apply, LinearMap.zero_apply, add_zero])
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.prod_apply, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_add]
          rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
          change LinearMap.rTensor R 0 x + LinearMap.rTensor R LinearMap.id y = y
          rw [LinearMap.rTensor_id, LinearMap.rTensor_zero, LinearMap.id_apply, LinearMap.zero_apply, zero_add]))

@[simp] theorem prodTensorRightEquiv_inl {A B R : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup R] [Module K R] (z : A ⊗[K] R) :
    prodTensorRightEquiv A B R (z, 0) = LinearMap.rTensor R (LinearMap.inl K A B) z := by simp [prodTensorRightEquiv]

@[simp] theorem prodTensorRightEquiv_inr {A B R : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup R] [Module K R] (z : B ⊗[K] R) :
    prodTensorRightEquiv A B R (0, z) = LinearMap.rTensor R (LinearMap.inr K A B) z := by simp [prodTensorRightEquiv]

noncomputable def tsFin1Equiv : ((Fin 1 → K) ⊗[K] (Fin 2 → K)) ≃ₗ[K] (Fin 2 → K) :=
  (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K) (LinearEquiv.refl K _)).trans (TensorProduct.lid K (Fin 2 → K))

theorem tsFin1Equiv_D (z : (Fin 1 → K) ⊗[K] (Fin 2 → K)) :
    tsFin1Equiv (K := K) ((1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) z) = (1 + shift K 2) (tsFin1Equiv (K := K) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [tsFin1Equiv, LinearMap.lTensor_tmul, map_smul]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem tsFin1Equiv_tmul (v : Fin 1 → K) (u : Fin 2 → K) : tsFin1Equiv (K := K) (v ⊗ₜ[K] u) = v 0 • u := by simp [tsFin1Equiv]

def finSuccEquiv (w : ℕ) : (Fin (w + 1) → K) ≃ₗ[K] ((Fin w → K) × (Fin 1 → K)) where
  toFun v := (fun i ↦ v i.castSucc, fun _ ↦ v (Fin.last w))
  invFun p := Fin.snoc p.1 (p.2 0)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv v := funext (Fin.lastCases (by simp) fun _ ↦ by simp)
  right_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun j ↦ by fin_cases j; simp)

theorem bijective_of_finrank_one {U V : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : U →ₗ[K] V)
    (hU : finrank K U = 1) (hV : finrank K V = 1) {u : U} (hfu : f u ≠ 0) : Function.Bijective f :=
  bijective_of_finrank_le_one f (hU.trans hV.symm) (fun _ ↦ ⟨u, hfu⟩) (by omega)

theorem bijective_of_piMap_diag {ι : Type*} [Finite ι] [DecidableEq ι] {U V : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (eDom : (∀ i, U i) ≃ₗ[K] A) (eCod : (∀ i, V i) ≃ₗ[K] B) (F : A →ₗ[K] B) (blk : ∀ i, U i →ₗ[K] V i)
    (hbij : ∀ i, Function.Bijective (blk i)) (hsingle : ∀ i x, F (eDom (LinearMap.single K U i x)) = eCod (LinearMap.single K V i (blk i x))) :
    Function.Bijective F := by
  haveI : Fintype ι := Fintype.ofFinite ι
  have hdiag : ∀ w, F (eDom w) = eCod (LinearMap.piMap blk w) := fun w ↦ by
    have hw : w = ∑ i : ι, LinearMap.single K U i (w i) := funext fun j ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
    conv_lhs => rw [hw, map_sum, map_sum]
    conv_rhs => rw [hw, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show LinearMap.piMap blk (LinearMap.single K U i (w i)) = LinearMap.single K V i (blk i (w i)) from
      funext fun j ↦ by by_cases hj : j = i <;> [(subst hj; simp [LinearMap.piMap]); simp [LinearMap.piMap, Pi.single_eq_of_ne hj]]]
    exact hsingle i (w i)
  have hpi : Function.Bijective (LinearMap.piMap blk) :=
    ⟨fun _ _ h ↦ funext fun i ↦ (hbij i).1 (congrFun h i),
     fun y ↦ ⟨fun i ↦ Classical.choose ((hbij i).2 (y i)), funext fun i ↦ Classical.choose_spec ((hbij i).2 (y i))⟩⟩
  exact (Function.Bijective.of_comp_iff _ eDom.bijective).mp
    (by rw [show F ∘ eDom.toEquiv = eCod.toEquiv ∘ LinearMap.piMap blk from funext hdiag]; exact eCod.bijective.comp hpi)

theorem bijective_of_piMap_diag_tmul {ι : Type*} [Finite ι] [DecidableEq ι] {U₁ U₂ V : ι → Type*}
    [∀ i, AddCommGroup (U₁ i)] [∀ i, Module K (U₁ i)] [∀ i, AddCommGroup (U₂ i)] [∀ i, Module K (U₂ i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (eDom : (∀ i, U₁ i ⊗[K] U₂ i) ≃ₗ[K] A) (eCod : (∀ i, V i) ≃ₗ[K] B) (F : A →ₗ[K] B)
    (blk : ∀ i, (U₁ i ⊗[K] U₂ i) →ₗ[K] V i) (hbij : ∀ i, Function.Bijective (blk i))
    (hsingle : ∀ i u v, F (eDom (LinearMap.single K (fun k ↦ U₁ k ⊗[K] U₂ k) i (u ⊗ₜ[K] v))) = eCod (LinearMap.single K V i (blk i (u ⊗ₜ[K] v)))) :
    Function.Bijective F :=
  bijective_of_piMap_diag eDom eCod F blk hbij fun i x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul u v => exact hsingle i u v
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]

theorem surjective_of_pi_equiv_tmul {ι : Type*} [Finite ι] [DecidableEq ι] {α β : ι → Type*}
    [∀ q, Finite (α q)] [∀ q, DecidableEq (α q)] [∀ q, Finite (β q)] [∀ q, DecidableEq (β q)]
    {A₁ A₂ : ∀ q, α q → Type*} {B₁ B₂ : ∀ q, β q → Type*} {X Y : ι → Type*}
    [∀ q i, AddCommGroup (A₁ q i)] [∀ q i, Module K (A₁ q i)] [∀ q i, AddCommGroup (A₂ q i)] [∀ q i, Module K (A₂ q i)]
    [∀ q j, AddCommGroup (B₁ q j)] [∀ q j, Module K (B₁ q j)] [∀ q j, AddCommGroup (B₂ q j)] [∀ q j, Module K (B₂ q j)]
    [∀ q, AddCommGroup (X q)] [∀ q, Module K (X q)] [∀ q, AddCommGroup (Y q)] [∀ q, Module K (Y q)]
    {W : Type*} [AddCommGroup W] [Module K W]
    (eX : ∀ q, (∀ i : α q, A₁ q i ⊗[K] A₂ q i) ≃ₗ[K] X q) (eY : ∀ q, (∀ j : β q, B₁ q j ⊗[K] B₂ q j) ≃ₗ[K] Y q)
    (F : W →ₗ[K] (∀ q : ι, X q ⊗[K] Y q))
    (hgen : ∀ q (i : α q) (j : β q) (x₁ : A₁ q i) (y₁ : A₂ q i) (x₂ : B₁ q j) (y₂ : B₂ q j),
      LinearMap.single K (fun r : ι ↦ X r ⊗[K] Y r) q
        (eX q (LinearMap.single K (fun k ↦ A₁ q k ⊗[K] A₂ q k) i (x₁ ⊗ₜ[K] y₁)) ⊗ₜ[K]
         eY q (LinearMap.single K (fun k ↦ B₁ q k ⊗[K] B₂ q k) j (x₂ ⊗ₜ[K] y₂))) ∈ LinearMap.range F) :
    Function.Surjective F := by
  haveI : Fintype ι := Fintype.ofFinite ι; rw [← LinearMap.range_eq_top, eq_top_iff]; intro z _
  have hsum_s : ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] {P : κ → Type*} [∀ k, AddCommGroup (P k)] [∀ k, Module K (P k)]
      (f : ∀ k, P k), f = ∑ k : κ, LinearMap.single K P k (f k) := fun f ↦ funext fun r ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single r (fun q _ hqr ↦ by simp [Pi.single_eq_of_ne hqr.symm]) (fun h ↦ absurd (Finset.mem_univ r) h)]; simp
  rw [hsum_s z]; refine Submodule.sum_mem _ fun q _ ↦ ?_
  haveI : Fintype (α q) := Fintype.ofFinite (α q); haveI : Fintype (β q) := Fintype.ofFinite (β q)
  induction z q using TensorProduct.inductionOn with
  | add _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | tmul z₁ z₂ =>
    obtain ⟨f₁, rfl⟩ := (eX q).surjective z₁; obtain ⟨f₂, rfl⟩ := (eY q).surjective z₂
    rw [hsum_s f₁, hsum_s f₂, map_sum, map_sum, TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [TensorProduct.tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    induction f₁ i using TensorProduct.inductionOn with
    | add _ _ h1 h2 => rw [map_add, map_add, TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ h1 h2
    | tmul x₁ y₁ =>
      induction f₂ j using TensorProduct.inductionOn with
      | add _ _ h1 h2 => rw [map_add, map_add, TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ h1 h2
      | tmul x₂ y₂ => exact hgen q i j x₁ y₁ x₂ y₂

theorem eq_on_pi_tmul_of_single {ι κ : Type*} [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    {A₁ A₂ : ι → Type*} {B₁ B₂ : κ → Type*}
    [∀ i, AddCommGroup (A₁ i)] [∀ i, Module K (A₁ i)] [∀ i, AddCommGroup (A₂ i)] [∀ i, Module K (A₂ i)]
    [∀ j, AddCommGroup (B₁ j)] [∀ j, Module K (B₁ j)] [∀ j, AddCommGroup (B₂ j)] [∀ j, Module K (B₂ j)]
    {W : Type*} [AddCommGroup W] [Module K W]
    (L R : (∀ i, A₁ i ⊗[K] A₂ i) →ₗ[K] (∀ j, B₁ j ⊗[K] B₂ j) →ₗ[K] W)
    (h : ∀ i j (x₁ : A₁ i) (x₂ : A₂ i) (y₁ : B₁ j) (y₂ : B₂ j),
      L (LinearMap.single K (fun k ↦ A₁ k ⊗[K] A₂ k) i (x₁ ⊗ₜ[K] x₂)) (LinearMap.single K (fun k ↦ B₁ k ⊗[K] B₂ k) j (y₁ ⊗ₜ[K] y₂)) =
      R (LinearMap.single K (fun k ↦ A₁ k ⊗[K] A₂ k) i (x₁ ⊗ₜ[K] x₂)) (LinearMap.single K (fun k ↦ B₁ k ⊗[K] B₂ k) j (y₁ ⊗ₜ[K] y₂)))
    (u : ∀ i, A₁ i ⊗[K] A₂ i) (v : ∀ j, B₁ j ⊗[K] B₂ j) : L u v = R u v := by
  haveI : Fintype ι := Fintype.ofFinite ι; haveI : Fintype κ := Fintype.ofFinite κ
  have hsum : ∀ {α : Type*} [Fintype α] [DecidableEq α] {P : α → Type*} [∀ k, AddCommGroup (P k)] [∀ k, Module K (P k)]
      (f : ∀ k, P k), f = ∑ k : α, LinearMap.single K P k (f k) := fun f ↦ funext fun r ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single r (fun q _ hqr ↦ by simp [Pi.single_eq_of_ne hqr.symm]) (fun h ↦ absurd (Finset.mem_univ r) h)]; simp
  conv_lhs => rw [hsum u, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [hsum u, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hsum v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  induction u i using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hx, hy]
  | tmul x₁ x₂ =>
    induction v j using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul y₁ y₂ => exact h i j x₁ x₂ y₁ y₂

end CoreUtils

/-! ### 2. Transparent Graded `Ver3Alg` Projections, Homogeneity, and Product Bijectivity -/

section GradedVer3Prod

variable {K : Type*} [Field K] [CharP K 3]

/-- Transparent `Ver3Alg` degree-`n` `F_1` projection using only `GradedUnipAlg`'s public `degProj` API. -/
@[expose] noncomputable def gVer3Proj₁ (A : GradedUnipAlg K) (n : ℕ) {D : Module.End K (A.deg n)}
    (hD : ∀ x, (A.endDeg n - 1) x = D x) : Ver3Alg K A.P →ₗ[K] BottomLayer D 1 :=
  (bottomLayerHom (A.endDeg n - 1) D LinearMap.id hD 1).comp
    ((bottomLayerHom (A.P.toLinearMap - 1) (A.endDeg n - 1) (A.degProj n) (A.degProj_comm_sub_one n) 1).comp
      ⟨⟨Ver3Alg.even, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)

/-- Transparent `Ver3Alg` degree-`n` `F_2` projection using only `GradedUnipAlg`'s public `degProj` API. -/
@[expose] noncomputable def gVer3Proj₂ (A : GradedUnipAlg K) (n : ℕ) {D : Module.End K (A.deg n)}
    (hD : ∀ x, (A.endDeg n - 1) x = D x) : Ver3Alg K A.P →ₗ[K] BottomLayer D 2 :=
  (bottomLayerHom (A.endDeg n - 1) D LinearMap.id hD 2).comp
    ((bottomLayerHom (A.P.toLinearMap - 1) (A.endDeg n - 1) (A.degProj n) (A.degProj_comm_sub_one n) 2).comp
      ⟨⟨Ver3Alg.odd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)

theorem gVer3Proj₁_mk_homog (A : GradedUnipAlg K) (n : ℕ) {D : Module.End K (A.deg n)} (hD : ∀ x, (A.endDeg n - 1) x = D x)
    (u : A.deg n) (hu : u.1 ∈ layerNum (A.P.toLinearMap - 1) 1) (hu' : u ∈ layerNum D 1) (w : BottomLayer (A.P.toLinearMap - 1) 2) :
    gVer3Proj₁ A n hD ⟨Submodule.Quotient.mk ⟨u.1, hu⟩, w⟩ = Submodule.Quotient.mk ⟨u, hu'⟩ := by
  dsimp only [gVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (A.degProj_subtype n u))

theorem gVer3Proj₂_mk_homog (A : GradedUnipAlg K) (n : ℕ) {D : Module.End K (A.deg n)} (hD : ∀ x, (A.endDeg n - 1) x = D x)
    (w : BottomLayer (A.P.toLinearMap - 1) 1) (u : A.deg n) (hu : u.1 ∈ layerNum (A.P.toLinearMap - 1) 2) (hu' : u ∈ layerNum D 2) :
    gVer3Proj₂ A n hD ⟨w, Submodule.Quotient.mk ⟨u.1, hu⟩⟩ = Submodule.Quotient.mk ⟨u, hu'⟩ := by
  dsimp only [gVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (A.degProj_subtype n u))

theorem gVer3Proj₁_one (A : GradedUnipAlg K) {D : Module.End K (A.deg 0)} (hD : ∀ x, (A.endDeg 0 - 1) x = D x)
    (h1 : (⟨1, SetLike.GradedOne.one_mem⟩ : A.deg 0) ∈ layerNum D 1) :
    gVer3Proj₁ A 0 hD 1 = Submodule.Quotient.mk ⟨⟨1, SetLike.GradedOne.one_mem⟩, h1⟩ := by
  dsimp only [gVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Ver3Alg.one_even, bottomLayerHom_mkQ, bottomLayerHom_mkQ]
  exact congrArg _ (Subtype.ext (by rw [Ver3Alg.oneLayer_val]; exact A.degProj_subtype 0 ⟨1, SetLike.GradedOne.one_mem⟩))

theorem gVer3Proj₁_natural {A₁ A₂ : GradedUnipAlg K} (φ : GradedUnipAlgHom A₁ A₂) (n : ℕ)
    {D₁ : Module.End K (A₁.deg n)} (hD₁ : ∀ x, (A₁.endDeg n - 1) x = D₁ x)
    {D₂ : Module.End K (A₂.deg n)} (hD₂ : ∀ y, (A₂.endDeg n - 1) y = D₂ y)
    (f : A₁.deg n →ₗ[K] A₂.deg n) (hf : ∀ x, (f x : A₂.carrier) = φ.toAlgHom x.1) (hfD : ∀ x, f (D₁ x) = D₂ (f x)) (z : Ver3Alg K A₁.P) :
    bottomLayerHom D₁ D₂ f hfD 1 (gVer3Proj₁ A₁ n hD₁ z) = gVer3Proj₁ A₂ n hD₂ (Ver3Alg.map φ.toAlgHom φ.map_P z) := by
  dsimp only [gVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; rw [Ver3Alg.map_even]
  rcases Submodule.Quotient.mk_surjective _ z.even with ⟨u, hu⟩; rw [← hu]; simp only [bottomLayerHom_mkQ]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_))
  change (f (A₁.degProj n u.1) : A₂.carrier) = _; rw [hf]; exact (GradedUnipAlg.degProj_comm_algHom φ n u.1).symm

theorem gVer3Proj₂_natural {A₁ A₂ : GradedUnipAlg K} (φ : GradedUnipAlgHom A₁ A₂) (n : ℕ)
    {D₁ : Module.End K (A₁.deg n)} (hD₁ : ∀ x, (A₁.endDeg n - 1) x = D₁ x)
    {D₂ : Module.End K (A₂.deg n)} (hD₂ : ∀ y, (A₂.endDeg n - 1) y = D₂ y)
    (f : A₁.deg n →ₗ[K] A₂.deg n) (hf : ∀ x, (f x : A₂.carrier) = φ.toAlgHom x.1) (hfD : ∀ x, f (D₁ x) = D₂ (f x)) (z : Ver3Alg K A₁.P) :
    bottomLayerHom D₁ D₂ f hfD 2 (gVer3Proj₂ A₁ n hD₁ z) = gVer3Proj₂ A₂ n hD₂ (Ver3Alg.map φ.toAlgHom φ.map_P z) := by
  dsimp only [gVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; rw [Ver3Alg.map_odd]
  rcases Submodule.Quotient.mk_surjective _ z.odd with ⟨u, hu⟩; rw [← hu]; simp only [bottomLayerHom_mkQ]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_))
  change (f (A₁.degProj n u.1) : A₂.carrier) = _; rw [hf]; exact (GradedUnipAlg.degProj_comm_algHom φ n u.1).symm

/-- Transparent homogeneity predicate on `Ver3Alg K A.P` for a `GradedUnipAlg K`. -/
@[expose] def IsHomogV3 (A : GradedUnipAlg K) (d : ℕ) (par : Bool) (z : Ver3Alg K A.P) : Prop :=
  if par then ∃ u : BottomLayer (A.endDeg d - 1) 1,
      z = ⟨bottomLayerHom (A.endDeg d - 1) (A.P.toLinearMap - 1) (A.deg d).subtype (A.subtype_comm_sub_one d) 1 u, 0⟩
  else ∃ u : BottomLayer (A.endDeg d - 1) 2,
      z = ⟨0, bottomLayerHom (A.endDeg d - 1) (A.P.toLinearMap - 1) (A.deg d).subtype (A.subtype_comm_sub_one d) 2 u⟩

theorem isHomogV3_zero (A : GradedUnipAlg K) (d : ℕ) (par : Bool) : IsHomogV3 A d par 0 := by
  cases par <;> exact ⟨0, Ver3Alg.ext (by simp) (by simp)⟩

theorem isHomogV3_add {A : GradedUnipAlg K} {d : ℕ} {par : Bool} {x y : Ver3Alg K A.P}
    (hx : IsHomogV3 A d par x) (hy : IsHomogV3 A d par y) : IsHomogV3 A d par (x + y) := by
  cases par <;> rcases hx with ⟨u, rfl⟩ <;> rcases hy with ⟨v, rfl⟩ <;> exact ⟨u + v, Ver3Alg.ext (by simp) (by simp)⟩

theorem isHomogV3_smul {A : GradedUnipAlg K} {d : ℕ} {par : Bool} (c : K) {x : Ver3Alg K A.P}
    (hx : IsHomogV3 A d par x) : IsHomogV3 A d par (c • x) := by
  cases par <;> rcases hx with ⟨u, rfl⟩ <;> exact ⟨c • u, Ver3Alg.ext (by simp) (by simp)⟩

theorem isHomogV3_one (A : GradedUnipAlg K) : IsHomogV3 A 0 true 1 := by
  refine ⟨Submodule.Quotient.mk ⟨⟨1, SetLike.GradedOne.one_mem⟩, mem_layerNum_one (Subtype.ext (by change A.P 1 - 1 = 0; rw [map_one, sub_self]))⟩, Ver3Alg.ext ?_ (by simp)⟩
  rw [Ver3Alg.one_even, bottomLayerHom_mkQ]; exact congrArg Submodule.Quotient.mk (Subtype.ext (Ver3Alg.oneLayer_val A.P))

theorem isHomogV3_mul {A : GradedUnipAlg K} {d₁ d₂ : ℕ} {p₁ p₂ : Bool} {x y : Ver3Alg K A.P}
    (hx : IsHomogV3 A d₁ p₁ x) (hy : IsHomogV3 A d₂ p₂ y) : IsHomogV3 A (d₁ + d₂) (p₁ == p₂) (x * y) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have hB := A.isUnipBilin_mul d₁ d₂; have hR := isUnipBilin_algMul A.P
  have hc : ∀ u v, (A.deg (d₁ + d₂)).subtype (A.mulBilin d₁ d₂ u v) = LinearMap.mul K A.carrier ((A.deg d₁).subtype u) ((A.deg d₂).subtype v) := fun _ _ ↦ rfl
  cases p₁ <;> cases p₂ <;> rcases hx with ⟨u, rfl⟩ <;> rcases hy with ⟨v, rfl⟩
  · exact ⟨ver3Bilin22 (A.mulBilin d₁ d₂) hB u v, Ver3Alg.ext (by simp only [Ver3Alg.mul_even, map_zero, zero_add]; exact (ver3Bilin22_comp hB hR _ (A.subtype_comm_sub_one d₁) _ (A.subtype_comm_sub_one d₂) _ (A.subtype_comm_sub_one (d₁ + d₂)) hc u v).symm) (by simp)⟩
  · exact ⟨verPBilinc1 3 (A.mulBilin d₁ d₂) hB (by decide) (by decide) u v, Ver3Alg.ext (by simp) (by simp only [Ver3Alg.mul_odd, map_zero, zero_add]; exact (verPBilinc1_comp 3 hB hR (by decide) (by decide) _ (A.subtype_comm_sub_one d₁) _ (A.subtype_comm_sub_one d₂) _ (A.subtype_comm_sub_one (d₁ + d₂)) hc u v).symm)⟩
  · exact ⟨verPBilin1c 3 (A.mulBilin d₁ d₂) hB (by decide) (by decide) u v, Ver3Alg.ext (by simp) (by simp only [Ver3Alg.mul_odd, map_zero, add_zero]; exact (verPBilin1c_comp 3 hB hR (by decide) (by decide) _ (A.subtype_comm_sub_one d₁) _ (A.subtype_comm_sub_one d₂) _ (A.subtype_comm_sub_one (d₁ + d₂)) hc u v).symm)⟩
  · exact ⟨verPBilin11 (A.mulBilin d₁ d₂) hB u v, Ver3Alg.ext (by simp only [Ver3Alg.mul_even, map_zero, add_zero]; exact (verPBilin11_comp hB hR _ (A.subtype_comm_sub_one d₁) _ (A.subtype_comm_sub_one d₂) _ (A.subtype_comm_sub_one (d₁ + d₂)) hc u v).symm) (by simp)⟩

private lemma ver3Proj_mul_aux {A₁ A₂ A : GradedUnipAlg K}
    (φ₁ : A₁.carrier →ₐ[K] A.carrier) (hφ₁P : ∀ x, φ₁ (A₁.P x) = A.P (φ₁ x))
    (φ₂ : A₂.carrier →ₐ[K] A.carrier) (hφ₂P : ∀ y, φ₂ (A₂.P y) = A.P (φ₂ y))
    {d₁ d₂ d : ℕ} {D₁ : Module.End K (A₁.deg d₁)} (hD₁ : ∀ x, (A₁.endDeg d₁ - 1) x = D₁ x)
    {D₂ : Module.End K (A₂.deg d₂)} (hD₂ : ∀ y, (A₂.endDeg d₂ - 1) y = D₂ y)
    {D : Module.End K (A.deg d)} (hD : ∀ z, (A.endDeg d - 1) z = D z)
    (m : A₁.deg d₁ ⊗[K] A₂.deg d₂ →ₗ[K] A.deg d) (hm_val : ∀ x y, (m (x ⊗ₜ[K] y) : A.carrier) = φ₁ x.1 * φ₂ y.1)
    (hm_D : ∀ z, m (tensorDiff D₁ D₂ z) = D (m z)) {p₁ p₂ : Bool} {z₁ : Ver3Alg K A₁.P} {z₂ : Ver3Alg K A₂.P}
    (hz₁ : IsHomogV3 A₁ d₁ p₁ z₁) (hz₂ : IsHomogV3 A₂ d₂ p₂ z₂) :
    let z := Ver3Alg.map φ₁ hφ₁P z₁ * Ver3Alg.map φ₂ hφ₂P z₂
    match p₁, p₂ with
    | true, true => gVer3Proj₁ A d hD z = bottomLayerHom (tensorDiff D₁ D₂) D m hm_D 1 (ver3TensorMap₁ D₁ D₂ (gVer3Proj₁ A₁ d₁ hD₁ z₁ ⊗ₜ[K] gVer3Proj₁ A₂ d₂ hD₂ z₂, 0))
    | false, false => gVer3Proj₁ A d hD z = bottomLayerHom (tensorDiff D₁ D₂) D m hm_D 1 (ver3TensorMap₁ D₁ D₂ (0, gVer3Proj₂ A₁ d₁ hD₁ z₁ ⊗ₜ[K] gVer3Proj₂ A₂ d₂ hD₂ z₂))
    | true, false => gVer3Proj₂ A d hD z = bottomLayerHom (tensorDiff D₁ D₂) D m hm_D 2 (ver3TensorMap₂ D₁ D₂ (gVer3Proj₁ A₁ d₁ hD₁ z₁ ⊗ₜ[K] gVer3Proj₂ A₂ d₂ hD₂ z₂, 0))
    | false, true => gVer3Proj₂ A d hD z = bottomLayerHom (tensorDiff D₁ D₂) D m hm_D 2 (ver3TensorMap₂ D₁ D₂ (0, gVer3Proj₂ A₁ d₁ hD₁ z₁ ⊗ₜ[K] gVer3Proj₁ A₂ d₂ hD₂ z₂)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hD₁_eq : A₁.endDeg d₁ - 1 = D₁ := LinearMap.ext hD₁; have hD₂_eq : A₂.endDeg d₂ - 1 = D₂ := LinearMap.ext hD₂; have hD_eq : A.endDeg d - 1 = D := LinearMap.ext hD
  have hm_Dg : ∀ z, m (tensorDiff (A₁.endDeg d₁ - 1) (A₂.endDeg d₂ - 1) z) = (A.endDeg d - 1) (m z) := fun z ↦ by rw [hD₁_eq, hD₂_eq, hD_eq, hm_D]
  have hsub₁ : ∀ {B : GradedUnipAlg K} (n : ℕ) {DB : Module.End K (B.deg n)} (hDB : ∀ x, (B.endDeg n - 1) x = DB x) (u : BottomLayer (B.endDeg n - 1) 1),
      gVer3Proj₁ B n hDB ⟨bottomLayerHom _ _ (B.deg n).subtype (B.subtype_comm_sub_one n) 1 u, 0⟩ = bottomLayerHom (B.endDeg n - 1) DB LinearMap.id hDB 1 u := fun n hDB u ↦ by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨x, rfl⟩
    rw [bottomLayerHom_mkQ, gVer3Proj₁_mk_homog _ n hDB x.1 _ (mapsTo_ker_inf_range_pow_hom LinearMap.id hDB 0 ⟨x.1, x.2, rfl⟩) 0, bottomLayerHom_mkQ]
  have hsub₂ : ∀ {B : GradedUnipAlg K} (n : ℕ) {DB : Module.End K (B.deg n)} (hDB : ∀ x, (B.endDeg n - 1) x = DB x) (u : BottomLayer (B.endDeg n - 1) 2),
      gVer3Proj₂ B n hDB ⟨0, bottomLayerHom _ _ (B.deg n).subtype (B.subtype_comm_sub_one n) 2 u⟩ = bottomLayerHom (B.endDeg n - 1) DB LinearMap.id hDB 2 u := fun n hDB u ↦ by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨x, rfl⟩
    rw [bottomLayerHom_mkQ, gVer3Proj₂_mk_homog _ n hDB 0 x.1 _ (mapsTo_ker_inf_range_pow_hom LinearMap.id hDB 1 ⟨x.1, x.2, rfl⟩), bottomLayerHom_mkQ]
  have hcomp_proj : ∀ (c : ℕ) (w : BottomLayer (tensorDiff (A₁.endDeg d₁ - 1) (A₂.endDeg d₂ - 1)) c),
      bottomLayerHom (A.endDeg d - 1) D LinearMap.id hD c
        (bottomLayerHom (A.P.toLinearMap - 1) (A.endDeg d - 1) (A.degProj d) (A.degProj_comm_sub_one d) c
          (bottomLayerHom _ _ ((A.deg d).subtype.comp m) (fun t ↦ by rw [LinearMap.comp_apply, hm_Dg]; rfl) c w)) =
      bottomLayerHom (tensorDiff D₁ D₂) D m hm_D c
        (bottomLayerHom _ _ (TensorProduct.map LinearMap.id LinearMap.id) (fun t ↦ by rw [hD₁_eq, hD₂_eq, TensorProduct.map_id]; rfl) c w) := fun c w ↦ by
    rcases Submodule.Quotient.mk_surjective _ w with ⟨x, rfl⟩
    simp only [bottomLayerHom_mkQ]; refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change A.degProj d (m x.1).1 = m (TensorProduct.map LinearMap.id LinearMap.id x.1)
    rw [A.degProj_subtype d (m x.1), TensorProduct.map_id, LinearMap.id_apply]
  cases p₁ <;> cases p₂ <;> rcases hz₁ with ⟨u, rfl⟩ <;> rcases hz₂ with ⟨v, rfl⟩
  · dsimp only; rw [hsub₂, hsub₂]; have hnat := ver3TensorMap₁_comp LinearMap.id hD₁ LinearMap.id hD₂ (0, u ⊗ₜ[K] v); simp only [TensorProduct.map_tmul, map_zero] at hnat
    rw [← hnat, ← hcomp_proj 1]; dsimp only [gVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; congr 2
    simp only [Ver3Alg.mul_even, Ver3Alg.map_even, Ver3Alg.map_odd, map_zero, zero_add, ver3TensorMap₁_apply, TensorProduct.lift.tmul, ← LinearMap.comp_apply, ← bottomLayerHom_comp]
    exact (ver3Bilin22_comp (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul A.P) (φ₁.toLinearMap.comp (A₁.deg d₁).subtype) _ (φ₂.toLinearMap.comp (A₂.deg d₂).subtype) _ ((A.deg d).subtype.comp m) _ hm_val u v).symm
  · dsimp only; rw [hsub₂, hsub₁]; have hnat := ver3TensorMap₂_comp LinearMap.id hD₁ LinearMap.id hD₂ (0, u ⊗ₜ[K] v); simp only [TensorProduct.map_tmul, map_zero] at hnat
    rw [← hnat, ← hcomp_proj 2]; dsimp only [gVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; congr 2
    simp only [Ver3Alg.mul_odd, Ver3Alg.map_even, Ver3Alg.map_odd, map_zero, zero_add, ver3TensorMap₂_apply, TensorProduct.lift.tmul, ← LinearMap.comp_apply, ← bottomLayerHom_comp]
    exact (verPBilinc1_comp 3 (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul A.P) (by decide) (by decide) (φ₁.toLinearMap.comp (A₁.deg d₁).subtype) _ (φ₂.toLinearMap.comp (A₂.deg d₂).subtype) _ ((A.deg d).subtype.comp m) _ hm_val u v).symm
  · dsimp only; rw [hsub₁, hsub₂]; have hnat := ver3TensorMap₂_comp LinearMap.id hD₁ LinearMap.id hD₂ (u ⊗ₜ[K] v, 0); simp only [TensorProduct.map_tmul, map_zero] at hnat
    rw [← hnat, ← hcomp_proj 2]; dsimp only [gVer3Proj₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; congr 2
    simp only [Ver3Alg.mul_odd, Ver3Alg.map_even, Ver3Alg.map_odd, map_zero, add_zero, ver3TensorMap₂_apply, TensorProduct.lift.tmul, ← LinearMap.comp_apply, ← bottomLayerHom_comp]
    exact (verPBilin1c_comp 3 (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul A.P) (by decide) (by decide) (φ₁.toLinearMap.comp (A₁.deg d₁).subtype) _ (φ₂.toLinearMap.comp (A₂.deg d₂).subtype) _ ((A.deg d).subtype.comp m) _ hm_val u v).symm
  · dsimp only; rw [hsub₁, hsub₁]; have hnat := ver3TensorMap₁_comp LinearMap.id hD₁ LinearMap.id hD₂ (u ⊗ₜ[K] v, 0); simp only [TensorProduct.map_tmul, map_zero] at hnat
    rw [← hnat, ← hcomp_proj 1]; dsimp only [gVer3Proj₁, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; congr 2
    simp only [Ver3Alg.mul_even, Ver3Alg.map_even, Ver3Alg.map_odd, map_zero, add_zero, ver3TensorMap₁_apply, TensorProduct.lift.tmul, ← LinearMap.comp_apply, ← bottomLayerHom_comp]
    exact (verPBilin11_comp (isUnipBilin_tensorMk _ _) (isUnipBilin_algMul A.P) (φ₁.toLinearMap.comp (A₁.deg d₁).subtype) _ (φ₂.toLinearMap.comp (A₂.deg d₂).subtype) _ ((A.deg d).subtype.comp m) _ hm_val u v).symm

/-- Unified graded `Ver_3` product-bijectivity step for both even and odd degrees `a`. -/
theorem gradedTS_prod {A₁ A₂ A : GradedUnipAlg K}
    [∀ i, FiniteDimensional K (A₁.deg i)] [∀ j, FiniteDimensional K (A₂.deg j)]
    (φ₁ : A₁.carrier →ₐ[K] A.carrier) (hφ₁P : ∀ x, φ₁ (A₁.P x) = A.P (φ₁ x))
    (φ₂ : A₂.carrier →ₐ[K] A.carrier) (hφ₂P : ∀ y, φ₂ (A₂.P y) = A.P (φ₂ y))
    (a : ℕ) [FiniteDimensional K (A.deg a)]
    (D₁ : ∀ i, Module.End K (A₁.deg i)) (hD₁ : ∀ i x, (A₁.endDeg i - 1) x = D₁ i x) (hD₁_c : ∀ i, D₁ i ^ 3 = 0)
    (D₂ : ∀ j, Module.End K (A₂.deg j)) (hD₂ : ∀ j y, (A₂.endDeg j - 1) y = D₂ j y) (hD₂_c : ∀ j, D₂ j ^ 3 = 0)
    (D : Module.End K (A.deg a)) (hD : ∀ z, (A.endDeg a - 1) z = D z)
    (eExt : (∀ i : Fin (a + 1), A₁.deg i.1 ⊗[K] A₂.deg (a - i.1)) ≃ₗ[K] A.deg a)
    (heExt_D : ∀ z, eExt (LinearMap.piMap (fun i ↦ tensorDiff (D₁ i.1) (D₂ (a - i.1))) z) = D (eExt z))
    (heExt_coe : ∀ (i : Fin (a + 1)) x y, (eExt (LinearMap.single K _ i (x ⊗ₜ[K] y)) : A.carrier) = φ₁ x.1 * φ₂ y.1)
    {T₁ T₂ : ℕ → Type*} [∀ i, AddCommGroup (T₁ i)] [∀ i, Module K (T₁ i)] [∀ j, AddCommGroup (T₂ j)] [∀ j, Module K (T₂ j)]
    {T : Type*} [AddCommGroup T] [Module K T] (eT : (∀ i : Fin (a + 1), T₁ i.1 ⊗[K] T₂ (a - i.1)) ≃ₗ[K] T)
    (ψ₁ : ∀ i, T₁ i →ₗ[K] Ver3Alg K A₁.P) (ψ₂ : ∀ j, T₂ j →ₗ[K] Ver3Alg K A₂.P) (ψ : T →ₗ[K] Ver3Alg K A.P)
    (hψ₁_h : ∀ i u, IsHomogV3 A₁ i (decide (Even i)) (ψ₁ i u)) (hψ₂_h : ∀ j v, IsHomogV3 A₂ j (decide (Even j)) (ψ₂ j v))
    (hψ_mul : ∀ (i : Fin (a + 1)) u v, ψ (eT (LinearMap.single K _ i (u ⊗ₜ[K] v))) = Ver3Alg.map φ₁ hφ₁P (ψ₁ i.1 u) * Ver3Alg.map φ₂ hφ₂P (ψ₂ (a - i.1) v))
    (hA : ∀ i, (Even i → Function.Bijective ((gVer3Proj₁ A₁ i (hD₁ i)).comp (ψ₁ i)) ∧ finrank K (BottomLayer (D₁ i) 2) = 0) ∧
               (Odd i → Function.Bijective ((gVer3Proj₂ A₁ i (hD₁ i)).comp (ψ₁ i)) ∧ finrank K (BottomLayer (D₁ i) 1) = 0))
    (hB : ∀ j, (Even j → Function.Bijective ((gVer3Proj₁ A₂ j (hD₂ j)).comp (ψ₂ j)) ∧ finrank K (BottomLayer (D₂ j) 2) = 0) ∧
               (Odd j → Function.Bijective ((gVer3Proj₂ A₂ j (hD₂ j)).comp (ψ₂ j)) ∧ finrank K (BottomLayer (D₂ j) 1) = 0)) :
    (Even a → Function.Bijective ((gVer3Proj₁ A a hD).comp ψ) ∧ finrank K (BottomLayer D 2) = 0) ∧
    (Odd a → Function.Bijective ((gVer3Proj₂ A a hD).comp ψ) ∧ finrank K (BottomLayer D 1) = 0) := by
  let eBL (c : ℕ) := (blPiEquiv (fun i : Fin (a + 1) ↦ tensorDiff (D₁ i.1) (D₂ (a - i.1))) c).symm.trans (blEquiv eExt heExt_D c)
  let f₁ i := (gVer3Proj₁ A₁ i (hD₁ i)).comp (ψ₁ i); let f₂ i := (gVer3Proj₂ A₁ i (hD₁ i)).comp (ψ₁ i)
  let g₁ j := (gVer3Proj₁ A₂ j (hD₂ j)).comp (ψ₂ j); let g₂ j := (gVer3Proj₂ A₂ j (hD₂ j)).comp (ψ₂ j)
  have hm_D : ∀ i : Fin (a + 1), ∀ z, (eExt.toLinearMap.comp (LinearMap.single K _ i)) (tensorDiff (D₁ i.1) (D₂ (a - i.1)) z) =
      D ((eExt.toLinearMap.comp (LinearMap.single K _ i)) z) := fun i z ↦ by
    change eExt (LinearMap.single K _ i _) = D (eExt (LinearMap.single K _ i z)); rw [← heExt_D]; congr 1
    funext j; by_cases hj : j = i <;> [(subst hj; simp [LinearMap.piMap]); simp [LinearMap.piMap, Pi.single_eq_of_ne hj]]
  constructor
  · intro ha_ev
    refine ⟨?_, by
      rw [← (eBL 2).finrank_eq, Module.finrank_pi_fintype]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases Nat.even_or_odd i.1 with hi | hi
      · have hbi : Even (a - i.1) := by obtain ⟨t, rfl⟩ := ha_ev; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
        exact finrank_ver3Tensor₂_eq_zero (hD₁_c i.1) (hD₂_c (a - i.1)) (Or.inr ((hB _).1 hbi).2) (Or.inl ((hA _).1 hi).2)
      · have hbi : Odd (a - i.1) := by obtain ⟨t, rfl⟩ := ha_ev; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s - 1, by omega⟩
        exact finrank_ver3Tensor₂_eq_zero (hD₁_c i.1) (hD₂_c (a - i.1)) (Or.inl ((hA _).2 hi).2) (Or.inr ((hB _).2 hbi).2)⟩
    let blk (i : Fin (a + 1)) := (ver3TensorMap₁ (D₁ i.1) (D₂ (a - i.1))).comp
      (LinearMap.prod (TensorProduct.map (f₁ i.1) (g₁ (a - i.1))) (TensorProduct.map (f₂ i.1) (g₂ (a - i.1))))
    refine bijective_of_piMap_diag_tmul eT (eBL 1) ((gVer3Proj₁ A a hD).comp ψ) blk (fun i ↦ ?_) (fun i u v ↦ ?_)
    · rcases Nat.even_or_odd i.1 with hi | hi
      · have hbi : Even (a - i.1) := by obtain ⟨t, rfl⟩ := ha_ev; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
        haveI : Subsingleton (BottomLayer (D₁ i.1) 2) := Module.finrank_zero_iff.mp ((hA _).1 hi).2
        exact bijective_prod_left_zero (ver3TensorEquiv₁ (hD₁_c i.1) (hD₂_c (a - i.1))) _
          (TensorProduct.congr (LinearEquiv.ofBijective _ ((hA _).1 hi).1) (LinearEquiv.ofBijective _ ((hB _).1 hbi).1)).bijective _
      · have hbi : Odd (a - i.1) := by obtain ⟨t, rfl⟩ := ha_ev; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s - 1, by omega⟩
        haveI : Subsingleton (BottomLayer (D₁ i.1) 1) := Module.finrank_zero_iff.mp ((hA _).2 hi).2
        exact bijective_prod_right_zero (ver3TensorEquiv₁ (hD₁_c i.1) (hD₂_c (a - i.1))) _ _
          (TensorProduct.congr (LinearEquiv.ofBijective _ ((hA _).2 hi).1) (LinearEquiv.ofBijective _ ((hB _).2 hbi).1)).bijective
    · have hL := congrArg (gVer3Proj₁ A a hD) (hψ_mul i u v)
      have hR := blEquiv_trans_piSymm_single (fun k : Fin (a + 1) ↦ tensorDiff (D₁ k.1) (D₂ (a - k.1)))
        D eExt heExt_D 1 i (eExt.toLinearMap.comp (LinearMap.single K _ i)) (fun _ ↦ rfl) (hm_D i) (blk i (u ⊗ₜ[K] v))
      rcases Nat.even_or_odd i.1 with hi | hi
      · have hbi : Even (a - i.1) := by obtain ⟨t, rfl⟩ := ha_ev; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
        haveI : Subsingleton (BottomLayer (D₁ i.1) 2) := Module.finrank_zero_iff.mp ((hA _).1 hi).2
        have hp := ver3Proj_mul_aux φ₁ hφ₁P φ₂ hφ₂P (hD₁ i.1) (hD₂ (a - i.1)) hD _ (heExt_coe i) (hm_D i) (by simpa [hi] using hψ₁_h i.1 u) (by simpa [hbi] using hψ₂_h (a - i.1) v)
        exact hL.trans (hp.trans ((congrArg (fun y ↦ bottomLayerHom _ _ _ (hm_D i) 1 (ver3TensorMap₁ _ _ (f₁ i.1 u ⊗ₜ[K] g₁ (a - i.1) v, y))) (Subsingleton.elim 0 _)).trans hR.symm))
      · have hbi : Odd (a - i.1) := by obtain ⟨t, rfl⟩ := ha_ev; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s - 1, by omega⟩
        haveI : Subsingleton (BottomLayer (D₁ i.1) 1) := Module.finrank_zero_iff.mp ((hA _).2 hi).2
        have hp := ver3Proj_mul_aux φ₁ hφ₁P φ₂ hφ₂P (hD₁ i.1) (hD₂ (a - i.1)) hD _ (heExt_coe i) (hm_D i)
          (by simpa [Nat.not_even_iff_odd.mpr hi] using hψ₁_h i.1 u) (by simpa [Nat.not_even_iff_odd.mpr hbi] using hψ₂_h (a - i.1) v)
        exact hL.trans (hp.trans ((congrArg (fun x ↦ bottomLayerHom _ _ _ (hm_D i) 1 (ver3TensorMap₁ _ _ (x, f₂ i.1 u ⊗ₜ[K] g₂ (a - i.1) v))) (Subsingleton.elim 0 _)).trans hR.symm))
  · intro ha_odd
    refine ⟨?_, by
      rw [← (eBL 1).finrank_eq, Module.finrank_pi_fintype]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases Nat.even_or_odd i.1 with hi | hi
      · have hbi : Odd (a - i.1) := by obtain ⟨t, rfl⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
        exact finrank_ver3Tensor₁_eq_zero (hD₁_c i.1) (hD₂_c (a - i.1)) (Or.inr ((hB _).2 hbi).2) (Or.inl ((hA _).1 hi).2)
      · have hbi : Even (a - i.1) := by obtain ⟨t, rfl⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
        exact finrank_ver3Tensor₁_eq_zero (hD₁_c i.1) (hD₂_c (a - i.1)) (Or.inl ((hA _).2 hi).2) (Or.inr ((hB _).1 hbi).2)⟩
    let blk (i : Fin (a + 1)) := (ver3TensorMap₂ (D₁ i.1) (D₂ (a - i.1))).comp
      (LinearMap.prod (TensorProduct.map (f₁ i.1) (g₂ (a - i.1))) (TensorProduct.map (f₂ i.1) (g₁ (a - i.1))))
    refine bijective_of_piMap_diag_tmul eT (eBL 2) ((gVer3Proj₂ A a hD).comp ψ) blk (fun i ↦ ?_) (fun i u v ↦ ?_)
    · rcases Nat.even_or_odd i.1 with hi | hi
      · have hbi : Odd (a - i.1) := by obtain ⟨t, rfl⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
        haveI : Subsingleton (BottomLayer (D₁ i.1) 2) := Module.finrank_zero_iff.mp ((hA _).1 hi).2
        exact bijective_prod_left_zero (ver3TensorEquiv₂ (hD₁_c i.1) (hD₂_c (a - i.1))) _
          (TensorProduct.congr (LinearEquiv.ofBijective _ ((hA _).1 hi).1) (LinearEquiv.ofBijective _ ((hB _).2 hbi).1)).bijective _
      · have hbi : Even (a - i.1) := by obtain ⟨t, rfl⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
        haveI : Subsingleton (BottomLayer (D₁ i.1) 1) := Module.finrank_zero_iff.mp ((hA _).2 hi).2
        exact bijective_prod_right_zero (ver3TensorEquiv₂ (hD₁_c i.1) (hD₂_c (a - i.1))) _ _
          (TensorProduct.congr (LinearEquiv.ofBijective _ ((hA _).2 hi).1) (LinearEquiv.ofBijective _ ((hB _).1 hbi).1)).bijective
    · have hL := congrArg (gVer3Proj₂ A a hD) (hψ_mul i u v)
      have hR := blEquiv_trans_piSymm_single (fun k : Fin (a + 1) ↦ tensorDiff (D₁ k.1) (D₂ (a - k.1)))
        D eExt heExt_D 2 i (eExt.toLinearMap.comp (LinearMap.single K _ i)) (fun _ ↦ rfl) (hm_D i) (blk i (u ⊗ₜ[K] v))
      rcases Nat.even_or_odd i.1 with hi | hi
      · have hbi : Odd (a - i.1) := by obtain ⟨t, rfl⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
        haveI : Subsingleton (BottomLayer (D₁ i.1) 2) := Module.finrank_zero_iff.mp ((hA _).1 hi).2
        have hp := ver3Proj_mul_aux φ₁ hφ₁P φ₂ hφ₂P (hD₁ i.1) (hD₂ (a - i.1)) hD _ (heExt_coe i) (hm_D i)
          (by simpa [hi] using hψ₁_h i.1 u) (by simpa [Nat.not_even_iff_odd.mpr hbi] using hψ₂_h (a - i.1) v)
        exact hL.trans (hp.trans ((congrArg (fun y ↦ bottomLayerHom _ _ _ (hm_D i) 2 (ver3TensorMap₂ _ _ (f₁ i.1 u ⊗ₜ[K] g₂ (a - i.1) v, y))) (Subsingleton.elim 0 _)).trans hR.symm))
      · have hbi : Even (a - i.1) := by obtain ⟨t, rfl⟩ := ha_odd; obtain ⟨s, hs⟩ := hi; have := i.2; exact ⟨t - s, by omega⟩
        haveI : Subsingleton (BottomLayer (D₁ i.1) 1) := Module.finrank_zero_iff.mp ((hA _).2 hi).2
        have hp := ver3Proj_mul_aux φ₁ hφ₁P φ₂ hφ₂P (hD₁ i.1) (hD₂ (a - i.1)) hD _ (heExt_coe i) (hm_D i)
          (by simpa [Nat.not_even_iff_odd.mpr hi] using hψ₁_h i.1 u) (by simpa [hbi] using hψ₂_h (a - i.1) v)
        exact hL.trans (hp.trans ((congrArg (fun x ↦ bottomLayerHom _ _ _ (hm_D i) 2 (ver3TensorMap₂ _ _ (x, f₂ i.1 u ⊗ₜ[K] g₁ (a - i.1) v))) (Subsingleton.elim 0 _)).trans hR.symm))

end GradedVer3Prod

/-! ### 3. Core Formula `(TS)` at `p = 3` via `Ver3Alg` -/

section TSChar3

variable {K : Type*} [Field K] [CharP K 3]

private noncomputable def tsGradedAlg (A : Type*) [AddCommGroup A] [Module K A] : GradedUnipAlg K where
  carrier := ExteriorAlgebra K (A ⊗[K] (Fin 2 → K))
  deg i := ⋀[K]^i (A ⊗[K] (Fin 2 → K))
  P := ExteriorAlgebra.map (1 + LinearMap.lTensor A (shift K 2))
  map_deg n x := exteriorAlgebra_map_mem _ n x

private lemma tsGradedAlg_endDeg_sub (A : Type*) [AddCommGroup A] [Module K A] (n : ℕ) (x : (tsGradedAlg (K := K) A).deg n) :
    ((tsGradedAlg (K := K) A).endDeg n - 1) x = (extMap n (1 + LinearMap.lTensor A (shift K 2)) - 1) x :=
  Subtype.ext (by simp only [LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub, GradedUnipAlg.endDeg_coe, extMap, exteriorPower_map_coe]; rfl)

private noncomputable def tsE0 (A : Type*) [AddCommGroup A] [Module K A] (v : A) : ExteriorAlgebra K (A ⊗[K] (Fin 2 → K)) :=
  ExteriorAlgebra.ι K (v ⊗ₜ[K] (Pi.single 0 1 : Fin 2 → K))
private noncomputable def tsE1 (A : Type*) [AddCommGroup A] [Module K A] (v : A) : ExteriorAlgebra K (A ⊗[K] (Fin 2 → K)) :=
  ExteriorAlgebra.ι K (v ⊗ₜ[K] (Pi.single 1 1 : Fin 2 → K))

private lemma tsP_sub_one_e0 (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    ((tsGradedAlg (K := K) A).P.toLinearMap - 1) (tsE0 A v) = 0 := by
  have hs0 : shift K 2 (Pi.single 0 (1 : K)) = 0 := funext fun i ↦ by fin_cases i <;> simp [shift]
  change ExteriorAlgebra.map (1 + LinearMap.lTensor A (shift K 2)) (tsE0 A v) - tsE0 A v = 0; simp [tsE0, hs0]

private lemma tsP_sub_one_e1 (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    ((tsGradedAlg (K := K) A).P.toLinearMap - 1) (tsE1 A v) = tsE0 A v := by
  have hs1 : shift K 2 (Pi.single 1 (1 : K)) = Pi.single 0 1 := funext fun i ↦ by fin_cases i <;> simp [shift]
  change ExteriorAlgebra.map (1 + LinearMap.lTensor A (shift K 2)) (tsE1 A v) - tsE1 A v = tsE0 A v; simp [tsE0, tsE1, hs1]

private lemma tsE0_mem_ln2 (A : Type*) [AddCommGroup A] [Module K A] (v : A) :
    tsE0 A v ∈ layerNum ((tsGradedAlg (K := K) A).P.toLinearMap - 1) 2 :=
  mem_layerNum_of_pow (c := 2) (tsP_sub_one_e0 A v) (by simpa [pow_one] using tsP_sub_one_e1 A v)

private noncomputable def tsGen (A : Type*) [AddCommGroup A] [Module K A] : A →ₗ[K] Ver3Alg K (tsGradedAlg (K := K) A).P where
  toFun v := ⟨0, Submodule.Quotient.mk ⟨tsE0 A v, tsE0_mem_ln2 A v⟩⟩
  map_add' _ _ := Ver3Alg.ext (by simp) (by change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _; rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (by simp [tsE0, TensorProduct.add_tmul])))
  map_smul' _ _ := Ver3Alg.ext (by simp) (by change Submodule.Quotient.mk _ = _ • Submodule.Quotient.mk _; rw [← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (by dsimp [tsE0]; rw [← TensorProduct.smul_tmul', map_smul])))

private lemma tsGen_comm (A : Type*) [AddCommGroup A] [Module K A] (u v : A) :
    tsGen (K := K) A u * tsGen (K := K) A v = tsGen (K := K) A v * tsGen (K := K) A u :=
  Ver3Alg.odd_comm ⟨tsE0 A u, tsE0_mem_ln2 A u⟩ ⟨tsE0 A v, tsE0_mem_ln2 A v⟩ (tsP_sub_one_e1 A u) (tsP_sub_one_e1 A v)
    (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)) (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _))

private lemma tsGen_cube_zero (A : Type*) [AddCommGroup A] [Module K A] (v : A) : tsGen (K := K) A v ^ 3 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
  let m : layerNum ((tsGradedAlg (K := K) A).P.toLinearMap - 1) 2 := ⟨tsE0 A v, tsE0_mem_ln2 A v⟩
  let m2 : layerNum ((tsGradedAlg (K := K) A).P.toLinearMap - 1) 1 :=
    ⟨tsE0 A v * tsE1 A v - tsE1 A v * tsE0 A v, ver3Alg_odd_mul_odd_mem (LinearMap.mem_ker.mp m.2.1) (tsP_sub_one_e1 A v) (LinearMap.mem_ker.mp m.2.1) (tsP_sub_one_e1 A v)⟩
  rw [ver3Alg_odd_mul_odd m m (tsP_sub_one_e1 A v) (tsP_sub_one_e1 A v)]; refine ver3Alg_even_mul_odd_eq_zero m2 m ?_
  change (tsE0 A v * tsE1 A v - tsE1 A v * tsE0 A v) * tsE0 A v = 0
  have hswap : tsE0 A v * tsE1 A v = -(tsE1 A v * tsE0 A v) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  rw [sub_mul, hswap, neg_mul, mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero, neg_zero, sub_self]

private noncomputable def tsCommSubalg (A : Type*) [AddCommGroup A] [Module K A] :
    Subalgebra K (Ver3Alg K (tsGradedAlg (K := K) A).P) := Algebra.adjoin K (Set.range (tsGen A))

private noncomputable instance tsCommRing (A : Type*) [AddCommGroup A] [Module K A] : CommRing (tsCommSubalg (K := K) A) :=
  { (inferInstance : Ring (tsCommSubalg (K := K) A)) with
    mul_comm := fun a b ↦ Subtype.ext <| by
      have hcomm : ∀ x ∈ tsCommSubalg (K := K) A, ∀ y ∈ tsCommSubalg (K := K) A, x * y = y * x := by
        intro x hx; refine Algebra.adjoin_induction (hx := hx) ?_ (fun r y _ ↦ Algebra.commutes r y)
          (fun _ _ _ _ h1 h2 y hy ↦ by rw [add_mul, mul_add, h1 y hy, h2 y hy]) (fun _ _ _ _ h1 h2 y hy ↦ by rw [mul_assoc, h2 y hy, ← mul_assoc, h1 y hy, mul_assoc])
        rintro _ ⟨u, rfl⟩ y hy; refine Algebra.adjoin_induction (hx := hy) ?_ (fun r ↦ (Algebra.commutes r _).symm)
          (fun _ _ _ _ h1 h2 ↦ by rw [mul_add, add_mul, h1, h2]) (fun _ _ _ _ h1 h2 ↦ by rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc])
        rintro _ ⟨v, rfl⟩; exact tsGen_comm A u v
      exact hcomm a.1 a.2 b.1 b.2 }

private noncomputable def tsAlgHom (A : Type*) [AddCommGroup A] [Module K A] : TruncAlg K 3 A →ₐ[K] Ver3Alg K (tsGradedAlg (K := K) A).P :=
  (tsCommSubalg A).val.comp (TruncAlg.lift ((tsGen A).codRestrict (tsCommSubalg A).toSubmodule fun v ↦ Algebra.subset_adjoin ⟨v, rfl⟩)
    fun v ↦ Subtype.ext (tsGen_cube_zero A v))

private lemma tsAlgHom_ι (A : Type*) [AddCommGroup A] [Module K A] (v : A) : tsAlgHom (K := K) A (TruncAlg.ι K 3 A v) = tsGen A v := by
  dsimp only [tsAlgHom]; rw [AlgHom.comp_apply, TruncAlg.lift_ι]; rfl

private lemma tsPAlg_comm_rTensor {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] (g : A →ₗ[K] B) (x : (tsGradedAlg (K := K) A).carrier) :
    ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g) ((tsGradedAlg A).P x) = (tsGradedAlg B).P (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g) x) := by
  simp only [tsGradedAlg, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]; congr 2; exact TensorProduct.ext' fun _ _ ↦ by simp

private lemma tsAlgHom_natural {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] (g : A →ₗ[K] B) (z : TruncAlg K 3 A) :
    Ver3Alg.map (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g)) (tsPAlg_comm_rTensor g) (tsAlgHom A z) = tsAlgHom B (TruncAlg.map (p := 3) g z) := by
  induction z using TruncAlg.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | ι v => rw [TruncAlg.map_ι, tsAlgHom_ι, tsAlgHom_ι]; refine Ver3Alg.ext (by simp [tsGen, Ver3Alg.map_even]) ?_; simp only [Ver3Alg.map_odd, tsGen, LinearMap.coe_mk, AddHom.coe_mk, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (by simp [tsE0]))
  | mul _ _ ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

private lemma tsAlgHom_isHomog (A : Type*) [AddCommGroup A] [Module K A] {a : ℕ} (x : TruncSym K 3 A a) :
    IsHomogV3 (tsGradedAlg A) a (decide (Even a)) (tsAlgHom A x.1) := by
  obtain ⟨x, hx⟩ := x; dsimp only
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; exact isHomogV3_smul r (isHomogV3_one (tsGradedAlg A))
  | add _ _ _ _ _ h1 h2 => rw [map_add]; exact isHomogV3_add h1 h2
  | mem_mul u hu d v hv ih =>
    obtain ⟨w, rfl⟩ := hu; rw [map_mul, tsAlgHom_ι]
    have h0m : tsE0 A w ∈ ⋀[K]^1 (A ⊗[K] (Fin 2 → K)) := by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ (w ⊗ₜ[K] (Pi.single 0 1 : Fin 2 → K))
    have h1m : tsE1 A w ∈ ⋀[K]^1 (A ⊗[K] (Fin 2 → K)) := by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ (w ⊗ₜ[K] (Pi.single 1 1 : Fin 2 → K))
    have hgen : IsHomogV3 (tsGradedAlg A) 1 false (tsGen A w) :=
      ⟨Submodule.Quotient.mk ⟨⟨tsE0 A w, h0m⟩, mem_layerNum_of_pow (c := 2) (Subtype.ext (tsP_sub_one_e0 A w)) (by simpa [pow_one] using Subtype.ext (tsP_sub_one_e1 A w) : (((tsGradedAlg A).endDeg 1 - 1) ^ 1) ⟨tsE1 A w, h1m⟩ = ⟨tsE0 A w, h0m⟩)⟩,
       Ver3Alg.ext rfl (by simp only [tsGen, LinearMap.coe_mk, AddHom.coe_mk, bottomLayerHom_mkQ]; rfl)⟩
    have hm := isHomogV3_mul hgen ih
    have hpar : (false == decide (Even d)) = decide (Even (d + 1)) := by rcases Nat.even_or_odd d with hd | hd <;> [simp [hd, Nat.not_even_iff_odd.mpr hd.add_one]; simp [Nat.not_even_iff_odd.mpr hd, hd.add_one]]
    rwa [hpar, add_comm 1 d] at hm

private noncomputable def tsLayerMap₁ (A : Type*) [AddCommGroup A] [Module K A] (a : ℕ) :
    TruncSym K 3 A a →ₗ[K] BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 1 :=
  (gVer3Proj₁ (tsGradedAlg A) a (tsGradedAlg_endDeg_sub A a)).comp ((tsAlgHom A).toLinearMap.comp (TruncSym K 3 A a).subtype)

private noncomputable def tsLayerMap₂ (A : Type*) [AddCommGroup A] [Module K A] (a : ℕ) :
    TruncSym K 3 A a →ₗ[K] BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 2 :=
  (gVer3Proj₂ (tsGradedAlg A) a (tsGradedAlg_endDeg_sub A a)).comp ((tsAlgHom A).toLinearMap.comp (TruncSym K 3 A a).subtype)

private lemma tsLayerMap_comm_rTensor {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (g : A →ₗ[K] B) (a : ℕ) (z : ⋀[K]^a (A ⊗[K] (Fin 2 → K))) :
    exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g) ((extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) z) =
      (extMap a (1 + LinearMap.lTensor B (shift K 2)) - 1) (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g) z) :=
  Subtype.ext (by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub, exteriorPower_map_coe, extMap, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]; congr 3; exact TensorProduct.ext' fun _ _ ↦ by simp)

private lemma tsLayerMap₁_natural {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] (g : A →ₗ[K] B) (a : ℕ) (x : TruncSym K 3 A a) :
    bottomLayerHom _ _ (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g)) (tsLayerMap_comm_rTensor g a) 1 (tsLayerMap₁ A a x) = tsLayerMap₁ B a (truncSymHom 3 a g x) :=
  (gVer3Proj₁_natural ⟨ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g), tsPAlg_comm_rTensor g, exteriorAlgebra_map_mem _⟩ a
    (tsGradedAlg_endDeg_sub A a) (tsGradedAlg_endDeg_sub B a) (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g))
    (exteriorPower_map_coe _ a) (tsLayerMap_comm_rTensor g a) (tsAlgHom A x.1)).trans
    (congrArg (gVer3Proj₁ (tsGradedAlg B) a (tsGradedAlg_endDeg_sub B a)) (tsAlgHom_natural g x.1))

private lemma tsLayerMap₂_natural {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] (g : A →ₗ[K] B) (a : ℕ) (x : TruncSym K 3 A a) :
    bottomLayerHom _ _ (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g)) (tsLayerMap_comm_rTensor g a) 2 (tsLayerMap₂ A a x) = tsLayerMap₂ B a (truncSymHom 3 a g x) :=
  (gVer3Proj₂_natural ⟨ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) g), tsPAlg_comm_rTensor g, exteriorAlgebra_map_mem _⟩ a
    (tsGradedAlg_endDeg_sub A a) (tsGradedAlg_endDeg_sub B a) (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) g))
    (exteriorPower_map_coe _ a) (tsLayerMap_comm_rTensor g a) (tsAlgHom A x.1)).trans
    (congrArg (gVer3Proj₂ (tsGradedAlg B) a (tsGradedAlg_endDeg_sub B a)) (tsAlgHom_natural g x.1))

private def TSHolds (A : Type*) [AddCommGroup A] [Module K A] [FiniteDimensional K A] (a : ℕ) : Prop :=
  (Even a → Function.Bijective (tsLayerMap₁ (K := K) A a) ∧ finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 2) = 0) ∧
  (Odd a → Function.Bijective (tsLayerMap₂ (K := K) A a) ∧ finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 1) = 0)

private lemma tsHolds_equiv {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B] (e : A ≃ₗ[K] B) (a : ℕ) (hB : TSHolds (K := K) B a) : TSHolds (K := K) A a := by
  let eExt := extLinearEquiv a (TensorProduct.congr e (LinearEquiv.refl K (Fin 2 → K)))
  have hcongr_eq : (TensorProduct.congr e (LinearEquiv.refl K (Fin 2 → K))).toLinearMap = LinearMap.rTensor (Fin 2 → K) e.toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have heExt : ∀ z, eExt ((extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) z) = (extMap a (1 + LinearMap.lTensor B (shift K 2)) - 1) (eExt z) := fun z ↦ by
    change exteriorPower.map a (TensorProduct.congr e (LinearEquiv.refl K _)).toLinearMap _ = _; rw [hcongr_eq]; exact tsLayerMap_comm_rTensor e.toLinearMap a z
  have hbl_eq : ∀ c z, blEquiv eExt heExt c z = bottomLayerHom _ _ (exteriorPower.map a (LinearMap.rTensor (Fin 2 → K) e.toLinearMap)) (tsLayerMap_comm_rTensor e.toLinearMap a) c z := fun c z ↦ by
    rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
    simp only [blEquiv, LinearEquiv.ofLinearMap_apply, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (by change exteriorPower.map a _ v.1 = _; rw [hcongr_eq]))
  refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · obtain ⟨hb, hf⟩ := hB.1 hev
    refine ⟨(Function.Bijective.of_comp_iff' (blEquiv eExt heExt 1).bijective _).mp ?_, (blEquiv eExt heExt 2).finrank_eq.trans hf⟩
    rw [show (blEquiv eExt heExt 1).toEquiv ∘ tsLayerMap₁ A a = tsLayerMap₁ B a ∘ (truncSymMapLinearEquiv 3 a e).toEquiv from
      funext fun x ↦ (hbl_eq 1 _).trans (tsLayerMap₁_natural e.toLinearMap a x)]
    exact hb.comp (truncSymMapLinearEquiv 3 a e).bijective
  · obtain ⟨hb, hf⟩ := hB.2 hodd
    refine ⟨(Function.Bijective.of_comp_iff' (blEquiv eExt heExt 2).bijective _).mp ?_, (blEquiv eExt heExt 1).finrank_eq.trans hf⟩
    rw [show (blEquiv eExt heExt 2).toEquiv ∘ tsLayerMap₂ A a = tsLayerMap₂ B a ∘ (truncSymMapLinearEquiv 3 a e).toEquiv from
      funext fun x ↦ (hbl_eq 2 _).trans (tsLayerMap₂_natural e.toLinearMap a x)]
    exact hb.comp (truncSymMapLinearEquiv 3 a e).bijective

private lemma tsHolds_deg_zero (A : Type*) [AddCommGroup A] [Module K A] [FiniteDimensional K A] : TSHolds (K := K) A 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
  have hdimT : finrank K (TruncSym K 3 A 0) = 1 := by rw [(truncSymZeroEquiv 3 A).finrank_eq, Module.finrank_self]
  have hD0 : extMap 0 (1 + LinearMap.lTensor A (shift K 2)) - 1 = 0 := by rw [extMap_zero, sub_self]
  have hdimE : finrank K (⋀[K]^0 (A ⊗[K] (Fin 2 → K))) = 1 := by rw [exteriorPower.finrank_eq, Nat.choose_zero_right]
  have hF1 : finrank K (BottomLayer (extMap 0 (1 + LinearMap.lTensor A (shift K 2)) - 1) 1) = 1 := by rw [finrank_bottomLayer_eq_blockCount _ le_rfl, extMap_zero, blockCount_one]; simp [hdimE]
  have hF2 : finrank K (BottomLayer (extMap 0 (1 + LinearMap.lTensor A (shift K 2)) - 1) 2) = 0 := by rw [finrank_bottomLayer_eq_blockCount _ (by decide), extMap_zero, blockCount_one]; simp
  refine ⟨bijective_of_finrank_one _ hdimT hF1 (u := ⟨1, TruncSym.one_mem⟩) fun h0 ↦ ?_, hF2⟩
  have hval : tsLayerMap₁ A 0 ⟨1, TruncSym.one_mem⟩ = Submodule.Quotient.mk ⟨⟨1, SetLike.GradedOne.one_mem⟩, mem_layerNum_one (by rw [hD0]; rfl)⟩ :=
    (congrArg (gVer3Proj₁ (tsGradedAlg A) 0 (tsGradedAlg_endDeg_sub A 0)) (map_one (tsAlgHom A))).trans (gVer3Proj₁_one (tsGradedAlg A) (tsGradedAlg_endDeg_sub A 0) _)
  rw [hval, Submodule.Quotient.mk_eq_zero] at h0; rcases h0.2 with ⟨w, hw⟩
  have hw' : (extMap 0 (1 + LinearMap.lTensor A (shift K 2)) - 1) w = ⟨1, SetLike.GradedOne.one_mem⟩ := by simpa [pow_one] using hw
  rw [hD0, LinearMap.zero_apply] at hw'; exact one_ne_zero (congrArg Subtype.val hw'.symm)

private lemma tsHolds_fin0 (a : ℕ) : TSHolds (K := K) (Fin 0 → K) a := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  cases a with
  | zero => exact tsHolds_deg_zero (Fin 0 → K)
  | succ a =>
    haveI : Subsingleton (TruncSym K 3 (Fin 0 → K) (a + 1)) := subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
    haveI : Subsingleton (⋀[K]^(a + 1) ((Fin 0 → K) ⊗[K] (Fin 2 → K))) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, Module.finrank_tensorProduct, finrank_fin_fun, zero_mul, Nat.choose_zero_succ])
    exact ⟨fun _ ↦ ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩, Module.finrank_zero_of_subsingleton⟩,
           fun _ ↦ ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩, Module.finrank_zero_of_subsingleton⟩⟩

private lemma tsHolds_fin1 (a : ℕ) : TSHolds (K := K) (Fin 1 → K) a := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e0 : Fin 1 → K := Pi.single 0 1; let u0 : Fin 2 → K := Pi.single 0 1; let u1 : Fin 2 → K := Pi.single 1 1
  let eV := tsFin1Equiv (K := K); have hcomp_lin : eV.toLinearMap.comp (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) = (1 + shift K 2).comp eV.toLinearMap := LinearMap.ext tsFin1Equiv_D
  have hdimT_le2 : ∀ k < 3, finrank K (TruncSym K 3 (Fin 1 → K) k) = 1 := fun k hk ↦ by
    rw [finrank_truncSym_eq 3 k (Pi.basisFun K (Fin 1))]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ ⟨k, hk⟩, by simp⟩, fun α ↦ Subtype.ext <| funext fun i ↦ by fin_cases i; exact Fin.ext (by simpa using α.2)⟩
  match a with
  | 0 => exact tsHolds_deg_zero (Fin 1 → K)
  | 1 =>
    refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    let D1V := extMap 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1
    have hbc : ∀ c, blockCount (extMap 1 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2))) c = if c = 2 then 1 else 0 := fun c ↦ by
      rw [blockCount_extMap_conj eV tsFin1Equiv_D 1 c, blockCount_extMap_one, show (1 + shift K 2 : Module.End K (Fin 2 → K)) = jordanBlock K 2 from rfl, blockCount_jordanBlock K (by decide : 0 < 2) c]
    have hF1 : finrank K (BottomLayer D1V 1) = 0 := by rw [finrank_bottomLayer_eq_blockCount _ le_rfl, hbc 1]; simp
    have hF2 : finrank K (BottomLayer D1V 2) = 1 := by rw [finrank_bottomLayer_eq_blockCount _ (by decide), hbc 2]; simp
    have hsq : D1V ^ 2 = 0 := by
      apply LinearMap.ext; intro z; apply (extLinearEquiv 1 eV).injective
      have hconj : ∀ t w, extLinearEquiv 1 eV ((D1V ^ t) w) = ((extMap 1 (1 + shift K 2) - 1) ^ t) (extLinearEquiv 1 eV w) := fun t ↦ by
        induction t with | zero => intro _; rfl | succ t ih =>
          intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; apply Subtype.ext
          simp only [D1V, LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub, extLinearEquiv_coe, extMap, exteriorPower_map_coe]
          congr 1; rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp_lin, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
      rw [hconj, LinearMap.zero_apply, map_zero]
      have h2 : (extMap 1 (1 + shift K 2) - 1) ^ 2 = 0 := by
        rw [show (1 + shift K 2 : Module.End K (Fin 2 → K)) = jordanBlock K 2 from rfl]
        apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
        have hstep : ∀ g : Fin 1 → Fin 2 → K, (extMap 1 (jordanBlock K 2) - 1) (exteriorPower.ιMulti K 1 g) = exteriorPower.ιMulti K 1 (shift K 2 ∘ g) := fun g ↦
          Subtype.ext (by simp [extMap, jordanBlock, exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply])
        simp only [LinearMap.compAlternatingMap_apply, pow_two, Module.End.mul_apply, hstep, LinearMap.zero_apply]; apply Subtype.ext
        simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Function.comp_apply]
        rw [show shift K 2 (shift K 2 (f 0)) = (shift K 2 ^ 2) (f 0) from rfl, shift_pow_self]; simp
      rw [h2, LinearMap.zero_apply]
    refine ⟨bijective_of_finrank_one _ (hdimT_le2 1 (by decide)) hF2 (u := ⟨TruncAlg.ι K 3 _ e0, TruncSym.ι_mem e0⟩) fun h0 ↦ ?_, hF1⟩
    have h0m : tsE0 (K := K) (Fin 1 → K) e0 ∈ ⋀[K]^1 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) := by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ (e0 ⊗ₜ[K] u0)
    have h1m : tsE1 (K := K) (Fin 1 → K) e0 ∈ ⋀[K]^1 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) := by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ (e0 ⊗ₜ[K] u1)
    have hval : tsLayerMap₂ (Fin 1 → K) 1 ⟨TruncAlg.ι K 3 _ e0, TruncSym.ι_mem e0⟩ =
        Submodule.Quotient.mk ⟨⟨tsE0 (Fin 1 → K) e0, h0m⟩, mem_layerNum_of_pow (c := 2)
          (by rw [← tsGradedAlg_endDeg_sub]; exact Subtype.ext (tsP_sub_one_e0 _ e0))
          (by rw [pow_one, ← tsGradedAlg_endDeg_sub]; exact Subtype.ext (tsP_sub_one_e1 _ e0) : (D1V ^ 1) ⟨tsE1 _ e0, h1m⟩ = ⟨tsE0 _ e0, h0m⟩)⟩ :=
      (congrArg (gVer3Proj₂ (tsGradedAlg (Fin 1 → K)) 1 (tsGradedAlg_endDeg_sub _ 1)) (tsAlgHom_ι _ e0)).trans
        (gVer3Proj₂_mk_homog (tsGradedAlg (Fin 1 → K)) 1 (tsGradedAlg_endDeg_sub _ 1) 0 ⟨tsE0 _ e0, h0m⟩ (tsE0_mem_ln2 _ e0) _)
    rw [hval, Submodule.Quotient.mk_eq_zero] at h0; rcases h0.2 with ⟨w, hw⟩; rw [hsq, LinearMap.zero_apply] at hw
    let φ : ((Fin 1 → K) ⊗[K] (Fin 2 → K)) →ₗ[K] Module.End K (Fin 2 → K) := (LinearMap.toSpanSingleton K _ (shift K 2)).comp ((LinearMap.proj 0).comp eV.toLinearMap)
    have hφ_sq : ∀ z, φ z * φ z = 0 := fun z ↦ by change (eV z 0 • shift K 2) * (eV z 0 • shift K 2) = 0; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← pow_two, shift_pow_self, smul_zero, smul_zero]
    have hl0 := congrArg (ExteriorAlgebra.lift K ⟨φ, hφ_sq⟩) (congrArg Subtype.val hw).symm
    rw [map_zero, tsE0, ExteriorAlgebra.lift_ι_apply, show φ (e0 ⊗ₜ[K] u0) = shift K 2 by change (eV (e0 ⊗ₜ[K] u0) 0) • shift K 2 = shift K 2; simp [eV, tsFin1Equiv_tmul, e0, u0]] at hl0
    exact (by simp [shift, u1] : shift K 2 u1 0 ≠ 0) (congrFun (LinearMap.congr_fun hl0 u1) 0)
  | 2 =>
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have hfinV : finrank K ((Fin 1 → K) ⊗[K] (Fin 2 → K)) = 2 := by rw [eV.finrank_eq, finrank_fin_fun]
    have h1 : extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) = 1 := by
      have h1' : IsUnipotent (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) := ⟨3, by rw [add_sub_cancel_left]; exact lTensor_shift_pow_eq_zero (by decide)⟩
      simpa [hfinV] using extMap_finrank_eq_one h1'
    have hD2_0 : extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1 = 0 := by rw [h1, sub_self]
    have hdimE : finrank K (⋀[K]^2 ((Fin 1 → K) ⊗[K] (Fin 2 → K))) = 1 := by rw [exteriorPower.finrank_eq, hfinV, Nat.choose_self]
    have hF1 : finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 1) = 1 := by rw [finrank_bottomLayer_eq_blockCount _ le_rfl, h1, blockCount_one]; simp [hdimE]
    have hF2 : finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) 2) = 0 := by rw [finrank_bottomLayer_eq_blockCount _ (by decide), h1, blockCount_one]; simp
    have hmem2 : TruncAlg.ι K 3 (Fin 1 → K) e0 ^ 2 ∈ TruncSym K 3 (Fin 1 → K) 2 := by simpa using TruncSym.pow_mem (TruncSym.ι_mem (K := K) (p := 3) e0) 2
    refine ⟨bijective_of_finrank_one _ (hdimT_le2 2 (by decide)) hF1 (u := ⟨_, hmem2⟩) fun h0 ↦ ?_, hF2⟩
    let m0 : layerNum ((tsGradedAlg (K := K) (Fin 1 → K)).P.toLinearMap - 1) 2 := ⟨tsE0 _ e0, tsE0_mem_ln2 _ e0⟩
    have hm2 := ver3Alg_odd_mul_odd_mem (LinearMap.mem_ker.mp m0.2.1) (tsP_sub_one_e1 _ e0) (LinearMap.mem_ker.mp m0.2.1) (tsP_sub_one_e1 _ e0)
    have hsq : tsAlgHom (K := K) (Fin 1 → K) (TruncAlg.ι K 3 _ e0 ^ 2) = ⟨Submodule.Quotient.mk ⟨tsE0 _ e0 * tsE1 _ e0 - tsE1 _ e0 * tsE0 _ e0, hm2⟩, 0⟩ := by
      rw [map_pow, pow_two, tsAlgHom_ι]; exact ver3Alg_odd_mul_odd m0 m0 (tsP_sub_one_e1 _ e0) (tsP_sub_one_e1 _ e0)
    have hpm : tsE0 (K := K) (Fin 1 → K) e0 * tsE1 _ e0 - tsE1 _ e0 * tsE0 _ e0 ∈ ⋀[K]^2 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) := by
      have h0m : tsE0 (K := K) (Fin 1 → K) e0 ∈ ⋀[K]^1 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) := by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ (e0 ⊗ₜ[K] u0)
      have h1m : tsE1 (K := K) (Fin 1 → K) e0 ∈ ⋀[K]^1 ((Fin 1 → K) ⊗[K] (Fin 2 → K)) := by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ (e0 ⊗ₜ[K] u1)
      exact Submodule.sub_mem _ (SetLike.GradedMul.mul_mem h0m h1m) (SetLike.GradedMul.mul_mem h1m h0m)
    have hval : tsLayerMap₁ (Fin 1 → K) 2 ⟨_, hmem2⟩ = Submodule.Quotient.mk ⟨⟨_, hpm⟩, mem_layerNum_one (by rw [hD2_0]; rfl)⟩ :=
      (congrArg (gVer3Proj₁ (tsGradedAlg (Fin 1 → K)) 2 (tsGradedAlg_endDeg_sub _ 2)) hsq).trans
        (gVer3Proj₁_mk_homog (tsGradedAlg (Fin 1 → K)) 2 (tsGradedAlg_endDeg_sub _ 2) ⟨_, hpm⟩ hm2 _ 0)
    rw [hval, Submodule.Quotient.mk_eq_zero] at h0; rcases h0.2 with ⟨w, hw⟩
    have hw' : (extMap 2 (1 + LinearMap.lTensor (Fin 1 → K) (shift K 2)) - 1) w = ⟨_, hpm⟩ := by simpa [pow_one] using hw
    rw [hD2_0, LinearMap.zero_apply] at hw'
    have hdiff0 : tsE0 (K := K) (Fin 1 → K) e0 * tsE1 _ e0 - tsE1 _ e0 * tsE0 _ e0 = 0 := (congrArg Subtype.val hw').symm
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _), sub_neg_eq_add, ← two_smul K] at hdiff0
    have h2ne : (2 : K) ≠ 0 := fun h2 ↦ by have : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h2); omega
    have hmap0 := congrArg (ExteriorAlgebra.map eV.toLinearMap) ((smul_eq_zero.mp hdiff0).resolve_left h2ne)
    rw [map_mul, map_zero] at hmap0
    have hι01 : ExteriorAlgebra.map eV.toLinearMap (tsE0 _ e0) * ExteriorAlgebra.map eV.toLinearMap (tsE1 _ e0) =
        (exteriorPower.ιMulti K 2 ![u0, u1] : ExteriorAlgebra K (Fin 2 → K)) := by
      simp only [tsE0, tsE1, ExteriorAlgebra.map_apply_ι, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      congr 2 <;> simp [eV, tsFin1Equiv_tmul, e0, u0, u1]
    rw [hι01] at hmap0
    have hne : (exteriorPower.ιMulti K 2 ![u0, u1] : ⋀[K]^2 (Fin 2 → K)) ≠ 0 := fun hz ↦ by
      have hp := congrArg (exteriorPower.pairingDual K (Fin 2 → K) 2 (exteriorPower.ιMulti K 2 ![LinearMap.proj 0, LinearMap.proj 1])) hz
      rw [map_zero, exteriorPower.pairingDual_ιMulti_ιMulti] at hp
      have hmat : Matrix.of (fun i j : Fin 2 ↦ (![LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) 0, LinearMap.proj 1] i) (![u0, u1] j)) = (1 : Matrix (Fin 2) (Fin 2) K) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [u0, u1]
      rw [hmat, Matrix.det_one] at hp; exact one_ne_zero hp
    exact hne (Subtype.ext hmap0)
  | m + 3 =>
    haveI : Subsingleton (TruncSym K 3 (Fin 1 → K) (m + 3)) := subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
    haveI : Subsingleton (⋀[K]^(m + 3) ((Fin 1 → K) ⊗[K] (Fin 2 → K))) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, eV.finrank_eq, finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)])
    exact ⟨fun _ ↦ ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩, Module.finrank_zero_of_subsingleton⟩,
           fun _ ↦ ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩, Module.finrank_zero_of_subsingleton⟩⟩

private lemma tsHolds_prod {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (hA : ∀ i, TSHolds (K := K) A i) (hB : ∀ j, TSHolds (K := K) B j) (a : ℕ) : TSHolds (K := K) (A × B) a := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eExt := (extAlgProdEquiv (K := K) (A ⊗[K] (Fin 2 → K)) (B ⊗[K] (Fin 2 → K)) a).trans (extLinearEquiv a (prodTensorRightEquiv A B (Fin 2 → K)))
  have heV : ∀ z, prodTensorRightEquiv A B (Fin 2 → K) ((1 + LinearMap.prodMap (LinearMap.lTensor A (shift K 2)) (LinearMap.lTensor B (shift K 2))) z) =
      (1 + LinearMap.lTensor (A × B) (shift K 2)) (prodTensorRightEquiv A B (Fin 2 → K) z) := by
    have hinl : ∀ z, LinearMap.rTensor (Fin 2 → K) (LinearMap.inl K A B) ((1 + LinearMap.lTensor A (shift K 2)) z) = (1 + LinearMap.lTensor (A × B) (shift K 2)) (LinearMap.rTensor (Fin 2 → K) (LinearMap.inl K A B) z) :=
      fun z ↦ by induction z using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
    have hinr : ∀ z, LinearMap.rTensor (Fin 2 → K) (LinearMap.inr K A B) ((1 + LinearMap.lTensor B (shift K 2)) z) = (1 + LinearMap.lTensor (A × B) (shift K 2)) (LinearMap.rTensor (Fin 2 → K) (LinearMap.inr K A B) z) :=
      fun z ↦ by induction z using TensorProduct.inductionOn with | tmul _ _ => simp | add _ _ hx hy => simp [map_add, hx, hy]
    rintro ⟨z₁, z₂⟩; rw [show (z₁, z₂) = (z₁, 0) + (0, z₂) by ext <;> simp, map_add, map_add, map_add]; congr 1
    · rw [show (1 + LinearMap.prodMap (LinearMap.lTensor A (shift K 2)) (LinearMap.lTensor B (shift K 2))) (z₁, 0) = ((1 + LinearMap.lTensor A (shift K 2)) z₁, 0) by ext <;> simp, prodTensorRightEquiv_inl, prodTensorRightEquiv_inl, hinl]
    · rw [show (1 + LinearMap.prodMap (LinearMap.lTensor A (shift K 2)) (LinearMap.lTensor B (shift K 2))) (0, z₂) = (0, (1 + LinearMap.lTensor B (shift K 2)) z₂) by ext <;> simp, prodTensorRightEquiv_inr, prodTensorRightEquiv_inr, hinr]
  have heExt_D : ∀ w, eExt (LinearMap.piMap (fun i : Fin (a + 1) ↦ tensorDiff (extMap i.1 (1 + LinearMap.lTensor A (shift K 2)) - 1) (extMap (a - i.1) (1 + LinearMap.lTensor B (shift K 2)) - 1)) w) =
      (extMap a (1 + LinearMap.lTensor (A × B) (shift K 2)) - 1) (eExt w) := fun w ↦ by
    dsimp only [eExt, LinearEquiv.trans_apply]; rw [extAlgProdEquiv_diff]
    apply Subtype.ext; simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub, extLinearEquiv_coe, extMap, exteriorPower_map_coe, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 3; exact LinearMap.ext heV
  have heExt_coe : ∀ (i : Fin (a + 1)) x y, (eExt (LinearMap.single K _ i (x ⊗ₜ[K] y)) : ExteriorAlgebra K ((A × B) ⊗[K] (Fin 2 → K))) =
      ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inl K A B)) x.1 * ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inr K A B)) y.1 := fun i x y ↦ by
    dsimp only [eExt, LinearEquiv.trans_apply]; rw [extLinearEquiv_coe, extAlgProdEquiv_single_coe, map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 2 <;> [congr 1; congr 1] <;> (apply LinearMap.ext; intro _; simp)
  exact gradedTS_prod (A₁ := tsGradedAlg A) (A₂ := tsGradedAlg B) (A := tsGradedAlg (A × B))
    (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inl K A B))) (tsPAlg_comm_rTensor (LinearMap.inl K A B))
    (ExteriorAlgebra.map (LinearMap.rTensor (Fin 2 → K) (LinearMap.inr K A B))) (tsPAlg_comm_rTensor (LinearMap.inr K A B)) a
    (fun i ↦ extMap i (1 + LinearMap.lTensor A (shift K 2)) - 1) (tsGradedAlg_endDeg_sub A) (fun i ↦ extMap_one_add_sub_one_pow_prime 3 (lTensor_shift_pow_eq_zero (by decide)) i)
    (fun j ↦ extMap j (1 + LinearMap.lTensor B (shift K 2)) - 1) (tsGradedAlg_endDeg_sub B) (fun j ↦ extMap_one_add_sub_one_pow_prime 3 (lTensor_shift_pow_eq_zero (by decide)) j)
    (extMap a (1 + LinearMap.lTensor (A × B) (shift K 2)) - 1) (tsGradedAlg_endDeg_sub (A × B) a)
    eExt heExt_D heExt_coe (truncSymProdLinearEquiv 3 A B a)
    (fun i ↦ (tsAlgHom A).toLinearMap.comp (TruncSym K 3 A i).subtype) (fun j ↦ (tsAlgHom B).toLinearMap.comp (TruncSym K 3 B j).subtype)
    ((tsAlgHom (A × B)).toLinearMap.comp (TruncSym K 3 (A × B) a).subtype) (fun _ u ↦ tsAlgHom_isHomog A u) (fun _ v ↦ tsAlgHom_isHomog B v)
    (fun i u v ↦ by
      change tsAlgHom (A × B) (truncSymProdLinearEquiv 3 A B a (LinearMap.single K _ i (u ⊗ₜ[K] v))).1 = _
      rw [truncSymProdLinearEquiv_single, map_mul]
      exact congrArg₂ (· * ·) (tsAlgHom_natural (LinearMap.inl K A B) u.1).symm (tsAlgHom_natural (LinearMap.inr K A B) v.1).symm)
    hA hB

private lemma tsHolds_fin (w : ℕ) : ∀ a, TSHolds (K := K) (Fin w → K) a := by
  induction w with | zero => exact tsHolds_fin0 | succ w ih => intro a; exact tsHolds_equiv (finSuccEquiv w) a (tsHolds_prod ih tsHolds_fin1 a)

/-- **Core Formula `(TS)` at `p = 3` (General `A`, Equivariant)**:
for every finite-dimensional `A`, `f : End K A`, and degree `a : ℕ`,
`F_1(⋀^a(A ⊠ J_2^P)) ≃ₗ T^a(A)` (`F_2 = 0`) for even `a`, and
`F_2(⋀^a(A ⊠ J_2^P)) ≃ₗ T^a(A)` (`F_1 = 0`) for odd `a`. -/
theorem bottomLayer_extMap_tensor_J2_char3 {A : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (f : Module.End K A) (a : ℕ) (hcomm : Commute (LinearMap.lTensor A (shift K 2)) (LinearMap.rTensor (Fin 2 → K) f)) :
    (Even a →
      (∃ e : TruncSym K 3 A a ≃ₗ[K] BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 1,
        ∀ x, e (truncSymMap 3 a f x) = bottomLayerMap (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1)
          (extMap a (LinearMap.rTensor (Fin 2 → K) f)) (commute_exteriorPower_map_diff hcomm a) 1 (e x)) ∧
      finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 2) = 0) ∧
    (Odd a →
      (∃ e : TruncSym K 3 A a ≃ₗ[K] BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 2,
        ∀ x, e (truncSymMap 3 a f x) = bottomLayerMap (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1)
          (extMap a (LinearMap.rTensor (Fin 2 → K) f)) (commute_exteriorPower_map_diff hcomm a) 2 (e x)) ∧
      finrank K (BottomLayer (extMap a (1 + LinearMap.lTensor A (shift K 2)) - 1) 1) = 0) := by
  have hA : TSHolds (K := K) A a := tsHolds_equiv (Module.finBasis K A).equivFun a (tsHolds_fin (finrank K A) a)
  exact ⟨fun hev ↦ ⟨⟨LinearEquiv.ofBijective (tsLayerMap₁ A a) (hA.1 hev).1, fun x ↦ ((blHom_eq_blMap (commute_exteriorPower_map_diff hcomm a) _ 1 _).symm.trans (tsLayerMap₁_natural f a x)).symm⟩, (hA.1 hev).2⟩,
    fun hodd ↦ ⟨⟨LinearEquiv.ofBijective (tsLayerMap₂ A a) (hA.2 hodd).1, fun x ↦ ((blHom_eq_blMap (commute_exteriorPower_map_diff hcomm a) _ 2 _).symm.trans (tsLayerMap₂_natural f a x)).symm⟩, (hA.2 hodd).2⟩⟩

/-- **`(TS)` Layer-Parity Transfer at `p = 3`**: `P_T(w)` implies `HasLayerParity 3` on `⋀^a(J_w ⊠ J_2^P)`. -/
theorem hasLayerParity_extMap_tensor_J2_char3 (w a : ℕ)
    (hPT : HasParity 3 (truncSymMap 3 a (jordanBlock K w)) ((a * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity 3 (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
      (extMap a (LinearMap.rTensor (Fin 2 → K) (jordanBlock K w)))
      (commute_exteriorPower_map_diff (commute_tensor_jordanBlock w 2) a)
      ((a : ZMod 2) * ((w + 2 : ℕ) : ZMod 2) + 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hTS := bottomLayer_extMap_tensor_J2_char3 (K := K) (jordanBlock K w) a (commute_tensor_jordanBlock w 2)
  intro c' hc1 hcp d hd hne; have hc2 : c' = 1 ∨ c' = 2 := by omega
  rcases Nat.even_or_odd a with ha_ev | ha_odd
  · obtain ⟨⟨e, he⟩, hF2⟩ := hTS.1 ha_ev; rcases hc2 with rfl | rfl
    · rw [← blockCount_conj _ _ e he d] at hne; rw [hPT d hd hne, Nat.cast_add, Nat.cast_mul, zmod2_cast_even ha_ev]; decide
    · haveI : Subsingleton (BottomLayer (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 2) := Module.finrank_zero_iff.mp hF2
      exact absurd (blockCount_of_subsingleton _ d) hne
  · obtain ⟨⟨e, he⟩, hF1⟩ := hTS.2 ha_odd; rcases hc2 with rfl | rfl
    · haveI : Subsingleton (BottomLayer (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1) 1) := Module.finrank_zero_iff.mp hF1
      exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [← blockCount_conj _ _ e he d] at hne
      by_cases hw0 : w = 0
      · subst hw0; have ha1 : 1 ≤ a := by obtain ⟨t, rfl⟩ := ha_odd; omega
        haveI : Subsingleton (TruncSym K 3 (Fin 0 → K) a) := subsingleton_truncSym_of_gt 3 (by rw [finrank_fin_fun]; omega)
        exact absurd (blockCount_of_subsingleton _ d) hne
      · rw [hPT d hd hne, Nat.cast_add, Nat.cast_mul, zmod2_cast_odd ha_odd, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_add, Nat.cast_ofNat, zmod2_two_eq_zero]
        generalize (w : ZMod 2) = z; fin_cases z <;> decide

end TSChar3

end

end OddPJordan
