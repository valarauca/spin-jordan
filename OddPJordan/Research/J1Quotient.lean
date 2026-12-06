module

public import JordanCore.Exterior
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

set_option linter.style.header false

/-!
# `J_1`-Quotient Poincaré Duality Algebra `Ā(L)`

Formalizes the `J_1`-quotient space `J1Quot f = ker(f - 1) / (ker(f - 1) ∩ im(f - 1))`
(`Subquot (ker (f - 1)) (range (f - 1))`) and the graded-commutative Poincaré duality algebra
`Ā(L) = ⨁_r J1Quot (extMap r u)`:

* `n1_eq_finrank_ker_sub_ker_inf_range`, `finrank_j1Quot_eq_n1`: `dim J1Quot f = n_1(f)`.
* `j1QuotPairing_isPerfPair`: invariant perfect pairings descend to perfect pairings on `J1Quot`.
* `j1ExtQuot_poincare_duality`, `j1ExtMul_comm`: `Ā(L)` is a graded-commutative Poincaré duality
  algebra with `dim Ā^0 = dim Ā^(dim L) = 1`.
* `j1QuotTensorMap_injective`, `j1ExtProdMap_injective`: injectivity of the tensor product map and
  the graded product map `Ā(L₁) ⊗ Ā(L₂) → Ā(L₁ ⊕ L₂)`.
-/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable {K : Type*} [Field K]

private lemma exists_functional_eq_one {Q : Type*} [AddCommGroup Q] [Module K Q]
    [FiniteDimensional K Q] {v : Q} (hv : v ≠ 0) : ∃ ψ : Q →ₗ[K] K, ψ v = 1 := by
  let eQ := (Module.finBasis K Q).equivFun
  have hne : eQ v ≠ 0 := fun h ↦ hv (eQ.injective (by simpa using h))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨((eQ v i)⁻¹ • LinearMap.proj i).comp eQ.toLinearMap, by simp [inv_mul_cancel₀ hi]⟩

private lemma surjective_of_isUnipotent {M : Type*} [AddCommGroup M] [Module K M]
    {f : Module.End K M} (hf : IsUnipotent f) : Function.Surjective f := by
  obtain ⟨u, hu⟩ := isUnit_of_isUnipotent hf
  intro y
  refine ⟨((u⁻¹ : (Module.End K M)ˣ) : Module.End K M) y, ?_⟩
  rw [← Module.End.mul_apply, ← hu, u.mul_inv, Module.End.one_apply]

private lemma wedge_comm_eq {M : Type*} [AddCommGroup M] [Module K M] (r s : ℕ)
    (a : ⋀[K]^r M) (b : ⋀[K]^s M) :
    exteriorPower.wedge K M s r b a =
      ((-1 : K) ^ (r * s)) • extCastEquiv (add_comm r s) (exteriorPower.wedge K M r s a b) := by
  have hcast : ∀ {m n : ℕ} (h : m = n) (z : ⋀[K]^m M),
      ((extCastEquiv h z : ⋀[K]^n M) : ExteriorAlgebra K M) = (z : ExteriorAlgebra K M) := by
    rintro m _ rfl z; rfl
  have hL : (exteriorPower.wedge K M s r).flip =
      ((-1 : K) ^ (r * s)) • ((exteriorPower.wedge K M r s).compr₂ (extCastEquiv (add_comm r s)).toLinearMap) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
    apply Subtype.ext
    change (exteriorPower.wedge K M s r (exteriorPower.ιMulti K s w) (exteriorPower.ιMulti K r v) : ExteriorAlgebra K M) =
      ((((-1 : K) ^ (r * s)) • extCastEquiv (add_comm r s)
        (exteriorPower.wedge K M r s (exteriorPower.ιMulti K r v) (exteriorPower.ιMulti K s w)) : ⋀[K]^(s + r) M) : ExteriorAlgebra K M)
    rw [SetLike.val_smul, hcast]
    simp only [exteriorPower.wedge, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := K) w v, Units.smul_def, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, ← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact LinearMap.congr_fun (LinearMap.congr_fun hL a) b

private lemma wedgePairing_inv {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {u : Module.End K M} (hu : IsUnipotent u) {r s : ℕ} (hrs : r + s = finrank K M)
    (x : ⋀[K]^r M) (y : ⋀[K]^s M) :
    exteriorPower.wedgePairing (Module.finBasis K M).exteriorPowerTopEquiv hrs (extMap r u x) (extMap s u y) =
      exteriorPower.wedgePairing (Module.finBasis K M).exteriorPowerTopEquiv hrs x y := by
  change (hrs ▸ (Module.finBasis K M).exteriorPowerTopEquiv.toLinearMap)
    (exteriorPower.wedge K M r s (extMap r u x) (extMap s u y)) = _
  rw [← extMap_wedge]
  exact (fun {n} (h : r + s = n) (vol : (⋀[K]^n M) ≃ₗ[K] K) (h1 : extMap n u = 1) (z : ⋀[K]^(r + s) M) ↦
    by subst h; change vol (extMap (r + s) u z) = vol z; rw [h1, Module.End.one_apply])
    hrs (Module.finBasis K M).exteriorPowerTopEquiv (extMap_finrank_eq_one hu) _

private lemma tensor_eq_zero_of_pairing_eq_zero {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (P₁ : V₁ →ₗ[K] W₁ →ₗ[K] K) (P₂ : V₂ →ₗ[K] W₂ →ₗ[K] K)
    (hP₁ : ∀ v₁ : V₁, (∀ w₁ : W₁, P₁ v₁ w₁ = 0) → v₁ = 0)
    (hP₂ : ∀ v₂ : V₂, (∀ w₂ : W₂, P₂ v₂ w₂ = 0) → v₂ = 0)
    (z : V₁ ⊗[K] V₂)
    (hz : ∀ (w₁ : W₁) (w₂ : W₂),
      TensorProduct.lift (LinearMap.mk₂ K (fun v₁ v₂ ↦ P₁ v₁ w₁ * P₂ v₂ w₂)
        (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, add_mul])
        (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
        (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add])
        (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm])) z = 0) :
    z = 0 := by
  let L : W₂ → (V₁ ⊗[K] V₂ →ₗ[K] V₁) := fun w₂ ↦
    TensorProduct.lift (LinearMap.mk₂ K (fun v₁ v₂ ↦ P₂ v₂ w₂ • v₁)
      (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)
      (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, add_smul])
      (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]))
  have hL0 : ∀ w₂ : W₂, L w₂ z = 0 := fun w₂ ↦ hP₁ _ fun w₁ ↦ by
    have hEq : ∀ t : V₁ ⊗[K] V₂, P₁ (L w₂ t) w₁ =
        TensorProduct.lift (LinearMap.mk₂ K (fun v₁ v₂ ↦ P₁ v₁ w₁ * P₂ v₂ w₂)
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, add_mul])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm])) t := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => simp [L, map_smul, mul_comm]
      | add _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb]
    rw [hEq z, hz w₁ w₂]
  let b₁ := Module.finBasis K V₁; let b₂ := Module.finBasis K V₂; let b12 := b₁.tensorProduct b₂
  have hz_exp : z = ∑ i : Fin (finrank K V₁),
      b₁ i ⊗ₜ[K] (∑ j : Fin (finrank K V₂), b12.repr z (i, j) • b₂ j) := by
    have h1 := (b12.sum_repr z).symm; rw [Fintype.sum_prod_type] at h1
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [TensorProduct.tmul_smul, b₁.tensorProduct_apply]
  have hcoeff : ∀ i : Fin (finrank K V₁), ∑ j : Fin (finrank K V₂), b12.repr z (i, j) • b₂ j = 0 := fun i ↦
    hP₂ _ fun w₂ ↦ by
      have h0 := hL0 w₂; rw [hz_exp, map_sum] at h0
      simp only [L, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at h0
      exact Fintype.linearIndependent_iff.mp b₁.linearIndependent _ h0 i
  rw [hz_exp]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff i, TensorProduct.tmul_zero]

private def subquotMap {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : Module.End K M} {g : Module.End K N} (φ : M →ₗ[K] N) (hφ : ∀ x, φ (f x) = g (φ x)) :
    Subquot (LinearMap.ker (f - 1)) (LinearMap.range (f - 1)) →ₗ[K]
    Subquot (LinearMap.ker (g - 1)) (LinearMap.range (g - 1)) :=
  Submodule.mapQ _ _
    (φ.restrict (p := LinearMap.ker (f - 1)) (q := LinearMap.ker (g - 1)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, ← hφ, ← map_sub]
      change φ ((f - 1) x) = 0; rw [LinearMap.mem_ker.mp hx, map_zero])
    (fun x ⟨z, hz⟩ ↦ ⟨φ z, by
      change (g - 1) (φ z) = φ x.1
      rw [LinearMap.sub_apply, Module.End.one_apply, ← hφ, ← map_sub]; exact congrArg φ hz⟩)

private def subquotPiMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    (f : ∀ i, Module.End K (P i)) :
    (∀ i, Subquot (LinearMap.ker (f i - 1)) (LinearMap.range (f i - 1))) →ₗ[K]
    Subquot (LinearMap.ker (LinearMap.piMap f - 1)) (LinearMap.range (LinearMap.piMap f - 1)) :=
  ∑ i : ι, (subquotMap (LinearMap.single K P i) fun x ↦ by
    funext j; by_cases hji : j = i <;> [(subst hji; simp); simp [Pi.single_eq_of_ne hji]]).comp (LinearMap.proj i)

private lemma subquotPiMap_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    (f : ∀ i, Module.End K (P i)) : Function.Injective (subquotPiMap (K := K) f) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  choose x hx using fun i : ι ↦ Submodule.Quotient.mk_surjective _ (q i)
  let xAll : LinearMap.ker (LinearMap.piMap f - 1) :=
    ⟨fun i ↦ (x i).1, by rw [LinearMap.mem_ker]; funext i; exact LinearMap.mem_ker.mp (x i).2⟩
  have hsum_single : xAll = ∑ i : ι, ⟨Pi.single i (x i).1, by
      rw [LinearMap.mem_ker]; funext j; by_cases hji : j = i
      · subst hji; simpa using LinearMap.mem_ker.mp (x j).2
      · simp [Pi.single_eq_of_ne hji]⟩ := Subtype.ext <| funext fun j ↦ by simp [xAll, Finset.sum_apply]
  have heq : subquotPiMap (K := K) f q = Submodule.Quotient.mk xAll := by
    rw [hsum_single]; change _ = ((LinearMap.range (LinearMap.piMap f - 1)).comap _).mkQ _; rw [map_sum]
    simp only [subquotPiMap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hx i]; rfl
  rw [heq, Submodule.Quotient.mk_eq_zero] at hq
  rcases hq with ⟨w, hw⟩
  funext i; rw [← hx i, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨w i, congrFun hw i⟩

end PrivateHelpers

public section

variable {K : Type*} [Field K]

/-- The invariant subspace `M^G = ker (f - 1)` of an endomorphism `f`. -/
@[expose] abbrev invSub {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) :
    Submodule K M := LinearMap.ker (f - 1)

/-- The `J_1`-quotient space `Ā(f) = ker (f - 1) / (ker (f - 1) ∩ im (f - 1))`. -/
@[expose] abbrev J1Quot {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) : Type _ :=
  Subquot (LinearMap.ker (f - 1)) (LinearMap.range (f - 1))

/-- `n_1(f) = dim ker(f - 1) - dim (ker(f - 1) ∩ im(f - 1))`. -/
theorem n1_eq_finrank_ker_sub_ker_inf_range {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (f : Module.End K M) :
    n1 f = finrank K (LinearMap.ker (f - 1)) -
      finrank K (LinearMap.ker (f - 1) ⊓ LinearMap.range (f - 1) : Submodule K M) := by
  have h0 := rankSeq_sub_succ_eq_finrank_ker_inf_range f 0
  have h1 := rankSeq_sub_succ_eq_finrank_ker_inf_range f 1
  rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, inf_top_eq] at h0
  rw [pow_one] at h1
  change (rankSeq f 0 - rankSeq f 1) - (rankSeq f 1 - rankSeq f 2) = _
  rw [h0, h1]

/-- `dim J1Quot f = n_1(f)`. -/
theorem finrank_j1Quot_eq_n1 {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (f : Module.End K M) :
    finrank K (J1Quot f) = n1 f := by
  have hquot := Submodule.finrank_quotient_add_finrank ((LinearMap.range (f - 1)).comap (LinearMap.ker (f - 1)).subtype)
  have hrad : finrank K ((LinearMap.range (f - 1)).comap (LinearMap.ker (f - 1)).subtype) =
      finrank K (LinearMap.ker (f - 1) ⊓ LinearMap.range (f - 1) : Submodule K M) :=
    LinearEquiv.finrank_eq
      { toFun := fun v ↦ ⟨v.1.1, v.1.2, v.2⟩, invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [n1_eq_finrank_ker_sub_ker_inf_range]
  change finrank K (J1Quot f) + _ = _ at hquot
  omega

/-- If `B : M × M' → K` is a perfect `(f, g)`-invariant pairing with `f` surjective, then for
`x ∈ ker(f - 1)`, `(∀ y ∈ ker(g - 1), B x y = 0) ↔ x ∈ range(f - 1)`. -/
theorem pairing_zero_on_invSub_iff_mem_range {M M' : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
    {f : Module.End K M} {g : Module.End K M'} (hf_surj : Function.Surjective f)
    {B : M →ₗ[K] M' →ₗ[K] K} (hB : B.IsPerfPair) (hinv : ∀ x y, B (f x) (g y) = B x y) :
    ∀ x ∈ invSub f, (∀ y ∈ invSub g, B x y = 0) ↔ x ∈ LinearMap.range (f - 1) := by
  have hchar : ∀ y : M', y ∈ invSub g ↔ ∀ z : M, B ((f - 1) z) y = 0 := fun y ↦ by
    refine ⟨fun hy z ↦ ?_, fun hzero ↦ ?_⟩
    · have hgy : g y = y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply, ← hinv z y, hgy, sub_self]
    · rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply]
      refine hB.bijective_right.1 (by rw [map_zero]; refine LinearMap.ext fun w ↦ ?_)
      obtain ⟨z, rfl⟩ := hf_surj w; change B (f z) (g y - y) = 0
      rw [map_sub, hinv, sub_eq_zero]
      have hz := hzero z; rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply] at hz
      exact (sub_eq_zero.mp hz).symm
  intro x _; refine ⟨fun hall ↦ ?_, fun ⟨z, hz⟩ y hy ↦ hz ▸ (hchar y).mp hy z⟩
  by_contra hnot; let W := LinearMap.range (f - 1)
  obtain ⟨ψ, hψ⟩ := exists_functional_eq_one (K := K) (v := (Submodule.Quotient.mk x : M ⧸ W))
    fun h0 ↦ hnot ((Submodule.Quotient.mk_eq_zero W).mp h0)
  obtain ⟨y, hy⟩ := hB.bijective_right.2 (ψ.comp W.mkQ)
  have hy_inv : y ∈ invSub g := (hchar y).mpr fun z ↦ by
    rw [LinearMap.congr_fun hy ((f - 1) z)]; change ψ (Submodule.Quotient.mk ((f - 1) z)) = 0
    rw [(Submodule.Quotient.mk_eq_zero W).mpr ⟨z, rfl⟩, map_zero]
  have h1 : B x y = (ψ.comp W.mkQ) x := LinearMap.congr_fun hy x
  rw [hall y hy_inv] at h1; exact one_ne_zero (hψ.symm.trans h1.symm)

/-- Descend an `(f, g)`-invariant pairing `B : M × M' → K` to `J1Quot f × J1Quot g → K`. -/
def j1QuotPairing {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
    {f : Module.End K M} {g : Module.End K M'}
    (B : M →ₗ[K] M' →ₗ[K] K) (hinv : ∀ x y, B (f x) (g y) = B x y) :
    J1Quot f →ₗ[K] J1Quot g →ₗ[K] K :=
  Submodule.liftQ _
    (LinearMap.flip (Submodule.liftQ _ (LinearMap.flip (B.compl₁₂ (invSub f).subtype (invSub g).subtype))
      fun y ⟨w, hw⟩ ↦ LinearMap.ext fun x ↦ by
        change B x.1 y.1 = 0
        have hfx : f x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
        rw [← hw, LinearMap.sub_apply, Module.End.one_apply, map_sub, ← hinv x.1 w, hfx, sub_self]))
    (fun x ⟨w, hw⟩ ↦ LinearMap.ext fun qy ↦ Submodule.Quotient.induction_on _ qy fun y ↦ by
      change B x.1 y.1 = 0
      have hgy : g y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
      rw [← hw, LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply, ← hinv w y.1, hgy, sub_self])

@[simp] theorem j1QuotPairing_mk {M M' : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] {f : Module.End K M} {g : Module.End K M'}
    (B : M →ₗ[K] M' →ₗ[K] K) (hinv : ∀ x y, B (f x) (g y) = B x y) (x : invSub f) (y : invSub g) :
    j1QuotPairing B hinv (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x.1 y.1 := rfl

theorem j1QuotPairing_isPerfPair_of_surjective {M M' : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
    {f : Module.End K M} {g : Module.End K M'}
    (hf_surj : Function.Surjective f) (hg_surj : Function.Surjective g)
    {B : M →ₗ[K] M' →ₗ[K] K} (hB : B.IsPerfPair) (hinv : ∀ x y, B (f x) (g y) = B x y) :
    (j1QuotPairing B hinv).IsPerfPair := by
  have hinj_left : Function.Injective (j1QuotPairing B hinv) := (injective_iff_map_eq_zero _).mpr fun qx hqx ↦
    Submodule.Quotient.induction_on _ qx (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr <|
      (pairing_zero_on_invSub_iff_mem_range hf_surj hB hinv x.1 x.2).mp fun y hy ↦ by
        simpa [j1QuotPairing_mk] using LinearMap.congr_fun hx (Submodule.Quotient.mk ⟨y, hy⟩)) hqx
  have hinj_right : Function.Injective (j1QuotPairing B hinv).flip := (injective_iff_map_eq_zero _).mpr fun qy hqy ↦
    Submodule.Quotient.induction_on _ qy (fun y hy ↦ (Submodule.Quotient.mk_eq_zero _).mpr <|
      (pairing_zero_on_invSub_iff_mem_range hg_surj ⟨hB.bijective_right, hB.bijective_left⟩ (fun a b ↦ hinv b a) y.1 y.2).mp
        fun x hx ↦ by simpa [j1QuotPairing_mk] using LinearMap.congr_fun hy (Submodule.Quotient.mk ⟨x, hx⟩)) hqy
  have hdim_eq : finrank K (J1Quot f) = finrank K (J1Quot g) := le_antisymm
    (by simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj_left)
    (by simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj_right)
  exact ⟨⟨hinj_left, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Subspace.dual_finrank_eq, hdim_eq])).mp hinj_left⟩,
    ⟨hinj_right, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Subspace.dual_finrank_eq, hdim_eq])).mp hinj_right⟩⟩

theorem j1QuotPairing_isPerfPair {M M' : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
    {f : Module.End K M} {g : Module.End K M'} (hf : IsUnipotent f) (hg : IsUnipotent g)
    {B : M →ₗ[K] M' →ₗ[K] K} (hB : B.IsPerfPair) (hinv : ∀ x y, B (f x) (g y) = B x y) :
    (j1QuotPairing B hinv).IsPerfPair :=
  j1QuotPairing_isPerfPair_of_surjective (surjective_of_isUnipotent hf) (surjective_of_isUnipotent hg) hB hinv

/-- Degree-`r` component `Ā^r(u) = J1Quot (extMap r u)` of the `J_1`-quotient algebra. -/
@[expose] abbrev j1ExtQuot {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M) (r : ℕ) : Type _ :=
  J1Quot (extMap r u)

/-- Graded multiplication `Ā^r(u) × Ā^s(u) → Ā^(r + s)(u)` induced by the exterior wedge product. -/
noncomputable def j1ExtMul {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M) (r s : ℕ) :
    j1ExtQuot u r →ₗ[K] j1ExtQuot u s →ₗ[K] j1ExtQuot u (r + s) := by
  have hmem : ∀ (x : invSub (extMap r u)) (y : invSub (extMap s u)),
      exteriorPower.wedge K M r s x.1 y.1 ∈ invSub (extMap (r + s) u) := fun x y ↦ by
    rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, extMap_wedge,
      sub_eq_zero.mp (LinearMap.mem_ker.mp x.2), sub_eq_zero.mp (LinearMap.mem_ker.mp y.2), sub_self]
  let mulInv : invSub (extMap r u) →ₗ[K] invSub (extMap s u) →ₗ[K] j1ExtQuot u (r + s) :=
    LinearMap.mk₂ K (fun x y ↦ Submodule.Quotient.mk ⟨exteriorPower.wedge K M r s x.1 y.1, hmem x y⟩)
      (fun _ _ y ↦ by rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (LinearMap.congr_fun (map_add (exteriorPower.wedge K M r s) _ _) y.1)))
      (fun _ _ y ↦ by rw [← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (LinearMap.congr_fun (map_smul (exteriorPower.wedge K M r s) _ _) y.1)))
      (fun x _ _ ↦ by rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (map_add (exteriorPower.wedge K M r s x.1) _ _)))
      (fun x _ _ ↦ by rw [← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (map_smul (exteriorPower.wedge K M r s x.1) _ _)))
  refine Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _ (LinearMap.flip mulInv) fun y ⟨z, hz⟩ ↦ LinearMap.ext fun x ↦ ?_))
    (fun x ⟨z, hz⟩ ↦ LinearMap.ext fun qy ↦ Submodule.Quotient.induction_on _ qy fun y ↦ ?_)
  · change Submodule.Quotient.mk _ = 0; rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨exteriorPower.wedge K M r s x.1 z, ?_⟩
    rw [LinearMap.sub_apply, Module.End.one_apply, extMap_wedge, sub_eq_zero.mp (LinearMap.mem_ker.mp x.2), ← map_sub]
    exact congrArg (exteriorPower.wedge K M r s x.1) hz
  · change Submodule.Quotient.mk _ = 0; rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨exteriorPower.wedge K M r s z y.1, ?_⟩
    rw [LinearMap.sub_apply, Module.End.one_apply, extMap_wedge, sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)]
    change (exteriorPower.wedge K M r s (extMap r u z) - exteriorPower.wedge K M r s z) y.1 = _
    rw [← map_sub]; exact LinearMap.congr_fun (congrArg (exteriorPower.wedge K M r s) hz) y.1

@[simp] theorem j1ExtMul_mk {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M)
    (r s : ℕ) (x : invSub (extMap r u)) (y : invSub (extMap s u)) :
    j1ExtMul u r s (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨exteriorPower.wedge K M r s x.1 y.1, by
        rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, extMap_wedge,
          sub_eq_zero.mp (LinearMap.mem_ker.mp x.2), sub_eq_zero.mp (LinearMap.mem_ker.mp y.2), sub_self]⟩ := rfl

/-- Poincaré duality and boundary dimensions of `Ā(u)`. -/
theorem j1ExtQuot_poincare_duality {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {u : Module.End K M} (hu : IsUnipotent u) :
    (∀ r, finrank K (j1ExtQuot u r) = n1 (extMap r u)) ∧
    finrank K (j1ExtQuot u 0) = 1 ∧
    finrank K (j1ExtQuot u (finrank K M)) = 1 ∧
    ∀ {r s : ℕ} (hrs : r + s = finrank K M),
      ∃ B : j1ExtQuot u r →ₗ[K] j1ExtQuot u s →ₗ[K] K,
        B.IsPerfPair ∧
        ∀ (x : invSub (extMap r u)) (y : invSub (extMap s u)),
          B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
            exteriorPower.wedgePairing (Module.finBasis K M).exteriorPowerTopEquiv hrs x.1 y.1 := by
  refine ⟨fun r ↦ finrank_j1Quot_eq_n1 (extMap r u),
    by rw [finrank_j1Quot_eq_n1, n1, blockCount_extMap_zero]; simp,
    by rw [finrank_j1Quot_eq_n1, n1, blockCount_extMap_finrank hu]; simp, fun {r s} hrs ↦ ?_⟩
  let W := exteriorPower.wedgePairing (Module.finBasis K M).exteriorPowerTopEquiv hrs
  have hW : W.IsPerfPair := inferInstance
  exact ⟨j1QuotPairing W (wedgePairing_inv hu hrs),
    j1QuotPairing_isPerfPair (isUnipotent_extMap hu r) (isUnipotent_extMap hu s) hW (wedgePairing_inv hu hrs),
    fun _ _ ↦ rfl⟩

/-- Transport `j1ExtQuot u` along a degree equality `m = n`. -/
noncomputable def j1ExtQuotCast {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M)
    {m n : ℕ} (h : m = n) : j1ExtQuot u m ≃ₗ[K] j1ExtQuot u n := by subst h; exact LinearEquiv.refl K _

/-- Graded-commutativity of `j1ExtMul`. -/
theorem j1ExtMul_comm {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M)
    (r s : ℕ) (x : j1ExtQuot u r) (y : j1ExtQuot u s) :
    j1ExtMul u s r y x = ((-1 : K) ^ (r * s)) • j1ExtQuotCast u (add_comm r s) (j1ExtMul u r s x y) := by
  refine Submodule.Quotient.induction_on _ x fun a ↦ Submodule.Quotient.induction_on _ y fun b ↦ ?_
  have hcast : ∀ {m n : ℕ} (h : m = n) (z : invSub (extMap m u)),
      j1ExtQuotCast u h (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨extCastEquiv h z.1, by subst h; exact z.2⟩ := by
    rintro m _ rfl z; rfl
  rw [j1ExtMul_mk, j1ExtMul_mk, hcast (add_comm r s), ← Submodule.Quotient.mk_smul]
  exact congrArg _ (Subtype.ext (wedge_comm_eq r s a.1 b.1))

/-- Canonical map `J1Quot f₁ ⊗ J1Quot f₂ →ₗ[K] J1Quot (f₁ ⊗ f₂)`. -/
def j1QuotTensorMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (f₁ : Module.End K M₁) (f₂ : Module.End K M₂) :
    J1Quot f₁ ⊗[K] J1Quot f₂ →ₗ[K] J1Quot (TensorProduct.map f₁ f₂) := by
  have hmem : ∀ (x : invSub f₁) (y : invSub f₂), x.1 ⊗ₜ[K] y.1 ∈ invSub (TensorProduct.map f₁ f₂) := fun x y ↦ by
    rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul,
      sub_eq_zero.mp (LinearMap.mem_ker.mp x.2), sub_eq_zero.mp (LinearMap.mem_ker.mp y.2), sub_self]
  let bil : invSub f₁ →ₗ[K] invSub f₂ →ₗ[K] J1Quot (TensorProduct.map f₁ f₂) :=
    LinearMap.mk₂ K (fun x y ↦ Submodule.Quotient.mk ⟨x.1 ⊗ₜ[K] y.1, hmem x y⟩)
      (fun _ _ _ ↦ by rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (TensorProduct.add_tmul _ _ _)))
      (fun _ _ _ ↦ by rw [← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (TensorProduct.smul_tmul' _ _ _).symm))
      (fun _ _ _ ↦ by rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (TensorProduct.tmul_add _ _ _)))
      (fun _ _ _ ↦ by rw [← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (TensorProduct.tmul_smul _ _ _)))
  refine TensorProduct.lift (Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _ (LinearMap.flip bil)
      fun y ⟨z, hz⟩ ↦ LinearMap.ext fun x ↦ ?_))
    (fun x ⟨z, hz⟩ ↦ LinearMap.ext fun qy ↦ Submodule.Quotient.induction_on _ qy fun y ↦ ?_))
  · change Submodule.Quotient.mk _ = 0; rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨x.1 ⊗ₜ[K] z, ?_⟩
    rw [LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul,
      sub_eq_zero.mp (LinearMap.mem_ker.mp x.2), ← TensorProduct.tmul_sub]
    exact congrArg (x.1 ⊗ₜ[K] ·) hz
  · change Submodule.Quotient.mk _ = 0; rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨z ⊗ₜ[K] y.1, ?_⟩
    rw [LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul,
      sub_eq_zero.mp (LinearMap.mem_ker.mp y.2), ← TensorProduct.sub_tmul]
    exact congrArg (· ⊗ₜ[K] y.1) hz

@[simp] theorem j1QuotTensorMap_tmul_mk {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (f₁ : Module.End K M₁) (f₂ : Module.End K M₂)
    (x : invSub f₁) (y : invSub f₂) :
    j1QuotTensorMap f₁ f₂ (Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨x.1 ⊗ₜ[K] y.1, by
        rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul,
          sub_eq_zero.mp (LinearMap.mem_ker.mp x.2), sub_eq_zero.mp (LinearMap.mem_ker.mp y.2), sub_self]⟩ := rfl

/-- Functorial action of an equivariant linear map on `J1Quot`. -/
def j1QuotMap {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : Module.End K M} {g : Module.End K N} (φ : M →ₗ[K] N) (hφ : ∀ x, φ (f x) = g (φ x)) :
    J1Quot f →ₗ[K] J1Quot g := subquotMap φ hφ

@[simp] theorem j1QuotMap_mk {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : Module.End K M} {g : Module.End K N} (φ : M →ₗ[K] N) (hφ : ∀ x, φ (f x) = g (φ x)) (x : invSub f) :
    j1QuotMap φ hφ (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨φ x.1, by
      rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, ← hφ, ← map_sub]
      change φ ((f - 1) x.1) = 0; rw [LinearMap.mem_ker.mp x.2, map_zero]⟩ := rfl

/-- An equivariant linear equivalence induces a linear equivalence on `J1Quot`. -/
def j1QuotEquiv {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : Module.End K M} {g : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) :
    J1Quot f ≃ₗ[K] J1Quot g :=
  LinearEquiv.ofLinearMap (j1QuotMap e.toLinearMap he)
    (j1QuotMap e.symm.toLinearMap fun y ↦ e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply]))
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, j1QuotMap_mk]; exact congrArg _ (Subtype.ext (e.apply_symm_apply y.1)))
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, j1QuotMap_mk]; exact congrArg _ (Subtype.ext (e.symm_apply_apply x.1)))

/-- Injectivity of `j1QuotTensorMap` when both factors admit perfect invariant pairings. -/
theorem j1QuotTensorMap_injective {M₁ M₁' M₂ M₂' : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₁'] [Module K M₁'] [FiniteDimensional K M₁']
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    [AddCommGroup M₂'] [Module K M₂'] [FiniteDimensional K M₂']
    {f₁ : Module.End K M₁} {g₁ : Module.End K M₁'} {f₂ : Module.End K M₂} {g₂ : Module.End K M₂'}
    (hf₁ : Function.Surjective f₁) (hg₁ : Function.Surjective g₁)
    (hf₂ : Function.Surjective f₂) (hg₂ : Function.Surjective g₂)
    {B₁ : M₁ →ₗ[K] M₁' →ₗ[K] K} (hB₁ : B₁.IsPerfPair) (hinv₁ : ∀ x y, B₁ (f₁ x) (g₁ y) = B₁ x y)
    {B₂ : M₂ →ₗ[K] M₂' →ₗ[K] K} (hB₂ : B₂.IsPerfPair) (hinv₂ : ∀ x y, B₂ (f₂ x) (g₂ y) = B₂ x y) :
    Function.Injective (j1QuotTensorMap f₁ f₂) := by
  let P₁ := j1QuotPairing B₁ hinv₁; let P₂ := j1QuotPairing B₂ hinv₂
  have hP₁ := j1QuotPairing_isPerfPair_of_surjective hf₁ hg₁ hB₁ hinv₁
  have hP₂ := j1QuotPairing_isPerfPair_of_surjective hf₂ hg₂ hB₂ hinv₂
  let B12 : (M₁ ⊗[K] M₂) →ₗ[K] (M₁' ⊗[K] M₂') →ₗ[K] K :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun x₁ x₂ ↦ TensorProduct.lift (LinearMap.mk₂ K (fun y₁ y₂ ↦ B₁ x₁ y₁ * B₂ x₂ y₂)
        (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
        (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])))
      (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [map_add, add_mul])
      (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [map_smul, mul_assoc])
      (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [map_add, mul_add])
      (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [map_smul, mul_left_comm]))
  have hinv12 : ∀ z w, B12 (TensorProduct.map f₁ f₂ z) (TensorProduct.map g₁ g₂ w) = B12 z w := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => intro w; induction w using TensorProduct.inductionOn with
      | tmul _ _ => simp [B12, hinv₁, hinv₂] | add _ _ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
    | add _ _ h1 h2 => intro w; rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h1 w, h2 w]
  let P12 := j1QuotPairing B12 hinv12
  have hcompat : ∀ (z : J1Quot f₁ ⊗[K] J1Quot f₂) (w₁ : J1Quot g₁) (w₂ : J1Quot g₂),
      P12 (j1QuotTensorMap f₁ f₂ z) (j1QuotTensorMap g₁ g₂ (w₁ ⊗ₜ[K] w₂)) =
        TensorProduct.lift (LinearMap.mk₂ K (fun v₁ v₂ ↦ P₁ v₁ w₁ * P₂ v₂ w₂)
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, add_mul])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm])) z :=
    fun z w₁ w₂ ↦ Submodule.Quotient.induction_on _ w₁ fun _ ↦ Submodule.Quotient.induction_on _ w₂ fun _ ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul v₁ v₂ => refine Submodule.Quotient.induction_on _ v₁ fun _ ↦ Submodule.Quotient.induction_on _ v₂ fun _ ↦ ?_; simp [P12, P₁, P₂, B12]
      | add _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb]
  rw [injective_iff_map_eq_zero]; intro z hz
  exact tensor_eq_zero_of_pairing_eq_zero P₁ P₂
    (fun _ h ↦ hP₁.bijective_left.1 (by rw [map_zero]; exact LinearMap.ext h))
    (fun _ h ↦ hP₂.bijective_left.1 (by rw [map_zero]; exact LinearMap.ext h)) z
    fun w₁ w₂ ↦ by rw [← hcompat z w₁ w₂, hz, map_zero, LinearMap.zero_apply]

/-- Degree-`r` component of the canonical graded product map `Ā(L₁) ⊗ Ā(L₂) → Ā(L₁ ⊕ L₂)`. -/
noncomputable def j1ExtProdMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    (u₁ : Module.End K M₁) (u₂ : Module.End K M₂) (r : ℕ) :
    (∀ i : Fin (r + 1), j1ExtQuot u₁ i.1 ⊗[K] j1ExtQuot u₂ (r - i.1)) →ₗ[K]
      j1ExtQuot (LinearMap.prodMap u₁ u₂) r :=
  (j1QuotEquiv (extProdEquiv K M₁ M₂ r) (extProdEquiv_naturality u₁ u₂ r)).toLinearMap.comp
    ((subquotPiMap fun i : Fin (r + 1) ↦ TensorProduct.map (extMap i.1 u₁) (extMap (r - i.1) u₂)).comp
      (LinearMap.piMap fun i : Fin (r + 1) ↦ j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂)))

/-- Injectivity of the degree-`r` graded product map `⨁_{i=0}^r Ā^i(u₁) ⊗ Ā^(r - i)(u₂) → Ā^r(u₁ ⊕ u₂)`. -/
theorem j1ExtProdMap_injective {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    {u₁ : Module.End K M₁} {u₂ : Module.End K M₂} (hu₁ : IsUnipotent u₁) (hu₂ : IsUnipotent u₂) (r : ℕ) :
    Function.Injective (j1ExtProdMap u₁ u₂ r) := by
  refine (j1QuotEquiv (extProdEquiv K M₁ M₂ r) (extProdEquiv_naturality u₁ u₂ r)).injective.comp
    ((subquotPiMap_injective _).comp fun x y hxy ↦ funext fun i ↦ ?_)
  have hi : j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂) (x i) =
      j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂) (y i) := congrFun hxy i
  by_cases hle₁ : i.1 ≤ finrank K M₁
  · by_cases hle₂ : r - i.1 ≤ finrank K M₂
    · let B₁ := exteriorPower.wedgePairing (Module.finBasis K M₁).exteriorPowerTopEquiv (Nat.add_sub_of_le hle₁)
      let B₂ := exteriorPower.wedgePairing (Module.finBasis K M₂).exteriorPowerTopEquiv (Nat.add_sub_of_le hle₂)
      have hB₁ : B₁.IsPerfPair := inferInstance; have hB₂ : B₂.IsPerfPair := inferInstance
      exact j1QuotTensorMap_injective
        (surjective_of_isUnipotent (isUnipotent_extMap hu₁ i.1))
        (surjective_of_isUnipotent (isUnipotent_extMap hu₁ (finrank K M₁ - i.1)))
        (surjective_of_isUnipotent (isUnipotent_extMap hu₂ (r - i.1)))
        (surjective_of_isUnipotent (isUnipotent_extMap hu₂ (finrank K M₂ - (r - i.1))))
        hB₁ (wedgePairing_inv hu₁ (Nat.add_sub_of_le hle₁))
        hB₂ (wedgePairing_inv hu₂ (Nat.add_sub_of_le hle₂)) hi
    · haveI : Subsingleton (j1ExtQuot u₂ (r - i.1)) :=
        Module.finrank_zero_iff.mp (by rw [finrank_j1Quot_eq_n1, n1, blockCount_extMap_of_finrank_lt u₂ (by omega)])
      have hzero : ∀ z : j1ExtQuot u₁ i.1 ⊗[K] j1ExtQuot u₂ (r - i.1), z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul _ b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
        | add _ _ ha hb => rw [ha, hb, add_zero]
      exact (hzero (x i)).trans (hzero (y i)).symm
  · haveI : Subsingleton (j1ExtQuot u₁ i.1) :=
      Module.finrank_zero_iff.mp (by rw [finrank_j1Quot_eq_n1, n1, blockCount_extMap_of_finrank_lt u₁ (by omega)])
    have hzero : ∀ z : j1ExtQuot u₁ i.1 ⊗[K] j1ExtQuot u₂ (r - i.1), z = 0 := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a _ => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
      | add _ _ ha hb => rw [ha, hb, add_zero]
    exact (hzero (x i)).trans (hzero (y i)).symm

end

end OddPJordan
