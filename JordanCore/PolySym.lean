module

public import JordanCore.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Basic
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.Exterior
import JordanCore.Orbit
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Data.Sym.Basic
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.LinearAlgebra.SymmetricPower.Lift

set_option linter.style.header false

/-! # JordanCore.PolySym
Unified symmetric powers (`symMap`, `PolyDeg`, `symPowerEquivPolyDeg`), linear algebra actions
(`polyAct`, `polyDegAct`, `polyDegLinearEquiv`, `polyDegPermModel`), truncated polynomial and
Boolean algebras (`TruncPoly`, `BoolAlg`), coordinate-free truncated symmetric algebras
(`TruncAlg`, `TruncSym`, `truncSymCoordEquiv`, `truncSymProdEquiv`), and Koszul complexes
(`koszulDiff`, `KoszulSubTerm`, `koszulSub_exact`). -/

namespace JordanCore

open Module MvPolynomial
open scoped TensorProduct DirectSum

section PrivateHelpers

private lemma add_pow_prime_of_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : Type*} [CommRing A] [Algebra K A] (x y : A) : (x + y) ^ p = x ^ p + y ^ p := by
  by_cases h : Nontrivial A
  · have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p; exact add_pow_char x y p
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp h; exact Subsingleton.elim _ _

private lemma sum_pow_prime_of_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : Type*} [CommRing A] [Algebra K A] {ι : Type*} (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical; have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_pow_prime_of_charP (K := K) p, ih]

private lemma monomial_eq_prod_X {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι →₀ ℕ) :
    (∏ i : ι, (MvPolynomial.X i : MvPolynomial ι K) ^ m i) = MvPolynomial.monomial m 1 := by
  have haux : ∀ s : Finset ι, (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι K) ^ m i) = MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (m i)) 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t hit ih => rw [Finset.prod_insert hit, Finset.sum_insert hit, ih, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [haux Finset.univ]; congr 1; ext i; simp

private lemma aeval_lin_isHomogeneous {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → MvPolynomial κ K) (hφ : ∀ i, (φ i).IsHomogeneous 1) {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    (MvPolynomial.aeval φ f).IsHomogeneous n := by
  rw [f.as_sum, map_sum]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hdeg : Finsupp.weight 1 m = n := hf (MvPolynomial.mem_support_iff.mp hm)
  have hmon : MvPolynomial.monomial m (f.coeff m) = MvPolynomial.C (f.coeff m) * ∏ i : ι, MvPolynomial.X i ^ m i := by
    rw [monomial_eq_prod_X, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul, map_prod, show MvPolynomial.aeval φ (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) by simp [MvPolynomial.algebraMap_eq]]
  have hsum : ∑ i : ι, m i = n := by rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
  have hprod : (∏ i : ι, MvPolynomial.aeval φ (MvPolynomial.X i ^ m i)).IsHomogeneous n := by
    rw [← hsum]; refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ by rw [map_pow, MvPolynomial.aeval_X]; simpa [one_mul] using (hφ i).pow (m i)
  simpa using (MvPolynomial.isHomogeneous_C κ (f.coeff m)).mul hprod

private def finToFinsupp {ι : Type*} [Fintype ι] {d : ℕ} (α : ι → Fin d) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1

private lemma finToFinsupp_inj {ι : Type*} [Fintype ι] {d : ℕ} {α β : ι → Fin d} (h : finToFinsupp α = finToFinsupp β) : α = β :=
  funext fun i ↦ Fin.ext (by simpa [finToFinsupp] using congrArg (fun g : ι →₀ ℕ ↦ g i) h)

end PrivateHelpers

public section

/-! ### 1. Symmetric Powers and `PolyDeg` -/

section SymAndPolyDeg

/-- Endomorphism induced on the `r`-th symmetric power `Sym[K]^r M`. -/
@[expose] noncomputable def symMap {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M] (r : ℕ) (f : Module.End K M) : Module.End K (Sym[K]^r M) := SymmetricPower.map (ι := Fin r) f
theorem symMap_one {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M] (r : ℕ) : symMap r (1 : Module.End K M) = 1 := SymmetricPower.map_id
theorem symMap_mul {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M] (r : ℕ) (f g : Module.End K M) : symMap r (f * g) = symMap r f * symMap r g := SymmetricPower.map_comp g f
theorem symMap_pow {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M] (r : ℕ) (f : Module.End K M) (n : ℕ) : symMap r (f ^ n) = symMap r f ^ n := by
  induction n with | zero => simp [symMap_one] | succ n ih => rw [pow_succ, pow_succ, symMap_mul, ih]

/-- Homogeneous polynomials of degree `n` in variables `ι`, modeling `S^n(K^ι)`. -/
@[expose] abbrev PolyDeg (K : Type*) [Field K] (ι : Type*) (n : ℕ) : Type _ := MvPolynomial.homogeneousSubmodule ι K n

variable (K : Type*) [Field K]

/-- Coordinate equivalence `PolyDeg K ι n ≃ₗ[K] ({α : ι → Fin (n + 1) // ∑ i, (α i).1 = n} → K)`. -/
noncomputable def polyDegEquivFunOn (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    PolyDeg K ι n ≃ₗ[K] ({α : ι → Fin (n + 1) // ∑ i : ι, (α i).1 = n} → K) :=
  LinearEquiv.ofLinearMap
    { toFun := fun f α ↦ f.1.coeff (finToFinsupp α.1)
      map_add' := fun _ _ ↦ by ext α; simp [AddMonoidAlgebra.coeff_add]
      map_smul' := fun r f ↦ by ext α; exact MvPolynomial.coeff_smul _ r f.1 }
    { toFun := fun v ↦ ⟨∑ α : {α : ι → Fin (n + 1) // ∑ i : ι, (α i).1 = n}, MvPolynomial.monomial (finToFinsupp α.1) (v α),
        MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦ MvPolynomial.isHomogeneous_monomial (R := K) _ (by
          rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]; simpa [finToFinsupp] using α.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ Subtype.ext <| by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, SetLike.val_smul, Finset.smul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul] }
    (LinearMap.ext fun v ↦ funext fun β ↦ by
      change (∑ α, MvPolynomial.monomial (finToFinsupp α.1) (v α)).coeff (finToFinsupp β.1) = v β
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β (fun α _ hne ↦ by rw [MvPolynomial.coeff_monomial, if_neg fun h ↦ hne (Subtype.ext (finToFinsupp_inj h))]) (fun h ↦ absurd (Finset.mem_univ β) h)]; simp)
    (LinearMap.ext fun f ↦ Subtype.ext <| MvPolynomial.ext _ _ fun m ↦ by
      change (∑ α, MvPolynomial.monomial (finToFinsupp α.1) (f.1.coeff (finToFinsupp α.1))).coeff m = f.1.coeff m
      rw [MvPolynomial.coeff_sum]; by_cases hsum : ∑ i : ι, m i = n
      · let β : {α : ι → Fin (n + 1) // ∑ i : ι, (α i).1 = n} := ⟨fun i ↦ ⟨m i, by have := Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega⟩, hsum⟩
        have hβ : finToFinsupp β.1 = m := by ext i; rfl
        rw [Finset.sum_eq_single β (fun α _ hne ↦ by rw [MvPolynomial.coeff_monomial, if_neg fun h ↦ hne (Subtype.ext (finToFinsupp_inj (h.trans hβ.symm)))]) (fun h ↦ absurd (Finset.mem_univ β) h), hβ, MvPolynomial.coeff_monomial]; simp
      · have hf0 : f.1.coeff m = 0 := by by_contra hne; have hwt := f.2 hne; exact hsum (by rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp)
        rw [hf0]; exact Finset.sum_eq_zero fun α _ ↦ by rw [MvPolynomial.coeff_monomial]; split_ifs with h <;> [exact absurd (by rw [← h]; simpa [finToFinsupp] using α.2) hsum; rfl])

noncomputable def polyDegEquivFun (d n : ℕ) : PolyDeg K (Fin d) n ≃ₗ[K] ({α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n} → K) := polyDegEquivFunOn K (Fin d) n
noncomputable def polyDegBasis (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Basis {α : ι → Fin (n + 1) // ∑ i : ι, (α i).1 = n} K (PolyDeg K ι n) := (Pi.basisFun K _).map (polyDegEquivFunOn K ι n).symm
theorem polyDegBasis_val (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (α : {α : ι → Fin (n + 1) // ∑ i : ι, (α i).1 = n}) :
    (polyDegBasis K ι n α).1 = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) 1 := by
  change ∑ β, MvPolynomial.monomial (finToFinsupp β.1) (Pi.single α (1 : K) β) = _
  rw [Finset.sum_eq_single α (fun β _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun h ↦ absurd (Finset.mem_univ α) h)]; simp [finToFinsupp]

noncomputable def linForm (ι : Type*) [Fintype ι] : (ι → K) →ₗ[K] PolyDeg K ι 1 where
  toFun v := ⟨∑ i : ι, v i • MvPolynomial.X i, MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by rw [← MvPolynomial.C_mul']; simpa using (MvPolynomial.isHomogeneous_C ι (v i)).mul (MvPolynomial.isHomogeneous_X K i)⟩
  map_add' _ _ := Subtype.ext <| by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
  map_smul' r v := Subtype.ext <| by change (∑ i : ι, (r * v i) • (MvPolynomial.X i : MvPolynomial ι K)) = r • ∑ i : ι, v i • MvPolynomial.X i; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]

noncomputable def polyDegMul (ι : Type*) (m n : ℕ) : PolyDeg K ι m →ₗ[K] PolyDeg K ι n →ₗ[K] PolyDeg K ι (m + n) :=
  LinearMap.mk₂ K (fun f g ↦ ⟨f.1 * g.1, f.2.mul g.2⟩) (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

section PolyHomAPI
variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ]

noncomputable def polyHom (f : (ι → K) →ₗ[K] (κ → K)) : MvPolynomial ι K →ₐ[K] MvPolynomial κ K :=
  MvPolynomial.aeval fun i : ι ↦ ∑ j : κ, f (Pi.single i 1) j • MvPolynomial.X j
theorem polyHom_linForm (f : (ι → K) →ₗ[K] (κ → K)) (v : ι → K) : polyHom K f (linForm K ι v).1 = (linForm K κ (f v)).1 := by
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
  change polyHom K f (∑ i : ι, v i • MvPolynomial.X i) = ∑ j : κ, f v j • MvPolynomial.X j
  rw [map_sum]; simp_rw [map_smul, polyHom, MvPolynomial.aeval_X, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_smul]; congr 1
  have hfv := congrArg f hv; rw [hfv, map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
theorem polyHom_comp (g : (κ → K) →ₗ[K] (τ → K)) (f : (ι → K) →ₗ[K] (κ → K)) : polyHom K (g.comp f) = (polyHom K g).comp (polyHom K f) :=
  MvPolynomial.algHom_ext fun i ↦ by simpa [polyHom, linForm] using (polyHom_linForm K g (f (Pi.single i 1))).symm
theorem polyHom_id : polyHom K (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) = AlgHom.id K (MvPolynomial ι K) :=
  MvPolynomial.algHom_ext fun i ↦ by simp only [polyHom, MvPolynomial.aeval_X, LinearMap.id_apply, AlgHom.id_apply]; rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
theorem polyHom_isHomogeneous (f : (ι → K) →ₗ[K] (κ → K)) {n : ℕ} {g : MvPolynomial ι K} (hg : g.IsHomogeneous n) : (polyHom K f g).IsHomogeneous n :=
  aeval_lin_isHomogeneous _ (fun i ↦ (linForm K κ (f (Pi.single i 1))).2) hg

noncomputable def mvPolyAlgEquivOfLinearEquiv (e : (ι → K) ≃ₗ[K] (κ → K)) : MvPolynomial ι K ≃ₐ[K] MvPolynomial κ K :=
  AlgEquiv.ofAlgHom (polyHom K e.toLinearMap) (polyHom K e.symm.toLinearMap)
    (by rw [← polyHom_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, polyHom_id])
    (by rw [← polyHom_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, polyHom_id])
noncomputable def polyDegHom (f : (ι → K) →ₗ[K] (κ → K)) (n : ℕ) : PolyDeg K ι n →ₗ[K] PolyDeg K κ n :=
  ((polyHom K f).toLinearMap.comp (PolyDeg K ι n).subtype).codRestrict (PolyDeg K κ n) fun g ↦ polyHom_isHomogeneous K f g.2
noncomputable def polyDegLinearEquiv (e : (ι → K) ≃ₗ[K] (κ → K)) (n : ℕ) : PolyDeg K ι n ≃ₗ[K] PolyDeg K κ n :=
  LinearEquiv.ofLinearMap (polyDegHom K e.toLinearMap n) (polyDegHom K e.symm.toLinearMap n)
    (LinearMap.ext fun g ↦ Subtype.ext <| by change ((polyHom K e.toLinearMap).comp (polyHom K e.symm.toLinearMap)) g.1 = g.1; rw [← polyHom_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, polyHom_id]; rfl)
    (LinearMap.ext fun f ↦ Subtype.ext <| by change ((polyHom K e.symm.toLinearMap).comp (polyHom K e.toLinearMap)) f.1 = f.1; rw [← polyHom_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, polyHom_id]; rfl)

noncomputable def polyAct (u : Module.End K (ι → K)) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := polyHom K u
theorem polyAct_mul (v w : Module.End K (ι → K)) (g : MvPolynomial ι K) : polyAct K (v * w) g = polyAct K v (polyAct K w g) := AlgHom.congr_fun (polyHom_comp K v w) g
theorem polyAct_one (g : MvPolynomial ι K) : polyAct K (1 : Module.End K (ι → K)) g = g := AlgHom.congr_fun (polyHom_id K) g
theorem polyAct_linForm (u : Module.End K (ι → K)) (v : ι → K) : polyAct K u (linForm K ι v).1 = (linForm K ι (u v)).1 := polyHom_linForm K u v
noncomputable def polyDegAct (u : Module.End K (ι → K)) (n : ℕ) : Module.End K (PolyDeg K ι n) := polyDegHom K u n
theorem polyDegAct_one (n : ℕ) : polyDegAct K (1 : Module.End K (ι → K)) n = 1 := LinearMap.ext fun f ↦ Subtype.ext (polyAct_one K f.1)
theorem polyDegAct_mul (v w : Module.End K (ι → K)) (n : ℕ) : polyDegAct K (v * w) n = polyDegAct K v n * polyDegAct K w n := LinearMap.ext fun f ↦ Subtype.ext (polyAct_mul K v w f.1)
theorem polyDegAct_pow (u : Module.End K (ι → K)) (n k : ℕ) : polyDegAct K (u ^ k) n = polyDegAct K u n ^ k := by
  induction k with | zero => simp [polyDegAct_one] | succ k ih => rw [pow_succ, pow_succ, polyDegAct_mul, ih]

theorem polyDegLinearEquiv_map {u : Module.End K (ι → K)} {v : Module.End K (κ → K)} (e : (ι → K) ≃ₗ[K] (κ → K))
    (he : ∀ x, e (u x) = v (e x)) (n : ℕ) (f : PolyDeg K ι n) :
    polyDegLinearEquiv K e n (polyDegAct K u n f) = polyDegAct K v n (polyDegLinearEquiv K e n f) := Subtype.ext <| by
  change ((polyHom K e.toLinearMap).comp (polyHom K u)) f.1 = ((polyHom K v).comp (polyHom K e.toLinearMap)) f.1
  rw [← polyHom_comp, ← polyHom_comp, show e.toLinearMap.comp u = v.comp e.toLinearMap from LinearMap.ext he]

noncomputable def polyDegPermModel (e : (ι → K) ≃ₗ[K] (κ → K)) (k : ℕ) :
    PolyDeg K ι k ≃ₗ[K] ({α : κ → Fin (k + 1) // ∑ x : κ, (α x).1 = k} → K) := (polyDegLinearEquiv K e k).trans (polyDegEquivFunOn K κ k)
theorem polyDegPermModel_map {u : Module.End K (ι → K)} (e : (ι → K) ≃ₗ[K] (κ → K)) (σ : Equiv.Perm κ)
    (he : ∀ v x, e (u v) x = e v (σ.symm x)) (k : ℕ) (f : PolyDeg K ι k) (α : {α : κ → Fin (k + 1) // ∑ x : κ, (α x).1 = k}) :
    polyDegPermModel K e k (polyDegAct K u k f) α =
      polyDegPermModel K e k f ⟨fun x ↦ α.1 (σ x), (Fintype.sum_equiv σ _ (fun x ↦ (α.1 x).1) fun _ ↦ rfl).trans α.2⟩ := by
  have he' : ∀ v, e (u v) = permOp K σ (e v) := fun v ↦ funext fun x ↦ he v x
  rw [polyDegPermModel, LinearEquiv.trans_apply, polyDegLinearEquiv_map K e he' k f]
  have hren : polyAct K (permOp K σ) = MvPolynomial.rename σ := MvPolynomial.algHom_ext fun x ↦ by
    simp only [polyAct, polyHom, MvPolynomial.aeval_X, MvPolynomial.rename_X, permOp_single]
    rw [Finset.sum_eq_single (σ x) (fun y _ hy ↦ by simp [Pi.single_eq_of_ne hy]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  change (polyAct K (permOp K σ) (polyDegLinearEquiv K e k f).1).coeff (finToFinsupp α.1) = _
  rw [hren, show finToFinsupp α.1 = Finsupp.mapDomain σ (finToFinsupp fun x : κ ↦ α.1 (σ x)) by
    ext x; rw [Finsupp.mapDomain_equiv_apply]; simp [finToFinsupp], MvPolynomial.coeff_rename_mapDomain σ σ.injective]; rfl

end PolyHomAPI

/-- The Frobenius submodule `V^(1) ⊂ PolyDeg K ι p` spanned by `{X_j ^ p : j : ι}`. -/
noncomputable def purePSubmodule (ι : Type*) (p : ℕ) : Submodule K (PolyDeg K ι p) :=
  Submodule.span K (Set.range fun j : ι ↦ (⟨MvPolynomial.X j ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (by simpa using (MvPolynomial.isHomogeneous_X K j).pow p)⟩ : PolyDeg K ι p))

/-- Canonical equivariant isomorphism `Sym[K]^k (ι → K) ≃ₗ[K] PolyDeg K ι k`. -/
noncomputable def symPowerEquivPolyDeg (K : Type) [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Sym[K]^k (ι → K) ≃ₗ[K] PolyDeg K ι k := by
  have hupd : ∀ (v : Fin k → ι → K) (t : Fin k) (a : ι → K), (fun s ↦ (linForm K ι (Function.update v t a s)).1) = Function.update (fun s ↦ (linForm K ι (v s)).1) t (linForm K ι a).1 :=
    fun v t a ↦ funext fun s ↦ by by_cases h : s = t <;> simp [h]
  let F : MultilinearMap K (fun _ : Fin k ↦ (ι → K)) (PolyDeg K ι k) :=
    { toFun := fun v ↦ ⟨∏ t : Fin k, (linForm K ι (v t)).1, by simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun t ↦ (linForm K ι (v t)).1) (fun _ ↦ 1) (fun t _ ↦ (linForm K ι (v t)).2)⟩
      map_update_add' := fun v t x y ↦ Subtype.ext <| by change ∏ s, (linForm K ι (Function.update v t (x + y) s)).1 = _; simp_rw [hupd, Finset.prod_update_of_mem (Finset.mem_univ t)]; rw [map_add, Submodule.coe_add, add_mul]
      map_update_smul' := fun v t c x ↦ Subtype.ext <| by change ∏ s, (linForm K ι (Function.update v t (c • x) s)).1 = c • _; simp_rw [hupd, Finset.prod_update_of_mem (Finset.mem_univ t)]; rw [map_smul, SetLike.val_smul, smul_mul_assoc] }
  let fwd : Sym[K]^k (ι → K) →ₗ[K] PolyDeg K ι k := SymmetricPower.lift F fun e ↦ MultilinearMap.ext fun v ↦ Subtype.ext <| Fintype.prod_equiv e _ (fun t ↦ (linForm K ι (v t)).1) fun _ ↦ rfl
  let symToMon (s : Sym ι k) : {α : ι → Fin (k + 1) // ∑ i : ι, (α i).1 = k} :=
    ⟨fun i ↦ ⟨Multiset.count i (s : Multiset ι), Nat.lt_succ_of_le (by rw [← s.2]; exact Multiset.count_le_card i s.1)⟩, by simp only [← s.2]; exact Multiset.sum_count_eq_card fun _ _ ↦ Finset.mem_univ _⟩
  let monToSym (α : {α : ι → Fin (k + 1) // ∑ i : ι, (α i).1 = k}) : Sym ι k := ⟨∑ i : ι, Multiset.replicate (α.1 i).1 i, by simp [Multiset.card_sum, α.2]⟩
  have hcnt : ∀ (f : ι → ℕ) (i : ι), Multiset.count i (∑ j : ι, Multiset.replicate (f j) j) = f i := fun f i ↦ by
    rw [Multiset.count_sum', Finset.sum_eq_single i (fun j _ hji ↦ by simp [Multiset.count_replicate, hji.symm]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [Multiset.count_replicate]
  have hfwd_basis : ∀ s : Sym ι k, fwd ((Pi.basisFun K ι).symmetricPower k s) = polyDegBasis K ι k (symToMon s) := fun s ↦ by
    obtain ⟨f, rfl⟩ := TauCeti.Sym.ofFn_surjective s; rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn, SymmetricPower.lift_tprod]; apply Subtype.ext
    rw [polyDegBasis_val]; change ∏ t : Fin k, (linForm K ι (Pi.single (f t) (1 : K))).1 = _
    have hX : ∀ t : Fin k, (linForm K ι (Pi.single (f t) (1 : K))).1 = MvPolynomial.X (f t) := fun t ↦ by
      change ∑ i : ι, Pi.single (f t) (1 : K) i • MvPolynomial.X i = _
      rw [Finset.sum_eq_single (f t) (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hprod : ∀ S : Finset (Fin k), (∏ t ∈ S, (MvPolynomial.X (f t) : MvPolynomial ι K)) = MvPolynomial.monomial (∑ t ∈ S, Finsupp.single (f t) 1) 1 := fun S ↦ by
      induction S using Finset.induction_on with | empty => simp | insert t T ht ih => rw [Finset.prod_insert ht, Finset.sum_insert ht, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    simp_rw [hX]; rw [hprod Finset.univ]; congr 1; ext i
    simp only [Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_boole, Nat.cast_id, Finsupp.equivFunOnFinite_symm_apply_apply]; exact (TauCeti.Sym.count_coe_ofFn f i).symm
  let bwd : PolyDeg K ι k →ₗ[K] Sym[K]^k (ι → K) := (polyDegBasis K ι k).constr K fun α ↦ (Pi.basisFun K ι).symmetricPower k (monToSym α)
  exact LinearEquiv.ofLinearMap fwd bwd
    ((polyDegBasis K ι k).ext fun α ↦ by simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, Basis.constr_basis, hfwd_basis]; congr 1; exact Subtype.ext <| funext fun i ↦ Fin.ext (hcnt _ i))
    (((Pi.basisFun K ι).symmetricPower k).ext fun s ↦ by simp only [LinearMap.comp_apply, LinearMap.id_apply, hfwd_basis, bwd, Basis.constr_basis]; congr 1; exact Subtype.ext <| Multiset.ext.mpr fun i ↦ hcnt _ i)

theorem symPowerEquivPolyDeg_map (K : Type) [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (u : Module.End K (ι → K)) (k : ℕ) (z : Sym[K]^k (ι → K)) :
    symPowerEquivPolyDeg K k (symMap k u z) = polyDegAct K u k (symPowerEquivPolyDeg K k z) := by
  change ((symPowerEquivPolyDeg K k).toLinearMap.comp (symMap k u)) z = ((polyDegAct K u k).comp (symPowerEquivPolyDeg K k).toLinearMap) z
  congr 1; refine SymmetricPower.ext fun v ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, symMap, SymmetricPower.map_tprod, symPowerEquivPolyDeg, LinearEquiv.coe_ofLinearMap, SymmetricPower.lift_tprod]
  change ∏ t : Fin k, (linForm K ι (u (v t))).1 = polyAct K u (∏ t : Fin k, (linForm K ι (v t)).1)
  rw [map_prod]; exact Finset.prod_congr rfl fun t _ ↦ (polyAct_linForm K u (v t)).symm
end SymAndPolyDeg

/-! ### 2. Unified Truncated Polynomial Algebra `TruncPoly` and `BoolAlg` -/
section TruncPolySec
variable (K : Type*) [Field K]

noncomputable def truncIdeal (ι : Type*) (d : ℕ) : Ideal (MvPolynomial ι K) := Ideal.span (Set.range fun i : ι ↦ (MvPolynomial.X i : MvPolynomial ι K) ^ d)
@[expose] abbrev TruncPoly (ι : Type*) (d : ℕ) : Type _ := MvPolynomial ι K ⧸ truncIdeal K ι d
noncomputable def truncMk (ι : Type*) (d : ℕ) : MvPolynomial ι K →ₐ[K] TruncPoly K ι d := Ideal.Quotient.mkₐ K (truncIdeal K ι d)

private lemma mem_truncIdeal_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {g : MvPolynomial ι K} :
    g ∈ truncIdeal K ι d ↔ ∀ m : ι →₀ ℕ, (∀ i, m i < d) → g.coeff m = 0 := by
  let I' : Ideal (MvPolynomial ι K) :=
    { carrier := {f | ∀ m : ι →₀ ℕ, (∀ i, m i < d) → f.coeff m = 0}, zero_mem' := fun m _ ↦ by simp
      add_mem' := fun {x y} hx hy m hm ↦ by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx m hm, hy m hm, add_zero]
      smul_mem' := fun _ {x} hx m hm ↦ by rw [smul_eq_mul, MvPolynomial.coeff_mul]; exact Finset.sum_eq_zero fun uv huv ↦ by rw [hx uv.2 fun i ↦ lt_of_le_of_lt (by rw [← Finset.mem_antidiagonal.mp huv, Finsupp.add_apply]; omega) (hm i), mul_zero] }
  have hle : truncIdeal K ι d ≤ I' := Ideal.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩ m hm; dsimp only; rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h <;> [exact absurd (by rw [← h, Finsupp.single_eq_same]) (hm i).ne; rfl]
  have hge : I' ≤ truncIdeal K ι d := fun f hf ↦ by
    rw [f.as_sum]; refine Ideal.sum_mem _ fun m _ ↦ ?_; by_cases hlt : ∀ i, m i < d
    · rw [hf m hlt, MvPolynomial.monomial_zero]; exact Ideal.zero_mem _
    · push Not at hlt; obtain ⟨i, hi⟩ := hlt
      have hsplit : m = (m - Finsupp.single i d) + Finsupp.single i d := by ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; by_cases hj : i = j <;> [(subst hj; simp; omega); simp [hj]]
      rw [show MvPolynomial.monomial m (f.coeff m) = MvPolynomial.monomial (m - Finsupp.single i d) (f.coeff m) * (MvPolynomial.X i : MvPolynomial ι K) ^ d by rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [le_antisymm hle hge]; rfl

/-- Explicit `K`-linear equivalence `TruncPoly K ι d ≃ₗ[K] ((ι → Fin d) → K)`. -/
noncomputable def truncPolyEquivFun (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) : TruncPoly K ι d ≃ₗ[K] ((ι → Fin d) → K) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ ((truncIdeal K ι d).restrictScalars K)
      { toFun := fun f α ↦ f.coeff (finToFinsupp α), map_add' := fun _ _ ↦ by ext α; simp [AddMonoidAlgebra.coeff_add], map_smul' := fun c f ↦ by ext α; exact MvPolynomial.coeff_smul _ c f }
      (fun f hf ↦ by rw [LinearMap.mem_ker]; ext α; exact (mem_truncIdeal_iff K).mp hf _ fun i ↦ (α i).2))
    { toFun := fun v ↦ truncMk K ι d (∑ α : ι → Fin d, MvPolynomial.monomial (finToFinsupp α) (v α))
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp only [RingHom.id_apply]; rw [← map_smul, Finset.smul_sum]; congr 1; exact Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul, Pi.smul_apply, smul_eq_mul] }
    (LinearMap.ext fun v ↦ funext fun β ↦ by
      simp only [LinearMap.id_apply, truncMk, Ideal.Quotient.mkₐ_eq_mk]
      change (∑ α : ι → Fin d, MvPolynomial.monomial (finToFinsupp α) (v α)).coeff (finToFinsupp β) = v β
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β (fun α _ hne ↦ by rw [MvPolynomial.coeff_monomial, if_neg fun h ↦ hne (finToFinsupp_inj h)]) (fun h ↦ absurd (Finset.mem_univ β) h)]; simp)
    (LinearMap.ext fun z ↦ by
      rcases Ideal.Quotient.mk_surjective z with ⟨f, rfl⟩; simp only [LinearMap.comp_apply, LinearMap.id_apply, truncMk, Ideal.Quotient.mkₐ_eq_mk]
      change Ideal.Quotient.mk (truncIdeal K ι d) (∑ α : ι → Fin d, MvPolynomial.monomial (finToFinsupp α) (f.coeff (finToFinsupp α))) = Ideal.Quotient.mk (truncIdeal K ι d) f
      rw [Ideal.Quotient.eq, mem_truncIdeal_iff]; intro m hm; rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
      let β : ι → Fin d := fun i ↦ ⟨m i, hm i⟩; have hβ : finToFinsupp β = m := by ext i; rfl
      rw [Finset.sum_eq_single β (fun α _ hne ↦ by rw [MvPolynomial.coeff_monomial, if_neg fun h ↦ hne (finToFinsupp_inj (h.trans hβ.symm))]) (fun h ↦ absurd (Finset.mem_univ β) h), hβ, MvPolynomial.coeff_monomial]; simp)

/-- Boolean quotient algebra `K[x_0, …, x_{n-1}] / (x_i ^ 2)`. -/
@[expose] abbrev BoolAlg (n : ℕ) : Type _ := TruncPoly K (Fin n) 2

instance finiteDimensional_truncPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) :
    FiniteDimensional K (TruncPoly K ι d) := Module.Finite.equiv (truncPolyEquivFun K ι d).symm

theorem truncMk_X_pow (ι : Type*) (d : ℕ) (i : ι) : truncMk K ι d (MvPolynomial.X i) ^ d = 0 := by
  rw [← map_pow]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i, rfl⟩)

theorem truncMk_surjective (ι : Type*) (d : ℕ) : Function.Surjective (truncMk K ι d) := Ideal.Quotient.mk_surjective

noncomputable def truncPolyLift {ι A : Type*} [CommSemiring A] [Algebra K A] (d : ℕ) (f : ι → A)
    (hf : ∀ i, f i ^ d = 0) : TruncPoly K ι d →ₐ[K] A :=
  Ideal.Quotient.liftₐ (truncIdeal K ι d) (MvPolynomial.aeval f) fun a ha ↦
    (RingHom.mem_ker (f := (MvPolynomial.aeval f).toRingHom)).mp <|
      (Ideal.span_le.mpr <| by rintro _ ⟨i, rfl⟩; simp [RingHom.mem_ker, hf i]) ha

@[simp] theorem truncPolyLift_truncMk_X {ι A : Type*} [CommSemiring A] [Algebra K A] (d : ℕ)
    (f : ι → A) (hf : ∀ i, f i ^ d = 0) (i : ι) :
    truncPolyLift K d f hf (truncMk K ι d (MvPolynomial.X i)) = f i := MvPolynomial.aeval_X f i

theorem truncPoly_algHom_ext {ι A : Type*} [CommSemiring A] [Algebra K A] {d : ℕ}
    {F G : TruncPoly K ι d →ₐ[K] A}
    (h : ∀ i, F (truncMk K ι d (MvPolynomial.X i)) = G (truncMk K ι d (MvPolynomial.X i))) : F = G :=
  Ideal.Quotient.algHom_ext K <| MvPolynomial.algHom_ext h

theorem truncPolyEquivFun_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (v : (ι → Fin d) → K) :
    (truncPolyEquivFun K ι d).symm v = ∑ α : ι → Fin d, v α • ∏ i : ι, truncMk K ι d (MvPolynomial.X i) ^ (α i).1 := by
  change truncMk K ι d (∑ α : ι → Fin d, MvPolynomial.monomial (finToFinsupp α) (v α)) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [show MvPolynomial.monomial (finToFinsupp α) (v α) = v α • MvPolynomial.monomial (finToFinsupp α) 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, ← monomial_eq_prod_X, map_prod]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, finToFinsupp, Finsupp.equivFunOnFinite_symm_apply_apply]

theorem truncPolyEquivFun_prod_X {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (α β : ι → Fin d) :
    truncPolyEquivFun K ι d (∏ i : ι, truncMk K ι d (MvPolynomial.X i) ^ (α i).1) β = if β = α then 1 else 0 := by
  have h1 : (∏ i : ι, truncMk K ι d (MvPolynomial.X i) ^ (α i).1) = truncMk K ι d (MvPolynomial.monomial (finToFinsupp α) 1) := by
    rw [← monomial_eq_prod_X, map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, finToFinsupp, Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [h1]; change (MvPolynomial.monomial (finToFinsupp α) (1 : K)).coeff (finToFinsupp β) = _
  rw [MvPolynomial.coeff_monomial]; by_cases h : β = α
  · subst h; simp
  · simp [h, show finToFinsupp α ≠ finToFinsupp β from fun h' ↦ h (finToFinsupp_inj h').symm]
end TruncPolySec

/-! ### 3. Coordinate-Free Truncated Symmetric Algebra `TruncAlg` and `TruncSym` -/
section TruncSymSec
variable (K : Type*) [Field K] (p : ℕ) (M : Type*) [AddCommGroup M] [Module K M]

noncomputable def truncAlgIdeal : Ideal (SymmetricAlgebra K M) := Ideal.span (Set.range fun v : M ↦ SymmetricAlgebra.ι K M v ^ p)
/-- The truncated symmetric algebra `T(M) = S(M) / (v^p : v ∈ M)`. -/
@[expose] structure TruncAlg : Type _ where val : SymmetricAlgebra K M ⧸ truncAlgIdeal K p M

namespace TruncAlg
@[ext] theorem ext {K : Type*} [Field K] {p : ℕ} {M : Type*} [AddCommGroup M] [Module K M] {x y : TruncAlg K p M} (h : x.val = y.val) : x = y := by cases x; cases y; congr

noncomputable instance : CommRing (TruncAlg K p M) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul z x := ⟨z • x.val⟩; one := ⟨1⟩; mul x y := ⟨x.val * y.val⟩
  npow n x := ⟨x.val ^ n⟩; natCast n := ⟨n⟩; intCast z := ⟨z⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ _ _ := ext (succ_nsmul _ _); zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val); zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); add_comm _ _ := ext (add_comm _ _)
  left_distrib _ _ _ := ext (left_distrib _ _ _); right_distrib _ _ _ := ext (right_distrib _ _ _); zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _); mul_assoc _ _ _ := ext (mul_assoc _ _ _); one_mul _ := ext (one_mul _); mul_one _ := ext (mul_one _)
  npow_zero _ := ext (pow_zero _); npow_succ _ _ := ext (pow_succ _ _); natCast_zero := ext Nat.cast_zero
  natCast_succ _ := ext (Nat.cast_succ _); intCast_ofNat _ := ext (Int.cast_natCast _); intCast_negSucc _ := ext (Int.cast_negSucc _); mul_comm _ _ := ext (mul_comm _ _)

noncomputable instance : Algebra K (TruncAlg K p M) where
  smul r x := ⟨r • x.val⟩
  algebraMap := { toFun := fun r ↦ ⟨algebraMap K _ r⟩, map_one' := ext (map_one _), map_mul' := fun _ _ ↦ ext (map_mul _ _ _), map_zero' := ext (map_zero _), map_add' := fun _ _ ↦ ext (map_add _ _ _) }
  commutes' r x := ext (Algebra.commutes r x.val); smul_def' r x := ext (Algebra.smul_def r x.val)

noncomputable def mkₐ : SymmetricAlgebra K M →ₐ[K] TruncAlg K p M where
  toFun x := ⟨Ideal.Quotient.mkₐ K (truncAlgIdeal K p M) x⟩; map_one' := ext (map_one _); map_mul' _ _ := ext (map_mul _ _ _)
  map_zero' := ext (map_zero _); map_add' _ _ := ext (map_add _ _ _); commutes' r := ext (AlgHom.commutes (Ideal.Quotient.mkₐ K (truncAlgIdeal K p M)) r)
noncomputable def ι : M →ₗ[K] TruncAlg K p M := (mkₐ K p M).toLinearMap.comp (SymmetricAlgebra.ι K M)
@[simp] theorem ι_pow_p (v : M) : ι K p M v ^ p = 0 := by
  apply ext; change Ideal.Quotient.mk (truncAlgIdeal K p M) (SymmetricAlgebra.ι K M v) ^ p = 0; rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span ⟨v, rfl⟩

@[elab_as_elim] theorem induction {K : Type*} [Field K] {p : ℕ} {M : Type*} [AddCommGroup M] [Module K M] {motive : TruncAlg K p M → Prop}
    (algebraMap : ∀ r, motive (algebraMap K (TruncAlg K p M) r)) (ι : ∀ x, motive (ι K p M x))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) (add : ∀ a b, motive a → motive b → motive (a + b)) (z : TruncAlg K p M) : motive z := by
  obtain ⟨z⟩ := z; rcases Ideal.Quotient.mk_surjective z with ⟨y, rfl⟩
  induction y using SymmetricAlgebra.induction with
  | algebraMap r => exact (AlgHom.commutes (mkₐ K p M) r).symm ▸ algebraMap r
  | ι x => exact ι x
  | mul a b ha hb => exact (map_mul (mkₐ K p M) a b).symm ▸ mul _ _ ha hb
  | add a b ha hb => exact (map_add (mkₐ K p M) a b).symm ▸ add _ _ ha hb

variable {K p M}
noncomputable def lift {A : Type*} [CommSemiring A] [Algebra K A] (f : M →ₗ[K] A) (hf : ∀ v : M, f v ^ p = 0) : TruncAlg K p M →ₐ[K] A :=
  let g := Ideal.Quotient.liftₐ (truncAlgIdeal K p M) (SymmetricAlgebra.lift f) fun a ha ↦ RingHom.mem_ker.mp <|
    (Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_pow, SymmetricAlgebra.lift_ι_apply, hf v])) ha
  { toFun := fun z ↦ g z.val, map_one' := map_one g, map_mul' := fun x y ↦ map_mul g x.val y.val, map_zero' := map_zero g, map_add' := fun x y ↦ map_add g x.val y.val, commutes' := fun r ↦ AlgHom.commutes g r }
@[simp] theorem lift_ι {A : Type*} [CommSemiring A] [Algebra K A] (f : M →ₗ[K] A) (hf : ∀ v, f v ^ p = 0) (v : M) : lift f hf (ι K p M v) = f v := SymmetricAlgebra.lift_ι_apply f v
theorem algHom_ext {A : Type*} [CommSemiring A] [Algebra K A] {F G : TruncAlg K p M →ₐ[K] A} (h : ∀ v : M, F (ι K p M v) = G (ι K p M v)) : F = G := by
  ext z; induction z using TruncAlg.induction with | algebraMap r => simp | ι v => exact h v | mul _ _ ha hb => simp [ha, hb] | add _ _ ha hb => simp [ha, hb]
noncomputable def map {N : Type*} [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) : TruncAlg K p M →ₐ[K] TruncAlg K p N := lift ((ι K p N).comp f) fun v ↦ ι_pow_p K p N (f v)
@[simp] theorem map_ι {N : Type*} [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (v : M) : map (p := p) f (ι K p M v) = ι K p N (f v) := lift_ι _ _ v
@[simp] theorem map_id : map (p := p) (LinearMap.id : M →ₗ[K] M) = AlgHom.id K (TruncAlg K p M) := algHom_ext fun _ ↦ by simp
theorem map_comp {N Q : Type*} [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q] (g : N →ₗ[K] Q) (f : M →ₗ[K] N) :
    map (p := p) (g.comp f) = (map (p := p) g).comp (map (p := p) f) := algHom_ext fun _ ↦ by simp

noncomputable def prodEquiv (p : ℕ) [Fact p.Prime] [CharP K p] (M N : Type*) [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] :
    TruncAlg K p (M × N) ≃ₐ[K] (TruncAlg K p M ⊗[K] TruncAlg K p N) :=
  let toF : (M × N) →ₗ[K] (TruncAlg K p M ⊗[K] TruncAlg K p N) :=
    (Algebra.TensorProduct.includeLeft.toLinearMap.comp ((ι K p M).comp (LinearMap.fst K M N))) + (Algebra.TensorProduct.includeRight.toLinearMap.comp ((ι K p N).comp (LinearMap.snd K M N)))
  have htoF : ∀ xy : M × N, toF xy ^ p = 0 := fun ⟨m, n⟩ ↦ by
    change (ι K p M m ⊗ₜ[K] (1 : TruncAlg K p N) + (1 : TruncAlg K p M) ⊗ₜ[K] ι K p N n) ^ p = 0
    rw [add_pow_prime_of_charP (K := K) p, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, ι_pow_p, ι_pow_p, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  AlgEquiv.ofAlgHom (lift toF htoF) (Algebra.TensorProduct.lift (map (p := p) (LinearMap.inl K M N)) (map (p := p) (LinearMap.inr K M N)) fun _ _ ↦ Commute.all _ _)
    (Algebra.TensorProduct.ext (algHom_ext fun m ↦ by simp [toF]) (algHom_ext fun n ↦ by simp [toF]))
    (algHom_ext fun ⟨m, n⟩ ↦ by simp only [AlgHom.comp_apply, AlgHom.id_apply, lift_ι, toF, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_add, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul, map_ι, ← map_add]; rfl)
end TruncAlg

/-- Degree-`a` homogeneous component `T^a(M)` as a submodule of `TruncAlg K p M`. -/
@[expose] noncomputable def TruncSym (a : ℕ) : Submodule K (TruncAlg K p M) := (LinearMap.range (TruncAlg.ι K p M)) ^ a

namespace TruncSym
variable {K p M} {N : Type*} [AddCommGroup N] [Module K N]
private instance gradedMonoid : SetLike.GradedMonoid (TruncSym K p M) := Submodule.nat_power_gradedMonoid (LinearMap.range (TruncAlg.ι K p M))
theorem one_mem : (1 : TruncAlg K p M) ∈ TruncSym K p M 0 := SetLike.GradedOne.one_mem
theorem ι_mem (v : M) : TruncAlg.ι K p M v ∈ TruncSym K p M 1 := by simpa only [TruncSym, pow_one] using LinearMap.mem_range_self (TruncAlg.ι K p M) v
theorem mul_mem {a b : ℕ} {x y : TruncAlg K p M} (hx : x ∈ TruncSym K p M a) (hy : y ∈ TruncSym K p M b) : x * y ∈ TruncSym K p M (a + b) := SetLike.GradedMul.mul_mem hx hy
theorem pow_mem {a : ℕ} {x : TruncAlg K p M} (hx : x ∈ TruncSym K p M a) (k : ℕ) : x ^ k ∈ TruncSym K p M (k * a) := by
  induction k with | zero => rw [pow_zero, zero_mul]; exact one_mem | succ k ih => rw [pow_succ', Nat.succ_mul, add_comm]; exact mul_mem hx ih
theorem prod_mem {ι : Type*} (s : Finset ι) (f : ι → TruncAlg K p M) (deg : ι → ℕ) (hf : ∀ i ∈ s, f i ∈ TruncSym K p M (deg i)) :
    ∏ i ∈ s, f i ∈ TruncSym K p M (∑ i ∈ s, deg i) := by
  classical; induction s using Finset.induction_on with | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one_mem | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi]; exact mul_mem (hf i (Finset.mem_insert_self i s)) (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
theorem map_mem (f : M →ₗ[K] N) {a : ℕ} {x : TruncAlg K p M} (hx : x ∈ TruncSym K p M a) : TruncAlg.map (p := p) f x ∈ TruncSym K p N a := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r one_mem
  | add _ _ _ _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | mem_mul _ hm _ _ _ ih => obtain ⟨v, rfl⟩ := hm; rw [map_mul, TruncAlg.map_ι, Nat.succ_eq_add_one, add_comm]; exact mul_mem (ι_mem (f v)) ih

private noncomputable def gradedLift (K : Type*) [Field K] (p : ℕ) (M : Type*) [AddCommGroup M] [Module K M] : TruncAlg K p M →ₐ[K] ⨁ i : ℕ, TruncSym K p M i :=
  TruncAlg.lift (DirectSum.lof K ℕ (fun i ↦ TruncSym K p M i) 1 ∘ₗ (TruncAlg.ι K p M).codRestrict (TruncSym K p M 1) ι_mem) fun v ↦ by
    have hpow : ∀ k : ℕ, (DirectSum.of (fun i ↦ TruncSym K p M i) 1 ⟨TruncAlg.ι K p M v, ι_mem v⟩) ^ k =
        DirectSum.of (fun i ↦ TruncSym K p M i) k ⟨TruncAlg.ι K p M v ^ k, by simpa using pow_mem (ι_mem v) k⟩ := fun k ↦ by
      induction k with
      | zero => rw [pow_zero]; change DirectSum.of _ 0 ⟨1, one_mem⟩ = _; congr 1; exact Subtype.ext (pow_zero _).symm
      | succ k ih => rw [pow_succ, ih, DirectSum.of_mul_of]; congr 1; exact Subtype.ext (by change _ ^ k * _ = _ ^ (k + 1); rw [pow_succ])
    change (DirectSum.of (fun i ↦ TruncSym K p M i) 1 ⟨TruncAlg.ι K p M v, ι_mem v⟩) ^ p = 0
    rw [hpow p]; exact DFinsupp.single_eq_zero.mpr (Subtype.ext (TruncAlg.ι_pow_p K p M v))

private lemma gradedLift_eq (K : Type*) [Field K] (p : ℕ) (M : Type*) [AddCommGroup M] [Module K M] (i : ℕ) (x : TruncSym K p M i) :
    gradedLift K p M x.1 = DirectSum.of (fun j ↦ TruncSym K p M j) i x := by
  obtain ⟨x, hx⟩ := x; dsimp only [Subtype.coe_mk]
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes, DirectSum.algebraMap_apply]; rfl
  | add _ _ _ _ _ ihx ihy => rw [map_add, ihx, ihy, ← map_add]; rfl
  | mem_mul _ hm _ _ _ ih =>
    obtain ⟨v, rfl⟩ := hm; rw [map_mul, ih, gradedLift, TruncAlg.lift_ι]
    change DirectSum.of _ 1 ⟨TruncAlg.ι K p M v, ι_mem v⟩ * DirectSum.of _ _ _ = _
    rw [DirectSum.of_mul_of]; exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)
end TruncSym

variable {K p M}
noncomputable def truncSymHom (p a : ℕ) {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) :
    TruncSym K p M a →ₗ[K] TruncSym K p N a where
  toFun x := ⟨TruncAlg.map (p := p) f x.1, TruncSym.map_mem f x.2⟩; map_add' _ _ := Subtype.ext (map_add _ _ _); map_smul' _ _ := Subtype.ext (map_smul _ _ _)
noncomputable abbrev truncSymMap (p a : ℕ) {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) : Module.End K (TruncSym K p M a) := truncSymHom (K := K) p a f
theorem truncSymMap_one (p a : ℕ) {M : Type*} [AddCommGroup M] [Module K M] : truncSymMap (K := K) p a (1 : Module.End K M) = 1 :=
  LinearMap.ext fun x ↦ Subtype.ext (by change TruncAlg.map (p := p) LinearMap.id x.1 = x.1; rw [TruncAlg.map_id]; rfl)
theorem truncSymMap_mul (p a : ℕ) {M : Type*} [AddCommGroup M] [Module K M] (f g : Module.End K M) :
    truncSymMap (K := K) p a (f * g) = truncSymMap (K := K) p a f * truncSymMap (K := K) p a g := LinearMap.ext fun x ↦ Subtype.ext (AlgHom.congr_fun (TruncAlg.map_comp f g) x.1)
theorem truncSymMap_pow (p a : ℕ) {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) (n : ℕ) :
    truncSymMap (K := K) p a (f ^ n) = truncSymMap (K := K) p a f ^ n := by induction n with | zero => simp [truncSymMap_one] | succ n ih => rw [pow_succ, pow_succ, truncSymMap_mul, ih]
noncomputable def truncDegProj (p a : ℕ) {M : Type*} [AddCommGroup M] [Module K M] : TruncAlg K p M →ₗ[K] TruncSym K p M a :=
  (DirectSum.component K ℕ (fun i ↦ TruncSym K p M i) a).comp (TruncSym.gradedLift K p M).toLinearMap
theorem truncDegProj_subtype (p a : ℕ) {M : Type*} [AddCommGroup M] [Module K M] (x : TruncSym K p M a) : truncDegProj (K := K) p a x.1 = x := by
  change DirectSum.component K ℕ _ a (TruncSym.gradedLift K p M x.1) = x; rw [TruncSym.gradedLift_eq]; exact DFinsupp.single_eq_same
theorem truncDegProj_of_ne (p {a b : ℕ}) (h : b ≠ a) {M : Type*} [AddCommGroup M] [Module K M] (x : TruncSym K p M b) : truncDegProj (K := K) p a x.1 = 0 := by
  change DirectSum.component K ℕ _ a (TruncSym.gradedLift K p M x.1) = 0; rw [TruncSym.gradedLift_eq]; exact DFinsupp.single_eq_of_ne h

noncomputable def truncAlgEquivTruncPoly (p : ℕ) [Fact p.Prime] [CharP K p] {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M] (b : Basis κ K M) :
    TruncAlg K p M ≃ₐ[K] TruncPoly K κ p :=
  let toF : M →ₗ[K] TruncPoly K κ p :=
    { toFun := fun v ↦ ∑ i : κ, b.repr v i • truncMk K κ p (MvPolynomial.X i)
      map_add' := fun _ _ ↦ by simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have htoF : ∀ v : M, toF v ^ p = 0 := fun v ↦ by
    dsimp only [toF]; rw [sum_pow_prime_of_charP (K := K) p]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Algebra.smul_def, mul_pow, ← map_pow, show truncMk K κ p (MvPolynomial.X i ^ p) = 0 from (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i, rfl⟩), mul_zero]
  let bwd : TruncPoly K κ p →ₐ[K] TruncAlg K p M := Ideal.Quotient.liftₐ (truncIdeal K κ p) (MvPolynomial.aeval fun i : κ ↦ TruncAlg.ι K p M (b i)) fun a ha ↦ RingHom.mem_ker.mp <|
    (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_pow, MvPolynomial.aeval_X, TruncAlg.ι_pow_p])) ha
  AlgEquiv.ofAlgHom (TruncAlg.lift toF htoF) bwd
    (Ideal.Quotient.algHom_ext K <| MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change TruncAlg.lift toF htoF (TruncAlg.ι K p M (b i)) = truncMk K κ p (MvPolynomial.X i)
      rw [TruncAlg.lift_ι]; dsimp only [toF]; rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Basis.repr_self, Finsupp.single_eq_of_ne hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [Basis.repr_self])
    (TruncAlg.algHom_ext fun v ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, TruncAlg.lift_ι]; dsimp only [toF]; rw [map_sum]; simp_rw [map_smul]
      have hbwd : ∀ i : κ, bwd (truncMk K κ p (MvPolynomial.X i)) = TruncAlg.ι K p M (b i) := fun i ↦ MvPolynomial.aeval_X _ i
      simp_rw [hbwd, ← map_smul, ← map_sum]; rw [b.sum_repr])

private lemma truncAlgEquivTruncPoly_ι (p : ℕ) [Fact p.Prime] [CharP K p] {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M] (b : Basis κ K M) (i : κ) :
    truncAlgEquivTruncPoly (K := K) p b (TruncAlg.ι K p M (b i)) = truncMk K κ p (MvPolynomial.X i) := by
  change TruncAlg.lift _ _ (TruncAlg.ι K p M (b i)) = _; rw [TruncAlg.lift_ι]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Basis.repr_self, Finsupp.single_eq_of_ne hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [Basis.repr_self]

/-- Explicit coordinate basis equivalence `TruncSym K p M a ≃ₗ[K] ({α : κ → Fin p // ∑ i, (α i).1 = a} → K)`. -/
noncomputable def truncSymCoordEquiv (p a : ℕ) [Fact p.Prime] [CharP K p] {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M] (b : Basis κ K M) :
    TruncSym K p M a ≃ₗ[K] ({α : κ → Fin p // ∑ i : κ, (α i).1 = a} → K) := by
  let eAlg : TruncAlg K p M ≃ₗ[K] ((κ → Fin p) → K) := (truncAlgEquivTruncPoly (K := K) p b).toLinearEquiv.trans (truncPolyEquivFun K κ p)
  have hprod : ∀ α : κ → Fin p, eAlg (∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1) = Pi.single α 1 := fun α ↦ by
    have h1 : truncAlgEquivTruncPoly (K := K) p b (∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1) = truncMk K κ p (MvPolynomial.monomial (finToFinsupp α) 1) := by
      rw [map_prod]; simp_rw [map_pow, truncAlgEquivTruncPoly_ι, ← map_pow, ← map_prod]; congr 1; simpa [finToFinsupp] using monomial_eq_prod_X (K := K) (finToFinsupp α)
    funext β; change truncPolyEquivFun K κ p (truncAlgEquivTruncPoly (K := K) p b _) β = Pi.single α 1 β; rw [h1]
    change (MvPolynomial.monomial (finToFinsupp α) (1 : K)).coeff (finToFinsupp β) = Pi.single α 1 β
    rw [MvPolynomial.coeff_monomial, Pi.single_apply]; by_cases h : β = α <;> [simp [h]; simp [h, fun h' ↦ h (finToFinsupp_inj h').symm]]
  have hmem : ∀ (k : ℕ) (α : {α : κ → Fin p // ∑ i : κ, (α i).1 = k}), (∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1) ∈ TruncSym K p M k := fun k α ↦ by
    have h := TruncSym.prod_mem (p := p) Finset.univ (fun i : κ ↦ TruncAlg.ι K p M (b i) ^ (α.1 i).1) (fun i ↦ (α.1 i).1) fun i _ ↦ by simpa using TruncSym.pow_mem (TruncSym.ι_mem (b i)) (α.1 i).1
    rwa [α.2] at h
  let toF : TruncSym K p M a →ₗ[K] ({α : κ → Fin p // ∑ i : κ, (α i).1 = a} → K) := { toFun := fun x α ↦ eAlg x.1 α.1, map_add' := fun _ _ ↦ funext fun _ ↦ by simp, map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  let invF (k : ℕ) : ({α : κ → Fin p // ∑ i : κ, (α i).1 = k} → K) →ₗ[K] TruncSym K p M k := (Pi.basisFun K _).constr K fun α ↦ ⟨∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1, hmem k α⟩
  have hright : toF.comp (invF a) = LinearMap.id := (Pi.basisFun K _).ext fun α ↦ funext fun β ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invF, Basis.constr_basis]; change eAlg _ β.1 = Pi.single α 1 β
    rw [hprod α.1, Pi.single_apply, Pi.single_apply]; by_cases h : β = α <;> simp [h, Subtype.ext_iff]
  have hsurj : ∀ k (x : TruncAlg K p M) (hx : x ∈ TruncSym K p M k), (⟨x, hx⟩ : TruncSym K p M k) ∈ LinearMap.range (invF k) := fun k x hx ↦ by
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      refine ⟨r • Pi.single ⟨fun _ ↦ ⟨0, hp0⟩, by simp⟩ 1, Subtype.ext ?_⟩
      simp only [invF, map_smul, show Pi.single _ (1 : K) = Pi.basisFun K _ _ from rfl, Basis.constr_basis, SetLike.val_smul, pow_zero, Finset.prod_const_one, Algebra.algebraMap_eq_smul_one]
    | add _ _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
    | mem_mul u hu k y hy ih =>
      obtain ⟨v, rfl⟩ := hu; obtain ⟨g, hg⟩ := ih
      have hv : TruncAlg.ι K p M v = ∑ j : κ, b.repr v j • TruncAlg.ι K p M (b j) := by have h := congrArg (TruncAlg.ι K p M) (b.sum_repr v).symm; simpa only [map_sum, map_smul] using h
      have hterm : ∀ (j : κ) (α : {α : κ → Fin p // ∑ i : κ, (α i).1 = k}),
          (⟨TruncAlg.ι K p M (b j) * ∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1, by simpa [Nat.succ_eq_add_one, add_comm] using TruncSym.mul_mem (TruncSym.ι_mem (b j)) (hmem k α)⟩ : TruncSym K p M (k + 1)) ∈ LinearMap.range (invF (k + 1)) := fun j α ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc, ← pow_succ']
        by_cases hlt : (α.1 j).1 + 1 < p
        · let α' : {β : κ → Fin p // ∑ i : κ, (β i).1 = k + 1} := ⟨fun i ↦ if i = j then ⟨(α.1 j).1 + 1, hlt⟩ else α.1 i, by
            have hα := α.2; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hα ⊢; simp only [↓reduceIte]; rw [Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]]; omega⟩
          refine ⟨Pi.basisFun K _ α', Subtype.ext ?_⟩
          simp only [invF, Basis.constr_basis]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp only [α', ↓reduceIte]; congr 1; exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
        · have heq : (α.1 j).1 + 1 = p := by have := (α.1 j).2; omega
          refine ⟨0, Subtype.ext ?_⟩; simp [heq]
      have hg' : y = ∑ α : {α : κ → Fin p // ∑ i : κ, (α i).1 = k}, g α • ∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1 := by
        have := congrArg Subtype.val hg; rw [← this, show g = ∑ α, g α • Pi.basisFun K _ α from ((Pi.basisFun K _).sum_repr g).symm, map_sum]; simp [invF]
      have hsum_mem := Submodule.sum_mem (LinearMap.range (invF (k + 1))) fun j (_ : j ∈ Finset.univ) ↦ Submodule.sum_mem (LinearMap.range (invF (k + 1))) fun α (_ : α ∈ Finset.univ) ↦ Submodule.smul_mem _ (b.repr v j * g α) (hterm j α)
      convert hsum_mem using 1; apply Subtype.ext; rw [hv, hg', Finset.sum_mul]; simp only [Submodule.coe_sum, SetLike.val_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ by rw [smul_mul_smul_comm]
  exact LinearEquiv.ofLinearMap toF (invF a) hright (LinearMap.ext fun x ↦ by obtain ⟨g, hg⟩ := hsurj a x.1 x.2; rw [LinearMap.comp_apply, LinearMap.id_apply, ← hg, LinearMap.congr_fun hright g])

/-- Graded exponential isomorphism `(∀ i : Fin (n + 1), T^i(M) ⊗ T^(n - i)(N)) ≃ₗ[K] T^n(M × N)`. -/
noncomputable def truncSymProdEquiv (p : ℕ) [Fact p.Prime] [CharP K p] (M N : Type*) [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (n : ℕ) :
    (∀ i : Fin (n + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) ≃ₗ[K] TruncSym K p (M × N) n := by
  let piece (k : ℕ) (i : Fin (k + 1)) : (TruncSym K p M i.1 ⊗[K] TruncSym K p N (k - i.1)) →ₗ[K] TruncSym K p (M × N) k :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun x y ↦ ⟨TruncAlg.map (p := p) (LinearMap.inl K M N) x.1 * TruncAlg.map (p := p) (LinearMap.inr K M N) y.1, by
        have hm := TruncSym.mul_mem (TruncSym.map_mem (LinearMap.inl K M N) x.2) (TruncSym.map_mem (LinearMap.inr K M N) y.2); rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)] at hm⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp [add_mul])) (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp [mul_add])) (fun _ _ _ ↦ Subtype.ext (by simp)))
  let toF (k : ℕ) : (∀ i : Fin (k + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (k - i.1)) →ₗ[K] TruncSym K p (M × N) k := ∑ i : Fin (k + 1), (piece k i).comp (LinearMap.proj i)
  let invF : TruncSym K p (M × N) n →ₗ[K] (∀ i : Fin (n + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) :=
    LinearMap.pi fun i ↦ (TensorProduct.map (truncDegProj (K := K) p i.1) (truncDegProj (K := K) p (n - i.1))).comp ((TruncAlg.prodEquiv (K := K) p M N).toLinearMap.comp (TruncSym K p (M × N) n).subtype)
  have hpe : ∀ (a b : ℕ) (x : TruncSym K p M a) (y : TruncSym K p N b),
      TruncAlg.prodEquiv (K := K) p M N (TruncAlg.map (p := p) (LinearMap.inl K M N) x.1 * TruncAlg.map (p := p) (LinearMap.inr K M N) y.1) = x.1 ⊗ₜ[K] y.1 := fun a b x y ↦
    (TruncAlg.prodEquiv (K := K) p M N).symm.injective (by rw [AlgEquiv.symm_apply_apply]; exact (Algebra.TensorProduct.lift_tmul _ _ _ x.1 y.1).symm)
  have hleft : ∀ f, invF (toF n f) = f := fun f ↦ funext fun j ↦ by
    simp only [invF, toF, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
    rw [Finset.sum_eq_single j]
    · induction f j using TensorProduct.inductionOn with
      | tmul x y => change TensorProduct.map (truncDegProj p j.1) (truncDegProj p (n - j.1)) (TruncAlg.prodEquiv p M N _) = x ⊗ₜ[K] y; rw [hpe, TensorProduct.map_tmul, truncDegProj_subtype, truncDegProj_subtype]
      | add _ _ hu hv => simp [map_add, hu, hv]
    · intro i _ hij; induction f i using TensorProduct.inductionOn with
      | tmul x y => change TensorProduct.map (truncDegProj p j.1) (truncDegProj p (n - j.1)) (TruncAlg.prodEquiv p M N _) = 0; rw [hpe, TensorProduct.map_tmul, truncDegProj_of_ne p (Fin.val_ne_of_ne hij), TensorProduct.zero_tmul]
      | add _ _ hu hv => simp [map_add, hu, hv]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpiece_mem : ∀ k (i : Fin (k + 1)) z, piece k i z ∈ LinearMap.range (toF k) := fun k i z ↦
    ⟨Pi.single i z, Subtype.ext <| by simp only [toF, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum]; rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp⟩
  have hsurj : ∀ k (x : TruncAlg K p (M × N)) (hx : x ∈ TruncSym K p (M × N) k), (⟨x, hx⟩ : TruncSym K p (M × N) k) ∈ LinearMap.range (toF k) := fun k x hx ↦ by
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      convert hpiece_mem 0 0 (⟨algebraMap K _ r, by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r TruncSym.one_mem⟩ ⊗ₜ[K] ⟨1, TruncSym.one_mem⟩) using 1
      apply Subtype.ext; simp [piece, AlgHom.commutes]
    | add _ _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
    | mem_mul u hu k y hy ih =>
      obtain ⟨⟨m, n'⟩, rfl⟩ := hu; obtain ⟨g, hg⟩ := ih
      have hsplit : TruncAlg.ι K p (M × N) (m, n') = TruncAlg.map (p := p) (LinearMap.inl K M N) (TruncAlg.ι K p M m) + TruncAlg.map (p := p) (LinearMap.inr K M N) (TruncAlg.ι K p N n') := by rw [TruncAlg.map_ι, TruncAlg.map_ι, ← map_add]; rfl
      have hterm : ∀ i : Fin (k + 1), ∀ z, (⟨TruncAlg.ι K p (M × N) (m, n') * (piece k i z).1, by simpa [Nat.succ_eq_add_one, add_comm] using TruncSym.mul_mem (TruncSym.ι_mem (m, n')) (piece k i z).2⟩ : TruncSym K p (M × N) (k + 1)) ∈ LinearMap.range (toF (k + 1)) := fun i z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          let i₁ : Fin (k + 2) := ⟨i.1 + 1, by omega⟩; let i₂ : Fin (k + 2) := ⟨i.1, by omega⟩
          convert Submodule.add_mem _ (hpiece_mem (k + 1) i₁ (⟨TruncAlg.ι K p M m * a.1, by simpa [i₁, add_comm] using TruncSym.mul_mem (TruncSym.ι_mem m) a.2⟩ ⊗ₜ[K] ⟨b.1, by convert b.2 using 2; dsimp [i₁]; omega⟩))
            (hpiece_mem (k + 1) i₂ (a ⊗ₜ[K] ⟨TruncAlg.ι K p N n' * b.1, by have := TruncSym.mul_mem (TruncSym.ι_mem n') b.2; convert this using 2; dsimp [i₂]; omega⟩)) using 1
          apply Subtype.ext; change TruncAlg.ι K p (M × N) (m, n') * (TruncAlg.map (p := p) (LinearMap.inl K M N) a.1 * TruncAlg.map (p := p) (LinearMap.inr K M N) b.1) = _
          rw [hsplit, add_mul]; simp only [piece, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Submodule.coe_add, map_mul]; ring
        | add u v hu hv => convert Submodule.add_mem _ hu hv using 1; apply Subtype.ext; change _ * ((piece k i u).1 + (piece k i v).1) = _; rw [mul_add]; rfl
      convert Submodule.sum_mem (LinearMap.range (toF (k + 1))) fun i (_ : i ∈ Finset.univ) ↦ hterm i (g i) using 1
      apply Subtype.ext; rw [← hg]; simp only [toF, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum, Finset.mul_sum]
  exact LinearEquiv.ofLinearMap (toF n) invF (LinearMap.ext fun z ↦ by obtain ⟨f, hf⟩ := hsurj n z.1 z.2; rw [LinearMap.comp_apply, LinearMap.id_apply, ← hf, hleft f]) (LinearMap.ext hleft)

theorem truncSymProdEquiv_naturality (p : ℕ) [Fact p.Prime] [CharP K p] {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂] [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂]
    (f : M₁ →ₗ[K] M₂) (g : N₁ →ₗ[K] N₂) (n : ℕ) (x : ∀ i : Fin (n + 1), TruncSym K p M₁ i.1 ⊗[K] TruncSym K p N₁ (n - i.1)) :
    truncSymHom (K := K) p n (LinearMap.prodMap f g) (truncSymProdEquiv (K := K) p M₁ N₁ n x) =
      truncSymProdEquiv (K := K) p M₂ N₂ n (fun i ↦ TensorProduct.map (truncSymHom (K := K) p i.1 f) (truncSymHom (K := K) p (n - i.1) g) (x i)) := by
  apply Subtype.ext; simp only [truncSymHom, LinearMap.coe_mk, AddHom.coe_mk, truncSymProdEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; induction x i using TensorProduct.inductionOn with
  | tmul a b =>
    change TruncAlg.map (p := p) (LinearMap.prodMap f g) (TruncAlg.map (p := p) (LinearMap.inl K M₁ N₁) a.1 * TruncAlg.map (p := p) (LinearMap.inr K M₁ N₁) b.1) =
      TruncAlg.map (p := p) (LinearMap.inl K M₂ N₂) (TruncAlg.map (p := p) f a.1) * TruncAlg.map (p := p) (LinearMap.inr K M₂ N₂) (TruncAlg.map (p := p) g b.1)
    rw [map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← TruncAlg.map_comp, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← TruncAlg.map_comp, ← TruncAlg.map_comp]; rfl
  | add _ _ hu hv => simp [map_add, hu, hv]

end TruncSymSec

/-! ### 4. Unified Koszul Differentials and Exactness -/
section KoszulSec
variable (K : Type*) [Field K]

/-- Generic Koszul differential `PolyDeg K ι a ⊗ Λ^(b + 1) W →ₗ[K] PolyDeg K ι (a + 1) ⊗ Λ^b W`. -/
noncomputable def koszulDiff {ι W : Type*} [AddCommGroup W] [Module K W] (φ : W →ₗ[K] PolyDeg K ι 1) (a b : ℕ) :
    PolyDeg K ι a ⊗[K] (⋀[K]^(b + 1) W) →ₗ[K] PolyDeg K ι (a + 1) ⊗[K] (⋀[K]^b W) :=
  TensorProduct.lift
    { toFun := fun f ↦ (TensorProduct.comm K (⋀[K]^b W) (PolyDeg K ι (a + 1))).toLinearMap.comp ((TensorProduct.map LinearMap.id (polyDegMul K ι a 1 f)).comp (extContractTensor φ b))
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply, map_add (polyDegMul K ι a 1) f₁ f₂, TensorProduct.map_add_right, map_add]
      map_smul' := fun c f ↦ LinearMap.ext fun _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, RingHom.id_apply, LinearMap.smul_apply, map_smul (polyDegMul K ι a 1) c f, TensorProduct.map_smul_right, map_smul] }

theorem koszulDiff_tmul_ιMulti {ι W : Type*} [AddCommGroup W] [Module K W] (φ : W →ₗ[K] PolyDeg K ι 1) (a b : ℕ) (f : PolyDeg K ι a) (v : Fin (b + 1) → W) :
    koszulDiff K φ a b (f ⊗ₜ[K] exteriorPower.ιMulti K (b + 1) v) =
      ∑ i : Fin (b + 1), ((-1 : K) ^ i.1) • (polyDegMul K ι a 1 f (φ (v i)) ⊗ₜ[K] exteriorPower.ιMulti K b (v ∘ i.succAbove)) := by
  simp only [koszulDiff, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe, extContractTensor_ιMulti, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.comm_tmul]

/-- `d² = 0` for the generic Koszul differential (characteristic-free). -/
theorem koszulDiff_sq {ι W : Type*} [AddCommGroup W] [Module K W] (φ : W →ₗ[K] PolyDeg K ι 1) (a b : ℕ) :
    (koszulDiff K φ (a + 1) b).comp (koszulDiff K φ a (b + 1)) = 0 := by
  apply TensorProduct.ext'; intro f ω
  have hlin : ((koszulDiff K φ (a + 1) b).comp (koszulDiff K φ a (b + 1))).comp (TensorProduct.mk K (PolyDeg K ι a) (⋀[K]^(b + 2) W) f) = 0 := by
    apply exteriorPower.linearMap_ext; intro v
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.zero_apply, koszulDiff_tmul_ιMulti, map_sum, map_smul]
    simp_rw [koszulDiff_tmul_ιMulti, Finset.smul_sum, smul_smul]
    let g (i : Fin (b + 2)) (j : Fin (b + 1)) := ((-1 : K) ^ i.1 * (-1 : K) ^ j.1) •
      (polyDegMul K ι (a + 1) 1 (polyDegMul K ι a 1 f (φ (v i))) (φ (v (i.succAbove j))) ⊗ₜ[K] exteriorPower.ιMulti K b ((v ∘ i.succAbove) ∘ j.succAbove))
    change ∑ i, ∑ j, g i j = 0; rw [← Finset.sum_product']
    let inv (ij : Fin (b + 2) × Fin (b + 1)) : Fin (b + 2) × Fin (b + 1) :=
      if h : ij.1 ≤ ij.2.castSucc then (ij.2.succ, ij.1.castPred fun h' ↦ not_lt_of_ge h (by rw [h']; exact Fin.castSucc_lt_last _))
      else (ij.2.castSucc, ij.1.pred fun h' ↦ h (by rw [h']; exact Fin.zero_le _))
    have hinv_inv : ∀ ij, inv (inv ij) = ij := fun ⟨i, j⟩ ↦ by
      dsimp only [inv]; split_ifs with h1 h2 h3
      · exfalso; simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_castPred] at h1 h2; omega
      · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
      · exact Prod.ext (Fin.ext (by simp only [Fin.val_pred, Fin.val_castSucc]; omega)) (Fin.ext (by simp))
      · exfalso; simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred] at h1 h3; omega
    have hinv_neg : ∀ ij, g (inv ij).1 (inv ij).2 = -g ij.1 ij.2 := fun ⟨i, j⟩ ↦ by
      have hsucc : ∀ (i₁ i₂ : Fin (b + 2)) (j₁ j₂ : Fin (b + 1)), i₁.succAbove j₁ = i₂ → i₂.succAbove j₂ = i₁ → (i₁.succAbove ∘ j₁.succAbove = i₂.succAbove ∘ j₂.succAbove) →
          ((-1 : K) ^ i₂.1 * (-1 : K) ^ j₂.1 = -((-1 : K) ^ i₁.1 * (-1 : K) ^ j₁.1)) → g i₂ j₂ = -g i₁ j₁ := fun i₁ i₂ j₁ j₂ h1 h2 hc hs ↦ by
        dsimp only [g]; rw [h1, h2, show polyDegMul K ι (a + 1) 1 (polyDegMul K ι a 1 f (φ (v i₂))) (φ (v i₁)) = polyDegMul K ι (a + 1) 1 (polyDegMul K ι a 1 f (φ (v i₁))) (φ (v i₂)) from
          Subtype.ext (by change f.1 * _ * _ = f.1 * _ * _; ring), hs, neg_smul]; congr 3; exact congrArg (v ∘ ·) hc.symm
      dsimp only [inv]; split_ifs with h1
      · refine hsucc i j.succ j (i.castPred _) (Fin.succAbove_of_le_castSucc i j h1) (Fin.succAbove_of_castSucc_lt j.succ _ (by simp [Fin.lt_def, Fin.le_def] at h1 ⊢; omega))
          (funext fun t ↦ Fin.ext (by simp only [Function.comp_apply, Fin.succAbove, apply_ite Fin.val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_castPred] at h1 ⊢; split_ifs <;> omega))
          (by rw [Fin.val_succ, Fin.val_castPred, pow_succ, mul_neg_one]; ring)
      · refine hsucc i j.castSucc j (i.pred _) (Fin.succAbove_of_castSucc_lt i j (not_le.mp h1)) (Fin.succAbove_of_le_castSucc j.castSucc _ (by simp [Fin.le_def] at h1 ⊢; omega))
          (funext fun t ↦ Fin.ext (by simp only [Function.comp_apply, Fin.succAbove, apply_ite Fin.val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_pred] at h1 ⊢; split_ifs <;> omega))
          (by have hi0 : 1 ≤ i.1 := (by simp [Fin.le_def] at h1; omega); rw [Fin.val_castSucc, Fin.val_pred, ← mul_neg_one, ← pow_succ, Nat.sub_add_cancel hi0]; ring)
    let S₁ : Finset (Fin (b + 2) × Fin (b + 1)) := Finset.univ.filter fun p ↦ p.1 ≤ p.2.castSucc
    have hpart : Finset.univ = S₁ ∪ S₁.image inv := by
      ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Finset.mem_image, true_iff, S₁]
      by_cases h : i ≤ j.castSucc <;> [exact Or.inl h; exact Or.inr ⟨inv (i, j), by dsimp only [inv]; rw [dif_neg h]; simp [Fin.le_def] at h ⊢; omega, hinv_inv (i, j)⟩]
    have hdisj : Disjoint S₁ (S₁.image inv) := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩; have hq1 := (Finset.mem_filter.mp hq).2; have hp1' := (Finset.mem_filter.mp hp1).2
      dsimp only [inv] at hp1'; rw [dif_pos hq1] at hp1'; simp [Fin.le_def] at hq1 hp1'; omega
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h ↦ by simpa [hinv_inv] using congrArg inv h), ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [hinv_neg p, add_neg_cancel]
  exact LinearMap.congr_fun hlin ω

theorem koszulDiff_equivariant {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module K W]
    (φ : W →ₗ[K] PolyDeg K ι 1) (u : Module.End K (ι → K)) (uW : Module.End K W) (hφ : ∀ w, polyDegAct K u 1 (φ w) = φ (uW w)) (a b : ℕ) (x : PolyDeg K ι a ⊗[K] (⋀[K]^(b + 1) W)) :
    koszulDiff K φ a b (TensorProduct.map (polyDegAct K u a) (exteriorPower.map (b + 1) uW) x) = TensorProduct.map (polyDegAct K u (a + 1)) (exteriorPower.map b uW) (koszulDiff K φ a b x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f ω =>
    have hlin : ((koszulDiff K φ a b).comp ((TensorProduct.map (polyDegAct K u a) (exteriorPower.map (b + 1) uW)).comp (TensorProduct.mk K _ _ f))) =
        ((TensorProduct.map (polyDegAct K u (a + 1)) (exteriorPower.map b uW)).comp ((koszulDiff K φ a b).comp (TensorProduct.mk K _ _ f))) := by
      apply exteriorPower.linearMap_ext; intro v
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti, koszulDiff_tmul_ιMulti, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrArg₂ (· ⊗ₜ[K] ·) (Subtype.ext ?_) rfl)
      change (polyAct K u f.1) * (φ (uW (v i))).1 = polyAct K u (f.1 * (φ (v i)).1); rw [map_mul, ← hφ]; rfl
    exact LinearMap.congr_fun hlin ω
  | add _ _ hx hy => simp [map_add, hx, hy]

@[expose] abbrev KoszulSubTerm (m w r b : ℕ) : Type _ := PolyDeg K (Fin (m + w)) (r - b) ⊗[K] (⋀[K]^b (Fin m → K))
def subIncl (m w : ℕ) : (Fin m → K) →ₗ[K] (Fin (m + w) → K) where toFun v i := if h : i.1 < m then v ⟨i.1, h⟩ else 0; map_add' _ _ := by ext i; dsimp; split_ifs <;> simp; map_smul' _ _ := by ext i; dsimp; split_ifs <;> simp
def quotProj (m w : ℕ) : (Fin (m + w) → K) →ₗ[K] (Fin w → K) where toFun v i := v ⟨m + i.1, by omega⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
noncomputable def polyQuotAlgHom (m w : ℕ) : MvPolynomial (Fin (m + w)) K →ₐ[K] MvPolynomial (Fin w) K := polyHom K (quotProj K m w)
noncomputable def polyDegQuot (m w r : ℕ) : PolyDeg K (Fin (m + w)) r →ₗ[K] PolyDeg K (Fin w) r := polyDegHom K (quotProj K m w) r
noncomputable def koszulSubDiff (m w r b : ℕ) (hb : 1 ≤ b) (hbr : b ≤ r) : KoszulSubTerm K m w r b →ₗ[K] KoszulSubTerm K m w r (b - 1) :=
  let eExt := extCastEquiv (K := K) (M := Fin m → K) (Nat.sub_add_cancel hb).symm
  let ePoly := LinearEquiv.ofEq (PolyDeg K (Fin (m + w)) (r - b + 1)) (PolyDeg K (Fin (m + w)) (r - (b - 1))) (congrArg (MvPolynomial.homogeneousSubmodule (Fin (m + w)) K) (by omega))
  (TensorProduct.map ePoly.toLinearMap LinearMap.id).comp ((koszulDiff K ((linForm K (Fin (m + w))).comp (subIncl K m w)) (r - b) (b - 1)).comp (TensorProduct.map LinearMap.id eExt.toLinearMap))
noncomputable def koszulSubCongr {m w r b₁ b₂ : ℕ} (h : b₁ = b₂) : KoszulSubTerm K m w r b₁ ≃ₗ[K] KoszulSubTerm K m w r b₂ := by subst h; exact LinearEquiv.refl K _
noncomputable def koszulSubAct {m w : ℕ} (uB : Module.End K (Fin (m + w) → K)) (uA : Module.End K (Fin m → K)) (r b : ℕ) : Module.End K (KoszulSubTerm K m w r b) :=
  TensorProduct.map (polyDegAct K uB (r - b)) (exteriorPower.map b uA)
noncomputable def koszulSubZeroEquiv (m w r : ℕ) : KoszulSubTerm K m w r 0 ≃ₗ[K] PolyDeg K (Fin (m + w)) r :=
  (TensorProduct.congr (LinearEquiv.refl K _) (exteriorPower.zeroEquiv K (Fin m → K))).trans (TensorProduct.rid K _)
noncomputable def koszulSubTopEquiv (m w r : ℕ) : KoszulSubTerm K m w r r ≃ₗ[K] (⋀[K]^r (Fin m → K)) :=
  let ePoly0 : PolyDeg K (Fin (m + w)) (r - r) ≃ₗ[K] K :=
    (LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin (m + w)) K) (Nat.sub_self r))).trans
      { toFun := fun f ↦ f.1.coeff 0, map_add' := fun _ _ ↦ by simp [AddMonoidAlgebra.coeff_add], map_smul' := fun c f ↦ by simpa using MvPolynomial.coeff_smul 0 c f.1
        invFun := fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩, right_inv := fun _ ↦ by simp
        left_inv := fun f ↦ Subtype.ext <| MvPolynomial.ext _ _ fun m ↦ by
          by_cases hm : m = 0
          · subst hm; simp
          · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]; by_contra hne; have h0 := f.2 hne
            have hs : ∑ i, m i = 0 := by rw [← h0, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
            exact hm (Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (by rw [← hs]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))) }
  (TensorProduct.congr ePoly0 (LinearEquiv.refl K _)).trans (TensorProduct.lid K _)

private abbrev ksEmb {m b : ℕ} (S : Set.powersetCard (Fin m) b) : Fin b ↪o Fin m := Set.powersetCard.ofFinEmbEquiv.symm S
private lemma ksEmb_mem {m b : ℕ} (S : Set.powersetCard (Fin m) b) (t : Fin b) : ksEmb S t ∈ S.1 := by
  rw [ksEmb, Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact Finset.orderEmbOfFin_mem S.1 S.2 t
private lemma finset_min'_congr {α : Type*} [LinearOrder α] {s t : Finset α} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) : s.min' hs = t.min' ht := by subst h; rfl

private def ksAdd1 {m w r b : ℕ} (hbr : b < r) (α : {α : Fin (m + w) → Fin (r - (b + 1) + 1) // ∑ i, (α i).1 = r - (b + 1)}) (j : Fin m) :
    {β : Fin (m + w) → Fin (r - b + 1) // ∑ i, (β i).1 = r - b} :=
  ⟨fun i ↦ ⟨(α.1 i).1 + if i = Fin.castAdd w j then 1 else 0, by have := Finset.single_le_sum (f := fun l ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); rw [α.2] at this; split_ifs <;> omega⟩,
   by simp only [Finset.sum_add_distrib, α.2, Finset.sum_boole, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Nat.cast_one]; omega⟩
private def ksSub1 {m w r b : ℕ} (hbr : b < r) (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i, (α i).1 = r - b}) (j : Fin m) (hj : 0 < (α.1 (Fin.castAdd w j)).1) :
    {β : Fin (m + w) → Fin (r - (b + 1) + 1) // ∑ i, (β i).1 = r - (b + 1)} :=
  ⟨fun i ↦ ⟨(α.1 i).1 - if i = Fin.castAdd w j then 1 else 0, by
      by_cases hi : i = Fin.castAdd w j
      · subst hi; simp only [↓reduceIte]; have := Finset.single_le_sum (f := fun l ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); rw [α.2] at this; omega
      · simp only [hi, ↓reduceIte, Nat.sub_zero]
        have h1 : (α.1 i).1 + (α.1 (Fin.castAdd w j)).1 ≤ ∑ l, (α.1 l).1 := by
          rw [← Finset.add_sum_erase (f := fun l ↦ (α.1 l).1) _ (Finset.mem_univ (Fin.castAdd w j)), add_comm]
          have := Finset.single_le_sum (f := fun l ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩); omega
        rw [α.2] at h1; omega⟩, by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.castAdd w j))]; simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]]
    have htot := α.2; rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun i ↦ (α.1 i).1) (Finset.mem_univ (Fin.castAdd w j))] at htot; omega⟩
private lemma ksAdd1_ksSub1 {m w r b : ℕ} (hbr : b < r) (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i, (α i).1 = r - b}) (j : Fin m) (hj : 0 < (α.1 (Fin.castAdd w j)).1) :
    ksAdd1 hbr (ksSub1 hbr α j hj) j = α := Subtype.ext <| funext fun i ↦ Fin.ext <| by dsimp only [ksAdd1, ksSub1]; split_ifs with hi <;> [(subst hi; omega); omega]
private def ksErase {m b : ℕ} (S : Set.powersetCard (Fin m) (b + 1)) (t : Fin (b + 1)) : Set.powersetCard (Fin m) b :=
  ⟨S.1.erase (ksEmb S t), by rw [Finset.card_erase_of_mem (ksEmb_mem S t), S.2]; omega⟩
private lemma orderEmb_ksErase {m b : ℕ} (S : Set.powersetCard (Fin m) (b + 1)) (t : Fin (b + 1)) (s : Fin b) : ksEmb (ksErase S t) s = ksEmb S (t.succAbove s) := by
  have hord := Finset.orderEmbOfFin_unique (s := S.1.erase (ksEmb S t)) (by rw [Finset.card_erase_of_mem (ksEmb_mem S t), S.2]; omega)
    (fun u ↦ Finset.mem_erase.mpr ⟨fun h ↦ t.succAbove_ne u ((ksEmb S).injective h), ksEmb_mem S _⟩) ((ksEmb S).strictMono.comp (Fin.strictMono_succAbove t))
  rw [ksEmb, Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact (congrFun hord s).symm

private def ksMdeg {m w r b : ℕ} (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i, (α i).1 = r - b}) (S : Set.powersetCard (Fin m) b) (i : Fin m) : ℕ :=
  (α.1 (Fin.castAdd w i)).1 + if i ∈ S.1 then 1 else 0
private def ksSupp {m w r b : ℕ} (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i, (α i).1 = r - b}) (S : Set.powersetCard (Fin m) b) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ 0 < ksMdeg α S i
private lemma ksSupp_nonempty {m w r k : ℕ} (α : {α : Fin (m + w) → Fin (r - (k + 1) + 1) // ∑ i, (α i).1 = r - (k + 1)}) (S : Set.powersetCard (Fin m) (k + 1)) : (ksSupp α S).Nonempty := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [S.2]; omega : 0 < S.1.card); exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, by simp only [ksMdeg, hy, ↓reduceIte]; omega⟩⟩
private lemma ksMdeg_pos_of_notMem {m w r b : ℕ} (α : {α : Fin (m + w) → Fin (r - b + 1) // ∑ i, (α i).1 = r - b}) (S : Set.powersetCard (Fin m) b)
    (hne : (ksSupp α S).Nonempty) (hmem : (ksSupp α S).min' hne ∉ S.1) : 0 < (α.1 (Fin.castAdd w ((ksSupp α S).min' hne))).1 := by
  have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2; simp only [ksMdeg, hmem, ↓reduceIte, add_zero] at hm; exact hm
private lemma ksSupp_add1_erase {m w r b : ℕ} (hbr : b < r) (α : {α : Fin (m + w) → Fin (r - (b + 1) + 1) // ∑ i, (α i).1 = r - (b + 1)})
    (S : Set.powersetCard (Fin m) (b + 1)) (t : Fin (b + 1)) : ksSupp (ksAdd1 hbr α (ksEmb S t)) (ksErase S t) = ksSupp α S := by
  ext i; simp only [ksSupp, Finset.mem_filter, Finset.mem_univ, true_and, ksMdeg, ksAdd1, ksErase, Finset.mem_erase]
  by_cases hi : i = ksEmb S t
  · subst hi; simp [ksEmb_mem S t]
  · simp [hi, show Fin.castAdd w i ≠ Fin.castAdd w (ksEmb S t) from fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))]

private noncomputable def ksBasis (m w r b : ℕ) := (polyDegBasis K (Fin (m + w)) (r - b)).tensorProduct ((Pi.basisFun K (Fin m)).exteriorPower b)
private noncomputable def ksHomotopy (m w r b : ℕ) (hbr : b < r) : KoszulSubTerm K m w r b →ₗ[K] KoszulSubTerm K m w r (b + 1) :=
  (ksBasis K m w r b).constr K fun ⟨α, S⟩ ↦
    if hne : (ksSupp α S).Nonempty then
      let i₀ := (ksSupp α S).min' hne
      if hmem : i₀ ∈ S.1 then 0
      else polyDegBasis K (Fin (m + w)) (r - (b + 1)) (ksSub1 hbr α i₀ (ksMdeg_pos_of_notMem α S hne hmem)) ⊗ₜ[K]
        exteriorPower.ιMulti K (b + 1) (Fin.cons (Pi.single i₀ (1 : K)) (fun t ↦ Pi.single (ksEmb S t) 1))
    else 0

private lemma ksDiff_succ {m w r b : ℕ} (hbr : b < r) (f : PolyDeg K (Fin (m + w)) (r - (b + 1))) (v : Fin (b + 1) → (Fin m → K)) :
    koszulSubCongr K (Nat.add_sub_cancel b 1) (koszulSubDiff K m w r (b + 1) (Nat.succ_pos b) hbr (f ⊗ₜ[K] exteriorPower.ιMulti K (b + 1) v)) =
      ∑ t : Fin (b + 1), ((-1 : K) ^ t.1) • (⟨(polyDegMul K (Fin (m + w)) (r - (b + 1)) 1 f (((linForm K (Fin (m + w))).comp (subIncl K m w)) (v t))).1,
        by convert (polyDegMul K (Fin (m + w)) (r - (b + 1)) 1 f _).2 using 2; omega⟩ ⊗ₜ[K] exteriorPower.ιMulti K b (v ∘ t.succAbove)) := by
  simp only [koszulSubDiff, koszulSubCongr, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, extCastEquiv_ιMulti, koszulDiff_tmul_ιMulti, map_sum, map_smul]; rfl

private lemma ksMul_add1 {m w r b : ℕ} (hbr : b < r) (α : {α : Fin (m + w) → Fin (r - (b + 1) + 1) // ∑ i, (α i).1 = r - (b + 1)}) (j : Fin m) :
    (polyDegMul K (Fin (m + w)) (r - (b + 1)) 1 (polyDegBasis K (Fin (m + w)) (r - (b + 1)) α) (((linForm K (Fin (m + w))).comp (subIncl K m w)) (Pi.single j 1))).1 =
      (polyDegBasis K (Fin (m + w)) (r - b) (ksAdd1 hbr α j)).1 := by
  have hsi : subIncl K m w (Pi.single j (1 : K)) = Pi.single (Fin.castAdd w j) 1 := funext fun i ↦ by
    simp only [subIncl, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    by_cases h1 : i.1 < m
    · simp only [h1, ↓reduceDIte]; have : (⟨i.1, h1⟩ : Fin m) = j ↔ i = Fin.castAdd w j := ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩; simp [this]
    · simp [h1, show i ≠ Fin.castAdd w j from fun h ↦ h1 (by rw [h]; exact j.2)]
  have hφs : (((linForm K (Fin (m + w))).comp (subIncl K m w)) (Pi.single j 1)).1 = MvPolynomial.X (Fin.castAdd w j) := by
    change (linForm K (Fin (m + w)) (subIncl K m w (Pi.single j 1))).1 = _; rw [hsi]; change ∑ i, Pi.single (Fin.castAdd w j) (1 : K) i • MvPolynomial.X i = _
    rw [Finset.sum_eq_single (Fin.castAdd w j) (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  change (polyDegBasis K (Fin (m + w)) (r - (b + 1)) α).1 * (((linForm K (Fin (m + w))).comp (subIncl K m w)) (Pi.single j 1)).1 = _
  rw [polyDegBasis_val, polyDegBasis_val, hφs, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]; congr 1; ext i; simp [ksAdd1, Finsupp.single_apply, eq_comm]

private lemma ksDiff_basis {m w r b : ℕ} (hbr : b < r) (α : {α : Fin (m + w) → Fin (r - (b + 1) + 1) // ∑ i, (α i).1 = r - (b + 1)}) (S : Set.powersetCard (Fin m) (b + 1)) :
    koszulSubCongr K (Nat.add_sub_cancel b 1) (koszulSubDiff K m w r (b + 1) (Nat.succ_pos b) hbr (ksBasis K m w r (b + 1) (α, S))) =
      ∑ t : Fin (b + 1), ((-1 : K) ^ t.1) • ksBasis K m w r b (ksAdd1 hbr α (ksEmb S t), ksErase S t) := by
  rw [show ksBasis K m w r (b + 1) (α, S) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ α S, exteriorPower.basis_apply, exteriorPower.ιMulti_family, ksDiff_succ K hbr]
  refine Finset.sum_congr rfl fun t _ ↦ congrArg _ ?_
  rw [show ksBasis K m w r b _ = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ _ _, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  exact congrArg₂ (· ⊗ₜ[K] ·) (Subtype.ext (ksMul_add1 K hbr α _)) (congrArg _ (funext fun s ↦ by simp [orderEmb_ksErase]))

private lemma ksHomotopy_diff_of_mem {m w r k : ℕ} (hkr : k < r) (α : {α : Fin (m + w) → Fin (r - (k + 1) + 1) // ∑ i, (α i).1 = r - (k + 1)})
    (S : Set.powersetCard (Fin m) (k + 1)) (hne : (ksSupp α S).Nonempty) (hmem : (ksSupp α S).min' hne ∈ S.1) :
    ksHomotopy K m w r k hkr (koszulSubCongr K (Nat.add_sub_cancel k 1) (koszulSubDiff K m w r (k + 1) (Nat.succ_pos k) hkr (ksBasis K m w r (k + 1) (α, S)))) =
      ksBasis K m w r (k + 1) (α, S) := by
  let i₀ := (ksSupp α S).min' hne
  have he0 : ksEmb S 0 = i₀ := by
    obtain ⟨t₀, ht₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i₀).mpr hmem
    exact le_antisymm (ht₀ ▸ (ksEmb S).monotone (Fin.zero_le t₀)) (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [ksMdeg, ksEmb_mem S 0, ↓reduceIte]; omega⟩))
  rw [ksDiff_basis K hkr α S, map_sum, Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, one_smul, map_smul]
  have hrest : ∑ t : Fin k, ((-1 : K) ^ (t.succ : Fin (k + 1)).1) • ksHomotopy K m w r k hkr (ksBasis K m w r k (ksAdd1 hkr α (ksEmb S t.succ), ksErase S t.succ)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      have hne' : (ksSupp (ksAdd1 hkr α (ksEmb S t.succ)) (ksErase S t.succ)).Nonempty := (ksSupp_add1_erase hkr α S t.succ).symm ▸ hne
      have hmin' : (ksSupp (ksAdd1 hkr α (ksEmb S t.succ)) (ksErase S t.succ)).min' hne' = i₀ := finset_min'_congr (ksSupp_add1_erase hkr α S t.succ) hne' hne
      have hm' : i₀ ∈ (ksErase S t.succ).1 := Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero t ((ksEmb S).injective (h.symm.trans he0.symm)), hmem⟩
      rw [show ksHomotopy K m w r k hkr (ksBasis K m w r k _) = 0 by simp only [ksHomotopy, Basis.constr_basis, hne', ↓reduceDIte, hmin' ▸ hm'], smul_zero]
  rw [hrest, add_zero]
  have hne0 : (ksSupp (ksAdd1 hkr α (ksEmb S 0)) (ksErase S 0)).Nonempty := (ksSupp_add1_erase hkr α S 0).symm ▸ hne
  have hmin0 : (ksSupp (ksAdd1 hkr α (ksEmb S 0)) (ksErase S 0)).min' hne0 = i₀ := finset_min'_congr (ksSupp_add1_erase hkr α S 0) hne0 hne
  have hnot0 : i₀ ∉ (ksErase S 0).1 := by simp [ksErase, he0]
  simp only [ksHomotopy, Basis.constr_basis, hne0, ↓reduceDIte, hmin0 ▸ hnot0]
  rw [show ksBasis K m w r (k + 1) (α, S) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ α S, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  refine congrArg₂ (· ⊗ₜ[K] ·) (congrArg _ (Subtype.ext <| funext fun j ↦ Fin.ext <| by dsimp only [ksSub1, ksAdd1]; rw [hmin0, he0]; split_ifs <;> omega)) ?_
  rw [hmin0]; congr 1; funext t; cases t using Fin.cases with | zero => simp [he0] | succ t' => simp [orderEmb_ksErase]

/-- **Exactness and equivariance of the degree-`r` Koszul complex of `0 → K^m → K^(m+w) → K^w → 0`**
in every characteristic for every `r ≥ 1`. -/
theorem koszulSub_exact {m w r : ℕ} (hr : 1 ≤ r)
    (uB : Module.End K (Fin (m + w) → K)) (uA : Module.End K (Fin m → K)) (uC : Module.End K (Fin w → K))
    (hAB : ∀ v, uB (subIncl K m w v) = subIncl K m w (uA v)) (hBC : ∀ v, quotProj K m w (uB v) = uC (quotProj K m w v)) :
    (∀ b (hb : 1 ≤ b) (hbr : b ≤ r) x, koszulSubDiff K m w r b hb hbr (koszulSubAct K uB uA r b x) = koszulSubAct K uB uA r (b - 1) (koszulSubDiff K m w r b hb hbr x)) ∧
    (∀ f, polyDegQuot K m w r (polyDegAct K uB r f) = polyDegAct K uC r (polyDegQuot K m w r f)) ∧
    Function.Surjective (polyDegQuot K m w r) ∧
    (LinearMap.ker (polyDegQuot K m w r) = LinearMap.range ((koszulSubZeroEquiv K m w r).toLinearMap.comp (koszulSubDiff K m w r 1 le_rfl hr))) ∧
    (∀ b (hb : 1 ≤ b) (hbr : b < r), LinearMap.ker (koszulSubDiff K m w r b hb (le_of_lt hbr)) =
      LinearMap.range ((koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp (koszulSubDiff K m w r (b + 1) (by omega) hbr))) ∧
    (LinearMap.ker (koszulSubDiff K m w r r hr le_rfl) = ⊥) := by
  let φ := (linForm K (Fin (m + w))).comp (subIncl K m w)
  have hφ_eq : ∀ v, polyDegAct K uB 1 (φ v) = φ (uA v) := fun v ↦ Subtype.ext <| by change polyAct K uB (linForm K (Fin (m + w)) (subIncl K m w v)).1 = _; rw [polyAct_linForm, hAB]
  have hequiv_diff : ∀ b (hb : 1 ≤ b) (hbr : b ≤ r) x, koszulSubDiff K m w r b hb hbr (koszulSubAct K uB uA r b x) = koszulSubAct K uB uA r (b - 1) (koszulSubDiff K m w r b hb hbr x) := fun b hb hbr x ↦ by
    have he1 : ∀ y, TensorProduct.map LinearMap.id (extCastEquiv (K := K) (M := Fin m → K) (Nat.sub_add_cancel hb).symm).toLinearMap (koszulSubAct K uB uA r b y) =
        TensorProduct.map (polyDegAct K uB (r - b)) (exteriorPower.map (b - 1 + 1) uA) (TensorProduct.map LinearMap.id (extCastEquiv (Nat.sub_add_cancel hb).symm).toLinearMap y) := fun y ↦ by
      induction y using TensorProduct.inductionOn with | tmul f ω => simp only [koszulSubAct, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]; congr 1; exact extCastEquiv_extMap uA _ ω | add _ _ hu hv => simp [map_add, hu, hv]
    simp only [koszulSubDiff, LinearMap.comp_apply, he1, koszulDiff_equivariant K φ uB uA hφ_eq]
    induction koszulDiff K φ (r - b) (b - 1) _ using TensorProduct.inductionOn with | tmul _ _ => rfl | add _ _ hu hv => simp [map_add, hu, hv]
  have hequiv_quot : ∀ f, polyDegQuot K m w r (polyDegAct K uB r f) = polyDegAct K uC r (polyDegQuot K m w r f) := fun f ↦ Subtype.ext <| by
    change ((polyHom K (quotProj K m w)).comp (polyHom K uB)) f.1 = ((polyHom K uC).comp (polyHom K (quotProj K m w))) f.1
    rw [← polyHom_comp, ← polyHom_comp, show (quotProj K m w).comp uB = uC.comp (quotProj K m w) from LinearMap.ext hBC]
  have hsurj : Function.Surjective (polyDegQuot K m w r) := by
    let sect : (Fin w → K) →ₗ[K] (Fin (m + w) → K) := { toFun := fun v i ↦ if h : m ≤ i.1 then v ⟨i.1 - m, by omega⟩ else 0, map_add' := fun _ _ ↦ by ext i; dsimp; split_ifs <;> simp, map_smul' := fun _ _ ↦ by ext i; dsimp; split_ifs <;> simp }
    have hps : (quotProj K m w).comp sect = LinearMap.id := LinearMap.ext fun v ↦ funext fun j ↦ by simp only [LinearMap.comp_apply, LinearMap.id_apply, quotProj, sect, LinearMap.coe_mk, AddHom.coe_mk, show m ≤ m + j.1 by omega, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
    exact Function.RightInverse.surjective (g := polyDegHom K sect r) fun g ↦ Subtype.ext <| by change ((polyHom K (quotProj K m w)).comp (polyHom K sect)) g.1 = g.1; rw [← polyHom_comp, hps, polyHom_id]; rfl
  have hker_quot : LinearMap.ker (polyDegQuot K m w r) = LinearMap.range ((koszulSubZeroEquiv K m w r).toLinearMap.comp (koszulSubDiff K m w r 1 le_rfl hr)) := by
    apply le_antisymm
    · intro f hf; rw [LinearMap.mem_ker] at hf
      have hf_eq := ((polyDegBasis K (Fin (m + w)) r).sum_repr f).symm; rw [hf_eq]; refine Submodule.sum_mem _ fun α _ ↦ ?_
      by_cases hall : ∀ i : Fin m, (α.1 (Fin.castAdd w i)).1 = 0
      · have hzero : (polyDegBasis K (Fin (m + w)) r).repr f α = 0 := by
          let β : {β : Fin w → Fin (r + 1) // ∑ j, (β j).1 = r} := ⟨fun j ↦ α.1 (Fin.natAdd m j), by have hs := α.2; rw [Fin.sum_univ_add, Finset.sum_eq_zero fun i _ ↦ hall i, zero_add] at hs; exact hs⟩
          have hqX_l : ∀ i : Fin m, polyHom K (quotProj K m w) (MvPolynomial.X (Fin.castAdd w i)) = 0 := fun i ↦ by
            simp only [polyHom, MvPolynomial.aeval_X]; exact Finset.sum_eq_zero fun j _ ↦ by rw [show quotProj K m w (Pi.single (Fin.castAdd w i) (1 : K)) j = 0 from Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) 1, zero_smul]
          have hqX_r : ∀ j : Fin w, polyHom K (quotProj K m w) (MvPolynomial.X (Fin.natAdd m j)) = MvPolynomial.X j := fun j ↦ by
            simp only [polyHom, MvPolynomial.aeval_X]; rw [Finset.sum_eq_single j (fun l _ hl ↦ by rw [show quotProj K m w (Pi.single (Fin.natAdd m j) (1 : K)) l = 0 from Pi.single_eq_of_ne (fun h ↦ hl (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) 1, zero_smul]) (fun h ↦ absurd (Finset.mem_univ j) h)]
            rw [show quotProj K m w (Pi.single (Fin.natAdd m j) (1 : K)) j = 1 from Pi.single_eq_same (Fin.natAdd m j) 1, one_smul]
          have hq_mon : ∀ α' : {α : Fin (m + w) → Fin (r + 1) // ∑ i, (α i).1 = r}, (polyDegQuot K m w r (polyDegBasis K (Fin (m + w)) r α')).1.coeff (finToFinsupp β.1) = if α' = α then 1 else 0 := fun α' ↦ by
            change (polyHom K (quotProj K m w) (polyDegBasis K (Fin (m + w)) r α').1).coeff _ = _; rw [polyDegBasis_val, ← monomial_eq_prod_X, map_prod, Fin.prod_univ_add]
            by_cases hall' : ∀ i : Fin m, (α'.1 (Fin.castAdd w i)).1 = 0
            · rw [Finset.prod_eq_one (fun i _ ↦ by simp [hall' i]), one_mul, show ∏ j : Fin w, polyHom K (quotProj K m w) (MvPolynomial.X (Fin.natAdd m j) ^ (Finsupp.equivFunOnFinite.symm fun t ↦ (α'.1 t).1) (Fin.natAdd m j)) = MvPolynomial.monomial (finToFinsupp fun j ↦ α'.1 (Fin.natAdd m j)) 1 by rw [← monomial_eq_prod_X]; exact Finset.prod_congr rfl fun j _ ↦ by simp [map_pow, hqX_r, finToFinsupp], MvPolynomial.coeff_monomial]
              have hiff : finToFinsupp (fun j ↦ α'.1 (Fin.natAdd m j)) = finToFinsupp β.1 ↔ α' = α :=
                ⟨fun h ↦ Subtype.ext <| funext fun t ↦ Fin.addCases (fun i ↦ Fin.ext (by rw [hall' i, hall i])) (fun j ↦ congrFun (finToFinsupp_inj h) j) t, fun h ↦ by subst h; rfl⟩
              by_cases h : α' = α <;> simp [h, hiff]
            · push Not at hall'; obtain ⟨i, hi⟩ := hall'
              rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [map_pow, hqX_l, zero_pow hi]), zero_mul, MvPolynomial.coeff_zero, if_neg fun h ↦ hi (h ▸ hall i)]
          have hc := congrArg (fun g : PolyDeg K (Fin w) r ↦ g.1.coeff (finToFinsupp β.1)) (hf ▸ congrArg (polyDegQuot K m w r) hf_eq)
          simp only [Submodule.coe_zero, MvPolynomial.coeff_zero, map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] at hc
          simp_rw [hq_mon, mul_ite, mul_one, mul_zero] at hc; simpa using hc.symm
        rw [hzero, zero_smul]; exact Submodule.zero_mem _
      · push Not at hall; obtain ⟨i, hi⟩ := hall; let f₀ := polyDegBasis K (Fin (m + w)) (r - 1) (ksSub1 (by omega : 0 < r) α i (Nat.pos_of_ne_zero hi))
        refine ⟨((polyDegBasis K (Fin (m + w)) r).repr f α) • (f₀ ⊗ₜ[K] exteriorPower.ιMulti K 1 fun _ ↦ Pi.single i 1), ?_⟩
        rw [map_smul]; congr 1; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        change koszulSubZeroEquiv K m w r (koszulSubCongr K (Nat.add_sub_cancel 0 1) (koszulSubDiff K m w r 1 le_rfl hr (f₀ ⊗ₜ[K] exteriorPower.ιMulti K 1 fun _ ↦ Pi.single i 1))) = _
        rw [ksDiff_succ K (by omega : 0 < r)]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero, pow_zero, one_smul, koszulSubZeroEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul, exteriorPower.zeroEquiv_ιMulti, one_smul]
        exact Subtype.ext <| by rw [ksMul_add1 K (by omega : 0 < r), ksAdd1_ksSub1]
    · rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; apply Subtype.ext
      induction x using TensorProduct.inductionOn with
      | tmul f ω =>
        have hlin : ((polyHom K (quotProj K m w)).toLinearMap.comp ((PolyDeg K (Fin (m + w)) r).subtype.comp ((koszulSubZeroEquiv K m w r).toLinearMap.comp ((koszulSubDiff K m w r 1 le_rfl hr).comp (TensorProduct.mk K _ _ f))))) = 0 := by
          apply exteriorPower.linearMap_ext; intro v; simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.zero_apply, AlgHom.toLinearMap_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
          rw [show koszulSubDiff K m w r 1 le_rfl hr _ = koszulSubCongr K (Nat.add_sub_cancel 0 1) (koszulSubDiff K m w r 1 le_rfl hr _) from rfl, ksDiff_succ K (by omega : 0 < r)]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero, pow_zero, one_smul, koszulSubZeroEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul, exteriorPower.zeroEquiv_ιMulti, one_smul]
          change polyHom K (quotProj K m w) (f.1 * (linForm K (Fin (m + w)) (subIncl K m w (v 0))).1) = 0
          rw [map_mul, polyHom_linForm, show quotProj K m w (subIncl K m w (v 0)) = 0 from funext fun j ↦ by simp [quotProj, subIncl], map_zero, Submodule.coe_zero, mul_zero]
        exact LinearMap.congr_fun hlin ω
      | add _ _ hu hv => simp [map_add, hu, hv]
  have hker_mid : ∀ b (hb : 1 ≤ b) (hbr : b < r), LinearMap.ker (koszulSubDiff K m w r b hb (le_of_lt hbr)) =
      LinearMap.range ((koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp (koszulSubDiff K m w r (b + 1) (by omega) hbr)) := fun b hb hbr ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    apply le_antisymm
    · intro x hx; rw [LinearMap.mem_ker] at hx; refine ⟨ksHomotopy K m w r (k + 1) hbr x, ?_⟩
      let F : Module.End K (KoszulSubTerm K m w r (k + 1)) :=
        ((koszulSubCongr K (Nat.add_sub_cancel (k + 1) 1)).toLinearMap.comp ((koszulSubDiff K m w r (k + 2) (Nat.succ_pos _) hbr).comp (ksHomotopy K m w r (k + 1) hbr))) +
        ((ksHomotopy K m w r k (by omega)).comp ((koszulSubCongr K (Nat.add_sub_cancel k 1)).toLinearMap.comp (koszulSubDiff K m w r (k + 1) hb (le_of_lt hbr))))
      have hF : F = LinearMap.id := (ksBasis K m w r (k + 1)).ext fun ⟨α, S⟩ ↦ by
        simp only [F, LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
        have hne := ksSupp_nonempty α S; let i₀ := (ksSupp α S).min' hne
        by_cases hmem : i₀ ∈ S.1
        · rw [show ksHomotopy K m w r (k + 1) hbr (ksBasis K m w r (k + 1) (α, S)) = 0 by simp only [ksHomotopy, Basis.constr_basis, hne, ↓reduceDIte, hmem], map_zero, map_zero, zero_add]
          exact ksHomotopy_diff_of_mem K (by omega) α S hne hmem
        · have hpos := ksMdeg_pos_of_notMem α S hne hmem
          rw [show ksHomotopy K m w r (k + 1) hbr (ksBasis K m w r (k + 1) (α, S)) = _ by simp only [ksHomotopy, Basis.constr_basis, hne, ↓reduceDIte, hmem], ksDiff_succ K hbr, Fin.sum_univ_succ, ksDiff_basis K (by omega) α S, map_sum]
          have h0 : ((-1 : K) ^ (0 : Fin (k + 2)).1) • (⟨(polyDegMul K (Fin (m + w)) (r - (k + 2)) 1 (polyDegBasis K (Fin (m + w)) (r - (k + 2)) (ksSub1 hbr α i₀ hpos)) (φ (Pi.single i₀ 1))).1, _⟩ ⊗ₜ[K]
              exteriorPower.ιMulti K (k + 1) ((Fin.cons (Pi.single i₀ (1 : K)) (fun t ↦ Pi.single (ksEmb S t) 1)) ∘ (0 : Fin (k + 2)).succAbove)) = ksBasis K m w r (k + 1) (α, S) := by
            simp only [Fin.val_zero, pow_zero, one_smul, show ksBasis K m w r (k + 1) (α, S) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ α S, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
            exact congrArg₂ (· ⊗ₜ[K] ·) (Subtype.ext <| by rw [ksMul_add1 K hbr, ksAdd1_ksSub1]) (congrArg _ (funext fun t ↦ by simp [Fin.succAbove_zero]))
          rw [h0, add_assoc]; convert add_zero _ using 2; rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hne' : (ksSupp (ksAdd1 (by omega) α (ksEmb S t)) (ksErase S t)).Nonempty := (ksSupp_add1_erase (by omega) α S t).symm ▸ hne
          have hmin' : (ksSupp (ksAdd1 (by omega) α (ksEmb S t)) (ksErase S t)).min' hne' = i₀ := finset_min'_congr (ksSupp_add1_erase (by omega) α S t) hne' hne
          have hnot' : i₀ ∉ (ksErase S t).1 := fun h ↦ hmem (Finset.mem_of_mem_erase h)
          simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Fin.cons_succ, map_smul, ksHomotopy, Basis.constr_basis, hne', ↓reduceDIte, hmin' ▸ hnot']
          rw [neg_add_eq_zero]; congr 1; refine congrArg₂ (· ⊗ₜ[K] ·) (Subtype.ext ?_) ?_
          · rw [ksMul_add1 K hbr]; refine congrArg (fun β ↦ (polyDegBasis K (Fin (m + w)) (r - (k + 1)) β).1) (Subtype.ext <| funext fun j ↦ Fin.ext ?_)
            dsimp only [ksAdd1, ksSub1]; rw [hmin']; have hne_it : i₀ ≠ ksEmb S t := fun h ↦ hmem (h ▸ ksEmb_mem S t)
            split_ifs with h1 h2 <;> [exact absurd (Fin.ext (by simpa using congrArg Fin.val (h1.symm.trans h2))) hne_it; omega; omega; rfl]
          · rw [hmin']; congr 1; funext s; cases s using Fin.cases with | zero => simp [Fin.succAbove_succ] | succ s' => simp [Fin.succAbove_succ, orderEmb_ksErase]
      have h1 := LinearMap.congr_fun hF x; simp only [F, LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply, hx, map_zero, add_zero] at h1; exact h1
    · rintro _ ⟨y, rfl⟩; rw [LinearMap.mem_ker]; apply (koszulSubCongr K (Nat.add_sub_cancel k 1)).injective; rw [map_zero]
      induction y using TensorProduct.inductionOn with
      | tmul f ω =>
        have hlin : ((koszulSubCongr K (Nat.add_sub_cancel k 1)).toLinearMap.comp ((koszulSubDiff K m w r (k + 1) hb (le_of_lt hbr)).comp ((koszulSubCongr K (Nat.add_sub_cancel (k + 1) 1)).toLinearMap.comp ((koszulSubDiff K m w r (k + 2) (by omega) hbr).comp (TensorProduct.mk K _ _ f))))) = 0 := by
          apply exteriorPower.linearMap_ext; intro v; simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.zero_apply, LinearEquiv.coe_coe]
          rw [ksDiff_succ K hbr f v, map_sum, map_sum]
          have hterm : ∀ t : Fin (k + 2), koszulSubCongr K (Nat.add_sub_cancel k 1) (koszulSubDiff K m w r (k + 1) hb (le_of_lt hbr) (((-1 : K) ^ t.1) • (⟨(polyDegMul K (Fin (m + w)) (r - (k + 2)) 1 f (φ (v t))).1, _⟩ ⊗ₜ[K] exteriorPower.ιMulti K (k + 1) (v ∘ t.succAbove)))) =
              ((-1 : K) ^ t.1) • ∑ j : Fin (k + 1), ((-1 : K) ^ j.1) • (⟨(polyDegMul K (Fin (m + w)) (r - (k + 2) + 1) 1 (polyDegMul K (Fin (m + w)) (r - (k + 2)) 1 f (φ (v t))) (φ (v (t.succAbove j)))).1, by convert (polyDegMul K (Fin (m + w)) (r - (k + 2) + 1) 1 _ _).2 using 2; omega⟩ ⊗ₜ[K] exteriorPower.ιMulti K k ((v ∘ t.succAbove) ∘ j.succAbove)) := fun t ↦ by rw [map_smul, map_smul, ksDiff_succ K (by omega)]; rfl
          rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
          let eP := LinearEquiv.ofEq (PolyDeg K (Fin (m + w)) (r - (k + 2) + 1 + 1)) (PolyDeg K (Fin (m + w)) (r - k)) (congrArg (MvPolynomial.homogeneousSubmodule (Fin (m + w)) K) (by omega))
          simpa only [LinearMap.comp_apply, LinearMap.zero_apply, koszulDiff_tmul_ιMulti, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply, map_zero] using
            congrArg (TensorProduct.map eP.toLinearMap (LinearMap.id : Module.End K (⋀[K]^k (Fin m → K)))) (LinearMap.congr_fun (koszulDiff_sq K φ (r - (k + 2)) k) (f ⊗ₜ[K] exteriorPower.ιMulti K (k + 2) v))
        exact LinearMap.congr_fun hlin ω
      | add _ _ hu hv => simp [map_add, hu, hv]
  have hker_top : LinearMap.ker (koszulSubDiff K m w r r hr le_rfl) = ⊥ := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
    rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    let F : Module.End K (KoszulSubTerm K m w (k + 1) (k + 1)) :=
      (ksHomotopy K m w (k + 1) k (Nat.lt_succ_self k)).comp ((koszulSubCongr K (Nat.add_sub_cancel k 1)).toLinearMap.comp (koszulSubDiff K m w (k + 1) (k + 1) hr le_rfl))
    have hF : F = LinearMap.id := (ksBasis K m w (k + 1) (k + 1)).ext fun ⟨α, S⟩ ↦ by
      simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
      have hne := ksSupp_nonempty α S
      have hα0 : ∀ t, (α.1 t).1 = 0 := fun t ↦ Nat.eq_zero_of_le_zero (by have := Finset.single_le_sum (f := fun l ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t); rw [α.2, Nat.sub_self] at this; exact this)
      exact ksHomotopy_diff_of_mem K (Nat.lt_succ_self k) α S hne (by have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2; simp only [ksMdeg, hα0] at hm; by_contra h; simp [h] at hm)
    have h1 := LinearMap.congr_fun hF x; simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply, hx, map_zero] at h1; exact h1.symm
  exact ⟨hequiv_diff, hequiv_quot, hsurj, hker_quot, hker_mid, hker_top⟩
end KoszulSec
end
end JordanCore
