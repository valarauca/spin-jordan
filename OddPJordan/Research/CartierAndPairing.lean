module

public import JordanCore.Basic
public import JordanCore.Exterior
public import JordanCore.PolySym
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # OddPJordan.Research.CartierAndPairing
Degree-`p` strand Koszul/Cartier bicomplex, elementary move `sdim` change, canonical filtration
quotient pairing, defect telescoping, `E = Λ(κ, d)`-module decomposition, degree-`0` Cartier
additivity, and the `c < p` reduction `χ(J_c) = sdim S^p(J_c) - (-1)^{c-1}`. -/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable (K : Type*) [Field K]

/-! ### PolySym / Exterior / Unipotent Bridges -/

private abbrev Strand (p d b : ℕ) : Type _ := KoszulSubTerm K d 0 p b
private abbrev PolyIdx (d n : ℕ) : Type _ := {α : Fin d → Fin (n + 1) // ∑ i : Fin d, (α i).1 = n}

private lemma subIncl_zero (d : ℕ) (v : Fin d → K) : subIncl K d 0 v = v :=
  funext fun i ↦ by simp [subIncl, i.2]

private lemma linForm_single_val (d : ℕ) (j : Fin d) :
    (linForm K (Fin d) (Pi.single j (1 : K))).1 = MvPolynomial.X j := by
  simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Pi.single_eq_of_ne hlj])
    (fun h ↦ absurd (Finset.mem_univ j) h)]; simp

private lemma pderiv_linForm (d : ℕ) (j : Fin d) (v : Fin d → K) :
    MvPolynomial.pderiv j (linForm K (Fin d) v).1 = MvPolynomial.C (v j) := by
  simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [MvPolynomial.C_eq_smul_one]

private lemma polyDeg_fin0_subsingleton {p : ℕ} (hp : 1 ≤ p) :
    Subsingleton (PolyDeg K (Fin 0) p) := ⟨fun f g ↦ Subtype.ext <| MvPolynomial.ext _ _ fun m ↦ by
  have h0 : ∀ h : PolyDeg K (Fin 0) p, h.1.coeff m = 0 := fun h ↦ by
    by_contra hne
    have hwt := h.2 hne
    have hzero : Finsupp.weight 1 m = 0 := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
    omega
  rw [h0 f, h0 g]⟩

private lemma isUnipotent_polyDegAct (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    {u : Module.End K (Fin d → K)} (hu : IsUnipotent u) (n : ℕ) :
    IsUnipotent (polyDegAct K u n) := by
  obtain ⟨e, he⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p u).mp hu
  rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
  exact ⟨e, by rw [← polyDegAct_pow, he, polyDegAct_one]⟩

private lemma isUnipotent_restrict {M : Type*} [AddCommGroup M] [Module K M]
    {f : Module.End K M} (hf : IsUnipotent f) {S : Submodule K M} (hS : ∀ x ∈ S, f x ∈ S) :
    IsUnipotent (f.restrict hS) := by
  obtain ⟨k, hk⟩ := hf
  have hpow : ∀ n (x : S), (((f.restrict hS - 1) ^ n) x).1 = ((f - 1) ^ n) x.1 := fun n ↦ by
    induction n with | zero => intro _; rfl | succ n ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; exact ih _
  exact ⟨k, LinearMap.ext fun x ↦ Subtype.ext <| by rw [hpow, hk]; rfl⟩

private lemma isUnipotent_mapQ {M : Type*} [AddCommGroup M] [Module K M]
    {f : Module.End K M} (hf : IsUnipotent f) {S : Submodule K M} (hS : ∀ x ∈ S, f x ∈ S) :
    IsUnipotent (Submodule.mapQ S S f hS) := by
  obtain ⟨k, hk⟩ := hf
  have hpow : ∀ n (x : M), ((Submodule.mapQ S S f hS - 1) ^ n) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (((f - 1) ^ n) x) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
  refine ⟨k, LinearMap.ext fun q ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
  rw [hpow, hk]; rfl

private noncomputable def quotProdEquivProdQuot {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : Submodule K M) (Q : Submodule K N) :
    ((M × N) ⧸ P.prod Q) ≃ₗ[K] (M ⧸ P) × (N ⧸ Q) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (P.prod Q) (LinearMap.prodMap P.mkQ Q.mkQ) fun ⟨_, _⟩ hab ↦ by
      rw [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero]
      exact ⟨(Submodule.Quotient.mk_eq_zero P).mpr hab.1, (Submodule.Quotient.mk_eq_zero Q).mpr hab.2⟩)
    ⟨by rw [injective_iff_map_eq_zero]; intro q hq
        rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨a, b⟩, rfl⟩
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_prod]
        exact ⟨(Submodule.Quotient.mk_eq_zero P).mp (congrArg Prod.fst hq),
          (Submodule.Quotient.mk_eq_zero Q).mp (congrArg Prod.snd hq)⟩,
     by rintro ⟨q₁, q₂⟩; rcases Submodule.Quotient.mk_surjective _ q₁ with ⟨a, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ q₂ with ⟨b, rfl⟩
        exact ⟨Submodule.Quotient.mk (a, b), rfl⟩⟩

private noncomputable def quotEquivOfMap {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (P : Submodule K M) (Q : Submodule K N)
    (e : M ≃ₗ[K] N) (hmap : P.map e.toLinearMap = Q) : (M ⧸ P) ≃ₗ[K] (N ⧸ Q) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ P (Q.mkQ.comp e.toLinearMap) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hmap]
      exact ⟨x, hx, rfl⟩)
    ⟨by rw [injective_iff_map_eq_zero]; intro q hq
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        rw [Submodule.Quotient.mk_eq_zero]
        have hmem : e x ∈ P.map e.toLinearMap := hmap.symm ▸ (Submodule.Quotient.mk_eq_zero Q).mp hq
        rcases hmem with ⟨y, hy, hyx⟩; exact e.injective hyx ▸ hy,
     by intro q; rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
        exact ⟨Submodule.Quotient.mk (e.symm y), by simp⟩⟩

/-! ### Strand Operators, Bicomplex Identities, and Cartier Homotopy -/

private noncomputable def strandPderiv (p d b : ℕ) (j : Fin d) :
    PolyDeg K (Fin d) (p - b) →ₗ[K] PolyDeg K (Fin d) (p - (b + 1)) :=
  ((MvPolynomial.pderiv j).toLinearMap.comp (PolyDeg K (Fin d) (p - b)).subtype).codRestrict
    (PolyDeg K (Fin d) (p - (b + 1))) fun f ↦ by
    change (MvPolynomial.pderiv j f.1).IsHomogeneous (p - (b + 1))
    rw [f.1.as_sum, map_sum]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    rw [MvPolynomial.pderiv_monomial]
    by_cases hmj : m j = 0
    · simp [hmj, MvPolynomial.isHomogeneous_zero]
    · refine MvPolynomial.isHomogeneous_monomial (R := K) _ ?_
      have hsum : ∑ i : Fin d, m i = p - b := by
        have hwt := f.2 (MvPolynomial.mem_support_iff.mp hm)
        rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      have hsub : ∑ i : Fin d, (m i - if j = i then 1 else 0) = (∑ i : Fin d, m i) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase (s := Finset.univ) (f := m) (Finset.mem_univ j),
          Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.ne_of_mem_erase hi).symm]]
        simp only [↓reduceIte]; omega
      rw [hsub, hsum]; omega

private noncomputable def strandWedgeE (d b : ℕ) (j : Fin d) :
    (⋀[K]^b (Fin d → K)) →ₗ[K] (⋀[K]^(b + 1) (Fin d → K)) :=
  (extCastEquiv (Nat.add_comm 1 b)).toLinearMap.comp
    ((exteriorPower.wedge K (Fin d → K) 1 b) (exteriorPower.ιMulti K 1 fun _ ↦ Pi.single j 1))

private noncomputable def strandDiffAux (p d b : ℕ) :
    Strand K p d b →ₗ[K] Strand K p d (b + 1) :=
  ∑ j : Fin d, TensorProduct.map (strandPderiv K p d b j) (strandWedgeE K d b j)

private noncomputable def strandTAux (p d b : ℕ) (hbp : b < p) : Module.End K (Strand K p d b) :=
  (koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
    ((koszulSubDiff K d 0 p (b + 1) (Nat.succ_pos b) hbp).comp (strandDiffAux K p d b))

private lemma strandWedgeE_ιMulti (d b : ℕ) (j : Fin d) (v : Fin b → Fin d → K) :
    strandWedgeE K d b j (exteriorPower.ιMulti K b v) =
      exteriorPower.ιMulti K (b + 1) (Fin.cons (Pi.single j 1) v) := by
  simp only [strandWedgeE, LinearMap.comp_apply, LinearEquiv.coe_coe, exteriorPower.wedge_ιMulti,
    extCastEquiv_ιMulti]
  congr 1; funext t
  refine Fin.cases (by simp [Fin.append, Fin.addCases]) (fun i ↦ ?_) t
  change Fin.append (fun _ : Fin 1 ↦ Pi.single j 1) v ⟨i.1 + 1, by omega⟩ = v i
  simp [Fin.append, Fin.addCases, show ¬ i.1 + 1 < 1 by omega]

private lemma strandWedgeE_anticomm (d b : ℕ) (i j : Fin d) (ω : ⋀[K]^b (Fin d → K)) :
    strandWedgeE K d (b + 1) i (strandWedgeE K d b j ω) =
      -strandWedgeE K d (b + 1) j (strandWedgeE K d b i ω) := by
  have hlin : (strandWedgeE K d (b + 1) i).comp (strandWedgeE K d b j) =
      -((strandWedgeE K d (b + 1) j).comp (strandWedgeE K d b i)) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      strandWedgeE_ιMulti]
    have hperm : Fin.cons (Pi.single i (1 : K)) (Fin.cons (Pi.single j 1) v) =
        (Fin.cons (Pi.single j 1) (Fin.cons (Pi.single i 1) v)) ∘ Equiv.swap (0 : Fin (b + 2)) 1 :=
      funext <| Fin.cases (by simp) fun s ↦ Fin.cases (by simp) (fun r ↦ by
        simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h ↦ by have := congrArg Fin.val h; simp at this)]) s
    rw [hperm, (exteriorPower.ιMulti K (b + 2)).map_perm, Equiv.Perm.sign_swap (Fin.zero_ne_one (n := b))]; simp
  exact LinearMap.congr_fun hlin ω

private lemma pderiv_polyAct {d : ℕ} (u : Module.End K (Fin d → K)) (j : Fin d)
    (f : MvPolynomial (Fin d) K) :
    MvPolynomial.pderiv j (polyAct K u f) =
      ∑ k : Fin d, u (Pi.single k 1) j • polyAct K u (MvPolynomial.pderiv k f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hC : polyAct K u (MvPolynomial.C a) = MvPolynomial.C a := by simp [polyAct, polyHom, MvPolynomial.algebraMap_eq]
    rw [hC, MvPolynomial.pderiv_C]; simp
  | add _ _ ihf ihg =>
    rw [map_add, map_add, ihf, ihg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, map_add, smul_add]
  | mul_X f m ih =>
    rw [map_mul, MvPolynomial.pderiv_mul, ih, Finset.sum_mul]
    have hXm : MvPolynomial.pderiv j (polyAct K u (MvPolynomial.X m)) = MvPolynomial.C (u (Pi.single m 1) j) := by
      rw [← linForm_single_val K d m, polyAct_linForm, pderiv_linForm]
    have hrhs : ∀ k : Fin d, polyAct K u (MvPolynomial.pderiv k (f * MvPolynomial.X m)) =
        polyAct K u (MvPolynomial.pderiv k f) * polyAct K u (MvPolynomial.X m) +
          (if k = m then polyAct K u f else 0) := fun k ↦ by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul]
      by_cases hkm : k = m <;> simp [hkm]
    rw [hXm]; simp_rw [hrhs, smul_add, Finset.sum_add_distrib, smul_mul_assoc]; congr 1
    rw [Finset.sum_eq_single m (fun _ _ hkm ↦ by simp [hkm]) (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp [mul_comm, MvPolynomial.C_mul']

private lemma strandDiffAux_equivariant (p d b : ℕ) (u : Module.End K (Fin d → K))
    (x : Strand K p d b) :
    strandDiffAux K p d b (koszulSubAct K u u p b x) =
      koszulSubAct K u u p (b + 1) (strandDiffAux K p d b x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f ω =>
    have hlin : ((strandDiffAux K p d b).comp ((koszulSubAct K u u p b).comp (TensorProduct.mk K _ _ f))) =
        ((koszulSubAct K u u p (b + 1)).comp ((strandDiffAux K p d b).comp (TensorProduct.mk K _ _ f))) := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
        koszulSubAct, strandDiffAux, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul,
        map_sum, exteriorPower.map_apply_ιMulti, strandWedgeE_ιMulti]
      have hpd : ∀ j : Fin d, strandPderiv K p d b j (polyDegAct K u (p - b) f) =
          ∑ k : Fin d, u (Pi.single k 1) j • polyDegAct K u (p - (b + 1)) (strandPderiv K p d b k f) := fun j ↦
        Subtype.ext <| by rw [AddSubmonoidClass.coe_finsetSum]; simpa using pderiv_polyAct K u j f.1
      simp_rw [hpd, TensorProduct.sum_tmul, TensorProduct.smul_tmul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← TensorProduct.tmul_sum]; congr 1
      have hcons : (u ∘ Fin.cons (Pi.single k 1) v) =
          Function.update (Fin.cons (α := fun _ ↦ Fin d → K) (u (Pi.single k 1)) (u ∘ v)) 0
            (∑ j : Fin d, u (Pi.single k 1) j • Pi.single j 1) :=
        funext <| Fin.cases (funext fun l ↦ by simp [Finset.sum_apply, Pi.single_apply]) (fun _ ↦ by simp)
      rw [hcons, (exteriorPower.ιMulti K (b + 1)).map_update_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(exteriorPower.ιMulti K (b + 1)).map_update_smul]
      congr 2; exact funext <| Fin.cases (by simp) (fun _ ↦ by simp)
    exact LinearMap.congr_fun hlin ω
  | add _ _ hx hy => simp [map_add, hx, hy]

private lemma strandDiffAux_sq (p d b : ℕ) :
    (strandDiffAux K p d (b + 1)).comp (strandDiffAux K p d b) = 0 := by
  apply TensorProduct.ext'; intro f ω
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, strandDiffAux, LinearMap.coe_sum,
    Finset.sum_apply, TensorProduct.map_tmul, map_sum]
  let term (i j : Fin d) : Strand K p d (b + 2) :=
    strandPderiv K p d (b + 1) i (strandPderiv K p d b j f) ⊗ₜ[K]
      strandWedgeE K d (b + 1) i (strandWedgeE K d b j ω)
  have hanti : ∀ i j, term i j = -term j i := fun i j ↦ by
    dsimp [term]; rw [show strandPderiv K p d (b + 1) i (strandPderiv K p d b j f) =
      strandPderiv K p d (b + 1) j (strandPderiv K p d b i f) from Subtype.ext (MvPolynomial.pderiv_comm i j f.1),
      strandWedgeE_anticomm, TensorProduct.tmul_neg]
  have hdiag : ∀ i, term i i = 0 := fun i ↦ by
    have hlin : (strandWedgeE K d (b + 1) i).comp (strandWedgeE K d b i) = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.zero_apply, strandWedgeE_ιMulti]
      exact (exteriorPower.ιMulti K (b + 2)).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (Fin.zero_ne_one (n := b))
    simp [term, LinearMap.congr_fun hlin ω]
  change ∑ j : Fin d, ∑ i : Fin d, term i j = 0; rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin d × Fin d ↦ q.1 < q.2),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun q : Fin d × Fin d ↦ ¬ q.1 < q.2)
      (fun q : Fin d × Fin d ↦ q.2 < q.1)]
  have h3 : ∑ q ∈ (Finset.univ.filter fun q : Fin d × Fin d ↦ ¬ q.1 < q.2).filter (fun q ↦ ¬ q.2 < q.1),
      term q.2 q.1 = 0 := Finset.sum_eq_zero fun q hq ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [le_antisymm (not_lt.mp hq.2) (not_lt.mp hq.1), hdiag]
  have hswap : ∑ q ∈ (Finset.univ.filter fun q : Fin d × Fin d ↦ ¬ q.1 < q.2).filter (fun q ↦ q.2 < q.1),
      term q.2 q.1 = -(∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d ↦ q.1 < q.2), term q.2 q.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q _ ↦ (q.2, q.1))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        not_lt_of_gt (Finset.mem_filter.mp hq).2⟩, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      (fun q _ ↦ hanti q.2 q.1)
  rw [h3, add_zero, hswap, add_neg_cancel]

private lemma euler_pderiv_sum (d n : ℕ) (f : PolyDeg K (Fin d) n) :
    ∑ j : Fin d, MvPolynomial.pderiv j f.1 * MvPolynomial.X j = (n : K) • f.1 := by
  conv_lhs => rw [f.1.as_sum]
  conv_rhs => rw [f.1.as_sum]
  rw [Finset.smul_sum]; simp_rw [map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsum : ∑ j : Fin d, m j = n := by
    have hwt := f.2 (MvPolynomial.mem_support_iff.mp hm)
    rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp
  have hterm : ∀ j : Fin d, MvPolynomial.pderiv j (MvPolynomial.monomial m (f.1.coeff m)) * MvPolynomial.X j =
      (m j : K) • MvPolynomial.monomial m (f.1.coeff m) := fun j ↦ by
    rw [MvPolynomial.pderiv_monomial]
    by_cases hmj : m j = 0
    · simp [hmj]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_comm (f.1.coeff m)]
      congr 1; ext i; by_cases hij : j = i <;> [· subst hij; simp; omega; simp [Finsupp.single_eq_of_ne (Ne.symm hij)]]
  simp_rw [hterm, ← Finset.sum_smul, ← Nat.cast_sum, hsum]

private lemma ιMulti_cons_succAbove {M : Type*} [AddCommGroup M] [Module K M] {r : ℕ}
    (v : Fin (r + 1) → M) (i : Fin (r + 1)) :
    exteriorPower.ιMulti K (r + 1) (Fin.cons (v i) (v ∘ i.succAbove)) =
      ((-1 : K) ^ i.1) • exteriorPower.ιMulti K (r + 1) v := by
  have hi : 0 + i.1 < r + 1 := by omega
  let σ : Equiv.Perm (Fin (r + 1)) := (finShiftCycle 0 i.1 hi)⁻¹
  have hperm : Fin.cons (v i) (v ∘ i.succAbove) = v ∘ σ := funext <| Fin.cases
    (congrArg v <| (finShiftCycle 0 i.1 hi).injective <| by
      change finShiftCycle 0 i.1 hi i = finShiftCycle 0 i.1 hi ((finShiftCycle 0 i.1 hi).symm 0)
      rw [Equiv.apply_symm_apply]; exact Fin.ext (by simpa using finShiftCycle_apply 0 i.1 hi i))
    fun s ↦ congrArg v <| (finShiftCycle 0 i.1 hi).injective <| by
      change finShiftCycle 0 i.1 hi (i.succAbove s) = finShiftCycle 0 i.1 hi ((finShiftCycle 0 i.1 hi).symm s.succ)
      rw [Equiv.apply_symm_apply]; apply Fin.ext; have ha := finShiftCycle_apply 0 i.1 hi (i.succAbove s)
      by_cases hsi : s.1 < i.1
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by change s.1 < i.1; exact hsi)] at ha ⊢; simpa [hsi] using ha
      · rw [Fin.succAbove_of_le_castSucc _ _ (by change i.1 ≤ s.1; omega)] at ha ⊢
        simpa [show ¬ s.1 + 1 < i.1 by omega, show s.1 + 1 ≠ i.1 by omega] using ha
  rw [hperm, (exteriorPower.ιMulti K (r + 1)).map_perm, map_inv, Int.units_inv_eq_self,
    Units.smul_def, finShiftCycle_sign, ← Int.cast_smul_eq_zsmul K]; simp

private lemma sum_smul_ιMulti_cons_succAbove {d r : ℕ} (v : Fin (r + 1) → Fin d → K) (i : Fin (r + 1)) :
    ∑ j : Fin d, v i j • exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) (v ∘ i.succAbove)) =
      ((-1 : K) ^ i.1) • exteriorPower.ιMulti K (r + 1) v := by
  have hupd : Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove) =
      Function.update (Fin.cons (α := fun _ ↦ Fin d → K) (v i) (v ∘ i.succAbove)) 0
        (∑ j : Fin d, v i j • Pi.single j 1) :=
    funext <| Fin.cases (funext fun l ↦ by simp [Finset.sum_apply, Pi.single_apply]) (fun _ ↦ by simp)
  rw [← ιMulti_cons_succAbove K v i, hupd, (exteriorPower.ιMulti K (r + 1)).map_update_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(exteriorPower.ιMulti K (r + 1)).map_update_smul]
  congr 2; exact funext <| Fin.cases (by simp) (fun _ ↦ by simp)

private lemma strandKappa_tmul_ιMulti_succ (p d b : ℕ) (hbp : b < p)
    (f : PolyDeg K (Fin d) (p - (b + 1))) (v : Fin (b + 1) → Fin d → K) :
    koszulSubCongr K (Nat.add_sub_cancel b 1)
      (koszulSubDiff K d 0 p (b + 1) (Nat.succ_pos b) hbp (f ⊗ₜ[K] exteriorPower.ιMulti K (b + 1) v)) =
      ∑ i : Fin (b + 1), ((-1 : K) ^ i.1) •
        ((⟨f.1 * (linForm K (Fin d) (v i)).1, by
            have h := f.2.mul (linForm K (Fin d) (v i)).2
            rwa [show p - (b + 1) + 1 = p - b by omega] at h⟩ : PolyDeg K (Fin d) (p - b)) ⊗ₜ[K]
          exteriorPower.ιMulti K b (v ∘ i.succAbove)) := by
  simp only [koszulSubDiff, koszulSubCongr, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_coe, extCastEquiv_ιMulti, koszulDiff_tmul_ιMulti,
    map_sum, map_smul, subIncl_zero]
  rfl

private lemma strandDiff_comp_strandKappa_add_eq_zero_aux (p d : ℕ) [Fact p.Prime] [CharP K p] :
    (koszulSubDiff K d 0 p 1 le_rfl (Fact.out : p.Prime).pos).comp (strandDiffAux K p d 0) = 0 ∧
    (∀ b (hb : 1 ≤ b) (hbp : b < p),
      ((koszulSubCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
          ((strandDiffAux K p d (b - 1)).comp (koszulSubDiff K d 0 p b hb (le_of_lt hbp)))) +
        strandTAux K p d b hbp = 0) ∧
    (strandDiffAux K p d (p - 1)).comp (koszulSubDiff K d 0 p p (Fact.out : p.Prime).pos le_rfl) = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, ?_⟩
  · apply TensorProduct.ext'; intro f ω
    have hL : ((koszulSubDiff K d 0 p 1 le_rfl hp_pos).comp (strandDiffAux K p d 0)).comp
        (TensorProduct.mk K _ _ f) = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
        LinearMap.zero_apply, strandDiffAux, LinearMap.coe_sum, Finset.sum_apply, map_sum,
        TensorProduct.map_tmul, strandWedgeE_ιMulti]
      have hterm : ∀ j : Fin d, koszulSubDiff K d 0 p 1 le_rfl hp_pos
          (strandPderiv K p d 0 j f ⊗ₜ[K] exteriorPower.ιMulti K 1 (Fin.cons (Pi.single j 1) v)) =
          (⟨(strandPderiv K p d 0 j f).1 * MvPolynomial.X j, by
            have h := (strandPderiv K p d 0 j f).2.mul (MvPolynomial.isHomogeneous_X K j)
            rwa [Nat.sub_add_cancel hp_pos] at h⟩ : PolyDeg K (Fin d) p) ⊗ₜ[K] exteriorPower.ιMulti K 0 v := fun j ↦ by
        have h := strandKappa_tmul_ιMulti_succ K p d 0 hp_pos (strandPderiv K p d 0 j f) (Fin.cons (Pi.single j 1) v)
        simp only [koszulSubCongr, LinearEquiv.refl_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero,
          one_smul, Fin.cons_zero, linForm_single_val] at h
        exact h.trans (congrArg₂ (· ⊗ₜ[K] ·) rfl (congrArg _ (funext fun t ↦ t.elim0)))
      simp_rw [hterm, ← TensorProduct.sum_tmul]
      have h0 : (∑ j : Fin d, (⟨(strandPderiv K p d 0 j f).1 * MvPolynomial.X j, by
          have h := (strandPderiv K p d 0 j f).2.mul (MvPolynomial.isHomogeneous_X K j)
          rwa [Nat.sub_add_cancel hp_pos] at h⟩ : PolyDeg K (Fin d) p)) = 0 := Subtype.ext <| by
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        change ∑ j : Fin d, MvPolynomial.pderiv j f.1 * MvPolynomial.X j = 0
        rw [euler_pderiv_sum K d p f, CharP.cast_eq_zero K p, zero_smul]
      rw [h0, TensorProduct.zero_tmul]
    exact LinearMap.congr_fun hL ω
  · intro b hb hbp; obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    apply TensorProduct.ext'; intro f ω
    have hL : (((koszulSubCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp
          ((strandDiffAux K p d r).comp (koszulSubDiff K d 0 p (r + 1) hb (le_of_lt hbp)))) +
        strandTAux K p d (r + 1) hbp).comp (TensorProduct.mk K _ _ f) = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.mk_apply, LinearMap.zero_apply, strandTAux]
      change strandDiffAux K p d r (koszulSubCongr K (Nat.add_sub_cancel r 1)
          (koszulSubDiff K d 0 p (r + 1) hb (le_of_lt hbp) (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v))) + _ = 0
      rw [strandKappa_tmul_ιMulti_succ K p d r (le_of_lt hbp), map_sum]
      simp_rw [map_smul, strandDiffAux, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul,
        map_sum, strandWedgeE_ιMulti, strandKappa_tmul_ιMulti_succ K p d (r + 1) hbp]
      have hterm1 : ∀ (i : Fin (r + 1)) (j : Fin d),
          strandPderiv K p d r j ⟨f.1 * (linForm K (Fin d) (v i)).1, by
              have h := f.2.mul (linForm K (Fin d) (v i)).2; rwa [show p - (r + 1) + 1 = p - r by omega] at h⟩ =
            ⟨(strandPderiv K p d (r + 1) j f).1 * (linForm K (Fin d) (v i)).1, by
              have h := (strandPderiv K p d (r + 1) j f).2.mul (linForm K (Fin d) (v i)).2
              rwa [show p - (r + 2) + 1 = p - (r + 1) by omega] at h⟩ + v i j • f := fun i j ↦ Subtype.ext <| by
        change MvPolynomial.pderiv j (f.1 * (linForm K (Fin d) (v i)).1) = _
        rw [MvPolynomial.pderiv_mul, pderiv_linForm, mul_comm, MvPolynomial.C_mul']
      simp_rw [hterm1, TensorProduct.add_tmul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
      have hT_exp : ∑ j : Fin d, ∑ i : Fin (r + 2), ((-1 : K) ^ i.1) •
          ((⟨(strandPderiv K p d (r + 1) j f).1 * (linForm K (Fin d) (Fin.cons (Pi.single j 1) v i)).1, by
              have h := (strandPderiv K p d (r + 1) j f).2.mul (linForm K (Fin d) _).2
              rwa [show p - (r + 2) + 1 = p - (r + 1) by omega] at h⟩ : PolyDeg K (Fin d) (p - (r + 1))) ⊗ₜ[K]
            exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) v ∘ i.succAbove)) =
          ((p - (r + 1) : ℕ) : K) • (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v) -
          ∑ i : Fin (r + 1), ∑ j : Fin d, ((-1 : K) ^ i.1) •
            ((⟨(strandPderiv K p d (r + 1) j f).1 * (linForm K (Fin d) (v i)).1, by
              have h := (strandPderiv K p d (r + 1) j f).2.mul (linForm K (Fin d) (v i)).2
              rwa [show p - (r + 2) + 1 = p - (r + 1) by omega] at h⟩ : PolyDeg K (Fin d) (p - (r + 1))) ⊗ₜ[K]
              exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) := by
        conv_lhs => arg 2; ext j; rw [Fin.sum_univ_succ]
        rw [Finset.sum_add_distrib, sub_eq_add_neg]; congr 1
        · simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
          have hc0 : ∀ j : Fin d, Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1) v ∘ (0 : Fin (r + 2)).succAbove = v :=
            fun _ ↦ funext fun _ ↦ rfl
          simp_rw [hc0, ← TensorProduct.sum_tmul, TensorProduct.smul_tmul']
          congr 1; apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
          change ∑ j : Fin d, MvPolynomial.pderiv j f.1 * (linForm K (Fin d) (Pi.single j 1)).1 = _
          simp_rw [linForm_single_val]; exact euler_pderiv_sum K d (p - (r + 1)) f
        · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Fin.cons_succ]
          congr 2; congr 1; exact congrArg _ (funext <| Fin.cases rfl fun s ↦ by simp [Fin.succ_succAbove_succ])
      have hterm2 : ∑ i : Fin (r + 1), ∑ j : Fin d, ((-1 : K) ^ i.1) •
          ((v i j • f) ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) (Fin.cons (Pi.single j 1) (v ∘ i.succAbove))) =
          ((r + 1 : ℕ) : K) • (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v) := by
        have hinner : ∀ i : Fin (r + 1), _ = f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v := fun i ↦ by
          simp_rw [TensorProduct.smul_tmul, ← Finset.smul_sum, ← TensorProduct.tmul_sum,
            sum_smul_ιMulti_cons_succAbove K v i, TensorProduct.tmul_smul, smul_smul, ← pow_add,
            ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K]
      rw [hT_exp, hterm2, show ∀ x y z : Strand K p d (r + 1), x + y + (z - x) = y + z from fun _ _ _ ↦ by abel,
        ← add_smul, ← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hbp), CharP.cast_eq_zero K p, zero_smul]
    exact LinearMap.congr_fun hL ω
  · obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp_pos).symm⟩
    apply TensorProduct.ext'; intro f ω
    have hL : ((strandDiffAux K p d (p - 1)).comp (koszulSubDiff K d 0 p p hp_pos le_rfl)).comp
        (TensorProduct.mk K _ _ f) = 0 := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.zero_apply]
      apply (koszulSubCongr K (Nat.sub_add_cancel hp_pos)).injective; rw [map_zero]
      subst hr
      change strandDiffAux K (r + 1) d r (koszulSubCongr K (Nat.add_sub_cancel r 1)
        (koszulSubDiff K d 0 (r + 1) (r + 1) (by omega) le_rfl (f ⊗ₜ[K] exteriorPower.ιMulti K (r + 1) v))) = 0
      rw [strandKappa_tmul_ιMulti_succ K (r + 1) d r (Nat.lt_succ_self r), map_sum]
      simp_rw [map_smul, strandDiffAux, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul,
        strandWedgeE_ιMulti, Finset.smul_sum]
      have hpd : ∀ (i : Fin (r + 1)) (j : Fin d), strandPderiv K (r + 1) d r j
          ⟨f.1 * (linForm K (Fin d) (v i)).1, by simpa using f.2.mul (linForm K (Fin d) (v i)).2⟩ = v i j • f :=
        fun i j ↦ Subtype.ext <| by
          obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.C y = f.1 := by simpa using f.2
          change MvPolynomial.pderiv j (f.1 * (linForm K (Fin d) (v i)).1) = v i j • f.1
          rw [MvPolynomial.pderiv_mul, ← hy, MvPolynomial.pderiv_C, zero_mul, zero_add,
            pderiv_linForm, mul_comm, MvPolynomial.C_mul']
      simp_rw [hpd, TensorProduct.smul_tmul, ← Finset.smul_sum, ← TensorProduct.tmul_sum,
        sum_smul_ιMulti_cons_succAbove K v, TensorProduct.tmul_smul, smul_smul, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K (r + 1), zero_smul]
    exact LinearMap.congr_fun hL ω

private noncomputable def strandBasis (p d b : ℕ) :
    Basis (PolyIdx d (p - b) × Set.powersetCard (Fin d) b) K (Strand K p d b) :=
  (polyDegBasis K (Fin d) (p - b)).tensorProduct ((Pi.basisFun K (Fin d)).exteriorPower b)

private def strandMultiDeg {p d b : ℕ} (α : PolyIdx d (p - b)) (S : Set.powersetCard (Fin d) b) (i : Fin d) : ℕ :=
  (α.1 i).1 + if i ∈ S.1 then 1 else 0

private lemma sum_strandMultiDeg {p d b : ℕ} (hbp : b ≤ p) (α : PolyIdx d (p - b))
    (S : Set.powersetCard (Fin d) b) : ∑ i : Fin d, strandMultiDeg α S i = p := by
  simp only [strandMultiDeg, Finset.sum_add_distrib, α.2, Finset.sum_boole, Nat.cast_id]
  rw [show Finset.univ.filter (fun i : Fin d ↦ i ∈ S.1) = S.1 from by ext i; simp, S.2]; omega

private def strandSubOne {p d b : ℕ} (hbp : b < p) (α : PolyIdx d (p - b)) (j : Fin d) (hj : 0 < (α.1 j).1) :
    PolyIdx d (p - (b + 1)) :=
  ⟨fun i ↦ ⟨(α.1 i).1 - if i = j then 1 else 0, by
      by_cases hi : i = j
      · subst hi; simp only [↓reduceIte]
        have := Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        rw [α.2] at this; omega
      · simp only [hi, ↓reduceIte, Nat.sub_zero]
        have h1 : (α.1 i).1 + (α.1 j).1 ≤ ∑ l : Fin d, (α.1 l).1 := by
          rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ (α.1 l).1) _ (Finset.mem_univ j), add_comm]
          have := Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩); omega
        rw [α.2] at h1; omega⟩, by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]]
    have htot := α.2; rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin d ↦ (α.1 i).1)
      (Finset.mem_univ j)] at htot; simp only [↓reduceIte]; omega⟩

private lemma pderiv_polyDegBasis_mul_X {d n : ℕ} (α : PolyIdx d n) (j : Fin d) :
    MvPolynomial.pderiv j (polyDegBasis K (Fin d) n α).1 * MvPolynomial.X j =
      ((α.1 j).1 : K) • (polyDegBasis K (Fin d) n α).1 := by
  rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]
  by_cases h0 : (α.1 j).1 = 0
  · simp [h0]
  · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    congr 1; ext i; by_cases hij : j = i
    · subst hij; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same, Finsupp.equivFunOnFinite_symm_apply_apply]; omega
    · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]

private lemma extContract_strandWedgeE_zero (d : ℕ) (j₀ j : Fin d) (ω : ⋀[K]^0 (Fin d → K)) :
    extContract (LinearMap.proj j₀) 0 (strandWedgeE K d 0 j ω) = if j = j₀ then ω else 0 := by
  have hL : (extContract (LinearMap.proj j₀) 0).comp (strandWedgeE K d 0 j) =
      if j = j₀ then LinearMap.id else 0 := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, strandWedgeE_ιMulti,
      extContract_ιMulti, LinearMap.proj_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul,
      Fin.cons_zero, show Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1) v ∘ (0 : Fin 1).succAbove = v
        from funext fun t ↦ t.elim0]
    by_cases h : j = j₀ <;> simp [h]
  have := LinearMap.congr_fun hL ω; by_cases h : j = j₀ <;> simpa [h] using this

private lemma extContract_strandWedgeE_succ (d r : ℕ) (j₀ j : Fin d) (ω : ⋀[K]^(r + 1) (Fin d → K)) :
    extContract (LinearMap.proj j₀) (r + 1) (strandWedgeE K d (r + 1) j ω) =
      (if j = j₀ then ω else 0) - strandWedgeE K d r j (extContract (LinearMap.proj j₀) r ω) := by
  have hL : (extContract (LinearMap.proj j₀) (r + 1)).comp (strandWedgeE K d (r + 1) j) =
      (if j = j₀ then LinearMap.id else 0) - (strandWedgeE K d r j).comp (extContract (LinearMap.proj j₀) r) := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      strandWedgeE_ιMulti, extContract_ιMulti, LinearMap.proj_apply, Fin.sum_univ_succ, map_sum,
      map_smul, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
    rw [show Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1) v ∘ (0 : Fin (r + 2)).succAbove = v from rfl,
      sub_eq_add_neg]; congr 1
    · by_cases h : j = j₀ <;> simp [h]
    · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ, show (-1 : K) ^ t.1 * -1 * v t j₀ = -((-1 : K) ^ t.1 * v t j₀) by ring, neg_smul]
      congr 2; congr 1; exact funext <| Fin.cases rfl fun s ↦ by simp [Fin.succ_succAbove_succ]
  have := LinearMap.congr_fun hL ω; by_cases h : j = j₀ <;> simpa [h] using this

private lemma strandWedgeE_extContract_extBasis {d r : ℕ} (j₀ : Fin d)
    (S : Set.powersetCard (Fin d) (r + 1)) :
    strandWedgeE K d r j₀ (extContract (LinearMap.proj j₀) r ((Pi.basisFun K (Fin d)).exteriorPower (r + 1) S)) =
      if j₀ ∈ S.1 then (Pi.basisFun K (Fin d)).exteriorPower (r + 1) S else 0 := by
  let eS := Set.powersetCard.ofFinEmbEquiv.symm S
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, extContract_ιMulti, map_sum]
  by_cases hmem : j₀ ∈ S.1
  · simp only [hmem, ↓reduceIte]
    obtain ⟨t₀, ht₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S j₀).mpr hmem
    rw [Finset.sum_eq_single t₀]
    · simp only [Function.comp_apply, Pi.basisFun_apply, LinearMap.proj_apply, ht₀, Pi.single_eq_same,
        mul_one, map_smul, strandWedgeE_ιMulti]
      rw [show Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j₀ 1) ((Pi.basisFun K (Fin d) ∘ eS) ∘ t₀.succAbove) =
        Fin.cons ((Pi.basisFun K (Fin d) ∘ eS) t₀) ((Pi.basisFun K (Fin d) ∘ eS) ∘ t₀.succAbove) from
        funext <| Fin.cases (by simp [eS, ht₀, Pi.basisFun_apply]) (fun _ ↦ rfl),
        ιMulti_cons_succAbove K (Pi.basisFun K (Fin d) ∘ eS) t₀, smul_smul, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_smul]
    · intro t _ hne
      have hne' : eS t ≠ j₀ := fun h ↦ hne (eS.injective (h.trans ht₀.symm))
      simp [Pi.basisFun_apply, Pi.single_eq_of_ne hne'.symm]
    · intro h; exact absurd (Finset.mem_univ t₀) h
  · simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hm : eS t ∈ S.1 := by rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact Finset.orderEmbOfFin_mem S.1 S.2 t
    simp [Pi.basisFun_apply, Pi.single_eq_of_ne (show j₀ ≠ eS t from fun h ↦ hmem (h ▸ hm))]

private noncomputable def strandDiffContractStep (p d r : ℕ) (hrp : r < p) (j₀ : Fin d) :
    Strand K p d (r + 1) →ₗ[K] Strand K p d r :=
  let mulX : PolyDeg K (Fin d) (p - (r + 1)) →ₗ[K] PolyDeg K (Fin d) (p - r) :=
    (LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
      (show p - (r + 1) + 1 = p - r by omega))).toLinearMap.comp
      ((polyDegMul K (Fin d) (p - (r + 1)) 1).flip ⟨MvPolynomial.X j₀, MvPolynomial.isHomogeneous_X K j₀⟩)
  TensorProduct.map mulX (extContract (LinearMap.proj j₀) r)

private lemma strandDiff_anticomm_contractStep (p d : ℕ) (j₀ : Fin d) :
    (∀ (hp : 0 < p) (α : PolyIdx d (p - 0)) (S : Set.powersetCard (Fin d) 0),
      strandDiffContractStep K p d 0 hp j₀ (strandDiffAux K p d 0 (strandBasis K p d 0 (α, S))) =
        ((strandMultiDeg α S j₀ : ℕ) : K) • strandBasis K p d 0 (α, S)) ∧
    (∀ (r : ℕ) (hrp : r + 1 < p) (α : PolyIdx d (p - (r + 1))) (S : Set.powersetCard (Fin d) (r + 1)),
      strandDiffAux K p d r (strandDiffContractStep K p d r (by omega) j₀ (strandBasis K p d (r + 1) (α, S))) +
      strandDiffContractStep K p d (r + 1) hrp j₀ (strandDiffAux K p d (r + 1) (strandBasis K p d (r + 1) (α, S))) =
        ((strandMultiDeg α S j₀ : ℕ) : K) • strandBasis K p d (r + 1) (α, S)) ∧
    (∀ (hp : 1 ≤ p) (α : PolyIdx d (p - p)) (S : Set.powersetCard (Fin d) p),
      koszulSubCongr K (Nat.sub_add_cancel hp)
        (strandDiffAux K p d (p - 1) (strandDiffContractStep K p d (p - 1) (by omega) j₀
          ((koszulSubCongr K (Nat.sub_add_cancel hp).symm) (strandBasis K p d p (α, S))))) =
        ((strandMultiDeg α S j₀ : ℕ) : K) • strandBasis K p d p (α, S)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp α S
    have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp S.2
    rw [show strandBasis K p d 0 (α, S) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ α S,
      strandDiffAux, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    simp only [TensorProduct.map_tmul, strandDiffContractStep, extContract_strandWedgeE_zero]
    rw [Finset.sum_eq_single j₀ (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp only [↓reduceIte, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply, TensorProduct.smul_tmul']
    congr 1; apply Subtype.ext; rw [SetLike.val_smul, show strandMultiDeg α S j₀ = (α.1 j₀).1 by simp [strandMultiDeg, hS0]]
    exact pderiv_polyDegBasis_mul_X K α j₀
  · intro r hrp α S
    rw [show strandBasis K p d (r + 1) (α, S) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ α S]
    simp only [strandDiffAux, strandDiffContractStep, LinearMap.coe_sum, Finset.sum_apply,
      TensorProduct.map_tmul, LinearMap.comp_apply, map_sum, extContract_strandWedgeE_succ,
      TensorProduct.tmul_sub, Finset.sum_sub_distrib]
    have hfirst : ∀ j : Fin d, strandPderiv K p d r j
          ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
            (show p - (r + 1) + 1 = p - r by omega))).toLinearMap
            ((polyDegMul K (Fin d) (p - (r + 1)) 1).flip ⟨MvPolynomial.X j₀, MvPolynomial.isHomogeneous_X K j₀⟩
              (polyDegBasis K (Fin d) (p - (r + 1)) α))) =
        ((LinearEquiv.ofEq _ _ (congrArg (MvPolynomial.homogeneousSubmodule (Fin d) K)
            (show p - (r + 2) + 1 = p - (r + 1) by omega))).toLinearMap
            ((polyDegMul K (Fin d) (p - (r + 2)) 1).flip ⟨MvPolynomial.X j₀, MvPolynomial.isHomogeneous_X K j₀⟩
              (strandPderiv K p d (r + 1) j (polyDegBasis K (Fin d) (p - (r + 1)) α)))) +
          (if j = j₀ then polyDegBasis K (Fin d) (p - (r + 1)) α else 0) := fun j ↦ Subtype.ext <| by
      change MvPolynomial.pderiv j ((polyDegBasis K (Fin d) (p - (r + 1)) α).1 * MvPolynomial.X j₀) =
        MvPolynomial.pderiv j (polyDegBasis K (Fin d) (p - (r + 1)) α).1 * MvPolynomial.X j₀ + _
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]; by_cases h : j = j₀ <;> simp [h]
    simp_rw [hfirst, TensorProduct.add_tmul, Finset.sum_add_distrib]
    have hd1 : ∑ j : Fin d, (if j = j₀ then polyDegBasis K (Fin d) (p - (r + 1)) α else 0) ⊗ₜ[K]
        strandWedgeE K d r j (extContract (LinearMap.proj j₀) r ((Pi.basisFun K (Fin d)).exteriorPower (r + 1) S)) =
        (if j₀ ∈ S.1 then (1 : K) else 0) • (polyDegBasis K (Fin d) (p - (r + 1)) α ⊗ₜ[K]
          (Pi.basisFun K (Fin d)).exteriorPower (r + 1) S) := by
      rw [Finset.sum_eq_single j₀ (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp only [↓reduceIte, strandWedgeE_extContract_extBasis]; split_ifs <;> simp
    have hd2 : ∑ j : Fin d, ((LinearEquiv.ofEq _ _ _).toLinearMap ((polyDegMul K (Fin d) (p - (r + 2)) 1).flip
          ⟨MvPolynomial.X j₀, MvPolynomial.isHomogeneous_X K j₀⟩
          (strandPderiv K p d (r + 1) j (polyDegBasis K (Fin d) (p - (r + 1)) α)))) ⊗ₜ[K]
          (if j = j₀ then (Pi.basisFun K (Fin d)).exteriorPower (r + 1) S else 0) =
        ((α.1 j₀).1 : K) • (polyDegBasis K (Fin d) (p - (r + 1)) α ⊗ₜ[K]
          (Pi.basisFun K (Fin d)).exteriorPower (r + 1) S) := by
      rw [Finset.sum_eq_single j₀ (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp only [↓reduceIte, TensorProduct.smul_tmul']; congr 1; apply Subtype.ext
      rw [SetLike.val_smul]; exact pderiv_polyDegBasis_mul_X K α j₀
    rw [hd1, hd2, show ∀ a b c : Strand K p d (r + 1), (a + b) + (c - a) = c + b from fun _ _ _ ↦ by abel,
      ← add_smul]; congr 1; simp only [strandMultiDeg, Nat.cast_add]; split_ifs <;> simp
  · intro hp α S; obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
    have hα0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ by
      have := Finset.single_le_sum (f := fun j : Fin d ↦ (α.1 j).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hs := α.2; simp at hs; omega
    have hα1 : (polyDegBasis K (Fin d) (r + 1 - (r + 1)) α).1 = 1 := by
      rw [polyDegBasis_val, show (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α.1 i).1) = 0 from
        Finsupp.ext fun i ↦ by simp [hα0 i]]; rfl
    change strandDiffAux K (r + 1) d r (strandDiffContractStep K (r + 1) d r (Nat.lt_succ_self r) j₀
      (strandBasis K (r + 1) d (r + 1) (α, S))) = _
    rw [show strandBasis K (r + 1) d (r + 1) (α, S) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ α S]
    simp only [strandDiffAux, strandDiffContractStep, LinearMap.coe_sum, Finset.sum_apply,
      TensorProduct.map_tmul, LinearMap.comp_apply]
    have hpd : ∀ j : Fin d, strandPderiv K (r + 1) d r j
        ((LinearEquiv.ofEq _ _ _).toLinearMap ((polyDegMul K (Fin d) (r + 1 - (r + 1)) 1).flip
          ⟨MvPolynomial.X j₀, MvPolynomial.isHomogeneous_X K j₀⟩ (polyDegBasis K (Fin d) (r + 1 - (r + 1)) α))) =
        if j = j₀ then polyDegBasis K (Fin d) (r + 1 - (r + 1)) α else 0 := fun j ↦ Subtype.ext <| by
      change MvPolynomial.pderiv j ((polyDegBasis K (Fin d) (r + 1 - (r + 1)) α).1 * MvPolynomial.X j₀) = _
      rw [hα1, one_mul, MvPolynomial.pderiv_X]; by_cases h : j = j₀ <;> [· subst h; simp [hα1]; simp [h]]
    simp_rw [hpd]; rw [Finset.sum_eq_single j₀ (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp only [↓reduceIte, strandWedgeE_extContract_extBasis, strandMultiDeg, hα0, zero_add]
    split_ifs <;> simp

private noncomputable def strandDiffHomotopy (p d r : ℕ) [Fact p.Prime] [CharP K p] (hrp : r < p) :
    Strand K p d (r + 1) →ₗ[K] Strand K p d r :=
  (strandBasis K p d (r + 1)).constr K fun ⟨α, S⟩ ↦
    let A := Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p
    if hA : A.Nonempty then
      ((strandMultiDeg α S (A.min' hA) : K)⁻¹) •
        strandDiffContractStep K p d r hrp (A.min' hA) (strandBasis K p d (r + 1) (α, S))
    else 0

private lemma strandDiff_homotopy_eq (p d : ℕ) [Fact p.Prime] [CharP K p] :
    (∀ (α : PolyIdx d (p - 0)) (S : Set.powersetCard (Fin d) 0),
      (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty →
      strandDiffHomotopy K p d 0 (Fact.out : p.Prime).pos (strandDiffAux K p d 0 (strandBasis K p d 0 (α, S))) =
        strandBasis K p d 0 (α, S)) ∧
    (∀ (r : ℕ) (hrp : r + 1 < p) (α : PolyIdx d (p - (r + 1))) (S : Set.powersetCard (Fin d) (r + 1)),
      (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty →
      strandDiffAux K p d r (strandDiffHomotopy K p d r (by omega) (strandBasis K p d (r + 1) (α, S))) +
      strandDiffHomotopy K p d (r + 1) hrp (strandDiffAux K p d (r + 1) (strandBasis K p d (r + 1) (α, S))) =
        strandBasis K p d (r + 1) (α, S)) ∧
    (∀ (α : PolyIdx d (p - p)) (S : Set.powersetCard (Fin d) p),
      koszulSubCongr K (Nat.sub_add_cancel (Fact.out : p.Prime).pos)
        (strandDiffAux K p d (p - 1) (strandDiffHomotopy K p d (p - 1) (by have := (Fact.out : p.Prime).pos; omega)
          ((koszulSubCongr K (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm) (strandBasis K p d p (α, S))))) =
        strandBasis K p d p (α, S)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcast_ne : ∀ m : ℕ, 0 < m → m < p → (m : K) ≠ 0 := fun m hm1 hm2 h0 ↦ by
    have := Nat.le_of_dvd hm1 ((CharP.cast_eq_zero_iff K p m).mp h0); omega
  have hdiff_on_basis : ∀ (b : ℕ) (hbp : b < p) (α : PolyIdx d (p - b)) (S : Set.powersetCard (Fin d) b)
      (hA : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty),
      let j₀ := (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).min' hA
      strandDiffHomotopy K p d b hbp (strandDiffAux K p d b (strandBasis K p d b (α, S))) =
        ((strandMultiDeg α S j₀ : K)⁻¹) • strandDiffContractStep K p d b hbp j₀ (strandDiffAux K p d b (strandBasis K p d b (α, S))) := by
    intro b hbp α S hA j₀
    rw [show strandBasis K p d b (α, S) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ α S,
      strandDiffAux, LinearMap.coe_sum, Finset.sum_apply, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [TensorProduct.map_tmul]
    by_cases hαj : (α.1 j).1 = 0
    · have h0 : strandPderiv K p d b j (polyDegBasis K (Fin d) (p - b) α) = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv j _ = 0; rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]; simp [hαj]
      rw [h0, TensorProduct.zero_tmul, map_zero, map_zero, smul_zero]
    · by_cases hjS : j ∈ S.1
      · have hw0 : strandWedgeE K d b j ((Pi.basisFun K (Fin d)).exteriorPower b S) = 0 := by
          obtain ⟨t₀, ht₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S j).mpr hjS
          rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti]
          exact (exteriorPower.ιMulti K (b + 1)).map_eq_zero_of_eq _ (i := 0) (j := t₀.succ)
            (by simp [Pi.basisFun_apply, ht₀]) (Fin.succ_ne_zero t₀).symm
        rw [hw0, TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
      · let α' := strandSubOne hbp α j (Nat.pos_of_ne_zero hαj)
        have hpd_eq : strandPderiv K p d b j (polyDegBasis K (Fin d) (p - b) α) =
            ((α.1 j).1 : K) • polyDegBasis K (Fin d) (p - (b + 1)) α' := Subtype.ext <| by
          change MvPolynomial.pderiv j _ = _; rw [SetLike.val_smul, polyDegBasis_val, polyDegBasis_val,
            MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_one]
          congr 1; ext i; simp [Finsupp.single_apply, eq_comm, α', strandSubOne]
        let S' : Set.powersetCard (Fin d) (b + 1) := ⟨insert j S.1, by rw [Finset.card_insert_of_notMem hjS, S.2]⟩
        let eS' := Set.powersetCard.ofFinEmbEquiv.symm S'
        obtain ⟨t₀, ht₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S' j).mpr (Finset.mem_insert_self j S.1)
        have hw_eq : strandWedgeE K d b j ((Pi.basisFun K (Fin d)).exteriorPower b S) =
            ((-1 : K) ^ t₀.1) • (Pi.basisFun K (Fin d)).exteriorPower (b + 1) S' := by
          have hord := Finset.orderEmbOfFin_unique (s := S.1) S.2
            (fun r ↦ by
              have hm : eS' (t₀.succAbove r) ∈ insert j S.1 := by
                rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact Finset.orderEmbOfFin_mem S'.1 S'.2 _
              exact (Finset.mem_insert.mp hm).resolve_left fun h ↦ t₀.succAbove_ne r (eS'.injective (h.trans ht₀.symm)))
            (eS'.strictMono.comp (Fin.strictMono_succAbove t₀))
          have hcons : Fin.cons (α := fun _ ↦ Fin d → K) (Pi.single j 1)
              (Pi.basisFun K (Fin d) ∘ Set.powersetCard.ofFinEmbEquiv.symm S) =
              Fin.cons ((Pi.basisFun K (Fin d) ∘ eS') t₀) ((Pi.basisFun K (Fin d) ∘ eS') ∘ t₀.succAbove) :=
            funext <| Fin.cases (by simp [eS', ht₀, Pi.basisFun_apply]) fun r ↦ by
              simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, ← congrFun hord r]
          rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti, hcons,
            ιMulti_cons_succAbove K (Pi.basisFun K (Fin d) ∘ eS') t₀, exteriorPower.basis_apply,
            exteriorPower.ιMulti_family]
        rw [hpd_eq, hw_eq, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
          map_smul, map_smul, ← Basis.tensorProduct_apply]
        have hμ_same : ∀ i : Fin d, strandMultiDeg α' S' i = strandMultiDeg α S i := fun i ↦ by
          simp only [strandMultiDeg, α', strandSubOne, S', Finset.mem_insert]
          by_cases hij : i = j <;> [· subst hij; simp [hjS]; omega; simp [hij]]
        have hA_eq : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α' S' i ∧ strandMultiDeg α' S' i < p) =
            (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p) := by
          ext i; simp [hμ_same i]
        have hA' : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α' S' i ∧ strandMultiDeg α' S' i < p).Nonempty :=
          hA_eq.symm ▸ hA
        change strandDiffHomotopy K p d b hbp (strandBasis K p d (b + 1) (α', S')) = _ → _
        all_goals (try rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hA', ↓reduceDIte])
        have hj0 : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α' S' i ∧ strandMultiDeg α' S' i < p).min' hA' = j₀ := by
          congr 1
        rw [hj0, hμ_same j₀, smul_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro α S hA
    have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hA)).2
    rw [hdiff_on_basis 0 hp_pos α S hA, (strandDiff_anticomm_contractStep K p d _).1 hp_pos α S,
      smul_smul, inv_mul_cancel₀ (hcast_ne _ hm.1 hm.2), one_smul]
  · intro r hrp α S hA
    have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hA)).2
    rw [hdiff_on_basis (r + 1) hrp α S hA,
      show strandDiffHomotopy K p d r (by omega) (strandBasis K p d (r + 1) (α, S)) = _ by
        rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hA, ↓reduceDIte],
      map_smul, ← smul_add, (strandDiff_anticomm_contractStep K p d _).2.1 r hrp α S,
      smul_smul, inv_mul_cancel₀ (hcast_ne _ hm.1 hm.2), one_smul]
  · intro α S
    have hα0 : ∀ i : Fin d, (α.1 i).1 = 0 := fun i ↦ by
      have := Finset.single_le_sum (f := fun j : Fin d ↦ (α.1 j).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hs := α.2; simp at hs; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [S.2]; omega : 0 < S.1.card)
    have hA : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp only [strandMultiDeg, hα0 i, zero_add, hi, ↓reduceIte]; omega⟩⟩
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp_pos).symm⟩
    have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hA)).2
    change strandDiffAux K (m + 1) d m (strandDiffHomotopy K (m + 1) d m (Nat.lt_succ_self m)
      (strandBasis K (m + 1) d (m + 1) (α, S))) = _
    rw [show strandDiffHomotopy K (m + 1) d m (Nat.lt_succ_self m) (strandBasis K (m + 1) d (m + 1) (α, S)) = _ by
      rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hA, ↓reduceDIte], map_smul]
    have hstep := (strandDiff_anticomm_contractStep K (m + 1) d _).2.2 hp_pos α S
    change strandDiffAux K (m + 1) d m (strandDiffContractStep K (m + 1) d m (Nat.lt_succ_self m) _
      (strandBasis K (m + 1) d (m + 1) (α, S))) = _ at hstep
    rw [hstep, smul_smul, inv_mul_cancel₀ (hcast_ne _ hm.1 hm.2), one_smul]

private lemma degPStrand0_equiv_polyDeg (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (u : Module.End K (Fin d → K)) :
    ∃ e : Strand K p d 0 ≃ₗ[K] PolyDeg K (Fin d) p,
      (∀ x, e (koszulSubAct K u u p 0 x) = polyDegAct K u p (e x)) ∧
      (LinearMap.ker (strandDiffAux K p d 0)).map e.toLinearMap = purePSubmodule K (Fin d) p ∧
      finrank K (purePSubmodule K (Fin d) p) = d := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let e := koszulSubZeroEquiv K d 0 p
  have he_equiv : ∀ x, e (koszulSubAct K u u p 0 x) = polyDegAct K u p (e x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul f ω =>
      simp only [e, koszulSubZeroEquiv, koszulSubAct, LinearEquiv.trans_apply, TensorProduct.map_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul,
        show exteriorPower.map 0 u = LinearMap.id from by simpa [extMap] using extMap_zero (K := K) u,
        LinearMap.id_apply, map_smul]
    | add _ _ hx hy => simp [map_add, hx, hy]
  let pureX (j : Fin d) : PolyDeg K (Fin d) p :=
    ⟨MvPolynomial.X j ^ p, by simpa using (MvPolynomial.isHomogeneous_X K j).pow p⟩
  have hpure_le : purePSubmodule K (Fin d) p ≤ (LinearMap.ker (strandDiffAux K p d 0)).map e.toLinearMap := by
    rw [purePSubmodule, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    refine ⟨pureX j ⊗ₜ[K] (exteriorPower.zeroEquiv K (Fin d → K)).symm 1, ?_, by
      simp [e, koszulSubZeroEquiv, pureX]⟩
    rw [LinearMap.mem_ker, strandDiffAux, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hpd0 : strandPderiv K p d 0 l (pureX j) = 0 := Subtype.ext <| by
      change MvPolynomial.pderiv l (MvPolynomial.X j ^ p) = 0
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]
    simp [TensorProduct.map_tmul, hpd0]
  have hpure_fin : finrank K (purePSubmodule K (Fin d) p) = d := by
    have hli : LinearIndependent K pureX := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
      have hcoeff := congrArg (fun f : PolyDeg K (Fin d) p ↦ f.1.coeff (Finsupp.single j p)) hc
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, MvPolynomial.coeff_sum] at hcoeff
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by
        have hne : Finsupp.single l p ≠ Finsupp.single j p := fun h ↦ by
          have := congrArg (fun m : Fin d →₀ ℕ ↦ m l) h; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hlj] at this; omega
        simp [pureX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, hne])
        (fun h ↦ absurd (Finset.mem_univ j) h)] at hcoeff
      simpa [pureX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] using hcoeff
    rw [purePSubmodule, finrank_span_eq_card hli, Fintype.card_fin]
  have hker_le : (LinearMap.ker (strandDiffAux K p d 0)).map e.toLinearMap ≤ purePSubmodule K (Fin d) p := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← (strandBasis K p d 0).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun ⟨α, S⟩ _ ↦ ?_; rw [map_smul]
    by_cases hA : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty
    · have h0 : (strandBasis K p d 0).repr x (α, S) = 0 := by
        have hhd := congrArg (strandDiffHomotopy K p d 0 hp0) (LinearMap.mem_ker.mp hx)
        rw [map_zero, ← (strandBasis K p d 0).sum_repr x, map_sum, map_sum] at hhd
        have hcoord := congrArg (fun z ↦ (strandBasis K p d 0).repr z (α, S)) hhd
        rw [map_zero, map_sum] at hcoord
        rw [Finset.sum_eq_single (α, S)] at hcoord
        · rw [map_smul, map_smul, map_smul, (strandDiff_homotopy_eq K p d).1 α S hA, Basis.repr_self,
            Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord; exact hcoord
        · rintro ⟨β, T⟩ _ hne; rw [map_smul, map_smul, map_smul]
          by_cases hB : (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg β T i ∧ strandMultiDeg β T i < p).Nonempty
          · rw [(strandDiff_homotopy_eq K p d).1 β T hB, Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
          · have hβ0 : strandDiffAux K p d 0 (strandBasis K p d 0 (β, T)) = 0 := by
              rw [show strandBasis K p d 0 (β, T) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ β T,
                strandDiffAux, LinearMap.coe_sum, Finset.sum_apply]
              refine Finset.sum_eq_zero fun l _ ↦ ?_; simp only [TensorProduct.map_tmul]
              have h0p : (β.1 l).1 = 0 ∨ (β.1 l).1 = p := by
                have hle : (β.1 l).1 ≤ p := by
                  have := Finset.single_le_sum (f := fun i : Fin d ↦ (β.1 i).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
                  simpa [β.2] using this
                by_contra hn; push Not at hn
                exact hB ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, by
                  simp [strandMultiDeg, Finset.card_eq_zero.mp T.2]; omega⟩⟩
              have hp0' : strandPderiv K p d 0 l (polyDegBasis K (Fin d) (p - 0) β) = 0 := Subtype.ext <| by
                change MvPolynomial.pderiv l _ = 0; rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]
                rcases h0p with h | h <;> simp [h]
              rw [hp0', TensorProduct.zero_tmul]
            rw [hβ0, map_zero, map_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, zero_smul]; exact zero_mem _
    · have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp S.2
      have h0p : ∀ i : Fin d, (α.1 i).1 = 0 ∨ (α.1 i).1 = p := fun i ↦ by
        have hle : (α.1 i).1 ≤ p := by
          have := Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          simpa [α.2] using this
        by_contra hn; push Not at hn
        exact hA ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [strandMultiDeg, hS0]; omega⟩⟩
      obtain ⟨j, hj⟩ : ∃ j : Fin d, (α.1 j).1 = p := by
        by_contra hall; push Not at hall
        have hs := α.2; simp only [Nat.sub_zero] at hs
        have hz : ∑ i : Fin d, (α.1 i).1 = 0 := Finset.sum_eq_zero fun i _ ↦ (h0p i).resolve_right (hall i)
        omega
      have hEq : polyDegBasis K (Fin d) (p - 0) α = pureX j := Subtype.ext <| by
        rw [polyDegBasis_val, show pureX j = ⟨MvPolynomial.X j ^ p, _⟩ from rfl, MvPolynomial.X_pow_eq_monomial]
        congr 1; ext i; by_cases hij : i = j
        · subst hij; simp [hj]
        · have hs := α.2; simp only [Nat.sub_zero] at hs
          rw [← Finset.add_sum_erase (f := fun l : Fin d ↦ (α.1 l).1) _ (Finset.mem_univ j), hj] at hs
          have hle := Finset.single_le_sum (f := fun l : Fin d ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
          simp [Finsupp.single_eq_of_ne (Ne.symm hij)]; omega
      refine Submodule.smul_mem _ _ ?_
      rw [show strandBasis K p d 0 (α, S) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ α S, hEq]
      simp only [e, koszulSubZeroEquiv, LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, TensorProduct.rid_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨e, he_equiv, le_antisymm hker_le hpure_le, hpure_fin⟩

/-! ### Abstract Graded Cartier Operations & Equivariant Quotient Isomorphisms -/

private structure GradedCartierOps {N : ℕ → Type*} [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)]
    [∀ b, FiniteDimensional K (N b)] (p c : ℕ) where
  hp2 : 2 ≤ p
  d : ∀ b, N b →ₗ[K] N (b + 1)
  κ : ∀ b, N (b + 1) →ₗ[K] N b
  d_zero_ge : ∀ b, p ≤ b → d b = 0
  κ_zero_ge : ∀ b, p ≤ b → κ b = 0
  κ_sq : ∀ b, (κ b).comp (κ (b + 1)) = 0
  d_sq : ∀ b, (d (b + 1)).comp (d b) = 0
  anticomm : ∀ b, (d b).comp (κ b) + (κ (b + 1)).comp (d (b + 1)) = 0
  T0_zero : (κ 0).comp (d 0) = 0
  κ0_surj : Function.Surjective (κ 0)
  κ_exact : ∀ b, b < p → LinearMap.ker (κ b) = LinearMap.range (κ (b + 1))
  d_H0 : finrank K (LinearMap.ker (d 0)) = c
  d_exact_ge2 : ∀ b, 1 ≤ b → b + 1 ≤ p → LinearMap.ker (d (b + 1)) = LinearMap.range (d b)

section GradedCartierSection
variable {K} {N : ℕ → Type*} [∀ b, AddCommGroup (N b)] [∀ b, Module K (N b)]
  [∀ b, FiniteDimensional K (N b)] {p c : ℕ} (G : GradedCartierOps K (N := N) p c)

private def GradedCartierOps.T (b : ℕ) : Module.End K (N b) := (G.κ b).comp (G.d b)
private def GradedCartierOps.I (b : ℕ) : Submodule K (N b) := LinearMap.range (G.T b)
private def GradedCartierOps.Ksub (b : ℕ) : Submodule K (N b) := LinearMap.ker (G.T b)
private def GradedCartierOps.Ssub : ∀ b : ℕ, Submodule K (N b)
  | 0 => LinearMap.range (G.κ 0)
  | b + 1 => LinearMap.range (G.κ (b + 1)) ⊔ LinearMap.range (G.d b)
private def GradedCartierOps.EW (W : ∀ b, Submodule K (N b)) : ∀ b : ℕ, Submodule K (N b)
  | 0 => (W 1).map (G.κ 0)
  | b + 1 => W (b + 1) ⊔ (W (b + 2)).map (G.κ (b + 1)) ⊔ (W b).map (G.d b) ⊔ (W (b + 1)).map (G.T (b + 1))

private lemma GradedCartierOps.d_comp_κ (b : ℕ) (x : N (b + 1)) : G.d b (G.κ b x) = -G.T (b + 1) x :=
  eq_neg_of_add_eq_zero_left (by simpa using LinearMap.congr_fun (G.anticomm b) x)
private lemma GradedCartierOps.T_comp_d (b : ℕ) (x : N b) : G.T (b + 1) (G.d b x) = 0 := by
  rw [GradedCartierOps.T, LinearMap.comp_apply, LinearMap.congr_fun (G.d_sq b) x, map_zero]
private lemma GradedCartierOps.d_comp_T (b : ℕ) (x : N b) : G.d b (G.T b x) = 0 := by
  rw [GradedCartierOps.T, LinearMap.comp_apply, G.d_comp_κ, G.T_comp_d, neg_zero]
private lemma GradedCartierOps.κ_comp_T (b : ℕ) (x : N (b + 1)) : G.κ b (G.T (b + 1) x) = 0 :=
  LinearMap.congr_fun (G.κ_sq b) (G.d (b + 1) x)
private lemma GradedCartierOps.T_comp_κ (b : ℕ) (x : N (b + 1)) : G.T b (G.κ b x) = 0 := by
  rw [GradedCartierOps.T, LinearMap.comp_apply, G.d_comp_κ, map_neg, G.κ_comp_T, neg_zero]
private lemma GradedCartierOps.T_sq (b : ℕ) (x : N b) : G.T b (G.T b x) = 0 := by
  rw [GradedCartierOps.T, LinearMap.comp_apply, G.d_comp_T, map_zero]

private lemma GradedCartierOps.EW_mem (W : ∀ b, Submodule K (N b)) (b : ℕ) (x : N (b + 1)) :
    x ∈ G.EW W (b + 1) ↔ ∃ w0 ∈ W (b + 1), ∃ wp ∈ W (b + 2), ∃ wm ∈ W b, ∃ wt ∈ W (b + 1),
      x = w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt := by
  constructor
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨a1, ha1, _, ⟨wt, hwt, rfl⟩, rfl⟩
    rcases Submodule.mem_sup.mp ha1 with ⟨a2, ha2, _, ⟨wm, hwm, rfl⟩, rfl⟩
    rcases Submodule.mem_sup.mp ha2 with ⟨w0, hw0, _, ⟨wp, hwp, rfl⟩, rfl⟩
    exact ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
  · rintro ⟨w0, hw0, wp, hwp, wm, hwm, wt, hwt, rfl⟩
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup hw0 ⟨wp, hwp, rfl⟩)
      ⟨wm, hwm, rfl⟩) ⟨wt, hwt, rfl⟩

private lemma GradedCartierOps.EW_directSum_inj (W : ∀ b, Submodule K (N b))
    (hW : ∀ b, IsCompl (W b) (G.Ksub b)) (b : ℕ) {w0 wt : N (b + 1)} {wp : N (b + 2)} {wm : N b}
    (h0 : w0 ∈ W (b + 1)) (hp : wp ∈ W (b + 2)) (hm : wm ∈ W b) (ht : wt ∈ W (b + 1))
    (hsum : w0 + G.κ (b + 1) wp + G.d b wm + G.T (b + 1) wt = 0) :
    w0 = 0 ∧ wp = 0 ∧ wm = 0 ∧ wt = 0 := by
  have hTi : ∀ k z, z ∈ W k → G.T k z = 0 → z = 0 := fun k z hz hTz ↦
    Submodule.disjoint_def.mp (hW k).disjoint z hz (LinearMap.mem_ker.mpr hTz)
  have hw0 : w0 = 0 := hTi (b + 1) w0 h0 <| by
    have := congrArg (G.T (b + 1)) hsum
    simpa [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq] using this
  subst hw0; rw [zero_add] at hsum
  have hwp : wp = 0 := hTi (b + 2) wp hp <| by
    have := congrArg (G.d (b + 1)) hsum
    simpa [map_add, G.d_comp_κ, LinearMap.congr_fun (G.d_sq b) wm, G.d_comp_T] using this
  subst hwp; rw [map_zero, zero_add] at hsum
  have hwm : wm = 0 := hTi b wm hm <| by
    have := congrArg (G.κ b) hsum; simpa [map_add, G.κ_comp_T] using this
  subst hwm; rw [map_zero, zero_add] at hsum
  exact ⟨rfl, rfl, rfl, hTi (b + 1) wt ht hsum⟩

private lemma GradedCartierOps.E_module_decomp :
    ∃ (W M'' : ∀ b, Submodule K (N b)),
      (∀ b, IsCompl (W b) (G.Ksub b)) ∧ (∀ b ≤ p, IsCompl (G.EW W b) (M'' b)) ∧
      finrank K (G.EW W 0) = finrank K (G.I 1) ∧
      (∀ b, finrank K (G.EW W (b + 1)) = 2 * finrank K (G.I (b + 1)) + finrank K (G.I (b + 2)) + finrank K (G.I b)) ∧
      (∀ b, ∀ x ∈ G.EW W b, G.d b x ∈ G.EW W (b + 1)) ∧
      (∀ b, ∀ x ∈ G.EW W (b + 1), G.κ b x ∈ G.EW W b) ∧
      (∀ b, 2 ≤ b → M'' b = ⊥) ∧ M'' 0 = LinearMap.ker (G.d 0) ∧
      (∀ b, ∀ x ∈ M'' b, G.d b x = 0) ∧ (∀ x ∈ M'' 1, G.κ 0 x ∈ M'' 0) ∧
      (∃ e : M'' 1 ≃ₗ[K] M'' 0, ∀ x, (e x).1 = G.κ 0 x.1) ∧ LinearMap.range (G.d 0) = G.I 1 := by
  choose W hW' using fun b ↦ Submodule.exists_isCompl (G.Ksub b)
  have hW : ∀ b, IsCompl (W b) (G.Ksub b) := fun b ↦ (hW' b).symm
  have hTi : ∀ k z, z ∈ W k → G.T k z = 0 → z = 0 := fun k z hz hTz ↦
    Submodule.disjoint_def.mp (hW k).disjoint z hz (LinearMap.mem_ker.mpr hTz)
  have hW0 : W 0 = ⊥ := by
    have hK0 : G.Ksub 0 = ⊤ := by rw [GradedCartierOps.Ksub, GradedCartierOps.T, G.T0_zero]; exact LinearMap.ker_zero
    have := (hW 0).inf_eq_bot; rwa [hK0, inf_top_eq] at this
  have hW_fin : ∀ b, finrank K (W b) = finrank K (G.I b) := fun b ↦
    (LinearEquiv.ofBijective (((G.T b).comp (W b).subtype).codRestrict (G.I b) fun x ↦ ⟨x.1, rfl⟩)
      ⟨by rw [injective_iff_map_eq_zero]; rintro ⟨x, hx⟩ h0; exact Subtype.ext (hTi b x hx (congrArg Subtype.val h0)),
       by rintro ⟨_, ⟨z, rfl⟩⟩; rcases Submodule.mem_sup.mp ((hW b).sup_eq_top.symm ▸ Submodule.mem_top : z ∈ W b ⊔ G.Ksub b) with ⟨w, hw, k, hk, rfl⟩
          exact ⟨⟨w, hw⟩, Subtype.ext (by simp [LinearMap.mem_ker.mp hk])⟩⟩).finrank_eq
  have hEW0_fin : finrank K (G.EW W 0) = finrank K (G.I 1) := by
    rw [← hW_fin 1]
    exact (LinearEquiv.ofBijective (((G.κ 0).comp (W 1).subtype).codRestrict (G.EW W 0) fun x ↦ ⟨x.1, x.2, rfl⟩)
      ⟨by rw [injective_iff_map_eq_zero]; rintro ⟨w, hw⟩ h0
          exact Subtype.ext (hTi 1 w hw (by have := congrArg (G.d 0) (congrArg Subtype.val h0); simpa [G.d_comp_κ] using this)),
       by rintro ⟨_, ⟨w, hw, rfl⟩⟩; exact ⟨⟨w, hw⟩, rfl⟩⟩).finrank_eq.symm
  have hEW_fin : ∀ b, finrank K (G.EW W (b + 1)) = 2 * finrank K (G.I (b + 1)) + finrank K (G.I (b + 2)) + finrank K (G.I b) := fun b ↦ by
    let φ : (W (b + 1) × W (b + 2) × W b × W (b + 1)) →ₗ[K] G.EW W (b + 1) :=
      { toFun := fun q ↦ ⟨q.1.1 + G.κ (b + 1) q.2.1.1 + G.d b q.2.2.1.1 + G.T (b + 1) q.2.2.2.1,
          (G.EW_mem W b _).mpr ⟨q.1.1, q.1.2, q.2.1.1, q.2.1.2, q.2.2.1.1, q.2.2.1.2, q.2.2.2.1, q.2.2.2.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_add]) }
    have hbij : Function.Bijective φ :=
      ⟨by rw [injective_iff_map_eq_zero]; rintro ⟨⟨_, h0⟩, ⟨_, hp⟩, ⟨_, hm⟩, ⟨_, ht⟩⟩ hq
          obtain ⟨rfl, rfl, rfl, rfl⟩ := G.EW_directSum_inj W hW b h0 hp hm ht (congrArg Subtype.val hq); rfl,
       by rintro ⟨x, hx⟩; obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (G.EW_mem W b x).mp hx
          exact ⟨(⟨w0, h0⟩, ⟨wp, hp⟩, ⟨wm, hm⟩, ⟨wt, ht⟩), rfl⟩⟩
    rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_prod, hW_fin, hW_fin, hW_fin]; ring
  have hEW_d : ∀ b, ∀ x ∈ G.EW W b, G.d b x ∈ G.EW W (b + 1) := fun b x hx ↦ by
    cases b with
    | zero => rcases hx with ⟨w, hw, rfl⟩; rw [G.d_comp_κ]
              exact (G.EW_mem W 0 _).mpr ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, -w, neg_mem hw, by simp⟩
    | succ m =>
      obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (G.EW_mem W m x).mp hx
      rw [map_add, map_add, map_add, G.d_comp_κ, LinearMap.congr_fun (G.d_sq m) wm, G.d_comp_T, add_zero]
      exact (G.EW_mem W (m + 1) _).mpr ⟨0, zero_mem _, 0, zero_mem _, w0, h0, -wp, neg_mem hp, by simp⟩
  have hEW_κ : ∀ b, ∀ x ∈ G.EW W (b + 1), G.κ b x ∈ G.EW W b := fun b x hx ↦ by
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (G.EW_mem W b x).mp hx
    rw [map_add, map_add, map_add, LinearMap.congr_fun (G.κ_sq b) wp, add_zero, G.κ_comp_T, add_zero]
    cases b with
    | zero => rw [hW0, Submodule.mem_bot] at hm; subst hm; simp; exact ⟨w0, h0, rfl⟩
    | succ m => exact (G.EW_mem W m _).mpr ⟨0, zero_mem _, w0, h0, 0, zero_mem _, wm, hm, by simp; rfl⟩
  have hEW_d_exact : ∀ b, ∀ x ∈ G.EW W (b + 1), G.d (b + 1) x = 0 → ∃ y ∈ G.EW W b, G.d b y = x := fun b x hx hdx ↦ by
    obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (G.EW_mem W b x).mp hx
    rw [map_add, map_add, map_add, G.d_comp_κ, LinearMap.congr_fun (G.d_sq b) wm, G.d_comp_T, add_zero] at hdx
    obtain ⟨_, _, hw0, hwp⟩ := G.EW_directSum_inj W hW (b + 1) (zero_mem _) (zero_mem _) h0 (neg_mem hp)
      (by simpa [sub_eq_add_neg] using hdx)
    have hwp0 : wp = 0 := neg_eq_zero.mp hwp; subst hw0; subst hwp0
    refine ⟨wm - G.κ b wt, ?_, by rw [map_sub, G.d_comp_κ, sub_neg_eq_add]; simp⟩
    cases b with
    | zero => rw [hW0, Submodule.mem_bot] at hm; subst hm; exact neg_mem ⟨wt, ht, rfl⟩
    | succ m => exact (G.EW_mem W m _).mpr ⟨wm, hm, -wt, neg_mem ht, 0, zero_mem _, 0, zero_mem _, by simp [sub_eq_add_neg]⟩
  have hEW_top : ∀ b, 2 ≤ b → b ≤ p → G.EW W b = ⊤ := by
    have hdown : ∀ k b, b = p - k → 2 ≤ b → b ≤ p → G.EW W b = ⊤ := fun k ↦ by
      induction k with
      | zero =>
        intro b hb hb2 _; have hbp : b = p := by omega
        subst hbp; obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
        ext x; simp only [Submodule.mem_top, iff_true]
        have hx : x ∈ LinearMap.range (G.d m) := by
          rw [← G.d_exact_ge2 m (by omega) (by omega), LinearMap.mem_ker, G.d_zero_ge (m + 1) (by omega)]; rfl
        rcases hx with ⟨z, rfl⟩
        rcases Submodule.mem_sup.mp ((hW m).sup_eq_top.symm ▸ Submodule.mem_top : z ∈ W m ⊔ G.Ksub m) with ⟨w, hw, k₀, hk₀, rfl⟩
        have hdk0 : G.d m k₀ = 0 := by
          have hk : G.d m k₀ ∈ LinearMap.ker (G.κ m) := LinearMap.mem_ker.mp hk₀
          rw [G.κ_exact m (by omega), G.κ_zero_ge (m + 1) (by omega), LinearMap.range_zero, Submodule.mem_bot] at hk; exact hk
        rw [map_add, hdk0, add_zero, hm]
        exact (G.EW_mem W m _).mpr ⟨0, zero_mem _, 0, zero_mem _, w, hw, 0, zero_mem _, by simp⟩
      | succ k ih =>
        intro b hb hb2 hbp; by_cases hlt : b < p
        · have hnext : G.EW W (b + 1) = ⊤ := ih (b + 1) (by omega) (by omega) (by omega)
          ext x; simp only [Submodule.mem_top, iff_true]
          obtain ⟨e, he, hde⟩ := hEW_d_exact b (G.d b x) (hnext.symm ▸ trivial) (LinearMap.congr_fun (G.d_sq b) x)
          obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
          rcases (G.d_exact_ge2 m (by omega) hbp).symm ▸ LinearMap.mem_ker.mpr (by rw [map_sub, hde, sub_self]) with ⟨z, hz⟩
          rcases Submodule.mem_sup.mp ((hW m).sup_eq_top.symm ▸ Submodule.mem_top : z ∈ W m ⊔ G.Ksub m) with ⟨w, hw, k₀, hk₀, rfl⟩
          have hkerκ : x - e - G.d m w ∈ LinearMap.ker (G.κ m) := by
            rw [LinearMap.mem_ker, ← hz, map_add, add_sub_cancel_left]; exact LinearMap.mem_ker.mp hk₀
          rcases (G.κ_exact m (by omega)) ▸ hkerκ with ⟨v, hv⟩
          rw [show x = e + G.d m w + G.κ (m + 1) v by rw [hv]; abel]
          exact add_mem (add_mem he ((G.EW_mem W m _).mpr ⟨0, zero_mem _, 0, zero_mem _, w, hw, 0, zero_mem _, by simp⟩))
            (hEW_κ (m + 1) v (hnext.symm ▸ trivial))
        · exact ih b (by omega) hb2 hbp
    intro b hb2 hbp; exact hdown (p - b) b (by omega) hb2 hbp
  have hrange_d0 : LinearMap.range (G.d 0) = G.I 1 := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; obtain ⟨z, rfl⟩ := G.κ0_surj x; exact ⟨-z, by rw [map_neg, ← G.d_comp_κ]⟩
    · rintro ⟨z, rfl⟩; exact ⟨-G.κ 0 z, by rw [map_neg, G.d_comp_κ, neg_neg]⟩
  have hcompl0 : IsCompl (G.EW W 0) (LinearMap.ker (G.d 0)) :=
    ⟨Submodule.disjoint_def.mpr fun _ ⟨w, hw, rfl⟩ hk ↦ by
        rw [hTi 1 w hw (by have := LinearMap.mem_ker.mp hk; simpa [G.d_comp_κ] using this), map_zero],
     codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ by
       rcases hrange_d0 ▸ ⟨x, rfl⟩ with ⟨z, hz⟩
       rcases Submodule.mem_sup.mp ((hW 1).sup_eq_top.symm ▸ Submodule.mem_top : z ∈ W 1 ⊔ G.Ksub 1) with ⟨w, hw, k₀, hk₀, rfl⟩
       rw [show x = -G.κ 0 w + (x - (-G.κ 0 w)) by abel]
       exact Submodule.add_mem_sup (neg_mem ⟨w, hw, rfl⟩)
         (by rw [LinearMap.mem_ker, map_sub, map_neg, G.d_comp_κ, neg_neg, ← hz, map_add, LinearMap.mem_ker.mp hk₀, add_zero, sub_self])⟩
  have hsup1 : G.EW W 1 ⊔ LinearMap.ker (G.d 1) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨e, he, hde⟩ := hEW_d_exact 1 (G.d 1 x) ((hEW_top 2 le_rfl G.hp2).symm ▸ trivial) (LinearMap.congr_fun (G.d_sq 1) x)
    rw [show x = e + (x - e) by abel]
    exact Submodule.add_mem_sup he (by rw [LinearMap.mem_ker, map_sub, hde, sub_self])
  obtain ⟨M1_sub, hM1_compl⟩ := Submodule.exists_isCompl ((G.EW W 1).comap (LinearMap.ker (G.d 1)).subtype)
  let M1 : Submodule K (N 1) := M1_sub.map (LinearMap.ker (G.d 1)).subtype
  have hM1_le : M1 ≤ LinearMap.ker (G.d 1) := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
  have hcompl1 : IsCompl (G.EW W 1) M1 :=
    ⟨Submodule.disjoint_def.mpr fun _ hxE ⟨⟨y, hyk⟩, hyM, rfl⟩ ↦
        congrArg Subtype.val (Submodule.disjoint_def.mp hM1_compl.disjoint ⟨y, hyk⟩ hxE hyM),
     codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ by
       rcases Submodule.mem_sup.mp (hsup1.symm ▸ trivial : x ∈ G.EW W 1 ⊔ LinearMap.ker (G.d 1)) with ⟨e, he, k, hk, rfl⟩
       rcases Submodule.mem_sup.mp (hM1_compl.sup_eq_top.symm ▸ trivial : (⟨k, hk⟩ : LinearMap.ker (G.d 1)) ∈ _) with ⟨⟨a, _⟩, haE, ⟨m, hmk⟩, hmM, hkm⟩
       rw [show k = a + m from (congrArg Subtype.val hkm).symm, ← add_assoc]
       exact Submodule.add_mem_sup (add_mem he haE) ⟨⟨m, hmk⟩, hmM, rfl⟩⟩
  let M'' : ∀ b, Submodule K (N b) | 0 => LinearMap.ker (G.d 0) | 1 => M1 | _ + 2 => ⊥
  have hM1_κ : ∀ x ∈ M'' 1, G.κ 0 x ∈ M'' 0 := fun x hx ↦ by
    rw [LinearMap.mem_ker, G.d_comp_κ, neg_eq_zero, GradedCartierOps.T, LinearMap.comp_apply, LinearMap.mem_ker.mp (hM1_le hx), map_zero]
  let κM : M'' 1 →ₗ[K] M'' 0 := ((G.κ 0).comp (M'' 1).subtype).codRestrict (M'' 0) fun ⟨x, hx⟩ ↦ hM1_κ x hx
  have hκM_bij : Function.Bijective κM :=
    ⟨by rw [injective_iff_map_eq_zero]; rintro ⟨x, hx⟩ h0
        rcases (G.κ_exact 0 (by have := G.hp2; omega)) ▸ LinearMap.mem_ker.mpr (congrArg Subtype.val h0) with ⟨v, rfl⟩
        exact Subtype.ext (Submodule.disjoint_def.mp hcompl1.disjoint _ (hEW_κ 1 v ((hEW_top 2 le_rfl G.hp2).symm ▸ trivial)) hx),
     by rintro ⟨y, hy⟩; obtain ⟨z, rfl⟩ := G.κ0_surj y
        rcases Submodule.mem_sup.mp (hcompl1.sup_eq_top.symm ▸ trivial : z ∈ G.EW W 1 ⊔ M'' 1) with ⟨e, he, m, hm, rfl⟩
        have hκe0 : G.κ 0 e = 0 := Submodule.disjoint_def.mp hcompl0.disjoint _ (hEW_κ 0 e he)
          (by simpa [map_add] using sub_mem (by rwa [← map_add] : G.κ 0 e + G.κ 0 m ∈ M'' 0) (hM1_κ m hm))
        exact ⟨⟨m, hm⟩, Subtype.ext (by change G.κ 0 m = G.κ 0 (e + m); rw [map_add, hκe0, zero_add])⟩⟩
  refine ⟨W, M'', hW, fun b hbp ↦ ?_, hEW0_fin, hEW_fin, hEW_d, hEW_κ,
    fun b hb ↦ by rcases b with _ | _ | b <;> [omega; omega; rfl], rfl,
    fun b x hx ↦ by rcases b with _ | _ | b; exact LinearMap.mem_ker.mp hx; exact LinearMap.mem_ker.mp (hM1_le hx); rw [(Submodule.mem_bot K).mp hx, map_zero],
    hM1_κ, ⟨LinearEquiv.ofBijective κM hκM_bij, fun _ ↦ rfl⟩, hrange_d0⟩
  rcases b with _ | _ | b
  · exact hcompl0
  · exact hcompl1
  · rw [hEW_top (b + 2) (by omega) hbp]; exact isCompl_top_bot

private lemma GradedCartierOps.canonical_filtration_props :
    (∀ b, G.I (b + 1) ≤ G.Ssub (b + 1) ∧ G.Ssub (b + 1) ≤ G.Ksub (b + 1)) ∧
    (∀ b, b + 1 < p → LinearMap.range (G.κ (b + 1)) ⊓ LinearMap.range (G.d b) = G.I (b + 1)) ∧
    (∀ b, b + 1 < p → (G.I (b + 1)).comap (G.κ (b + 1)) = G.Ksub (b + 2)) ∧
    (∀ b, b + 2 ≤ p → (G.I (b + 2)).comap (G.d (b + 1)) = G.Ksub (b + 1)) ∧
    (∀ b, 2 ≤ b → b ≤ p → G.Ksub b = G.Ssub b) ∧ LinearMap.range (G.d 0) = G.I 1 ∧
    (∀ x ∈ G.Ksub 1, G.κ 0 x ∈ LinearMap.ker (G.d 0)) ∧
    (∀ x ∈ G.Ksub 1, G.κ 0 x = 0 ↔ x ∈ G.Ssub 1) ∧
    (∀ y ∈ LinearMap.ker (G.d 0), ∃ x ∈ G.Ksub 1, G.κ 0 x = y) := by
  obtain ⟨W, M'', hW, hEW_compl, _, _, _, _, hM_ge2, hM0, hMd, _, ⟨eM, heM⟩, hrange_d0⟩ := G.E_module_decomp
  have hEW_top : ∀ b, 2 ≤ b → b ≤ p → G.EW W b = ⊤ := fun b hb hbp ↦ by
    have := (hEW_compl b hbp).sup_eq_top; rwa [hM_ge2 b hb, sup_bot_eq] at this
  have hT_eq_W : ∀ b (y : N b), y ∈ G.I b ↔ ∃ w ∈ W b, G.T b w = y := fun b y ↦
    ⟨fun ⟨x, hx⟩ ↦ by
       rcases Submodule.mem_sup.mp ((hW b).sup_eq_top.symm ▸ trivial : x ∈ W b ⊔ G.Ksub b) with ⟨w, hw, k, hk, rfl⟩
       exact ⟨w, hw, by rw [← hx, map_add, LinearMap.mem_ker.mp hk, add_zero]⟩,
     fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩
  have hκ_mem : ∀ b, b + 1 < p → ∀ x, x ∈ LinearMap.range (G.κ (b + 1)) ↔
      ∃ wp ∈ W (b + 2), ∃ wt ∈ W (b + 1), x = G.κ (b + 1) wp + G.T (b + 1) wt := fun b hbp x ↦
    ⟨fun ⟨y, hy⟩ ↦ by
       obtain ⟨w0, h0, wp, _, wm, hm, _, _, rfl⟩ := (G.EW_mem W (b + 1) y).mp ((hEW_top (b + 2) (by omega) (by omega)).symm ▸ trivial)
       rw [← hy, map_add, map_add, map_add, LinearMap.congr_fun (G.κ_sq (b + 1)) wp, add_zero, G.κ_comp_T, add_zero]
       exact ⟨w0, h0, wm, hm, rfl⟩,
     fun ⟨wp, _, wt, _, hx⟩ ↦ ⟨wp + G.d (b + 1) wt, by rw [map_add, hx]; rfl⟩⟩
  have hd_mem : ∀ b, b < p → ∀ x, x ∈ LinearMap.range (G.d b) ↔
      ∃ wm ∈ W b, ∃ wt ∈ W (b + 1), x = G.d b wm + G.T (b + 1) wt := fun b hbp x ↦
    ⟨fun ⟨y, hy⟩ ↦ by
       cases b with
       | zero => obtain ⟨wt, ht, hwt⟩ := (hT_eq_W 1 _).mp (hrange_d0 ▸ ⟨y, hy⟩)
                 exact ⟨0, zero_mem _, wt, ht, by rw [map_zero, zero_add, hwt]⟩
       | succ m =>
         rcases Submodule.mem_sup.mp ((hEW_compl (m + 1) (le_of_lt hbp)).sup_eq_top.symm ▸ trivial : y ∈ _) with ⟨e, he, q, hq, rfl⟩
         obtain ⟨w0, h0, wp, hp, wm, _, _, _, rfl⟩ := (G.EW_mem W m e).mp he
         rw [← hy, map_add, hMd (m + 1) q hq, add_zero, map_add, map_add, map_add, G.d_comp_κ,
           LinearMap.congr_fun (G.d_sq m) wm, G.d_comp_T, add_zero]
         exact ⟨w0, h0, -wp, neg_mem hp, by simp⟩,
     fun ⟨wm, _, wt, _, hx⟩ ↦ ⟨wm - G.κ b wt, by rw [map_sub, G.d_comp_κ, sub_neg_eq_add, hx]⟩⟩
  refine ⟨fun b ↦ ⟨fun _ ⟨y, hy⟩ ↦ hy ▸ Submodule.mem_sup_left ⟨G.d (b + 1) y, rfl⟩, fun x hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
      rw [GradedCartierOps.Ksub, LinearMap.mem_ker, map_add, G.T_comp_κ, G.T_comp_d, add_zero]⟩,
    fun b hbp ↦ le_antisymm (fun x ⟨hκx, hdx⟩ ↦ by
      obtain ⟨wp, hp, wt1, ht1, hx1⟩ := (hκ_mem b hbp x).mp hκx
      obtain ⟨wm, hm, wt2, ht2, hx2⟩ := (hd_mem b (by omega) x).mp hdx
      have hsum0 : (0 : N (b + 1)) + G.κ (b + 1) wp + G.d b (-wm) + G.T (b + 1) (wt1 - wt2) = 0 := by
        simp only [zero_add, map_neg, map_sub]
        have := sub_eq_zero.mpr (hx1.symm.trans hx2); simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨_, hwp, _, _⟩ := G.EW_directSum_inj W hW b (zero_mem _) hp (neg_mem hm) (sub_mem ht1 ht2) hsum0
      subst hwp; rw [hx1, map_zero, zero_add]; exact ⟨wt1, rfl⟩)
      (fun x hx ↦ by
        obtain ⟨w, hw, rfl⟩ := (hT_eq_W (b + 1) x).mp hx
        exact ⟨(hκ_mem b hbp _).mpr ⟨0, zero_mem _, w, hw, by simp⟩, (hd_mem b (by omega) _).mpr ⟨0, zero_mem _, w, hw, by simp⟩⟩),
    fun b hbp ↦ by
      ext x; rw [Submodule.mem_comap, GradedCartierOps.Ksub, LinearMap.mem_ker]
      obtain ⟨w0, h0, wp, _, wm, hm, _, _, rfl⟩ := (G.EW_mem W (b + 1) x).mp ((hEW_top (b + 2) (by omega) (by omega)).symm ▸ trivial)
      simp only [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq, LinearMap.congr_fun (G.κ_sq (b + 1)) wp, G.κ_comp_T, add_zero]
      constructor
      · intro hmem; obtain ⟨w', hw', hw'eq⟩ := (hT_eq_W (b + 1) _).mp hmem
        have hsum0 : (0 : N (b + 1)) + G.κ (b + 1) w0 + G.d b 0 + G.T (b + 1) (wm - w') = 0 := by
          simp only [zero_add, map_zero, map_sub]
          have := sub_eq_zero.mpr hw'eq.symm; simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        obtain ⟨_, hw0, _, _⟩ := G.EW_directSum_inj W hW b (zero_mem _) h0 (zero_mem _) (sub_mem hm hw') hsum0
        rw [hw0, map_zero]
      · intro hTw0; rw [Submodule.disjoint_def.mp (hW (b + 2)).disjoint w0 h0 (LinearMap.mem_ker.mpr hTw0), map_zero, zero_add]; exact ⟨wm, rfl⟩,
    fun b hbp ↦ by
      ext x; rw [Submodule.mem_comap, GradedCartierOps.Ksub, LinearMap.mem_ker]
      rcases Submodule.mem_sup.mp ((hEW_compl (b + 1) (by omega)).sup_eq_top.symm ▸ trivial : x ∈ _) with ⟨e, he, q, hq, rfl⟩
      obtain ⟨w0, h0, wp, hp, wm, _, _, _, rfl⟩ := (G.EW_mem W b e).mp he
      have hTq : G.T (b + 1) q = 0 := by rw [GradedCartierOps.T, LinearMap.comp_apply, hMd (b + 1) q hq, map_zero]
      simp only [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq, hTq, G.d_comp_κ, LinearMap.congr_fun (G.d_sq b) wm,
        G.d_comp_T, hMd (b + 1) q hq, add_zero]
      constructor
      · intro hmem; obtain ⟨w', hw', hw'eq⟩ := (hT_eq_W (b + 2) _).mp hmem
        have hsum0 : (0 : N (b + 2)) + G.κ (b + 2) 0 + G.d (b + 1) w0 + G.T (b + 2) (-wp - w') = 0 := by
          simp only [zero_add, map_zero, map_sub, map_neg]
          have := sub_eq_zero.mpr hw'eq.symm; simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        obtain ⟨_, _, hw0, _⟩ := G.EW_directSum_inj W hW (b + 1) (zero_mem _) (zero_mem _) h0 (sub_mem (neg_mem hp) hw') hsum0
        rw [hw0, map_zero]
      · intro hTw0; rw [Submodule.disjoint_def.mp (hW (b + 1)).disjoint w0 h0 (LinearMap.mem_ker.mpr hTw0), map_zero, zero_add]
        exact ⟨-wp, by rw [map_neg]⟩,
    fun b hb2 hbp ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
        rw [GradedCartierOps.Ksub, LinearMap.mem_ker, map_add, G.T_comp_κ, G.T_comp_d, add_zero])
      obtain ⟨w0, h0, wp, hp, wm, hm, wt, ht, rfl⟩ := (G.EW_mem W m x).mp ((hEW_top (m + 1) hb2 hbp).symm ▸ trivial)
      have hw0 : w0 = 0 := Submodule.disjoint_def.mp (hW (m + 1)).disjoint w0 h0 <|
        LinearMap.mem_ker.mpr (by simpa [map_add, G.T_comp_κ, G.T_comp_d, G.T_sq] using LinearMap.mem_ker.mp hx)
      subst hw0; rw [zero_add, add_assoc]
      exact Submodule.add_mem_sup ⟨wp, rfl⟩ ((hd_mem m (by omega) _).mpr ⟨wm, hm, wt, ht, rfl⟩),
    hrange_d0,
    fun x hx ↦ by rw [LinearMap.mem_ker, G.d_comp_κ, LinearMap.mem_ker.mp hx, neg_zero],
    fun x _ ↦ ⟨fun h0 ↦ Submodule.mem_sup_left ((G.κ_exact 0 (by have := G.hp2; omega)) ▸ LinearMap.mem_ker.mpr h0),
      fun hxS ↦ by rcases Submodule.mem_sup.mp hxS with ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩
                   rw [map_add, LinearMap.congr_fun (G.κ_sq 0) y, LinearMap.congr_fun G.T0_zero z, add_zero]⟩,
    fun y hy ↦ ⟨(eM.symm ⟨y, hM0 ▸ hy⟩).1,
      by rw [GradedCartierOps.Ksub, LinearMap.mem_ker, GradedCartierOps.T, LinearMap.comp_apply,
          hMd 1 _ (eM.symm ⟨y, hM0 ▸ hy⟩).2, map_zero],
      by rw [← heM (eM.symm ⟨y, hM0 ▸ hy⟩), LinearEquiv.apply_symm_apply]⟩⟩

end GradedCartierSection

private lemma equivariant_subquot_iso {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (uA : Module.End K A) (uB : Module.End K B) (hf : ∀ x, f (uA x) = uB (f x))
    (P Q : Submodule K A) (R : Submodule K B)
    (hP : ∀ x ∈ P, uA x ∈ P) (hQ : ∀ x ∈ Q, uA x ∈ Q) (hR : ∀ y ∈ R, uB y ∈ R)
    (hmap : ∀ x ∈ P, f x ∈ R) (hker : ∀ x ∈ P, f x = 0 ↔ x ∈ Q) (hsurj : ∀ y ∈ R, ∃ x ∈ P, f x = y) :
    ∃ e : Subquot P Q ≃ₗ[K] R, ∀ q, e (subquotEnd uA hP hQ q) = (uB.restrict hR) (e q) := by
  let φ : P →ₗ[K] R := (f.comp P.subtype).codRestrict R fun ⟨x, hx⟩ ↦ hmap x hx
  have hkerφ : LinearMap.ker φ = Q.comap P.subtype := by
    ext ⟨x, hx⟩; simp [φ, Subtype.ext_iff, hker x hx]
  refine ⟨LinearEquiv.ofBijective (Submodule.liftQ (Q.comap P.subtype) φ (le_of_eq hkerφ.symm))
    ⟨by rw [injective_iff_map_eq_zero]; intro q hq
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        rw [Submodule.Quotient.mk_eq_zero, ← hkerφ]; exact LinearMap.mem_ker.mpr hq,
     by rintro ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := hsurj y hy; exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩⟩,
    fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, _⟩, rfl⟩; exact Subtype.ext (hf x)⟩

private lemma equivariant_first_iso {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (uA : Module.End K A) (uB : Module.End K B) (hf : ∀ x, f (uA x) = uB (f x))
    (P : Submodule K A) (R : Submodule K B)
    (hP : ∀ x ∈ P, uA x ∈ P) (hR : ∀ y ∈ R, uB y ∈ R) (hK : P = LinearMap.ker f) (hI : R = LinearMap.range f) :
    ∃ e : (A ⧸ P) ≃ₗ[K] R, ∀ q, e (Submodule.mapQ P P uA hP q) = (uB.restrict hR) (e q) := by
  subst hK; subst hI
  refine ⟨LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker f) f.rangeRestrict (fun x hx ↦ by simp [LinearMap.mem_ker.mp hx]))
    ⟨by rw [injective_iff_map_eq_zero]; intro q hq
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]; exact congrArg Subtype.val hq,
     by rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩⟩,
    fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩; exact Subtype.ext (hf x)⟩

private lemma equivariant_quot_subquot_iso {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B) (uA : Module.End K A) (uB : Module.End K B) (hf : ∀ x, f (uA x) = uB (f x))
    (P : Submodule K A) (Q : Submodule K B)
    (hP : ∀ x ∈ P, uA x ∈ P) (hQ : ∀ y ∈ Q, uB y ∈ Q) (hcomap : Q.comap f = P)
    (hrng : ∀ y ∈ LinearMap.range f, uB y ∈ LinearMap.range f) :
    ∃ e : (A ⧸ P) ≃ₗ[K] Subquot (LinearMap.range f) Q,
      ∀ q, e (Submodule.mapQ P P uA hP q) = subquotEnd uB hrng hQ (e q) := by
  let g : A →ₗ[K] Subquot (LinearMap.range f) Q := (Q.comap (LinearMap.range f).subtype).mkQ.comp f.rangeRestrict
  have hker : LinearMap.ker g = P := by
    ext x; rw [LinearMap.mem_ker, ← hcomap, Submodule.mem_comap]
    exact Submodule.Quotient.mk_eq_zero (Q.comap (LinearMap.range f).subtype)
  refine ⟨LinearEquiv.ofBijective (Submodule.liftQ P g (le_of_eq hker.symm))
    ⟨by rw [injective_iff_map_eq_zero]; intro q hq
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        rw [Submodule.Quotient.mk_eq_zero, ← hker]; exact LinearMap.mem_ker.mpr hq,
     by intro q; rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩⟩,
    fun q ↦ by
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      change Submodule.Quotient.mk (p := Q.comap (LinearMap.range f).subtype) ⟨f (uA x), _⟩ =
        Submodule.Quotient.mk (p := Q.comap (LinearMap.range f).subtype) ⟨uB (f x), _⟩
      congr 1; exact Subtype.ext (hf x)⟩

private lemma equivariant_sup_subquot_iso {A : Type*} [AddCommGroup A] [Module K A]
    (u : Module.End K A) (S P Q R : Submodule K A) (hS : S = P ⊔ Q) (hinf : P ⊓ Q = R)
    (hS_inv : ∀ x ∈ S, u x ∈ S) (hP_inv : ∀ x ∈ P, u x ∈ P) (hQ_inv : ∀ x ∈ Q, u x ∈ Q) (hR_inv : ∀ x ∈ R, u x ∈ R) :
    ∃ e : Subquot S R ≃ₗ[K] Subquot P R × Subquot Q R,
      ∀ q, e (subquotEnd u hS_inv hR_inv q) = LinearMap.prodMap (subquotEnd u hP_inv hR_inv) (subquotEnd u hQ_inv hR_inv) (e q) := by
  subst hS; have hRQ : R ≤ Q := hinf ▸ inf_le_right
  let φ : (P × Q) →ₗ[K] Subquot (P ⊔ Q) R := (R.comap (P ⊔ Q).subtype).mkQ.comp
    { toFun := fun pq ↦ ⟨pq.1.1 + pq.2.1, Submodule.add_mem_sup pq.1.2 pq.2.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_add]) }
  have hkerφ : LinearMap.ker φ = (R.comap P.subtype).prod (R.comap Q.subtype) := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; rw [LinearMap.mem_ker, Submodule.mem_prod, Submodule.mem_comap, Submodule.mem_comap]
    change (R.comap (P ⊔ Q).subtype).mkQ ⟨a + b, _⟩ = 0 ↔ a ∈ R ∧ b ∈ R
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨fun hab ↦ ?_, fun ⟨haR, hbR⟩ ↦ R.add_mem haR hbR⟩
    have haR : a ∈ R := hinf ▸ ⟨ha, by rw [show a = (a + b) - b by abel]; exact Q.sub_mem (hRQ hab) hb⟩
    exact ⟨haR, by rw [show b = (a + b) - a by abel]; exact R.sub_mem hab haR⟩
  let ePQ : ((P × Q) ⧸ (R.comap P.subtype).prod (R.comap Q.subtype)) ≃ₗ[K] Subquot (P ⊔ Q) R :=
    LinearEquiv.ofBijective (Submodule.liftQ _ φ (le_of_eq hkerφ.symm))
      ⟨by rw [injective_iff_map_eq_zero]; intro q hq
          rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
          rw [Submodule.Quotient.mk_eq_zero, ← hkerφ]; exact LinearMap.mem_ker.mpr hq,
       by intro q; rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨_, hx⟩, rfl⟩
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩; exact ⟨Submodule.Quotient.mk (⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
  refine ⟨ePQ.symm.trans (quotProdEquivProdQuot K (R.comap P.subtype) (R.comap Q.subtype)), fun q ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨_, hx⟩, rfl⟩
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  have h1 : (Submodule.Quotient.mk ⟨a + b, Submodule.add_mem_sup ha hb⟩ : Subquot (P ⊔ Q) R) =
      ePQ (Submodule.Quotient.mk (⟨a, ha⟩, ⟨b, hb⟩)) := rfl
  have h2 : subquotEnd u hS_inv hR_inv (Submodule.Quotient.mk ⟨a + b, Submodule.add_mem_sup ha hb⟩) =
      ePQ (Submodule.Quotient.mk (⟨u a, hP_inv a ha⟩, ⟨u b, hQ_inv b hb⟩)) := by
    change Submodule.Quotient.mk (p := R.comap (P ⊔ Q).subtype) ⟨u (a + b), _⟩ = _
    congr 1; exact Subtype.ext (map_add u a b)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h2, ePQ.symm_apply_apply, h1, ePQ.symm_apply_apply]; rfl

/-! ### Direct-Sum Splitting of `PolyDeg K (Fin (d₁ + d₂)) p` -/

private lemma polyDeg_directSum_split (p : ℕ) [Fact p.Prime] (d₁ d₂ : ℕ)
    (u₁ : Module.End K (Fin d₁ → K)) (u₂ : Module.End K (Fin d₂ → K)) :
    let eSum : ((Fin d₁ → K) × (Fin d₂ → K)) ≃ₗ[K] (Fin (d₁ + d₂) → K) :=
      { toFun := fun v ↦ Fin.append v.1 v.2
        map_add' := fun _ _ ↦ funext <| Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
        map_smul' := fun _ _ ↦ funext <| Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
        invFun := fun v ↦ (fun i ↦ v (Fin.castAdd d₂ i), fun j ↦ v (Fin.natAdd d₁ j))
        left_inv := fun _ ↦ by ext <;> simp
        right_inv := fun _ ↦ funext <| Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) }
    let uSum : Module.End K (Fin (d₁ + d₂) → K) :=
      eSum.toLinearMap.comp ((LinearMap.prodMap u₁ u₂).comp eSum.symm.toLinearMap)
    ∃ e : PolyDeg K (Fin (d₁ + d₂)) p ≃ₗ[K]
        (PolyDeg K (Fin d₁) p × PolyDeg K (Fin d₂) p) ×
          (∀ i : Fin (p - 1), PolyDeg K (Fin d₁) (i.1 + 1) ⊗[K] PolyDeg K (Fin d₂) (p - (i.1 + 1))),
      (∀ x, e (polyDegAct K uSum p x) =
        (LinearMap.prodMap (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p))
          (LinearMap.piMap fun i : Fin (p - 1) ↦
            TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1))))) (e x)) ∧
      (purePSubmodule K (Fin (d₁ + d₂)) p).map e.toLinearMap =
        ((purePSubmodule K (Fin d₁) p).prod (purePSubmodule K (Fin d₂) p)).prod ⊥ := by
  intro eSum uSum
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  let in1 : (Fin d₁ → K) →ₗ[K] (Fin (d₁ + d₂) → K) := eSum.toLinearMap.comp (LinearMap.inl K _ _)
  let in2 : (Fin d₂ → K) →ₗ[K] (Fin (d₁ + d₂) → K) := eSum.toLinearMap.comp (LinearMap.inr K _ _)
  have hin1_u : uSum.comp in1 = in1.comp u₁ := LinearMap.ext fun v ↦ by
    change eSum (LinearMap.prodMap u₁ u₂ (eSum.symm (eSum (v, 0)))) = eSum (u₁ v, 0); simp
  have hin2_u : uSum.comp in2 = in2.comp u₂ := LinearMap.ext fun v ↦ by
    change eSum (LinearMap.prodMap u₁ u₂ (eSum.symm (eSum (0, v)))) = eSum (0, u₂ v); simp
  have hren1 : polyHom K in1 = MvPolynomial.rename (Fin.castAdd d₂) := MvPolynomial.algHom_ext fun i ↦ by
    rw [MvPolynomial.rename_X, ← linForm_single_val K d₁ i, polyHom_linForm, ← linForm_single_val K (d₁ + d₂)]
    congr 2; funext t; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) t
    · simp only [in1, eSum, LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.append_left, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd]
    · simp only [in1, eSum, LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.append_right, Pi.zero_apply, Pi.single_apply]
      rw [if_neg (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
  have hren2 : polyHom K in2 = MvPolynomial.rename (Fin.natAdd d₁) := MvPolynomial.algHom_ext fun j ↦ by
    rw [MvPolynomial.rename_X, ← linForm_single_val K d₂ j, polyHom_linForm, ← linForm_single_val K (d₁ + d₂)]
    congr 2; funext t; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) t
    · simp only [in2, eSum, LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.append_left, Pi.zero_apply, Pi.single_apply]
      rw [if_neg (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
    · simp only [in2, eSum, LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.append_right, Pi.single_apply, Fin.ext_iff, Fin.val_natAdd]; simp
  let mulMid (i : Fin (p - 1)) : (PolyDeg K (Fin d₁) (i.1 + 1) ⊗[K] PolyDeg K (Fin d₂) (p - (i.1 + 1))) →ₗ[K]
      PolyDeg K (Fin (d₁ + d₂)) p :=
    TensorProduct.lift <| LinearMap.mk₂ K
      (fun a b ↦ ⟨polyHom K in1 a.1 * polyHom K in2 b.1, by
        have h := (polyHom_isHomogeneous K in1 a.2).mul (polyHom_isHomogeneous K in2 b.2)
        rwa [Nat.add_sub_of_le (by omega : i.1 + 1 ≤ p)] at h⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp [add_mul])) (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp [mul_add])) (fun _ _ _ ↦ Subtype.ext (by simp))
  let ψ : ((PolyDeg K (Fin d₁) p × PolyDeg K (Fin d₂) p) ×
      (∀ i : Fin (p - 1), PolyDeg K (Fin d₁) (i.1 + 1) ⊗[K] PolyDeg K (Fin d₂) (p - (i.1 + 1)))) →ₗ[K]
      PolyDeg K (Fin (d₁ + d₂)) p :=
    { toFun := fun z ↦ polyDegHom K in1 p z.1.1 + polyDegHom K in2 p z.1.2 + ∑ i : Fin (p - 1), mulMid i (z.2 i)
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, Finset.smul_sum] }
  let fwd : PolyDeg K (Fin (d₁ + d₂)) p →ₗ[K]
      ((PolyDeg K (Fin d₁) p × PolyDeg K (Fin d₂) p) ×
        (∀ i : Fin (p - 1), PolyDeg K (Fin d₁) (i.1 + 1) ⊗[K] PolyDeg K (Fin d₂) (p - (i.1 + 1)))) :=
    (polyDegBasis K (Fin (d₁ + d₂)) p).constr K fun α ↦
      let k₁ := ∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1
      let k₂ := ∑ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1
      have hks : k₁ + k₂ = p := by have h := α.2; rwa [Fin.sum_univ_add] at h
      have hle₁ : ∀ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1 ≤ k₁ := fun i ↦
        Finset.single_le_sum (f := fun i : Fin d₁ ↦ (α.1 (Fin.castAdd d₂ i)).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hle₂ : ∀ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1 ≤ k₂ := fun j ↦
        Finset.single_le_sum (f := fun j : Fin d₂ ↦ (α.1 (Fin.natAdd d₁ j)).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      if hk1 : k₁ = p then ((polyDegBasis K (Fin d₁) p ⟨fun i ↦ ⟨(α.1 (Fin.castAdd d₂ i)).1, by have := hle₁ i; omega⟩, hk1⟩, 0), 0)
      else if hk0 : k₁ = 0 then ((0, polyDegBasis K (Fin d₂) p ⟨fun j ↦ ⟨(α.1 (Fin.natAdd d₁ j)).1, by have := hle₂ j; omega⟩, by omega⟩), 0)
      else ((0, 0), Pi.single (⟨k₁ - 1, by omega⟩ : Fin (p - 1))
        (polyDegBasis K (Fin d₁) (k₁ - 1 + 1) ⟨fun i ↦ ⟨(α.1 (Fin.castAdd d₂ i)).1, by have := hle₁ i; omega⟩, by omega⟩ ⊗ₜ[K]
         polyDegBasis K (Fin d₂) (p - (k₁ - 1 + 1)) ⟨fun j ↦ ⟨(α.1 (Fin.natAdd d₁ j)).1, by have := hle₂ j; omega⟩, by omega⟩))
  have hmon_add : ∀ {a b : ℕ} (hab : a + b = p) (α₁ : PolyIdx d₁ a) (α₂ : PolyIdx d₂ b),
      let β : PolyIdx (d₁ + d₂) p := ⟨Fin.addCases (fun i ↦ ⟨(α₁.1 i).1, by have := (α₁.1 i).2; omega⟩)
          (fun j ↦ ⟨(α₂.1 j).1, by have := (α₂.1 j).2; omega⟩), by rw [Fin.sum_univ_add]; simp [α₁.2, α₂.2, hab]⟩
      polyHom K in1 (polyDegBasis K (Fin d₁) a α₁).1 * polyHom K in2 (polyDegBasis K (Fin d₂) b α₂).1 =
        (polyDegBasis K (Fin (d₁ + d₂)) p β).1 := fun {a b} hab α₁ α₂ ↦ by
    rw [hren1, hren2, polyDegBasis_val, polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial,
      MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    congr 1; ext t; simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
    · rw [Finsupp.mapDomain_apply (Fin.castAdd_injective d₁ d₂),
        Finsupp.mapDomain_notin_range _ _ (by rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega)]; simp
    · rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega),
        Finsupp.mapDomain_apply (Fin.natAdd_injective d₂ d₁)]; simp
  have hinv_fwd : ψ.comp fwd = LinearMap.id := (polyDegBasis K (Fin (d₁ + d₂)) p).ext fun α ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, Basis.constr_basis]
    split_ifs with hk1 hk0
    · simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero, Finset.sum_const_zero]
      change polyHom K in1 (polyDegBasis K (Fin d₁) p _).1 = (polyDegBasis K (Fin (d₁ + d₂)) p α).1
      rw [hren1, polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]; congr 1; ext t
      have hks : ∑ j : Fin d₂, (α.1 (Fin.natAdd d₁ j)).1 = 0 := by have h := α.2; rw [Fin.sum_univ_add, hk1] at h; omega
      refine Fin.addCases (fun i ↦ by rw [Finsupp.mapDomain_apply (Fin.castAdd_injective d₁ d₂)]; simp)
        (fun j ↦ by rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega)]
                    simp [(Finset.sum_eq_zero_iff.mp hks j (Finset.mem_univ j)).symm]) t
    · simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, add_zero, Finset.sum_const_zero]
      change polyHom K in2 (polyDegBasis K (Fin d₂) p _).1 = (polyDegBasis K (Fin (d₁ + d₂)) p α).1
      rw [hren2, polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]; congr 1; ext t
      refine Fin.addCases (fun i ↦ by rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega)]
                    simp [(Finset.sum_eq_zero_iff.mp hk0 i (Finset.mem_univ i)).symm])
        (fun j ↦ by rw [Finsupp.mapDomain_apply (Fin.natAdd_injective d₂ d₁)]; simp) t
    · simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, Submodule.coe_sum]
      rw [Finset.sum_eq_single (⟨(∑ i : Fin d₁, (α.1 (Fin.castAdd d₂ i)).1) - 1, by omega⟩ : Fin (p - 1))
        (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      change polyHom K in1 _ * polyHom K in2 _ = _
      rw [hmon_add (by omega)]; congr 2; ext t; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) t
  have hfwd_inv : fwd.comp ψ = LinearMap.id := LinearMap.ext fun ⟨⟨f, g⟩, w⟩ ↦ by
    have hdecomp : ((f, g), w) = ((f, 0), 0) + ((0, g), 0) + ∑ i : Fin (p - 1), ((0, 0), Pi.single i (w i)) := by
      ext1
      · ext1 <;> simp
      · funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_add, map_add, map_sum, LinearMap.id_apply]; congr 1
    · congr 1
      · have h1 : (fwd.comp ψ).comp (LinearMap.inl K _ _ |>.comp (LinearMap.inl K _ _)) =
            LinearMap.inl K _ _ |>.comp (LinearMap.inl K _ _) := (polyDegBasis K (Fin d₁) p).ext fun α₁ ↦ by
          simp only [LinearMap.comp_apply, LinearMap.inl_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero, Finset.sum_const_zero]
          have hβ : polyDegHom K in1 p (polyDegBasis K (Fin d₁) p α₁) =
              polyDegBasis K (Fin (d₁ + d₂)) p ⟨Fin.addCases (fun i ↦ α₁.1 i) (fun _ ↦ 0), by rw [Fin.sum_univ_add]; simp [α₁.2]⟩ :=
            Subtype.ext <| by
              change polyHom K in1 (polyDegBasis K (Fin d₁) p α₁).1 = _
              rw [hren1, polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]; congr 1; ext t
              refine Fin.addCases (fun i ↦ by rw [Finsupp.mapDomain_apply (Fin.castAdd_injective d₁ d₂)]; simp)
                (fun j ↦ by rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega)]; simp) t
          rw [hβ, fwd, Basis.constr_basis]; simp [α₁.2]
        exact LinearMap.congr_fun h1 f
      · have h2 : (fwd.comp ψ).comp (LinearMap.inl K _ _ |>.comp (LinearMap.inr K _ _)) =
            LinearMap.inl K _ _ |>.comp (LinearMap.inr K _ _) := (polyDegBasis K (Fin d₂) p).ext fun α₂ ↦ by
          simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ψ, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, add_zero, Finset.sum_const_zero]
          have hβ : polyDegHom K in2 p (polyDegBasis K (Fin d₂) p α₂) =
              polyDegBasis K (Fin (d₁ + d₂)) p ⟨Fin.addCases (fun _ ↦ 0) (fun j ↦ α₂.1 j), by rw [Fin.sum_univ_add]; simp [α₂.2]⟩ :=
            Subtype.ext <| by
              change polyHom K in2 (polyDegBasis K (Fin d₂) p α₂).1 = _
              rw [hren2, polyDegBasis_val, polyDegBasis_val, MvPolynomial.rename_monomial]; congr 1; ext t
              refine Fin.addCases (fun i ↦ by rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega)]; simp)
                (fun j ↦ by rw [Finsupp.mapDomain_apply (Fin.natAdd_injective d₂ d₁)]; simp) t
          rw [hβ, fwd, Basis.constr_basis]; simp [α₂.2, show (0 : ℕ) ≠ p by omega]
        exact LinearMap.congr_fun h2 g
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h3 : ∀ z, fwd (ψ ((0, 0), Pi.single i z)) = ((0, 0), Pi.single i z) := fun z ↦ by
        let B := (polyDegBasis K (Fin d₁) (i.1 + 1)).tensorProduct (polyDegBasis K (Fin d₂) (p - (i.1 + 1)))
        have hlin : (fwd.comp (ψ.comp ((LinearMap.inr K _ _).comp (LinearMap.single K _ i)))) =
            (LinearMap.inr K _ _).comp (LinearMap.single K _ i) := B.ext fun ⟨α₁, α₂⟩ ↦ by
          simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.single_apply, ψ, LinearMap.coe_mk,
            AddHom.coe_mk, map_zero, zero_add]
          rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (fun h ↦ absurd (Finset.mem_univ i) h),
            Pi.single_eq_same, Basis.tensorProduct_apply]
          have hβ : mulMid i (polyDegBasis K (Fin d₁) (i.1 + 1) α₁ ⊗ₜ[K] polyDegBasis K (Fin d₂) (p - (i.1 + 1)) α₂) =
              polyDegBasis K (Fin (d₁ + d₂)) p ⟨Fin.addCases (fun l ↦ ⟨(α₁.1 l).1, by have := (α₁.1 l).2; omega⟩)
                (fun j ↦ ⟨(α₂.1 j).1, by have := (α₂.1 j).2; omega⟩), by rw [Fin.sum_univ_add]; simp [α₁.2, α₂.2]; omega⟩ :=
            Subtype.ext (hmon_add (by omega) α₁ α₂)
          rw [hβ, fwd, Basis.constr_basis]
          have hk1 : (∑ l : Fin d₁, (α₁.1 l).1) = i.1 + 1 := α₁.2
          simp only [Fin.addCases_left, Fin.addCases_right, hk1, show i.1 + 1 ≠ p by omega,
            show i.1 + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]; rfl
        exact LinearMap.congr_fun hlin z
      exact h3 (w i)
  let e := LinearEquiv.ofLinearMap fwd ψ hfwd_inv hinv_fwd
  have hψ_eq : ∀ z, polyDegAct K uSum p (ψ z) = ψ (LinearMap.prodMap
      (LinearMap.prodMap (polyDegAct K u₁ p) (polyDegAct K u₂ p))
      (LinearMap.piMap fun i : Fin (p - 1) ↦ TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))) z) := by
    rintro ⟨⟨f, g⟩, w⟩; apply Subtype.ext
    have hact1 : ∀ q, polyAct K uSum (polyHom K in1 q) = polyHom K in1 (polyAct K u₁ q) := fun q ↦ by
      change ((polyHom K uSum).comp (polyHom K in1)) q = ((polyHom K in1).comp (polyHom K u₁)) q
      rw [← polyHom_comp, ← polyHom_comp, hin1_u]
    have hact2 : ∀ q, polyAct K uSum (polyHom K in2 q) = polyHom K in2 (polyAct K u₂ q) := fun q ↦ by
      change ((polyHom K uSum).comp (polyHom K in2)) q = ((polyHom K in2).comp (polyHom K u₂)) q
      rw [← polyHom_comp, ← polyHom_comp, hin2_u]
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, map_add, map_sum, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
    change polyAct K uSum (polyHom K in1 f.1) + polyAct K uSum (polyHom K in2 g.1) + ∑ i, polyAct K uSum (mulMid i (w i)).1 = _
    rw [hact1, hact2]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    induction w i using TensorProduct.inductionOn with
    | tmul a b => change polyAct K uSum (polyHom K in1 a.1 * polyHom K in2 b.1) = _; rw [map_mul, hact1, hact2]; rfl
    | add _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  refine ⟨e, fun x ↦ e.symm.injective (by change ψ (e (polyDegAct K uSum p x)) = ψ _; rw [← hψ_eq (e x), e.symm_apply_apply, e.symm_apply_apply]), ?_⟩
  let pureX (d : ℕ) (i : Fin d) : PolyDeg K (Fin d) p := ⟨MvPolynomial.X i ^ p, by simpa using (MvPolynomial.isHomogeneous_X K i).pow p⟩
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, purePSubmodule, Submodule.span_le]; rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
    · rw [show pureX (d₁ + d₂) (Fin.castAdd d₂ i) = ψ ((pureX d₁ i, 0), 0) from Subtype.ext (by
        simp [ψ, polyDegHom, hren1, pureX]), show e (ψ ((pureX d₁ i, 0), 0)) = ((pureX d₁ i, 0), 0) from LinearMap.congr_fun hfwd_inv _]
      exact Submodule.mem_prod.mpr ⟨Submodule.mem_prod.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, zero_mem _⟩, (Submodule.mem_bot K).mpr rfl⟩
    · rw [show pureX (d₁ + d₂) (Fin.natAdd d₁ j) = ψ ((0, pureX d₂ j), 0) from Subtype.ext (by
        simp [ψ, polyDegHom, hren2, pureX]), show e (ψ ((0, pureX d₂ j), 0)) = ((0, pureX d₂ j), 0) from LinearMap.congr_fun hfwd_inv _]
      exact Submodule.mem_prod.mpr ⟨Submodule.mem_prod.mpr ⟨zero_mem _, Submodule.subset_span ⟨j, rfl⟩⟩, (Submodule.mem_bot K).mpr rfl⟩
  · rintro ⟨⟨f, g⟩, w⟩ hmem
    have h1 := (Submodule.mem_prod.mp (Submodule.mem_prod.mp hmem).1).1
    have h2 := (Submodule.mem_prod.mp (Submodule.mem_prod.mp hmem).1).2
    have h3 : w = 0 := (Submodule.mem_bot K).mp (Submodule.mem_prod.mp hmem).2; subst h3
    refine ⟨ψ ((f, g), 0), ?_, LinearMap.congr_fun hfwd_inv _⟩
    rw [show ψ ((f, g), 0) = polyDegHom K in1 p f + polyDegHom K in2 p g by simp [ψ]]
    have hle1 : (purePSubmodule K (Fin d₁) p).map (polyDegHom K in1 p) ≤ purePSubmodule K (Fin (d₁ + d₂)) p := by
      rw [Submodule.map_le_iff_le_comap, purePSubmodule, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, show polyDegHom K in1 p (pureX d₁ i) = pureX (d₁ + d₂) (Fin.castAdd d₂ i) from
        Subtype.ext (by simp [polyDegHom, hren1, pureX])]; exact Submodule.subset_span ⟨Fin.castAdd d₂ i, rfl⟩
    have hle2 : (purePSubmodule K (Fin d₂) p).map (polyDegHom K in2 p) ≤ purePSubmodule K (Fin (d₁ + d₂)) p := by
      rw [Submodule.map_le_iff_le_comap, purePSubmodule, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, show polyDegHom K in2 p (pureX d₂ j) = pureX (d₁ + d₂) (Fin.natAdd d₁ j) from
        Subtype.ext (by simp [polyDegHom, hren2, pureX])]; exact Submodule.subset_span ⟨Fin.natAdd d₁ j, rfl⟩
    exact add_mem (hle1 ⟨f, h1, rfl⟩) (hle2 ⟨g, h2, rfl⟩)

end PrivateHelpers

public section

/-! ### Elementary Degeneration Moves -/

section ElementaryMoves

/-- The change in `sdim` (in `ZMod p`) produced by an elementary degeneration move
`J_a ⊕ J_e → J_{a+1} ⊕ J_{e-1}` (`1 ≤ e ≤ a`). -/
@[expose] def moveSdimChange (p a e : ℕ) : ZMod p :=
  let w (k : ℕ) : ZMod p := (-1 : ZMod p) ^ (k + 1) * (k : ZMod p)
  w (a + 1) + w (e - 1) - w a - w e

/-- **Moves-check Lemma 1.1(b)**: exact `sdim` change and neutrality criterion for an elementary move
`J_a ⊕ J_e → J_{a+1} ⊕ J_{e-1}` (`1 ≤ e ≤ a`). -/
theorem elementary_move_sdim_change (p : ℕ) {a e : ℕ} (he : 1 ≤ e) (hea : e ≤ a) :
    moveSdimChange p a e = 4 * ∑ k ∈ Finset.Icc e a, ((-1 : ZMod p) ^ k * (k : ZMod p)) ∧
    (Odd (a - e + 1) →
      moveSdimChange p a e = 2 * (-1 : ZMod p) ^ e * ((a + e : ℕ) : ZMod p) ∧
      (p.Prime → Odd p → (moveSdimChange p a e = 0 ↔ p ∣ a + e))) ∧
    (Even (a - e + 1) →
      moveSdimChange p a e = 2 * (-1 : ZMod p) ^ a * ((a - e + 1 : ℕ) : ZMod p) ∧
      (p.Prime → Odd p → (moveSdimChange p a e = 0 ↔ p ∣ a - e + 1))) := by
  have hsum_int : ∀ t : ℕ, 4 * ∑ k ∈ Finset.Icc e (e + t), ((-1 : ℤ) ^ k * (k : ℤ)) =
      (-1 : ℤ) ^ (e + t + 2) * ((e + t + 1 : ℕ) : ℤ) + (-1 : ℤ) ^ e * ((e - 1 : ℕ) : ℤ) -
      (-1 : ℤ) ^ (e + t + 1) * ((e + t : ℕ) : ℤ) - (-1 : ℤ) ^ (e + 1) * (e : ℤ) := fun t ↦ by
    induction t with
    | zero => cases e with | zero => omega | succ e' => simp; push_cast; ring
    | succ t ih =>
      rw [show Finset.Icc e (e + (t + 1)) = insert (e + (t + 1)) (Finset.Icc e (e + t)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp), mul_add, ih]
      push_cast; ring
  have hpart1 : moveSdimChange p a e = 4 * ∑ k ∈ Finset.Icc e a, ((-1 : ZMod p) ^ k * (k : ZMod p)) := by
    have hc := congrArg (Int.cast (R := ZMod p)) (hsum_int (a - e))
    rw [Nat.add_sub_of_le hea] at hc; push_cast at hc
    rw [moveSdimChange]; dsimp only; rw [Nat.sub_add_cancel he]; exact hc.symm
  have hunit2 : ∀ hp : p.Prime, Odd p → IsUnit (2 : ZMod p) := fun hp hp_odd ↦ by
    have : Fact p.Prime := ⟨hp⟩
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  refine ⟨hpart1, fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have ha : a = e + 2 * m := by omega
    have hform : moveSdimChange p a e = 2 * (-1 : ZMod p) ^ e * ((a + e : ℕ) : ZMod p) := by
      have hz : 4 * ∑ k ∈ Finset.Icc e (e + 2 * m), ((-1 : ℤ) ^ k * (k : ℤ)) =
          2 * (-1 : ℤ) ^ e * ((e + 2 * m + e : ℕ) : ℤ) := by
        rw [hsum_int (2 * m)]; cases e with
        | zero => omega
        | succ e' =>
          simp only [Nat.add_sub_cancel]
          rw [show (-1 : ℤ) ^ (e' + 1 + 2 * m + 2) = (-1 : ℤ) ^ (e' + 1) by
              rw [show e' + 1 + 2 * m + 2 = (e' + 1) + 2 * (m + 1) by omega, pow_add, pow_mul]; norm_num,
            show (-1 : ℤ) ^ (e' + 1 + 2 * m + 1) = -((-1 : ℤ) ^ (e' + 1)) by
              rw [show e' + 1 + 2 * m + 1 = (e' + 1) + 2 * m + 1 by omega, pow_succ, pow_add, pow_mul]; norm_num]
          push_cast; ring
      have hc := congrArg (Int.cast (R := ZMod p)) hz; rw [← ha] at hc; push_cast at hc; rw [hpart1, hc]
    refine ⟨hform, fun hp hp_odd ↦ ?_⟩; have : Fact p.Prime := ⟨hp⟩
    rw [hform, ((hunit2 hp hp_odd).mul (isUnit_one.neg.pow e)).mul_right_eq_zero, ZMod.natCast_eq_zero_iff]
  · have ha : a = e + (2 * (m - 1) + 1) := by omega
    have hL : a - e + 1 = 2 * (m - 1) + 2 := by omega
    have hform : moveSdimChange p a e = 2 * (-1 : ZMod p) ^ a * ((a - e + 1 : ℕ) : ZMod p) := by
      have hz : 4 * ∑ k ∈ Finset.Icc e (e + (2 * (m - 1) + 1)), ((-1 : ℤ) ^ k * (k : ℤ)) =
          2 * (-1 : ℤ) ^ (e + (2 * (m - 1) + 1)) * ((2 * (m - 1) + 2 : ℕ) : ℤ) := by
        rw [hsum_int (2 * (m - 1) + 1)]; cases e with
        | zero => omega
        | succ e' =>
          simp only [Nat.add_sub_cancel]
          rw [show (-1 : ℤ) ^ (e' + 1 + (2 * (m - 1) + 1) + 2) = -((-1 : ℤ) ^ (e' + 1)) by
              rw [show e' + 1 + (2 * (m - 1) + 1) + 2 = (e' + 1) + 2 * m + 1 by omega, pow_succ, pow_add, pow_mul]; norm_num,
            show (-1 : ℤ) ^ (e' + 1 + (2 * (m - 1) + 1) + 1) = (-1 : ℤ) ^ (e' + 1) by
              rw [show e' + 1 + (2 * (m - 1) + 1) + 1 = (e' + 1) + 2 * m by omega, pow_add, pow_mul]; norm_num,
            show (-1 : ℤ) ^ (e' + 1 + (2 * (m - 1) + 1)) = -((-1 : ℤ) ^ (e' + 1)) by
              rw [show e' + 1 + (2 * (m - 1) + 1) = (e' + 1) + 2 * (m - 1) + 1 by omega, pow_succ, pow_add, pow_mul]; norm_num]
          push_cast; ring
      have hc := congrArg (Int.cast (R := ZMod p)) hz; rw [← ha, ← hL] at hc; push_cast at hc; rw [hpart1, hc]
    refine ⟨hform, fun hp hp_odd ↦ ?_⟩; have : Fact p.Prime := ⟨hp⟩
    rw [hform, ((hunit2 hp hp_odd).mul (isUnit_one.neg.pow a)).mul_right_eq_zero, ZMod.natCast_eq_zero_iff]

/-- **Moves-check Lemma 1.2**: over `C_p` (`p` odd prime), no elementary move with
`1 ≤ e ≤ a ≤ p - 1` is neutral. -/
theorem no_neutral_elementary_move_Cp (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    {a e : ℕ} (he : 1 ≤ e) (hea : e ≤ a) (hap : a ≤ p - 1) : moveSdimChange p a e ≠ 0 := by
  have h1 := elementary_move_sdim_change p he hea
  rcases Nat.even_or_odd (a - e + 1) with hev | hodd
  · intro h0; have := Nat.le_of_dvd (by omega) (((h1.2.2 hev).2 hp hp_odd).mp h0); omega
  · intro h0; obtain ⟨k, hk⟩ := ((h1.2.1 hodd).2 hp hp_odd).mp h0
    have hk1 : k = 1 := by
      have hge1 : 1 ≤ k := by by_contra h; have : k = 0 := by omega; subst this; omega
      have hlt2 : k < 2 := by by_contra h; have : 2 * p ≤ p * k := by nlinarith; omega
      omega
    subst hk1; obtain ⟨m, hm⟩ := hodd; obtain ⟨t, ht⟩ := hp_odd; omega

end ElementaryMoves

/-! ### Degree-`p` Strand, Cartier Cohomology, `E`-Module Structure, and Pairing Checks -/

section DegreePStrand

variable (K : Type*) [Field K]

/-- Degree-`p` strand `N_b = S^{p - b}(K^d) ⊗ Λ^b(K^d)`, reusing `KoszulSubTerm K d 0 p b`. -/
@[expose] abbrev DegPStrand (p d b : ℕ) : Type _ := KoszulSubTerm K d 0 p b
/-- Cast equivalence between equal-degree strand spaces. -/
@[expose] noncomputable def degPStrandCongr {p d b₁ b₂ : ℕ} (h : b₁ = b₂) :
    DegPStrand K p d b₁ ≃ₗ[K] DegPStrand K p d b₂ := koszulSubCongr K h
/-- Induced `u`-action `S^{p-b}(u) ⊗ Λ^b(u)` on `N_b`. -/
@[expose] noncomputable def strandAct {p d : ℕ} (u : Module.End K (Fin d → K)) (b : ℕ) :
    Module.End K (DegPStrand K p d b) := koszulSubAct K u u p b
/-- Koszul differential `κ_b : N_b →ₗ N_{b - 1}` (`1 ≤ b ≤ p`). -/
@[expose] noncomputable def strandKappa (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) :
    DegPStrand K p d b →ₗ[K] DegPStrand K p d (b - 1) := koszulSubDiff K d 0 p b hb hbp
/-- de Rham differential `d_b : N_b →ₗ N_{b + 1}` (`b < p`). -/
noncomputable def strandDiff (p d b : ℕ) (_hbp : b < p) :
    DegPStrand K p d b →ₗ[K] DegPStrand K p d (b + 1) := strandDiffAux K p d b
/-- Composite operator `T_b = κ_{b+1} ∘ d_b` on `N_b` (`b < p`). -/
noncomputable def strandT (p d b : ℕ) (hbp : b < p) : Module.End K (DegPStrand K p d b) :=
  strandTAux K p d b hbp
/-- Degree-shifted Koszul map `κ_{b+1} : N_{b+1} →ₗ N_b` (`b < p`). -/
noncomputable def strandKappaShift (p d b : ℕ) (h : b < p) :
    DegPStrand K p d (b + 1) →ₗ[K] DegPStrand K p d b :=
  (degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp (strandKappa K p d (b + 1) (Nat.succ_pos b) h)
/-- Degree-shifted de Rham map `d_{b-1} : N_{b-1} →ₗ N_b` (`1 ≤ b ≤ p`). -/
noncomputable def strandDiffPrev (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) :
    DegPStrand K p d (b - 1) →ₗ[K] DegPStrand K p d b :=
  (degPStrandCongr K (Nat.sub_add_cancel hb)).toLinearMap.comp (strandDiff K p d (b - 1) (by omega))
/-- Canonical filtration bottom piece `I_b = im T_b` (`b < p`) and `⊥` (`b ≥ p`). -/
noncomputable def strandI (p d b : ℕ) : Submodule K (DegPStrand K p d b) :=
  if h : b < p then LinearMap.range (strandT K p d b h) else ⊥
/-- Canonical filtration top piece `K_b = ker T_b` (`b < p`) and `⊤` (`b ≥ p`). -/
noncomputable def strandK (p d b : ℕ) : Submodule K (DegPStrand K p d b) :=
  if h : b < p then LinearMap.ker (strandT K p d b h) else ⊤
/-- Canonical filtration middle piece `S_b = κ(N_{b+1}) + d(N_{b-1})` (`1 ≤ b ≤ p`). -/
noncomputable def strandS (p d b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p) : Submodule K (DegPStrand K p d b) :=
  (if h : b < p then LinearMap.range (strandKappaShift K p d b h) else ⊥) ⊔
    LinearMap.range (strandDiffPrev K p d b hb hbp)
/-- Equivariant linear isomorphism of two `K`-modules with endomorphisms. -/
@[expose] def EquivEnd {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : Module.End K M) (g : Module.End K N) : Prop := ∃ e : M ≃ₗ[K] N, ∀ x, e (f x) = g (e x)
/-- Induced endomorphism on a quotient `M ⧸ P` for an `f`-invariant submodule `P`. -/
@[expose] noncomputable def strandQuotAct {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (P : Submodule K M) (hP : ∀ x ∈ P, f x ∈ P) : Module.End K (M ⧸ P) :=
  Submodule.mapQ P P f hP

/-- **Koszul exactness, Cartier cohomology, and bicomplex identities on `N_b`**
(`results/half-spin-oddp-cartier-check.md` §§2.1–2.2). -/
theorem degPStrand_koszul_and_cartier (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    (∀ b (hb : 1 ≤ b) (hbp : b ≤ p) x, strandKappa K p d b hb hbp (strandAct K u b x) =
      strandAct K u (b - 1) (strandKappa K p d b hb hbp x)) ∧
    (∀ b (hbp : b < p) x, strandDiff K p d b hbp (strandAct K u b x) =
      strandAct K u (b + 1) (strandDiff K p d b hbp x)) ∧
    (∀ b (hb : 1 ≤ b) (hbp : b < p), LinearMap.ker (strandKappa K p d b hb (le_of_lt hbp)) =
      LinearMap.range ((degPStrandCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp
        (strandKappa K p d (b + 1) (by omega) hbp))) ∧
    (LinearMap.ker (strandKappa K p d p (Fact.out : p.Prime).pos (le_refl p)) = ⊥) ∧
    (LinearMap.range (strandKappa K p d 1 (le_refl 1) (Fact.out : p.Prime).pos) = ⊤) ∧
    (finrank K (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos)) = d) ∧
    (∀ b (hb : 2 ≤ b) (hbp : b < p), LinearMap.ker (strandDiff K p d b hbp) =
      LinearMap.range ((degPStrandCongr K (Nat.sub_add_cancel (by omega : 1 ≤ b))).toLinearMap.comp
        (strandDiff K p d (b - 1) (by omega)))) ∧
    (LinearMap.range ((degPStrandCongr K (Nat.sub_add_cancel (Fact.out : p.Prime).pos)).toLinearMap.comp
      (strandDiff K p d (p - 1) (by have := (Fact.out : p.Prime).pos; omega))) = ⊤) ∧
    (∀ b (hbp : b < p), strandT K p d b hbp ∘ₗ strandT K p d b hbp = 0) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hks := koszulSub_exact K (m := d) (w := 0) (r := p) hp_pos u u 0
    (fun v ↦ by simp [subIncl_zero]) (fun _ ↦ funext fun i ↦ i.elim0)
  have hanti := strandDiff_comp_strandKappa_add_eq_zero_aux K p d
  have hhom := strandDiff_homotopy_eq K p d
  refine ⟨hks.1, fun b _ x ↦ strandDiffAux_equivariant K p d b u x, hks.2.2.2.2.1, hks.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub := polyDeg_fin0_subsingleton K hp_pos
    have htop : LinearMap.ker (polyDegQuot K d 0 p) = ⊤ := eq_top_iff.mpr fun f _ ↦ Subsingleton.elim _ _
    rw [hks.2.2.2.1, LinearMap.range_comp] at htop
    exact eq_top_iff.mpr fun y _ ↦ by
      rcases (htop.symm ▸ Submodule.mem_top : koszulSubZeroEquiv K d 0 p y ∈ _) with ⟨x, hx, hxy⟩
      exact (koszulSubZeroEquiv K d 0 p).injective hxy ▸ hx
  · obtain ⟨e, _, hmap, hfin⟩ := degPStrand0_equiv_polyDeg K p d u
    rw [← (e.submoduleMap _).finrank_eq.symm, hmap, hfin]
  · intro b hb hbp; obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have hgood : ∀ (α : PolyIdx d (p - (m + 1))) (S : Set.powersetCard (Fin d) (m + 1)),
        (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg α S i ∧ strandMultiDeg α S i < p).Nonempty := fun α S ↦ by
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by rw [S.2]; omega : 1 < S.1.card)
      refine ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, by simp [strandMultiDeg, hi₁], ?_⟩⟩
      have hs := sum_strandMultiDeg (le_of_lt hbp) α S
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at hs
      have hle := Finset.single_le_sum (f := fun l ↦ strandMultiDeg α S l) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)
      have h2 : 0 < strandMultiDeg α S i₂ := by simp [strandMultiDeg, hi₂]
      omega
    have hid : ((strandDiffAux K p d m).comp (strandDiffHomotopy K p d m (by omega))) +
        ((strandDiffHomotopy K p d (m + 1) hbp).comp (strandDiffAux K p d (m + 1))) = LinearMap.id :=
      (strandBasis K p d (m + 1)).ext fun ⟨α, S⟩ ↦ hhom.2.1 m hbp α S (hgood α S)
    refine le_antisymm (fun x hx ↦ ?_) (by rintro _ ⟨y, rfl⟩; exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (strandDiffAux_sq K p d m) y))
    have h1 := LinearMap.congr_fun hid x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.mem_ker.mp hx, map_zero, add_zero] at h1
    exact ⟨strandDiffHomotopy K p d m (by omega) x, h1⟩
  · refine eq_top_iff.mpr fun y _ ↦ ⟨strandDiffHomotopy K p d (p - 1) (by omega) ((degPStrandCongr K (Nat.sub_add_cancel hp_pos)).symm y), ?_⟩
    have hid : ((degPStrandCongr K (Nat.sub_add_cancel hp_pos)).toLinearMap.comp
        ((strandDiffAux K p d (p - 1)).comp ((strandDiffHomotopy K p d (p - 1) (by omega)).comp
          (degPStrandCongr K (Nat.sub_add_cancel hp_pos).symm).toLinearMap))) = LinearMap.id :=
      (strandBasis K p d p).ext fun ⟨α, S⟩ ↦ hhom.2.2 α S
    exact LinearMap.congr_fun hid y
  · intro b hbp; by_cases hb0 : b = 0
    · subst hb0; rw [show strandT K p d 0 hbp = 0 from LinearMap.ext fun x ↦ by simpa [strandT, strandTAux] using LinearMap.congr_fun hanti.1 x, LinearMap.zero_comp]
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have hT : strandT K p d b hbp = -((degPStrandCongr K (Nat.sub_add_cancel hb1)).toLinearMap.comp
          ((strandDiffAux K p d (b - 1)).comp (strandKappa K p d b hb1 (le_of_lt hbp)))) :=
        eq_neg_of_add_eq_zero_right (hanti.2.1 b hb1 hbp)
      apply LinearMap.ext; intro x; simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [LinearMap.congr_fun hT (strandT K p d b hbp x)]
      have hkk : strandKappa K p d b hb1 (le_of_lt hbp) (strandT K p d b hbp x) = 0 :=
        LinearMap.mem_ker.mp ((hks.2.2.2.2.1 b hb1 hbp).symm ▸ ⟨strandDiffAux K p d b x, rfl⟩)
      simp [hkk]

/-- **Cartier `H^1_dR` dimension**: `dim (ker d_1 / im d_0) = d` in prime characteristic `p`. -/
theorem degPStrand_cartier_H1_finrank (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    finrank K (Subquot (LinearMap.ker (strandDiff K p d 1 hp1)) (LinearMap.range (strandDiff K p d 0 hp0))) = d := by
  intro hp1 hp0; have hhom := strandDiff_homotopy_eq K p d
  let S1 (j : Fin d) : Set.powersetCard (Fin d) 1 := ⟨{j}, Finset.card_singleton j⟩
  let α1 (j : Fin d) : PolyIdx d (p - 1) :=
    ⟨fun i ↦ ⟨if i = j then p - 1 else 0, by split_ifs <;> omega⟩, by simp [Finset.sum_ite_eq']⟩
  let cart1 (j : Fin d) : DegPStrand K p d 1 := strandBasis K p d 1 (α1 j, S1 j)
  have hcart1_ker : ∀ j : Fin d, cart1 j ∈ LinearMap.ker (strandDiff K p d 1 hp1) := fun j ↦ by
    rw [LinearMap.mem_ker, show cart1 j = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ (α1 j) (S1 j)]
    change (∑ l : Fin d, TensorProduct.map _ _ _) = 0; refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [TensorProduct.map_tmul]; by_cases hlj : l = j
    · subst hlj
      have hw0 : strandWedgeE K d 1 l ((Pi.basisFun K (Fin d)).exteriorPower 1 (S1 l)) = 0 := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti]
        have he0 : Set.powersetCard.ofFinEmbEquiv.symm (S1 l) (0 : Fin 1) = l := by
          have hm : _ ∈ (S1 l).1 := by rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact Finset.orderEmbOfFin_mem (S1 l).1 (S1 l).2 0
          simpa [S1] using hm
        exact (exteriorPower.ιMulti K 2).map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp [Pi.basisFun_apply, he0]) (Fin.zero_ne_one (n := 0))
      rw [hw0, TensorProduct.tmul_zero]
    · have hp0' : strandPderiv K p d 1 l (polyDegBasis K (Fin d) (p - 1) (α1 j)) = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv l _ = 0; rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]; simp [α1, hlj]
      rw [hp0', TensorProduct.zero_tmul]
  let isGood1 := fun idx : PolyIdx d (p - 1) × Set.powersetCard (Fin d) 1 ↦
    (Finset.univ.filter fun i : Fin d ↦ 0 < strandMultiDeg idx.1 idx.2 i ∧ strandMultiDeg idx.1 idx.2 i < p).Nonempty
  have hnotA_iff : ∀ idx, (¬ isGood1 idx) ↔ ∃ j : Fin d, idx = (α1 j, S1 j) := fun ⟨α, S⟩ ↦ by
    refine ⟨fun hnot ↦ ?_, fun ⟨j, hEq⟩ ⟨i, hi⟩ ↦ by
      subst hEq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, strandMultiDeg, α1, S1, Finset.mem_singleton] at hi
      by_cases hij : i = j <;> [· subst hij; simp at hi; omega; simp [hij] at hi]⟩
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp S.2
    have h0p : ∀ i, strandMultiDeg α S i = 0 ∨ strandMultiDeg α S i = p := fun i ↦ by
      have hle : strandMultiDeg α S i ≤ p := by
        have := Finset.single_le_sum (f := fun l ↦ strandMultiDeg α S l) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        rwa [sum_strandMultiDeg (le_of_lt hp1) α S] at this
      by_contra hne; push Not at hne; exact hnot ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
    have hμj : strandMultiDeg α S j = p := (h0p j).resolve_left (by simp [strandMultiDeg, hj])
    refine ⟨j, Prod.ext (Subtype.ext <| funext fun i ↦ Fin.ext ?_) (Subtype.ext hj)⟩
    by_cases hij : i = j
    · subst hij; simp only [strandMultiDeg, hj, Finset.mem_singleton, ↓reduceIte] at hμj; simp only [α1, ↓reduceIte]; omega
    · simp only [α1, hij, ↓reduceIte]
      have hμi : strandMultiDeg α S i = 0 := (h0p i).resolve_right fun hpi ↦ by
        have hs := sum_strandMultiDeg (le_of_lt hp1) α S
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hμj] at hs
        have := Finset.single_le_sum (f := fun l ↦ strandMultiDeg α S l) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩); omega
      simpa [strandMultiDeg, hj, hij] using hμi
  let goodSpan : Submodule K (DegPStrand K p d 1) := Submodule.span K ((strandBasis K p d 1) '' {idx | isGood1 idx})
  have him_le : LinearMap.range (strandDiff K p d 0 hp0) ≤ goodSpan := by
    rintro _ ⟨x, rfl⟩; rw [← (strandBasis K p d 0).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun ⟨α, S⟩ _ ↦ Submodule.smul_mem _ _ ?_
    rw [show strandBasis K p d 0 (α, S) = _ ⊗ₜ[K] _ from Basis.tensorProduct_apply _ _ α S]
    change (∑ j : Fin d, TensorProduct.map _ _ _) ∈ goodSpan
    refine Submodule.sum_mem _ fun j _ ↦ ?_; simp only [TensorProduct.map_tmul]
    by_cases hαj : (α.1 j).1 = 0 ∨ (α.1 j).1 = p
    · have hp0' : strandPderiv K p d 0 j (polyDegBasis K (Fin d) (p - 0) α) = 0 := Subtype.ext <| by
        change MvPolynomial.pderiv j _ = 0; rw [polyDegBasis_val, MvPolynomial.pderiv_monomial]
        rcases hαj with h | h <;> simp [h]
      rw [hp0', TensorProduct.zero_tmul]; exact zero_mem _
    · push Not at hαj; have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp S.2
      have hle : (α.1 j).1 ≤ p := by
        have := Finset.single_le_sum (f := fun l ↦ (α.1 l).1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        simpa [α.2] using this
      let α' := strandSubOne hp0 α j (Nat.pos_of_ne_zero hαj.1)
      have hpd : strandPderiv K p d 0 j (polyDegBasis K (Fin d) (p - 0) α) = ((α.1 j).1 : K) • polyDegBasis K (Fin d) (p - 1) α' :=
        Subtype.ext <| by
          change MvPolynomial.pderiv j _ = _; rw [SetLike.val_smul, polyDegBasis_val, polyDegBasis_val,
            MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial, smul_eq_mul, one_mul, mul_one]
          congr 1; ext i; simp [Finsupp.single_apply, eq_comm, α', strandSubOne]
      have hw : strandWedgeE K d 0 j ((Pi.basisFun K (Fin d)).exteriorPower 0 S) = (Pi.basisFun K (Fin d)).exteriorPower 1 (S1 j) := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, strandWedgeE_ιMulti,
          exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        congr 1; funext t; rw [Fin.eq_zero t]; simp only [Fin.cons_zero, Function.comp_apply, Pi.basisFun_apply]
        have hm : Set.powersetCard.ofFinEmbEquiv.symm (S1 j) (0 : Fin 1) ∈ (S1 j).1 := by
          rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact Finset.orderEmbOfFin_mem (S1 j).1 (S1 j).2 0
        rw [show Set.powersetCard.ofFinEmbEquiv.symm (S1 j) 0 = j by simpa [S1] using hm]
      rw [hpd, hw, ← TensorProduct.smul_tmul', ← Basis.tensorProduct_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α', S1 j), ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, by simp [strandMultiDeg, α', strandSubOne, S1]; omega⟩⟩, rfl⟩)
  let φ : (Fin d → K) →ₗ[K] Subquot (LinearMap.ker (strandDiff K p d 1 hp1)) (LinearMap.range (strandDiff K p d 0 hp0)) :=
    ((LinearMap.range (strandDiff K p d 0 hp0)).comap (LinearMap.ker (strandDiff K p d 1 hp1)).subtype).mkQ.comp
      { toFun := fun c ↦ ⟨∑ j : Fin d, c j • cart1 j, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcart1_ker j)⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [Finset.smul_sum, mul_smul]) }
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]; intro c hc
      have hgood : ∑ j : Fin d, c j • cart1 j ∈ goodSpan :=
        him_le ((Submodule.Quotient.mk_eq_zero _).mp hc)
      have hdisj : Disjoint (Submodule.span K (Set.range cart1)) goodSpan := by
        rw [show Set.range cart1 = (strandBasis K p d 1) '' {idx | ¬ isGood1 idx} from by
          ext v; simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
          exact ⟨fun ⟨j, hj⟩ ↦ ⟨(α1 j, S1 j), (hnotA_iff _).mpr ⟨j, rfl⟩, hj⟩,
            fun ⟨idx, hnot, hv⟩ ↦ let ⟨j, hj⟩ := (hnotA_iff idx).mp hnot; ⟨j, hj ▸ hv⟩⟩]
        exact (strandBasis K p d 1).linearIndependent.disjoint_span_image (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2)
      have h0 : ∑ j : Fin d, c j • cart1 j = 0 := Submodule.disjoint_def.mp hdisj _
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) hgood
      have hli : LinearIndependent K cart1 := (strandBasis K p d 1).linearIndependent.comp _
        fun _ _ h ↦ Finset.singleton_injective (congrArg (fun q : _ × Set.powersetCard (Fin d) 1 ↦ q.2.1) h)
      exact funext (Fintype.linearIndependent_iff.mp hli c h0)
    · intro q; rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hx⟩, rfl⟩
      refine ⟨fun j ↦ (strandBasis K p d 1).repr x (α1 j, S1 j), ?_⟩
      rw [show φ _ = Submodule.Quotient.mk _ from rfl, Submodule.Quotient.eq]
      change (∑ j, (strandBasis K p d 1).repr x (α1 j, S1 j) • cart1 j) - x ∈ LinearMap.range (strandDiff K p d 0 hp0)
      have hcalc : strandDiffAux K p d 0 (strandDiffHomotopy K p d 0 hp0 x) =
          ∑ idx ∈ Finset.univ.filter isGood1, (strandBasis K p d 1).repr x idx • strandBasis K p d 1 idx := by
        have hhd : strandDiffHomotopy K p d 1 hp1 (strandDiffAux K p d 1 x) = 0 := by
          rw [LinearMap.mem_ker.mp hx, map_zero]
        rw [← add_zero (strandDiffAux K p d 0 _), ← hhd]
        conv_lhs => rw [← (strandBasis K p d 1).sum_repr x]
        rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ isGood1]
        rw [Finset.sum_congr rfl (fun idx hidx ↦ by
            rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, hhom.2.1 0 hp1 idx.1 idx.2 (Finset.mem_filter.mp hidx).2]),
          Finset.sum_eq_zero (fun idx hidx ↦ by
            have hnot := (Finset.mem_filter.mp hidx).2; obtain ⟨j, hj⟩ := (hnotA_iff idx).mp hnot
            rw [map_smul, map_smul, map_smul, map_smul,
              show strandDiffHomotopy K p d 0 hp0 (strandBasis K p d 1 idx) = 0 by
                rw [strandDiffHomotopy, Basis.constr_basis]; simp only [hnot, ↓reduceDIte],
              map_zero, smul_zero, show strandBasis K p d 1 idx = cart1 j from congrArg _ hj,
              LinearMap.mem_ker.mp (hcart1_ker j), map_zero, smul_zero, add_zero]), add_zero]
      have hbad : ∑ idx ∈ Finset.univ.filter (fun idx ↦ ¬ isGood1 idx),
          (strandBasis K p d 1).repr x idx • strandBasis K p d 1 idx =
          ∑ j : Fin d, (strandBasis K p d 1).repr x (α1 j, S1 j) • cart1 j :=
        Finset.sum_bij (fun idx h ↦ Classical.choose ((hnotA_iff idx).mp (Finset.mem_filter.mp h).2))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ h₁ _ h₂ heq ↦ (Classical.choose_spec ((hnotA_iff _).mp (Finset.mem_filter.mp h₁).2)).trans
            (heq ▸ (Classical.choose_spec ((hnotA_iff _).mp (Finset.mem_filter.mp h₂).2)).symm))
          (fun j _ ↦ ⟨(α1 j, S1 j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnotA_iff _).mpr ⟨j, rfl⟩⟩,
            (Finset.singleton_injective (congrArg (fun q : _ × Set.powersetCard (Fin d) 1 ↦ q.2.1)
              (Classical.choose_spec ((hnotA_iff _).mp ((hnotA_iff _).mpr ⟨j, rfl⟩))))).symm⟩)
          (fun idx h ↦ by conv_lhs => rw [Classical.choose_spec ((hnotA_iff idx).mp (Finset.mem_filter.mp h).2)])
      exact ⟨-strandDiffHomotopy K p d 0 hp0 x, by
        change strandDiffAux K p d 0 _ = _; rw [map_neg, hcalc,
          show x = (∑ idx ∈ Finset.univ.filter isGood1, (strandBasis K p d 1).repr x idx • strandBasis K p d 1 idx) +
            ∑ j : Fin d, (strandBasis K p d 1).repr x (α1 j, S1 j) • cart1 j by
            rw [← hbad, Finset.sum_filter_add_sum_filter_not, (strandBasis K p d 1).sum_repr x]]; abel⟩
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq, finrank_fin_fun]

/-- **Cartier-check Step 3**: for every odd prime `p`, `d`, and `u : End_K(K^d)`, the homology
`H = ker d_{p-1} / im κ_p` is `u`-equivariantly isomorphic to `I_{p-2} = im (κ_{p-1} ∘ d_{p-2})`. -/
theorem degPStrand_H_equiv_im_T (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; obtain ⟨t, ht⟩ := hp_odd; omega
    have hker_inv : ∀ x ∈ LinearMap.ker (strandDiff K p d (p - 1) (by omega)),
        strandAct K u (p - 1) x ∈ LinearMap.ker (strandDiff K p d (p - 1) (by omega)) := fun x hx ↦ by
      rw [LinearMap.mem_ker, (degPStrand_koszul_and_cartier K p d u).2.1, LinearMap.mem_ker.mp hx, map_zero]
    have hkap_inv : ∀ x ∈ LinearMap.range (strandKappa K p d p (by omega) le_rfl),
        strandAct K u (p - 1) x ∈ LinearMap.range (strandKappa K p d p (by omega) le_rfl) := by
      rintro _ ⟨y, rfl⟩; exact ⟨strandAct K u p y, (degPStrand_koszul_and_cartier K p d u).1 p (by omega) le_rfl y⟩
    have him_inv : ∀ x ∈ LinearMap.range (strandT K p d (p - 2) (by omega)),
        strandAct K u (p - 2) x ∈ LinearMap.range (strandT K p d (p - 2) (by omega)) := by
      rintro _ ⟨y, rfl⟩; refine ⟨strandAct K u (p - 2) y, ?_⟩
      simp only [strandT, strandTAux, LinearMap.comp_apply, LinearEquiv.coe_coe, strandDiffAux_equivariant]
      rw [(degPStrand_koszul_and_cartier K p d u).1 (p - 2 + 1) (by omega) (by omega)]; rfl
    ∃ e : Subquot (LinearMap.ker (strandDiff K p d (p - 1) (by omega)))
            (LinearMap.range (strandKappa K p d p (by omega) le_rfl)) ≃ₗ[K]
          LinearMap.range (strandT K p d (p - 2) (by omega)),
      ∀ q, e (subquotEnd (strandAct K u (p - 1)) hker_inv hkap_inv q) =
        ((strandAct K u (p - 2)).restrict him_inv) (e q) := by
  intro hp3 hker_inv hkap_inv him_inv
  have hkc := degPStrand_koszul_and_cartier K p d u
  let κ1 : DegPStrand K p d (p - 1) →ₗ[K] DegPStrand K p d (p - 2) :=
    (degPStrandCongr K (by omega : p - 1 - 1 = p - 2)).toLinearMap.comp (strandKappa K p d (p - 1) (by omega) (by omega))
  have hT_eq : ∀ y, κ1 (degPStrandCongr K (by omega : p - 2 + 1 = p - 1) (strandDiff K p d (p - 2) (by omega) y)) =
      strandT K p d (p - 2) (by omega) y := by
    have hgen : ∀ (m b : ℕ) (hm : m < p) (hmb : m + 1 = b) (hb : 1 ≤ b) (hbp : b ≤ p) (y : DegPStrand K p d m),
        degPStrandCongr K (by omega : b - 1 = m) (strandKappa K p d b hb hbp (degPStrandCongr K hmb (strandDiff K p d m hm y))) =
          strandT K p d m hm y := fun m b hm hmb _ _ _ ↦ by subst hmb; rfl
    exact fun y ↦ hgen (p - 2) (p - 1) (by omega) (by omega) (by omega) (by omega) y
  have hd_rng : LinearMap.ker (strandDiff K p d (p - 1) (by omega)) =
      LinearMap.range ((degPStrandCongr K (by omega : p - 2 + 1 = p - 1)).toLinearMap.comp (strandDiff K p d (p - 2) (by omega))) := by
    rw [hkc.2.2.2.2.2.2.1 (p - 1) (by omega) (by omega)]
    exact (fun {m b} (hb : 1 ≤ b) (h : m = b - 1) (hm : m < p) ↦ by subst h; rfl) (b := p - 1) (by omega) rfl (by omega)
  have hκ_ker : LinearMap.ker κ1 = LinearMap.range (strandKappa K p d p (by omega) le_rfl) := by
    have h1 : LinearMap.ker κ1 = LinearMap.ker (strandKappa K p d (p - 1) (by omega) (by omega)) := by ext x; simp [κ1]
    rw [h1, hkc.2.2.1 (p - 1) (by omega) (by omega)]
    exact (fun {m b} (hm : m < p) (hmb : m + 1 = b) (hb : 1 ≤ b) (hbp : b ≤ p) ↦ by subst hmb; rfl)
      (m := p - 1) (b := p) (by omega) (by omega) (by omega) le_rfl
  exact equivariant_subquot_iso K κ1 (strandAct K u (p - 1)) (strandAct K u (p - 2))
    (fun x ↦ by
      change degPStrandCongr K (by omega : p - 1 - 1 = p - 2) (strandKappa K p d (p - 1) _ _ (strandAct K u (p - 1) x)) = _
      rw [hkc.1 (p - 1) (by omega) (by omega)]
      exact (fun {b₁ b₂} (h : b₁ = b₂) z ↦ by subst h; rfl) (by omega : p - 1 - 1 = p - 2) _)
    _ _ _ hker_inv hkap_inv him_inv
    (fun x hx ↦ by rcases hd_rng ▸ hx with ⟨y, rfl⟩; exact ⟨y, (hT_eq y).symm⟩)
    (fun x _ ↦ by rw [← LinearMap.mem_ker, hκ_ker])
    (by rintro _ ⟨y, rfl⟩; exact ⟨_, hd_rng.symm ▸ ⟨y, rfl⟩, hT_eq y⟩)

/-- **Cartier-check §4.1 & Pairing-check §3.3 (Defects, Telescoping, and `p = 3` Equivalence)**. -/
theorem degPStrand_defect_telescoping (p : ℕ) (hp_odd : Odd p) (hp3 : 3 ≤ p)
    (n a : ℕ → ZMod p) (sV sH : ZMod p)
    (ha0 : a 0 = 0) (hap : a p = 0) (hap1 : a (p - 1) = n p) (hap2 : a (p - 2) = sH) :
    let Δ : ℕ → ZMod p := fun b ↦
      n b - 2 * a b - (if b < p then a (b + 1) else 0) -
        (if 1 ≤ b then a (b - 1) else 0) - (if b ≤ 1 then sV else 0)
    let χ : ZMod p := ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * n b
    Δ p = 0 ∧ Δ (p - 1) = -(sH - n (p - 1) + 2 * n p) ∧
    (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * Δ b) = χ ∧
    (Δ 0 = χ ↔ ∑ b ∈ Finset.Icc 1 p, (-1 : ZMod p) ^ b * Δ b = 0) ∧
    (p = 3 → (Δ 0 = χ ↔ Δ 1 = Δ 2)) := by
  intro Δ χ
  have hΔp : Δ p = 0 := by simp [Δ, show 1 ≤ p by omega, show ¬ p ≤ 1 by omega, hap, hap1]
  have hΔp1 : Δ (p - 1) = -(sH - n (p - 1) + 2 * n p) := by
    simp only [Δ, show p - 1 < p by omega, show 1 ≤ p - 1 by omega, show ¬ p - 1 ≤ 1 by omega,
      show p - 1 + 1 = p by omega, show p - 1 - 1 = p - 2 by omega, ↓reduceIte, hap, hap1, hap2]; ring
  have htele : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * Δ b = χ := by
    have hsplit : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * Δ b =
        χ - 2 * (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * a b) -
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b < p then a (b + 1) else 0)) -
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if 1 ≤ b then a (b - 1) else 0)) -
        (∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b ≤ 1 then sV else 0)) := by
      simp only [χ, Δ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hV : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b ≤ 1 then sV else 0) = 0 := by
      rw [show p + 1 = 2 + (p - 1) by omega, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one,
        Finset.sum_eq_zero (fun x _ ↦ by simp [show ¬ 2 + x ≤ 1 by omega])]; simp
    have hup : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if b < p then a (b + 1) else 0) =
        -(∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * a b) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, pow_zero, ha0]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b hb ↦ by simp only [Finset.mem_range.mp hb, ↓reduceIte, pow_succ]; ring
    have hdn : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * (if 1 ≤ b then a (b - 1) else 0) =
        -(∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * a b) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [show ¬ 1 ≤ (0 : ℕ) by decide, ↓reduceIte, mul_zero, add_zero, hap]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, pow_succ]; ring
    rw [hsplit, hV, hup, hdn]; ring
  have hiff : Δ 0 = χ ↔ ∑ b ∈ Finset.Icc 1 p, (-1 : ZMod p) ^ b * Δ b = 0 := by
    rw [← htele, show Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) by
      ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), pow_zero, one_mul]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by rw [h, add_zero]⟩
  refine ⟨hΔp, hΔp1, htele, hiff, fun hp_eq ↦ ?_⟩
  rw [hiff]; subst hp_eq
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hΔp, mul_zero, add_zero,
    pow_one, neg_one_sq, one_mul, neg_mul]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by rw [h]; ring⟩

/-- **Cartier-check §2.3 Step 4 (`E = Λ(κ, d)`-module structure of the degree-`p` strand)**. -/
theorem degPStrand_E_module_structure (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    let hp0 : 0 < p := (Fact.out : p.Prime).pos
    let rT (b : ℕ) : ℕ := if h : b < p then finrank K (LinearMap.range (strandT K p d b h)) else 0
    ∃ (W M'' : ∀ b : Fin (p + 1), Submodule K (DegPStrand K p d b.1)),
      let EW (b : Fin (p + 1)) : Submodule K (DegPStrand K p d b.1) :=
        W b ⊔ (if h : b.1 < p then (W ⟨b.1 + 1, by omega⟩).map (strandKappaShift K p d b.1 h) else ⊥) ⊔
        (if h : 1 ≤ b.1 then (W ⟨b.1 - 1, by omega⟩).map (strandDiffPrev K p d b.1 h (Nat.le_of_lt_succ b.2)) else ⊥) ⊔
        (if h : b.1 < p then (W b).map (strandT K p d b.1 h) else ⊥)
      (∀ b : Fin (p + 1), ∀ h : b.1 < p, IsCompl (W b) (LinearMap.ker (strandT K p d b.1 h))) ∧
      W ⟨0, by omega⟩ = ⊥ ∧ W ⟨p, Nat.lt_succ_self p⟩ = ⊥ ∧
      (∀ b : Fin (p + 1), IsCompl (EW b) (M'' b)) ∧
      (∀ b : Fin (p + 1), finrank K (EW b) = 2 * rT b.1 + rT (b.1 + 1) + (if 1 ≤ b.1 then rT (b.1 - 1) else 0)) ∧
      (∀ (b : ℕ) (h : b < p), ∀ x, x ∈ EW ⟨b, by omega⟩ → strandDiff K p d b h x ∈ EW ⟨b + 1, by omega⟩) ∧
      (∀ (b : ℕ) (h : b < p), ∀ x, x ∈ EW ⟨b + 1, by omega⟩ → strandKappaShift K p d b h x ∈ EW ⟨b, by omega⟩) ∧
      (∀ b : Fin (p + 1), 2 ≤ b.1 → M'' b = ⊥) ∧
      M'' ⟨0, by omega⟩ = LinearMap.ker (strandDiff K p d 0 hp0) ∧
      finrank K (M'' ⟨0, by omega⟩) = d ∧ finrank K (M'' ⟨1, by omega⟩) = d ∧
      (∀ (b : ℕ) (h : b < p), ∀ x, x ∈ M'' ⟨b, by omega⟩ → strandDiff K p d b h x = 0) ∧
      (∃ e : M'' ⟨1, by omega⟩ ≃ₗ[K] M'' ⟨0, by omega⟩, ∀ x, (e x).1 = strandKappaShift K p d 0 hp0 x.1) ∧
      LinearMap.range (strandDiff K p d 0 hp0) = LinearMap.range (strandT K p d 1 (Fact.out : p.Prime).one_lt) := by
  intro hp0 rT
  have hkc := degPStrand_koszul_and_cartier K p d 1
  have hanti := strandDiff_comp_strandKappa_add_eq_zero_aux K p d
  let G : GradedCartierOps K (N := DegPStrand K p d) p d :=
    { hp2 := (Fact.out : p.Prime).two_le
      d := fun b ↦ if h : b < p then strandDiff K p d b h else 0
      κ := fun b ↦ if h : b < p then strandKappaShift K p d b h else 0
      d_zero_ge := fun b hb ↦ dif_neg (not_lt.mpr hb)
      κ_zero_ge := fun b hb ↦ dif_neg (not_lt.mpr hb)
      κ_sq := fun b ↦ by
        by_cases h1 : b + 1 < p
        · simp only [show b < p by omega, h1, ↓reduceDIte]
          exact LinearMap.ext fun x ↦ by
            simp only [LinearMap.comp_apply, LinearMap.zero_apply, strandKappaShift, LinearEquiv.coe_coe]
            rw [LinearMap.mem_ker.mp ((hkc.2.2.1 (b + 1) (Nat.succ_pos b) h1).symm ▸ ⟨x, rfl⟩), map_zero]
        · simp [h1]
      d_sq := fun b ↦ by
        by_cases h1 : b + 1 < p
        · simp only [show b < p by omega, h1, ↓reduceDIte]; exact strandDiffAux_sq K p d b
        · simp [h1]
      anticomm := fun b ↦ by
        by_cases h1 : b + 1 < p
        · simp only [show b < p by omega, h1, ↓reduceDIte]
          have h := hanti.2.1 (b + 1) (Nat.succ_pos b) h1
          apply LinearMap.ext; intro x; simpa [strandKappaShift, strandT, strandTAux, strandDiff] using LinearMap.congr_fun h x
        · by_cases h0 : b < p
          · have hbp : b + 1 = p := by omega
            simp only [h0, h1, ↓reduceDIte, LinearMap.comp_zero, add_zero]
            have h3 := hanti.2.2
            exact LinearMap.ext fun x ↦ by
              have hgen : ∀ (m : ℕ) (hm : m + 1 = p) (hm_lt : m < p) (y : DegPStrand K p d (m + 1)),
                  strandDiffAux K p d m (strandKappaShift K p d m hm_lt y) = 0 := fun m hm _ y ↦ by
                subst hm; simpa [strandKappaShift, degPStrandCongr, koszulSubCongr] using LinearMap.congr_fun h3 y
              exact hgen b hbp h0 x
          · simp [h0, h1]
      T0_zero := by simp only [hp0, ↓reduceDIte]; exact LinearMap.ext fun x ↦ by simpa [strandKappaShift, degPStrandCongr, koszulSubCongr, strandDiff] using LinearMap.congr_fun hanti.1 x
      κ0_surj := by simp only [hp0, ↓reduceDIte, ← LinearMap.range_eq_top, strandKappaShift, degPStrandCongr, koszulSubCongr]; simpa using hkc.2.2.2.2.1
      κ_exact := fun b hb ↦ by
        by_cases h1 : b + 1 < p
        · simp only [hb, h1, ↓reduceDIte]
          have hker : LinearMap.ker (strandKappaShift K p d b hb) = LinearMap.ker (strandKappa K p d (b + 1) (Nat.succ_pos b) hb) := by
            ext x; simp [strandKappaShift]
          rw [hker, hkc.2.2.1 (b + 1) (Nat.succ_pos b) h1]; rfl
        · have hbp : b + 1 = p := by omega
          simp only [hb, h1, ↓reduceDIte, LinearMap.range_zero]
          have hker : LinearMap.ker (strandKappaShift K p d b hb) = LinearMap.ker (strandKappa K p d (b + 1) (Nat.succ_pos b) hb) := by
            ext x; simp [strandKappaShift]
          rw [hker]; exact (fun {m} (hm : m + 1 = p) ↦ by subst hm; exact hkc.2.2.2.1) hbp
      d_H0 := by simp only [hp0, ↓reduceDIte]; exact hkc.2.2.2.2.2.1
      d_exact_ge2 := fun b hb1 hbp ↦ by
        by_cases h1 : b + 1 < p
        · simp only [show b < p by omega, h1, ↓reduceDIte]
          rw [hkc.2.2.2.2.2.2.1 (b + 1) (by omega) h1]; rfl
        · have hbe : b + 1 = p := by omega
          simp only [show b < p by omega, h1, ↓reduceDIte, LinearMap.ker_zero]
          exact ((fun {m} (hm : m + 1 = p) ↦ by subst hm; simpa [degPStrandCongr, koszulSubCongr] using hkc.2.2.2.2.2.2.2.1) hbe).symm }
  obtain ⟨W₀, M₀, hW₀, hEW₀_c, hEW₀_0, hEW₀_s, hEW₀_d, hEW₀_κ, hM₀_2, hM₀_0, hM₀_d, _, ⟨eM₀, heM₀⟩, hrange_d0⟩ := G.E_module_decomp
  have hT_eq : ∀ b (h : b < p), G.T b = strandT K p d b h := fun b h ↦ by simp [GradedCartierOps.T, G, h]; rfl
  have hT_ge : ∀ b, p ≤ b → G.T b = 0 := fun b hb ↦ by simp [GradedCartierOps.T, G, not_lt.mpr hb]
  have hW_bot_ge : ∀ b, p ≤ b → W₀ b = ⊥ := fun b hb ↦ by
    have hK : G.Ksub b = ⊤ := by rw [GradedCartierOps.Ksub, hT_ge b hb]; exact LinearMap.ker_zero
    have := (hW₀ b).inf_eq_bot; rwa [hK, inf_top_eq] at this
  have hW0_bot : W₀ 0 = ⊥ := by
    have hK : G.Ksub 0 = ⊤ := by rw [GradedCartierOps.Ksub, GradedCartierOps.T, G.T0_zero]; exact LinearMap.ker_zero
    have := (hW₀ 0).inf_eq_bot; rwa [hK, inf_top_eq] at this
  have hEW_eq : ∀ b : Fin (p + 1),
      (W₀ b.1 ⊔ (if h : b.1 < p then (W₀ (b.1 + 1)).map (strandKappaShift K p d b.1 h) else ⊥) ⊔
       (if h : 1 ≤ b.1 then (W₀ (b.1 - 1)).map (strandDiffPrev K p d b.1 h (Nat.le_of_lt_succ b.2)) else ⊥) ⊔
       (if h : b.1 < p then (W₀ b.1).map (strandT K p d b.1 h) else ⊥)) = G.EW W₀ b.1 := fun ⟨k, hk⟩ ↦ by
    cases k with
    | zero => simp [GradedCartierOps.EW, hW0_bot, hp0, G]
    | succ m =>
      have hm : m < p := by omega
      have hd_eq : (W₀ (m + 1 - 1)).map (strandDiffPrev K p d (m + 1) (Nat.succ_pos m) (Nat.le_of_lt_succ hk)) =
          (W₀ m).map (G.d m) := by simp [G, hm, strandDiffPrev, degPStrandCongr, koszulSubCongr]
      simp only [GradedCartierOps.EW, Nat.succ_pos, ↓reduceDIte, hd_eq]
      by_cases h1 : m + 1 < p
      · simp [h1, G, hT_eq (m + 1) h1]
      · simp [h1, G, hT_ge (m + 1) (not_lt.mp h1)]
  have hrT_eq : ∀ b, rT b = finrank K (G.I b) := fun b ↦ by
    by_cases h : b < p <;> simp [rT, h, GradedCartierOps.I, hT_eq, hT_ge, not_lt.mp]
  refine ⟨fun b ↦ W₀ b.1, fun b ↦ M₀ b.1, ?_⟩; dsimp only
  refine ⟨fun b h ↦ by simpa [GradedCartierOps.Ksub, hT_eq b.1 h] using hW₀ b.1, hW0_bot, hW_bot_ge p le_rfl,
    fun b ↦ by rw [hEW_eq b]; exact hEW₀_c b.1 (Nat.le_of_lt_succ b.2),
    fun ⟨k, hk⟩ ↦ by
      rw [hEW_eq ⟨k, hk⟩]; cases k with
      | zero => simp [hrT_eq, GradedCartierOps.I, GradedCartierOps.T, G.T0_zero, hEW₀_0]
      | succ m => simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, hrT_eq]; exact hEW₀_s m,
    fun b h x hx ↦ by rw [hEW_eq ⟨b + 1, by omega⟩]; rw [hEW_eq ⟨b, by omega⟩] at hx; simpa [G, h] using hEW₀_d b x hx,
    fun b h x hx ↦ by rw [hEW_eq ⟨b, by omega⟩]; rw [hEW_eq ⟨b + 1, by omega⟩] at hx; simpa [G, h] using hEW₀_κ b x hx,
    fun b hb ↦ hM₀_2 b.1 hb,
    by simpa [G, hp0] using hM₀_0,
    by rw [hM₀_0, G.d_H0], by rw [eM₀.finrank_eq, hM₀_0, G.d_H0],
    fun b h x hx ↦ by simpa [G, h] using hM₀_d b x hx,
    ⟨eM₀, fun x ↦ by simpa [G, hp0] using heM₀ x⟩,
    by simpa [G, hp0, GradedCartierOps.I, hT_eq 1 (Fact.out : p.Prime).one_lt] using hrange_d0⟩

/-- **Cartier-check §4.1 & Pairing-check §3.1 (Canonical filtration & quotient pairing)**
on `I_b ⊆ S_b ⊆ K_b ⊆ N_b`, using `JordanCore.Defs.{Subquot, subquotEnd}`. -/
theorem degPStrand_canonical_filtration_pairing (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : ℕ) (u : Module.End K (Fin d → K)) :
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have hI_inv : ∀ b, ∀ x ∈ strandI K p d b, strandAct K u b x ∈ strandI K p d b := fun b x hx ↦ by
      dsimp only [strandI] at hx ⊢; split_ifs at hx ⊢ with h
      · rcases hx with ⟨y, rfl⟩; refine ⟨strandAct K u b y, ?_⟩
        simp only [strandT, strandTAux, LinearMap.comp_apply, LinearEquiv.coe_coe, strandDiffAux_equivariant]
        rw [(degPStrand_koszul_and_cartier K p d u).1 (b + 1) (Nat.succ_pos b) h]; rfl
      · rw [(Submodule.mem_bot K).mp hx, map_zero]; exact zero_mem _
    have hK_inv : ∀ b, ∀ x ∈ strandK K p d b, strandAct K u b x ∈ strandK K p d b := fun b x hx ↦ by
      dsimp only [strandK] at hx ⊢; split_ifs at hx ⊢ with h
      · rw [LinearMap.mem_ker] at hx ⊢
        simp only [strandT, strandTAux, LinearMap.comp_apply, LinearEquiv.coe_coe, strandDiffAux_equivariant] at hx ⊢
        rw [(degPStrand_koszul_and_cartier K p d u).1 (b + 1) (Nat.succ_pos b) h]
        change strandAct K u b (strandT K p d b h x) = 0; rw [hx, map_zero]
      · trivial
    have hκ_inv : ∀ b (h : b < p), ∀ x ∈ LinearMap.range (strandKappaShift K p d b h),
        strandAct K u b x ∈ LinearMap.range (strandKappaShift K p d b h) := fun b h ↦ by
      rintro _ ⟨y, rfl⟩; refine ⟨strandAct K u (b + 1) y, ?_⟩
      simp only [strandKappaShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
        (degPStrand_koszul_and_cartier K p d u).1 (b + 1) (Nat.succ_pos b) h]; rfl
    have hd_inv : ∀ b (hb : 1 ≤ b) (hbp : b ≤ p), ∀ x ∈ LinearMap.range (strandDiffPrev K p d b hb hbp),
        strandAct K u b x ∈ LinearMap.range (strandDiffPrev K p d b hb hbp) := fun b hb hbp ↦ by
      rintro _ ⟨y, rfl⟩; refine ⟨strandAct K u (b - 1) y, ?_⟩
      simp only [strandDiffPrev, LinearMap.comp_apply, LinearEquiv.coe_coe,
        (degPStrand_koszul_and_cartier K p d u).2.1 (b - 1) (by omega) y]
      exact (fun {b₁ b₂} (h : b₁ = b₂) z ↦ by subst h; rfl) (Nat.sub_add_cancel hb) _
    have hS_inv : ∀ b (hb : 1 ≤ b) (hbp : b ≤ p), ∀ x ∈ strandS K p d b hb hbp,
        strandAct K u b x ∈ strandS K p d b hb hbp := fun b hb hbp x hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, c, hc, rfl⟩; rw [map_add]
      refine Submodule.add_mem_sup ?_ (hd_inv b hb hbp c hc)
      split_ifs at ha ⊢ with h
      · exact hκ_inv b h a ha
      · rw [(Submodule.mem_bot K).mp ha, map_zero]; exact zero_mem _
    have hd0_inv : ∀ x ∈ LinearMap.ker (strandDiff K p d 0 hp0),
        strandAct K u 0 x ∈ LinearMap.ker (strandDiff K p d 0 hp0) := fun x hx ↦ by
      rw [LinearMap.mem_ker, (degPStrand_koszul_and_cartier K p d u).2.1, LinearMap.mem_ker.mp hx, map_zero]
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b ≤ p),
      strandI K p d b ≤ strandS K p d b hb hbp ∧ strandS K p d b hb hbp ≤ strandK K p d b) ∧
    (∀ (b : ℕ) (_ : 1 ≤ b) (_ : b < p),
      EquivEnd K (strandQuotAct K (strandAct K u b) (strandK K p d b) (hK_inv b))
        ((strandAct K u b).restrict (hI_inv b))) ∧
    (∀ (b : ℕ) (hb : 1 ≤ b) (hbp : b < p),
      LinearMap.range (strandKappaShift K p d b hbp) ⊓ LinearMap.range (strandDiffPrev K p d b hb (le_of_lt hbp)) = strandI K p d b ∧
      EquivEnd K (subquotEnd (strandAct K u b) (hS_inv b hb (le_of_lt hbp)) (hI_inv b))
        (LinearMap.prodMap (subquotEnd (strandAct K u b) (hκ_inv b hbp) (hI_inv b))
          (subquotEnd (strandAct K u b) (hd_inv b hb (le_of_lt hbp)) (hI_inv b)))) ∧
    (∀ (b : ℕ) (_ : 1 ≤ b) (hbp : b < p),
      EquivEnd K (strandQuotAct K (strandAct K u (b + 1)) (strandK K p d (b + 1)) (hK_inv (b + 1)))
        (subquotEnd (strandAct K u b) (hκ_inv b hbp) (hI_inv b))) ∧
    (LinearMap.range (strandKappaShift K p d (p - 1) (Nat.sub_lt hp0 Nat.zero_lt_one)) = strandI K p d (p - 1) ∧
      EquivEnd K (strandAct (p := p) K u p) ((strandAct K u (p - 1)).restrict (hI_inv (p - 1)))) ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p),
      EquivEnd K (strandQuotAct K (strandAct K u (b - 1)) (strandK K p d (b - 1)) (hK_inv (b - 1)))
        (subquotEnd (strandAct K u b) (hd_inv b (Nat.le_of_succ_le hb2) hbp) (hI_inv b))) ∧
    (LinearMap.range (strandDiff K p d 0 hp0) = strandI K p d 1 ∧
      EquivEnd K (strandQuotAct K (strandAct K u 0) (LinearMap.ker (strandDiff K p d 0 hp0)) hd0_inv)
        ((strandAct K u 1).restrict (hI_inv 1))) ∧
    (∀ (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p), strandK K p d b = strandS K p d b (Nat.le_of_succ_le hb2) hbp) ∧
    EquivEnd K (subquotEnd (strandAct K u 1) (hK_inv 1) (hS_inv 1 le_rfl (Fact.out : p.Prime).one_le))
      ((strandAct K u 0).restrict hd0_inv) := by
  intro hp0 hI_inv hK_inv hκ_inv hd_inv hS_inv hd0_inv
  have hkc := degPStrand_koszul_and_cartier K p d u
  have hanti := strandDiff_comp_strandKappa_add_eq_zero_aux K p d
  let G : GradedCartierOps K (N := DegPStrand K p d) p d :=
    { hp2 := (Fact.out : p.Prime).two_le
      d := fun b ↦ if h : b < p then strandDiff K p d b h else 0
      κ := fun b ↦ if h : b < p then strandKappaShift K p d b h else 0
      d_zero_ge := fun b hb ↦ dif_neg (not_lt.mpr hb)
      κ_zero_ge := fun b hb ↦ dif_neg (not_lt.mpr hb)
      κ_sq := fun b ↦ by
        by_cases h1 : b + 1 < p
        · simp only [show b < p by omega, h1, ↓reduceDIte]
          exact LinearMap.ext fun x ↦ by
            simp only [LinearMap.comp_apply, LinearMap.zero_apply, strandKappaShift, LinearEquiv.coe_coe]
            rw [LinearMap.mem_ker.mp ((hkc.2.2.1 (b + 1) (Nat.succ_pos b) h1).symm ▸ ⟨x, rfl⟩), map_zero]
        · simp [h1]
      d_sq := fun b ↦ by by_cases h1 : b + 1 < p <;> [simp [show b < p by omega, h1, strandDiff, strandDiffAux_sq]; simp [h1]]
      anticomm := fun b ↦ by
        by_cases h1 : b + 1 < p
        · simp only [show b < p by omega, h1, ↓reduceDIte]
          exact LinearMap.ext fun x ↦ by simpa [strandKappaShift, strandT, strandTAux, strandDiff] using LinearMap.congr_fun (hanti.2.1 (b + 1) (Nat.succ_pos b) h1) x
        · by_cases h0 : b < p
          · have hbp : b + 1 = p := by omega
            simp only [h0, h1, ↓reduceDIte, LinearMap.comp_zero, add_zero]
            exact LinearMap.ext fun x ↦
              (fun {m} (hm : m + 1 = p) (hm_lt : m < p) y ↦ by subst hm; simpa [strandKappaShift, degPStrandCongr, koszulSubCongr] using LinearMap.congr_fun hanti.2.2 y) hbp h0 x
          · simp [h0, h1]
      T0_zero := by simp only [hp0, ↓reduceDIte]; exact LinearMap.ext fun x ↦ by simpa [strandKappaShift, degPStrandCongr, koszulSubCongr, strandDiff] using LinearMap.congr_fun hanti.1 x
      κ0_surj := by simp only [hp0, ↓reduceDIte, ← LinearMap.range_eq_top, strandKappaShift, degPStrandCongr, koszulSubCongr]; simpa using hkc.2.2.2.2.1
      κ_exact := fun b hb ↦ by
        have hker : LinearMap.ker (strandKappaShift K p d b hb) = LinearMap.ker (strandKappa K p d (b + 1) (Nat.succ_pos b) hb) := by ext x; simp [strandKappaShift]
        by_cases h1 : b + 1 < p
        · simp only [hb, h1, ↓reduceDIte]; rw [hker, hkc.2.2.1 (b + 1) (Nat.succ_pos b) h1]; rfl
        · simp only [hb, h1, ↓reduceDIte, LinearMap.range_zero]; rw [hker]; exact (fun {m} (hm : m + 1 = p) ↦ by subst hm; exact hkc.2.2.2.1) (by omega : b + 1 = p)
      d_H0 := by simp only [hp0, ↓reduceDIte]; exact hkc.2.2.2.2.2.1
      d_exact_ge2 := fun b hb1 hbp ↦ by
        by_cases h1 : b + 1 < p
        · simp only [show b < p by omega, h1, ↓reduceDIte]; rw [hkc.2.2.2.2.2.2.1 (b + 1) (by omega) h1]; rfl
        · simp only [show b < p by omega, h1, ↓reduceDIte, LinearMap.ker_zero]
          exact ((fun {m} (hm : m + 1 = p) ↦ by subst hm; simpa [degPStrandCongr, koszulSubCongr] using hkc.2.2.2.2.2.2.2.1) (by omega : b + 1 = p)).symm }
  obtain ⟨hISK, hinf, hκ_comap, hd_comap, hKS_ge2, hd0, hκK1, hκK1_ker, hκK1_surj⟩ := G.canonical_filtration_props
  have hI_eq : ∀ b, strandI K p d b = G.I b := fun b ↦ by by_cases h : b < p <;> simp [strandI, GradedCartierOps.I, GradedCartierOps.T, G, h]; rfl
  have hK_eq : ∀ b, strandK K p d b = G.Ksub b := fun b ↦ by by_cases h : b < p <;> simp [strandK, GradedCartierOps.Ksub, GradedCartierOps.T, G, h]; rfl
  have hS_eq : ∀ b (hb : 1 ≤ b) (hbp : b ≤ p), strandS K p d b hb hbp = G.Ssub b := fun b hb hbp ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have hd_r : LinearMap.range (strandDiffPrev K p d (m + 1) hb hbp) = LinearMap.range (G.d m) := by
      simp [G, show m < p by omega, strandDiffPrev, degPStrandCongr, koszulSubCongr]
    by_cases h1 : m + 1 < p <;> simp [strandS, GradedCartierOps.Ssub, hd_r, G, h1]
  have hT_eqv : ∀ b (hbp : b < p) x, strandT K p d b hbp (strandAct K u b x) = strandAct K u b (strandT K p d b hbp x) := fun b hbp x ↦ by
    simp only [strandT, strandTAux, LinearMap.comp_apply, LinearEquiv.coe_coe, strandDiffAux_equivariant]
    rw [hkc.1 (b + 1) (Nat.succ_pos b) hbp]; rfl
  have hκ_eqv : ∀ b (hbp : b < p) x, strandKappaShift K p d b hbp (strandAct K u (b + 1) x) = strandAct K u b (strandKappaShift K p d b hbp x) := fun b hbp x ↦ by
    simp only [strandKappaShift, LinearMap.comp_apply, LinearEquiv.coe_coe, hkc.1 (b + 1) (Nat.succ_pos b) hbp]; rfl
  have hd_eqv : ∀ b (hb : 1 ≤ b) (hbp : b ≤ p) x, strandDiffPrev K p d b hb hbp (strandAct K u (b - 1) x) = strandAct K u b (strandDiffPrev K p d b hb hbp x) := fun b hb hbp x ↦ by
    simp only [strandDiffPrev, LinearMap.comp_apply, LinearEquiv.coe_coe, hkc.2.1 (b - 1) (by omega) x]
    exact (fun {b₁ b₂} (h : b₁ = b₂) z ↦ by subst h; rfl) (Nat.sub_add_cancel hb) _
  have hd0_eq : LinearMap.range (strandDiff K p d 0 hp0) = strandI K p d 1 := by simpa [G, hp0, hI_eq] using hd0
  have htop_rng : LinearMap.range (strandKappaShift K p d (p - 1) (Nat.sub_lt hp0 Nat.zero_lt_one)) = strandI K p d (p - 1) := by
    have hpm1 : p - 1 < p := Nat.sub_lt hp0 Nat.zero_lt_one
    ext y; simp only [strandI, hpm1, ↓reduceDIte, LinearMap.mem_range, strandKappaShift, strandT, strandTAux, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨strandDiffAux K p d (p - 1) z, hz⟩⟩
    rcases (hkc.2.2.2.2.2.2.2.1.symm ▸ Submodule.mem_top : degPStrandCongr K (Nat.sub_add_cancel hp0) x ∈ _) with ⟨z, hz⟩
    exact ⟨z, by rw [← hx, (degPStrandCongr K (Nat.sub_add_cancel hp0)).injective hz]; rfl⟩
  have htop_iso : EquivEnd K (strandAct (p := p) K u p) ((strandAct K u (p - 1)).restrict (hI_inv (p - 1))) := by
    have hpm1 : p - 1 < p := Nat.sub_lt hp0 Nat.zero_lt_one
    have hcon_p : ∀ x : DegPStrand K p d p,
        strandKappaShift K p d (p - 1) hpm1 (degPStrandCongr K (Nat.sub_add_cancel hp0).symm x) =
          strandKappa K p d p hp0 le_rfl x := fun x ↦
      (fun {m} (hm : m + 1 = p) (hm_lt : m < p) y ↦ by subst hm; rfl) (Nat.sub_add_cancel hp0) hpm1 x
    let φ : DegPStrand K p d p →ₗ[K] strandI K p d (p - 1) :=
      (strandKappa K p d p hp0 le_rfl).codRestrict _ fun x ↦ by rw [← htop_rng, ← hcon_p x]; exact ⟨_, rfl⟩
    refine ⟨LinearEquiv.ofBijective φ ⟨by
        rw [injective_iff_map_eq_zero]; intro x hx
        exact (Submodule.mem_bot K).mp (hkc.2.2.2.1 ▸ LinearMap.mem_ker.mpr (congrArg Subtype.val hx)),
      by rintro ⟨y, hy⟩; rcases htop_rng ▸ hy with ⟨z, rfl⟩
         refine ⟨degPStrandCongr K (Nat.sub_add_cancel hp0) z, Subtype.ext ?_⟩
         change strandKappa K p d p hp0 le_rfl (degPStrandCongr K (Nat.sub_add_cancel hp0) z) = _
         rw [← hcon_p]; exact congrArg (strandKappaShift K p d (p - 1) hpm1)
           ((fun {m} (h : m = p) w ↦ by subst h; rfl) (Nat.sub_add_cancel hp0) z)⟩,
      fun x ↦ Subtype.ext (hkc.1 p hp0 le_rfl x)⟩
  refine ⟨fun b hb hbp ↦ by obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩; rw [hI_eq, hS_eq, hK_eq]; exact hISK m,
    fun b _ hbp ↦ equivariant_first_iso K (strandT K p d b hbp) (strandAct K u b) (strandAct K u b) (hT_eqv b hbp)
      (strandK K p d b) (strandI K p d b) (hK_inv b) (hI_inv b) (by simp [strandK, hbp]) (by simp [strandI, hbp]),
    fun b hb hbp ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      have hi : LinearMap.range (strandKappaShift K p d (m + 1) hbp) ⊓ LinearMap.range (strandDiffPrev K p d (m + 1) hb (le_of_lt hbp)) = strandI K p d (m + 1) := by
        rw [hI_eq]; simpa [G, hbp, show m < p by omega, strandDiffPrev, degPStrandCongr, koszulSubCongr] using hinf m hbp
      exact ⟨hi, equivariant_sup_subquot_iso K (strandAct K u (m + 1)) (strandS K p d (m + 1) hb (le_of_lt hbp))
        _ _ (strandI K p d (m + 1)) (by simp [strandS, hbp]) hi (hS_inv _ hb (le_of_lt hbp)) (hκ_inv _ hbp) (hd_inv _ hb (le_of_lt hbp)) (hI_inv _)⟩,
    fun b hb hbp ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      exact equivariant_quot_subquot_iso K (strandKappaShift K p d (m + 1) hbp) (strandAct K u (m + 2)) (strandAct K u (m + 1))
        (hκ_eqv (m + 1) hbp) (strandK K p d (m + 2)) (strandI K p d (m + 1)) (hK_inv (m + 2)) (hI_inv (m + 1))
        (by rw [hI_eq, hK_eq]; simpa [G, hbp] using hκ_comap m hbp) (hκ_inv (m + 1) hbp),
    ⟨htop_rng, htop_iso⟩,
    fun b hb2 hbp ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
      exact equivariant_quot_subquot_iso K (strandDiffPrev K p d (m + 2) (Nat.le_of_succ_le hb2) hbp)
        (strandAct K u (m + 1)) (strandAct K u (m + 2)) (hd_eqv (m + 2) (Nat.le_of_succ_le hb2) hbp)
        (strandK K p d (m + 1)) (strandI K p d (m + 2)) (hK_inv (m + 1)) (hI_inv (m + 2))
        (by rw [hI_eq, hK_eq]; simpa [G, show m + 1 < p by omega, strandDiffPrev, degPStrandCongr, koszulSubCongr] using hd_comap m hbp)
        (hd_inv (m + 2) (Nat.le_of_succ_le hb2) hbp),
    ⟨hd0_eq, equivariant_first_iso K (strandDiff K p d 0 hp0) (strandAct K u 0) (strandAct K u 1) (hkc.2.1 0 hp0)
      (LinearMap.ker (strandDiff K p d 0 hp0)) (strandI K p d 1) hd0_inv (hI_inv 1) rfl hd0_eq.symm⟩,
    fun b hb2 hbp ↦ by rw [hK_eq, hS_eq]; exact hKS_ge2 b hb2 hbp,
    equivariant_subquot_iso K (strandKappaShift K p d 0 hp0) (strandAct K u 1) (strandAct K u 0) (hκ_eqv 0 hp0)
      (strandK K p d 1) (strandS K p d 1 le_rfl (Fact.out : p.Prime).one_le) (LinearMap.ker (strandDiff K p d 0 hp0))
      (hK_inv 1) (hS_inv 1 le_rfl (Fact.out : p.Prime).one_le) hd0_inv
      (fun x hx ↦ by rw [hK_eq] at hx; simpa [G, hp0] using hκK1 x hx)
      (fun x hx ↦ by rw [hK_eq] at hx; rw [hS_eq]; simpa [G, hp0] using hκK1_ker x hx)
      (fun y hy ↦ by obtain ⟨x, hx, hxy⟩ := hκK1_surj y (by simpa [G, hp0] using hy); exact ⟨x, (hK_eq 1).symm ▸ hx, by simpa [G, hp0] using hxy⟩)⟩

/-- **Moves-check Lemma 2.1(d) (Direct-sum additivity of degree-0 Cartier defect `Δ_0`)**:
for `V = K^{d₁} × K^{d₂}` with `u = prodMap u₁ u₂`, `Δ_0(u₁ ⊕ u₂) = Δ_0(u₁) + Δ_0(u₂)`. -/
theorem degPStrand_cartier_degree0_additivity (p : ℕ) [Fact p.Prime] [CharP K p]
    (d₁ d₂ : ℕ) (u₁ : Module.End K (Fin d₁ → K)) (u₂ : Module.End K (Fin d₂ → K))
    (hu₁ : IsUnipotent u₁) (hu₂ : IsUnipotent u₂) :
    let eSum : ((Fin d₁ → K) × (Fin d₂ → K)) ≃ₗ[K] (Fin (d₁ + d₂) → K) :=
      { toFun := fun v ↦ Fin.append v.1 v.2
        map_add' := fun _ _ ↦ funext <| Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
        map_smul' := fun _ _ ↦ funext <| Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
        invFun := fun v ↦ (fun i ↦ v (Fin.castAdd d₂ i), fun j ↦ v (Fin.natAdd d₁ j))
        left_inv := fun _ ↦ by ext <;> simp
        right_inv := fun _ ↦ funext <| Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) }
    let uSum : Module.End K (Fin (d₁ + d₂) → K) :=
      eSum.toLinearMap.comp ((LinearMap.prodMap u₁ u₂).comp eSum.symm.toLinearMap)
    have hinv : ∀ (d : ℕ) (u : Module.End K (Fin d → K)),
        ∀ x ∈ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos),
          strandAct K u 0 x ∈ LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos) := fun d u x hx ↦ by
      rw [LinearMap.mem_ker, (degPStrand_koszul_and_cartier K p d u).2.1, LinearMap.mem_ker.mp hx, map_zero]
    let Δ₀ (d : ℕ) (u : Module.End K (Fin d → K)) : ZMod p :=
      sdim p (strandAct (p := p) K u 0) -
      sdim p ((strandAct (p := p) K u 0).restrict (hinv d u)) -
      sdim p (Submodule.mapQ (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
        (LinearMap.ker (strandDiff K p d 0 (Fact.out : p.Prime).pos))
        (strandAct (p := p) K u 0) (fun x hx ↦ hinv d u x hx))
    Δ₀ (d₁ + d₂) uSum = Δ₀ d₁ u₁ + Δ₀ d₂ u₂ := by
  intro eSum uSum hinv Δ₀
  have hpure_inv : ∀ (d : ℕ) (u : Module.End K (Fin d → K)), ∀ x ∈ purePSubmodule K (Fin d) p,
      polyDegAct K u p x ∈ purePSubmodule K (Fin d) p := fun d u x hx ↦ by
    obtain ⟨e, he, hmap, _⟩ := degPStrand0_equiv_polyDeg K p d u
    rw [← hmap] at hx ⊢; rcases hx with ⟨y, hy, rfl⟩; exact ⟨strandAct K u 0 y, hinv d u y hy, he y⟩
  have hΔ₀_poly : ∀ (d : ℕ) (u : Module.End K (Fin d → K)),
      Δ₀ d u = sdim p (polyDegAct K u p) - sdim p ((polyDegAct K u p).restrict (hpure_inv d u)) -
        sdim p (Submodule.mapQ (purePSubmodule K (Fin d) p) (purePSubmodule K (Fin d) p) (polyDegAct K u p) (hpure_inv d u)) := fun d u ↦ by
    obtain ⟨e, he, hmap, _⟩ := degPStrand0_equiv_polyDeg K p d u
    have h1 := sdim_conj p _ _ e he
    have h2 := sdim_conj p _ _ ((LinearEquiv.submoduleMap e _).trans (LinearEquiv.ofEq _ _ hmap)) fun ⟨x, _⟩ ↦ Subtype.ext (he x)
    have h3 := sdim_conj p _ _ (quotEquivOfMap K _ _ e hmap) fun q ↦ by
      rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
      change Submodule.Quotient.mk (e (strandAct K u 0 x)) = Submodule.Quotient.mk (polyDegAct K u p (e x)); rw [he x]
    dsimp only [Δ₀]; rw [h1, h2, h3]
  rw [hΔ₀_poly (d₁ + d₂) uSum, hΔ₀_poly d₁ u₁, hΔ₀_poly d₂ u₂]
  obtain ⟨e, he, hmap⟩ := polyDeg_directSum_split K p d₁ d₂ u₁ u₂
  let midAct := LinearMap.piMap fun i : Fin (p - 1) ↦
    TensorProduct.map (polyDegAct K u₁ (i.1 + 1)) (polyDegAct K u₂ (p - (i.1 + 1)))
  have hu1_p : IsUnipotent (polyDegAct K u₁ p) := isUnipotent_polyDegAct K p hu₁ p
  have hu2_p : IsUnipotent (polyDegAct K u₂ p) := isUnipotent_polyDegAct K p hu₂ p
  have hmid_u : IsUnipotent midAct := isUnipotent_piMap fun i ↦
    isUnipotent_tensorMap (isUnipotent_polyDegAct K p hu₁ (i.1 + 1)) (isUnipotent_polyDegAct K p hu₂ (p - (i.1 + 1)))
  have h1 : sdim p (polyDegAct K uSum p) = sdim p (polyDegAct K u₁ p) + sdim p (polyDegAct K u₂ p) + sdim p midAct := by
    rw [sdim_conj p _ _ e he, sdim_prodMap p (isUnipotent_prodMap hu1_p hu2_p) hmid_u, sdim_prodMap p hu1_p hu2_p]
  have h2 : sdim p ((polyDegAct K uSum p).restrict (hpure_inv (d₁ + d₂) uSum)) =
      sdim p ((polyDegAct K u₁ p).restrict (hpure_inv d₁ u₁)) + sdim p ((polyDegAct K u₂ p).restrict (hpure_inv d₂ u₂)) := by
    let eSub := (LinearEquiv.submoduleMap e (purePSubmodule K (Fin (d₁ + d₂)) p)).trans (LinearEquiv.ofEq _ _ hmap)
    let eP : purePSubmodule K (Fin (d₁ + d₂)) p ≃ₗ[K] (purePSubmodule K (Fin d₁) p × purePSubmodule K (Fin d₂) p) :=
      { toFun := fun x ↦ (⟨(eSub x).1.1.1, (Submodule.mem_prod.mp (Submodule.mem_prod.mp (eSub x).2).1).1⟩,
          ⟨(eSub x).1.1.2, (Submodule.mem_prod.mp (Submodule.mem_prod.mp (eSub x).2).1).2⟩)
        map_add' := fun _ _ ↦ by ext <;> simp [map_add]
        map_smul' := fun _ _ ↦ by ext <;> simp [map_smul]
        invFun := fun pq ↦ eSub.symm ⟨((pq.1.1, pq.2.1), 0), Submodule.mem_prod.mpr ⟨Submodule.mem_prod.mpr ⟨pq.1.2, pq.2.2⟩, (Submodule.mem_bot K).mpr rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ eSub.injective <| Subtype.ext <| by
          change (eSub (eSub.symm ⟨(((e x).1.1, (e x).1.2), 0), _⟩)).1 = e x
          rw [LinearEquiv.apply_symm_apply]
          have hbot : (e x).2 = 0 := (Submodule.mem_bot K).mp (Submodule.mem_prod.mp (hmap ▸ ⟨x, hx, rfl⟩)).2
          exact Prod.ext rfl hbot.symm
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp [eSub] }
    rw [sdim_conj p _ _ eP (fun ⟨x, _⟩ ↦ Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) (he x)))
          (Subtype.ext (congrArg (fun z ↦ z.1.2) (he x)))),
      sdim_prodMap p (isUnipotent_restrict K hu1_p (hpure_inv d₁ u₁)) (isUnipotent_restrict K hu2_p (hpure_inv d₂ u₂))]
  have h3 : sdim p (Submodule.mapQ (purePSubmodule K (Fin (d₁ + d₂)) p) (purePSubmodule K (Fin (d₁ + d₂)) p)
        (polyDegAct K uSum p) (hpure_inv (d₁ + d₂) uSum)) =
      sdim p (Submodule.mapQ (purePSubmodule K (Fin d₁) p) (purePSubmodule K (Fin d₁) p) (polyDegAct K u₁ p) (hpure_inv d₁ u₁)) +
      sdim p (Submodule.mapQ (purePSubmodule K (Fin d₂) p) (purePSubmodule K (Fin d₂) p) (polyDegAct K u₂ p) (hpure_inv d₂ u₂)) +
      sdim p midAct := by
    let eQ := (quotEquivOfMap K _ _ e hmap).trans
      ((quotProdEquivProdQuot K ((purePSubmodule K (Fin d₁) p).prod (purePSubmodule K (Fin d₂) p)) ⊥).trans
        (LinearEquiv.prodCongr (quotProdEquivProdQuot K (purePSubmodule K (Fin d₁) p) (purePSubmodule K (Fin d₂) p))
          (Submodule.quotEquivOfEqBot ⊥ rfl)))
    have hq1 := isUnipotent_mapQ K hu1_p (hpure_inv d₁ u₁)
    have hq2 := isUnipotent_mapQ K hu2_p (hpure_inv d₂ u₂)
    rw [sdim_conj p _ _ eQ (fun q ↦ by
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        have hx := he x
        exact Prod.ext (Prod.ext (by change Submodule.Quotient.mk (e (polyDegAct K uSum p x)).1.1 = _; rw [hx]; rfl)
          (by change Submodule.Quotient.mk (e (polyDegAct K uSum p x)).1.2 = _; rw [hx]; rfl))
          (by change (e (polyDegAct K uSum p x)).2 = _; rw [hx]; rfl)),
      sdim_prodMap p (isUnipotent_prodMap hq1 hq2) hmid_u, sdim_prodMap p hq1 hq2]
  rw [h1, h2, h3]; ring

/-- **Pairing-check §2 Step 2 (`c < p` reduction of `sdim X(J_c)` to `sdim S^p(J_c) - (-1)^(c-1)`)**. -/
theorem pairing_check_c_lt_p_reduction (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) (s l : ℕ → ZMod p)
    (hl0 : l 0 = 1) (hlp : l p = 0)
    (hs : ∀ r, 1 ≤ r → r < p → s r = ((-1 : ZMod p) ^ (c - 1)) ^ r * (Nat.choose (c + r - 1) r : ZMod p))
    (hl : ∀ r, 1 ≤ r → r < p → l r = ((-1 : ZMod p) ^ (c - 1)) ^ r * (Nat.choose c r : ZMod p)) :
    ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b * s (p - b) * l b = s p - (-1 : ZMod p) ^ (c - 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set ε : ZMod p := (-1 : ZMod p) ^ (c - 1)
  have hε_p : ε ^ p = ε := by
    obtain ⟨t, ht⟩ := hp_odd
    have hsq : ε ^ 2 = 1 := by dsimp [ε]; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [ht, pow_succ, pow_mul, hsq, one_pow, one_mul]
  let S (a : ℕ) : Polynomial ℤ := ∑ j ∈ Finset.range (p + 1), Polynomial.C (Nat.choose (a + j - 1) j : ℤ) * Polynomial.X ^ j
  have hS_coeff : ∀ a j, j ≤ p → (S a).coeff j = (Nat.choose (a + j - 1) j : ℤ) := fun a j hj ↦ by
    dsimp [S]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j (fun _ _ h ↦ by simp [Ne.symm h])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  have h1mX : ∀ a b, ((1 - Polynomial.X : Polynomial ℤ) ^ a).coeff b = (-1 : ℤ) ^ b * (Nat.choose a b : ℤ) := fun a b ↦ by
    rw [sub_eq_add_neg, add_comm, add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ j, ((-Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (a - j) * (Nat.choose a j : Polynomial ℤ)).coeff b =
        if b = j then (-1 : ℤ) ^ j * (Nat.choose a j : ℤ) else 0 := fun j ↦ by
      rw [show (-Polynomial.X : Polynomial ℤ) ^ j * 1 ^ (a - j) * (Nat.choose a j : Polynomial ℤ) =
        Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose a j : ℤ)) * Polynomial.X ^ j by
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg,
          Polynomial.C_1, Polynomial.C_eq_natCast]; ring, Polynomial.coeff_C_mul_X_pow]
    simp_rw [hterm]; by_cases hba : b ≤ a
    · rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [Ne.symm h]) (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [show b ≠ j by have := Finset.mem_range.mp hj; omega]
  have hpoly_coeff : ∀ a k, k ≤ p → (S a * (1 - Polynomial.X) ^ a).coeff k =
      ∑ b ∈ Finset.range (k + 1), (-1 : ℤ) ^ b * (Nat.choose (a + (k - b) - 1) (k - b) : ℤ) * (Nat.choose a b : ℤ) := fun a k hk ↦ by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbk : b ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    simp only [Nat.succ_sub_one, Nat.sub_sub_self hbk]; rw [hS_coeff a (k - b) (by omega), h1mX a b]; ring
  have hstep : ∀ a j, 1 ≤ a → j ≤ p → (S (a + 1) * (1 - Polynomial.X)).coeff j = (S a).coeff j := fun a j ha hj ↦ by
    rw [mul_sub, mul_one, Polynomial.coeff_sub, hS_coeff (a + 1) j hj, hS_coeff a j hj]
    cases j with
    | zero => simp
    | succ t =>
      rw [Polynomial.coeff_mul_X, hS_coeff (a + 1) t (by omega)]
      have hpas : Nat.choose (a + 1 + (t + 1) - 1) (t + 1) = Nat.choose (a + (t + 1) - 1) (t + 1) + Nat.choose (a + 1 + t - 1) t := by
        rw [show a + 1 + (t + 1) - 1 = (a + t) + 1 by omega, show a + (t + 1) - 1 = a + t by omega,
          show a + 1 + t - 1 = a + t by omega, Nat.choose_succ_succ, add_comm]
      rw [hpas, Nat.cast_add]; ring
  have hint_id : ∀ r k, k ≤ p → (S (r + 1) * (1 - Polynomial.X) ^ (r + 1)).coeff k = if k = 0 then 1 else 0 := fun r ↦ by
    induction r with
    | zero =>
      intro k hk; rw [hpoly_coeff 1 k hk]; cases k with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun x _ ↦ by
          rw [Nat.choose_eq_zero_of_lt (show 1 < x + 1 + 1 by omega)]; simp]; simp
    | succ r ih =>
      intro k hk; rw [pow_succ', ← mul_assoc, Polynomial.coeff_mul,
        Finset.sum_congr rfl fun xy hxy ↦ by rw [hstep (r + 1) xy.1 (by omega) (by have := Finset.mem_antidiagonal.mp hxy; omega)],
        ← Polynomial.coeff_mul]
      exact ih k hk
  have hcast : ∑ b ∈ Finset.range (p + 1), (-1 : ZMod p) ^ b *
      (Nat.choose (c + (p - b) - 1) (p - b) : ZMod p) * (Nat.choose c b : ZMod p) = 0 := by
    have h0 := congrArg (Int.cast (R := ZMod p)) ((hpoly_coeff c p le_rfl).symm.trans (by
      obtain ⟨r, rfl⟩ : ∃ r, c = r + 1 := ⟨c - 1, (Nat.sub_add_cancel hc1).symm⟩; exact hint_id r p le_rfl))
    simpa [Nat.ne_of_gt hp_pos] using h0
  have hlucas : (Nat.choose (c + p - 1) p : ZMod p) = 1 := by
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := c + p - 1) (k := p) (p := p)
    rw [show (c + p - 1) % p = c - 1 by rw [show c + p - 1 = (c - 1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
      show (c + p - 1) / p = 1 by rw [show c + p - 1 = (c - 1) + 1 * p by omega, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt (by omega), zero_add],
      Nat.mod_self, Nat.div_self hp_pos, Nat.choose_zero_right, Nat.choose_one_right, mul_one] at hmod
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
  have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
    ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)] at hcast ⊢
  simp only [pow_zero, one_mul, Nat.sub_zero, hl0, mul_one, hlp, mul_zero, zero_add,
    Nat.choose_zero_right, Nat.cast_one, Nat.choose_eq_zero_of_lt hcp, Nat.cast_zero, hlucas] at hcast ⊢
  have hmid : ∑ b ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ b * s (p - b) * l b =
      ε * ∑ b ∈ Finset.Icc 1 (p - 1), (-1 : ZMod p) ^ b *
        (Nat.choose (c + (p - b) - 1) (p - b) : ZMod p) * (Nat.choose c b : ZMod p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1; have hbp : b < p := by have := (Finset.mem_Icc.mp hb).2; omega
    rw [hs (p - b) (by omega) (by omega), hl b hb1 hbp]
    have hpow : ε ^ (p - b) * ε ^ b = ε := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hbp), hε_p]
    calc (-1 : ZMod p) ^ b * (ε ^ (p - b) * _) * (ε ^ b * _) = (ε ^ (p - b) * ε ^ b) * _ := by ring
      _ = ε * _ := by rw [hpow]
  rw [hmid, eq_neg_of_add_eq_zero_right hcast]; ring

end DegreePStrand

end

end OddPJordan
