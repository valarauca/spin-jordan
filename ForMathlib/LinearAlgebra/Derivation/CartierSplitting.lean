/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.ShearLayer
import ForMathlib.LinearAlgebra.Subquotient
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# General Projective-Module Cartier Splitting for Truncated Symmetric Algebras

Over `[CommRing R]`, `GradedAlgebra.IsShearExponent R n`, and `[Module.Projective R M]`: natural
Cartier sequence `0 → cartierH → cartierQ → frobTwist → 0`, basis-free `cartier_add_defect`,
`cartierSigma`, `powBasis`, canonical `cartierSection`, natural splittings, and invariants.
-/

open scoped TensorProduct Cardinal
open Module Module.End GradedAlgebra
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleOneEquiv
  coe_homogeneousSubmoduleOneEquiv_symm_apply)

namespace TruncatedSymmetricAlgebra

universe u v v' w

local notation "Sym[" R ", " M "]^" k:arg => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M k

variable (R : Type u) [CommRing R]

section BasisFree
variable {n : ℕ} (M : Type v) [AddCommGroup M] [Module R M]

/-- The degree-`n` Frobenius-twist submodule `ker (mkDeg R n M n) ≤ Sym^n M`. -/
noncomputable abbrev frobTwist (n : ℕ) : Submodule R (Sym[R, M]^n) :=
  LinearMap.ker (mkDeg R n M n)

/-- Pure `n`-th power generator `⟨(ι v)^n, _⟩ ∈ frobTwist R M n`. -/
noncomputable def frobTwistPow (n : ℕ) (v : M) : frobTwist R M n :=
  ⟨⟨(SymmetricAlgebra.ι R M v) ^ n, pow_mem_graded_one (fun k => Sym[R, M]^k)
    (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]) n⟩,
    Subtype.ext <| by simp [coe_mkDeg_apply, _root_.map_pow, ι_pow_eq_zero]⟩

theorem span_range_frobTwistPow (n : ℕ) :
    Submodule.span R (Set.range (frobTwistPow R M n)) = ⊤ :=
  eq_top_iff.mpr fun ⟨x, hx⟩ _ => by
    let emb : frobTwist R M n →ₗ[R] SymmetricAlgebra R M :=
      (Sym[R, M]^n).subtype ∘ₗ (frobTwist R M n).subtype
    have hx' :
        emb ⟨x, hx⟩ ∈ Submodule.map emb (Submodule.span R (Set.range (frobTwistPow R M n))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      have hmem := hx
      rw [frobTwist, ker_mkDeg_eq R n M] at hmem
      exact hmem
    obtain ⟨y, hy, hyx⟩ := hx'
    exact (show y = ⟨x, hx⟩ from Subtype.ext (Subtype.ext hyx)) ▸ hy

theorem frobTwist_linearMap_ext {M : Type v} [AddCommGroup M] [Module R M]
    {P : Type*} [AddCommGroup P] [Module R P] {g₁ g₂ : frobTwist R M n →ₗ[R] P}
    (hfg : ∀ v : M, g₁ (frobTwistPow R M n v) = g₂ (frobTwistPow R M n v)) : g₁ = g₂ :=
  LinearMap.ext fun z => Submodule.span_induction (p := fun y _ => g₁ y = g₂ y)
    (fun _ h => by
      obtain ⟨v, rfl⟩ := h
      exact hfg v) (by simp)
    (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun _ _ _ hy => by simp [hy])
    (span_range_frobTwistPow R M n ▸ Submodule.mem_top)

/-- Pure-power tensor `⟨(ι v)^(n - 1), _⟩ ⊗ₜ v ∈ Sym^{n-1} M ⊗ M`. -/
noncomputable def symPowTensor (v : M) : Sym[R, M]^(n - 1) ⊗[R] M :=
  ⟨(SymmetricAlgebra.ι R M v) ^ (n - 1), pow_mem_graded_one (fun k => Sym[R, M]^k)
    (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]) (n - 1)⟩ ⊗ₜ[R] v

theorem symPowTensor_mem_ker (hn : 1 ≤ n) (v : M) :
    symPowTensor R M v ∈ LinearMap.ker (truncMulVec R n M) :=
  Subtype.ext <| by
    simp only [truncMulVec, symPowTensor, LinearMap.comp_apply, coe_mkDeg_apply,
      coe_symMulVec_tmul R M hn, ← pow_succ, Nat.sub_add_cancel hn, _root_.map_pow,
      Submodule.coe_zero]
    exact ι_pow_eq_zero R n M v

section Coideal
variable [((truncIdeal R n M).restrictScalars R).IsCoideal]

/-- The subquotient `Q(M) = ker (truncMulVec) ⧸ range (truncCodiff)`. -/
abbrev cartierQ (hn : 2 ≤ n) : Type (max u v) :=
  ↥(LinearMap.ker (truncMulVec R n M)) ⧸
    (LinearMap.range (truncCodiff R n M hn)).submoduleOf (LinearMap.ker (truncMulVec R n M))

/-- The subquotient `H(M) = ker (symMulVec) ⧸ range (truncCodiff)`. -/
abbrev cartierH (hn : 2 ≤ n) : Type (max u v) :=
  ↥(LinearMap.ker (symMulVec R n M)) ⧸
    (LinearMap.range (truncCodiff R n M hn)).submoduleOf (LinearMap.ker (symMulVec R n M))

/-- Canonical inclusion `cartierH R M hn →ₗ[R] cartierQ R M hn`. -/
noncomputable def cartierIncl (hn : 2 ≤ n) : cartierH R M hn →ₗ[R] cartierQ R M hn :=
  Submodule.subquotientMap LinearMap.id
    (fun _ hx => by simp [truncMulVec, LinearMap.mem_ker.mp hx]) (fun _ hx => hx.2)

theorem cartierIncl_injective (hn : 2 ≤ n) : Function.Injective (cartierIncl R M hn) :=
  (Submodule.subquotientMap_injective_iff _ _ _).mpr fun _ hx => hx.2

/-- Under `IsShearExponent R n`, `symMulVec ∘ truncCodiff = 0`. -/
theorem symMulVec_comp_truncCodiff (h : IsShearExponent R n) :
    symMulVec R n M ∘ₗ truncCodiff R n M h.two_le = 0 := LinearMap.ext fun z => by
  obtain ⟨y, rfl⟩ := mkDeg_surjective R n M n z
  have hcomp : (symMulVec R n M ∘ₗ truncCodiff R n M h.two_le) (mkDeg R n M n y) =
      (mulProj (fun k => Sym[R, M]^k) (n - 1) 1 n ∘ₗ
        comulProj (fun k => Sym[R, M]^k) n (n - 1) 1) y := by
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (f := truncCodiff R n M h.two_le),
      truncCodiff_comp_mkDeg, symMulVec, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply (f := TensorProduct.map _ _),
      ← TensorProduct.map_comp, LinearMap.id_comp,
      show (homogeneousSubmoduleOneEquiv R M).symm.toLinearMap ∘ₗ
        (homogeneousSubmoduleOneEquiv R M).toLinearMap = LinearMap.id from
        LinearMap.ext (homogeneousSubmoduleOneEquiv R M).symm_apply_apply,
      TensorProduct.map_id, LinearMap.id_apply]
  rw [hcomp, LinearMap.zero_apply]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.sub_add_cancel (Nat.le_of_succ_le h.two_le)).symm⟩
  have hmul : mulProj (fun k => Sym[R, M]^k) m 1 (m + 1) = GradedAlgebra.mulDeg _ m 1 :=
    TensorProduct.ext' fun a b => Subtype.ext (coe_mulProj_of_add _ rfl a b)
  change (mulProj (fun k => Sym[R, M]^k) m 1 (m + 1) ∘ₗ
    GradedAlgebra.comulDeg (fun k => Sym[R, M]^k) m 1) y = 0
  rw [hmul, SymmetricAlgebra.mulDeg_comp_comulDeg, LinearMap.smul_apply, LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul R, Nat.choose_succ_self_right, h.natCast_eq_zero, zero_smul]

/-- Canonical projection `cartierQ R M h.two_le →ₗ[R] frobTwist R M n`. -/
noncomputable def cartierProj (h : IsShearExponent R n) :
    cartierQ R M h.two_le →ₗ[R] frobTwist R M n :=
  Submodule.liftQ _
    ((symMulVec R n M ∘ₗ (LinearMap.ker (truncMulVec R n M)).subtype).codRestrict
      (frobTwist R M n) fun x => x.2)
    (fun ⟨_, _⟩ ⟨y, hy⟩ => Subtype.ext <| by
      change symMulVec R n M _ = 0
      rw [← hy, ← LinearMap.comp_apply, symMulVec_comp_truncCodiff R M h, LinearMap.zero_apply])

@[simp] theorem cartierProj_mk (h : IsShearExponent R n) {x : Sym[R, M]^(n - 1) ⊗[R] M}
    (hx : x ∈ LinearMap.ker (truncMulVec R n M)) :
    cartierProj R M h (Submodule.Quotient.mk ⟨x, hx⟩) = ⟨symMulVec R n M x, hx⟩ := rfl

theorem range_cartierIncl_eq_ker_cartierProj (h : IsShearExponent R n) :
    LinearMap.range (cartierIncl R M h.two_le) = LinearMap.ker (cartierProj R M h) :=
  Submodule.ext fun z => Submodule.Quotient.induction_on _ z fun x =>
    ⟨fun ⟨w, hw⟩ => Submodule.Quotient.induction_on _ w (fun y hy => hy ▸ Subtype.ext y.2) hw,
     fun hx => ⟨Submodule.Quotient.mk ⟨x.1, congrArg Subtype.val hx⟩, rfl⟩⟩

/-- Basis-free Cartier additivity defect over any `[CommRing R]` with `IsShearExponent R n`. -/
theorem cartier_add_defect (h : IsShearExponent R n) (u v : M) :
    symPowTensor R M (u + v) - symPowTensor R M u - symPowTensor R M v =
      truncCodiff R n M h.two_le (mkDeg R n M n
        ⟨∑ k ∈ Finset.Ico 1 n, ((-1 : R) ^ (k - 1) * Ring.inverse (k : R)) •
            ((SymmetricAlgebra.ι R M u) ^ (n - k) * (SymmetricAlgebra.ι R M v) ^ k),
          sum_mem fun _ hk => Submodule.smul_mem _ _ <| pow_mul_pow_mem_graded_one _
            (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule])
            (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule])
            (Nat.sub_add_cancel (le_of_lt (Finset.mem_Ico.mp hk).2))⟩) := by
  have hdef :=
    congrArg (TensorProduct.map LinearMap.id (homogeneousSubmoduleOneEquiv R M).toLinearMap)
      (((SymmetricAlgebra.isPrimitivelyGenerated R M).toSigned _).comulProjOf_add_defect h
        ((homogeneousSubmoduleOneEquiv R M).symm u) ((homogeneousSubmoduleOneEquiv R M).symm v))
  rw [← LinearMap.comp_apply, ← truncCodiff_comp_mkDeg R n M h.two_le, LinearMap.comp_apply] at hdef
  simpa only [symPowTensor, _root_.map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, _root_.map_add,
    coe_homogeneousSubmoduleOneEquiv_symm_apply] using hdef

/-- Field specialization of `cartier_add_defect` with explicit `((-1 : K)^k / (k : K))`. -/
theorem cartier_add_defect_field {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V : Type v} [AddCommGroup V] [Module K V]
    [((truncIdeal K p V).restrictScalars K).IsCoideal] (u v : V) :
    symPowTensor K V u + symPowTensor K V v - symPowTensor K V (u + v) =
      truncCodiff K p V (IsShearExponent.of_prime K p).two_le (mkDeg K p V p
        ⟨∑ k ∈ Finset.Ico 1 p, ((-1 : K) ^ k / (k : K)) •
            ((SymmetricAlgebra.ι K V u) ^ (p - k) * (SymmetricAlgebra.ι K V v) ^ k),
          sum_mem fun _ hk => Submodule.smul_mem _ _ <| pow_mul_pow_mem_graded_one _
            (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule])
            (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule])
            (Nat.sub_add_cancel (le_of_lt (Finset.mem_Ico.mp hk).2))⟩) := by
  rw [show symPowTensor K V u + symPowTensor K V v - symPowTensor K V (u + v) =
      -(symPowTensor K V (u + v) - symPowTensor K V u - symPowTensor K V v) by abel,
    cartier_add_defect K V (.of_prime K p), ← _root_.map_neg, ← _root_.map_neg]
  refine congrArg (truncCodiff K p V _ ∘ mkDeg K p V p) (Subtype.ext ?_)
  simp only [Submodule.coe_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← neg_smul, Ring.inverse_eq_inv', div_eq_mul_inv, ← neg_mul, ← neg_one_mul, ← pow_succ',
    Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1]

/-- Frobenius-semilinear splitting map `M →ₛₗ[h.powRingHom] cartierQ R M h.two_le`. -/
noncomputable def cartierSigma (h : IsShearExponent R n) :
    M →ₛₗ[h.powRingHom] cartierQ R M h.two_le where
  toFun v := Submodule.Quotient.mk
    ⟨symPowTensor R M v, symPowTensor_mem_ker R M (Nat.le_of_succ_le h.two_le) v⟩
  map_add' u v := by
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    change symPowTensor R M (u + v) - (symPowTensor R M u + symPowTensor R M v) ∈
      LinearMap.range (truncCodiff R n M h.two_le)
    rw [sub_add_eq_sub_sub, cartier_add_defect R M h u v]
    exact ⟨_, rfl⟩
  map_smul' r v := by
    rw [← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    have hmem : ∀ w : M, (SymmetricAlgebra.ι R M w) ^ (n - 1) ∈ Sym[R, M]^(n - 1) := fun w =>
      pow_mem_graded_one (fun k => Sym[R, M]^k)
        (by simp [TauCeti.SymmetricAlgebra.homogeneousSubmodule]) (n - 1)
    have hsm : (⟨(SymmetricAlgebra.ι R M (r • v)) ^ (n - 1), hmem (r • v)⟩ : Sym[R, M]^(n - 1)) =
        r ^ (n - 1) • ⟨(SymmetricAlgebra.ι R M v) ^ (n - 1), hmem v⟩ :=
      Subtype.ext (by simp [smul_pow])
    change symPowTensor R M (r • v) = (r ^ n) • symPowTensor R M v
    rw [symPowTensor, hsm, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      ← pow_succ, Nat.sub_add_cancel (Nat.le_of_succ_le h.two_le)]
    rfl

@[simp] theorem cartierSigma_smul (h : IsShearExponent R n) (r : R) (v : M) :
    cartierSigma R M h (r • v) = r ^ n • cartierSigma R M h v :=
  (cartierSigma R M h).map_smulₛₗ r v

theorem cartierSigma_add (h : IsShearExponent R n) (u v : M) :
    cartierSigma R M h (u + v) = cartierSigma R M h u + cartierSigma R M h v :=
  (cartierSigma R M h).map_add u v

@[simp] theorem cartierProj_cartierSigma (h : IsShearExponent R n) (v : M) :
    cartierProj R M h (cartierSigma R M h v) = frobTwistPow R M n v :=
  Subtype.ext <| Subtype.ext <| by
    have hn := Nat.le_of_succ_le h.two_le
    change (symMulVec R n M (symPowTensor R M v)).1 = (SymmetricAlgebra.ι R M v) ^ n
    rw [symPowTensor, coe_symMulVec_tmul R M hn, ← pow_succ, Nat.sub_add_cancel hn]

end Coideal
end BasisFree

section Functoriality
variable {n : ℕ} {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Induced `R`-linear map on `frobTwist` for any `f : M →ₗ[R] N`. -/
noncomputable def frobTwistMap (n : ℕ) (f : M →ₗ[R] N) : frobTwist R M n →ₗ[R] frobTwist R N n :=
  (SymmetricAlgebra.mapDeg R f n).restrict fun x hx => Subtype.ext <| by
    change mk R n N (SymmetricAlgebra.map R f x.1) = 0
    rw [← AlgHom.comp_apply, ← map_comp_mk, AlgHom.comp_apply,
      show mk R n M x.1 = 0 from congrArg Subtype.val hx, _root_.map_zero]

@[simp] theorem frobTwistMap_pow (n : ℕ) (f : M →ₗ[R] N) (v : M) :
    frobTwistMap R n f (frobTwistPow R M n v) = frobTwistPow R N n (f v) :=
  Subtype.ext <| Subtype.ext <| by
    change SymmetricAlgebra.map R f ((SymmetricAlgebra.ι R M v) ^ n) =
      (SymmetricAlgebra.ι R N (f v)) ^ n
    rw [_root_.map_pow, SymmetricAlgebra.map_apply_ι]

@[simp] theorem frobTwistMap_id (n : ℕ) :
    frobTwistMap R n (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  frobTwist_linearMap_ext R fun v => by simp

theorem frobTwistMap_comp {P : Type*} [AddCommGroup P] [Module R P] (n : ℕ)
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    frobTwistMap R n (g.comp f) = (frobTwistMap R n g).comp (frobTwistMap R n f) :=
  frobTwist_linearMap_ext R fun v => by simp

@[simp] theorem frobTwistMap_zero (hn : n ≠ 0) :
    frobTwistMap R n (0 : M →ₗ[R] N) = 0 :=
  frobTwist_linearMap_ext R fun v => Subtype.ext <| Subtype.ext <| by
    rw [frobTwistMap_pow]
    simp [frobTwistPow, zero_pow hn]

theorem frobTwistMap_add (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    (f g : M →ₗ[R] N) :
    frobTwistMap R n (f + g) = frobTwistMap R n f + frobTwistMap R n g :=
  frobTwist_linearMap_ext R fun v => Subtype.ext <| Subtype.ext <| by
    simp only [LinearMap.add_apply, frobTwistMap_pow, Submodule.coe_add]
    simp [frobTwistPow, add_pow_eq_add_pow_of_choose_eq_zero hn hchoose]

theorem frobTwistMap_sub (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
    (f g : M →ₗ[R] N) :
    frobTwistMap R n (f - g) = frobTwistMap R n f - frobTwistMap R n g :=
  eq_sub_of_add_eq <| by rw [← frobTwistMap_add R hn hchoose, sub_add_cancel]

theorem truncMulVec_naturality (hn : 1 ≤ n) (f : M →ₗ[R] N) :
    mapDeg R n f n ∘ₗ truncMulVec R n M =
      truncMulVec R n N ∘ₗ TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f :=
  TensorProduct.ext' fun x v => Subtype.ext <| by
    change map R n f (mkDeg R n M n (symMulVec R n M (x ⊗ₜ[R] v))).1 =
      mk R n N (symMulVec R n N (SymmetricAlgebra.mapDeg R f (n - 1) x ⊗ₜ[R] f v)).1
    rw [coe_mkDeg_apply, coe_symMulVec_tmul R M hn, coe_symMulVec_tmul R N hn,
      ← AlgHom.comp_apply, map_comp_mk, AlgHom.comp_apply, _root_.map_mul,
      SymmetricAlgebra.map_apply_ι]
    rfl

section CoidealNaturality
variable [((truncIdeal R n M).restrictScalars R).IsCoideal]
  [((truncIdeal R n N).restrictScalars R).IsCoideal] (h : IsShearExponent R n) (f : M →ₗ[R] N)
include h

theorem truncCodiff_naturality :
    TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f ∘ₗ truncCodiff R n M h.two_le =
      truncCodiff R n N h.two_le ∘ₗ mapDeg R n f n := by
  have hnat := comulProjOf_naturality (homogeneousSubmodule R n M) (homogeneousSubmodule R n N)
    Coalgebra.comul Coalgebra.comul (map R n f).toLinearMap (preservesGrading_map R n f)
    (map_comp_comul R n f) n (n - 1) 1
  change TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f ∘ₗ
      ((subOnePresentation R n M h.two_le).equiv.toLinearMap ∘ₗ _) =
    ((subOnePresentation R n N h.two_le).equiv.toLinearMap ∘ₗ _) ∘ₗ _
  rw [← LinearMap.comp_assoc, ← subOnePresentation_equiv_natural R M h f, LinearMap.comp_assoc,
    hnat, ← LinearMap.comp_assoc]

noncomputable def cartierQMap : cartierQ R M h.two_le →ₗ[R] cartierQ R N h.two_le :=
  Submodule.subquotientMapOfKerRange (TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f)
    (truncMulVec_naturality R (Nat.le_of_succ_le h.two_le) f).symm (truncCodiff_naturality R h f)

noncomputable def cartierHMap : cartierH R M h.two_le →ₗ[R] cartierH R N h.two_le :=
  Submodule.subquotientMapOfKerRange (TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f)
    (symMulVec_naturality R n f (Nat.le_of_succ_le h.two_le)).symm (truncCodiff_naturality R h f)

theorem cartierIncl_natural :
    cartierQMap R h f ∘ₗ cartierIncl R M h.two_le =
      cartierIncl R N h.two_le ∘ₗ cartierHMap R h f :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun _ => rfl

theorem cartierProj_natural :
    frobTwistMap R n f ∘ₗ cartierProj R M h = cartierProj R N h ∘ₗ cartierQMap R h f :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ =>
    Subtype.ext (LinearMap.congr_fun (symMulVec_naturality R n f (Nat.le_of_succ_le h.two_le)) x)

theorem cartierSigma_natural (v : M) :
    cartierQMap R h f (cartierSigma R M h v) = cartierSigma R N h (f v) :=
  congrArg Submodule.Quotient.mk <| Subtype.ext <| by
    change TensorProduct.map (SymmetricAlgebra.mapDeg R f (n - 1)) f (symPowTensor R M v) = _
    refine (TensorProduct.map_tmul _ _ _ _).trans <| congrArg (· ⊗ₜ[R] f v) (Subtype.ext ?_)
    change SymmetricAlgebra.map R f ((SymmetricAlgebra.ι R M v) ^ (n - 1)) = _
    rw [_root_.map_pow, SymmetricAlgebra.map_apply_ι]

end CoidealNaturality
end Functoriality

section BinomialBasis
variable {n : ℕ} (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

theorem frobTwistPow_eq_sum {M : Type v} [AddCommGroup M] [Module R M] {I : Type*}
    (b : Basis I R M) (v : M) :
    frobTwistPow R M n v =
      ∑ i ∈ (b.repr v).support, (b.repr v i ^ n) • frobTwistPow R M n (b i) :=
  Subtype.ext <| Subtype.ext <| by
    simp only [Submodule.coe_sum, SetLike.val_smul]
    change (SymmetricAlgebra.ι R M v) ^ n =
      ∑ i ∈ (b.repr v).support, (b.repr v i ^ n) • (SymmetricAlgebra.ι R M (b i)) ^ n
    conv_lhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [_root_.map_sum, Finset.sum_pow_eq_sum_pow_of_choose_eq_zero hn hchoose]
    exact Finset.sum_congr rfl fun _ _ => by rw [LinearMap.map_smul, smul_pow]

/-- Basis `{ ⟨(ι (b i))^n, _⟩ }` of `frobTwist R M n` for any basis `b : Basis I R M`. -/
noncomputable def powBasis {M : Type v} [AddCommGroup M] [Module R M] {I : Type*}
    (b : Basis I R M) : Basis I R (frobTwist R M n) :=
  Basis.mk (v := fun i => frobTwistPow R M n (b i))
    (LinearIndependent.of_comp ((SymmetricAlgebra.equivMvPolynomial b).toLinearMap ∘ₗ
      (Sym[R, M]^n).subtype ∘ₗ (frobTwist R M n).subtype) <| by
      convert (MvPolynomial.basisMonomials I R).linearIndependent.comp
        (fun i => Finsupp.single i n) (Finsupp.single_left_injective hn)
      funext i
      change SymmetricAlgebra.equivMvPolynomial b ((SymmetricAlgebra.ι R M (b i)) ^ n) = _
      rw [_root_.map_pow, ← SymmetricAlgebra.equivMvPolynomial_symm_X b i,
        AlgEquiv.apply_symm_apply, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coe_basisMonomials]
      rfl)
    (by
      rw [← span_range_frobTwistPow R M n, Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      rw [frobTwistPow_eq_sum R hn hchoose b v]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

@[simp] theorem powBasis_apply {M : Type v} [AddCommGroup M] [Module R M] {I : Type*}
    (b : Basis I R M) (i : I) : powBasis R hn hchoose b i = frobTwistPow R M n (b i) := by
  simp [powBasis]

theorem rank_frobTwist (M : Type v) [AddCommGroup M] [Module R M]
    [StrongRankCondition R] [Module.Free R M] :
    Module.rank R (frobTwist R M n) = Cardinal.lift.{u} (Module.rank R M) := by
  let b := Module.Free.chooseBasis R M
  apply Cardinal.lift_injective.{v}
  rw [Cardinal.lift_lift, ← b.mk_eq_rank'']
  exact (powBasis R hn hchoose b).mk_eq_rank.symm

theorem finrank_frobTwist (M : Type v) [AddCommGroup M] [Module R M]
    [StrongRankCondition R] [Module.Free R M] :
    finrank R (frobTwist R M n) = finrank R M := by
  simp [finrank, rank_frobTwist R hn hchoose M]

/-- Canonical `R`-linear lift of an additive `n`-homogeneous map `φ : M → P` to
`frobTwist R M n →ₗ[R] P` for any `[Module.Projective R M]`, `[AddCommMonoid P] [Module R P]`,
`n ≠ 0`, and vanishing middle binomials (non-vacuous for all `n ≥ 1`, including `n = 1`). -/
noncomputable def frobTwistLift {M : Type v} {P : Type*} [AddCommGroup M] [Module R M]
    [Projective R M] [AddCommMonoid P] [Module R P] (φ : M → P)
    (_hadd : ∀ u v, φ (u + v) = φ u + φ v) (_hsmul : ∀ (r : R) (v : M), φ (r • v) = r ^ n • φ v) :
    frobTwist R M n →ₗ[R] P :=
  ((powBasis R hn hchoose (Finsupp.basisSingleOne : Basis M R (M →₀ R))).constr R φ) ∘ₗ
    frobTwistMap R n (Classical.choose (Module.projective_lifting_property
      (Finsupp.linearCombination R (id : M → M)) LinearMap.id
      (Finsupp.linearCombination_id_surjective R M)))

@[simp] theorem frobTwistLift_pow {M : Type v} {P : Type*} [AddCommGroup M] [Module R M]
    [Projective R M] [AddCommMonoid P] [Module R P] (φ : M → P)
    (hadd : ∀ u v, φ (u + v) = φ u + φ v) (hsmul : ∀ (r : R) (v : M), φ (r • v) = r ^ n • φ v)
    (v : M) : frobTwistLift R hn hchoose φ hadd hsmul (frobTwistPow R M n v) = φ v := by
  let b : Basis M R (M →₀ R) := Finsupp.basisSingleOne
  let hs := Classical.choose_spec (Module.projective_lifting_property
    (Finsupp.linearCombination R (id : M → M)) LinearMap.id
    (Finsupp.linearCombination_id_surjective R M))
  let φHom : M →+ P := AddMonoidHom.mk ⟨φ, by simpa [zero_pow hn] using hsmul 0 0⟩ hadd
  change ((powBasis R hn hchoose b).constr R φ) (frobTwistMap R n _ (frobTwistPow R M n v)) = φ v
  rw [frobTwistMap_pow, frobTwistPow_eq_sum R hn hchoose b, _root_.map_sum,
    Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.map_smul, ← powBasis_apply R hn hchoose b i, Basis.constr_basis, ← hsmul]]
  exact (_root_.map_sum φHom _ _).symm.trans (congrArg φ (LinearMap.congr_fun hs v))

end BinomialBasis

section BasisAndProjective
variable {n : ℕ} (h : IsShearExponent R n)
include h

section Projective
variable (M : Type v) [AddCommGroup M] [Module R M]
  [((truncIdeal R n M).restrictScalars R).IsCoideal]

/-- Canonical `R`-linear Cartier section for any `[Module.Projective R M]`. -/
noncomputable def cartierSection [Projective R M] :
    frobTwist R M n →ₗ[R] cartierQ R M h.two_le :=
  frobTwistLift R h.ne_zero (fun _ => h.choose_eq_zero) (cartierSigma R M h)
    (cartierSigma_add R M h) (cartierSigma_smul R M h)

@[simp] theorem cartierSection_pow [Projective R M] (v : M) :
    cartierSection R h M (frobTwistPow R M n v) = cartierSigma R M h v :=
  frobTwistLift_pow R h.ne_zero (fun _ => h.choose_eq_zero) (cartierSigma R M h)
    (cartierSigma_add R M h) (cartierSigma_smul R M h) v

theorem cartierSection_unique [Projective R M] {s : frobTwist R M n →ₗ[R] cartierQ R M h.two_le}
    (hs : ∀ v, s (frobTwistPow R M n v) = cartierSigma R M h v) : s = cartierSection R h M :=
  frobTwist_linearMap_ext R fun v => (hs v).trans (cartierSection_pow R h M v).symm

theorem cartierProj_comp_cartierSection [Projective R M] :
    (cartierProj R M h).comp (cartierSection R h M) = LinearMap.id :=
  frobTwist_linearMap_ext R fun v => by simp

/-- Natural Cartier splitting `cartierQ R M h.two_le ≃ₗ[R] cartierH × frobTwist`. -/
noncomputable def cartierSplitting [Projective R M] :
    cartierQ R M h.two_le ≃ₗ[R] cartierH R M h.two_le × frobTwist R M n :=
  LinearEquiv.ofSplitExact (cartierIncl R M h.two_le) (cartierProj R M h) (cartierSection R h M)
    (cartierIncl_injective R M h.two_le) (range_cartierIncl_eq_ker_cartierProj R M h)
    (cartierProj_comp_cartierSection R h M)

/-- Natural bottom-layer `(n - 2)` splitting `BottomLayer (shearEnd) (n - 2) ≃ₗ H × M^{(1)}`. -/
noncomputable def bottomLayerSubTwoSplitting [Projective R M] :
    BottomLayer (shearEnd R n M) (n - 2) ≃ₗ[R] cartierH R M h.two_le × frobTwist R M n :=
  (bottomLayerSubTwoEquiv R M h).trans (cartierSplitting R h M)

section SplittingNaturality
variable {M} {N : Type v'} [AddCommGroup N] [Module R N]
  [((truncIdeal R n N).restrictScalars R).IsCoideal] [Projective R M] [Projective R N]

theorem cartierSection_natural (f : M →ₗ[R] N) :
    (cartierQMap R h f).comp (cartierSection R h M) =
      (cartierSection R h N).comp (frobTwistMap R n f) :=
  frobTwist_linearMap_ext R fun v => by simp [cartierSigma_natural]

theorem cartierSplitting_natural (f : M →ₗ[R] N) (x : cartierQ R M h.two_le) :
    cartierSplitting R h N (cartierQMap R h f x) =
      Prod.map (cartierHMap R h f) (frobTwistMap R n f) (cartierSplitting R h M x) :=
  LinearEquiv.ofSplitExact_natural _ _ _ _ _ _ _ _ _
    (cartierIncl_natural R h f) (cartierSection_natural R h f) x

theorem bottomLayerSubTwoSplitting_natural (f : M →ₗ[R] N)
    (x : BottomLayer (shearEnd R n M) (n - 2)) :
    bottomLayerSubTwoSplitting R h N (BottomLayer.map (shearEnd_naturality R n f) (n - 2) x) =
      Prod.map (cartierHMap R h f) (frobTwistMap R n f) (bottomLayerSubTwoSplitting R h M x) := by
  dsimp only [bottomLayerSubTwoSplitting, LinearEquiv.trans_apply]
  rw [← cartierSplitting_natural R h f]
  refine congrArg (cartierSplitting R h N) ?_
  unfold cartierQMap Submodule.subquotientMapOfKerRange
  exact bottomLayerSubTwoEquiv_natural R M h f x

end SplittingNaturality

theorem additiveInvariant_bottomLayer_sub_two_cartier [Projective R M] {α : Type w}
    [AddCommMonoid α] (μ : AdditiveInvariant.{u, max u v, w} R α) :
    μ.eval (BottomLayer (shearEnd R n M) (n - 2)) =
      μ.eval (cartierH R M h.two_le) + μ.eval (frobTwist R M n) :=
  (μ.map_equiv (bottomLayerSubTwoSplitting R h M)).trans (μ.map_prod _ _)

theorem finrank_bottomLayer_sub_two_cartier [HasRankNullity.{max u v, u} R] [StrongRankCondition R]
    [Module.Free R M] (hfin : Module.rank R (BottomLayer (shearEnd R n M) (n - 2)) < ℵ₀) :
    finrank R (BottomLayer (shearEnd R n M) (n - 2)) =
      finrank R (cartierH R M h.two_le) + finrank R M := by
  have hrank := additiveInvariant_bottomLayer_sub_two_cartier R h M (AdditiveInvariant.rank R)
  simp only [AdditiveInvariant.rank_eval] at hrank
  rw [finrank, hrank, Cardinal.toNat_add
    (lt_of_le_of_lt le_self_add (hrank ▸ hfin)) (lt_of_le_of_lt le_add_self (hrank ▸ hfin)),
    ← finrank, ← finrank, finrank_frobTwist R h.ne_zero (fun _ => h.choose_eq_zero) M]

end Projective
end BasisAndProjective

end TruncatedSymmetricAlgebra
