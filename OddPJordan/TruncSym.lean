module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import OddPJordan.VerPMonoidal
public import OddPJordan.BCoreFamilies

set_option linter.style.header false

/-!
# Truncated Symmetric Algebras `T(M) = S(M) / (v^p : v ∈ M)` for Arbitrary Prime `p`

This file develops the coordinate-free truncated symmetric algebra `TruncAlg K p M` and its
graded homogeneous components `TruncSym K p M a` over any field `K` of prime characteristic `p`,
together with:

1. `F1Alg K P`: the `K`-algebra structure on the first `P`-layer `F_1(P - 1)` of any `K`-algebra
   endomorphism `P : R →ₐ[K] R` (using the general-`p` `verPBilin11` pairing from
   `VerPMonoidal.lean`).
2. Coordinate-free universal property (`TruncAlg.lift`), functoriality (`TruncAlg.map`),
   algebra exponential isomorphism `TruncAlg.prodEquiv`, internal `ℕ`-grading
   `GradedAlgebra (TruncSym K p M)`, and degree-`a` maps `truncSymMap p a f`.
3. Explicit monomial basis `truncAlgCoordEquiv` / `truncSymCoordEquiv` from any finite basis,
   `FiniteDimensional` instances, `finrank_truncSym_eq`, vanishing above `(p - 1) * dim M`,
   and the graded exponential isomorphism `truncSymProdEquiv` plus
   `hasLayerParity_truncSym_prodMap`.
4. Exact `c = 1` and `c = p` `P`-layer formulas for `TruncSym K p (J_w ⊠ J_c^P) a` for ALL primes
   `p`, ALL `w`, and ALL degrees `a` (`blockCount_bottomLayer_truncSym_jordanBlock_prime` and
   `hasLayerParity_truncSym_tensor_prime`).
-/

@[expose] public section

open Module SpinJordan OddPBarrier
open scoped TensorProduct DirectSum

namespace OddPJordan

/-- Frobenius additivity `(x + y)^p = x^p + y^p` in ANY commutative `K`-algebra `A` over a field
`K` of prime characteristic `p` (handling both nontrivial and subsingleton algebras). -/
lemma add_pow_prime_of_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : Type*} [CommRing A] [Algebra K A] (x y : A) :
    (x + y) ^ p = x ^ p + y ^ p := by
  by_cases h : Nontrivial A
  · have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    exact add_pow_char x y p
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp h
    exact Subsingleton.elim _ _

/-- Frobenius sum formula `(∑ i ∈ s, f i)^p = ∑ i ∈ s, f i ^ p` in ANY commutative `K`-algebra
`A` over a field `K` of prime characteristic `p`. -/
lemma sum_pow_prime_of_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : Type*} [CommRing A] [Algebra K A] {ι : Type*} (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_pow_prime_of_charP (K := K) p, ih]

/-! ### 1. Algebra Structure `F1Alg K P` on `F_1(P - 1)` (General Field `K`) -/

section F1Alg

variable {K : Type*} [Field K]

/-- The `K`-algebra on `F_1(P - 1) = BottomLayer (P - 1) 1` associated to any `K`-algebra
endomorphism `P : R →ₐ[K] R`. -/
structure F1Alg (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R] (P : R →ₐ[K] R) where
  val : BottomLayer (P.toLinearMap - 1) 1

namespace F1Alg

variable {R S : Type*} [Ring R] [Algebra K R] [Ring S] [Algebra K S]

@[ext]
lemma ext {P : R →ₐ[K] R} {x y : F1Alg K P} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance (P : R →ₐ[K] R) : AddCommGroup (F1Alg K P) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

noncomputable instance (P : R →ₐ[K] R) : Module K (F1Alg K P) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := ext (one_smul K _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul K _)

/-- Canonical constructor from a `P`-fixed element `x : R` (`(P - 1) x = 0`). -/
noncomputable def ofFixed {P : R →ₐ[K] R} (x : R) (hx : (P.toLinearMap - 1) x = 0) : F1Alg K P :=
  ⟨Submodule.Quotient.mk ⟨x, mem_layerNum_one hx⟩⟩

noncomputable instance (P : R →ₐ[K] R) : One (F1Alg K P) :=
  ⟨ofFixed 1 (by simp)⟩

noncomputable instance (P : R →ₐ[K] R) : Mul (F1Alg K P) :=
  ⟨fun x y ↦ ⟨verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P) x.val y.val⟩⟩

@[simp] lemma zero_val {P : R →ₐ[K] R} : (0 : F1Alg K P).val = 0 := rfl
@[simp] lemma add_val {P : R →ₐ[K] R} (x y : F1Alg K P) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val {P : R →ₐ[K] R} (x : F1Alg K P) : (-x).val = -x.val := rfl
@[simp] lemma sub_val {P : R →ₐ[K] R} (x y : F1Alg K P) : (x - y).val = x.val - y.val := rfl
@[simp] lemma smul_val {P : R →ₐ[K] R} (r : K) (x : F1Alg K P) : (r • x).val = r • x.val := rfl
@[simp] lemma mul_val {P : R →ₐ[K] R} (x y : F1Alg K P) :
    (x * y).val = verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P) x.val y.val := rfl

lemma ofFixed_mul_ofFixed {P : R →ₐ[K] R} {x y : R} (hx : (P.toLinearMap - 1) x = 0)
    (hy : (P.toLinearMap - 1) y = 0) :
    ofFixed x hx * ofFixed y hy =
      ofFixed (x * y) (by
        have hB := isUnipBilin_algMul P x y
        rw [hx, hy] at hB
        simpa using hB) := by
  apply ext
  exact verPBilin11_mk (LinearMap.mul K R) (isUnipBilin_algMul P) _ _

noncomputable instance (P : R →ₐ[K] R) : Ring (F1Alg K P) where
  left_distrib _ _ _ := ext (by simp [map_add])
  right_distrib _ _ _ := ext (by simp [map_add])
  zero_mul _ := ext (by simp)
  mul_zero _ := ext (by simp)
  one_mul x := ext <| by
    rw [mul_val]
    induction x.val using Submodule.Quotient.induction_on with
    | H m =>
      change verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P)
        (Submodule.Quotient.mk _) (Submodule.Quotient.mk m) = Submodule.Quotient.mk m
      rw [verPBilin11_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (one_mul m.1))
  mul_one x := ext <| by
    rw [mul_val]
    induction x.val using Submodule.Quotient.induction_on with
    | H m =>
      change verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P)
        (Submodule.Quotient.mk m) (Submodule.Quotient.mk _) = Submodule.Quotient.mk m
      rw [verPBilin11_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_one m.1))
  mul_assoc x y z := ext <|
    verPBilin_assoc_111 (isUnipBilin_algMul P) (isUnipBilin_algMul P)
      (isUnipBilin_algMul P) (isUnipBilin_algMul P) (fun a b c ↦ mul_assoc a b c)
      x.val y.val z.val

lemma ofFixed_pow {P : R →ₐ[K] R} {x : R} (hx : (P.toLinearMap - 1) x = 0) :
    ∀ n : ℕ, ofFixed x hx ^ n = ofFixed (x ^ n) (by
      have hP : P x = x := sub_eq_zero.mp hx
      simp [map_pow, hP]) := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    apply ext
    exact congrArg Submodule.Quotient.mk (Subtype.ext (pow_zero x).symm)
  | succ n ih =>
    rw [pow_succ, ih, ofFixed_mul_ofFixed]
    apply ext
    exact congrArg Submodule.Quotient.mk (Subtype.ext (pow_succ x n).symm)

noncomputable instance {C : Type*} [CommRing C] [Algebra K C] (P : C →ₐ[K] C) :
    CommRing (F1Alg K P) where
  mul_comm x y := ext <| by
    rw [mul_val, mul_val]
    induction x.val using Submodule.Quotient.induction_on with
    | H m =>
      induction y.val using Submodule.Quotient.induction_on with
      | H n =>
        rw [verPBilin11_mk, verPBilin11_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_comm m.1 n.1))

noncomputable instance (P : R →ₐ[K] R) : Algebra K (F1Alg K P) :=
  Algebra.ofModule (fun _ _ _ ↦ ext (by simp)) (fun _ _ _ ↦ ext (by simp))

/-- Functorial `K`-algebra homomorphism `F1Alg K PR →ₐ[K] F1Alg K PS`. -/
noncomputable def map {PR : R →ₐ[K] R} {PS : S →ₐ[K] S}
    (φ : R →ₐ[K] S) (hφ : ∀ x, φ (PR x) = PS (φ x)) :
    F1Alg K PR →ₐ[K] F1Alg K PS :=
  have hD : ∀ x, φ.toLinearMap ((PR.toLinearMap - 1) x) =
      (PS.toLinearMap - 1) (φ.toLinearMap x) := fun x ↦ by
    simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, Module.End.one_apply, map_sub, hφ]
  { toFun := fun z ↦ ⟨bottomLayerHom (PR.toLinearMap - 1) (PS.toLinearMap - 1)
      φ.toLinearMap hD 1 z.val⟩
    map_one' := ext <| by
      change bottomLayerHom _ _ φ.toLinearMap hD 1 (Submodule.Quotient.mk _) =
        Submodule.Quotient.mk _
      rw [bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (map_one φ))
    map_mul' := fun x y ↦ ext <|
      verPBilin11_comp (isUnipBilin_algMul PR) (isUnipBilin_algMul PS)
        φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b) x.val y.val
    map_zero' := ext (by simp)
    map_add' := fun _ _ ↦ ext (by simp)
    commutes' := fun r ↦ ext <| by
      change bottomLayerHom _ _ φ.toLinearMap hD 1 (r • (1 : F1Alg K PR).val) =
        r • (1 : F1Alg K PS).val
      rw [map_smul]
      congr 1
      change bottomLayerHom _ _ φ.toLinearMap hD 1 (Submodule.Quotient.mk _) =
        Submodule.Quotient.mk _
      rw [bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (map_one φ)) }

@[simp]
lemma map_ofFixed {PR : R →ₐ[K] R} {PS : S →ₐ[K] S}
    (φ : R →ₐ[K] S) (hφ : ∀ x, φ (PR x) = PS (φ x))
    (x : R) (hx : (PR.toLinearMap - 1) x = 0) :
    map φ hφ (ofFixed x hx) =
      ofFixed (φ x) (by
        have hP : PR x = x := sub_eq_zero.mp hx
        have hPS : PS (φ x) = φ x := by rw [← hφ, hP]
        exact sub_eq_zero.mpr hPS) := by
  apply ext
  exact bottomLayerHom_mkQ _ _ _ _ 1 _

end F1Alg

end F1Alg

/-! ### 2. Coordinate-Free Truncated Symmetric Algebra `TruncAlg K p M` -/

section TruncAlgDef

variable (K : Type*) [Field K] (p : ℕ)
variable (M : Type*) [AddCommGroup M] [Module K M]

/-- The ideal `(v^p : v ∈ M)` inside `SymmetricAlgebra K M`. -/
def truncAlgIdeal : Ideal (SymmetricAlgebra K M) :=
  Ideal.span (Set.range fun v : M ↦ SymmetricAlgebra.ι K M v ^ p)

/-- The truncated symmetric algebra `T(M) = S(M) / (v^p : v ∈ M)`.
Defined as a structure wrapper with direct `CommRing` / `Algebra` instances so typeclass synthesis
stays O(1) with zero quotient/diamond issues. -/
structure TruncAlg : Type _ where
  val : SymmetricAlgebra K M ⧸ truncAlgIdeal K p M

namespace TruncAlg

@[ext]
lemma ext {K : Type*} [Field K] {p : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    {x y : TruncAlg K p M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance : CommRing (TruncAlg K p M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  one := ⟨1⟩
  mul x y := ⟨x.val * y.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _)
  left_distrib _ _ _ := ext (left_distrib _ _ _)
  right_distrib _ _ _ := ext (right_distrib _ _ _)
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  npow_zero _ := ext (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ _ := ext (Nat.cast_succ _)
  intCast_ofNat _ := ext (Int.cast_natCast _)
  intCast_negSucc _ := ext (Int.cast_negSucc _)
  mul_comm _ _ := ext (mul_comm _ _)

noncomputable instance : Algebra K (TruncAlg K p M) where
  smul r x := ⟨r • x.val⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap K _ r⟩
      map_one' := ext (map_one _)
      map_mul' := fun _ _ ↦ ext (map_mul _ _ _)
      map_zero' := ext (map_zero _)
      map_add' := fun _ _ ↦ ext (map_add _ _ _) }
  commutes' r x := ext (Algebra.commutes r x.val)
  smul_def' r x := ext (Algebra.smul_def r x.val)

/-- Canonical quotient `K`-algebra homomorphism `S(M) →ₐ[K] T(M)`. -/
noncomputable def mkₐ : SymmetricAlgebra K M →ₐ[K] TruncAlg K p M where
  toFun x := ⟨Ideal.Quotient.mkₐ K (truncAlgIdeal K p M) x⟩
  map_one' := ext (map_one _)
  map_mul' _ _ := ext (map_mul _ _ _)
  map_zero' := ext (map_zero _)
  map_add' _ _ := ext (map_add _ _ _)
  commutes' r := ext (AlgHom.commutes (Ideal.Quotient.mkₐ K (truncAlgIdeal K p M)) r)

lemma mkₐ_surjective : Function.Surjective (mkₐ K p M) := fun ⟨z⟩ ↦ by
  rcases Ideal.Quotient.mk_surjective z with ⟨x, rfl⟩
  exact ⟨x, rfl⟩

/-- Canonical `K`-linear inclusion `M →ₗ[K] T(M)`. -/
noncomputable def ι : M →ₗ[K] TruncAlg K p M :=
  (mkₐ K p M).toLinearMap.comp (SymmetricAlgebra.ι K M)

@[simp]
lemma ι_pow_p (v : M) : ι K p M v ^ p = 0 := by
  apply ext
  change Ideal.Quotient.mk (truncAlgIdeal K p M) (SymmetricAlgebra.ι K M v) ^ p = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨v, rfl⟩

@[elab_as_elim]
theorem induction {K : Type*} [Field K] {p : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    {motive : TruncAlg K p M → Prop}
    (algebraMap : ∀ r, motive (algebraMap K (TruncAlg K p M) r))
    (ι : ∀ x, motive (ι K p M x))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (z : TruncAlg K p M) : motive z := by
  rcases mkₐ_surjective K p M z with ⟨y, rfl⟩
  induction y using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact algebraMap r
  | ι x => exact ι x
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

variable {K p M}

/-- Universal property of `TruncAlg K p M`: any `K`-linear map `f : M →ₗ[K] A` into a commutative
`K`-semiring algebra `A` satisfying `f v ^ p = 0` for all `v : M` lifts uniquely to a `K`-algebra
homomorphism `TruncAlg K p M →ₐ[K] A`. -/
noncomputable def lift {A : Type*} [CommSemiring A] [Algebra K A] (f : M →ₗ[K] A)
    (hf : ∀ v : M, f v ^ p = 0) : TruncAlg K p M →ₐ[K] A :=
  let g : (SymmetricAlgebra K M ⧸ truncAlgIdeal K p M) →ₐ[K] A :=
    Ideal.Quotient.liftₐ (truncAlgIdeal K p M) (SymmetricAlgebra.lift f) <| by
      have hle : truncAlgIdeal K p M ≤ RingHom.ker (SymmetricAlgebra.lift f).toRingHom := by
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨v, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          map_pow, SymmetricAlgebra.lift_ι_apply, hf v]
      intro a ha
      exact RingHom.mem_ker.mp (hle ha)
  { toFun := fun z ↦ g z.val
    map_one' := map_one g
    map_mul' := fun x y ↦ map_mul g x.val y.val
    map_zero' := map_zero g
    map_add' := fun x y ↦ map_add g x.val y.val
    commutes' := fun r ↦ AlgHom.commutes g r }

@[simp]
lemma lift_ι {A : Type*} [CommSemiring A] [Algebra K A] (f : M →ₗ[K] A)
    (hf : ∀ v : M, f v ^ p = 0) (v : M) :
    lift f hf (ι K p M v) = f v :=
  SymmetricAlgebra.lift_ι_apply f v

lemma algHom_ext {A : Type*} [CommSemiring A] [Algebra K A]
    {F G : TruncAlg K p M →ₐ[K] A} (h : ∀ v : M, F (ι K p M v) = G (ι K p M v)) :
    F = G := by
  ext z
  induction z using TruncAlg.induction with
  | algebraMap r => simp
  | ι v => exact h v
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- Functorial `K`-algebra homomorphism `TruncAlg K p M →ₐ[K] TruncAlg K p N`. -/
noncomputable def map {N : Type*} [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) :
    TruncAlg K p M →ₐ[K] TruncAlg K p N :=
  lift ((ι K p N).comp f) (fun v ↦ ι_pow_p K p N (f v))

@[simp]
lemma map_ι {N : Type*} [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (v : M) :
    map (p := p) f (ι K p M v) = ι K p N (f v) :=
  lift_ι _ _ v

@[simp]
lemma map_id : map (p := p) (LinearMap.id : M →ₗ[K] M) = AlgHom.id K (TruncAlg K p M) :=
  algHom_ext fun _ ↦ by simp

lemma map_comp {N Q : Type*} [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q]
    (g : N →ₗ[K] Q) (f : M →ₗ[K] N) :
    map (p := p) (g.comp f) = (map (p := p) g).comp (map (p := p) f) :=
  algHom_ext fun _ ↦ by simp

lemma map_pow (f : Module.End K M) :
    ∀ k : ℕ, (map (p := p) f).toLinearMap ^ k = (map (p := p) (f ^ k)).toLinearMap := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id, map_id]; rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp, ih]
    apply LinearMap.ext; intro z
    exact (AlgHom.congr_fun (map_comp (p := p) f (f ^ k)) z).symm

/-- Functorial `K`-algebra equivalence induced by a linear equivalence `e : M ≃ₗ[K] N`. -/
noncomputable def mapEquiv {N : Type*} [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) :
    TruncAlg K p M ≃ₐ[K] TruncAlg K p N :=
  AlgEquiv.ofAlgHom (map (p := p) e.toLinearMap) (map (p := p) e.symm.toLinearMap)
    (algHom_ext fun v ↦ by simp) (algHom_ext fun v ↦ by simp)

@[simp]
lemma mapEquiv_ι {N : Type*} [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (v : M) :
    mapEquiv (p := p) e (ι K p M v) = ι K p N (e v) :=
  map_ι _ v

/-- Algebra exponential isomorphism `T(M × N) ≃ₐ[K] T(M) ⊗[K] T(N)` in prime characteristic `p`. -/
noncomputable def prodEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    (M N : Type*) [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] :
    TruncAlg K p (M × N) ≃ₐ[K] (TruncAlg K p M ⊗[K] TruncAlg K p N) :=
  let toF : (M × N) →ₗ[K] (TruncAlg K p M ⊗[K] TruncAlg K p N) :=
    (Algebra.TensorProduct.includeLeft.toLinearMap.comp
        ((ι K p M).comp (LinearMap.fst K M N))) +
      (Algebra.TensorProduct.includeRight.toLinearMap.comp
        ((ι K p N).comp (LinearMap.snd K M N)))
  have htoF : ∀ xy : M × N, toF xy ^ p = 0 := fun ⟨m, n⟩ ↦ by
    change (ι K p M m ⊗ₜ[K] (1 : TruncAlg K p N) + (1 : TruncAlg K p M) ⊗ₜ[K] ι K p N n) ^ p = 0
    rw [add_pow_prime_of_charP (K := K) p, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, ι_pow_p, ι_pow_p, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
  let fwd : TruncAlg K p (M × N) →ₐ[K] (TruncAlg K p M ⊗[K] TruncAlg K p N) := lift toF htoF
  let bwd : (TruncAlg K p M ⊗[K] TruncAlg K p N) →ₐ[K] TruncAlg K p (M × N) :=
    Algebra.TensorProduct.lift (map (p := p) (LinearMap.inl K M N))
      (map (p := p) (LinearMap.inr K M N)) (fun _ _ ↦ Commute.all _ _)
  AlgEquiv.ofAlgHom fwd bwd
    (Algebra.TensorProduct.ext
      (algHom_ext fun m ↦ by simp [fwd, bwd, toF])
      (algHom_ext fun n ↦ by simp [fwd, bwd, toF]))
    (algHom_ext fun ⟨m, n⟩ ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, lift_ι, toF, LinearMap.add_apply,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        map_add, bwd, Algebra.TensorProduct.lift_tmul, map_ι, map_one, mul_one, one_mul,
        LinearMap.inl_apply, LinearMap.inr_apply]
      rw [← map_add]
      exact congrArg (ι K p (M × N)) (Prod.ext (by simp) (by simp)))

@[simp]
lemma prodEquiv_ι (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (m : M) (n : N) :
    prodEquiv p M N (ι K p (M × N) (m, n)) =
      ι K p M m ⊗ₜ[K] (1 : TruncAlg K p N) + (1 : TruncAlg K p M) ⊗ₜ[K] ι K p N n := by
  exact (SymmetricAlgebra.lift_ι_apply _ (m, n)).trans (by simp)

@[simp]
lemma prodEquiv_symm_tmul (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (a : TruncAlg K p M) (b : TruncAlg K p N) :
    (prodEquiv p M N).symm (a ⊗ₜ[K] b) =
      map (p := p) (LinearMap.inl K M N) a * map (p := p) (LinearMap.inr K M N) b := rfl

end TruncAlg

end TruncAlgDef

/-! ### 3. Graded Homogeneous Components `TruncSym K p M a` -/

section TruncSymDef

variable {K : Type*} [Field K]

/-- Degree-`a` homogeneous component `T^a(M)` as a submodule of `TruncAlg K p M`. -/
noncomputable def TruncSym (K : Type*) [Field K] (p : ℕ) (M : Type*) [AddCommGroup M]
    [Module K M] (a : ℕ) : Submodule K (TruncAlg K p M) :=
  (LinearMap.range (TruncAlg.ι K p M)) ^ a

namespace TruncSym

variable {p : ℕ} {M N Q : Type*}
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q]

instance (p : ℕ) (M : Type*) [AddCommGroup M] [Module K M] :
    SetLike.GradedMonoid (TruncSym K p M) :=
  Submodule.nat_power_gradedMonoid (LinearMap.range (TruncAlg.ι K p M))

lemma one_mem : (1 : TruncAlg K p M) ∈ TruncSym K p M 0 :=
  SetLike.GradedOne.one_mem

lemma ι_mem (v : M) : TruncAlg.ι K p M v ∈ TruncSym K p M 1 := by
  simpa only [TruncSym, pow_one] using LinearMap.mem_range_self (TruncAlg.ι K p M) v

lemma mul_mem {a b : ℕ} {x y : TruncAlg K p M} (hx : x ∈ TruncSym K p M a)
    (hy : y ∈ TruncSym K p M b) : x * y ∈ TruncSym K p M (a + b) :=
  SetLike.GradedMul.mul_mem hx hy

lemma pow_mem {a : ℕ} {x : TruncAlg K p M} (hx : x ∈ TruncSym K p M a) :
    ∀ k : ℕ, x ^ k ∈ TruncSym K p M (k * a) := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact one_mem
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul, add_comm]
    exact mul_mem hx ih

lemma prod_mem {ι : Type*} (s : Finset ι) (f : ι → TruncAlg K p M) (deg : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ TruncSym K p M (deg i)) :
    ∏ i ∈ s, f i ∈ TruncSym K p M (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Auxiliary `M →ₗ[K] ⨁ i, TruncSym K p M i` used to construct `GradedAlgebra (TruncSym K p M)`. -/
noncomputable def gradedι (K : Type*) [Field K] (p : ℕ) (M : Type*) [AddCommGroup M] [Module K M] :
    M →ₗ[K] ⨁ i : ℕ, TruncSym K p M i :=
  DirectSum.lof K ℕ (fun i ↦ TruncSym K p M i) 1 ∘ₗ
    (TruncAlg.ι K p M).codRestrict (TruncSym K p M 1) ι_mem

private lemma directSum_of_pow (x : TruncSym K p M 1) :
    ∀ k : ℕ, (DirectSum.of (fun i : ℕ ↦ TruncSym K p M i) 1 x) ^ k =
      DirectSum.of (fun i : ℕ ↦ TruncSym K p M i) k
        ⟨x.1 ^ k, by simpa only [mul_one] using pow_mem x.2 k⟩ := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero]
    change DirectSum.of (fun i : ℕ ↦ TruncSym K p M i) 0 ⟨1, one_mem⟩ = _
    congr 1
    exact Subtype.ext (pow_zero x.1).symm
  | succ k ih =>
    rw [pow_succ, ih, DirectSum.of_mul_of]
    congr 1
    exact Subtype.ext (by change x.1 ^ k * x.1 = x.1 ^ (k + 1); rw [pow_succ])

lemma gradedι_pow_p (K : Type*) [Field K] (p : ℕ) (M : Type*) [AddCommGroup M] [Module K M]
    (v : M) : gradedι K p M v ^ p = 0 := by
  change (DirectSum.of (fun i : ℕ ↦ TruncSym K p M i) 1 ⟨TruncAlg.ι K p M v, ι_mem v⟩) ^ p = 0
  rw [directSum_of_pow]
  exact DFinsupp.single_eq_zero.mpr (Subtype.ext (TruncAlg.ι_pow_p K p M v))

/-- Auxiliary graded lift `TruncAlg K p M →ₐ[K] ⨁ i, TruncSym K p M i`. -/
noncomputable def gradedLift (K : Type*) [Field K] (p : ℕ) (M : Type*) [AddCommGroup M]
    [Module K M] : TruncAlg K p M →ₐ[K] ⨁ i : ℕ, TruncSym K p M i :=
  TruncAlg.lift (gradedι K p M) (gradedι_pow_p K p M)

lemma gradedLift_eq (K : Type*) [Field K] (p : ℕ) (M : Type*) [AddCommGroup M] [Module K M]
    (i : ℕ) (x : TruncSym K p M i) :
    gradedLift K p M x.1 = DirectSum.of (fun j : ℕ ↦ TruncSym K p M j) i x := by
  obtain ⟨x, hx⟩ := x
  dsimp only [Subtype.coe_mk]
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, DirectSum.algebraMap_apply]
    rfl
  | add _ _ _ _ _ ihx ihy =>
    rw [map_add, ihx, ihy, ← map_add]
    rfl
  | mem_mul _ hm _ _ _ ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, ih, gradedLift, TruncAlg.lift_ι]
    change DirectSum.of (fun j : ℕ ↦ TruncSym K p M j) 1 ⟨TruncAlg.ι K p M v, ι_mem v⟩ *
      DirectSum.of (fun j : ℕ ↦ TruncSym K p M j) _ _ = _
    rw [DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

/-- Internal `ℕ`-grading of `TruncAlg K p M` by `TruncSym K p M`. -/
noncomputable instance gradedAlgebra (K : Type*) [Field K] (p : ℕ) (M : Type*) [AddCommGroup M]
    [Module K M] : GradedAlgebra (TruncSym K p M) :=
  GradedAlgebra.ofAlgHom (TruncSym K p M) (gradedLift K p M)
    (TruncAlg.algHom_ext fun v ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, gradedLift, TruncAlg.lift_ι]
      change DirectSum.coeAlgHom (TruncSym K p M)
        (DirectSum.of (fun i : ℕ ↦ TruncSym K p M i) 1 ⟨TruncAlg.ι K p M v, ι_mem v⟩) = _
      rw [DirectSum.coeAlgHom_of])
    (gradedLift_eq K p M)

lemma map_mem (f : M →ₗ[K] N) {a : ℕ} {x : TruncAlg K p M} (hx : x ∈ TruncSym K p M a) :
    TruncAlg.map (p := p) f x ∈ TruncSym K p N a := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem (TruncSym K p N 0) r one_mem
  | add _ _ _ _ _ ihx ihy =>
    rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | mem_mul _ hm _ _ _ ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, TruncAlg.map_ι, Nat.succ_eq_add_one, add_comm]
    exact mul_mem (ι_mem (f v)) ih

end TruncSym

/-- Functorial degree-`a` linear map `T^a(f) : TruncSym K p M a →ₗ[K] TruncSym K p N a`. -/
noncomputable def truncSymHom (p a : ℕ) {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) :
    TruncSym K p M a →ₗ[K] TruncSym K p N a where
  toFun x := ⟨TruncAlg.map (p := p) f x.1, TruncSym.map_mem f x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Functorial degree-`a` endomorphism `T^a(f) : Module.End K (TruncSym K p M a)`. -/
noncomputable abbrev truncSymMap (p a : ℕ) {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) : Module.End K (TruncSym K p M a) :=
  truncSymHom p a f

@[simp]
lemma truncSymHom_coe {p a : ℕ} {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (x : TruncSym K p M a) :
    (truncSymHom p a f x : TruncAlg K p N) = TruncAlg.map (p := p) f x.1 := rfl

@[simp]
lemma truncSymMap_coe {p a : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (x : TruncSym K p M a) :
    (truncSymMap p a f x : TruncAlg K p M) = TruncAlg.map (p := p) f x.1 := rfl

@[simp]
lemma truncSymHom_id {p a : ℕ} {M : Type*} [AddCommGroup M] [Module K M] :
    truncSymHom p a (LinearMap.id : M →ₗ[K] M) = LinearMap.id := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  simp [truncSymHom]

lemma truncSymMap_one {p a : ℕ} {M : Type*} [AddCommGroup M] [Module K M] :
    truncSymMap p a (1 : Module.End K M) = 1 := truncSymHom_id

lemma truncSymHom_comp {p a : ℕ} {M N Q : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q]
    (g : N →ₗ[K] Q) (f : M →ₗ[K] N) :
    truncSymHom p a (g.comp f) = (truncSymHom p a g).comp (truncSymHom p a f) := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  exact AlgHom.congr_fun (TruncAlg.map_comp g f) x.1

lemma truncSymMap_mul {p a : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (f g : Module.End K M) :
    truncSymMap p a (f * g) = truncSymMap p a f * truncSymMap p a g :=
  truncSymHom_comp f g

lemma truncSymMap_pow {p a : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) : ∀ k : ℕ, truncSymMap p a f ^ k = truncSymMap p a (f ^ k) := by
  intro k
  induction k with
  | zero => rw [pow_zero, pow_zero, truncSymMap_one]
  | succ k ih => rw [pow_succ', pow_succ', ih, ← truncSymMap_mul]

lemma truncSymMap_one_add_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] {D : Module.End K M} (hD : D ^ p = 0) (a : ℕ) :
    (truncSymMap p a (1 + D) - 1) ^ p = 0 := by
  have h1 : (1 + D) ^ p = 1 := by
    have h := sub_one_pow_prime_pow p (1 + D) 1
    rw [pow_one, add_sub_cancel_left, hD] at h
    exact sub_eq_zero.mp h.symm
  have h2 := sub_one_pow_prime_pow p (truncSymMap p a (1 + D)) 1
  rw [pow_one, truncSymMap_pow, h1, truncSymMap_one, sub_self] at h2
  exact h2

lemma isUnipotent_truncSymMap (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] {u : Module.End K M} (hu : IsUnipotent u) (a : ℕ) :
    IsUnipotent (truncSymMap p a u) := by
  rcases hu with ⟨k, hk⟩
  have hp : p.Prime := Fact.out
  obtain ⟨e, he⟩ : ∃ e : ℕ, k ≤ p ^ e := ⟨k, le_of_lt (Nat.lt_pow_self hp.one_lt)⟩
  have hu_pe : (u - 1) ^ (p ^ e) = 0 := by
    rw [show p ^ e = k + (p ^ e - k) by omega, pow_add, hk, zero_mul]
  have hu1 : u ^ (p ^ e) = 1 := by
    have h := sub_one_pow_prime_pow p u e
    rw [hu_pe] at h
    exact sub_eq_zero.mp h.symm
  refine ⟨p ^ e, ?_⟩
  rw [sub_one_pow_prime_pow p (truncSymMap p a u) e, truncSymMap_pow, hu1, truncSymMap_one,
    sub_self]

lemma commute_truncSymMap_diff {p : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    {D x : Module.End K M} (hDx : Commute D x) (a : ℕ) :
    Commute (truncSymMap p a (1 + D) - 1) (truncSymMap p a x) := by
  have h1 : Commute (1 + D) x := Commute.add_left (Commute.one_left x) hDx
  have h2 : Commute (truncSymMap p a (1 + D)) (truncSymMap p a x) := by
    rw [Commute, SemiconjBy, ← truncSymMap_mul, ← truncSymMap_mul, h1.eq]
  exact Commute.sub_left h2 (Commute.one_left _)

/-- Functorial linear equivalence on `TruncSym K p M a` induced by `e : M ≃ₗ[K] N`. -/
noncomputable def truncSymMapLinearEquiv (p a : ℕ) {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) :
    TruncSym K p M a ≃ₗ[K] TruncSym K p N a :=
  LinearEquiv.ofLinearMap (truncSymHom p a e.toLinearMap) (truncSymHom p a e.symm.toLinearMap)
    (by
      rw [← truncSymHom_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
      exact truncSymHom_id)
    (by
      rw [← truncSymHom_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
      exact truncSymHom_id)

@[simp]
lemma truncSymMapLinearEquiv_coe {p a : ℕ} {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (x : TruncSym K p M a) :
    (truncSymMapLinearEquiv p a e x : TruncAlg K p N) = TruncAlg.map (p := p) e.toLinearMap x.1 :=
  rfl

/-- Degree-`a` projection `TruncAlg K p M →ₗ[K] TruncSym K p M a`, left inverse to `subtype`. -/
noncomputable def truncDegProj (p a : ℕ) {M : Type*} [AddCommGroup M] [Module K M] :
    TruncAlg K p M →ₗ[K] TruncSym K p M a :=
  (DirectSum.component K ℕ (fun i ↦ TruncSym K p M i) a).comp
    (DirectSum.decomposeLinearEquiv (TruncSym K p M)).toLinearMap

@[simp]
lemma truncDegProj_subtype {p a : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (x : TruncSym K p M a) : truncDegProj p a x.1 = x := by
  change (DirectSum.decompose (TruncSym K p M) x.1) a = x
  rw [DirectSum.decompose_coe, DirectSum.of_eq_same]

lemma truncDegProj_map {p a : ℕ} {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (z : TruncAlg K p M) :
    truncDegProj p a (TruncAlg.map (p := p) f z) = truncSymHom p a f (truncDegProj p a z) := by
  induction z using DirectSum.Decomposition.inductionOn (TruncSym K p M) with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous j xj =>
    have h1 : truncDegProj p a xj.1 = if h : j = a then h ▸ xj else 0 := by
      change (DirectSum.decompose (TruncSym K p M) xj.1) a = _
      rw [DirectSum.decompose_coe]
      by_cases h : j = a
      · subst h; simp
      · simp only [h, ↓reduceDIte]
        exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
    have h2 : truncDegProj p a (TruncAlg.map (p := p) f xj.1) =
        if h : j = a then h ▸ truncSymHom p j f xj else 0 := by
      change (DirectSum.decompose (TruncSym K p N) (truncSymHom p j f xj).1) a = _
      rw [DirectSum.decompose_coe]
      by_cases h : j = a
      · subst h; simp
      · simp only [h, ↓reduceDIte]
        exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
    change truncDegProj p a (TruncAlg.map (p := p) f xj.1) =
      truncSymHom p a f (truncDegProj p a xj.1)
    rw [h1, h2]
    by_cases h : j = a
    · subst h; simp
    · simp [h]

/-- Degree-`a` multiplication pairing `T^a(M) →ₗ[K] T^b(M) →ₗ[K] T^{a + b}(M)`. -/
noncomputable def truncSymMul (p a b : ℕ) {M : Type*} [AddCommGroup M] [Module K M] :
    TruncSym K p M a →ₗ[K] TruncSym K p M b →ₗ[K] TruncSym K p M (a + b) :=
  LinearMap.mk₂ K (fun x y ↦ ⟨x.1 * y.1, TruncSym.mul_mem x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

@[simp]
lemma truncSymMul_coe {p a b : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    (x : TruncSym K p M a) (y : TruncSym K p M b) :
    (truncSymMul p a b x y : TruncAlg K p M) = x.1 * y.1 := rfl

lemma truncSymMul_map {p a b : ℕ} {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)
    (x : TruncSym K p M a) (y : TruncSym K p M b) :
    truncSymHom p (a + b) f (truncSymMul p a b x y) =
      truncSymMul p a b (truncSymHom p a f x) (truncSymHom p b f y) :=
  Subtype.ext (map_mul _ _ _)

/-- Equality cast `TruncSym K p M a ≃ₗ[K] TruncSym K p M b` for `a = b`. -/
noncomputable def truncSymCast {p a b : ℕ} {M : Type*} [AddCommGroup M] [Module K M] (h : a = b) :
    TruncSym K p M a ≃ₗ[K] TruncSym K p M b :=
  LinearEquiv.ofEq _ _ (congrArg (TruncSym K p M) h)

@[simp]
lemma truncSymCast_coe {p a b : ℕ} {M : Type*} [AddCommGroup M] [Module K M] (h : a = b)
    (x : TruncSym K p M a) : (truncSymCast h x : TruncAlg K p M) = x.1 := by
  subst h; rfl

end TruncSymDef

/-! ### 4. Coordinate Basis, `FiniteDimensional`, and Graded Exponential Equivalence -/

section TruncBasis

variable {K : Type*} [Field K]

/-- Exponent tuples for truncated monomials of total degree `a` on index type `κ`. -/
abbrev MonIdxTrunc (κ : Type*) [Fintype κ] (p a : ℕ) : Type _ :=
  {α : κ → Fin p // ∑ i : κ, (α i).1 = a}

/-- Explicit coordinate basis equivalence `TruncAlg K p M ≃ₗ[K] ((κ → Fin p) → K)` from any finite
basis `b : Module.Basis κ K M` in prime characteristic `p`. -/
noncomputable def truncAlgCoordEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M]
    (b : Module.Basis κ K M) :
    TruncAlg K p M ≃ₗ[K] ((κ → Fin p) → K) :=
  let ePoly : SymmetricAlgebra K M ≃ₐ[K] MvPolynomial κ K :=
    SymmetricAlgebra.equivMvPolynomial b
  let red : MvPolynomial κ K →ₗ[K] ((κ → Fin p) → K) :=
    { toFun := fun f α ↦ f.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1)
      map_add' := fun f g ↦ funext fun α ↦ by
        change (f + g).coeff _ = f.coeff _ + g.coeff _
        rw [show (f + g).coeff = f.coeff + g.coeff from AddMonoidAlgebra.coeff_add f g]
        rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ MvPolynomial.coeff_smul _ _ _ }
  let kerRed : Ideal (MvPolynomial κ K) :=
    { carrier := {f | ∀ α : κ → Fin p, f.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) = 0}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {f g} hf hg α ↦ by
        change (f + g).coeff _ = 0
        rw [show (f + g).coeff = f.coeff + g.coeff from AddMonoidAlgebra.coeff_add f g]
        change f.coeff _ + g.coeff _ = 0
        rw [hf α, hg α, add_zero]
      smul_mem' := fun g {f} hf α ↦ by
        change (g * f).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) = 0
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum : ab.1 + ab.2 = Finsupp.equivFunOnFinite.symm (fun i ↦ (α i).1) :=
          Finset.mem_antidiagonal.mp hab
        have hlt : ∀ i : κ, ab.2 i < p := fun i ↦ by
          have h1 : ab.1 i + ab.2 i = (α i).1 := by
            have := congrArg (fun u : κ →₀ ℕ ↦ u i) hsum
            simpa using this
          have := (α i).2
          omega
        let β : κ → Fin p := fun i ↦ ⟨ab.2 i, hlt i⟩
        have hβ : ab.2 = Finsupp.equivFunOnFinite.symm (fun i ↦ (β i).1) := by
          ext i; rfl
        rw [hβ, hf β, mul_zero] }
  have hker : (truncAlgIdeal K p M).restrictScalars K ≤
      LinearMap.ker (red.comp ePoly.toLinearMap) := by
    have hle : truncAlgIdeal K p M ≤ Ideal.comap ePoly.toRingHom kerRed := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨v, rfl⟩ α
      change (ePoly (SymmetricAlgebra.ι K M v ^ p)).coeff
          (Finsupp.equivFunOnFinite.symm fun j ↦ (α j).1) = 0
      rw [map_pow]
      have hv : ePoly (SymmetricAlgebra.ι K M v) =
          ∑ i : κ, MvPolynomial.C (b.repr v i) * MvPolynomial.X i := by
        conv_lhs => rw [← b.sum_repr v]
        simp only [ePoly, map_sum, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply,
          MvPolynomial.smul_eq_C_mul]
      rw [hv, sum_pow_prime_of_charP (K := K) p, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mul_pow, ← map_pow, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
      have hne : Finsupp.single i p ≠ Finsupp.equivFunOnFinite.symm (fun j ↦ (α j).1) := fun h ↦ by
        have h1 : p = (α i).1 := by
          have := congrArg (fun g : κ →₀ ℕ ↦ g i) h
          simpa using this
        exact absurd h1 (Nat.ne_of_gt (α i).2)
      simp [hne]
    intro a ha
    rw [LinearMap.mem_ker]
    funext α
    exact hle ha α
  let toQ : (SymmetricAlgebra K M ⧸ truncAlgIdeal K p M) →ₗ[K] ((κ → Fin p) → K) :=
    Submodule.liftQ ((truncAlgIdeal K p M).restrictScalars K) (red.comp ePoly.toLinearMap) hker
  let toF : TruncAlg K p M →ₗ[K] ((κ → Fin p) → K) :=
    { toFun := fun z ↦ toQ z.val
      map_add' := fun x y ↦ map_add toQ x.val y.val
      map_smul' := fun r x ↦ map_smul toQ r x.val }
  let invF : ((κ → Fin p) → K) →ₗ[K] TruncAlg K p M :=
    (Pi.basisFun K (κ → Fin p)).constr K fun α ↦ ∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1
  have hto_mon : ∀ α : κ → Fin p,
      toF (∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1) = Pi.single α 1 := fun α ↦ by
    have hprod : (∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1) =
        TruncAlg.mkₐ K p M (∏ i : κ, SymmetricAlgebra.ι K M (b i) ^ (α i).1) := by
      simp [TruncAlg.ι, map_prod, map_pow]
    rw [hprod]
    funext β
    change (ePoly (∏ i : κ, SymmetricAlgebra.ι K M (b i) ^ (α i).1)).coeff
        (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) =
      Pi.single (M := fun _ ↦ K) α (1 : K) β
    rw [map_prod]
    have hX : (∏ i : κ, ePoly (SymmetricAlgebra.ι K M (b i) ^ (α i).1)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (1 : K) := by
      simp only [map_pow, ePoly, SymmetricAlgebra.equivMvPolynomial_ι_apply]
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
      rfl
    rw [hX, MvPolynomial.coeff_monomial, Pi.single_apply]
    have hiff : (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) =
        (Finsupp.equivFunOnFinite.symm fun i ↦ (β i).1) ↔ β = α := by
      constructor <;> intro h
      · funext i; apply Fin.ext
        simpa using (congrArg (fun g : κ →₀ ℕ ↦ g i) h).symm
      · subst h; rfl
    simp [hiff]
  LinearEquiv.ofLinearMap toF invF
    (by
      apply (Pi.basisFun K (κ → Fin p)).ext; intro α
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invF, Module.Basis.constr_basis]
      rw [hto_mon α, Pi.basisFun_apply])
    (by
      have hp : p.Prime := Fact.out
      apply LinearMap.ext; intro z
      rcases TruncAlg.mkₐ_surjective K p M z with ⟨y, rfl⟩
      have hy : ePoly.symm (ePoly y) = y := ePoly.symm_apply_apply y
      rw [← hy]
      set g := ePoly y
      conv_lhs => rw [g.as_sum, map_sum, map_sum, map_sum]
      conv_rhs => rw [g.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_eq : TruncAlg.mkₐ K p M (ePoly.symm (MvPolynomial.monomial m (g.coeff m))) =
          g.coeff m • ∏ i : κ, TruncAlg.ι K p M (b i) ^ m i := by
        rw [MvPolynomial.monomial_eq, map_mul, map_mul,
          show ePoly.symm (MvPolynomial.C (g.coeff m)) = algebraMap K _ (g.coeff m) from
            AlgEquiv.commutes ePoly.symm (g.coeff m),
          AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
        simp [ePoly, TruncAlg.ι, map_prod]
      simp only [LinearMap.comp_apply, hm_eq, map_smul]
      congr 1
      by_cases hlt : ∀ i : κ, m i < p
      · let α : κ → Fin p := fun i ↦ ⟨m i, hlt i⟩
        have hmon : (∏ i : κ, TruncAlg.ι K p M (b i) ^ m i) =
            ∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1 := rfl
        rw [hmon, hto_mon α, ← Pi.basisFun_apply]
        simp [invF]
      · push Not at hlt
        obtain ⟨i₀, hi₀⟩ := hlt
        have hzero : (∏ i : κ, TruncAlg.ι K p M (b i) ^ m i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [show m i₀ = p + (m i₀ - p) by omega, pow_add, TruncAlg.ι_pow_p, zero_mul]
        rw [hzero, map_zero, map_zero])

@[simp]
lemma truncAlgCoordEquiv_prod_ι (p : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M]
    (b : Module.Basis κ K M) (α : κ → Fin p) :
    truncAlgCoordEquiv p b (∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1) = Pi.single α 1 := by
  have hsymm : (truncAlgCoordEquiv p b).symm (Pi.single α 1) =
      ∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1 := by
    rw [← Pi.basisFun_apply]
    change ((Pi.basisFun K (κ → Fin p)).constr K
        (fun β ↦ ∏ i : κ, TruncAlg.ι K p M (b i) ^ (β i).1))
      (Pi.basisFun K (κ → Fin p) α) = _
    rw [Module.Basis.constr_basis]
  rw [← hsymm, LinearEquiv.apply_symm_apply]

@[simp]
lemma truncAlgCoordEquiv_symm_single (p : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M]
    (b : Module.Basis κ K M) (α : κ → Fin p) :
    (truncAlgCoordEquiv p b).symm (Pi.single α 1) =
      ∏ i : κ, TruncAlg.ι K p M (b i) ^ (α i).1 :=
  (truncAlgCoordEquiv p b).injective (by simp)

/-- Explicit coordinate basis equivalence on degree `a`:
`TruncSym K p M a ≃ₗ[K] (MonIdxTrunc κ p a → K)`. -/
noncomputable def truncSymCoordEquiv (p a : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M]
    (b : Module.Basis κ K M) :
    TruncSym K p M a ≃ₗ[K] (MonIdxTrunc κ p a → K) :=
  let toF : TruncSym K p M a →ₗ[K] (MonIdxTrunc κ p a → K) :=
    { toFun := fun x α ↦ truncAlgCoordEquiv p b x.1 α.1
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  let monMem (α : MonIdxTrunc κ p a) :
      (∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1) ∈ TruncSym K p M a := by
    have h := TruncSym.prod_mem (p := p) Finset.univ
      (fun i : κ ↦ TruncAlg.ι K p M (b i) ^ (α.1 i).1) (fun i : κ ↦ (α.1 i).1)
      (fun i _ ↦ by simpa only [mul_one] using TruncSym.pow_mem (TruncSym.ι_mem (b i)) (α.1 i).1)
    rwa [α.2] at h
  let invF : (MonIdxTrunc κ p a → K) →ₗ[K] TruncSym K p M a :=
    (Pi.basisFun K (MonIdxTrunc κ p a)).constr K fun α ↦
      ⟨∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1, monMem α⟩
  LinearEquiv.ofLinearMap toF invF
    (by
      apply (Pi.basisFun K (MonIdxTrunc κ p a)).ext; intro α
      funext β
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      dsimp only [invF]
      rw [Module.Basis.constr_basis]
      dsimp only [toF, LinearMap.coe_mk, AddHom.coe_mk]
      rw [truncAlgCoordEquiv_prod_ι, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
      by_cases h : β = α
      · subst h; simp
      · have hne : β.1 ≠ α.1 := fun h1 ↦ h (Subtype.ext h1)
        simp [h, hne])
    (by
      apply LinearMap.ext; intro x; apply Subtype.ext
      have hsupp : ∀ γ : κ → Fin p, ∑ i : κ, (γ i).1 ≠ a → truncAlgCoordEquiv p b x.1 γ = 0 := by
        intro γ hne
        have hdecomp : x.1 = ∑ β : κ → Fin p,
            truncAlgCoordEquiv p b x.1 β • ∏ i : κ, TruncAlg.ι K p M (b i) ^ (β i).1 := by
          apply (truncAlgCoordEquiv p b).injective
          rw [map_sum]
          funext δ
          simp only [map_smul, truncAlgCoordEquiv_prod_ι, Finset.sum_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        have hproj := congrArg (truncDegProj p (∑ i : κ, (γ i).1)) hdecomp
        have hlhs : (truncDegProj p (∑ i : κ, (γ i).1) x.1 : TruncAlg K p M) = 0 := by
          change ((DirectSum.decompose (TruncSym K p M) x.1) (∑ i : κ, (γ i).1) :
              TruncAlg K p M) = 0
          rw [DirectSum.decompose_coe, DirectSum.of_eq_of_ne _ _ _ hne]
          rfl
        have hterm : ∀ β : κ → Fin p,
            (truncDegProj p (∑ i : κ, (γ i).1)
              (∏ i : κ, TruncAlg.ι K p M (b i) ^ (β i).1) : TruncAlg K p M) =
            if ∑ i : κ, (β i).1 = ∑ i : κ, (γ i).1 then
              ∏ i : κ, TruncAlg.ι K p M (b i) ^ (β i).1 else 0 := fun β ↦ by
          have hmem : (∏ i : κ, TruncAlg.ι K p M (b i) ^ (β i).1) ∈
              TruncSym K p M (∑ i : κ, (β i).1) :=
            TruncSym.prod_mem Finset.univ _ (fun i ↦ (β i).1)
              (fun i _ ↦ by
                simpa only [mul_one] using TruncSym.pow_mem (TruncSym.ι_mem (b i)) (β i).1)
          change ((DirectSum.decompose (TruncSym K p M)
              (⟨_, hmem⟩ : TruncSym K p M (∑ i : κ, (β i).1)).1) (∑ i : κ, (γ i).1) :
              TruncAlg K p M) = _
          rw [DirectSum.decompose_coe]
          by_cases h : ∑ i : κ, (β i).1 = ∑ i : κ, (γ i).1
          · simp only [h, ↓reduceIte]
            have hEq : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (u : TruncSym K p M d₁),
                ((DirectSum.of (fun i ↦ TruncSym K p M i) d₁ u) d₂ : TruncAlg K p M) = u.1 := by
              rintro d₁ _ rfl u; simp
            exact hEq h ⟨_, hmem⟩
          · simp only [h, ↓reduceIte]
            rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; rfl
        have hval := congrArg (fun u : TruncSym K p M _ ↦ truncAlgCoordEquiv p b u.1 γ) hproj
        rw [hlhs, map_zero, Pi.zero_apply, map_sum, AddSubmonoidClass.coe_finsetSum, map_sum,
          Finset.sum_apply] at hval
        have hval' : (0 : K) = truncAlgCoordEquiv p b x.1 γ := by
          rw [hval, Finset.sum_eq_single γ]
          · simp [hterm γ]
          · intro β _ hβγ
            rw [map_smul, SetLike.val_smul, hterm β]
            split_ifs with hsum
            · rw [map_smul, Pi.smul_apply, truncAlgCoordEquiv_prod_ι,
                Pi.single_eq_of_ne (Ne.symm hβγ), smul_zero]
            · simp
          · intro h; exact absurd (Finset.mem_univ γ) h
        exact hval'.symm
      apply (truncAlgCoordEquiv p b).injective
      funext γ
      have hinv_exp : (invF (toF x) : TruncAlg K p M) =
          ∑ α : MonIdxTrunc κ p a,
            truncAlgCoordEquiv p b x.1 α.1 • ∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1 := by
        have hto : toF x = ∑ α : MonIdxTrunc κ p a,
            toF x α • Pi.basisFun K (MonIdxTrunc κ p a) α := by
          funext β; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hto, map_sum]
        simp only [map_smul, invF, Module.Basis.constr_basis, AddSubmonoidClass.coe_finsetSum,
          SetLike.val_smul, toF, LinearMap.coe_mk, AddHom.coe_mk]
      change truncAlgCoordEquiv p b (invF (toF x) : TruncAlg K p M) γ =
        truncAlgCoordEquiv p b x.1 γ
      rw [hinv_exp, map_sum, Finset.sum_apply]
      by_cases hsum : ∑ i : κ, (γ i).1 = a
      · let γ' : MonIdxTrunc κ p a := ⟨γ, hsum⟩
        rw [Finset.sum_eq_single γ']
        · simp [γ']
        · intro α _ hne
          have hne' : γ ≠ α.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [Pi.single_eq_of_ne hne']
        · intro h; exact absurd (Finset.mem_univ γ') h
      · rw [hsupp γ hsum]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        have hne : γ ≠ α.1 := fun h ↦ hsum (by rw [h]; exact α.2)
        simp [Pi.single_eq_of_ne hne])

@[simp]
lemma truncSymCoordEquiv_symm_single (p a : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M]
    (b : Module.Basis κ K M) (α : MonIdxTrunc κ p a) :
    ((truncSymCoordEquiv p a b).symm (Pi.single α 1) : TruncAlg K p M) =
      ∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1 := by
  have h1 : (truncSymCoordEquiv p a b).symm (Pi.basisFun K (MonIdxTrunc κ p a) α) =
      ⟨∏ i : κ, TruncAlg.ι K p M (b i) ^ (α.1 i).1, by
        have h := TruncSym.prod_mem (p := p) Finset.univ
          (fun i : κ ↦ TruncAlg.ι K p M (b i) ^ (α.1 i).1) (fun i : κ ↦ (α.1 i).1)
          (fun i _ ↦ by
            simpa only [mul_one] using TruncSym.pow_mem (TruncSym.ι_mem (b i)) (α.1 i).1)
        rwa [α.2] at h⟩ := by
    change ((Pi.basisFun K (MonIdxTrunc κ p a)).constr K fun β ↦
        (⟨∏ i : κ, TruncAlg.ι K p M (b i) ^ (β.1 i).1, _⟩ : TruncSym K p M a))
      (Pi.basisFun K (MonIdxTrunc κ p a) α) = _
    rw [Module.Basis.constr_basis]
  rw [← Pi.basisFun_apply]
  exact congrArg Subtype.val h1

instance finiteDimensional_truncAlg (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] :
    FiniteDimensional K (TruncAlg K p M) :=
  (truncAlgCoordEquiv p (Module.finBasis K M)).symm.finiteDimensional

instance finiteDimensional_truncSym (p a : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] :
    FiniteDimensional K (TruncSym K p M a) :=
  (truncSymCoordEquiv p a (Module.finBasis K M)).symm.finiteDimensional

lemma finrank_truncSym_eq (p a : ℕ) [Fact p.Prime] [CharP K p]
    {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module K M]
    (b : Module.Basis κ K M) :
    finrank K (TruncSym K p M a) = Fintype.card (MonIdxTrunc κ p a) := by
  rw [(truncSymCoordEquiv p a b).finrank_eq, Module.finrank_fintype_fun_eq_card]

lemma subsingleton_truncSym_of_gt (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {a : ℕ} (ha : (p - 1) * finrank K M < a) :
    Subsingleton (TruncSym K p M a) := by
  have hp : p.Prime := Fact.out
  have h0 : finrank K (TruncSym K p M a) = 0 := by
    rw [finrank_truncSym_eq p a (Module.finBasis K M)]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun α ↦ ?_⟩
    have hle : ∑ i : Fin (finrank K M), (α.1 i).1 ≤ ∑ _i : Fin (finrank K M), (p - 1) :=
      Finset.sum_le_sum fun i _ ↦ by have := (α.1 i).2; omega
    rw [α.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hle
    omega
  exact Module.finrank_zero_iff.mp h0

/-- Degree-`0` equivalence `K ≃ₗ[K] TruncSym K p M 0`. -/
noncomputable def truncSymZeroEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M] :
    TruncSym K p M 0 ≃ₗ[K] K :=
  let b := Module.finBasis K M
  let α0 : MonIdxTrunc (Fin (finrank K M)) p 0 :=
    ⟨fun _ ↦ ⟨0, (Fact.out : p.Prime).pos⟩, by simp⟩
  have huniq : ∀ α : MonIdxTrunc (Fin (finrank K M)) p 0, α = α0 := fun α ↦ by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Finset.sum_eq_zero_iff.mp α.2 i (Finset.mem_univ i)
  have hcard : Fintype.card (MonIdxTrunc (Fin (finrank K M)) p 0) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨α0, huniq⟩
  have hdim : finrank K K = finrank K (TruncSym K p M 0) := by
    rw [Module.finrank_self, finrank_truncSym_eq p 0 b, hcard]
  let invF : K →ₗ[K] TruncSym K p M 0 :=
    LinearMap.toSpanSingleton K (TruncSym K p M 0) ⟨1, TruncSym.one_mem⟩
  have hinj : Function.Injective invF := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 : truncAlgCoordEquiv p b (1 : TruncAlg K p M) α0.1 = 1 := by
      have hprod : (1 : TruncAlg K p M) =
          ∏ i : Fin (finrank K M), TruncAlg.ι K p M (b i) ^ (α0.1 i).1 := by
        simp [α0]
      rw [hprod, truncAlgCoordEquiv_prod_ι, Pi.single_eq_same]
    have hval := congrArg (fun u : TruncSym K p M 0 ↦ truncAlgCoordEquiv p b u.1 α0.1) hc
    simp only [invF, LinearMap.toSpanSingleton_apply, SetLike.val_smul, map_smul, Pi.smul_apply,
      h1, smul_eq_mul, mul_one, ZeroMemClass.coe_zero, map_zero, Pi.zero_apply] at hval
    exact hval
  (LinearEquiv.ofBijective invF
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩).symm

lemma truncSymZeroEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (f : M →ₗ[K] N) (x : TruncSym K p M 0) :
    truncSymZeroEquiv p N (truncSymHom p 0 f x) = truncSymZeroEquiv p M x := by
  have hsymmM : ∀ c : K,
      (truncSymZeroEquiv p M).symm c = c • (⟨1, TruncSym.one_mem⟩ : TruncSym K p M 0) :=
    fun _ ↦ rfl
  have hsymmN : ∀ c : K,
      (truncSymZeroEquiv p N).symm c = c • (⟨1, TruncSym.one_mem⟩ : TruncSym K p N 0) :=
    fun _ ↦ rfl
  set c := truncSymZeroEquiv p M x
  have hx : x = c • ⟨1, TruncSym.one_mem⟩ := by
    rw [← hsymmM c]; exact (LinearEquiv.symm_apply_apply (truncSymZeroEquiv p M) x).symm
  rw [hx, map_smul]
  have hmap1 : truncSymHom p 0 f ⟨1, TruncSym.one_mem⟩ = ⟨1, TruncSym.one_mem⟩ :=
    Subtype.ext (map_one _)
  rw [hmap1, ← hsymmN c, LinearEquiv.apply_symm_apply]

/-- Degree-`1` equivalence `M ≃ₗ[K] TruncSym K p M 1` intertwining `f` and `truncSymHom p 1 f`. -/
noncomputable def truncSymOneEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    (M : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M] :
    M ≃ₗ[K] TruncSym K p M 1 :=
  let toF : M →ₗ[K] TruncSym K p M 1 := (TruncAlg.ι K p M).codRestrict _ TruncSym.ι_mem
  have hp : p.Prime := Fact.out
  let b := Module.finBasis K M
  let idxOf (i : Fin (finrank K M)) : MonIdxTrunc (Fin (finrank K M)) p 1 :=
    ⟨fun j ↦ if j = i then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩, by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h⟩
  have hidx_inj : Function.Injective idxOf := fun i j h ↦ by
    by_contra hne
    have h1 := congrArg (fun α : MonIdxTrunc _ p 1 ↦ (α.1 i).1) h
    simp [idxOf, hne] at h1
  have hidx_surj : Function.Surjective idxOf := fun β ↦ by
    have hex : ∃ i, (β.1 i).1 = 1 := by
      by_contra hall; push Not at hall
      have h0 : ∀ i, (β.1 i).1 = 0 := fun i ↦ by
        have hle : (β.1 i).1 ≤ 1 :=
          le_trans
            (Finset.single_le_sum (f := fun j ↦ (β.1 j).1) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i))
            (le_of_eq β.2)
        have hne := hall i
        omega
      have hs := β.2
      simp [h0] at hs
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, Subtype.ext <| funext fun j ↦ Fin.ext ?_⟩
    by_cases hji : j = i
    · subst hji; simp [idxOf, hi]
    · simp only [idxOf, hji, ↓reduceIte]
      have hsum : (β.1 i).1 + (β.1 j).1 ≤ 1 := by
        have hsub : ({i, j} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset (f := fun t ↦ (β.1 t).1) hsub
        rw [Finset.sum_pair (Ne.symm hji), β.2] at hle
        exact hle
      omega
  have hdim : finrank K M = finrank K (TruncSym K p M 1) := by
    rw [finrank_truncSym_eq p 1 b,
      ← Fintype.card_congr (Equiv.ofBijective idxOf ⟨hidx_inj, hidx_surj⟩), Fintype.card_fin]
  have hto_b : ∀ i, truncSymCoordEquiv p 1 b (toF (b i)) = Pi.single (idxOf i) 1 := fun i ↦ by
    apply (truncSymCoordEquiv p 1 b).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [truncSymCoordEquiv_symm_single]
    change TruncAlg.ι K p M (b i) =
      ∏ j : Fin (finrank K M), TruncAlg.ι K p M (b j) ^ ((idxOf i).1 j).1
    rw [Finset.prod_eq_single i]
    · simp [idxOf]
    · intro j _ hj; simp [idxOf, hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hinj : Function.Injective toF := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [← b.sum_repr v]
    have hv' := congrArg (truncSymCoordEquiv p 1 b) hv
    rw [← b.sum_repr v, map_sum, map_sum, map_zero] at hv'
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrFun hv' (idxOf i)
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hto_b, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simp only [↓reduceIte] at hi
      rw [hi, zero_smul]
    · intro j _ hji
      have hne : idxOf i ≠ idxOf j := fun h ↦ hji (hidx_inj h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  LinearEquiv.ofBijective toF
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

@[simp]
lemma truncSymOneEquiv_coe (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (v : M) :
    (truncSymOneEquiv (K := K) p M v : TruncAlg K p M) = TruncAlg.ι K p M v := rfl

lemma truncSymOneEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (f : M →ₗ[K] N) (v : M) :
    truncSymHom p 1 f (truncSymOneEquiv p M v) = truncSymOneEquiv p N (f v) := by
  apply Subtype.ext
  rw [truncSymHom_coe, truncSymOneEquiv_coe, truncSymOneEquiv_coe, TruncAlg.map_ι]

/-- Graded exponential isomorphism:
`(∀ i : Fin (n + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) ≃ₗ[K]
TruncSym K p (M × N) n`. -/
noncomputable def truncSymProdEquiv (p : ℕ) [Fact p.Prime] [CharP K p]
    (M N : Type*) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (n : ℕ) :
    (∀ i : Fin (n + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) ≃ₗ[K]
      TruncSym K p (M × N) n :=
  let piece (i : Fin (n + 1)) :
      (TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) →ₗ[K] TruncSym K p (M × N) n :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun x y ↦ ⟨TruncAlg.map (p := p) (LinearMap.inl K M N) x.1 *
          TruncAlg.map (p := p) (LinearMap.inr K M N) y.1, by
        have hm := TruncSym.mul_mem (TruncSym.map_mem (LinearMap.inl K M N) x.2)
          (TruncSym.map_mem (LinearMap.inr K M N) y.2)
        rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)] at hm⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp [add_mul]))
      (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp [mul_add]))
      (fun _ _ _ ↦ Subtype.ext (by simp)))
  let toF : (∀ i : Fin (n + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) →ₗ[K]
      TruncSym K p (M × N) n :=
    ∑ i : Fin (n + 1), (piece i).comp (LinearMap.proj i)
  have hbij : Function.Bijective toF := by
    let bM := Module.finBasis K M
    let bN := Module.finBasis K N
    let bMN : Module.Basis (Fin (finrank K M) ⊕ Fin (finrank K N)) K (M × N) := bM.prod bN
    let eSrc : (∀ i : Fin (n + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) ≃ₗ[K]
        (∀ i : Fin (n + 1),
          (MonIdxTrunc (Fin (finrank K M)) p i.1 ×
            MonIdxTrunc (Fin (finrank K N)) p (n - i.1)) → K) :=
      LinearEquiv.piCongrRight fun i ↦
        (TensorProduct.congr (truncSymCoordEquiv p i.1 bM)
            (truncSymCoordEquiv p (n - i.1) bN)).trans
          (prodFunEquivTensor K _ _).symm
    let eSig : (∀ i : Fin (n + 1),
          (MonIdxTrunc (Fin (finrank K M)) p i.1 ×
            MonIdxTrunc (Fin (finrank K N)) p (n - i.1)) → K) ≃ₗ[K]
        ((Σ i : Fin (n + 1),
          MonIdxTrunc (Fin (finrank K M)) p i.1 ×
            MonIdxTrunc (Fin (finrank K N)) p (n - i.1)) → K) :=
      { toFun := fun f ⟨i, αβ⟩ ↦ f i αβ
        invFun := fun g i αβ ↦ g ⟨i, αβ⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eIdx : (Σ i : Fin (n + 1),
          MonIdxTrunc (Fin (finrank K M)) p i.1 × MonIdxTrunc (Fin (finrank K N)) p (n - i.1)) ≃
        MonIdxTrunc (Fin (finrank K M) ⊕ Fin (finrank K N)) p n :=
      { toFun := fun ⟨i, ⟨α, β⟩⟩ ↦
          ⟨Sum.elim α.1 β.1, by
            rw [Fintype.sum_sum_type]
            simp only [Sum.elim_inl, Sum.elim_inr, α.2, β.2]
            exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)⟩
        invFun := fun γ ↦
          have hsum : (∑ x : Fin (finrank K M), (γ.1 (Sum.inl x)).1) +
              (∑ y : Fin (finrank K N), (γ.1 (Sum.inr y)).1) = n := by
            have h := Fintype.sum_sum_type (fun s ↦ (γ.1 s).1)
            rw [γ.2] at h
            exact h.symm
          ⟨⟨∑ x : Fin (finrank K M), (γ.1 (Sum.inl x)).1, by omega⟩,
            ⟨⟨fun x ↦ γ.1 (Sum.inl x), rfl⟩,
              ⟨fun y ↦ γ.1 (Sum.inr y), by
                change ∑ y : Fin (finrank K N), (γ.1 (Sum.inr y)).1 =
                  n - ∑ x : Fin (finrank K M), (γ.1 (Sum.inl x)).1
                omega⟩⟩⟩
        left_inv := fun ⟨⟨iv, hiv⟩, ⟨⟨αf, hα⟩, ⟨βf, hβ⟩⟩⟩ ↦ by
          change (⟨⟨∑ x, (αf x).1, _⟩, (⟨αf, _⟩, ⟨βf, _⟩)⟩ :
              Σ t : Fin (n + 1), MonIdxTrunc (Fin (finrank K M)) p t.1 ×
                MonIdxTrunc (Fin (finrank K N)) p (n - t.1)) =
            ⟨⟨iv, hiv⟩, (⟨αf, hα⟩, ⟨βf, hβ⟩)⟩
          cases hα
          rfl
        right_inv := fun γ ↦ by
          apply Subtype.ext; funext s; cases s <;> rfl }
    let eIdxLin : ((Σ i : Fin (n + 1),
          MonIdxTrunc (Fin (finrank K M)) p i.1 ×
            MonIdxTrunc (Fin (finrank K N)) p (n - i.1)) → K) ≃ₗ[K]
        (MonIdxTrunc (Fin (finrank K M) ⊕ Fin (finrank K N)) p n → K) :=
      LinearEquiv.funCongrLeft K K eIdx.symm
    let eAll := (eSrc.trans eSig).trans eIdxLin
    have hcomm : (truncSymCoordEquiv p n bMN).toLinearMap.comp toF = eAll.toLinearMap := by
      apply LinearMap.ext; intro f
      have hsrc : f = (eSrc.trans eSig).symm ((eSrc.trans eSig) f) :=
        ((eSrc.trans eSig).symm_apply_apply f).symm
      set g := (eSrc.trans eSig) f
      have hg : g = ∑ s, g s • Pi.single s (1 : K) := by
        funext t; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsrc, hg, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, map_smul, map_smul]
      congr 1
      rcases s with ⟨i, ⟨α, β⟩⟩
      let IdxT := Σ t : Fin (n + 1),
        MonIdxTrunc (Fin (finrank K M)) p t.1 × MonIdxTrunc (Fin (finrank K N)) p (n - t.1)
      let eTS := eSrc.trans eSig
      have hpre : eTS.symm (Pi.single (⟨i, (α, β)⟩ : IdxT) (1 : K)) =
          LinearMap.single K _ i
            ((truncSymCoordEquiv p i.1 bM).symm (Pi.single α 1) ⊗ₜ[K]
              (truncSymCoordEquiv p (n - i.1) bN).symm (Pi.single β 1)) := by
        apply eTS.injective
        rw [LinearEquiv.apply_symm_apply]
        funext ⟨j, ⟨α', β'⟩⟩
        change Pi.single (M := fun _ ↦ K) (⟨i, (α, β)⟩ : IdxT) (1 : K) (⟨j, (α', β')⟩ : IdxT) =
          eSrc (LinearMap.single K _ i
            ((truncSymCoordEquiv p i.1 bM).symm (Pi.single α 1) ⊗ₜ[K]
              (truncSymCoordEquiv p (n - i.1) bN).symm (Pi.single β 1))) j (α', β')
        by_cases hji : j = i
        · subst hji
          simp only [eSrc, LinearEquiv.piCongrRight_apply, LinearMap.single_apply,
            Pi.single_eq_same, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
            LinearEquiv.apply_symm_apply]
          change Pi.single (M := fun _ ↦ K) (⟨j, (α, β)⟩ : IdxT) (1 : K) (⟨j, (α', β')⟩ : IdxT) =
            (prodFunEquivTensor K _ _).symm (Pi.single α 1 ⊗ₜ[K] Pi.single β 1) (α', β')
          have hp1 : (prodFunEquivTensor K _ _).symm (Pi.single α (1 : K) ⊗ₜ[K] Pi.single β 1) =
              Pi.single (α, β) 1 := by
            funext ⟨α₁, β₁⟩
            simp only [prodFunEquivTensor, Pi.single_apply, Prod.mk.injEq]
            change Pi.single (M := fun _ ↦ K) α (1 : K) α₁ *
                Pi.single (M := fun _ ↦ K) β (1 : K) β₁ = _
            by_cases h1 : α₁ = α <;> by_cases h2 : β₁ = β <;> simp [h1, h2]
          rw [hp1, Pi.single_apply, Pi.single_apply]
          have hiff : (⟨j, (α', β')⟩ : IdxT) = ⟨j, (α, β)⟩ ↔ (α', β') = (α, β) := by
            constructor
            · intro h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
            · intro h; rw [h]
          simp [hiff]
        · have hne : (⟨j, (α', β')⟩ : IdxT) ≠ ⟨i, (α, β)⟩ := fun h ↦
            hji (congrArg Sigma.fst h)
          rw [Pi.single_eq_of_ne hne]
          simp only [eSrc, LinearEquiv.piCongrRight_apply, LinearMap.single_apply,
            Pi.single_eq_of_ne hji, map_zero, Pi.zero_apply]
      change ((truncSymCoordEquiv p n bMN).toLinearMap.comp toF)
          (eTS.symm (Pi.single ⟨i, (α, β)⟩ (1 : K))) =
        eAll.toLinearMap (eTS.symm (Pi.single ⟨i, (α, β)⟩ (1 : K)))
      rw [hpre]
      have hto_single : toF (LinearMap.single K _ i
            ((truncSymCoordEquiv p i.1 bM).symm (Pi.single α 1) ⊗ₜ[K]
              (truncSymCoordEquiv p (n - i.1) bN).symm (Pi.single β 1))) =
          (truncSymCoordEquiv p n bMN).symm (Pi.single (eIdx ⟨i, (α, β)⟩) 1) := by
        apply Subtype.ext
        simp only [toF, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.single_apply]
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
          change TruncAlg.map (p := p) (LinearMap.inl K M N)
              ((truncSymCoordEquiv p i.1 bM).symm (Pi.single α 1) : TruncAlg K p M) *
            TruncAlg.map (p := p) (LinearMap.inr K M N)
              ((truncSymCoordEquiv p (n - i.1) bN).symm (Pi.single β 1) : TruncAlg K p N) =
            ((truncSymCoordEquiv p n bMN).symm (Pi.single (eIdx ⟨i, (α, β)⟩) 1) :
              TruncAlg K p (M × N))
          rw [truncSymCoordEquiv_symm_single, truncSymCoordEquiv_symm_single,
            truncSymCoordEquiv_symm_single, map_prod, map_prod, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun x _ ↦ ?_
            rw [map_pow, TruncAlg.map_ι]; simp [bMN, eIdx]
          · refine Finset.prod_congr rfl fun y _ ↦ ?_
            rw [map_pow, TruncAlg.map_ι]; simp [bMN, eIdx]
        · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hto_single,
        LinearEquiv.apply_symm_apply]
      funext γ
      rw [← hpre]
      change Pi.single (M := fun _ ↦ K) (eIdx ⟨i, (α, β)⟩) (1 : K) γ =
        eIdxLin (eTS (eTS.symm (Pi.single (⟨i, (α, β)⟩ : IdxT) 1))) γ
      rw [LinearEquiv.apply_symm_apply]
      simp only [eIdxLin, LinearEquiv.funCongrLeft_apply, Pi.single_apply]
      have hiff : γ = eIdx ⟨i, (α, β)⟩ ↔ eIdx.symm γ = ⟨i, (α, β)⟩ :=
        ⟨fun h ↦ by rw [h, Equiv.symm_apply_apply], fun h ↦ by rw [← h, Equiv.apply_symm_apply]⟩
      change (if γ = eIdx ⟨i, (α, β)⟩ then (1 : K) else 0) =
        Pi.single (M := fun _ ↦ K) (⟨i, (α, β)⟩ : IdxT) (1 : K) (eIdx.symm γ)
      rw [Pi.single_apply]
      simp only [hiff]
    have hcomp_bij : Function.Bijective ((truncSymCoordEquiv p n bMN).toEquiv ∘ toF) := by
      have heq : (truncSymCoordEquiv p n bMN).toEquiv ∘ toF = eAll.toEquiv :=
        funext fun v ↦ LinearMap.congr_fun hcomm v
      rw [heq]; exact eAll.bijective
    exact (Function.Bijective.of_comp_iff' (truncSymCoordEquiv p n bMN).bijective _).mp hcomp_bij
  LinearEquiv.ofBijective toF hbij

lemma truncSymProdEquiv_single (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (n : ℕ) (i : Fin (n + 1))
    (x : TruncSym K p M i.1) (y : TruncSym K p N (n - i.1)) :
    (truncSymProdEquiv p M N n (LinearMap.single K _ i (x ⊗ₜ[K] y)) : TruncAlg K p (M × N)) =
      TruncAlg.map (p := p) (LinearMap.inl K M N) x.1 *
        TruncAlg.map (p := p) (LinearMap.inr K M N) y.1 := by
  dsimp only [truncSymProdEquiv]
  rw [LinearEquiv.ofBijective_apply, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma truncSymProdEquiv_naturality (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N M' N' : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
    [AddCommGroup N'] [Module K N'] [FiniteDimensional K N']
    (f : M →ₗ[K] M') (g : N →ₗ[K] N') (n : ℕ)
    (z : ∀ i : Fin (n + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) :
    truncSymHom p n (LinearMap.prodMap f g) (truncSymProdEquiv p M N n z) =
      truncSymProdEquiv p M' N' n
        (LinearMap.piMap (fun i ↦ TensorProduct.map (truncSymHom p i.1 f)
          (truncSymHom p (n - i.1) g)) z) := by
  have hz : z = ∑ i : Fin (n + 1), LinearMap.single K _ i (z i) := by
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hz, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : LinearMap.piMap (fun j : Fin (n + 1) ↦ TensorProduct.map (truncSymHom p j.1 f)
      (truncSymHom p (n - j.1) g)) (LinearMap.single K _ i (z i)) =
      LinearMap.single K _ i (TensorProduct.map (truncSymHom p i.1 f)
        (truncSymHom p (n - i.1) g) (z i)) := by
    funext j; by_cases hji : j = i
    · subst hji; simp [LinearMap.piMap]
    · simp [LinearMap.piMap, Pi.single_eq_of_ne hji]
  rw [hpi]
  induction z i using TensorProduct.inductionOn with
  | tmul x y =>
    apply Subtype.ext
    rw [TensorProduct.map_tmul, truncSymHom_coe, truncSymProdEquiv_single,
      truncSymProdEquiv_single, map_mul, truncSymHom_coe, truncSymHom_coe]
    congr 1
    · rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      congr 2; apply LinearMap.ext; intro _; ext <;> simp
    · rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      congr 2; apply LinearMap.ext; intro _; ext <;> simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]

lemma truncSymProdEquiv_diff (p : ℕ) [Fact p.Prime] [CharP K p]
    {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (DM : Module.End K M) (DN : Module.End K N) (n : ℕ)
    (z : ∀ i : Fin (n + 1), TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)) :
    (truncSymMap p n (1 + LinearMap.prodMap DM DN) - 1) (truncSymProdEquiv p M N n z) =
      truncSymProdEquiv p M N n
        (LinearMap.piMap (fun i ↦ tensorDiff (truncSymMap p i.1 (1 + DM) - 1)
          (truncSymMap p (n - i.1) (1 + DN) - 1)) z) := by
  have h1 : (1 + LinearMap.prodMap DM DN : Module.End K (M × N)) =
      LinearMap.prodMap (1 + DM) (1 + DN) := by
    apply LinearMap.ext; rintro ⟨_, _⟩; simp
  rw [LinearMap.sub_apply, Module.End.one_apply, h1, truncSymProdEquiv_naturality, ← map_sub]
  congr 1
  funext i
  change TensorProduct.map (truncSymMap p i.1 (1 + DM)) (truncSymMap p (n - i.1) (1 + DN)) (z i) -
      z i = tensorDiff (truncSymMap p i.1 (1 + DM) - 1) (truncSymMap p (n - i.1) (1 + DN) - 1) (z i)
  simp [tensorDiff]

/-- `HasLayerParity` on truncated symmetric powers of a direct sum `M × N` sharing a slope `σ`
(valid for ALL odd primes `p`). -/
theorem hasLayerParity_truncSym_prodMap {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hDM : DM ^ p = 0) (hDN : DN ^ p = 0)
    (hM : Commute DM xM) (hN : Commute DN xN)
    (hxM : IsUnipotent xM) (hxN : IsUnipotent xN)
    (σ : ZMod 2) (n : ℕ)
    (hTM : ∀ a ≤ n, HasLayerParity p (truncSymMap p a (1 + DM) - 1) (truncSymMap p a xM)
      (commute_truncSymMap_diff hM a) ((a : ZMod 2) * σ + 1))
    (hTN : ∀ b ≤ n, HasLayerParity p (truncSymMap p b (1 + DN) - 1) (truncSymMap p b xN)
      (commute_truncSymMap_diff hN b) ((b : ZMod 2) * σ + 1)) :
    HasLayerParity p (truncSymMap p n (1 + LinearMap.prodMap DM DN) - 1)
      (truncSymMap p n (LinearMap.prodMap xM xN))
      (commute_truncSymMap_diff (commute_prodMap hM hN) n) ((n : ZMod 2) * σ + 1) := by
  let Q := fun i : Fin (n + 1) ↦ TruncSym K p M i.1 ⊗[K] TruncSym K p N (n - i.1)
  let DQ : ∀ i, Module.End K (Q i) := fun i ↦
    tensorDiff (truncSymMap p i.1 (1 + DM) - 1) (truncSymMap p (n - i.1) (1 + DN) - 1)
  let xQ : ∀ i, Module.End K (Q i) := fun i ↦
    TensorProduct.map (truncSymMap p i.1 xM) (truncSymMap p (n - i.1) xN)
  have hQ_comm : ∀ i, Commute (DQ i) (xQ i) := fun i ↦
    commute_tensorDiff_tensorMap (commute_truncSymMap_diff hM i.1)
      (commute_truncSymMap_diff hN (n - i.1))
  have hpi : HasLayerParity p (LinearMap.piMap DQ) (LinearMap.piMap xQ)
      (commute_piMap hQ_comm) ((n : ZMod 2) * σ + 1) := by
    refine hasLayerParity_piMap hQ_comm fun i ↦ ?_
    have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    have hten := hasLayerParity_tensor p hp_odd
      (truncSymMap_one_add_sub_one_pow_prime p hDM i.1)
      (truncSymMap_one_add_sub_one_pow_prime p hDN (n - i.1))
      (commute_truncSymMap_diff hM i.1) (commute_truncSymMap_diff hN (n - i.1))
      (isUnipotent_truncSymMap p hxM i.1) (isUnipotent_truncSymMap p hxN (n - i.1))
      (hTM i.1 hi_le) (hTN (n - i.1) (Nat.sub_le n i.1))
    have hpar : ((i.1 : ZMod 2) * σ + 1) + (((n - i.1 : ℕ) : ZMod 2) * σ + 1) + 1 =
        (n : ZMod 2) * σ + 1 := by
      have hsum : ((i.1 : ZMod 2) + ((n - i.1 : ℕ) : ZMod 2)) = (n : ZMod 2) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hi_le]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      calc ((i.1 : ZMod 2) * σ + 1) + (((n - i.1 : ℕ) : ZMod 2) * σ + 1) + 1
          = ((i.1 : ZMod 2) + ((n - i.1 : ℕ) : ZMod 2)) * σ + 1 + (1 + 1) := by ring
        _ = (n : ZMod 2) * σ + 1 := by rw [hsum, h2, add_zero]
    rwa [hpar] at hten
  refine hasLayerParity_conj (commute_truncSymMap_diff (commute_prodMap hM hN) n)
    (commute_piMap hQ_comm) (truncSymProdEquiv p M N n).symm (fun z ↦ ?_) (fun z ↦ ?_) hpi
  · apply (truncSymProdEquiv p M N n).injective
    rw [LinearEquiv.apply_symm_apply, ← truncSymProdEquiv_diff p DM DN n,
      LinearEquiv.apply_symm_apply]
  · apply (truncSymProdEquiv p M N n).injective
    rw [LinearEquiv.apply_symm_apply, ← truncSymProdEquiv_naturality p xM xN n,
      LinearEquiv.apply_symm_apply]

end TruncBasis

/-! ### 5. Exact `c = 1` and `c = p` Layer Formulas for `TruncSym` (All Primes `p`) -/

section TruncSymBaseLayers

variable {K : Type*} [Field K]

/-- `c = 1`: `HasLayerParity` on `T^a(J_w ⊠ J_1^P)` from `HasParity` on `T^a(J_w)`
(all primes `p`). -/
theorem hasLayerParity_truncSym_tensor_one (p : ℕ) [Fact p.Prime] [CharP K p] (w a : ℕ)
    (hP : HasParity p (truncSymMap p a (jordanBlock K w))
      ((a * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity p
      (truncSymMap p a (1 + LinearMap.lTensor (Fin w → K) (shift K 1)) - 1)
      (truncSymMap p a (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock w 1) a)
      ((a : ZMod 2) * ((w + 1 : ℕ) : ZMod 2) + 1) := by
  let e1 : ((Fin w → K) ⊗[K] (Fin 1 → K)) ≃ₗ[K] (Fin w → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.funUnique (Fin 1) K K)).trans
      (TensorProduct.rid K (Fin w → K))
  have hs1 : shift K 1 = 0 := by apply LinearMap.ext; intro u; funext i; fin_cases i; rfl
  have heD : ∀ z, e1 (LinearMap.lTensor (Fin w → K) (shift K 1) z) = 0 := fun z ↦ by
    rw [hs1, LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]
  have hex : ∀ z, e1 (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w) z) =
      jordanBlock K w (e1 z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp [e1, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  have h0comm : Commute (0 : Module.End K (TruncSym K p (Fin w → K) a))
      (truncSymMap p a (jordanBlock K w)) := Commute.zero_left _
  refine hasLayerParity_conj (commute_truncSymMap_diff (commute_tensor_jordanBlock w 1) a) h0comm
    (truncSymMapLinearEquiv p a e1) (fun z ↦ ?_) (fun z ↦ ?_) ?_
  · rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.zero_apply]
    have h1 : (1 + LinearMap.lTensor (Fin w → K) (shift K 1) :
        Module.End K ((Fin w → K) ⊗[K] (Fin 1 → K))) = 1 := by
      rw [hs1, LinearMap.lTensor_zero, add_zero]
    rw [h1, truncSymMap_one, Module.End.one_apply, sub_self]
  · apply Subtype.ext
    change TruncAlg.map (p := p) e1.toLinearMap
        (TruncAlg.map (p := p) (LinearMap.rTensor (Fin 1 → K) (jordanBlock K w)) z.1) =
      TruncAlg.map (p := p) (jordanBlock K w) (TruncAlg.map (p := p) e1.toLinearMap z.1)
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2
    apply LinearMap.ext; exact hex
  · intro c' hc1 _ d hd hne
    by_cases hc1' : c' = 1
    · subst hc1'
      let toEbl : BottomLayer (0 : Module.End K (TruncSym K p (Fin w → K) a)) 1 →ₗ[K]
          TruncSym K p (Fin w → K) a :=
        Submodule.liftQ (layerDen (0 : Module.End K _) 1) (layerNum _ 1).subtype (by
          intro v hv; rcases hv.2 with ⟨y, hy⟩
          rw [LinearMap.mem_ker]; exact (by simpa [pow_one] using hy : 0 = v.1).symm)
      let ebl : BottomLayer (0 : Module.End K (TruncSym K p (Fin w → K) a)) 1 ≃ₗ[K]
          TruncSym K p (Fin w → K) a :=
        LinearEquiv.ofLinearMap toEbl
          { toFun := fun v ↦ Submodule.Quotient.mk ⟨v, mem_layerNum_one rfl⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          (by apply LinearMap.ext; intro _; rfl)
          (by
            apply LinearMap.ext; intro z
            induction z using Submodule.Quotient.induction_on with
            | H v => rfl)
      have hebl_map : ∀ z, ebl (bottomLayerMap (0 : Module.End K _)
          (truncSymMap p a (jordanBlock K w)) h0comm 1 z) =
          truncSymMap p a (jordanBlock K w) (ebl z) := fun z ↦ by
        induction z using Submodule.Quotient.induction_on with
        | H v =>
          rw [bottomLayerMap_mkQ]
          change toEbl (Submodule.Quotient.mk _) =
            truncSymMap p a (jordanBlock K w) (toEbl (Submodule.Quotient.mk v))
          rw [Submodule.liftQ_apply, Submodule.liftQ_apply]
          rfl
      rw [blockCount_conj' _ _ ebl hebl_map d] at hne
      have hres := hP d hd hne
      rw [hres]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      by_cases hw0 : w = 0
      · subst hw0
        by_cases ha0 : a = 0
        · subst ha0; simp [h2]
        · have hsub : Subsingleton (TruncSym K p (Fin 0 → K) a) :=
            subsingleton_truncSym_of_gt p (by rw [finrank_fin_fun]; omega)
          exact absurd (blockCount_of_subsingleton _ d) hne
      · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one,
          Nat.cast_add, Nat.cast_one]
        have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
        simp only [sub_eq_add_neg, hneg]
        calc (a : ZMod 2) * ((w : ZMod 2) + 1) + 1
            = (a : ZMod 2) * ((w : ZMod 2) + 1) + 1 + (1 + 1) := by rw [h2, add_zero]
          _ = (a : ZMod 2) * ((w : ZMod 2) + 1) + 1 + 1 + 1 := by ring
    · have hfin : finrank K (BottomLayer (0 : Module.End K (TruncSym K p (Fin w → K) a)) c') =
          0 := by
        have hbl := finrank_bottomLayer_eq_blockCount (K := K)
          (u := (1 : Module.End K (TruncSym K p (Fin w → K) a))) hc1
        rw [sub_self] at hbl
        rw [hbl, blockCount_one]; simp [hc1']
      have _ : Subsingleton (BottomLayer (0 : Module.End K (TruncSym K p (Fin w → K) a)) c') :=
        Module.finrank_zero_iff.mp hfin
      exact absurd (blockCount_of_subsingleton _ d) hne

private def cycShiftPerm (w p : ℕ) [NeZero p] : Equiv.Perm (Fin w × ZMod p) where
  toFun x := (x.1, x.2 + 1)
  invFun x := (x.1, x.2 - 1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

private lemma cycShiftPerm_pow (w p : ℕ) [NeZero p] (t : ℕ) (x : Fin w × ZMod p) :
    (cycShiftPerm w p ^ t) x = (x.1, x.2 + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [cycShiftPerm, Nat.cast_succ, add_assoc]

private lemma cycShiftPerm_pow_self (w p : ℕ) [NeZero p] : cycShiftPerm w p ^ p = 1 := by
  ext ⟨i, a⟩ <;> simp [cycShiftPerm_pow]

private def monTruncShiftPerm (w p a : ℕ) [NeZero p] :
    Equiv.Perm (MonIdxTrunc (Fin w × ZMod p) p a) where
  toFun α := ⟨fun x ↦ α.1 ((cycShiftPerm w p).symm x), by
    rw [Equiv.sum_comp (cycShiftPerm w p).symm (fun x ↦ (α.1 x).1)]; exact α.2⟩
  invFun α := ⟨fun x ↦ α.1 (cycShiftPerm w p x), by
    rw [Equiv.sum_comp (cycShiftPerm w p) (fun x ↦ (α.1 x).1)]; exact α.2⟩
  left_inv α := Subtype.ext <| funext fun x ↦ by simp
  right_inv α := Subtype.ext <| funext fun x ↦ by simp

private lemma monTruncShiftPerm_pow (w p a : ℕ) [NeZero p] (t : ℕ)
    (α : MonIdxTrunc (Fin w × ZMod p) p a) (x : Fin w × ZMod p) :
    ((monTruncShiftPerm w p a ^ t) α).1 x = α.1 ((cycShiftPerm w p ^ t).symm x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((monTruncShiftPerm w p a ^ t) α).1 ((cycShiftPerm w p).symm x) = _
    rw [ih]
    rfl

private lemma monTruncShiftPerm_pow_self (w p a : ℕ) [NeZero p] :
    monTruncShiftPerm w p a ^ p = 1 := by
  apply Equiv.ext; intro α; apply Subtype.ext; funext x
  change ((monTruncShiftPerm w p a ^ p) α).1 x = α.1 x
  rw [monTruncShiftPerm_pow, cycShiftPerm_pow_self]
  rfl

private lemma monTruncShiftPerm_fix_iff (p : ℕ) [Fact p.Prime] [NeZero p] (w a : ℕ)
    (α : MonIdxTrunc (Fin w × ZMod p) p a) :
    monTruncShiftPerm w p a α = α ↔ ∀ i t, α.1 (i, t) = α.1 (i, 0) := by
  constructor
  · intro hα i t
    have hnat : ∀ n : ℕ, α.1 (i, (n : ZMod p)) = α.1 (i, 0) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := congrArg (fun β : MonIdxTrunc _ p a ↦ β.1 (i, ((n + 1 : ℕ) : ZMod p))) hα
        change α.1 (i, ((n + 1 : ℕ) : ZMod p) - 1) = α.1 (i, ((n + 1 : ℕ) : ZMod p)) at h1
        rw [Nat.cast_succ, add_sub_cancel_right] at h1
        rw [Nat.cast_succ, ← h1, ih]
    rw [← ZMod.natCast_zmod_val t]; exact hnat t.val
  · intro hconst
    apply Subtype.ext; funext ⟨i, t⟩
    change α.1 (i, t - 1) = α.1 (i, t)
    rw [hconst i (t - 1), hconst i t]

private lemma monTruncShiftPerm_stab_eq (p : ℕ) [Fact p.Prime] [NeZero p] (w a : ℕ)
    {t : ℕ} (ht0 : 0 < t) (htp : t < p) (α : MonIdxTrunc (Fin w × ZMod p) p a)
    (hstab : (monTruncShiftPerm w p a ^ t) α = α) :
    monTruncShiftPerm w p a α = α := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime t p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt ht0 htp)).symm
  obtain ⟨u, v, huv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have hpow_fix : ∀ m : ℕ, (monTruncShiftPerm w p a ^ (t * m)) α = α := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hstab, ih]
  have htu : (monTruncShiftPerm w p a ^ (t * u)) α = monTruncShiftPerm w p a α := by
    have hdiv := Nat.div_add_mod (t * u) p
    rw [← hdiv, huv, pow_add, pow_mul, monTruncShiftPerm_pow_self, one_pow, one_mul, pow_one]
  rw [← htu, hpow_fix u]

private lemma truncSymCoordEquiv_permOp_cycShift (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero p]
    (w a : ℕ) (z : TruncSym K p (Fin w × ZMod p → K) a) :
    truncSymCoordEquiv p a (Pi.basisFun K (Fin w × ZMod p))
        (truncSymMap p a (permOp K (cycShiftPerm w p)) z) =
      permOp K (monTruncShiftPerm w p a)
        (truncSymCoordEquiv p a (Pi.basisFun K (Fin w × ZMod p)) z) := by
  classical
  let X := Fin w × ZMod p
  let σ := cycShiftPerm w p
  let bX := Pi.basisFun K X
  let eCoord := truncSymCoordEquiv p a bX
  have h1 : ∀ α : MonIdxTrunc X p a,
      eCoord (truncSymMap p a (permOp K σ) (eCoord.symm (Pi.single α 1))) =
        permOp K (monTruncShiftPerm w p a) (Pi.single α 1) := fun α ↦ by
    rw [permOp_single]
    apply eCoord.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [truncSymMap_coe, truncSymCoordEquiv_symm_single, truncSymCoordEquiv_symm_single, map_prod]
    change (∏ x : X, TruncAlg.map (p := p) (permOp K σ)
        (TruncAlg.ι K p (X → K) (bX x) ^ (α.1 x).1)) =
      ∏ x : X, TruncAlg.ι K p (X → K) (bX x) ^ (α.1 (σ.symm x)).1
    rw [← Equiv.prod_comp σ (fun x ↦ TruncAlg.ι K p (X → K) (bX x) ^ (α.1 (σ.symm x)).1)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [map_pow, TruncAlg.map_ι, Equiv.symm_apply_apply]
    have hPx : permOp K σ (bX x) = bX (σ x) := by
      simpa [bX] using permOp_single (K := K) σ x 1
    rw [hPx]
  have hz : z = ∑ α : MonIdxTrunc X p a, eCoord z α • eCoord.symm (Pi.single α 1) := by
    apply eCoord.injective
    rw [map_sum]; funext β
    rw [Finset.sum_apply, Finset.sum_eq_single β]
    · simp
    · intro α _ hαβ; simp [Pi.single_eq_of_ne (Ne.symm hαβ)]
    · intro h; exact absurd (Finset.mem_univ β) h
  change eCoord (truncSymMap p a (permOp K σ) z) =
    permOp K (monTruncShiftPerm w p a) (eCoord z)
  conv_lhs => rw [hz, map_sum, map_sum]
  conv_rhs => rw [hz, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, LinearEquiv.apply_symm_apply, h1 α]

private lemma normGen_delta_mem_range_P_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero p]
    (w : ℕ) (i : Fin w) (hi0 : 0 < i.1) :
    let X := Fin w × ZMod p
    let P_alg : TruncAlg K p (X → K) →ₐ[K] TruncAlg K p (X → K) :=
      TruncAlg.map (p := p) (permOp K (cycShiftPerm w p))
    let xN_alg : TruncAlg K p (X → K) →ₐ[K] TruncAlg K p (X → K) :=
      TruncAlg.map (p := p) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))
    let normGen (j : Fin w) : TruncAlg K p (X → K) :=
      ∏ t : ZMod p, TruncAlg.ι K p (X → K) (Pi.single (j, t) 1)
    xN_alg (normGen i) - (normGen i + normGen ⟨i.1 - 1, by omega⟩) ∈
      LinearMap.range (P_alg.toLinearMap - 1) := by
  classical
  have hp : p.Prime := Fact.out
  let X := Fin w × ZMod p
  let σ := cycShiftPerm w p
  let P_lin : Module.End K (X → K) := permOp K σ
  let xN : Module.End K (X → K) := prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))
  let P_alg : TruncAlg K p (X → K) →ₐ[K] TruncAlg K p (X → K) := TruncAlg.map (p := p) P_lin
  let xN_alg : TruncAlg K p (X → K) →ₐ[K] TruncAlg K p (X → K) := TruncAlg.map (p := p) xN
  let normGen (j : Fin w) : TruncAlg K p (X → K) :=
    ∏ t : ZMod p, TruncAlg.ι K p (X → K) (Pi.single (j, t) 1)
  have hP_xN : ∀ u, xN (P_lin u) = P_lin (xN u) := fun u ↦ by
    funext ⟨j, t⟩
    simp only [xN, P_lin, prodFunOp, permOp, LinearMap.coe_mk, AddHom.coe_mk,
      Module.End.one_apply, σ, cycShiftPerm, Equiv.coe_fn_symm_mk]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hiff : t = s + 1 ↔ t - 1 = s :=
      ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [← h, sub_add_cancel]⟩
    simp [Pi.single_apply, add_sub_cancel_right, hiff]
  have hP_xN_alg : ∀ z, xN_alg (P_alg z) = P_alg (xN_alg z) := fun z ↦ by
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2; exact LinearMap.ext hP_xN
  have hnorm_P : ∀ j : Fin w, P_alg (normGen j) = normGen j := fun j ↦ by
    simp only [normGen, P_alg, map_prod, TruncAlg.map_ι]
    have hshift : ∀ t : ZMod p, P_lin (Pi.single (j, t) (1 : K)) = Pi.single (j, t + 1) 1 :=
      fun t ↦ permOp_single σ (j, t) 1
    simp_rw [hshift]
    exact Equiv.prod_comp (Equiv.addRight (1 : ZMod p))
      (fun t ↦ TruncAlg.ι K p (X → K) (Pi.single (j, t) 1))
  have hnorm_mem : ∀ j : Fin w, normGen j ∈ TruncSym K p (X → K) p := fun j ↦ by
    have h := TruncSym.prod_mem (p := p) Finset.univ
      (fun t : ZMod p ↦ TruncAlg.ι K p (X → K) (Pi.single (j, t) 1)) (fun _ ↦ 1)
      (fun t _ ↦ TruncSym.ι_mem _)
    simpa [ZMod.card] using h
  have hjb : ∀ i₀ : Fin w, jordanBlock K w (Pi.single i₀ (1 : K)) =
      Pi.single i₀ 1 + if h : 0 < i₀.1 then Pi.single ⟨i₀.1 - 1, by omega⟩ 1 else 0 := fun i₀ ↦ by
    funext j
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
      shift, LinearMap.pi_apply]
    congr 1
    split_ifs with h1 h2 h2
    · simp only [LinearMap.proj_apply, Pi.single_apply]
      have heq : (⟨j.1 + 1, h1⟩ : Fin w) = i₀ ↔ j = ⟨i₀.1 - 1, by omega⟩ := by
        constructor <;> intro h <;> apply Fin.ext <;>
          have := congrArg Fin.val h <;> dsimp at * <;> omega
      simp only [heq]
    · have hne : (⟨j.1 + 1, h1⟩ : Fin w) ≠ i₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne]
    · have hne : j ≠ ⟨i₀.1 - 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne]
    · rfl
  have hxN_single : ∀ (t : ZMod p),
      xN (Pi.single (i, t) (1 : K)) =
        Pi.single (i, t) 1 + Pi.single (⟨i.1 - 1, by omega⟩, t) 1 := fun t ↦ by
    funext ⟨j, s⟩
    simp only [xN, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply,
      Pi.add_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single t]
      · simp only [Pi.single_eq_same, hjb i, hi0, ↓reduceDIte, Pi.add_apply,
          Pi.single_apply, Prod.mk.injEq]
        by_cases h1 : j = i <;> by_cases h2 : j = ⟨i.1 - 1, by omega⟩ <;> by_cases h3 : s = t <;>
          simp [h1, h2, h3]
      · intro s' _ hs'; simp [Pi.single_eq_of_ne (show (i, s') ≠ (i, t) by simp [hs'])]
      · intro h; exact absurd (Finset.mem_univ t) h
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      simp [Pi.single_eq_of_ne (show (j', s') ≠ (i, t) by simp [hj'])]
    · intro h; exact absurd (Finset.mem_univ i) h
  let bX := Pi.basisFun K X
  let eCoord_p := truncSymCoordEquiv p p bX
  let δ : TruncSym K p (X → K) p :=
    ⟨xN_alg (normGen i) - (normGen i + normGen ⟨i.1 - 1, by omega⟩),
      Submodule.sub_mem _ (TruncSym.map_mem xN (hnorm_mem i))
        (Submodule.add_mem _ (hnorm_mem i) (hnorm_mem ⟨i.1 - 1, by omega⟩))⟩
  have hδ_ker : (truncSymMap p p P_lin - 1) δ = 0 := by
    apply Subtype.ext
    have h1 : P_alg (xN_alg (normGen i)) = xN_alg (normGen i) := by
      rw [← hP_xN_alg, hnorm_P i]
    change P_alg δ.1 - δ.1 = 0
    simp only [δ, map_sub, map_add, h1, hnorm_P, sub_self]
  have hδ_nonfix : ∀ α : MonIdxTrunc X p p, monTruncShiftPerm w p p α = α →
      eCoord_p δ α = 0 := fun α hα ↦ by
    have hprod_exp : xN_alg (normGen i) =
        ∑ S ∈ (Finset.univ : Finset (ZMod p)).powerset,
          (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) *
          (∏ t ∈ Finset.univ \ S,
            TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1)) := by
      simp only [xN_alg, normGen, map_prod, TruncAlg.map_ι, hxN_single, map_add]
      exact Finset.prod_add _ _ Finset.univ
    have hδ_exp : δ.1 =
        ∑ S ∈ ((Finset.univ : Finset (ZMod p)).powerset.erase Finset.univ).erase ∅,
          (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) *
          (∏ t ∈ Finset.univ \ S,
            TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1)) := by
      have hmem_u : Finset.univ ∈ (Finset.univ : Finset (ZMod p)).powerset :=
        Finset.mem_powerset_self _
      have hmem_e : (∅ : Finset (ZMod p)) ∈
          (Finset.univ : Finset (ZMod p)).powerset.erase Finset.univ :=
        Finset.mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty.symm, Finset.empty_mem_powerset _⟩
      have hsum1 := Finset.add_sum_erase _
        (fun S ↦ (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) *
          (∏ t ∈ Finset.univ \ S,
            TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1))) hmem_u
      have hsum2 := Finset.add_sum_erase _
        (fun S ↦ (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) *
          (∏ t ∈ Finset.univ \ S,
            TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1))) hmem_e
      have hu_val : (∏ t ∈ (Finset.univ : Finset (ZMod p)),
            TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) *
          (∏ t ∈ Finset.univ \ Finset.univ,
            TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1)) = normGen i := by
        simp [normGen]
      have he_val : (∏ t ∈ (∅ : Finset (ZMod p)),
            TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) *
          (∏ t ∈ Finset.univ \ ∅,
            TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1)) =
          normGen ⟨i.1 - 1, by omega⟩ := by
        simp [normGen]
      change xN_alg (normGen i) - (normGen i + normGen ⟨i.1 - 1, by omega⟩) = _
      rw [hprod_exp, ← hsum1, ← hsum2, hu_val, he_val]
      abel
    change truncAlgCoordEquiv p bX δ.1 α.1 = 0
    rw [hδ_exp, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hSneE : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have hSneU : S ≠ Finset.univ := (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
    let βS : X → Fin p := fun x ↦
      if x.1 = i ∧ x.2 ∈ S then ⟨1, hp.one_lt⟩
      else if x.1 = ⟨i.1 - 1, by omega⟩ ∧ x.2 ∉ S then ⟨1, hp.one_lt⟩
      else ⟨0, hp.pos⟩
    have hterm_eq : (∏ t ∈ S, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) *
        (∏ t ∈ Finset.univ \ S,
          TruncAlg.ι K p (X → K) (Pi.single (⟨i.1 - 1, by omega⟩, t) 1)) =
        ∏ x : X, TruncAlg.ι K p (X → K) (bX x) ^ (βS x).1 := by
      rw [Fintype.prod_prod_type]
      have hne_idx : (⟨i.1 - 1, by omega⟩ : Fin w) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      let fRow : Fin w → TruncAlg K p (X → K) := fun j ↦
        ∏ t : ZMod p, TruncAlg.ι K p (X → K) (bX (j, t)) ^ (βS (j, t)).1
      change _ = ∏ j : Fin w, fRow j
      rw [← Finset.mul_prod_erase Finset.univ fRow (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) fRow
        (Finset.mem_erase.mpr ⟨hne_idx, Finset.mem_univ _⟩)]
      have hrest : (∏ j ∈ (Finset.univ.erase i).erase ⟨i.1 - 1, by omega⟩, fRow j) = 1 :=
        Finset.prod_eq_one fun j hj ↦
          Finset.prod_eq_one fun t _ ↦ by
            simp [βS, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
              (Finset.mem_erase.mp hj).1]
      rw [hrest, mul_one]
      congr 1
      · dsimp only [fRow]
        rw [← Finset.prod_subset (Finset.subset_univ S)]
        · refine Finset.prod_congr rfl fun t ht ↦ by simp [βS, bX, ht]
        · intro t _ ht; simp [βS, ht, hne_idx.symm]
      · dsimp only [fRow]
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ \ S))]
        · refine Finset.prod_congr rfl fun t ht ↦ by
            have hnt : t ∉ S := (Finset.mem_sdiff.mp ht).2
            simp [βS, bX, hnt, hne_idx]
        · intro t _ ht
          have htS : t ∈ S := by
            by_contra hnt; exact ht (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnt⟩)
          simp [βS, htS, hne_idx]
    rw [hterm_eq, truncAlgCoordEquiv_prod_ι]
    have hne_αβ : α.1 ≠ βS := fun h ↦ by
      have hconst := (monTruncShiftPerm_fix_iff p w p α).mp hα i
      obtain ⟨t₁, ht₁⟩ := Finset.nonempty_iff_ne_empty.mpr hSneE
      have hcompl : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hSneU (Finset.eq_univ_iff_forall.mpr fun t ↦ by
          by_contra hnt
          have : t ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnt⟩
          rw [hemp] at this; exact Finset.notMem_empty t this)
      obtain ⟨t₂, ht₂⟩ := hcompl
      have ht₂' : t₂ ∉ S := (Finset.mem_sdiff.mp ht₂).2
      have h1 := congrFun h (i, t₁)
      have h2 := congrFun h (i, t₂)
      have heq := (hconst t₁).trans (hconst t₂).symm
      rw [h1, h2] at heq
      have hval := congrArg Fin.val heq
      have hne_i : i ≠ ⟨i.1 - 1, by omega⟩ := fun h' ↦ by
        have := congrArg Fin.val h'; dsimp at this; omega
      simp [βS, ht₁, ht₂', hne_i] at hval
    exact Pi.single_eq_of_ne hne_αβ 1
  let NonFixP := {α : MonIdxTrunc X p p // monTruncShiftPerm w p p α ≠ α}
  let σNFP : Equiv.Perm NonFixP :=
    { toFun := fun ⟨α, hα⟩ ↦ ⟨monTruncShiftPerm w p p α,
        fun h ↦ hα ((monTruncShiftPerm w p p).injective h)⟩
      invFun := fun ⟨α, hα⟩ ↦ ⟨(monTruncShiftPerm w p p).symm α,
        fun h ↦ hα (by have := congrArg (monTruncShiftPerm w p p) h; simpa using this)⟩
      left_inv := fun ⟨α, _⟩ ↦ Subtype.ext ((monTruncShiftPerm w p p).symm_apply_apply α)
      right_inv := fun ⟨α, _⟩ ↦ Subtype.ext ((monTruncShiftPerm w p p).apply_symm_apply α) }
  have hpow : ∀ m (v : NonFixP), ((σNFP ^ m) v).1 = (monTruncShiftPerm w p p ^ m) v.1 := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro v; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, ← ih]; rfl
  have hσNFP_p : σNFP ^ p = 1 := by
    ext u; rw [hpow, monTruncShiftPerm_pow_self]; rfl
  have hNFP_free : blockCount (permOp K σNFP) 1 = 0 := by
    have hnofix : ∀ u : NonFixP, σNFP u ≠ u := fun ⟨α, hα⟩ h ↦ hα (congrArg Subtype.val h)
    have hmp := blockCount_monomial_perm (K := K) p 1 σNFP
      (by rw [pow_one]; exact hσNFP_p) (permOp K σNFP)
      (by rw [pow_one, permOp_pow, hσNFP_p]; apply LinearMap.ext; intro _; funext _; rfl)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
      (fun u ↦ by rw [one_smul]; exact permOp_single _ u 1)
      (fun _ _ ↦ rfl)
      (fun u ↦ Or.inl fun t ht hstab ↦ hnofix u <| Subtype.ext <|
        monTruncShiftPerm_stab_eq p w p ht (by simpa [pow_one] using t.2) u.1
          (by rw [← hpow]; exact congrArg Subtype.val hstab)) 1
    have hcard0 : (Finset.univ.filter fun u : NonFixP ↦ σNFP u = u).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ ↦ hnofix u)
    rw [hmp.2 (by rw [pow_one]; exact hp.one_lt), hcard0]
  have hsub_NFP1 : Subsingleton (BottomLayer (permOp K σNFP - 1) 1) :=
    Module.finrank_zero_iff.mp (by rw [finrank_bottomLayer_eq_blockCount _ le_rfl, hNFP_free])
  let vNF : NonFixP → K := fun u ↦ eCoord_p δ u.1
  have hvNF_ker : (permOp K σNFP - 1) vNF = 0 := by
    have h0 := congrArg eCoord_p hδ_ker
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub,
      truncSymCoordEquiv_permOp_cycShift p w p δ, map_zero] at h0
    funext u; exact congrFun h0 u.1
  have hvNF_zero : (Submodule.Quotient.mk ⟨vNF, mem_layerNum_one hvNF_ker⟩ :
      BottomLayer (permOp K σNFP - 1) 1) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hvNF_zero
  rcases hvNF_zero.2 with ⟨wNF, hwNF⟩
  rw [pow_one] at hwNF
  let wFull : MonIdxTrunc X p p → K := fun α ↦
    if h : monTruncShiftPerm w p p α = α then 0 else wNF ⟨α, h⟩
  have hwFull_P : (permOp K (monTruncShiftPerm w p p) - 1) wFull = eCoord_p δ := by
    funext α
    by_cases hα : monTruncShiftPerm w p p α = α
    · rw [hδ_nonfix α hα]
      change wFull ((monTruncShiftPerm w p p).symm α) - wFull α = 0
      have hsym : (monTruncShiftPerm w p p).symm α = α := by
        rw [Equiv.symm_apply_eq]; exact hα.symm
      rw [hsym, sub_self]
    · change wFull ((monTruncShiftPerm w p p).symm α) - wFull α = eCoord_p δ α
      have hne' : monTruncShiftPerm w p p ((monTruncShiftPerm w p p).symm α) ≠
          (monTruncShiftPerm w p p).symm α := fun h ↦ hα (by
        have := congrArg (monTruncShiftPerm w p p) h; simpa using this)
      simp only [wFull, hne', hα, ↓reduceDIte]
      exact congrFun hwNF ⟨α, hα⟩
  have hsym_eq : (truncSymMap p p P_lin - 1) (eCoord_p.symm wFull) = δ := by
    apply eCoord_p.injective
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub,
      truncSymCoordEquiv_permOp_cycShift p w p, LinearEquiv.apply_symm_apply]
    exact hwFull_P
  exact ⟨(eCoord_p.symm wFull).1, congrArg Subtype.val hsym_eq⟩

lemma truncSym_subtype_comm_sub_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) (a : ℕ)
    (x : TruncSym K p M a) :
    (TruncSym K p M a).subtype ((truncSymMap p a f - 1) x) =
      ((TruncAlg.map (p := p) f).toLinearMap - 1) ((TruncSym K p M a).subtype x) := by
  simp only [Submodule.coe_subtype, LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub,
    truncSymMap_coe, AlgHom.toLinearMap_apply]

/-- The canonical inclusion `BottomLayer (truncSymMap p a f - 1) c →ₗ[K]
BottomLayer ((TruncAlg.map f).toLinearMap - 1) c` is injective for every `c` (retracted by
`truncDegProj p a`). -/
lemma bottomLayerHom_truncSym_subtype_injective (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) (a c : ℕ) :
    Function.Injective (bottomLayerHom (truncSymMap p a f - 1)
      ((TruncAlg.map (p := p) f).toLinearMap - 1)
      (TruncSym K p M a).subtype (truncSym_subtype_comm_sub_one p f a) c) := by
  have hproj_comm : ∀ u : TruncAlg K p M,
      truncDegProj p a (((TruncAlg.map (p := p) f).toLinearMap - 1) u) =
        (truncSymMap p a f - 1) (truncDegProj p a u) := fun u ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, AlgHom.toLinearMap_apply]
    exact congrArg (· - truncDegProj p a u) (truncDegProj_map f u)
  have hleft : (bottomLayerHom ((TruncAlg.map (p := p) f).toLinearMap - 1) (truncSymMap p a f - 1)
      (truncDegProj p a) hproj_comm c).comp
      (bottomLayerHom (truncSymMap p a f - 1) ((TruncAlg.map (p := p) f).toLinearMap - 1)
        (TruncSym K p M a).subtype (truncSym_subtype_comm_sub_one p f a) c) = LinearMap.id := by
    apply LinearMap.ext; intro u
    rcases Submodule.Quotient.mk_surjective _ u with ⟨⟨x, hx⟩, rfl⟩
    rw [LinearMap.comp_apply, bottomLayerHom_mkQ, bottomLayerHom_mkQ, LinearMap.id_apply]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (truncDegProj_subtype x))
  exact Function.LeftInverse.injective fun u ↦ LinearMap.congr_fun hleft u

private lemma normGen_Phi_equiv (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero p] (w : ℕ)
    (hcomm_N : Commute (permOp K (cycShiftPerm w p) - 1)
      (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))) :
    let X := Fin w × ZMod p
    let P_alg : TruncAlg K p (X → K) →ₐ[K] TruncAlg K p (X → K) :=
      TruncAlg.map (p := p) (permOp K (cycShiftPerm w p))
    let xN_alg : TruncAlg K p (X → K) →ₐ[K] TruncAlg K p (X → K) :=
      TruncAlg.map (p := p) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))
    let normGen (i : Fin w) : TruncAlg K p (X → K) :=
      ∏ t : ZMod p, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)
    ∃ (Φ_raw : TruncAlg K p (Fin w → K) →ₐ[K] TruncAlg K p (X → K))
      (hΦ_raw_P : ∀ z, P_alg (Φ_raw z) = Φ_raw z),
      (∀ i, Φ_raw (TruncAlg.ι K p (Fin w → K) (Pi.basisFun K (Fin w) i)) = normGen i) ∧
      (∀ {k : ℕ} {z : TruncAlg K p (Fin w → K)},
        z ∈ TruncSym K p (Fin w → K) k → Φ_raw z ∈ TruncSym K p (X → K) (p * k)) ∧
      (∀ z,
        (Submodule.Quotient.mk ⟨xN_alg (Φ_raw z),
            mem_layerNum_one (by
              have hP_xN : ∀ u, xN_alg (P_alg u) = P_alg (xN_alg u) := fun u ↦ by
                rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply,
                  ← TruncAlg.map_comp]
                congr 2
                apply LinearMap.ext; intro v
                have h := LinearMap.congr_fun hcomm_N.eq v
                simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
                  map_sub] at h
                exact sub_left_inj.mp h.symm
              rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply,
                ← hP_xN, hΦ_raw_P z, sub_self])⟩ : BottomLayer (P_alg.toLinearMap - 1) 1) =
        Submodule.Quotient.mk ⟨Φ_raw (TruncAlg.map (p := p) (jordanBlock K w) z),
            mem_layerNum_one (by
              rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply,
                hΦ_raw_P, sub_self])⟩) := by
  classical
  let X := Fin w × ZMod p
  let σ : Equiv.Perm X := cycShiftPerm w p
  let P_lin : Module.End K (X → K) := permOp K σ
  let xN : Module.End K (X → K) := prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))
  let P_alg : TruncAlg K p (X → K) →ₐ[K] TruncAlg K p (X → K) := TruncAlg.map (p := p) P_lin
  let xN_alg : TruncAlg K p (X → K) →ₐ[K] TruncAlg K p (X → K) := TruncAlg.map (p := p) xN
  have hP_xN_alg : ∀ z, xN_alg (P_alg z) = P_alg (xN_alg z) := fun z ↦ by
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2
    apply LinearMap.ext; intro u
    have h := LinearMap.congr_fun hcomm_N.eq u
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub] at h
    exact sub_left_inj.mp h.symm
  let normGen (i : Fin w) : TruncAlg K p (X → K) :=
    ∏ t : ZMod p, TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)
  have hnorm_P : ∀ i : Fin w, (P_alg.toLinearMap - 1) (normGen i) = 0 := fun i ↦ by
    rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, sub_eq_zero]
    simp only [normGen, P_alg, map_prod, TruncAlg.map_ι]
    have hshift : ∀ t : ZMod p, P_lin (Pi.single (i, t) (1 : K)) = Pi.single (i, t + 1) 1 :=
      fun t ↦ permOp_single σ (i, t) 1
    simp_rw [hshift]
    exact Equiv.prod_comp (Equiv.addRight (1 : ZMod p))
      (fun t ↦ TruncAlg.ι K p (X → K) (Pi.single (i, t) 1))
  have hnorm_mem : ∀ i : Fin w, normGen i ∈ TruncSym K p (X → K) p := fun i ↦ by
    have h := TruncSym.prod_mem (p := p) Finset.univ
      (fun t : ZMod p ↦ TruncAlg.ι K p (X → K) (Pi.single (i, t) 1)) (fun _ ↦ 1)
      (fun t _ ↦ TruncSym.ι_mem _)
    simpa [ZMod.card] using h
  let normF1 : (Fin w → K) →ₗ[K] F1Alg K P_alg :=
    (Pi.basisFun K (Fin w)).constr K fun i ↦ F1Alg.ofFixed (normGen i) (hnorm_P i)
  have hnormF1_pow : ∀ v : Fin w → K, normF1 v ^ p = 0 := fun v ↦ by
    have hv : v = ∑ i : Fin w, v i • Pi.basisFun K (Fin w) i := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, sum_pow_prime_of_charP (K := K) p]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_pow]
    simp only [normF1, Module.Basis.constr_basis, F1Alg.ofFixed_pow]
    have h0 : normGen i ^ p = 0 := by
      dsimp only [normGen]
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : ZMod p))
        (TruncAlg.ι_pow_p K p (X → K) (Pi.single (i, 0) 1))
    have hmk0 : F1Alg.ofFixed (P := P_alg) (normGen i ^ p) (by
        have hP : P_alg (normGen i) = normGen i := sub_eq_zero.mp (hnorm_P i)
        rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_pow, hP,
          sub_self]) = 0 := by
      apply F1Alg.ext
      change Submodule.Quotient.mk ⟨normGen i ^ p, _⟩ = (0 : BottomLayer _ 1)
      rw [Submodule.Quotient.mk_eq_zero]
      have hsub0 : (⟨normGen i ^ p, mem_layerNum_one (by
          have hP : P_alg (normGen i) = normGen i := sub_eq_zero.mp (hnorm_P i)
          rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_pow, hP,
            sub_self])⟩ : layerNum (P_alg.toLinearMap - 1) 1) = 0 := Subtype.ext h0
      rw [hsub0]
      exact Submodule.zero_mem _
    rw [hmk0, smul_zero]
  let Φ_alg : TruncAlg K p (Fin w → K) →ₐ[K] F1Alg K P_alg :=
    TruncAlg.lift normF1 hnormF1_pow
  have hΦ_equiv : ∀ z, F1Alg.map xN_alg hP_xN_alg (Φ_alg z) =
      Φ_alg (TruncAlg.map (p := p) (jordanBlock K w) z) := fun z ↦ by
    have hjb : ∀ i₀ : Fin w, jordanBlock K w (Pi.single i₀ (1 : K)) =
        Pi.single i₀ 1 + if h : 0 < i₀.1 then Pi.single ⟨i₀.1 - 1, by omega⟩ 1 else 0 :=
      fun i₀ ↦ by
        funext j
        simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
          shift, LinearMap.pi_apply]
        congr 1
        split_ifs with h1 h2 h2
        · simp only [LinearMap.proj_apply, Pi.single_apply]
          have heq : (⟨j.1 + 1, h1⟩ : Fin w) = i₀ ↔ j = ⟨i₀.1 - 1, by omega⟩ := by
            constructor <;> intro h <;> apply Fin.ext <;>
              have := congrArg Fin.val h <;> dsimp at * <;> omega
          simp only [heq]
        · have hne : (⟨j.1 + 1, h1⟩ : Fin w) ≠ i₀ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [Pi.single_eq_of_ne hne]
        · have hne : j ≠ ⟨i₀.1 - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [Pi.single_eq_of_ne hne]
        · rfl
    have hnf_single : ∀ i₀ : Fin w, normF1 (Pi.single i₀ 1) =
        F1Alg.ofFixed (normGen i₀) (hnorm_P i₀) := fun i₀ ↦ by
      rw [← Pi.basisFun_apply]; simp [normF1]
    have hP_fix : ∀ j : Fin w, P_alg (normGen j) = normGen j := fun j ↦ by
      simpa [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply,
        sub_eq_zero] using hnorm_P j
    have hEq : (F1Alg.map xN_alg hP_xN_alg).comp Φ_alg =
        Φ_alg.comp (TruncAlg.map (p := p) (jordanBlock K w)) := by
      refine TruncAlg.algHom_ext fun v ↦ ?_
      have hv : v = ∑ i : Fin w, v i • Pi.single i (1 : K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_smul]
      congr 1
      simp only [AlgHom.comp_apply, TruncAlg.map_ι, Φ_alg, TruncAlg.lift_ι]
      rw [hnf_single i, F1Alg.map_ofFixed, hjb i, map_add, hnf_single i]
      by_cases hi0 : 0 < i.1
      · simp only [hi0, ↓reduceDIte, hnf_single ⟨i.1 - 1, by omega⟩]
        apply F1Alg.ext
        rw [← sub_eq_zero]
        change (Submodule.Quotient.mk ⟨xN_alg (normGen i), _⟩ :
            BottomLayer (P_alg.toLinearMap - 1) 1) -
          (Submodule.Quotient.mk ⟨normGen i, _⟩ +
            Submodule.Quotient.mk ⟨normGen ⟨i.1 - 1, by omega⟩, _⟩) = 0
        rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_sub,
          Submodule.Quotient.mk_eq_zero]
        refine ⟨LinearMap.mem_ker.mpr ?_, ?_⟩
        · have h1 : P_alg (xN_alg (normGen i)) = xN_alg (normGen i) := by
            rw [← hP_xN_alg, hP_fix i]
          change P_alg (xN_alg (normGen i) - (normGen i + normGen ⟨i.1 - 1, by omega⟩)) -
            (xN_alg (normGen i) - (normGen i + normGen ⟨i.1 - 1, by omega⟩)) = 0
          simp only [map_sub, map_add, h1, hP_fix, sub_self]
        · obtain ⟨u, hu⟩ := normGen_delta_mem_range_P_sub_one (K := K) p w i hi0
          exact ⟨u, by rw [pow_one]; exact hu⟩
      · simp only [hi0, ↓reduceDIte, map_zero, add_zero]
        apply F1Alg.ext
        change (Submodule.Quotient.mk ⟨xN_alg (normGen i), _⟩ :
            BottomLayer (P_alg.toLinearMap - 1) 1) = Submodule.Quotient.mk ⟨normGen i, _⟩
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        have hxN0 : ∀ t : ZMod p, xN (Pi.single (i, t) (1 : K)) = Pi.single (i, t) 1 := fun t ↦ by
          funext ⟨j, s⟩
          simp only [xN, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single t]
            · simp only [Pi.single_eq_same, hjb i, hi0, ↓reduceDIte, add_zero,
                Pi.single_apply, Prod.mk.injEq]
              by_cases h1 : j = i <;> by_cases h3 : s = t <;> simp [h1, h3]
            · intro s' _ hs'; simp [Pi.single_eq_of_ne (show (i, s') ≠ (i, t) by simp [hs'])]
            · intro h; exact absurd (Finset.mem_univ t) h
          · intro j' _ hj'
            refine Finset.sum_eq_zero fun s' _ ↦ ?_
            simp [Pi.single_eq_of_ne (show (j', s') ≠ (i, t) by simp [hj'])]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp only [xN_alg, normGen, map_prod, TruncAlg.map_ι, hxN0]
    exact AlgHom.congr_fun hEq z
  let Φ_raw : TruncAlg K p (Fin w → K) →ₐ[K] TruncAlg K p (X → K) :=
    TruncAlg.lift ((Pi.basisFun K (Fin w)).constr K normGen) (fun v ↦ by
      have hv : v = ∑ i : Fin w, v i • Pi.basisFun K (Fin w) i := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, sum_pow_prime_of_charP (K := K) p]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, smul_pow, Module.Basis.constr_basis]
      have h0 : normGen i ^ p = 0 := by
        dsimp only [normGen]
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_zero (Finset.mem_univ (0 : ZMod p))
          (TruncAlg.ι_pow_p K p (X → K) (Pi.single (i, 0) 1))
      rw [h0, smul_zero])
  have hΦ_raw_P : ∀ z, P_alg (Φ_raw z) = Φ_raw z := fun z ↦ by
    have hEq : P_alg.comp Φ_raw = Φ_raw := by
      refine TruncAlg.algHom_ext fun v ↦ ?_
      have hv : v = ∑ i : Fin w, v i • Pi.basisFun K (Fin w) i := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [AlgHom.comp_apply, map_smul, Φ_raw, TruncAlg.lift_ι, Module.Basis.constr_basis]
      congr 1; exact sub_eq_zero.mp (hnorm_P i)
    exact AlgHom.congr_fun hEq z
  let Φ_via_raw : TruncAlg K p (Fin w → K) →ₐ[K] F1Alg K P_alg :=
    { toFun := fun z ↦ F1Alg.ofFixed (P := P_alg) (Φ_raw z)
        (by rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply,
          hΦ_raw_P z, sub_self])
      map_one' := by
        apply F1Alg.ext
        exact congrArg Submodule.Quotient.mk (Subtype.ext (map_one Φ_raw))
      map_mul' := fun x y ↦ by
        rw [F1Alg.ofFixed_mul_ofFixed]
        apply F1Alg.ext
        exact congrArg Submodule.Quotient.mk (Subtype.ext (map_mul Φ_raw x y))
      map_zero' := by
        apply F1Alg.ext
        exact congrArg Submodule.Quotient.mk (Subtype.ext (map_zero Φ_raw))
      map_add' := fun x y ↦ by
        apply F1Alg.ext
        rw [F1Alg.add_val]
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add Φ_raw x y))
      commutes' := fun r ↦ by
        apply F1Alg.ext
        change Submodule.Quotient.mk _ = (algebraMap K (F1Alg K P_alg) r).val
        conv_rhs => rw [Algebra.algebraMap_eq_smul_one, F1Alg.smul_val]
        change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change Φ_raw (algebraMap K _ r) = r • 1
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one] }
  have hΦ_raw_eq : ∀ z, Φ_alg z = F1Alg.ofFixed (P := P_alg) (Φ_raw z)
      (by rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply,
        hΦ_raw_P z, sub_self]) := fun z ↦ by
    have hEq : Φ_alg = Φ_via_raw := by
      refine TruncAlg.algHom_ext fun v ↦ ?_
      have hv : v = ∑ i : Fin w, v i • Pi.basisFun K (Fin w) i := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, map_smul]
      congr 1
      simp only [Φ_alg, Φ_via_raw, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, TruncAlg.lift_ι, normF1, Φ_raw, Module.Basis.constr_basis]
    exact AlgHom.congr_fun hEq z
  have hΦ_raw_deg : ∀ {k : ℕ} {z : TruncAlg K p (Fin w → K)},
      z ∈ TruncSym K p (Fin w → K) k → Φ_raw z ∈ TruncSym K p (X → K) (p * k) := by
    intro k z hz
    induction hz using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_zero]
      exact Submodule.smul_mem _ r TruncSym.one_mem
    | add _ _ _ _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | mem_mul _ hm _ _ _ ih =>
      obtain ⟨v, rfl⟩ := hm
      have hv : v = ∑ i : Fin w, v i • Pi.basisFun K (Fin w) i := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have hv_mem : Φ_raw (TruncAlg.ι K p (Fin w → K) v) ∈ TruncSym K p (X → K) p := by
        rw [hv, map_sum, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul, map_smul]
        refine Submodule.smul_mem _ (v i) ?_
        simpa [Φ_raw] using hnorm_mem i
      rw [map_mul, Nat.mul_succ, add_comm]
      exact TruncSym.mul_mem hv_mem ih
  refine ⟨Φ_raw, hΦ_raw_P, fun i ↦ by simp [Φ_raw, normGen]; rfl, hΦ_raw_deg, fun z ↦ ?_⟩
  have heq := congrArg F1Alg.val (hΦ_equiv z)
  rw [hΦ_raw_eq, hΦ_raw_eq, F1Alg.map_ofFixed] at heq
  exact heq

private lemma blockCount_bottomLayer_truncSym_cycShift_one_mul (p : ℕ) [Fact p.Prime] [CharP K p]
    [NeZero p] (w b d : ℕ)
    (hcomm_N : Commute (permOp K (cycShiftPerm w p) - 1)
      (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))))
    (hcomm_N_a : Commute (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1)
      (truncSymMap p (p * b) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))))
    (hbl_all : finrank K (BottomLayer
        (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1) 1) =
      Fintype.card {α : MonIdxTrunc (Fin w × ZMod p) p (p * b) //
        monTruncShiftPerm w p (p * b) α = α}) :
    blockCount (bottomLayerMap
        (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1)
        (truncSymMap p (p * b) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))))
        hcomm_N_a 1) d =
      blockCount (truncSymMap p b (jordanBlock K w)) d := by
  classical
  have hp : p.Prime := Fact.out
  let bX := Pi.basisFun K (Fin w × ZMod p)
  let eCoord := truncSymCoordEquiv p (p * b) bX
  let σ_a := monTruncShiftPerm w p (p * b)
  let Fix := {α : MonIdxTrunc (Fin w × ZMod p) p (p * b) // σ_a α = α}
  obtain ⟨Φ_raw, hΦ_raw_P, hΦ_gen, hΦ_raw_deg, hΦ_eq_layer⟩ :=
    normGen_Phi_equiv (K := K) p w hcomm_N
  let ψ : TruncSym K p (Fin w → K) b →ₗ[K]
      BottomLayer (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1) 1 :=
    { toFun := fun z ↦ Submodule.Quotient.mk
        ⟨⟨Φ_raw z.1, hΦ_raw_deg z.2⟩,
          mem_layerNum_one (Subtype.ext (sub_eq_zero.mpr (hΦ_raw_P z.1)))⟩
      map_add' := fun x y ↦ by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (map_add Φ_raw x.1 y.1)))
      map_smul' := fun r x ↦ by
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (map_smul Φ_raw r x.1))) }
  have hψ_inj : Function.Injective ψ := by
    let bW := Pi.basisFun K (Fin w)
    let eW := truncSymCoordEquiv p b bW
    rw [injective_iff_map_eq_zero]
    intro z hz
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hz
    rw [Submodule.Quotient.mk_eq_zero] at hz
    rcases hz.2 with ⟨y, hy⟩
    rw [pow_one] at hy
    have hcoord_y : ∀ α : MonIdxTrunc (Fin w × ZMod p) p (p * b), σ_a α = α →
        eCoord ((truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1) y) α = 0 := fun α hα ↦ by
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub,
        truncSymCoordEquiv_permOp_cycShift p w (p * b)]
      change eCoord y (σ_a.symm α) - eCoord y α = 0
      rw [show σ_a.symm α = α from by rw [Equiv.symm_apply_eq]; exact hα.symm, sub_self]
    let liftIdx (β : MonIdxTrunc (Fin w) p b) : MonIdxTrunc (Fin w × ZMod p) p (p * b) :=
      ⟨fun x ↦ β.1 x.1, by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, ZMod.card, ← Finset.mul_sum, β.2]⟩
    have hΦ_coord : ∀ β : MonIdxTrunc (Fin w) p b,
        eCoord ⟨Φ_raw (eW.symm (Pi.single β 1)).1, hΦ_raw_deg (eW.symm (Pi.single β 1)).2⟩ =
          Pi.single (liftIdx β) 1 := fun β ↦ by
      apply eCoord.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      apply Subtype.ext
      change Φ_raw (eW.symm (Pi.single β 1)).1 =
        ((truncSymCoordEquiv p (p * b) bX).symm (Pi.single (liftIdx β) 1) :
          TruncAlg K p (Fin w × ZMod p → K))
      rw [truncSymCoordEquiv_symm_single, truncSymCoordEquiv_symm_single, map_prod]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow]
      change (Φ_raw (TruncAlg.ι K p (Fin w → K) (bW i))) ^ (β.1 i).1 = _
      rw [hΦ_gen i, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun t _ ↦ by simp [bX, liftIdx]
    apply eW.injective
    funext β
    have hβ_fix : σ_a (liftIdx β) = liftIdx β := Subtype.ext rfl
    have h0 := hcoord_y (liftIdx β) hβ_fix
    rw [hy] at h0
    have hz_exp : z = ∑ γ : MonIdxTrunc (Fin w) p b, eW z γ • eW.symm (Pi.single γ 1) := by
      apply eW.injective; rw [map_sum]; funext γ
      rw [Finset.sum_apply, Finset.sum_eq_single γ]
      · simp
      · intro δ _ hδγ; simp [Pi.single_eq_of_ne (Ne.symm hδγ)]
      · intro h; exact absurd (Finset.mem_univ γ) h
    have hlhs : eCoord ⟨Φ_raw z.1, hΦ_raw_deg z.2⟩ (liftIdx β) = eW z β := by
      have hΦz : (⟨Φ_raw z.1, hΦ_raw_deg z.2⟩ : TruncSym K p (Fin w × ZMod p → K) (p * b)) =
          ∑ γ : MonIdxTrunc (Fin w) p b,
            eW z γ • ⟨Φ_raw (eW.symm (Pi.single γ 1)).1,
              hΦ_raw_deg (eW.symm (Pi.single γ 1)).2⟩ := by
        apply Subtype.ext
        conv_lhs => rw [hz_exp]
        simp [map_sum, map_smul]
      rw [hΦz, map_sum, Finset.sum_apply, Finset.sum_eq_single β]
      · rw [map_smul, Pi.smul_apply, hΦ_coord β, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro γ _ hγβ
        rw [map_smul, Pi.smul_apply, hΦ_coord γ]
        have hne : liftIdx β ≠ liftIdx γ := fun h ↦ by
          apply hγβ; apply Subtype.ext; funext i
          exact (congrFun (congrArg Subtype.val h) (i, 0)).symm
        rw [Pi.single_eq_of_ne hne, smul_zero]
      · intro h; exact absurd (Finset.mem_univ β) h
    rw [← hlhs, map_zero, Pi.zero_apply]
    exact h0
  have hcard_fix : Fintype.card Fix = Fintype.card (MonIdxTrunc (Fin w) p b) := by
    refine Fintype.card_congr
      { toFun := fun ⟨α, hα⟩ ↦ ⟨fun i ↦ α.1 (i, 0), by
          have hsum := α.2
          rw [Fintype.sum_prod_type] at hsum
          have hrow : ∀ i : Fin w, ∑ t : ZMod p, (α.1 (i, t)).1 = p * (α.1 (i, 0)).1 := fun i ↦ by
            simp_rw [(monTruncShiftPerm_fix_iff p w (p * b) α).mp hα i, Finset.sum_const,
              Finset.card_univ, ZMod.card, smul_eq_mul]
          simp_rw [hrow, ← Finset.mul_sum] at hsum
          exact Nat.eq_of_mul_eq_mul_left hp.pos hsum⟩
        invFun := fun β ↦ ⟨⟨fun x ↦ β.1 x.1, by
          rw [Fintype.sum_prod_type]
          simp [Finset.sum_const, ZMod.card, ← Finset.mul_sum, β.2]⟩, Subtype.ext rfl⟩
        left_inv := fun ⟨α, hα⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun ⟨i, t⟩ ↦
          ((monTruncShiftPerm_fix_iff p w (p * b) α).mp hα i t).symm
        right_inv := fun _ ↦ rfl }
  have hdim_eq : finrank K (TruncSym K p (Fin w → K) b) =
      finrank K (BottomLayer (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1) 1) := by
    rw [hbl_all, hcard_fix, finrank_truncSym_eq p b (Pi.basisFun K (Fin w))]
  let eψ : TruncSym K p (Fin w → K) b ≃ₗ[K]
      BottomLayer (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1) 1 :=
    LinearEquiv.ofBijective ψ
      ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hψ_inj⟩
  have hψ_map : ∀ z, eψ (truncSymMap p b (jordanBlock K w) z) =
      bottomLayerMap (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1)
        (truncSymMap p (p * b) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))))
        hcomm_N_a 1 (eψ z) := fun z ↦ by
    apply bottomLayerHom_truncSym_subtype_injective p (permOp K (cycShiftPerm w p)) (p * b) 1
    have heψ_eq : ∀ u, eψ u = ψ u := fun _ ↦ rfl
    rw [heψ_eq, heψ_eq]
    have hL : bottomLayerHom (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1)
        ((TruncAlg.map (p := p) (permOp K (cycShiftPerm w p))).toLinearMap - 1)
        (TruncSym K p (Fin w × ZMod p → K) (p * b)).subtype
        (truncSym_subtype_comm_sub_one p (permOp K (cycShiftPerm w p)) (p * b)) 1
        (ψ (truncSymMap p b (jordanBlock K w) z)) =
      Submodule.Quotient.mk ⟨Φ_raw (TruncAlg.map (p := p) (jordanBlock K w) z.1),
        mem_layerNum_one (by
          rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply,
            hΦ_raw_P, sub_self])⟩ :=
      congrArg Submodule.Quotient.mk (Subtype.ext (by
        change Φ_raw (truncSymMap p b (jordanBlock K w) z).1 = _
        rw [truncSymMap_coe]))
    have hR : bottomLayerHom (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1)
        ((TruncAlg.map (p := p) (permOp K (cycShiftPerm w p))).toLinearMap - 1)
        (TruncSym K p (Fin w × ZMod p → K) (p * b)).subtype
        (truncSym_subtype_comm_sub_one p (permOp K (cycShiftPerm w p)) (p * b)) 1
        (bottomLayerMap (truncSymMap p (p * b) (permOp K (cycShiftPerm w p)) - 1)
          (truncSymMap p (p * b) (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))))
          hcomm_N_a 1 (ψ z)) =
      Submodule.Quotient.mk ⟨TruncAlg.map (p := p)
          (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))) (Φ_raw z.1),
        mem_layerNum_one (by
          have hP_xN : ∀ u,
              TruncAlg.map (p := p)
                  (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))
                  (TruncAlg.map (p := p) (permOp K (cycShiftPerm w p)) u) =
                TruncAlg.map (p := p) (permOp K (cycShiftPerm w p))
                  (TruncAlg.map (p := p)
                    (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))) u) := fun u ↦ by
            rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
            congr 2; apply LinearMap.ext; intro v
            have h := LinearMap.congr_fun hcomm_N.eq v
            simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
              map_sub] at h
            exact sub_left_inj.mp h.symm
          rw [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, ← hP_xN,
            hΦ_raw_P z.1, sub_self])⟩ :=
      congrArg Submodule.Quotient.mk (Subtype.ext (by
        change (truncSymMap p (p * b)
          (prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K)))
          ⟨Φ_raw z.1, hΦ_raw_deg z.2⟩).1 = _
        rw [truncSymMap_coe]))
    exact hL.trans ((hΦ_eq_layer z.1).symm.trans hR.symm)
  exact (blockCount_conj' _ _ eψ hψ_map d).symm

/-- **Exact `c = p` `P`-layer formula for `TruncSym`** (valid over ANY field `K` of prime
characteristic `p`, ALL `w`, and ALL degrees `a`):
for `M = J_w ⊠ J_p^P`, every non-free `P`-layer `F_{c'}(T^a M)` (`1 ≤ c' ≤ p - 1`) has exact
`x`-Jordan block counts: `0` for `2 ≤ c' ≤ p - 1`, and at `c' = 1`: `0` when `¬ p ∣ a` and
`blockCount (truncSymMap p (a / p) (jordanBlock K w)) d` when `p ∣ a`. -/
theorem blockCount_bottomLayer_truncSym_jordanBlock_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    (w a : ℕ)
    (hcomm : Commute (LinearMap.lTensor (Fin w → K) (shift K p))
      (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap
        (truncSymMap p a (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
        (truncSymMap p a (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
        (commute_truncSymMap_diff hcomm a) c') d =
      if c' = 1 ∧ p ∣ a then blockCount (truncSymMap p (a / p) (jordanBlock K w)) d else 0 := by
  classical
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let X := Fin w × ZMod p
  let σ : Equiv.Perm X := cycShiftPerm w p
  let P_lin : Module.End K (X → K) := permOp K σ
  let xN : Module.End K (X → K) := prodFunOp (jordanBlock K w) (1 : Module.End K (ZMod p → K))
  have hP_eq : P_lin = prodFunOp (1 : Module.End K (Fin w → K)) (cycOp K p) := by
    apply LinearMap.ext; intro u; funext ⟨i, t⟩
    simp only [P_lin, permOp, prodFunOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply,
      cycOp]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single (t - 1)]
      · simp [σ, cycShiftPerm]
      · intro s _ hs; simp [Pi.single_eq_of_ne (Ne.symm hs)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      refine Finset.sum_eq_zero fun s _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro h; exact absurd (Finset.mem_univ _) h
  let eFinP : (Fin p → K) ≃ₗ[K] (Fin (p ^ 1) → K) :=
    LinearEquiv.funCongrLeft K K (finCongr (pow_one p))
  let eCyc : (Fin p → K) ≃ₗ[K] (ZMod p → K) :=
    eFinP.trans ((cycOpEquiv K p 1).trans
      (LinearEquiv.funCongrLeft K K (Equiv.cast (congrArg ZMod (pow_one p))).symm))
  have heCyc_map : ∀ v : Fin p → K, eCyc (jordanBlock K p v) = cycOp K p (eCyc v) := by
    intro v
    have h1 : ∀ u : Fin p → K, eFinP (jordanBlock K p u) = jordanBlock K (p ^ 1) (eFinP u) := by
      intro u; funext i
      simp only [eFinP, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
        jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
        shift, LinearMap.pi_apply, finCongr_apply]
      congr 1
      split_ifs with h1 h2 h2
      · simp only [LinearMap.proj_apply]; congr 1
      · exfalso; exact h2 (by simpa [pow_one] using h1)
      · exfalso; exact h1 (by simpa [pow_one] using h2)
      · rfl
    have h2 := cycOpEquiv_map (K := K) p 1 (eFinP v)
    rw [← h1 v] at h2
    have hcast_aux : ∀ {m : ℕ} (hm : m = p) (u : ZMod m → K),
        (LinearEquiv.funCongrLeft K K (Equiv.cast (congrArg ZMod hm)).symm) (cycOp K m u) =
        cycOp K p ((LinearEquiv.funCongrLeft K K (Equiv.cast (congrArg ZMod hm)).symm) u) := by
      rintro _ rfl _; rfl
    change (LinearEquiv.funCongrLeft K K (Equiv.cast (congrArg ZMod (pow_one p))).symm)
        (cycOpEquiv K p 1 (eFinP (jordanBlock K p v))) = _
    rw [h2, hcast_aux (pow_one p)]
    rfl
  let eSpace : ((Fin w → K) ⊗[K] (Fin p → K)) ≃ₗ[K] (X → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) eCyc).trans
      (prodFunEquivTensor K (Fin w) (ZMod p)).symm
  have heSpace_P : ∀ z, eSpace ((1 + LinearMap.lTensor (Fin w → K) (shift K p)) z) =
      P_lin (eSpace z) := fun z ↦ by
    apply (prodFunEquivTensor K (Fin w) (ZMod p)).injective
    rw [hP_eq, prodFunEquivTensor_map]
    simp only [eSpace, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.lTensor_tmul,
        map_add, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.map_tmul]
      rw [← TensorProduct.tmul_add, ← map_add, ← heCyc_map]
      simp [jordanBlock]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]
  have heSpace_x : ∀ z, eSpace (LinearMap.rTensor (Fin p → K) (jordanBlock K w) z) =
      xN (eSpace z) := fun z ↦ by
    apply (prodFunEquivTensor K (Fin w) (ZMod p)).injective
    rw [prodFunEquivTensor_map]
    simp only [eSpace, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp
    | add x y hx hy => simp [map_add, hx, hy]
  have hcomm_N : Commute (P_lin - 1) xN := by
    apply LinearMap.ext; intro u
    have h1 := heSpace_P (eSpace.symm u)
    have h2 := heSpace_x (eSpace.symm u)
    have hc := LinearMap.congr_fun hcomm.eq (eSpace.symm u)
    have hP_sub : ∀ z, eSpace (LinearMap.lTensor (Fin w → K) (shift K p) z) =
        (P_lin - 1) (eSpace z) := fun z ↦ by
      have := heSpace_P z
      simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at this
      simp only [LinearMap.sub_apply, Module.End.one_apply]
      exact eq_sub_of_add_eq' this
    simp only [Module.End.mul_apply] at hc ⊢
    rw [← eSpace.apply_symm_apply u, ← hP_sub, ← heSpace_x, ← heSpace_x, ← hP_sub, hc]
  have hcomm_N_a : Commute (truncSymMap p a P_lin - 1) (truncSymMap p a xN) := by
    have h1 := commute_truncSymMap_diff (p := p) hcomm_N a
    rwa [add_sub_cancel] at h1
  have hconj_space :
      blockCount (bottomLayerMap
          (truncSymMap p a (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
          (truncSymMap p a (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
          (commute_truncSymMap_diff hcomm a) c') d =
      blockCount (bottomLayerMap (truncSymMap p a P_lin - 1) (truncSymMap p a xN)
          hcomm_N_a c') d := by
    let eT := truncSymMapLinearEquiv p a eSpace
    have heT_D : ∀ z, eT ((truncSymMap p a (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1) z) =
        (truncSymMap p a P_lin - 1) (eT z) := fun z ↦ by
      apply Subtype.ext
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub,
        truncSymMap_coe, eT, truncSymMapLinearEquiv_coe]
      congr 1
      rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      congr 2; apply LinearMap.ext; exact heSpace_P
    have heT_x : ∀ z, eT (truncSymMap p a (LinearMap.rTensor (Fin p → K) (jordanBlock K w)) z) =
        truncSymMap p a xN (eT z) := fun z ↦ by
      apply Subtype.ext
      simp only [eT, truncSymMapLinearEquiv_coe, truncSymMap_coe]
      rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
      congr 2; apply LinearMap.ext; exact heSpace_x
    exact blockCount_conj' _ _ (bottomLayerEquiv _ _ eT heT_D c')
      (bottomLayerEquiv_map _ _ eT heT_D heT_x c') d
  rw [hconj_space]
  let bX := Pi.basisFun K X
  let eCoord := truncSymCoordEquiv p a bX
  have heCoord_P : ∀ z, eCoord (truncSymMap p a P_lin z) =
      permOp K (monTruncShiftPerm w p a) (eCoord z) :=
    truncSymCoordEquiv_permOp_cycShift p w a
  let σ_a := monTruncShiftPerm w p a
  let Fix := {α : MonIdxTrunc X p a // σ_a α = α}
  let NonFix := {α : MonIdxTrunc X p a // σ_a α ≠ α}
  let σNF : Equiv.Perm NonFix :=
    { toFun := fun ⟨α, hα⟩ ↦ ⟨σ_a α, fun h ↦ hα (σ_a.injective h)⟩
      invFun := fun ⟨α, hα⟩ ↦ ⟨σ_a.symm α, fun h ↦ hα (by
        have := congrArg σ_a h; simpa using this)⟩
      left_inv := fun ⟨α, _⟩ ↦ Subtype.ext (σ_a.symm_apply_apply α)
      right_inv := fun ⟨α, _⟩ ↦ Subtype.ext (σ_a.apply_symm_apply α) }
  have hσNF_p : σNF ^ p = 1 := by
    have hpow : ∀ t (u : NonFix), ((σNF ^ t) u).1 = (σ_a ^ t) u.1 := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t ih => intro u; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, ← ih]; rfl
    ext u; rw [hpow, monTruncShiftPerm_pow_self]; rfl
  have hNF_free : ∀ c, c ≠ p → blockCount (permOp K σNF) c = 0 := fun c hcp' ↦ by
    have hnofix : ∀ u : NonFix, σNF u ≠ u := fun ⟨α, hα⟩ h ↦ hα (congrArg Subtype.val h)
    have hmp := blockCount_monomial_perm (K := K) p 1 σNF
      (by rw [pow_one]; exact hσNF_p)
      (permOp K σNF)
      (by
        rw [pow_one, permOp_pow, hσNF_p]
        apply LinearMap.ext; intro v; funext x; rfl)
      (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
      (fun u ↦ by rw [one_smul]; exact permOp_single _ u 1)
      (fun _ _ ↦ rfl)
      (fun u ↦ Or.inl fun t ht hstab ↦ hnofix u <| Subtype.ext <| by
        have hpow : ∀ m (v : NonFix), ((σNF ^ m) v).1 = (σ_a ^ m) v.1 := fun m ↦ by
          induction m with
          | zero => intro _; rfl
          | succ m ih => intro v; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
              Equiv.Perm.mul_apply, ← ih]; rfl
        have h1 : (σ_a ^ t.1) u.1 = u.1 := by
          rw [← hpow]; exact congrArg Subtype.val hstab
        exact monTruncShiftPerm_stab_eq p w a ht (by simpa [pow_one] using t.2) u.1 h1) c
    by_cases hc1' : c = 1
    · subst hc1'
      have hcard0 : (Finset.univ.filter fun u : NonFix ↦ σNF u = u).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ ↦ hnofix u)
      rw [hmp.2 (by rw [pow_one]; exact hp.one_lt), hcard0]
    · exact hmp.1 hc1' (by simpa [pow_one] using hcp')
  let eSplit : (MonIdxTrunc X p a → K) ≃ₗ[K] ((Fix → K) × (NonFix → K)) :=
    { toFun := fun f ↦ (fun α ↦ f α.1, fun α ↦ f α.1)
      invFun := fun fg α ↦ if h : σ_a α = α then fg.1 ⟨α, h⟩ else fg.2 ⟨α, h⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun α ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext (funext fun ⟨α, h⟩ ↦ by simp [h])
        (funext fun ⟨α, h⟩ ↦ by simp [h]) }
  have heSplit_P : ∀ f, eSplit (permOp K σ_a f) =
      LinearMap.prodMap (1 : Module.End K (Fix → K)) (permOp K σNF) (eSplit f) := fun f ↦ by
    refine Prod.ext (funext fun ⟨α, hα⟩ ↦ ?_) (funext fun ⟨α, hα⟩ ↦ ?_)
    · change f (σ_a.symm α) = f α
      rw [show σ_a.symm α = α from by rw [Equiv.symm_apply_eq]; exact hα.symm]
    · rfl
  have hfin_NF : ∀ c, 1 ≤ c → c ≤ p - 1 → finrank K (BottomLayer (permOp K σNF - 1) c) = 0 :=
    fun c hc1' hcp' ↦ by
      rw [finrank_bottomLayer_eq_blockCount _ hc1', hNF_free c (by omega)]
  have hfin_Fix : ∀ c, 2 ≤ c → finrank K (BottomLayer (0 : Module.End K (Fix → K)) c) = 0 :=
    fun c hc2 ↦ by
      have hbl := finrank_bottomLayer_eq_blockCount (K := K) (u := (1 : Module.End K (Fix → K)))
        (by omega : 1 ≤ c)
      rw [sub_self] at hbl
      rw [hbl, blockCount_one]; simp [show c ≠ 1 by omega]
  have hbl_all : finrank K (BottomLayer (truncSymMap p a P_lin - 1) c') =
      if c' = 1 then Fintype.card Fix else 0 := by
    have heD_all : ∀ z, (eCoord.trans eSplit) ((truncSymMap p a P_lin - 1) z) =
        LinearMap.prodMap (0 : Module.End K (Fix → K)) (permOp K σNF - 1)
          ((eCoord.trans eSplit) z) := fun z ↦ by
      simp only [LinearEquiv.trans_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
        heCoord_P]
      have hs := heSplit_P (eCoord z)
      change eSplit (permOp K σ_a (eCoord z)) - eSplit (eCoord z) = _
      rw [hs]
      ext <;> simp
    have hconj := (bottomLayerEquiv _ _ (eCoord.trans eSplit) heD_all c').finrank_eq
    have hprod_fin : finrank K (BottomLayer (LinearMap.prodMap (0 : Module.End K (Fix → K))
        (permOp K σNF - 1)) c') =
        finrank K (BottomLayer (0 : Module.End K (Fix → K)) c') +
        finrank K (BottomLayer (permOp K σNF - 1) c') := by
      have h1 := finrank_bottomLayer_eq_blockCount
        (LinearMap.prodMap (1 : Module.End K (Fix → K)) (permOp K σNF)) hc1
      have hsub : LinearMap.prodMap (1 : Module.End K (Fix → K)) (permOp K σNF) - 1 =
          LinearMap.prodMap 0 (permOp K σNF - 1) := by
        apply LinearMap.ext; rintro ⟨_, _⟩; ext <;> simp
      rw [hsub] at h1
      rw [h1, blockCount_prodMap, ← finrank_bottomLayer_eq_blockCount _ hc1,
        ← finrank_bottomLayer_eq_blockCount _ hc1, sub_self]
    rw [hconj, hprod_fin, hfin_NF c' hc1 hcp, add_zero]
    by_cases hc1' : c' = 1
    · subst hc1'
      have hbl := finrank_bottomLayer_eq_blockCount (K := K)
        (u := (1 : Module.End K (Fix → K))) le_rfl
      rw [sub_self] at hbl
      simp only [↓reduceIte, hbl, blockCount_one, Module.finrank_fintype_fun_eq_card]
    · simp only [hc1', ↓reduceIte, hfin_Fix c' (by omega)]
  by_cases hcond : c' = 1 ∧ p ∣ a
  · rcases hcond with ⟨rfl, ⟨b, rfl⟩⟩
    simp only [true_and, dvd_mul_right, ↓reduceIte]
    rw [Nat.mul_div_cancel_left b hp.pos]
    exact blockCount_bottomLayer_truncSym_cycShift_one_mul p w b d hcomm_N hcomm_N_a
      (by simpa only [↓reduceIte] using hbl_all)
  · simp only [hcond, ↓reduceIte]
    have hfin0 : finrank K (BottomLayer (truncSymMap p a P_lin - 1) c') = 0 := by
      rw [hbl_all]
      by_cases hc1' : c' = 1
      · subst hc1'
        simp only [↓reduceIte]
        have hndvd : ¬ p ∣ a := fun hd ↦ hcond ⟨rfl, hd⟩
        refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨α, hα⟩ ↦ hndvd ?_⟩
        have hsum := α.2
        rw [Fintype.sum_prod_type] at hsum
        have hrow : ∀ i : Fin w, ∑ t : ZMod p, (α.1 (i, t)).1 = p * (α.1 (i, 0)).1 := fun i ↦ by
          simp_rw [(monTruncShiftPerm_fix_iff p w a α).mp hα i, Finset.sum_const,
            Finset.card_univ, ZMod.card, smul_eq_mul]
        simp_rw [hrow, ← Finset.mul_sum] at hsum
        exact ⟨∑ i : Fin w, (α.1 (i, 0)).1, hsum.symm⟩
      · simp only [hc1', ↓reduceIte]
    have _ : Subsingleton (BottomLayer (truncSymMap p a P_lin - 1) c') :=
      Module.finrank_zero_iff.mp hfin0
    exact blockCount_of_subsingleton _ d

/-- `c = p`: `HasLayerParity` on `T^a(J_w ⊠ J_p^P)` from `HasParity` on `T^{a / p}(J_w)`
(for ALL odd primes `p`, ALL `w`, ALL degrees `a`). -/
theorem hasLayerParity_truncSym_tensor_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (w a : ℕ)
    (hP : p ∣ a → HasParity p (truncSymMap p (a / p) (jordanBlock K w))
      (((a / p) * (w - 1) + 1 : ℕ) : ZMod 2)) :
    HasLayerParity p
      (truncSymMap p a (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
      (truncSymMap p a (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock w p) a)
      ((a : ZMod 2) * ((w + p : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  have hp_zmod : (p : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hp_odd; rw [ht]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  intro c' hc1 hcp d hd hne
  rw [blockCount_bottomLayer_truncSym_jordanBlock_prime p w a
    (commute_tensor_jordanBlock w p) hc1 hcp d] at hne
  by_cases hcond : c' = 1 ∧ p ∣ a
  · rcases hcond with ⟨rfl, hpa⟩
    simp only [true_and, hpa, ↓reduceIte] at hne
    have hres := hP hpa d hd hne
    rw [hres]
    rcases hpa with ⟨b, rfl⟩
    rw [Nat.mul_div_cancel_left b hp.pos] at hne ⊢
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    by_cases hw0 : w = 0
    · subst hw0
      by_cases hb0 : b = 0
      · subst hb0; simp [h2]
      · have : Subsingleton (TruncSym K p (Fin 0 → K) b) :=
          subsingleton_truncSym_of_gt p (by rw [finrank_fin_fun]; omega)
        exact absurd (blockCount_of_subsingleton _ d) hne
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one,
        Nat.cast_mul, hp_zmod, one_mul, Nat.cast_add, hp_zmod]
      have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
      simp only [sub_eq_add_neg, hneg]
      calc (b : ZMod 2) * ((w : ZMod 2) + 1) + 1
          = (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 + (1 + 1) := by rw [h2, add_zero]
        _ = (b : ZMod 2) * ((w : ZMod 2) + 1) + 1 + 1 + 1 := by ring
  · simp only [hcond, ↓reduceIte] at hne; exact absurd rfl hne

private lemma finrank_eq_blockCount_of_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} (hf : f = 1) :
    finrank K V = blockCount f 1 := by
  rw [hf, blockCount_one]; simp

/-- Specialized `w = 1, c = p` dimension formula (all primes `p`, all degrees `a`):
`F_{c'}(T^a(J_p^P))` has `finrank = 0` for `2 ≤ c' ≤ p - 1`, and at `c' = 1` has `finrank = 1`
when `p ∣ a` and `a / p < p`, and `0` otherwise. -/
theorem finrank_bottomLayer_truncSym_shift_prime (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ)
    {c' : ℕ} (hc1 : 1 ≤ c') (hcp : c' ≤ p - 1) :
    finrank K (BottomLayer (truncSymMap p a (1 + shift K p) - 1) c') =
      if c' = 1 ∧ p ∣ a ∧ a / p < p then 1 else 0 := by
  have hp : p.Prime := Fact.out
  let e1 : ((Fin 1 → K) ⊗[K] (Fin p → K)) ≃ₗ[K] (Fin p → K) :=
    (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K) (LinearEquiv.refl K _)).trans
      (TensorProduct.lid K (Fin p → K))
  have he1_D : ∀ z, e1 (LinearMap.lTensor (Fin 1 → K) (shift K p) z) = shift K p (e1 z) :=
    fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v => simp [e1, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hT_D : ∀ z, truncSymMapLinearEquiv p a e1
      ((truncSymMap p a (1 + LinearMap.lTensor (Fin 1 → K) (shift K p)) - 1) z) =
      (truncSymMap p a (1 + shift K p) - 1) (truncSymMapLinearEquiv p a e1 z) := fun z ↦ by
    apply Subtype.ext
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, truncSymMapLinearEquiv_coe,
      Submodule.coe_sub, truncSymMap_coe]
    congr 1
    rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]
    congr 2
    apply LinearMap.ext; intro v
    simp [he1_D]
  rw [← (bottomLayerEquiv _ _ (truncSymMapLinearEquiv p a e1) hT_D c').finrank_eq]
  have h1x : LinearMap.rTensor (Fin p → K) (jordanBlock K 1) = 1 := by
    apply TensorProduct.ext'; intro u v
    have hjb1 : jordanBlock K 1 = 1 := by
      apply LinearMap.ext; intro w; funext i; fin_cases i; simp [jordanBlock, shift]
    rw [hjb1]; simp
  have hbl_one : bottomLayerMap
      (truncSymMap p a (1 + LinearMap.lTensor (Fin 1 → K) (shift K p)) - 1)
      (truncSymMap p a (LinearMap.rTensor (Fin p → K) (jordanBlock K 1)))
      (commute_truncSymMap_diff (commute_tensor_jordanBlock 1 p) a) c' = 1 := by
    apply LinearMap.ext; intro z
    induction z using Submodule.Quotient.induction_on with
    | H u =>
      rw [bottomLayerMap_mkQ, Module.End.one_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp [h1x, truncSymMap_one]))
  have hbc1 : finrank K (BottomLayer
      (truncSymMap p a (1 + LinearMap.lTensor (Fin 1 → K) (shift K p)) - 1) c') =
      blockCount (bottomLayerMap
        (truncSymMap p a (1 + LinearMap.lTensor (Fin 1 → K) (shift K p)) - 1)
        (truncSymMap p a (LinearMap.rTensor (Fin p → K) (jordanBlock K 1)))
        (commute_truncSymMap_diff (commute_tensor_jordanBlock 1 p) a) c') 1 :=
    finrank_eq_blockCount_of_eq_one hbl_one
  rw [hbc1, blockCount_bottomLayer_truncSym_jordanBlock_prime p 1 a
    (commute_tensor_jordanBlock 1 p) hc1 hcp 1]
  have hjb1 : jordanBlock K 1 = 1 := by
    apply LinearMap.ext; intro w; funext i; fin_cases i; simp [jordanBlock, shift]
  rw [hjb1, truncSymMap_one, blockCount_one]
  simp only [↓reduceIte, finrank_truncSym_eq p (a / p) (Pi.basisFun K (Fin 1))]
  by_cases h1 : c' = 1 ∧ p ∣ a
  · simp only [h1, ↓reduceIte, true_and]
    by_cases hlt : a / p < p
    · simp only [hlt, ↓reduceIte]
      have hcard : Fintype.card (MonIdxTrunc (Fin 1) p (a / p)) = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ ⟨a / p, hlt⟩, by simp⟩, fun α ↦ ?_⟩
        apply Subtype.ext; funext i; fin_cases i; apply Fin.ext
        simpa using α.2
      exact hcard
    · simp only [hlt, ↓reduceIte]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun α ↦ hlt ?_⟩
      have h0 : (α.1 0).1 = a / p := by simpa using α.2
      rw [← h0]; exact (α.1 0).2
  · have h1' : ¬ (c' = 1 ∧ p ∣ a ∧ a / p < p) := fun h ↦ h1 ⟨h.1, h.2.1⟩
    simp only [h1, h1', ↓reduceIte]

end TruncSymBaseLayers

end OddPJordan
