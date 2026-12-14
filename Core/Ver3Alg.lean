/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.UnipBilinLayer
import ForMathlib.RingTheory.GradedAlgebra.DegreeOps

/-!
# `Ver₃` Associative Super-Algebra Functor

For any commutative ring `R` of characteristic `3`, any `R`-algebra `A`, and any `R`-algebra
endomorphism `P : A →ₐ[R] A`, the pair `Ver3Alg R P` of `BottomLayer (P - 1) 0` (even part)
and `BottomLayer (P - 1) 1` (odd part) carries a canonical associative `R`-algebra structure
(`Ring`, `Algebra R`), functorial `Ver3Alg.map`, pointwise Koszul-signed odd commutativity
`Ver3Alg.odd_mul_comm_of_signed` (usable on graded-commutative algebras such as
`ExteriorAlgebra`), odd nilpotency `Ver3Alg.odd_sq_zero`, and even centrality
`Ver3Alg.even_mul_comm_of_comm`.
-/

open LinearMap Module Module.End

namespace Core

/-- In any commutative ring of characteristic `3`, `2` is a unit (`2 * 2 = 1`). -/
theorem isUnit_two_of_char3 (R : Type*) [CommRing R] [CharP R 3] : IsUnit (2 : R) :=
  isUnit_iff_exists_inv.mpr ⟨2, by
    have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
    linear_combination h3⟩

/-- The `Ver₃` super-algebra carrier `(BottomLayer (P - 1) 0, BottomLayer (P - 1) 1)` attached to
an algebra endomorphism `P : A →ₐ[R] A`. -/
@[ext]
structure Ver3Alg (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (P : A →ₐ[R] A) where
  even : BottomLayer (P.toLinearMap - 1) 0
  odd : BottomLayer (P.toLinearMap - 1) 1

namespace Ver3Alg

section ModuleStruct

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {P : A →ₐ[R] A}

instance : Zero (Ver3Alg R P) := ⟨⟨0, 0⟩⟩
instance : Add (Ver3Alg R P) := ⟨fun x y => ⟨x.even + y.even, x.odd + y.odd⟩⟩
instance : Neg (Ver3Alg R P) := ⟨fun x => ⟨-x.even, -x.odd⟩⟩
instance : Sub (Ver3Alg R P) := ⟨fun x y => ⟨x.even - y.even, x.odd - y.odd⟩⟩
instance : SMul R (Ver3Alg R P) := ⟨fun r x => ⟨r • x.even, r • x.odd⟩⟩

@[simp] theorem zero_even : (0 : Ver3Alg R P).even = 0 := rfl
@[simp] theorem zero_odd : (0 : Ver3Alg R P).odd = 0 := rfl
@[simp] theorem add_even (x y : Ver3Alg R P) : (x + y).even = x.even + y.even := rfl
@[simp] theorem add_odd (x y : Ver3Alg R P) : (x + y).odd = x.odd + y.odd := rfl
@[simp] theorem neg_even (x : Ver3Alg R P) : (-x).even = -x.even := rfl
@[simp] theorem neg_odd (x : Ver3Alg R P) : (-x).odd = -x.odd := rfl
@[simp] theorem sub_even (x y : Ver3Alg R P) : (x - y).even = x.even - y.even := rfl
@[simp] theorem sub_odd (x y : Ver3Alg R P) : (x - y).odd = x.odd - y.odd := rfl
@[simp] theorem smul_even (r : R) (x : Ver3Alg R P) : (r • x).even = r • x.even := rfl
@[simp] theorem smul_odd (r : R) (x : Ver3Alg R P) : (r • x).odd = r • x.odd := rfl

instance : AddCommGroup (Ver3Alg R P) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module R (Ver3Alg R P) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _

end ModuleStruct

section RingStruct

variable {R : Type*} [CommRing R] [CharP R 3] {A : Type*} [Ring A] [Algebra R A] {P : A →ₐ[R] A}

omit [CharP R 3] in
private theorem algMul_right_zero_eq_left (hu : IsUnit ((0 + 1 : ℕ) : R))
    (x y : BottomLayer (P.toLinearMap - 1) 0) :
    unipBilinRight (LinearMap.mul R A) (IsUnipBilin.algMul P) 0 hu x y =
      unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 0 hu x y :=
  Quotient.inductionOn₂ x y fun _ _ => rfl

/-- The multiplicative identity in `Ver3Alg R P`, represented by `1 ∈ A` in the even layer. -/
noncomputable def oneElem : Ver3Alg R P :=
  ⟨Submodule.Quotient.mk ⟨(1 : A),
      LinearMap.mem_ker.mpr (by simp [LinearMap.sub_apply, map_one]), ⟨1, by simp⟩⟩, 0⟩

noncomputable instance : One (Ver3Alg R P) := ⟨oneElem⟩

noncomputable instance : Mul (Ver3Alg R P) where
  mul x y :=
    { even := unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 0 (by simp) x.even y.even +
        unipBilin11 (LinearMap.mul R A) (IsUnipBilin.algMul P) x.odd y.odd
      odd := unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 1
          (by simpa using isUnit_two_of_char3 R) x.even y.odd +
        unipBilinRight (LinearMap.mul R A) (IsUnipBilin.algMul P) 1
          (by simpa using isUnit_two_of_char3 R) x.odd y.even }

@[simp]
theorem mul_even (x y : Ver3Alg R P) :
    (x * y).even =
      unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 0 (by simp) x.even y.even +
        unipBilin11 (LinearMap.mul R A) (IsUnipBilin.algMul P) x.odd y.odd := rfl

@[simp]
theorem mul_odd (x y : Ver3Alg R P) :
    (x * y).odd =
      unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 1
          (by simpa using isUnit_two_of_char3 R) x.even y.odd +
        unipBilinRight (LinearMap.mul R A) (IsUnipBilin.algMul P) 1
          (by simpa using isUnit_two_of_char3 R) x.odd y.even := rfl

private theorem mul_assoc_aux (x y z : Ver3Alg R P) : (x * y) * z = x * (y * z) := by
  have hmul := IsUnipBilin.algMul P
  have hassoc : ∀ a b c : A, LinearMap.mul R A (LinearMap.mul R A a b) c =
      LinearMap.mul R A a (LinearMap.mul R A b c) := fun a b c => mul_assoc a b c
  have hu2 := isUnit_two_of_char3 R
  have h0 := unipBilin_assoc_zero hmul hmul hmul hmul hassoc 0 (by simp)
  have h1 := unipBilin_assoc_zero hmul hmul hmul hmul hassoc 1 (by simpa using hu2)
  have h2 := unipBilin_assoc_two_odd hmul hmul hmul hmul hassoc hu2
  have h3' : unipBilinLeft (LinearMap.mul R A) hmul 1 (by simpa using hu2)
        (unipBilin11 (LinearMap.mul R A) hmul x.odd y.odd) z.odd =
      unipBilinRight (LinearMap.mul R A) hmul 1 (by simpa using hu2)
        x.odd (unipBilin11 (LinearMap.mul R A) hmul y.odd z.odd) :=
    unipBilin_assoc_111 hmul hmul hmul hmul hassoc (CharP.cast_eq_zero R 3) x.odd y.odd z.odd
  ext
  · simp only [mul_even, mul_odd, map_add, LinearMap.add_apply]
    rw [h0.1 x.even y.even z.even, h2.1 x.even y.odd z.odd, h2.2.2 x.odd y.even z.odd,
      ← algMul_right_zero_eq_left (by simp) (unipBilin11 _ hmul x.odd y.odd) z.even,
      h2.2.1 x.odd y.odd z.even, add_add_add_comm]
    congr 1
    exact add_comm _ _
  · simp only [mul_even, mul_odd, map_add, LinearMap.add_apply]
    refine (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (h1.1 x.even y.even z.odd) h3')
      (congrArg₂ (· + ·) (h1.2.1 x.even y.odd z.even) (h1.2.2 x.odd y.even z.even))).trans ?_
    rw [add_add_add_comm]
    congr 1
    exact add_comm _ _

noncomputable instance : Ring (Ver3Alg R P) where
  one_mul x := by
    ext
    · change unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 0 (by simp)
        oneElem.even x.even + unipBilin11 _ _ 0 x.odd = x.even
      rw [map_zero, LinearMap.zero_apply, add_zero]
      exact Quotient.inductionOn x.even fun m =>
        congrArg Submodule.Quotient.mk (Subtype.ext (one_mul m.1))
    · change unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 1
          (by simpa using isUnit_two_of_char3 R) oneElem.even x.odd +
        unipBilinRight (LinearMap.mul R A) (IsUnipBilin.algMul P) 1
          (by simpa using isUnit_two_of_char3 R) 0 x.even = x.odd
      rw [map_zero, LinearMap.zero_apply, add_zero]
      exact Quotient.inductionOn x.odd fun m =>
        congrArg Submodule.Quotient.mk (Subtype.ext (one_mul m.1))
  mul_one x := by
    ext
    · change unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 0 (by simp)
        x.even oneElem.even + unipBilin11 _ _ x.odd 0 = x.even
      rw [map_zero, add_zero]
      exact Quotient.inductionOn x.even fun m =>
        congrArg Submodule.Quotient.mk (Subtype.ext (mul_one m.1))
    · change unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 1
          (by simpa using isUnit_two_of_char3 R) x.even 0 +
        unipBilinRight (LinearMap.mul R A) (IsUnipBilin.algMul P) 1
          (by simpa using isUnit_two_of_char3 R) x.odd oneElem.even = x.odd
      rw [map_zero, zero_add]
      exact Quotient.inductionOn x.odd fun m =>
        congrArg Submodule.Quotient.mk (Subtype.ext (mul_one m.1))
  left_distrib x y z := by
    ext <;> simp only [mul_even, mul_odd, add_even, add_odd, map_add] <;> exact add_add_add_comm ..
  right_distrib x y z := by
    ext <;> simp only [mul_even, mul_odd, add_even, add_odd, map_add, LinearMap.add_apply] <;>
      exact add_add_add_comm ..
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc := mul_assoc_aux

instance : IsScalarTower R (Ver3Alg R P) (Ver3Alg R P) where
  smul_assoc r x y := by ext <;> simp [map_smul, smul_add]

instance : SMulCommClass R (Ver3Alg R P) (Ver3Alg R P) where
  smul_comm r x y := by ext <;> simp [map_smul, smul_add]

noncomputable instance : Algebra R (Ver3Alg R P) :=
  Algebra.ofModule (fun r x y => smul_mul_assoc r x y) (fun r x y => mul_smul_comm r x y)

/-- Functorial algebra homomorphism `Ver3Alg R P →ₐ[R] Ver3Alg R Q` induced by an intertwining
algebra homomorphism `f : A →ₐ[R] B`. -/
noncomputable def map {B : Type*} [Ring B] [Algebra R B] {Q : B →ₐ[R] B}
    (f : A →ₐ[R] B) (hf : ∀ a, f (P a) = Q (f a)) : Ver3Alg R P →ₐ[R] Ver3Alg R Q :=
  have hfl : f.toLinearMap ∘ₗ (P.toLinearMap - 1) = (Q.toLinearMap - 1) ∘ₗ f.toLinearMap :=
    LinearMap.ext fun a => by simp [hf]
  { toFun := fun x => ⟨BottomLayer.map hfl 0 x.even, BottomLayer.map hfl 1 x.odd⟩
    map_one' := by
      ext
      · exact congrArg Submodule.Quotient.mk (Subtype.ext (map_one f))
      · exact map_zero _
    map_mul' := fun x y => by
      have hfm : ∀ a b : A, f (LinearMap.mul R A a b) = LinearMap.mul R B (f a) (f b) :=
        fun a b => map_mul f a b
      ext
      · simp only [mul_even, map_add]
        rw [unipBilinLeft_comp _ (IsUnipBilin.algMul P) (IsUnipBilin.algMul Q) hfl hfl hfl hfm
            0 (by simp),
          unipBilin11_comp _ (IsUnipBilin.algMul P) (IsUnipBilin.algMul Q) hfl hfl hfl hfm]
      · simp only [mul_odd, map_add]
        rw [unipBilinLeft_comp _ (IsUnipBilin.algMul P) (IsUnipBilin.algMul Q) hfl hfl hfl hfm
            1 (by simpa using isUnit_two_of_char3 R),
          unipBilinRight_comp _ (IsUnipBilin.algMul P) (IsUnipBilin.algMul Q) hfl hfl hfl hfm
            1 (by simpa using isUnit_two_of_char3 R)]
    map_zero' := by ext <;> exact map_zero _
    map_add' := fun _ _ => by ext <;> exact map_add _ _ _
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      ext
      · simp only [smul_even, map_smul]
        exact congrArg (r • ·) (congrArg Submodule.Quotient.mk (Subtype.ext (map_one f)))
      · simp only [smul_odd, map_smul]
        change r • BottomLayer.map hfl 1 0 = r • (0 : BottomLayer (Q.toLinearMap - 1) 1)
        simp }

/-- Pointwise Koszul-signed commutativity of odd elements in `Ver3Alg R P`: if `m, n` represent
purely odd elements with `(P - 1)`-lifts `m', n'` satisfying `m * n' = ε • (n' * m)` and
`m' * n = ε • (n * m')`, then their product acquires sign `-ε`. Works for arbitrary `[Ring A]`,
including graded-commutative algebras like `ExteriorAlgebra`. -/
theorem odd_mul_comm_of_signed (ε : R)
    {m n : ↥(ker (P.toLinearMap - 1) ⊓ range ((P.toLinearMap - 1) ^ 1))}
    {m' n' : A} (hm' : (P.toLinearMap - 1) m' = m.1) (hn' : (P.toLinearMap - 1) n' = n.1)
    (h1 : m.1 * n' = ε • (n' * m.1)) (h2 : m' * n.1 = ε • (n.1 * m')) :
    (⟨0, Submodule.Quotient.mk m⟩ : Ver3Alg R P) * ⟨0, Submodule.Quotient.mk n⟩ =
      (-ε) • ((⟨0, Submodule.Quotient.mk n⟩ : Ver3Alg R P) * ⟨0, Submodule.Quotient.mk m⟩) := by
  ext
  · simpa [mul_even] using
      unipBilin11_signed_comm (LinearMap.mul R A) (IsUnipBilin.algMul P)
        (IsUnipBilin.algMul P) ε hm' hn' h1 h2
  · simp [mul_odd]

/-- In `Ver3Alg R P` over a commutative `R`-algebra `A`, every purely odd element squares to `0`,
derived directly from `odd_mul_comm_of_signed` at `ε = 1` and `IsUnit (2 : R)`. -/
theorem odd_sq_zero {B : Type*} [CommRing B] [Algebra R B] {Q : B →ₐ[R] B}
    (x : Ver3Alg R Q) (hx : x.even = 0) : x * x = 0 := by
  rcases x with ⟨xe, xo⟩
  simp only at hx
  subst hx
  induction xo using BottomLayer.induction_on_one with | h m m' hm' =>
  let z : Ver3Alg R Q := ⟨0, Submodule.Quotient.mk m⟩
  have hanti : z * z = (-1 : R) • (z * z) :=
    odd_mul_comm_of_signed (P := Q) (1 : R) hm' hm' (by simp [mul_comm]) (by simp [mul_comm])
  have h2zero : (2 : R) • (z * z) = 0 := by
    calc (2 : R) • (z * z) = z * z + z * z := two_smul R (z * z)
      _ = z * z + (-1 : R) • (z * z) := by nth_rw 2 [hanti]
      _ = 0 := by simp
  obtain ⟨u, hu⟩ := isUnit_two_of_char3 R
  rw [← hu, ← Units.smul_def] at h2zero
  simpa using congrArg ((u⁻¹ : Rˣ) • ·) h2zero

/-- In `Ver3Alg R P` over a commutative `R`-algebra `A`, every purely even element is central. -/
theorem even_mul_comm_of_comm {B : Type*} [CommRing B] [Algebra R B] {Q : B →ₐ[R] B}
    (x y : Ver3Alg R Q) (hx : x.odd = 0) : x * y = y * x := by
  rcases x with ⟨xe, xo⟩
  simp only at hx
  subst hx
  have hmul := IsUnipBilin.algMul Q
  ext
  · simp only [mul_even, map_zero, LinearMap.zero_apply, add_zero]
    induction xe using Submodule.Quotient.induction_on with | _ m =>
    induction y.even using Submodule.Quotient.induction_on with | _ n =>
    have hc := unipBilinLeft_signed_comm (LinearMap.mul R B) hmul hmul 0 (by simp) (1 : R) m n
      (by simp [mul_comm])
    simpa only [one_smul, algMul_right_zero_eq_left] using hc
  · simp only [mul_odd, map_zero, LinearMap.zero_apply, add_zero, zero_add]
    induction xe using Submodule.Quotient.induction_on with | _ m =>
    induction y.odd using Submodule.Quotient.induction_on with | _ n =>
    simpa only [one_smul] using unipBilinLeft_signed_comm (LinearMap.mul R B) hmul hmul 1
      (by simpa using isUnit_two_of_char3 R) (1 : R) m n (by simp [mul_comm])

end RingStruct

section Graded

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {P : A →ₐ[R] A}
  {ι : Type*} (𝒜 : ι → Submodule R A) (hP : GradedAlgebra.PreservesGrading 𝒜 𝒜 P.toLinearMap)

private theorem subtype_intertwine (a : ι) :
    (𝒜 a).subtype ∘ₗ (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP a - 1) =
      (P.toLinearMap - 1) ∘ₗ (𝒜 a).subtype :=
  intertwine_sub_one_iff.mpr (LinearMap.ext fun _ => rfl)

/-- Inclusion of the degree-`a` even `BottomLayer` into `Ver3Alg R P`. -/
noncomputable def ofEvenDeg (a : ι) :
    BottomLayer (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP a - 1) 0 →ₗ[R] Ver3Alg R P :=
  { toFun := fun x => ⟨BottomLayer.map (subtype_intertwine 𝒜 hP a) 0 x, 0⟩
    map_add' := fun _ _ => by ext <;> simp
    map_smul' := fun _ _ => by ext <;> simp }

/-- Inclusion of the degree-`a` odd `BottomLayer` into `Ver3Alg R P`. -/
noncomputable def ofOddDeg (a : ι) :
    BottomLayer (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP a - 1) 1 →ₗ[R] Ver3Alg R P :=
  { toFun := fun x => ⟨0, BottomLayer.map (subtype_intertwine 𝒜 hP a) 1 x⟩
    map_add' := fun _ _ => by ext <;> simp
    map_smul' := fun _ _ => by ext <;> simp }

/-- Degree-`a` homogeneous submodule of `Ver3Alg R P`, spanned by `ofEvenDeg a` and `ofOddDeg a`. -/
noncomputable def ver3DegPiece (a : ι) : Submodule R (Ver3Alg R P) :=
  LinearMap.range (ofEvenDeg 𝒜 hP a) ⊔ LinearMap.range (ofOddDeg 𝒜 hP a)

theorem one_mem_ver3DegPiece [AddMonoid ι] [SetLike.GradedOne 𝒜] :
    (1 : Ver3Alg R P) ∈ ver3DegPiece 𝒜 hP 0 :=
  Submodule.mem_sup_left ⟨Submodule.Quotient.mk ⟨⟨(1 : A), SetLike.GradedOne.one_mem⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (by simp [map_one])),
    ⟨⟨(1 : A), SetLike.GradedOne.one_mem⟩, by simp⟩⟩, rfl⟩

/-- Bilinear homogeneous multiplication `𝒜 a →ₗ[R] 𝒜 b →ₗ[R] 𝒜 (a + b)`. -/
noncomputable def mulDegBilin [Add ι] [SetLike.GradedMul 𝒜] (a b : ι) :=
  (TensorProduct.mk R (𝒜 a) (𝒜 b)).compr₂ (GradedAlgebra.mulDeg 𝒜 a b)

/-- Homogeneous multiplication is a unipotent bilinear map for `mapDeg P - 1`. -/
theorem isUnipBilin_mulDeg [Add ι] [SetLike.GradedMul 𝒜] (a b : ι) :
    IsUnipBilin (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP a - 1)
      (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP b - 1)
      (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP (a + b) - 1) (mulDegBilin 𝒜 a b) :=
  fun x y => Subtype.ext (IsUnipBilin.algMul P x.1 y.1)

section Projections

variable [DecidableEq ι] [DirectSum.Decomposition 𝒜]

private theorem projSub_intertwine (a : ι) :
    GradedAlgebra.projSub 𝒜 a ∘ₗ (P.toLinearMap - 1) =
      (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP a - 1) ∘ₗ GradedAlgebra.projSub 𝒜 a :=
  intertwine_sub_one_iff.mpr (GradedAlgebra.mapDeg_comp_projSub 𝒜 𝒜 P.toLinearMap hP a).symm

/-- Projection from `Ver3Alg R P` to the degree-`a` even `BottomLayer`. -/
noncomputable def toEvenDeg (a : ι) :
    Ver3Alg R P →ₗ[R] BottomLayer (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP a - 1) 0 :=
  { toFun := fun x => BottomLayer.map (projSub_intertwine 𝒜 hP a) 0 x.even
    map_add' := fun _ _ => map_add _ _ _
    map_smul' := fun _ _ => map_smul _ _ _ }

/-- Projection from `Ver3Alg R P` to the degree-`a` odd `BottomLayer`. -/
noncomputable def toOddDeg (a : ι) :
    Ver3Alg R P →ₗ[R] BottomLayer (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP a - 1) 1 :=
  { toFun := fun x => BottomLayer.map (projSub_intertwine 𝒜 hP a) 1 x.odd
    map_add' := fun _ _ => map_add _ _ _
    map_smul' := fun _ _ => map_smul _ _ _ }

private theorem projSub_subtype_bottomLayer (a : ι) (k : ℕ) (x) :
    BottomLayer.map (projSub_intertwine 𝒜 hP a) k
      (BottomLayer.map (subtype_intertwine 𝒜 hP a) k x) = x :=
  Quotient.inductionOn x fun m => congrArg Submodule.Quotient.mk <| Subtype.ext <|
    GradedAlgebra.projSub_of_mem 𝒜 m.1.2

private theorem projSub_subtype_bottomLayer_ne {a b : ι} (hab : a ≠ b) (k : ℕ) (x) :
    BottomLayer.map (projSub_intertwine 𝒜 hP b) k
      (BottomLayer.map (subtype_intertwine 𝒜 hP a) k x) = 0 :=
  Quotient.inductionOn x fun m => congrArg Submodule.Quotient.mk <| Subtype.ext <|
    GradedAlgebra.projSub_of_mem_ne 𝒜 m.1.2 hab

@[simp] theorem toEvenDeg_ofEvenDeg (a : ι) (x) :
    toEvenDeg 𝒜 hP a (ofEvenDeg 𝒜 hP a x) = x := projSub_subtype_bottomLayer 𝒜 hP a 0 x

@[simp] theorem toOddDeg_ofOddDeg (a : ι) (x) :
    toOddDeg 𝒜 hP a (ofOddDeg 𝒜 hP a x) = x := projSub_subtype_bottomLayer 𝒜 hP a 1 x

@[simp] theorem toEvenDeg_ofOddDeg (a b : ι) (x) :
    toEvenDeg 𝒜 hP b (ofOddDeg 𝒜 hP a x) = 0 :=
  map_zero (BottomLayer.map (projSub_intertwine 𝒜 hP b) 0)

@[simp] theorem toOddDeg_ofEvenDeg (a b : ι) (x) :
    toOddDeg 𝒜 hP b (ofEvenDeg 𝒜 hP a x) = 0 :=
  map_zero (BottomLayer.map (projSub_intertwine 𝒜 hP b) 1)

theorem toEvenDeg_ofEvenDeg_ne {a b : ι} (hab : a ≠ b) (x) :
    toEvenDeg 𝒜 hP b (ofEvenDeg 𝒜 hP a x) = 0 := projSub_subtype_bottomLayer_ne 𝒜 hP hab 0 x

theorem toOddDeg_ofOddDeg_ne {a b : ι} (hab : a ≠ b) (x) :
    toOddDeg 𝒜 hP b (ofOddDeg 𝒜 hP a x) = 0 := projSub_subtype_bottomLayer_ne 𝒜 hP hab 1 x

theorem eq_ofEvenDeg_add_ofOddDeg {a : ι} {x : Ver3Alg R P} (hx : x ∈ ver3DegPiece 𝒜 hP a) :
    x = ofEvenDeg 𝒜 hP a (toEvenDeg 𝒜 hP a x) + ofOddDeg 𝒜 hP a (toOddDeg 𝒜 hP a x) := by
  obtain ⟨_, ⟨xe, rfl⟩, _, ⟨xo, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  simp

section MapNat

variable [CharP R 3] {B : Type*} [Ring B] [Algebra R B] {Q : B →ₐ[R] B}
  (ℬ : ι → Submodule R B) [DirectSum.Decomposition ℬ]
  (hQ : GradedAlgebra.PreservesGrading ℬ ℬ Q.toLinearMap) (f : A →ₐ[R] B)
  (hf : ∀ a, f (P a) = Q (f a)) (hfg : GradedAlgebra.PreservesGrading 𝒜 ℬ f.toLinearMap)
include hf hfg

omit [DecidableEq ι] [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] [CharP R 3] in
private theorem mapDeg_intertwine (a : ι) :
    GradedAlgebra.mapDeg 𝒜 ℬ f.toLinearMap hfg a ∘ₗ
        (GradedAlgebra.mapDeg 𝒜 𝒜 P.toLinearMap hP a - 1) =
      (GradedAlgebra.mapDeg ℬ ℬ Q.toLinearMap hQ a - 1) ∘ₗ
        GradedAlgebra.mapDeg 𝒜 ℬ f.toLinearMap hfg a :=
  intertwine_sub_one_iff.mpr (LinearMap.ext fun y => Subtype.ext (hf y.1))

omit [CharP R 3] in
private theorem toDeg_map_layer (a : ι) (k : ℕ) (x : BottomLayer (P.toLinearMap - 1) k) :
    BottomLayer.map (projSub_intertwine ℬ hQ a) k
        (BottomLayer.map (show f.toLinearMap ∘ₗ (P.toLinearMap - 1) =
          (Q.toLinearMap - 1) ∘ₗ f.toLinearMap from LinearMap.ext fun y => by simp [hf]) k x) =
      BottomLayer.map (mapDeg_intertwine 𝒜 hP ℬ hQ f hf hfg a) k
        (BottomLayer.map (projSub_intertwine 𝒜 hP a) k x) :=
  Quotient.inductionOn x fun m => congrArg Submodule.Quotient.mk <| Subtype.ext <|
    (LinearMap.congr_fun (GradedAlgebra.mapDeg_comp_projSub 𝒜 ℬ f.toLinearMap hfg a) m.1).symm

/-- Naturality of `toEvenDeg` under a grading-preserving algebra homomorphism `f`. -/
theorem toEvenDeg_map (a : ι) (x : Ver3Alg R P) :
    toEvenDeg ℬ hQ a (Ver3Alg.map f hf x) =
      BottomLayer.map (mapDeg_intertwine 𝒜 hP ℬ hQ f hf hfg a) 0 (toEvenDeg 𝒜 hP a x) :=
  toDeg_map_layer 𝒜 hP ℬ hQ f hf hfg a 0 x.even

/-- Naturality of `toOddDeg` under a grading-preserving algebra homomorphism `f`. -/
theorem toOddDeg_map (a : ι) (x : Ver3Alg R P) :
    toOddDeg ℬ hQ a (Ver3Alg.map f hf x) =
      BottomLayer.map (mapDeg_intertwine 𝒜 hP ℬ hQ f hf hfg a) 1 (toOddDeg 𝒜 hP a x) :=
  toDeg_map_layer 𝒜 hP ℬ hQ f hf hfg a 1 x.odd

end MapNat

end Projections

section CharThreeGraded

variable [CharP R 3]

theorem ofEvenDeg_mul_ofEvenDeg [Add ι] [SetLike.GradedMul 𝒜] (a b : ι) (x y) :
    ofEvenDeg 𝒜 hP a x * ofEvenDeg 𝒜 hP b y =
      ofEvenDeg 𝒜 hP (a + b)
        (unipBilinLeft (mulDegBilin 𝒜 a b) (isUnipBilin_mulDeg 𝒜 hP a b) 0 (by simp) x y) := by
  ext
  · change unipBilinLeft (LinearMap.mul R A) (IsUnipBilin.algMul P) 0 (by simp) _ _ +
      unipBilin11 _ _ 0 0 = _
    rw [map_zero, add_zero]
    exact Quotient.inductionOn₂ x y fun _ _ => rfl
  · simp [ofEvenDeg]

theorem ofEvenDeg_mul_ofOddDeg [Add ι] [SetLike.GradedMul 𝒜] (a b : ι) (x y) :
    ofEvenDeg 𝒜 hP a x * ofOddDeg 𝒜 hP b y =
      ofOddDeg 𝒜 hP (a + b) (unipBilinLeft (mulDegBilin 𝒜 a b) (isUnipBilin_mulDeg 𝒜 hP a b) 1
        (by simpa using isUnit_two_of_char3 R) x y) := by
  ext
  · simp [ofEvenDeg, ofOddDeg]
  · change unipBilinLeft _ _ 1 _ _ _ + unipBilinRight _ _ 1 _ 0 0 = _
    rw [map_zero, add_zero]
    exact Quotient.inductionOn₂ x y fun _ _ => rfl

theorem ofOddDeg_mul_ofEvenDeg [Add ι] [SetLike.GradedMul 𝒜] (a b : ι) (x y) :
    ofOddDeg 𝒜 hP a x * ofEvenDeg 𝒜 hP b y =
      ofOddDeg 𝒜 hP (a + b) (unipBilinRight (mulDegBilin 𝒜 a b) (isUnipBilin_mulDeg 𝒜 hP a b) 1
        (by simpa using isUnit_two_of_char3 R) x y) := by
  ext
  · simp [ofEvenDeg, ofOddDeg]
  · change unipBilinLeft _ _ 1 _ 0 0 + unipBilinRight _ _ 1 _ _ _ = _
    rw [map_zero, zero_add]
    exact Quotient.inductionOn₂ x y fun _ _ => rfl

theorem ofOddDeg_mul_ofOddDeg [Add ι] [SetLike.GradedMul 𝒜] (a b : ι) (x y) :
    ofOddDeg 𝒜 hP a x * ofOddDeg 𝒜 hP b y =
      ofEvenDeg 𝒜 hP (a + b)
        (unipBilin11 (mulDegBilin 𝒜 a b) (isUnipBilin_mulDeg 𝒜 hP a b) x y) := by
  ext
  · change unipBilinLeft _ _ 0 _ 0 0 + unipBilin11 _ _ _ _ = _
    rw [map_zero, zero_add]
    exact (unipBilin11_comp (mulDegBilin 𝒜 a b) (isUnipBilin_mulDeg 𝒜 hP a b)
      (IsUnipBilin.algMul P) (subtype_intertwine 𝒜 hP a) (subtype_intertwine 𝒜 hP b)
      (subtype_intertwine 𝒜 hP (a + b)) (fun _ _ => rfl) x y).symm
  · simp [ofEvenDeg, ofOddDeg]

theorem mul_mem_ver3DegPiece [Add ι] [SetLike.GradedMul 𝒜] {a b : ι} {x y : Ver3Alg R P}
    (hx : x ∈ ver3DegPiece 𝒜 hP a) (hy : y ∈ ver3DegPiece 𝒜 hP b) :
    x * y ∈ ver3DegPiece 𝒜 hP (a + b) := by
  obtain ⟨_, ⟨xe, rfl⟩, _, ⟨xo, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨_, ⟨ye, rfl⟩, _, ⟨yo, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
  rw [add_mul, mul_add, mul_add, ofEvenDeg_mul_ofEvenDeg, ofEvenDeg_mul_ofOddDeg,
    ofOddDeg_mul_ofEvenDeg, ofOddDeg_mul_ofOddDeg]
  exact add_mem (add_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ⟨_, rfl⟩))
    (add_mem (Submodule.mem_sup_right ⟨_, rfl⟩) (Submodule.mem_sup_left ⟨_, rfl⟩))

end CharThreeGraded

end Graded

end Ver3Alg

end Core
