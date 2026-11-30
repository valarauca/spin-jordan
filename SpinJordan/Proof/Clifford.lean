module

public import SpinJordan.Defs
public import Mathlib.Algebra.Central.End
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

set_option linter.style.header false

/-!
# Clifford maps in characteristic 2

General facts about the Clifford maps of `SpinJordan/Defs.lean`, used to prove
`exists_isSpinAction` and `isSpinAction_unique`. The mathematics is extend §1
(`results/sp-spin-unipotent-extend.md`, organize-archive c2ff495).

* `exists_sq_eq_of_polar_eq_zero` : over a perfect field of characteristic 2 a quadratic form with
  zero polar form is the square of a linear form.
* `finrank_cliffordAlgebra` : `dim Cl(V, q) = 2^(dim V)` in every characteristic, through
  Mathlib's `CliffordAlgebra.changeFormEquiv` and TauCeti's count of the exterior algebra.
* `exists_linearEquiv_comp_eq` : two Clifford maps for the same form, both generating the full
  endomorphism algebra of a space of dimension `2^ℓ` with `dim V = 2ℓ`, are conjugate. This is
  Mathlib's Skolem-Noether theorem for `End`, `AlgEquiv.eq_linearEquivConjAlgEquiv`.
* `IsSpinAction.exists_eq_smul` : two spin actions of the same element differ by a scalar.
* `IsSpinAction.mul`, `IsSpinAction.pow`, `IsSpinAction.smul` : spin actions compose and scale.
* `IsSpinModule.even_finrank` : `dim V` is even, by TauCeti's symplectic basis theorem.
-/

@[expose] public section

namespace SpinJordan

open Module

section Frobenius

/-- In a ring where `2 = 0`, `(a + b)^(2^n) = a^(2^n) + b^(2^n)` for commuting `a` and `b`. -/
theorem add_pow_two_pow_of_two_eq_zero {R : Type*} [Ring R] (h2 : (2 : R) = 0) {a b : R}
    (hab : Commute a b) (n : ℕ) : (a + b) ^ (2 ^ n) = a ^ (2 ^ n) + b ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, (hab.pow_pow _ _).add_sq, pow_mul, pow_mul, mul_assoc, two_mul,
      ← two_mul, h2, zero_mul, add_zero]

/-- In a ring where `2 = 0`, `(a - 1)^(2^n) = a^(2^n) - 1`. -/
theorem sub_one_pow_two_pow_of_two_eq_zero {R : Type*} [Ring R] (h2 : (2 : R) = 0) (a : R)
    (n : ℕ) : (a - 1) ^ (2 ^ n) = a ^ (2 ^ n) - 1 := by
  have hneg : ∀ x : R, -x = x := fun x ↦ by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  rw [sub_eq_add_neg, sub_eq_add_neg, add_pow_two_pow_of_two_eq_zero h2 (Commute.neg_one_right a),
    hneg, one_pow]

/-- `2 = 0` in a `K`-algebra over a field of characteristic 2. -/
theorem two_eq_zero_of_charP {K A : Type*} [Field K] [CharP K 2] [Ring A] [Algebra K A] :
    (2 : A) = 0 := by
  rw [← map_ofNat (algebraMap K A) 2, CharTwo.two_eq_zero, map_zero]

end Frobenius

section Sqrt

variable {K V : Type*} [Field K] [CharP K 2] [PerfectField K] [AddCommGroup V] [Module K V]

/-- **Square roots of Frobenius-semilinear forms.** Over a perfect field of characteristic 2 a
quadratic form `Q` with zero polar form is additive and satisfies `Q(c x) = c² Q(x)`, so its
pointwise square root is a linear form. -/
theorem exists_sq_eq_of_polar_eq_zero (Q : QuadraticForm K V)
    (hQ : ∀ x y, QuadraticMap.polar Q x y = 0) : ∃ ν : Module.Dual K V, ∀ x, ν x * ν x = Q x := by
  have : ExpChar K 2 := ExpChar.prime Nat.prime_two
  let r := (frobeniusEquiv K 2).symm
  have hr : ∀ y, r y * r y = y := fun y ↦ by
    have := frobenius_apply_frobeniusEquiv_symm K 2 y
    rwa [frobenius_def, pow_two] at this
  have hadd : ∀ x y, Q (x + y) = Q x + Q y := fun x y ↦ by
    have := hQ x y
    rw [QuadraticMap.polar] at this
    linear_combination this
  refine ⟨{ toFun := fun x ↦ r (Q x), map_add' := fun x y ↦ ?_, map_smul' := fun c x ↦ ?_ },
    fun x ↦ hr (Q x)⟩
  · rw [hadd, map_add]
  · have hc : r (c * c) = c := by
      apply (frobeniusEquiv K 2).symm_apply_eq.mpr
      rw [frobeniusEquiv_apply, frobenius_def, pow_two]
    rw [QuadraticMap.map_smul, smul_eq_mul, map_mul, hc, RingHom.id_apply, smul_eq_mul]

/-- Two quadratic forms with the same polar form differ by the square of a linear form. -/
theorem exists_sq_eq_sub_of_polarBilin_eq {Q Q' : QuadraticForm K V}
    (h : Q.polarBilin = Q'.polarBilin) : ∃ ν : Module.Dual K V, ∀ x, ν x * ν x = Q' x - Q x := by
  refine exists_sq_eq_of_polar_eq_zero (Q' - Q) fun x y ↦ ?_
  have := LinearMap.congr_fun₂ h x y
  simp only [QuadraticMap.polarBilin_apply_apply] at this
  have hsub : QuadraticMap.polar (Q' - Q) x y =
      QuadraticMap.polar Q' x y - QuadraticMap.polar Q x y := by
    simp only [QuadraticMap.polar, sub_apply]
    ring
  rw [hsub, this, sub_self]

end Sqrt

section Dimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `Cl(V, Q)` is finite-dimensional. -/
theorem finiteDimensional_cliffordAlgebra (Q : QuadraticForm K V) :
    FiniteDimensional K (CliffordAlgebra Q) := by
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (R := K) (M := V) (0 - Q)
  exact Module.Finite.equiv (CliffordAlgebra.changeFormEquiv hB).symm

/-- **`dim Cl(V, Q) = 2^(dim V)`** in every characteristic. Mathlib's `changeFormEquiv` is a linear
isomorphism `Cl(V, Q) ≅ Cl(V, 0) = Λ(V)` that needs no `Invertible 2`. -/
theorem finrank_cliffordAlgebra (Q : QuadraticForm K V) :
    finrank K (CliffordAlgebra Q) = 2 ^ finrank K V := by
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (R := K) (M := V) (0 - Q)
  rw [(CliffordAlgebra.changeFormEquiv hB).finrank_eq]
  exact TauCeti.ExteriorAlgebra.finrank_eq_two_pow

end Dimension

section Lift

variable {K V S S' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]
  [AddCommGroup S'] [Module K S']

/-- The range of the lift of a Clifford map is the subalgebra generated by its image. -/
theorem range_lift {Q : QuadraticForm K V} (Γ : V →ₗ[K] Module.End K S)
    (hsq : ∀ x, Γ x * Γ x = algebraMap K _ (Q x)) :
    (CliffordAlgebra.lift Q ⟨Γ, hsq⟩).range = Algebra.adjoin K (Set.range Γ) := by
  rw [← Algebra.map_top, ← CliffordAlgebra.adjoin_range_ι, ← Algebra.adjoin_image,
    ← Set.range_comp]
  congr 2
  funext x
  simp

/-- The lift of a Clifford map whose image generates `End S`, with `(dim S)² = 2^(dim V)`, is an
isomorphism `Cl(V, Q) ≅ End S`. -/
theorem lift_bijective [FiniteDimensional K V] [FiniteDimensional K S] {Q : QuadraticForm K V}
    (Γ : V →ₗ[K] Module.End K S) (hsq : ∀ x, Γ x * Γ x = algebraMap K _ (Q x))
    (hgen : Algebra.adjoin K (Set.range Γ) = ⊤)
    (hdim : finrank K S * finrank K S = 2 ^ finrank K V) :
    Function.Bijective (CliffordAlgebra.lift Q ⟨Γ, hsq⟩) := by
  have : FiniteDimensional K (CliffordAlgebra Q) := finiteDimensional_cliffordAlgebra Q
  have hs : Function.Surjective (CliffordAlgebra.lift Q ⟨Γ, hsq⟩) := by
    rw [← AlgHom.range_eq_top, range_lift, hgen]
  refine ⟨?_, hs⟩
  have hfin : finrank K (CliffordAlgebra Q) = finrank K (Module.End K S) := by
    rw [finrank_cliffordAlgebra, Module.finrank_linearMap, hdim]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (CliffordAlgebra.lift Q ⟨Γ, hsq⟩).toLinearMap) hfin).mpr hs

/-- **Clifford maps generating `End S` are conjugate** (Skolem-Noether). If `Γ` and `Γ'` are
Clifford maps for the same `Q` whose images generate `End S` and `End S'`, and
`(dim S)² = (dim S')² = 2^(dim V)`, then some linear isomorphism `e : S ≅ S'` has
`e ∘ Γ(x) = Γ'(x) ∘ e` for every `x`. -/
theorem exists_linearEquiv_comp_eq [FiniteDimensional K V] [FiniteDimensional K S]
    [FiniteDimensional K S'] {Q : QuadraticForm K V} (Γ : V →ₗ[K] Module.End K S)
    (Γ' : V →ₗ[K] Module.End K S') (hsq : ∀ x, Γ x * Γ x = algebraMap K _ (Q x))
    (hsq' : ∀ x, Γ' x * Γ' x = algebraMap K _ (Q x))
    (hgen : Algebra.adjoin K (Set.range Γ) = ⊤) (hgen' : Algebra.adjoin K (Set.range Γ') = ⊤)
    (hdim : finrank K S * finrank K S = 2 ^ finrank K V)
    (hdim' : finrank K S' * finrank K S' = 2 ^ finrank K V) :
    ∃ e : S ≃ₗ[K] S', ∀ x, e.toLinearMap ∘ₗ Γ x = Γ' x ∘ₗ e.toLinearMap := by
  let L := AlgEquiv.ofBijective _ (lift_bijective Γ hsq hgen hdim)
  let L' := AlgEquiv.ofBijective _ (lift_bijective Γ' hsq' hgen' hdim')
  obtain ⟨e, he⟩ := (L.symm.trans L').eq_linearEquivConjAlgEquiv
  refine ⟨e, fun x ↦ ?_⟩
  have h1 : L.symm (Γ x) = CliffordAlgebra.ι Q x :=
    L.symm_apply_eq.mpr (by simp [L])
  have h2 : (L.symm.trans L') (Γ x) = Γ' x := by
    rw [AlgEquiv.trans_apply, h1]
    simp [L']
  rw [he, LinearEquiv.conjAlgEquiv_apply] at h2
  rw [← h2]
  ext s
  simp

end Lift

section Scalar

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]

/-- An endomorphism commuting with every `Γ(x)`, where `Γ(V)` generates `End S`, is a scalar. -/
theorem exists_eq_algebraMap_of_commute {Γ : V →ₗ[K] Module.End K S}
    (hgen : Algebra.adjoin K (Set.range Γ) = ⊤) {z : Module.End K S}
    (hz : ∀ x, z * Γ x = Γ x * z) : ∃ c : K, z = algebraMap K _ c := by
  have hle : Algebra.adjoin K (Set.range Γ) ≤ Subalgebra.centralizer K {z} := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩ w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw, hz x]
  have hcen : z ∈ Subalgebra.center K (Module.End K S) := by
    rw [Subalgebra.mem_center_iff]
    intro f
    have hf : f ∈ Subalgebra.centralizer K {z} := hle (hgen ▸ Algebra.mem_top)
    exact (hf z rfl).symm
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hcen)
  exact ⟨c, hc.symm⟩

variable [CharP K 2]

/-- The shift of a spin action is forced: `μ(x)² = q(g x) + q(x)`. -/
theorem IsSpinAction.shift_sq {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S}
    (hΓ : IsSpinModule q Γ) {g : V →ₗ[K] V} {T : Module.End K S} (hT : IsUnit T)
    {μ : Module.Dual K V} (hμ : ∀ x, T * Γ x = (Γ (g x) + algebraMap K _ (μ x)) * T) (x : V) :
    μ x * μ x = q (g x) + q x := by
  have hS : Nontrivial S := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [hΓ.finrank_eq]
    positivity
  have h2 : (2 : Module.End K S) = 0 := two_eq_zero_of_charP (K := K)
  have hconj : Γ (g x) + algebraMap K _ (μ x) = T * Γ x * hT.unit⁻¹.val := by
    rw [hμ x, mul_assoc, IsUnit.mul_val_inv, mul_one]
  have hsq : (Γ (g x) + algebraMap K _ (μ x)) * (Γ (g x) + algebraMap K _ (μ x)) =
      algebraMap K _ (q x) := by
    rw [hconj]
    simp only [mul_assoc]
    rw [← mul_assoc (↑hT.unit⁻¹) T, IsUnit.val_inv_mul, one_mul, ← mul_assoc (Γ x) (Γ x),
      hΓ.sq_eq, ← mul_assoc, ← Algebra.commutes, mul_assoc, IsUnit.mul_val_inv, mul_one]
  have hexp : (Γ (g x) + algebraMap K _ (μ x)) * (Γ (g x) + algebraMap K _ (μ x)) =
      algebraMap K _ (q (g x) + μ x * μ x) := by
    have hc : algebraMap K (Module.End K S) (μ x) * Γ (g x) =
        Γ (g x) * algebraMap K _ (μ x) := Algebra.commutes _ _
    have h0 : Γ (g x) * algebraMap K (Module.End K S) (μ x) +
        Γ (g x) * algebraMap K _ (μ x) = 0 := by
      rw [← two_mul, h2, zero_mul]
    rw [add_mul, mul_add, mul_add, hΓ.sq_eq, hc, ← map_mul, map_add, add_assoc,
      ← add_assoc (Γ (g x) * _) (Γ (g x) * _), h0, zero_add]
  rw [hexp] at hsq
  have := (algebraMap K (Module.End K S)).injective hsq
  linear_combination this - q (g x) * (CharTwo.two_eq_zero (R := K))

/-- **Two spin actions of the same element differ by a nonzero scalar.** -/
theorem IsSpinAction.exists_eq_smul {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S}
    (hΓ : IsSpinModule q Γ) {g : V →ₗ[K] V} {T T' : Module.End K S} (hT : IsSpinAction Γ g T)
    (hT' : IsSpinAction Γ g T') : ∃ c : K, T' = c • T := by
  obtain ⟨hTu, μ, hμ⟩ := hT
  obtain ⟨hT'u, μ', hμ'⟩ := hT'
  have hμμ : ∀ x, μ x = μ' x := fun x ↦ by
    have h1 := IsSpinAction.shift_sq hΓ hTu hμ x
    have h2 := IsSpinAction.shift_sq hΓ hT'u hμ' x
    have h3 : (μ x - μ' x) * (μ x - μ' x) = 0 := by
      linear_combination h1 - h2 + (CharTwo.two_eq_zero (R := K)) * (μ' x * μ' x - μ x * μ' x)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp h3)
  set z := hTu.unit⁻¹.val * T' with hz
  have hcomm : ∀ x, z * Γ x = Γ x * z := fun x ↦ by
    have hinv : hTu.unit⁻¹.val * (Γ (g x) + algebraMap K _ (μ x)) = Γ x * hTu.unit⁻¹.val := by
      have := hμ x
      calc hTu.unit⁻¹.val * (Γ (g x) + algebraMap K _ (μ x))
          = hTu.unit⁻¹.val * (Γ (g x) + algebraMap K _ (μ x)) * (T * hTu.unit⁻¹.val) := by
            rw [IsUnit.mul_val_inv, mul_one]
        _ = hTu.unit⁻¹.val * (T * Γ x) * hTu.unit⁻¹.val := by
            rw [this]
            simp only [mul_assoc]
        _ = Γ x * hTu.unit⁻¹.val := by
            rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [hz, mul_assoc, hμ' x, ← hμμ x, ← mul_assoc, hinv, mul_assoc]
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_commute hΓ.adjoin_eq_top hcomm
  refine ⟨c, ?_⟩
  have : T' = T * z := by
    rw [hz, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  rw [this, hc, ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

end Scalar

section Compose

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]

/-- Spin actions compose: `T T'` is a spin action of `g h`. -/
theorem IsSpinAction.mul {Γ : V →ₗ[K] Module.End K S} {g h : V →ₗ[K] V}
    {T T' : Module.End K S} (hT : IsSpinAction Γ g T) (hT' : IsSpinAction Γ h T') :
    IsSpinAction Γ (g * h) (T * T') := by
  obtain ⟨hTu, μ, hμ⟩ := hT
  obtain ⟨hT'u, μ', hμ'⟩ := hT'
  refine ⟨hTu.mul hT'u, μ ∘ₗ h + μ', fun x ↦ ?_⟩
  have e1 : T * (algebraMap K (Module.End K S) (μ' x) * T') =
      algebraMap K _ (μ' x) * (T * T') := by
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
  rw [mul_assoc, hμ' x, add_mul, mul_add, ← mul_assoc T (Γ (h x)), hμ (h x), e1]
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    map_add, add_mul, mul_assoc]
  abel

/-- The identity is a spin action of the identity. -/
theorem isSpinAction_one (Γ : V →ₗ[K] Module.End K S) : IsSpinAction Γ 1 1 :=
  ⟨isUnit_one, 0, fun x ↦ by simp⟩

/-- Spin actions take powers: `T^n` is a spin action of `g^n`. -/
theorem IsSpinAction.pow {Γ : V →ₗ[K] Module.End K S} {g : V →ₗ[K] V} {T : Module.End K S}
    (hT : IsSpinAction Γ g T) (n : ℕ) : IsSpinAction Γ (g ^ n) (T ^ n) := by
  induction n with
  | zero => simpa using isSpinAction_one Γ
  | succ n ih => simpa [pow_succ] using ih.mul hT

/-- A nonzero multiple of a spin action is a spin action. -/
theorem IsSpinAction.smul {Γ : V →ₗ[K] Module.End K S} {g : V →ₗ[K] V} {T : Module.End K S}
    (hT : IsSpinAction Γ g T) {c : K} (hc : c ≠ 0) : IsSpinAction Γ g (c • T) := by
  obtain ⟨hTu, μ, hμ⟩ := hT
  refine ⟨?_, μ, fun x ↦ ?_⟩
  · rw [← algebraMap_smul (A := Module.End K S) c T, smul_eq_mul]
    exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap K (Module.End K S))).mul hTu
  · rw [smul_mul_assoc, hμ x, mul_smul_comm]

end Compose

section Even

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]

/-- A spin module is finite-dimensional. -/
theorem IsSpinModule.finiteDimensional {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S}
    (hΓ : IsSpinModule q Γ) : FiniteDimensional K S :=
  Module.finite_of_finrank_pos (by rw [hΓ.finrank_eq]; positivity)

variable [CharP K 2]

/-- In characteristic 2 the polar form of a quadratic form is alternating. -/
theorem polarBilin_isAlt (q : QuadraticForm K V) : LinearMap.BilinForm.IsAlt q.polarBilin :=
  fun x ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul, ← two_mul,
      CharTwo.two_eq_zero, zero_mul]

variable [FiniteDimensional K V]

/-- **The dimension of `V` is even**, since the polar form is alternating and nondegenerate.
This is TauCeti's `LinearMap.BilinForm.IsAlt.even_finrank`. -/
theorem IsSpinModule.even_finrank {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S}
    (hΓ : IsSpinModule q Γ) : Even (finrank K V) :=
  (polarBilin_isAlt q).even_finrank hΓ.nondegenerate

/-- `(dim S)² = 2^(dim V)` for a spin module. -/
theorem IsSpinModule.finrank_mul_self {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S}
    (hΓ : IsSpinModule q Γ) : finrank K S * finrank K S = 2 ^ finrank K V := by
  obtain ⟨m, hm⟩ := hΓ.even_finrank
  rw [hΓ.finrank_eq, ← pow_add, hm]
  congr 1
  omega

end Even

section Construct

variable {K V V₀ S S' : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  [AddCommGroup V₀] [Module K V₀] [AddCommGroup S] [Module K S] [AddCommGroup S'] [Module K S']

/-- In characteristic 2, `(A + c)² = A² + c²` for an endomorphism `A` and a scalar `c`. -/
theorem add_algebraMap_mul_self (A : Module.End K S) (c : K) :
    (A + algebraMap K _ c) * (A + algebraMap K _ c) = A * A + algebraMap K _ (c * c) := by
  have h2 : (2 : Module.End K S) = 0 := two_eq_zero_of_charP (K := K)
  have hc : algebraMap K (Module.End K S) c * A = A * algebraMap K _ c := Algebra.commutes _ _
  have h0 : A * algebraMap K (Module.End K S) c + A * algebraMap K _ c = 0 := by
    rw [← two_mul, h2, zero_mul]
  rw [add_mul, mul_add, mul_add, hc, ← map_mul]
  have h3 : A * A + A * algebraMap K (Module.End K S) c +
      (A * algebraMap K (Module.End K S) c + algebraMap K _ (c * c)) =
      A * A + (A * algebraMap K (Module.End K S) c + A * algebraMap K _ c) +
        algebraMap K _ (c * c) := by
    abel
  rw [h3, h0, add_zero]

/-- **Pulling back and shifting a spin module.** If `Γ₀` is a spin module for `Q₀` on `V₀`,
`φ : V ≅ V₀` and `q(x) = Q₀(φ x) + ν(x)²` for a linear form `ν`, with the polar form of `q`
nondegenerate, then `x ↦ Γ₀(φ x) + ν(x)` is a spin module for `q`. -/
theorem IsSpinModule.comp_add {Q₀ : QuadraticForm K V₀} {Γ₀ : V₀ →ₗ[K] Module.End K S}
    (hΓ₀ : IsSpinModule Q₀ Γ₀) (φ : V ≃ₗ[K] V₀) {q : QuadraticForm K V}
    (hq : q.polarBilin.Nondegenerate) (ν : Module.Dual K V)
    (hν : ∀ x, q x = Q₀ (φ x) + ν x * ν x) :
    IsSpinModule q (Γ₀ ∘ₗ φ.toLinearMap + Algebra.linearMap K _ ∘ₗ ν) where
  nondegenerate := hq
  sq_eq x := by
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, Algebra.linearMap_apply]
    rw [add_algebraMap_mul_self, hΓ₀.sq_eq, ← map_add, hν]
  finrank_eq := by rw [hΓ₀.finrank_eq, φ.finrank_eq]
  adjoin_eq_top := by
    rw [eq_top_iff, ← hΓ₀.adjoin_eq_top, Algebra.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    have h1 : Γ₀ y = (Γ₀ ∘ₗ φ.toLinearMap + Algebra.linearMap K (Module.End K S) ∘ₗ ν)
        (φ.symm y) - algebraMap K _ (ν (φ.symm y)) := by
      simp
    rw [h1]
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ _)

/-- **Existence of the spin action** (extend Prop. 1.1, up to a scalar). Over a perfect field of
characteristic 2, every surjective `g` preserving the polar form has a spin action on any spin
module. The proof applies `exists_linearEquiv_comp_eq` to `Γ` and `x ↦ Γ(g x) + μ(x)`, where
`μ(x)² = q(x) + q(g x)`. -/
theorem IsSpinModule.exists_isSpinAction [PerfectField K] [FiniteDimensional K V]
    {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S} (hΓ : IsSpinModule q Γ)
    {g : V →ₗ[K] V} (hg : ∀ x y, q.polarBilin (g x) (g y) = q.polarBilin x y)
    (hgs : Function.Surjective g) : ∃ T, IsSpinAction Γ g T := by
  have : FiniteDimensional K S := hΓ.finiteDimensional
  have hpol : (q.comp g).polarBilin = q.polarBilin := by
    ext x y
    simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using hg x y
  obtain ⟨μ, hμ⟩ := exists_sq_eq_sub_of_polarBilin_eq hpol
  set Γ' := Γ ∘ₗ g + Algebra.linearMap K _ ∘ₗ μ with hΓ'
  have hΓ'x : ∀ x, Γ' x = Γ (g x) + algebraMap K _ (μ x) := fun x ↦ rfl
  have hsq' : ∀ x, Γ' x * Γ' x = algebraMap K _ (q x) := fun x ↦ by
    rw [hΓ'x, add_algebraMap_mul_self, hΓ.sq_eq, ← map_add, hμ]
    simp
  have hgen' : Algebra.adjoin K (Set.range Γ') = ⊤ := by
    rw [eq_top_iff, ← hΓ.adjoin_eq_top, Algebra.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hgs y
    have h1 : Γ (g x) = Γ' x - algebraMap K _ (μ x) := by rw [hΓ'x]; abel
    rw [h1]
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_eq Γ Γ' hΓ.sq_eq hsq' hΓ.adjoin_eq_top hgen'
    hΓ.finrank_mul_self hΓ.finrank_mul_self
  refine ⟨e.toLinearMap, (Module.End.isUnit_iff _).mpr e.bijective, μ, fun x ↦ ?_⟩
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, he x, hΓ'x]

/-- A unipotent endomorphism of a space of characteristic 2 has order a power of 2. -/
theorem IsUnipotent.exists_pow_two_pow_eq_one {u : Module.End K V} (hu : IsUnipotent u) :
    ∃ n, u ^ (2 ^ n) = 1 := by
  obtain ⟨n, hn⟩ := hu
  refine ⟨n, ?_⟩
  have h2 : (2 : Module.End K V) = 0 := two_eq_zero_of_charP (K := K)
  have : (u - 1) ^ (2 ^ n) = 0 := pow_eq_zero_of_le (Nat.lt_two_pow_self).le hn
  rwa [sub_one_pow_two_pow_of_two_eq_zero h2, sub_eq_zero] at this

/-- **The unipotent normalization** (extend Prop. 1.1). Over an algebraically closed field of
characteristic 2, a spin action of a unipotent element has a unipotent nonzero multiple. Some
power `T^(2^n)` is a spin action of `u^(2^n) = 1`, hence a scalar `c`, and `c^(-1/2^n) T` is
unipotent. -/
theorem IsSpinAction.exists_smul_isUnipotent [IsAlgClosed K] {q : QuadraticForm K V}
    {Γ : V →ₗ[K] Module.End K S} (hΓ : IsSpinModule q Γ) {u : V →ₗ[K] V} (hu : IsUnipotent u)
    {T : Module.End K S} (hT : IsSpinAction Γ u T) : ∃ c : K, c ≠ 0 ∧ IsUnipotent (c • T) := by
  have hS : Nontrivial S := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [hΓ.finrank_eq]
    positivity
  obtain ⟨n, hn⟩ := hu.exists_pow_two_pow_eq_one
  have hTn := hT.pow (2 ^ n)
  rw [hn] at hTn
  obtain ⟨c, hc⟩ := IsSpinAction.exists_eq_smul hΓ (isSpinAction_one Γ) hTn
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact not_isUnit_zero (hc ▸ hTn.1)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos two_pos n)
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_pos two_pos n).ne'] at hd
    exact hc0 hd.symm
  refine ⟨d⁻¹, inv_ne_zero hd0, 2 ^ n, ?_⟩
  have h2 : (2 : Module.End K S) = 0 := two_eq_zero_of_charP (K := K)
  rw [sub_one_pow_two_pow_of_two_eq_zero h2, smul_pow, hc, smul_smul, inv_pow, hd,
    inv_mul_cancel₀ hc0, one_smul, sub_self]

omit [CharP K 2] in
/-- A nonzero multiple `c T` of a unipotent `T` on a nonzero space is unipotent only for
`c = 1`. -/
theorem eq_one_of_isUnipotent_smul [Nontrivial S] {T : Module.End K S} (hT : IsUnipotent T)
    {c : K} (hcT : IsUnipotent (c • T)) : c = 1 := by
  obtain ⟨n, hn⟩ := hT
  have hex : ∃ k, (T - 1) ^ k = 0 := ⟨n, hn⟩
  classical
  let k := Nat.find hex
  have hk : (T - 1) ^ k = 0 := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, pow_zero] at hk
    exact one_ne_zero hk
  have hk1 : (T - 1) ^ (k - 1) ≠ 0 := Nat.find_min hex (by omega)
  obtain ⟨w, hw⟩ : ∃ w, ((T - 1) ^ (k - 1)) w ≠ 0 := by
    by_contra! h
    exact hk1 (LinearMap.ext h)
  set v := ((T - 1) ^ (k - 1)) w with hv
  have hTv : T v = v := by
    have : ((T - 1) ^ k) w = 0 := by rw [hk]; rfl
    rw [show k = (k - 1) + 1 by omega, pow_succ', Module.End.mul_apply] at this
    rw [← hv, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
    exact this
  obtain ⟨m, hm⟩ := hcT
  have hpow : ∀ j, ((c • T - 1) ^ j) v = (c - 1) ^ j • v := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, hTv, Module.End.one_apply,
        show c • v - v = (c - 1) • v by rw [sub_smul, one_smul], smul_smul, pow_succ]
  have := hpow m
  rw [hm, LinearMap.zero_apply, eq_comm, smul_eq_zero] at this
  rcases this with h | h
  · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  · exact absurd h hw

omit [CharP K 2] in
/-- Conjugating a spin module by a linear isomorphism `e : S ≅ S'` gives a spin module. -/
theorem IsSpinModule.conj {q : QuadraticForm K V} {Γ : V →ₗ[K] Module.End K S}
    (hΓ : IsSpinModule q Γ) (e : S ≃ₗ[K] S') :
    IsSpinModule q ((e.conjAlgEquiv K).toLinearMap ∘ₗ Γ) where
  nondegenerate := hΓ.nondegenerate
  sq_eq x := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply]
    rw [← map_mul, hΓ.sq_eq, AlgEquiv.commutes]
  finrank_eq := by rw [← e.finrank_eq, hΓ.finrank_eq]
  adjoin_eq_top := by
    have : Set.range ((e.conjAlgEquiv K).toLinearMap ∘ₗ Γ) =
        (e.conjAlgEquiv K : Module.End K S →ₐ[K] Module.End K S') '' Set.range Γ := by
      rw [← Set.range_comp]
      rfl
    rw [this, Algebra.adjoin_image, hΓ.adjoin_eq_top, Algebra.map_top, AlgHom.range_eq_top]
    exact (e.conjAlgEquiv K).surjective

omit [CharP K 2] in
/-- Conjugating a spin action by a linear isomorphism `e : S ≅ S'` gives a spin action for the
conjugated spin module. -/
theorem IsSpinAction.conj {Γ : V →ₗ[K] Module.End K S} {g : V →ₗ[K] V} {T : Module.End K S}
    (hT : IsSpinAction Γ g T) (e : S ≃ₗ[K] S') :
    IsSpinAction ((e.conjAlgEquiv K).toLinearMap ∘ₗ Γ) g (e.conjAlgEquiv K T) := by
  obtain ⟨hTu, μ, hμ⟩ := hT
  refine ⟨hTu.map _, μ, fun x ↦ ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply]
  rw [← map_mul, hμ x, map_mul, map_add, AlgEquiv.commutes]

omit [CharP K 2] in
/-- Conjugation preserves unipotence. -/
theorem IsUnipotent.conj {T : Module.End K S} (hT : IsUnipotent T) (e : S ≃ₗ[K] S') :
    IsUnipotent (e.conjAlgEquiv K T) := by
  have : e.conjAlgEquiv K T - 1 = e.conjAlgEquiv K (T - 1) := by rw [map_sub, map_one]
  rw [IsUnipotent, this]
  exact hT.map _

end Construct

end SpinJordan
