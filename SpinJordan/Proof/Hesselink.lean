module

public import SpinJordan.Proof.SpinAction
public import SpinJordan.Proof.Tensor
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

set_option linter.style.header false

/-!
# Hesselink normal forms

Proof of `isSpinAction_hesselink`, extend Cor. 2.3 (`results/sp-spin-unipotent-extend.md`,
organize-archive c2ff495). The tensor lemma is applied to a whole finite family at once. For
Clifford maps `Γ_i` on `S_i`, `x ↦ Σ_i Γ_i(x_i)`, with `Γ_i(x_i)` acting in the slot `i` of
`⨂ S_i`, is a Clifford map for `⊥_i q_i`, since the summands commute pairwise and every cross term
is doubled. `⨂ T_i` is a spin action of `⊕_i g_i` for it. On a piece `W(d)` the spin action is
`Λ(J_d)` (extend Prop. 2.1, `isSpinAction_wPiece`), moved to the given form `q_W` by a square-root
shift. The binary construction of `SpinJordan/Proof/Tensor.lean` joins the `W` family and the `V`
family, `IsSpinModule.of_sq` makes the result a spin module, and the uniqueness statement
(`isSpinAction_unique_proof`) gives the conjugacy, since both sides are unipotent.

No regrouping of `PiTensorProduct` is needed, because the family is handled directly rather than
by induction on the index type.

* `slot`, `piGamma`, `piGamma_mul_self`, `isSpinAction_piGamma` : the Clifford map on `⨂ S_i` and
  the spin action `⨂ T_i`.
* `finrank_piTensorProduct` : `dim ⨂ S_i = Π dim S_i`, from Mathlib's `Basis.piTensorProduct`.
* `IsUnipotent.tensorMap`, `IsUnipotent.piTensorMap` : tensor products of unipotent operators are
  unipotent in characteristic 2.
* `IsSpinAction.add_shift` and `exists_isSpinModule_wPiece` : the piece `W(d)` for any form with
  the polar form of `dualProd`.
* `isSpinAction_hesselink_proof` : the statement.
-/

@[expose] public section

namespace SpinJordan

open Module TensorProduct

section Unipotent

variable {K M N : Type*} [Field K] [CharP K 2] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- In characteristic 2 an endomorphism with `T^(2^n) = 1` is unipotent. -/
theorem isUnipotent_of_pow_two_pow_eq_one {T : Module.End K M} {n : ℕ}
    (h : T ^ (2 ^ n) = 1) : IsUnipotent T :=
  ⟨2 ^ n, by rw [sub_one_pow_two_pow_of_two_eq_zero (two_eq_zero_of_charP (K := K)), h, sub_self]⟩

omit [CharP K 2] in
/-- `T^(2^n) = 1` gives `T^(2^m) = 1` for `n ≤ m`. -/
theorem pow_two_pow_eq_one_of_le {T : Module.End K M} {n m : ℕ} (h : T ^ (2 ^ n) = 1)
    (hnm : n ≤ m) : T ^ (2 ^ m) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add, pow_mul, h, one_pow]

/-- `T₁ ⊗ T₂` is unipotent for unipotent `T₁` and `T₂`, in characteristic 2. -/
theorem IsUnipotent.tensorMap {T₁ : Module.End K M} {T₂ : Module.End K N}
    (h₁ : IsUnipotent T₁) (h₂ : IsUnipotent T₂) : IsUnipotent (map T₁ T₂) := by
  obtain ⟨n₁, hn₁⟩ := h₁.exists_pow_two_pow_eq_one
  obtain ⟨n₂, hn₂⟩ := h₂.exists_pow_two_pow_eq_one
  refine isUnipotent_of_pow_two_pow_eq_one (n := n₁ + n₂) ?_
  rw [TensorProduct.map_pow, pow_two_pow_eq_one_of_le hn₁ (by omega),
    pow_two_pow_eq_one_of_le hn₂ (by omega), TensorProduct.map_one]

variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]

/-- `⨂ T_i` is unipotent for unipotent `T_i`, in characteristic 2. -/
theorem IsUnipotent.piTensorMap {T : ∀ i, Module.End K (S i)} (hT : ∀ i, IsUnipotent (T i)) :
    IsUnipotent (PiTensorProduct.map T) := by
  have := Fintype.ofFinite ι
  choose n hn using fun i ↦ (hT i).exists_pow_two_pow_eq_one
  refine isUnipotent_of_pow_two_pow_eq_one (n := ∑ i, n i) ?_
  have h : T ^ (2 ^ ∑ i, n i) = 1 := funext fun i ↦
    pow_two_pow_eq_one_of_le (hn i) (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j))
      (Finset.mem_univ i))
  rw [← PiTensorProduct.map_pow, h]
  exact PiTensorProduct.map_one

end Unipotent

section Sum

/-- In a ring where `2 = 0`, `(Σ a_i)² = Σ a_i²` for pairwise commuting `a_i`. -/
theorem sum_mul_self_of_two_eq_zero {R ι : Type*} [Ring R] (h2 : (2 : R) = 0) (s : Finset ι)
    (a : ι → R) (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (a i) (a j)) :
    (∑ i ∈ s, a i) * (∑ i ∈ s, a i) = ∑ i ∈ s, a i * a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    have hct : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Commute (a i) (a j) := fun i hi j hj ↦
      hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hkt : Commute (a k) (∑ i ∈ t, a i) := Commute.sum_right _ _ _ fun i hi ↦
      hc k (Finset.mem_insert_self k t) i (Finset.mem_insert_of_mem hi) fun h ↦ hk (h ▸ hi)
    rw [Finset.sum_insert hk, Finset.sum_insert hk, add_mul_self_of_two_eq_zero h2 hkt, ih hct]

end Sum

section Slot

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] (S : ι → Type*)
  [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]

/-- `A` acting in the slot `j` of `⨂ S_i`, the tensor product of `A` with the identities. -/
noncomputable def slot (j : ι) : Module.End K (S j) →ₗ[K] Module.End K (⨂[K] i, S i) :=
  (PiTensorProduct.mapMultilinear K S S).toLinearMap 1 j

variable {S}

/-- `slot S j A` is `PiTensorProduct.map` of `A` in the slot `j` and `1` elsewhere. -/
theorem slot_apply (j : ι) (A : Module.End K (S j)) :
    slot S j A = PiTensorProduct.map (Pi.mulSingle j A) :=
  rfl

/-- `slot S j` is multiplicative. -/
theorem slot_mul (j : ι) (A B : Module.End K (S j)) :
    slot S j (A * B) = slot S j A * slot S j B := by
  rw [slot_apply, slot_apply, slot_apply, Pi.mulSingle_mul]
  exact PiTensorProduct.map_mul _ _

/-- `slot S j 1 = 1`. -/
theorem slot_one (j : ι) : slot S j (1 : Module.End K (S j)) = 1 := by
  rw [slot_apply, Pi.mulSingle_one]
  exact PiTensorProduct.map_one

/-- `slot S j` sends scalars to scalars. -/
theorem slot_algebraMap (j : ι) (c : K) :
    slot S j (algebraMap K (Module.End K (S j)) c) = algebraMap K _ c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, slot_one, Algebra.algebraMap_eq_smul_one]

/-- Operators in different slots commute. -/
theorem slot_commute {j k : ι} (hjk : j ≠ k) (A : Module.End K (S j)) (B : Module.End K (S k)) :
    Commute (slot S j A) (slot S k B) := by
  have h := (Pi.mulSingle_commute (f := fun i ↦ Module.End K (S i)) hjk A B).eq
  rw [Commute, SemiconjBy, slot_apply, slot_apply, ← PiTensorProduct.map_mul,
    ← PiTensorProduct.map_mul]
  exact congrArg PiTensorProduct.map h

/-- If `T_j A = B T_j`, then `(⨂ T_i) (A in slot j) = (B in slot j) (⨂ T_i)`. -/
theorem map_mul_slot {T : ∀ i, Module.End K (S i)} {j : ι} {A B : Module.End K (S j)}
    (h : T j * A = B * T j) :
    PiTensorProduct.map T * slot S j A = slot S j B * PiTensorProduct.map T := by
  rw [slot_apply, slot_apply, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp [h]
  · simp [Pi.mulSingle_eq_of_ne hi]

end Slot

section PiGamma

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {V S : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]

/-- The Clifford map `x ↦ Σ_i Γ_i(x_i)` on `⨂ S_i`, with `Γ_i(x_i)` acting in the slot `i`. -/
noncomputable def piGamma (Γ : ∀ i, V i →ₗ[K] Module.End K (S i)) :
    (∀ i, V i) →ₗ[K] Module.End K (⨂[K] i, S i) :=
  ∑ i, slot S i ∘ₗ Γ i ∘ₗ LinearMap.proj i

/-- `piGamma Γ x = Σ_i Γ_i(x_i)`, each in its slot. -/
theorem piGamma_apply (Γ : ∀ i, V i →ₗ[K] Module.End K (S i)) (x : ∀ i, V i) :
    piGamma Γ x = ∑ i, slot S i (Γ i (x i)) := by
  simp [piGamma]

/-- **The cross terms vanish.** `piGamma Γ` is a Clifford map for `⊥_i q_i`. -/
theorem piGamma_mul_self [CharP K 2] {q : ∀ i, QuadraticForm K (V i)}
    {Γ : ∀ i, V i →ₗ[K] Module.End K (S i)}
    (h : ∀ i x, Γ i x * Γ i x = algebraMap K _ (q i x)) (x : ∀ i, V i) :
    piGamma Γ x * piGamma Γ x = algebraMap K _ (QuadraticMap.pi q x) := by
  have h2 : (2 : Module.End K (⨂[K] i, S i)) = 0 := two_eq_zero_of_charP (K := K)
  rw [piGamma_apply, sum_mul_self_of_two_eq_zero h2 _ _ fun i _ j _ hij ↦ slot_commute hij _ _,
    QuadraticMap.pi_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← slot_mul, h, slot_algebraMap]

/-- **`⨂ T_i` is a spin action of `⊕ g_i`** for `piGamma Γ`, with shift `Σ_i μ_i`. -/
theorem isSpinAction_piGamma {Γ : ∀ i, V i →ₗ[K] Module.End K (S i)} {g : ∀ i, V i →ₗ[K] V i}
    {T : ∀ i, Module.End K (S i)} (hT : ∀ i, IsSpinAction (Γ i) (g i) (T i)) :
    IsSpinAction (piGamma Γ) (LinearMap.piMap g) (PiTensorProduct.map T) := by
  choose hu μ hμ using hT
  refine ⟨(Pi.isUnit_iff.mpr hu).map PiTensorProduct.mapMonoidHom,
    ∑ i, μ i ∘ₗ LinearMap.proj i, fun x ↦ ?_⟩
  rw [piGamma_apply, piGamma_apply, Finset.mul_sum]
  simp only [LinearMap.coe_piMap, Pi.map_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul_slot (hμ i (x i)), map_add, slot_algebraMap]

omit [DecidableEq ι] in
/-- `dim ⨂ S_i = Π dim S_i`, from Mathlib's `Basis.piTensorProduct`. -/
theorem finrank_piTensorProduct [∀ i, FiniteDimensional K (S i)] :
    finrank K (⨂[K] i, S i) = ∏ i, finrank K (S i) := by
  classical
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun i ↦ Module.finBasis K (S i)),
    Fintype.card_pi]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- If `(dim S_i)² = 2^(dim V_i)` for every `i`, then `(dim ⨂ S_i)² = 2^(dim Π V_i)`. -/
theorem finrank_piTensorProduct_mul_self [Finite ι] [∀ i, FiniteDimensional K (V i)]
    [∀ i, FiniteDimensional K (S i)]
    (h : ∀ i, finrank K (S i) * finrank K (S i) = 2 ^ finrank K (V i)) :
    finrank K (⨂[K] i, S i) * finrank K (⨂[K] i, S i) = 2 ^ finrank K (∀ i, V i) := by
  have := Fintype.ofFinite ι
  rw [finrank_piTensorProduct, ← Finset.prod_mul_distrib, Module.finrank_pi_fintype,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ h i

end PiGamma

section WPiece

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]

/-- A spin action for `Γ` is one for the shifted Clifford map `Γ + ν`. -/
theorem IsSpinAction.add_shift {Γ Γ' : V →ₗ[K] Module.End K S} {g : V →ₗ[K] V}
    {T : Module.End K S} (hT : IsSpinAction Γ g T) (ν : Module.Dual K V)
    (hΓ' : ∀ x, Γ' x = Γ x + algebraMap K _ (ν x)) : IsSpinAction Γ' g T := by
  obtain ⟨hTu, μ, hμ⟩ := hT
  refine ⟨hTu, μ + ν - ν ∘ₗ g, fun x ↦ ?_⟩
  rw [hΓ', hΓ', mul_add, hμ x, ← Algebra.commutes]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    map_sub, map_add, add_mul, sub_mul]
  abel

variable [CharP K 2] [PerfectField K]

/-- **The piece `W(d)` for any form with the polar form of `dualProd`.** For every quadratic form
`q_W` on `K^d* × K^d` with the polar form of `dualProd`, `Λ(K^d)` carries a spin module for `q_W`
on which `Λ(J_d)` is a spin action of `wPiece K d`. It is the Fock model of
`SpinJordan/Bridge/SpinAction.lean` shifted by the square root of `q_W − dualProd`. -/
theorem exists_isSpinModule_wPiece (d : ℕ)
    (qW : QuadraticForm K (Module.Dual K (Fin d → K) × (Fin d → K)))
    (hqW : qW.polarBilin = (QuadraticForm.dualProd K (Fin d → K)).polarBilin) :
    ∃ Γ : (Module.Dual K (Fin d → K) × (Fin d → K)) →ₗ[K]
        Module.End K (ExteriorAlgebra K (Fin d → K)),
      IsSpinModule qW Γ ∧
        IsSpinAction Γ (wPiece K d) (ExteriorAlgebra.map (jordanBlock K d)).toLinearMap := by
  obtain ⟨ν, hν⟩ := exists_sq_eq_sub_of_polarBilin_eq hqW.symm
  have hnd : qW.polarBilin.Nondegenerate := by
    rw [hqW]
    exact polarBilin_dualProd_nondegenerate
  refine ⟨_, isSpinModule_extGamma.comp_add (LinearEquiv.refl K _) hnd ν fun x ↦ ?_,
    (isSpinAction_wPiece d).add_shift ν fun x ↦ rfl⟩
  rw [LinearEquiv.refl_apply, hν]
  ring

end WPiece

section Hesselink

variable {K : Type*} [Field K] [CharP K 2] {S : Type*} [AddCommGroup S] [Module K S]

/-- **Statement 4, `isSpinAction_hesselink`** (extend Cor. 2.3). -/
theorem isSpinAction_hesselink_proof [IsAlgClosed K] {ιW ιV : Type*} [Fintype ιW] [Fintype ιV]
    (d : ιW → ℕ) {U SU : ιV → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module K (U j)]
    [∀ j, FiniteDimensional K (U j)] [∀ j, AddCommGroup (SU j)] [∀ j, Module K (SU j)]
    (qW : ∀ i, QuadraticForm K (Module.Dual K (Fin (d i) → K) × (Fin (d i) → K)))
    (hqW : ∀ i, (qW i).polarBilin = (QuadraticForm.dualProd K (Fin (d i) → K)).polarBilin)
    (qU : ∀ j, QuadraticForm K (U j)) (ΓU : ∀ j, U j →ₗ[K] Module.End K (SU j))
    (hΓU : ∀ j, IsSpinModule (qU j) (ΓU j)) (u : ∀ j, U j →ₗ[K] U j)
    (TU : ∀ j, Module.End K (SU j)) (hTU : ∀ j, IsSpinAction (ΓU j) (u j) (TU j))
    (hTUu : ∀ j, IsUnipotent (TU j))
    {Γ : ((∀ i, Module.Dual K (Fin (d i) → K) × (Fin (d i) → K)) × ∀ j, U j) →ₗ[K]
      Module.End K S}
    (hΓ : IsSpinModule (QuadraticMap.prod (QuadraticMap.pi qW) (QuadraticMap.pi qU)) Γ)
    {T : Module.End K S}
    (hT : IsSpinAction Γ
      (LinearMap.prodMap (LinearMap.piMap fun i ↦ wPiece K (d i)) (LinearMap.piMap u)) T)
    (hTu : IsUnipotent T) :
    ∃ e : S ≃ₗ[K] (⨂[K] i, ExteriorAlgebra K (Fin (d i) → K)) ⊗[K] (⨂[K] j, SU j),
      ∀ s, e (T s) =
        map (PiTensorProduct.map fun i ↦ (ExteriorAlgebra.map (jordanBlock K (d i))).toLinearMap)
          (PiTensorProduct.map TU) (e s) := by
  classical
  have : ∀ j, FiniteDimensional K (SU j) := fun j ↦ (hΓU j).finiteDimensional
  choose ΓW hΓW hTW using fun i ↦ exists_isSpinModule_wPiece (d i) (qW i) (hqW i)
  have : ∀ i, FiniteDimensional K (ExteriorAlgebra K (Fin (d i) → K)) := fun i ↦
    (hΓW i).finiteDimensional
  have hsq := tensorGamma_mul_self (piGamma_mul_self fun i ↦ (hΓW i).sq_eq)
    (piGamma_mul_self fun j ↦ (hΓU j).sq_eq)
  have hdim : finrank K ((⨂[K] i, ExteriorAlgebra K (Fin (d i) → K)) ⊗[K] (⨂[K] j, SU j)) *
      finrank K ((⨂[K] i, ExteriorAlgebra K (Fin (d i) → K)) ⊗[K] (⨂[K] j, SU j)) =
      2 ^ finrank K ((∀ i, Module.Dual K (Fin (d i) → K) × (Fin (d i) → K)) × ∀ j, U j) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, pow_add,
      ← finrank_piTensorProduct_mul_self fun i ↦ (hΓW i).finrank_mul_self,
      ← finrank_piTensorProduct_mul_self fun j ↦ (hΓU j).finrank_mul_self]
    ring
  have hΓ' := hΓ.of_sq _ hsq hdim
  have hR := isSpinAction_tensorGamma (isSpinAction_piGamma hTW) (isSpinAction_piGamma hTU)
  have hRu := (IsUnipotent.piTensorMap fun i ↦ isUnipotent_exteriorMap_jordanBlock (d i)).tensorMap
    (IsUnipotent.piTensorMap hTUu)
  exact isSpinAction_unique_proof rfl hΓ hΓ' hT hTu hR hRu

end Hesselink

end SpinJordan
