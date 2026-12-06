module

public import SpinJordan.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import JordanCore.Basic
import SpinJordan.Bridge.SpinAction
import SpinJordan.Proof.Clifford
import SpinJordan.Proof.SpinAction
import SpinJordan.Proof.Tensor
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# SpinJordan.Proof.Hesselink

Proof of `isSpinAction_hesselink` (extend Cor. 2.3): for a finite orthogonal sum of Hesselink
pieces `W(d_i)` and arbitrary symplectic pieces `(U_j, u_j)`, the unipotent spin action is
conjugate to `(⨂_i Λ(J_(d_i))) ⊗ (⨂_j T_j)`.
-/

namespace SpinJordan

open Module TensorProduct JordanCore

section PrivateHelpers

private lemma pow_two_pow_eq_one_of_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {T : Module.End K M} {n m : ℕ} (h : T ^ (2 ^ n) = 1) (hnm : n ≤ m) :
    T ^ (2 ^ m) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add, pow_mul, h, one_pow]

private lemma isUnipotent_piTensorMap {K : Type*} [Field K] [CharP K 2] {ι : Type*} [Finite ι]
    {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    {T : ∀ i, Module.End K (S i)} (hT : ∀ i, IsUnipotent (T i)) :
    IsUnipotent (PiTensorProduct.map T) := by
  have := Fintype.ofFinite ι
  choose n hn using fun i ↦ (isUnipotent_iff_exists_pow_prime_pow_eq_one 2).mp (hT i)
  refine (isUnipotent_iff_exists_pow_prime_pow_eq_one 2).mpr ⟨∑ i, n i, ?_⟩
  have h : T ^ (2 ^ ∑ i, n i) = 1 := funext fun i ↦
    pow_two_pow_eq_one_of_le (hn i)
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (Finset.mem_univ i))
  rw [← PiTensorProduct.map_pow, h]
  exact PiTensorProduct.map_one

private lemma sum_mul_self_of_two_eq_zero {R ι : Type*} [Ring R] (h2 : (2 : R) = 0) (s : Finset ι)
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

section Slot

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] (S : ι → Type*)
variable [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]

private noncomputable def slot (j : ι) : Module.End K (S j) →ₗ[K] Module.End K (⨂[K] i, S i) :=
  (PiTensorProduct.mapMultilinear K S S).toLinearMap 1 j

variable {S}

private lemma slot_apply (j : ι) (A : Module.End K (S j)) :
    slot S j A = PiTensorProduct.map (Pi.mulSingle j A) := rfl

private lemma slot_mul (j : ι) (A B : Module.End K (S j)) :
    slot S j (A * B) = slot S j A * slot S j B := by
  rw [slot_apply, slot_apply, slot_apply, Pi.mulSingle_mul]
  exact PiTensorProduct.map_mul _ _

private lemma slot_one (j : ι) : slot S j (1 : Module.End K (S j)) = 1 := by
  rw [slot_apply, Pi.mulSingle_one]
  exact PiTensorProduct.map_one

private lemma slot_algebraMap (j : ι) (c : K) :
    slot S j (algebraMap K (Module.End K (S j)) c) = algebraMap K _ c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, slot_one, Algebra.algebraMap_eq_smul_one]

private lemma slot_commute {j k : ι} (hjk : j ≠ k) (A : Module.End K (S j))
    (B : Module.End K (S k)) : Commute (slot S j A) (slot S k B) := by
  have h := (Pi.mulSingle_commute (f := fun i ↦ Module.End K (S i)) hjk A B).eq
  rw [Commute, SemiconjBy, slot_apply, slot_apply, ← PiTensorProduct.map_mul,
    ← PiTensorProduct.map_mul]
  exact congrArg PiTensorProduct.map h

private lemma map_mul_slot {T : ∀ i, Module.End K (S i)} {j : ι} {A B : Module.End K (S j)}
    (h : T j * A = B * T j) :
    PiTensorProduct.map T * slot S j A = slot S j B * PiTensorProduct.map T := by
  rw [slot_apply, slot_apply, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1; funext i
  by_cases hi : i = j
  · subst hi; simp [h]
  · simp [Pi.mulSingle_eq_of_ne hi]

end Slot

section PiGamma

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {V S : ι → Type*}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
variable [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]

private noncomputable def piGamma (Γ : ∀ i, V i →ₗ[K] Module.End K (S i)) :
    (∀ i, V i) →ₗ[K] Module.End K (⨂[K] i, S i) :=
  ∑ i, slot S i ∘ₗ Γ i ∘ₗ LinearMap.proj i

private lemma piGamma_apply (Γ : ∀ i, V i →ₗ[K] Module.End K (S i)) (x : ∀ i, V i) :
    piGamma Γ x = ∑ i, slot S i (Γ i (x i)) := by simp [piGamma]

private lemma piGamma_mul_self [CharP K 2] {q : ∀ i, QuadraticForm K (V i)}
    {Γ : ∀ i, V i →ₗ[K] Module.End K (S i)}
    (h : ∀ i x, Γ i x * Γ i x = algebraMap K _ (q i x)) (x : ∀ i, V i) :
    piGamma Γ x * piGamma Γ x = algebraMap K _ (QuadraticMap.pi q x) := by
  have h2 : (2 : Module.End K (⨂[K] i, S i)) = 0 := two_eq_zero_of_charP (K := K)
  rw [piGamma_apply, sum_mul_self_of_two_eq_zero h2 _ _ fun i _ j _ hij ↦ slot_commute hij _ _,
    QuadraticMap.pi_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← slot_mul, h, slot_algebraMap]

private lemma isSpinAction_piGamma {Γ : ∀ i, V i →ₗ[K] Module.End K (S i)}
    {g : ∀ i, V i →ₗ[K] V i} {T : ∀ i, Module.End K (S i)}
    (hT : ∀ i, IsSpinAction (Γ i) (g i) (T i)) :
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
private lemma finrank_piTensorProduct [∀ i, FiniteDimensional K (S i)] :
    finrank K (⨂[K] i, S i) = ∏ i, finrank K (S i) := by
  classical
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun i ↦ Module.finBasis K (S i)),
    Fintype.card_pi]
  simp

omit [Fintype ι] [DecidableEq ι] in
private lemma finrank_piTensorProduct_mul_self [Finite ι] [∀ i, FiniteDimensional K (V i)]
    [∀ i, FiniteDimensional K (S i)]
    (h : ∀ i, finrank K (S i) * finrank K (S i) = 2 ^ finrank K (V i)) :
    finrank K (⨂[K] i, S i) * finrank K (⨂[K] i, S i) = 2 ^ finrank K (∀ i, V i) := by
  have := Fintype.ofFinite ι
  rw [finrank_piTensorProduct, ← Finset.prod_mul_distrib, Module.finrank_pi_fintype,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ h i

end PiGamma

private lemma exists_isSpinModule_wPiece {K : Type*} [Field K] [CharP K 2] [PerfectField K]
    (d : ℕ) (qW : QuadraticForm K (Module.Dual K (Fin d → K) × (Fin d → K)))
    (hqW : qW.polarBilin = (QuadraticForm.dualProd K (Fin d → K)).polarBilin) :
    ∃ Γ : (Module.Dual K (Fin d → K) × (Fin d → K)) →ₗ[K]
        Module.End K (ExteriorAlgebra K (Fin d → K)),
      IsSpinModule qW Γ ∧
        IsSpinAction Γ (wPiece K d) (ExteriorAlgebra.map (jordanBlock K d)).toLinearMap := by
  obtain ⟨ν, hν⟩ := exists_sq_eq_sub_of_polarBilin_eq hqW.symm
  have hnd : qW.polarBilin.Nondegenerate := by rw [hqW]; exact polarBilin_dualProd_nondegenerate
  refine ⟨_, isSpinModule_extGamma.comp_add (LinearEquiv.refl K _) hnd ν fun x ↦ ?_,
    (isSpinAction_wPiece d).add_shift ν fun _ ↦ rfl⟩
  rw [LinearEquiv.refl_apply, hν]; ring

end PrivateHelpers

public section

/-- **Statement 4, `isSpinAction_hesselink`** (extend Cor. 2.3). -/
theorem isSpinAction_hesselink_proof {K S : Type*} [Field K] [CharP K 2] [IsAlgClosed K]
    [AddCommGroup S] [Module K S] {ιW ιV : Type*} [Fintype ιW] [Fintype ιV] (d : ιW → ℕ)
    {U SU : ιV → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module K (U j)]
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
  have hRu := isUnipotent_tensorMap
    (isUnipotent_piTensorMap fun i ↦ isUnipotent_exteriorMap_jordanBlock (d i))
    (isUnipotent_piTensorMap hTUu)
  exact isSpinAction_unique_proof rfl hΓ hΓ' hT hTu hR hRu

end

end SpinJordan
