module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

set_option linter.style.header false

/-!
# JordanCore.Defs

Characteristic-free core definitions for unipotent endomorphisms, Jordan block counts, mod-`p`
superdimensions, bundled nilpotent/commuting-operator pairs, and subquotient endomorphisms.
-/

public section

namespace JordanCore

open Module
open scoped TensorProduct

section JordanType

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Rank sequence `r_j(f) = dim im((f - 1)^j)`. -/
@[expose] noncomputable def rankSeq (f : Module.End K M) (j : ℕ) : ℕ :=
  finrank K (LinearMap.range ((f - 1) ^ j))

/-- Multiplicity of Jordan block `J_d` for eigenvalue `1`, via `r(d - 1) - 2 r(d) + r(d + 1)`. -/
@[expose] noncomputable def blockCount (f : Module.End K M) (d : ℕ) : ℕ :=
  (rankSeq f (d - 1) - rankSeq f d) - (rankSeq f d - rankSeq f (d + 1))

/-- `f` is unipotent iff `f - 1` is nilpotent. -/
@[expose] def IsUnipotent (f : Module.End K M) : Prop :=
  IsNilpotent (f - 1)

/-- `u` is regular unipotent: a single Jordan block of size `dim M`. -/
@[expose] def IsRegularUnipotent (u : Module.End K M) : Prop :=
  (u - 1) ^ finrank K M = 0 ∧ (u - 1) ^ (finrank K M - 1) ≠ 0

/-- Mod-`p` superdimension `∑_{c=1}^{dim M} blockCount f c · (-1)^(c+1) · c` in `ZMod p`. -/
@[expose] noncomputable def sdim (p : ℕ) [FiniteDimensional K M] (f : Module.End K M) : ZMod p :=
  ∑ c ∈ Finset.Icc 1 (finrank K M),
    (blockCount f c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p))

/-- Integer superdimension `∑_{c=1}^{dim M} blockCount f c · (-1)^(c+1) · c` in `ℤ`. -/
@[expose] noncomputable def sdimNat [FiniteDimensional K M] (f : Module.End K M) : ℤ :=
  ∑ c ∈ Finset.Icc 1 (finrank K M),
    (blockCount f c : ℤ) * ((-1 : ℤ) ^ (c + 1) * (c : ℤ))

/-- Multiplicity `n_1(f) = blockCount f 1` of the trivial Jordan block `J_1`. -/
@[expose] noncomputable def n1 (f : Module.End K M) : ℕ :=
  blockCount f 1

/-- Negligible ideal `I_p`: every Jordan block of `f` has size divisible by `p`. -/
@[expose] def InIp (p : ℕ) (f : Module.End K M) : Prop :=
  ∀ c, ¬ p ∣ c → blockCount f c = 0

/-- Equal Jordan multiplicities on all non-`p`-divisible block sizes (`f ≡ g mod I_p`). -/
@[expose] def SameModIp (p : ℕ) (f : Module.End K M) (g : Module.End K N) : Prop :=
  ∀ c, ¬ p ∣ c → blockCount f c = blockCount g c

/-- Every non-`p`-divisible Jordan block of `f` has size parity `ε : ZMod 2`. -/
@[expose] def HasParity (p : ℕ) (f : Module.End K M) (ε : ZMod 2) : Prop :=
  ∀ c, ¬ p ∣ c → blockCount f c ≠ 0 → (c : ZMod 2) = ε

end JordanType

section JordanBlock

variable (K : Type*) [Field K]

/-- Standard nilpotent shift on `K^d`: `(shift K d v)_i = v_{i+1}`, `(shift K d v)_{d-1} = 0`. -/
@[expose] def shift (d : ℕ) : Module.End K (Fin d → K) :=
  LinearMap.pi fun i ↦ if h : i.1 + 1 < d then LinearMap.proj ⟨i.1 + 1, h⟩ else 0

/-- Standard Jordan block `J_d = 1 + shift K d` on `K^d`. -/
@[expose] def jordanBlock (d : ℕ) : Module.End K (Fin d → K) :=
  1 + shift K d

theorem shift_pow_apply (d j : ℕ) (v : Fin d → K) (i : Fin d) :
    (shift K d ^ j) v i = if h : i.1 + j < d then v ⟨i.1 + j, h⟩ else 0 := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    by_cases h : i.1 + (j + 1) < d
    · have h1 : i.1 + j < d := by omega
      have h2 : i.1 + j + 1 < d := by omega
      simp only [shift, LinearMap.pi_apply, h, h1, h2, ↓reduceDIte, LinearMap.proj_apply]
      congr 2
    · by_cases h1 : i.1 + j < d
      · simp [shift, h, h1, show ¬ i.1 + j + 1 < d by omega]
      · simp [h, h1]

@[simp] theorem shift_apply_val (d : ℕ) (v : Fin d → K) (i : Fin d) :
    shift K d v i = if h : i.1 + 1 < d then v ⟨i.1 + 1, h⟩ else 0 := by
  simpa only [pow_one] using shift_pow_apply K d 1 v i

theorem isNilpotent_shift (d : ℕ) : IsNilpotent (shift K d) :=
  ⟨d, LinearMap.ext fun v ↦ funext fun i ↦ by rw [shift_pow_apply]; simp⟩

/-- `J_d` as a linear automorphism of `K^d`. -/
noncomputable def jordanEquiv (d : ℕ) : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv K _ (isNilpotent_shift K d).isUnit_one_add.unit

@[simp] theorem jordanEquiv_apply (d : ℕ) (v : Fin d → K) :
    jordanEquiv K d v = jordanBlock K d v := rfl

end JordanBlock

section BundledObjects

/-- Bundled finite-dimensional `K`-space equipped with a unipotent endomorphism. -/
structure UnipMod (K : Type*) [Field K] where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [module : Module K carrier]
  [fd : FiniteDimensional K carrier]
  op : Module.End K carrier
  unip : IsUnipotent op

attribute [instance] UnipMod.addCommGroup UnipMod.module UnipMod.fd

/-- Bundled finite-dimensional `K`-space with an operator `D` satisfying `D ^ p = 0`. -/
structure NilpMod (K : Type*) [Field K] (p : ℕ) where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [module : Module K carrier]
  [fd : FiniteDimensional K carrier]
  D : Module.End K carrier
  pow_zero : D ^ p = 0

attribute [instance] NilpMod.addCommGroup NilpMod.module NilpMod.fd

/-- Bundled finite-dimensional `K`-space with commuting `(D, x)` and `D ^ p = 0`. -/
structure CommPair (K : Type*) [Field K] (p : ℕ) extends NilpMod K p where
  x : Module.End K carrier
  comm : Commute D x

/-- Equivariant linear map between `NilpMod K p` spaces. -/
structure NilpHom {K : Type*} [Field K] {p : ℕ} (M N : NilpMod K p) where
  toLinearMap : M.carrier →ₗ[K] N.carrier
  map_D : ∀ v, toLinearMap (M.D v) = N.D (toLinearMap v)

/-- Equivariant linear equivalence between `NilpMod K p` spaces. -/
structure NilpEquiv {K : Type*} [Field K] {p : ℕ} (M N : NilpMod K p) where
  toLinearEquiv : M.carrier ≃ₗ[K] N.carrier
  map_D : ∀ v, toLinearEquiv (M.D v) = N.D (toLinearEquiv v)

/-- Equivariant linear equivalence between `CommPair K p` spaces. -/
structure CommPairEquiv {K : Type*} [Field K] {p : ℕ} (M N : CommPair K p) where
  toLinearEquiv : M.carrier ≃ₗ[K] N.carrier
  map_D : ∀ v, toLinearEquiv (M.D v) = N.D (toLinearEquiv v)
  map_x : ∀ v, toLinearEquiv (M.x v) = N.x (toLinearEquiv v)

/-- Subquotient `S / (T ∩ S)` for submodules `T ≤ S` (e.g. homology `ker μ / im Δ`). -/
@[expose] abbrev Subquot {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (S T : Submodule K M) : Type _ :=
  S ⧸ (T.comap S.subtype)

/-- Induced endomorphism on `Subquot S T` from `f : End K M` preserving `S` and `T`. -/
@[expose] def subquotEnd {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {S T : Submodule K M} (f : Module.End K M)
    (hS : ∀ v ∈ S, f v ∈ S) (hT : ∀ v ∈ T, f v ∈ T) :
    Module.End K (Subquot S T) :=
  Submodule.mapQ (T.comap S.subtype) (T.comap S.subtype) (LinearMap.restrict f hS)
    fun v hv ↦ hT v.1 hv

@[simp] theorem subquotEnd_mkQ {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {S T : Submodule K M} (f : Module.End K M)
    (hS : ∀ v ∈ S, f v ∈ S) (hT : ∀ v ∈ T, f v ∈ T) (v : S) :
    subquotEnd f hS hT (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨f v.1, hS v.1 v.2⟩ := rfl

/-- Compact tensor-product lift of a bilinear map `f : M → N → P`. -/
@[expose] noncomputable def tensorLift {K M N P : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    (f : M →ₗ[K] N →ₗ[K] P) : M ⊗[K] N →ₗ[K] P :=
  TensorProduct.lift f

@[simp] theorem tensorLift_tmul {K M N P : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    (f : M →ₗ[K] N →ₗ[K] P) (m : M) (n : N) :
    tensorLift f (m ⊗ₜ[K] n) = f m n :=
  TensorProduct.lift.tmul m n

end BundledObjects

section ZMod2Parity

@[simp] lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

@[simp] lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma zmod2_cast_odd {p : ℕ} (hp : Odd p) : (p : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hp; push_cast; simp

lemma zmod2_cast_even {n : ℕ} (hn : Even n) : (n : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := hn; push_cast; simp

lemma zmod2_mul_even_sub_one_add_one {b e : ℕ} (he : Even e) (he1 : 1 ≤ e) :
    ((b * (e - 1) + 1 : ℕ) : ZMod 2) = ((b + 1 : ℕ) : ZMod 2) := by
  obtain ⟨t, ht⟩ := he
  rw [show e - 1 = 2 * (t - 1) + 1 by omega]; push_cast; simp

lemma zmod2_odd_mul_even_sub_one_add_one {a e : ℕ} (ha : Odd a) (he : Even e) (he1 : 1 ≤ e) :
    ((a * (e - 1) + 1 : ℕ) : ZMod 2) = 0 := by
  rw [zmod2_mul_even_sub_one_add_one he he1]
  obtain ⟨s, rfl⟩ := ha
  rw [show 2 * s + 1 + 1 = 2 * (s + 1) by ring]; push_cast; simp

end ZMod2Parity

end JordanCore
