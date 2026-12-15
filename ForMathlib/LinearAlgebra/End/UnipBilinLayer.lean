/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.AdjoinRootConjugation
import ForMathlib.LinearAlgebra.End.BottomLayer

/-!
# Unipotent Bilinear Maps on `BottomLayer`

Ring-level bilinear pairings induced on `Module.End.BottomLayer` by a unipotent bilinear map
`IsUnipBilin D_M D_N D_Q B`, over arbitrary `[CommRing R]` and independent module universes:
`unipBilinLeft` (`(0, k) → k`, under `IsUnit ((k + 1 : ℕ) : R)`), `unipBilinRight`, `unipBilin11`
(`(1, 1) → 0`, zero hypotheses), naturality (`_comp`), pointwise/lift-wise signed commutativity
(`unipBilinLeft_signed_comm`, `unipBilin11_signed_comm`, `unipBilin11_flip`), and all 7
associativity laws (`unipBilin_assoc_zero`, `unipBilin_assoc_two_odd`, and `unipBilin_assoc_111`
under `(3 : R) = 0`).
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Module.End

section UnipBilin

variable {R M N Q : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]

private theorem mem_range_of_pow_one {D : Module.End R M}
    (x : ↥(ker D ⊓ range (D ^ 1))) : x.1 ∈ range D := by
  simpa [pow_one] using x.2.2

/-- Induction principle for `BottomLayer D 1` exposing a representative `m` and a preimage `m'`. -/
@[elab_as_elim]
theorem BottomLayer.induction_on_one {D : Module.End R M} {P : BottomLayer D 1 → Prop}
    (x : BottomLayer D 1)
    (h : ∀ (m : ↥(ker D ⊓ range (D ^ 1))) (m' : M), D m' = m.1 → P (Submodule.Quotient.mk m)) :
    P x := by
  induction x using Submodule.Quotient.induction_on with | _ m =>
  obtain ⟨m', hm'⟩ := mem_range_of_pow_one m
  exact h m m' hm'

/-- A bilinear map `B : M →ₗ[R] N →ₗ[R] Q` is unipotently equivariant for `(D_M, D_N, D_Q)`
when `D_Q (B m n) = B (D_M m) n + B m (D_N n) + B (D_M m) (D_N n)`. -/
def IsUnipBilin (D_M : Module.End R M) (D_N : Module.End R N) (D_Q : Module.End R Q)
    (B : M →ₗ[R] N →ₗ[R] Q) : Prop :=
  ∀ m n, D_Q (B m n) = B (D_M m) n + B m (D_N n) + B (D_M m) (D_N n)

namespace IsUnipBilin

theorem tensorMk (D_M : Module.End R M) (D_N : Module.End R N) :
    IsUnipBilin D_M D_N (groupTensor D_M D_N) (TensorProduct.mk R M N) := fun m n => by
  simp [groupTensor, lieTensor]

theorem algMul {A : Type*} [Ring A] [Algebra R A] (P : A →ₐ[R] A) :
    IsUnipBilin (P.toLinearMap - 1) (P.toLinearMap - 1) (P.toLinearMap - 1)
      (LinearMap.mul R A) := fun x y => by
  simp only [LinearMap.mul_apply', LinearMap.sub_apply, AlgHom.toLinearMap_apply,
    Module.End.one_apply, map_mul, sub_mul, mul_sub]
  abel

section Ops

variable {D_M : Module.End R M} {D_N : Module.End R N} {D_Q : Module.End R Q}
  {B : M →ₗ[R] N →ₗ[R] Q} (hB : IsUnipBilin D_M D_N D_Q B)
include hB

theorem flip : IsUnipBilin D_N D_M D_Q B.flip := fun n m => by
  simp only [LinearMap.flip_apply, hB m n]
  abel

theorem pow_right {m : M} (hm : D_M m = 0) (n : N) :
    ∀ r : ℕ, (D_Q ^ r) (B m n) = B m ((D_N ^ r) n)
  | 0 => rfl
  | r + 1 => by
    rw [pow_succ', Module.End.mul_apply, pow_right hm n r, hB, hm, map_zero]
    simp [pow_succ', Module.End.mul_apply]

theorem pow_left (m : M) {n : N} (hn : D_N n = 0) (r : ℕ) :
    (D_Q ^ r) (B m n) = B ((D_M ^ r) m) n :=
  hB.flip.pow_right hn m r

/-- Iterated action of `D_Q ^ (r + 1)` on `B m' x` when `D_M (D_M m') = 0`. -/
theorem pow_succ_of_sq_zero_left {m' : M} (hm : D_M (D_M m') = 0) (x : N) :
    ∀ r : ℕ, (D_Q ^ (r + 1)) (B m' x) =
      B m' ((D_N ^ (r + 1)) x) + (r + 1) • B (D_M m') ((D_N ^ r) x + (D_N ^ (r + 1)) x)
  | 0 => by
    rw [zero_add, pow_zero, pow_one, Module.End.one_apply, one_smul, hB, map_add]
    abel
  | r + 1 => by
    have h0 := hB.pow_right hm ((D_N ^ r) x + (D_N ^ (r + 1)) x) 1
    rw [pow_one, pow_one] at h0
    rw [pow_succ' D_Q (r + 1), Module.End.mul_apply, pow_succ_of_sq_zero_left hm x r,
      map_add, map_nsmul, hB, h0, map_add, map_add]
    have h1 : (D_N ^ (r + 2)) x = D_N ((D_N ^ (r + 1)) x) := by rw [pow_succ', Module.End.mul_apply]
    have h2 : (D_N ^ (r + 1)) x = D_N ((D_N ^ r) x) := by rw [pow_succ', Module.End.mul_apply]
    rw [← h1, ← h2, show r + 1 + 1 = r + 2 from rfl, add_nsmul, add_nsmul, one_smul, map_add,
      smul_add, smul_add]
    abel

end Ops

end IsUnipBilin

variable {D_M : Module.End R M} {D_N : Module.End R N} {D_Q : Module.End R Q}
  (B : M →ₗ[R] N →ₗ[R] Q) (hB : IsUnipBilin D_M D_N D_Q B)
include hB

private theorem unipBilinLeft_mem (k : ℕ) {m : M} (hm : m ∈ ker D_M ⊓ range (D_M ^ 0))
    {n : N} (hn : n ∈ ker D_N ⊓ range (D_N ^ k)) : B m n ∈ ker D_Q ⊓ range (D_Q ^ k) :=
  ⟨LinearMap.mem_ker.mpr (by rw [hB, LinearMap.mem_ker.mp hm.1, LinearMap.mem_ker.mp hn.1]; simp),
    let ⟨n', hn'⟩ := hn.2; ⟨B m n', (hB.pow_right (LinearMap.mem_ker.mp hm.1) n' k).trans
      (congrArg (B m) hn')⟩⟩

/-- Induced `(0, k) → k` bilinear pairing on `BottomLayer`, requiring only
`hu : IsUnit ((k + 1 : ℕ) : R)`. -/
noncomputable def unipBilinLeft (k : ℕ) (hu : IsUnit ((k + 1 : ℕ) : R)) :
    BottomLayer D_M 0 →ₗ[R] BottomLayer D_N k →ₗ[R] BottomLayer D_Q k :=
  Submodule.liftQ _
    { toFun := fun m =>
        Submodule.liftQ _
          { toFun := fun n => Submodule.Quotient.mk ⟨B m.1 n.1, unipBilinLeft_mem B hB k m.2 n.2⟩
            map_add' := fun _ _ => by
              rw [← Submodule.Quotient.mk_add]
              exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add (B m.1) _ _))
            map_smul' := fun _ _ => by
              rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
              exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul (B m.1) _ _)) }
          (fun n hn => (Submodule.Quotient.mk_eq_zero _).mpr
            ⟨(unipBilinLeft_mem B hB k m.2 n.2).1,
              let ⟨n', hn'⟩ := (Submodule.mem_inf.mp hn).2
              ⟨B m.1 n', (hB.pow_right (LinearMap.mem_ker.mp m.2.1) n' (k + 1)).trans
                (congrArg (B m.1) hn')⟩⟩)
      map_add' := fun _ _ => LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun _ => by
        simp only [LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
          ← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
      map_smul' := fun _ _ => LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun _ => by
        simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply, LinearMap.coe_mk,
          AddHom.coe_mk, ← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp)) }
    (fun m hm => LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun n => by
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨(unipBilinLeft_mem B hB k m.2 n.2).1, ?_⟩
      obtain ⟨m', hm'⟩ := mem_range_of_pow_one ⟨m.1, hm⟩
      obtain ⟨n', hn'⟩ := n.2.2
      have hm2 : D_M (D_M m') = 0 := hm'.symm ▸ LinearMap.mem_ker.mp m.2.1
      have hn1 : (D_N ^ (k + 1)) n' = 0 := by
        rw [pow_succ', Module.End.mul_apply, hn']
        exact LinearMap.mem_ker.mp n.2.1
      have hpow := hB.pow_succ_of_sq_zero_left hm2 n' k
      rw [hn1, map_zero, zero_add, add_zero, hm', hn', ← Nat.cast_smul_eq_nsmul R] at hpow
      refine ⟨(hu.unit⁻¹ : Rˣ) • B m' n', ?_⟩
      rw [Units.smul_def, map_smul, hpow, smul_smul, hu.val_inv_mul, one_smul]
      rfl)

@[simp]
theorem unipBilinLeft_mk (k : ℕ) (hu : IsUnit ((k + 1 : ℕ) : R))
    (m : ↥(ker D_M ⊓ range (D_M ^ 0))) (n : ↥(ker D_N ⊓ range (D_N ^ k))) :
    unipBilinLeft B hB k hu (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n.1, unipBilinLeft_mem B hB k m.2 n.2⟩ := rfl

/-- Induced `(k, 0) → k` bilinear pairing on `BottomLayer`, defined via `B.flip`. -/
noncomputable def unipBilinRight (k : ℕ) (hu : IsUnit ((k + 1 : ℕ) : R)) :
    BottomLayer D_M k →ₗ[R] BottomLayer D_N 0 →ₗ[R] BottomLayer D_Q k :=
  (unipBilinLeft B.flip hB.flip k hu).flip

@[simp]
theorem unipBilinRight_mk (k : ℕ) (hu : IsUnit ((k + 1 : ℕ) : R))
    (m : ↥(ker D_M ⊓ range (D_M ^ k))) (n : ↥(ker D_N ⊓ range (D_N ^ 0))) :
    unipBilinRight B hB k hu (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n.1, unipBilinLeft_mem B.flip hB.flip k n.2 m.2⟩ := rfl

/-- At layer `0`, `unipBilinRight` and `unipBilinLeft` coincide as bilinear maps. -/
@[simp]
theorem unipBilinRight_zero_eq_left (hu : IsUnit ((0 + 1 : ℕ) : R)) :
    unipBilinRight B hB 0 hu = unipBilinLeft B hB 0 hu :=
  LinearMap.ext fun x => LinearMap.ext fun y => Quotient.inductionOn₂ x y fun _ _ => rfl

theorem unipBilin11_mem {m m' : M} {n n' : N} (hm : D_M m = 0) (hn : D_N n = 0)
    (hm' : D_M m' = m) (hn' : D_N n' = n) : B m n' - B m' n ∈ ker D_Q ⊓ range (D_Q ^ 0) :=
  ⟨LinearMap.mem_ker.mpr (by rw [map_sub, hB, hB, hm, hn, hm', hn']; simp), by simp⟩

private noncomputable def unipBilin11Raw
    (m : ↥(ker D_M ⊓ range (D_M ^ 1))) (n : ↥(ker D_N ⊓ range (D_N ^ 1))) : BottomLayer D_Q 0 :=
  Submodule.Quotient.mk ⟨B m.1 (Classical.choose (mem_range_of_pow_one n)) -
    B (Classical.choose (mem_range_of_pow_one m)) n.1,
    unipBilin11_mem B hB (LinearMap.mem_ker.mp m.2.1) (LinearMap.mem_ker.mp n.2.1)
      (Classical.choose_spec (mem_range_of_pow_one m))
      (Classical.choose_spec (mem_range_of_pow_one n))⟩

private theorem unipBilin11Raw_eq {m : ↥(ker D_M ⊓ range (D_M ^ 1))}
    {n : ↥(ker D_N ⊓ range (D_N ^ 1))} {m' : M} {n' : N}
    (hm' : D_M m' = m.1) (hn' : D_N n' = n.1) :
    unipBilin11Raw B hB m n = Submodule.Quotient.mk ⟨B m.1 n' - B m' n.1,
      unipBilin11_mem B hB (LinearMap.mem_ker.mp m.2.1) (LinearMap.mem_ker.mp n.2.1) hm' hn'⟩ := by
  let m₁' := Classical.choose (mem_range_of_pow_one m)
  let n₁' := Classical.choose (mem_range_of_pow_one n)
  have hm₁ : D_M m₁' = m.1 := Classical.choose_spec (mem_range_of_pow_one m)
  have hn₁ : D_N n₁' = n.1 := Classical.choose_spec (mem_range_of_pow_one n)
  rw [unipBilin11Raw, Submodule.Quotient.eq]
  refine ⟨Submodule.sub_mem _
      (unipBilin11_mem B hB (LinearMap.mem_ker.mp m.2.1) (LinearMap.mem_ker.mp n.2.1) hm₁ hn₁).1
      (unipBilin11_mem B hB (LinearMap.mem_ker.mp m.2.1) (LinearMap.mem_ker.mp n.2.1) hm' hn').1,
    by
      rw [pow_one]
      refine ⟨B m₁' (n₁' - n') - B (m₁' - m') n', ?_⟩
      change D_Q (B m₁' (n₁' - n') - B (m₁' - m') n') =
        (B m.1 n₁' - B m₁' n.1) - (B m.1 n' - B m' n.1)
      rw [map_sub, hB, hB]
      simp only [map_sub, hm₁, hm', hn₁, hn', sub_self, map_zero, LinearMap.zero_apply, add_zero,
        LinearMap.sub_apply]
      abel⟩

private noncomputable def unipBilin11Right (m : ↥(ker D_M ⊓ range (D_M ^ 1))) :
    BottomLayer D_N 1 →ₗ[R] BottomLayer D_Q 0 :=
  Submodule.liftQ _
    { toFun := unipBilin11Raw B hB m
      map_add' := fun n₁ n₂ => by
        obtain ⟨m', hm'⟩ := mem_range_of_pow_one m
        obtain ⟨n₁', hn₁'⟩ := mem_range_of_pow_one n₁
        obtain ⟨n₂', hn₂'⟩ := mem_range_of_pow_one n₂
        have h12 : D_N (n₁' + n₂') = (n₁ + n₂).1 := by rw [map_add, hn₁', hn₂']; rfl
        rw [unipBilin11Raw_eq B hB hm' h12, unipBilin11Raw_eq B hB hm' hn₁',
          unipBilin11Raw_eq B hB hm' hn₂', ← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
          simp only [Submodule.coe_add, map_add]
          abel)
      map_smul' := fun c n => by
        obtain ⟨m', hm'⟩ := mem_range_of_pow_one m
        obtain ⟨n', hn'⟩ := mem_range_of_pow_one n
        have hcn : D_N (c • n') = (c • n).1 := by rw [map_smul, hn']; rfl
        rw [RingHom.id_apply, unipBilin11Raw_eq B hB hm' hcn,
          unipBilin11Raw_eq B hB hm' hn', ← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext <| by simp [smul_sub]) }
    (fun n hn => by
      change unipBilin11Raw B hB m n = 0
      obtain ⟨m', hm'⟩ := mem_range_of_pow_one m
      obtain ⟨y'', hy''⟩ := (Submodule.mem_inf.mp hn).2
      have hn' : D_N (D_N y'') = n.1 := by simpa [sq, Module.End.mul_apply] using hy''
      rw [unipBilin11Raw_eq B hB hm' hn', Submodule.Quotient.mk_eq_zero]
      refine ⟨(unipBilin11_mem B hB (LinearMap.mem_ker.mp m.2.1)
          (LinearMap.mem_ker.mp n.2.1) hm' hn').1, by
        rw [pow_one]
        refine ⟨2 • B m.1 y'' + B m.1 (D_N y'') - B m' (D_N y''), ?_⟩
        change D_Q (2 • B m.1 y'' + B m.1 (D_N y'') - B m' (D_N y'')) = B m.1 (D_N y'') - B m' n.1
        rw [map_sub, map_add, map_nsmul, hB, hB, hB, LinearMap.mem_ker.mp m.2.1, hm', hn']
        simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero, two_nsmul]
        abel⟩)

/-- Induced `(1, 1) → 0` bilinear pairing on `BottomLayer`, sending `(⟦D_M m'⟧, ⟦D_N n'⟧)` to
`⟦B m n' - B m' n⟧` over an arbitrary `[CommRing R]` (zero characteristic or unit hypotheses). -/
noncomputable def unipBilin11 :
    BottomLayer D_M 1 →ₗ[R] BottomLayer D_N 1 →ₗ[R] BottomLayer D_Q 0 := by
  have hflip : ∀ (m : ↥(ker D_M ⊓ range (D_M ^ 1))) (n : ↥(ker D_N ⊓ range (D_N ^ 1))),
      unipBilin11Right B hB m (Submodule.Quotient.mk n) =
        -unipBilin11Right B.flip hB.flip n (Submodule.Quotient.mk m) := fun m n => by
    obtain ⟨m', hm'⟩ := mem_range_of_pow_one m
    obtain ⟨n', hn'⟩ := mem_range_of_pow_one n
    change unipBilin11Raw B hB m n = -unipBilin11Raw B.flip hB.flip n m
    rw [unipBilin11Raw_eq B hB hm' hn', unipBilin11Raw_eq B.flip hB.flip hn' hm',
      ← Submodule.Quotient.mk_neg]
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
      change B m.1 n' - B m' n.1 = -(B m' n.1 - B m.1 n')
      abel)
  refine Submodule.liftQ _
    { toFun := unipBilin11Right B hB
      map_add' := fun m₁ m₂ => LinearMap.ext fun y =>
        Submodule.Quotient.induction_on _ y fun n => by
          rw [LinearMap.add_apply, hflip, hflip, hflip, Submodule.Quotient.mk_add, map_add,
            neg_add]
      map_smul' := fun c m => LinearMap.ext fun y =>
        Submodule.Quotient.induction_on _ y fun n => by
          rw [RingHom.id_apply, LinearMap.smul_apply, hflip, hflip, Submodule.Quotient.mk_smul,
            map_smul, smul_neg] }
    (fun m hm => LinearMap.ext fun y => Submodule.Quotient.induction_on _ y fun n => by
      change unipBilin11Right B hB m (Submodule.Quotient.mk n) = 0
      rw [hflip, (Submodule.Quotient.mk_eq_zero _).mpr hm, map_zero, neg_zero])

section Bilin11Props
variable {m : ↥(ker D_M ⊓ range (D_M ^ 1))} {n : ↥(ker D_N ⊓ range (D_N ^ 1))}

theorem unipBilin11_mk {m' : M} {n' : N} (hm' : D_M m' = m.1) (hn' : D_N n' = n.1) :
    unipBilin11 B hB (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n' - B m' n.1,
        unipBilin11_mem B hB (LinearMap.mem_ker.mp m.2.1) (LinearMap.mem_ker.mp n.2.1) hm' hn'⟩ :=
  unipBilin11Raw_eq B hB hm' hn'

/-- Pointwise/lift-wise `ε`-signed commutativity for `unipBilin11` (sign `-ε`, serving both
commutative `ε = 1` and graded-commutative `ε = ±1` algebras). -/
theorem unipBilin11_signed_comm {B' : N →ₗ[R] M →ₗ[R] Q} (hB' : IsUnipBilin D_N D_M D_Q B')
    (ε : R) {m' : M} {n' : N} (hm' : D_M m' = m.1) (hn' : D_N n' = n.1)
    (h1 : B m.1 n' = ε • B' n' m.1) (h2 : B m' n.1 = ε • B' n.1 m') :
    unipBilin11 B hB (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      (-ε) • unipBilin11 B' hB' (Submodule.Quotient.mk n) (Submodule.Quotient.mk m) := by
  rw [unipBilin11_mk B hB hm' hn', unipBilin11_mk B' hB' hn' hm', ← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change B m.1 n' - B m' n.1 = (-ε) • (B' n.1 m' - B' n' m.1)
  rw [h1, h2, smul_sub, neg_smul, neg_smul]
  abel

end Bilin11Props

/-- Flip skew-symmetry of `unipBilin11`, specializing `unipBilin11_signed_comm` at `ε = 1`. -/
theorem unipBilin11_flip (x : BottomLayer D_M 1) (y : BottomLayer D_N 1) :
    unipBilin11 B.flip hB.flip y x = -unipBilin11 B hB x y := by
  induction x using BottomLayer.induction_on_one with | h _ _ hm' =>
  induction y using BottomLayer.induction_on_one with | h _ _ hn' =>
  simpa using unipBilin11_signed_comm B.flip hB.flip hB 1 hn' hm' (by simp) (by simp)

section SignedComm

variable {B' : N →ₗ[R] M →ₗ[R] Q} (hB' : IsUnipBilin D_N D_M D_Q B')
include hB'

/-- Pointwise `ε`-signed commutativity for `unipBilinLeft` vs `unipBilinRight` (sign `+ε`). -/
theorem unipBilinLeft_signed_comm (k : ℕ) (hu : IsUnit ((k + 1 : ℕ) : R)) (ε : R)
    (m : ↥(ker D_M ⊓ range (D_M ^ 0))) (n : ↥(ker D_N ⊓ range (D_N ^ k)))
    (hcomm : B m.1 n.1 = ε • B' n.1 m.1) :
    unipBilinLeft B hB k hu (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      ε • unipBilinRight B' hB' k hu (Submodule.Quotient.mk n) (Submodule.Quotient.mk m) := by
  rw [unipBilinLeft_mk, unipBilinRight_mk, ← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hcomm)

end SignedComm

section Naturality

variable {M' N' Q' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  [AddCommGroup Q'] [Module R Q']
  {D_M' : Module.End R M'} {D_N' : Module.End R N'} {D_Q' : Module.End R Q'}
  {B' : M' →ₗ[R] N' →ₗ[R] Q'} (hB' : IsUnipBilin D_M' D_N' D_Q' B')
  {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} {h : Q →ₗ[R] Q'}
  (hf : f ∘ₗ D_M = D_M' ∘ₗ f) (hg : g ∘ₗ D_N = D_N' ∘ₗ g) (hh : h ∘ₗ D_Q = D_Q' ∘ₗ h)
  (hnat : ∀ m n, h (B m n) = B' (f m) (g n))
include hB' hf hg hh hnat

theorem unipBilinLeft_comp (k : ℕ) (hu : IsUnit ((k + 1 : ℕ) : R))
    (x : BottomLayer D_M 0) (y : BottomLayer D_N k) :
    BottomLayer.map hh k (unipBilinLeft B hB k hu x y) =
      unipBilinLeft B' hB' k hu (BottomLayer.map hf 0 x) (BottomLayer.map hg k y) :=
  Quotient.inductionOn₂ x y fun m n => congrArg Submodule.Quotient.mk (Subtype.ext (hnat m.1 n.1))

theorem unipBilinRight_comp (k : ℕ) (hu : IsUnit ((k + 1 : ℕ) : R))
    (x : BottomLayer D_M k) (y : BottomLayer D_N 0) :
    BottomLayer.map hh k (unipBilinRight B hB k hu x y) =
      unipBilinRight B' hB' k hu (BottomLayer.map hf k x) (BottomLayer.map hg 0 y) :=
  unipBilinLeft_comp B.flip hB.flip hB'.flip hg hf hh (fun n m => hnat m n) k hu y x

theorem unipBilin11_comp (x : BottomLayer D_M 1) (y : BottomLayer D_N 1) :
    BottomLayer.map hh 0 (unipBilin11 B hB x y) =
      unipBilin11 B' hB' (BottomLayer.map hf 1 x) (BottomLayer.map hg 1 y) := by
  induction x using BottomLayer.induction_on_one with | h m m' hm' =>
  induction y using BottomLayer.induction_on_one with | h n n' hn' =>
  have hfm' : D_M' (f m') = f m.1 := by rw [← hm', ← comp_apply, ← hf, comp_apply]
  have hgn' : D_N' (g n') = g n.1 := by rw [← hn', ← comp_apply, ← hg, comp_apply]
  rw [unipBilin11_mk B hB hm' hn']
  change Submodule.Quotient.mk _ =
    unipBilin11 B' hB' (Submodule.Quotient.mk _) (Submodule.Quotient.mk _)
  rw [unipBilin11_mk B' hB' hfm' hgn']
  exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
    change h (B m.1 n' - B m' n.1) = B' (f m.1) (g n') - B' (f m') (g n.1)
    rw [map_sub, hnat, hnat])

end Naturality

end UnipBilin

section Associativity

variable {R M N L P₁₂ P₂₃ Q : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P₁₂] [Module R P₁₂]
  [AddCommGroup P₂₃] [Module R P₂₃] [AddCommGroup Q] [Module R Q]
  {D_M : Module.End R M} {D_N : Module.End R N} {D_L : Module.End R L}
  {D₁₂ : Module.End R P₁₂} {D₂₃ : Module.End R P₂₃} {D_Q : Module.End R Q}
  {B₁₂ : M →ₗ[R] N →ₗ[R] P₁₂} {B_L : P₁₂ →ₗ[R] L →ₗ[R] Q}
  {B₂₃ : N →ₗ[R] L →ₗ[R] P₂₃} {B_R : M →ₗ[R] P₂₃ →ₗ[R] Q}
  (h₁₂ : IsUnipBilin D_M D_N D₁₂ B₁₂) (hL : IsUnipBilin D₁₂ D_L D_Q B_L)
  (h₂₃ : IsUnipBilin D_N D_L D₂₃ B₂₃) (hR : IsUnipBilin D_M D₂₃ D_Q B_R)
  (hassoc : ∀ m n l, B_L (B₁₂ m n) l = B_R m (B₂₃ n l))
include hassoc

/-- Associativity laws `(0, 0, k)`, `(0, k, 0)`, and `(k, 0, 0)` requiring only
`hu : IsUnit ((k + 1 : ℕ) : R)`. -/
theorem unipBilin_assoc_zero (k : ℕ) (hu : IsUnit ((k + 1 : ℕ) : R)) :
    (∀ (x : BottomLayer D_M 0) (y : BottomLayer D_N 0) (z : BottomLayer D_L k),
      unipBilinLeft B_L hL k hu (unipBilinLeft B₁₂ h₁₂ 0 (by simp) x y) z =
        unipBilinLeft B_R hR k hu x (unipBilinLeft B₂₃ h₂₃ k hu y z)) ∧
    (∀ (x : BottomLayer D_M 0) (y : BottomLayer D_N k) (z : BottomLayer D_L 0),
      unipBilinRight B_L hL k hu (unipBilinLeft B₁₂ h₁₂ k hu x y) z =
        unipBilinLeft B_R hR k hu x (unipBilinRight B₂₃ h₂₃ k hu y z)) ∧
    (∀ (x : BottomLayer D_M k) (y : BottomLayer D_N 0) (z : BottomLayer D_L 0),
      unipBilinRight B_L hL k hu (unipBilinRight B₁₂ h₁₂ k hu x y) z =
        unipBilinRight B_R hR k hu x (unipBilinLeft B₂₃ h₂₃ 0 (by simp) y z)) :=
  ⟨fun x y z => Quotient.inductionOn₃ x y z fun m n l =>
      congrArg Submodule.Quotient.mk (Subtype.ext (hassoc m.1 n.1 l.1)),
   fun x y z => Quotient.inductionOn₃ x y z fun m n l =>
      congrArg Submodule.Quotient.mk (Subtype.ext (hassoc m.1 n.1 l.1)),
   fun x y z => Quotient.inductionOn₃ x y z fun m n l =>
      congrArg Submodule.Quotient.mk (Subtype.ext (hassoc m.1 n.1 l.1))⟩

/-- Associativity laws `(0, 1, 1)`, `(1, 1, 0)`, and `(1, 0, 1)` requiring only
`hu2 : IsUnit (2 : R)`. -/
theorem unipBilin_assoc_two_odd (hu2 : IsUnit (2 : R)) :
    (∀ (x : BottomLayer D_M 0) (y : BottomLayer D_N 1) (z : BottomLayer D_L 1),
      unipBilin11 B_L hL (unipBilinLeft B₁₂ h₁₂ 1 (by simpa using hu2) x y) z =
        unipBilinLeft B_R hR 0 (by simp) x (unipBilin11 B₂₃ h₂₃ y z)) ∧
    (∀ (x : BottomLayer D_M 1) (y : BottomLayer D_N 1) (z : BottomLayer D_L 0),
      unipBilinRight B_L hL 0 (by simp) (unipBilin11 B₁₂ h₁₂ x y) z =
        unipBilin11 B_R hR x (unipBilinRight B₂₃ h₂₃ 1 (by simpa using hu2) y z)) ∧
    (∀ (x : BottomLayer D_M 1) (y : BottomLayer D_N 0) (z : BottomLayer D_L 1),
      unipBilin11 B_L hL (unipBilinRight B₁₂ h₁₂ 1 (by simpa using hu2) x y) z =
        unipBilin11 B_R hR x (unipBilinLeft B₂₃ h₂₃ 1 (by simpa using hu2) y z)) := by
  refine ⟨fun x y z => ?_, fun x y z => ?_, fun x y z => ?_⟩
  · induction x using Submodule.Quotient.induction_on with | _ m =>
    induction y using BottomLayer.induction_on_one with | h n n' hn' =>
    induction z using BottomLayer.induction_on_one with | h l l' hl' =>
    have h12' : D₁₂ (B₁₂ m.1 n') = B₁₂ m.1 n.1 := by
      simpa [hn'] using h₁₂.pow_right (LinearMap.mem_ker.mp m.2.1) n' 1
    rw [unipBilinLeft_mk, unipBilin11_mk B_L hL h12' hl',
      unipBilin11_mk B₂₃ h₂₃ hn' hl', unipBilinLeft_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
      change B_L (B₁₂ m.1 n.1) l' - B_L (B₁₂ m.1 n') l.1 = B_R m.1 (B₂₃ n.1 l' - B₂₃ n' l.1)
      rw [map_sub, hassoc, hassoc])
  · induction x using BottomLayer.induction_on_one with | h m m' hm' =>
    induction y using BottomLayer.induction_on_one with | h n n' hn' =>
    induction z using Submodule.Quotient.induction_on with | _ l =>
    have h23' : D₂₃ (B₂₃ n' l.1) = B₂₃ n.1 l.1 := by
      simpa [hn'] using h₂₃.pow_left n' (LinearMap.mem_ker.mp l.2.1) 1
    rw [unipBilin11_mk B₁₂ h₁₂ hm' hn', unipBilinRight_mk, unipBilinRight_mk,
      unipBilin11_mk B_R hR hm' h23']
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
      change B_L (B₁₂ m.1 n' - B₁₂ m' n.1) l.1 = B_R m.1 (B₂₃ n' l.1) - B_R m' (B₂₃ n.1 l.1)
      rw [map_sub, LinearMap.sub_apply, hassoc, hassoc])
  · induction x using BottomLayer.induction_on_one with | h m m' hm' =>
    induction y using Submodule.Quotient.induction_on with | _ n =>
    induction z using BottomLayer.induction_on_one with | h l l' hl' =>
    have h12' : D₁₂ (B₁₂ m' n.1) = B₁₂ m.1 n.1 := by
      simpa [hm'] using h₁₂.pow_left m' (LinearMap.mem_ker.mp n.2.1) 1
    have h23' : D₂₃ (B₂₃ n.1 l') = B₂₃ n.1 l.1 := by
      simpa [hl'] using h₂₃.pow_right (LinearMap.mem_ker.mp n.2.1) l' 1
    rw [unipBilinRight_mk, unipBilin11_mk B_L hL h12' hl', unipBilinLeft_mk,
      unipBilin11_mk B_R hR hm' h23']
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| by
      change B_L (B₁₂ m.1 n.1) l' - B_L (B₁₂ m' n.1) l.1 =
        B_R m.1 (B₂₃ n.1 l') - B_R m' (B₂₃ n.1 l.1)
      rw [hassoc, hassoc])

/-- The `(1, 1, 1)` associativity law on `BottomLayer _ 1`, requiring only `(3 : R) = 0`. -/
theorem unipBilin_assoc_111 (h3 : (3 : R) = 0)
    (x : BottomLayer D_M 1) (y : BottomLayer D_N 1) (z : BottomLayer D_L 1) :
    have hu2 : IsUnit ((1 + 1 : ℕ) : R) :=
      isUnit_iff_exists_inv.mpr ⟨(2 : R), by
        have h : (2 : R) * 2 = (3 : R) + 1 := by norm_num
        simpa [h3] using h⟩
    unipBilinLeft B_L hL 1 hu2 (unipBilin11 B₁₂ h₁₂ x y) z =
      unipBilinRight B_R hR 1 hu2 x (unipBilin11 B₂₃ h₂₃ y z) := by
  intro hu2
  induction x using BottomLayer.induction_on_one with | h m m' hm' =>
  induction y using BottomLayer.induction_on_one with | h n n' hn' =>
  induction z using BottomLayer.induction_on_one with | h l l' hl' =>
  rw [unipBilin11_mk B₁₂ h₁₂ hm' hn', unipBilinLeft_mk,
    unipBilin11_mk B₂₃ h₂₃ hn' hl', unipBilinRight_mk, Submodule.Quotient.eq]
  refine ⟨by rw [Submodule.subtype_apply]; exact (Submodule.mem_inf.mp (Submodule.coe_mem _)).1,
    ⟨B_L (B₁₂ m' n') l', ?_⟩⟩
  have hstep : ∀ a b c, D_Q (B_L (B₁₂ a b) c) =
      B_L (B₁₂ (D_M a) b) c + B_L (B₁₂ a (D_N b)) c + B_L (B₁₂ (D_M a) (D_N b)) c +
      B_L (B₁₂ a b) (D_L c) + B_L (B₁₂ (D_M a) b) (D_L c) +
      B_L (B₁₂ a (D_N b)) (D_L c) + B_L (B₁₂ (D_M a) (D_N b)) (D_L c) := fun a b c => by
    rw [hL, h₁₂]
    simp only [map_add, LinearMap.add_apply]
    abel
  have h3q (q : Q) : q + q + q = 0 := by
    simpa [succ_nsmul] using
      (by rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat, h3, zero_smul] : (3 : ℕ) • q = 0)
  have h2eq : ∀ q : Q, q + q = -q := fun q => eq_neg_of_add_eq_zero_left (h3q q)
  change (D_Q ^ 2) (B_L (B₁₂ m' n') l') =
    B_L (B₁₂ m.1 n' - B₁₂ m' n.1) l.1 - B_R m.1 (B₂₃ n.1 l' - B₂₃ n' l.1)
  rw [sq, Module.End.mul_apply, hstep m' n' l', hm', hn', hl', map_sub, LinearMap.sub_apply,
    map_sub, ← hassoc, ← hassoc]
  simp only [map_add, hstep, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp n.2.1,
    LinearMap.mem_ker.mp l.2.1, hm', hn', hl', map_zero, LinearMap.zero_apply, add_zero, zero_add]
  set t₁ := B_L (B₁₂ m.1 n') l.1
  set t₂ := B_L (B₁₂ m' n.1) l.1
  set t₃ := B_L (B₁₂ m.1 n.1) l'
  set t₀ := B_L (B₁₂ m.1 n.1) l.1
  have hsum : t₃ + t₁ + t₀ + (t₃ + t₂ + t₀) + t₀ + (t₁ + t₂ + t₀) + t₀ + t₀ =
      (t₁ + t₁) + (t₂ + t₂) + (t₃ + t₃) + (t₀ + t₀ + t₀) + (t₀ + t₀ + t₀) := by abel
  rw [hsum, h3q t₀, add_zero, add_zero, h2eq t₂, h2eq t₃]
  abel

end Associativity

end Module.End
