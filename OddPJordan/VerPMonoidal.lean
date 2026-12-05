module

public import OddPJordan.VerPAndGreenRecurrence

set_option linter.style.header false

/-!
# General `Ver_p` Bilinear Layer Maps and the `p = 3` Monoidal Specialization (`Ver_3 ≃ sVec_K`)

Constructs the `p`-generic unipotent bilinear layer maps on `BottomLayer D c` (`F_c`), together
with the full `p = 3` symmetric monoidal structure (`Ver_3 ≃ sVec_K`) and `Ver3Alg`:

1. **General prime `p` (`[Fact p.Prime] [CharP K p]`)**:
   * `IsUnipBilin DM DN DQ B`: `C_p`-equivariance of a bilinear pairing `B : M →ₗ[K] N →ₗ[K] Q`
     (`DQ (B m n) = B (DM m) n + B m (DN n) + B (DM m) (DN n)`).
   * `verPBilin11`: `F_1(DM) →ₗ[K] F_1(DN) →ₗ[K] F_1(DQ)` (works over any field `K`).
   * `verPBilin1c`, `verPBilinc1`: `F_1(DM) →ₗ[K] F_c(DN) →ₗ[K] F_c(DQ)` and
     `F_c(DM) →ₗ[K] F_1(DN) →ₗ[K] F_c(DQ)` for all `1 ≤ c ≤ p - 1`, proved via the exact
     `k`-fold formula `DQ^k (B m' n') = k • B m (DN^(k-1) n') + B m' (DN^k n') + k • B m (DN^k n')`.
   * Naturality (`verPBilin11_comp`, `verPBilin1c_comp`, `verPBilinc1_comp`) and associativity
     (`verPBilin_assoc_111`, `verPBilin_assoc_11c`, `verPBilin_assoc_1c1`, `verPBilin_assoc_c11`).

2. **Specialization to `p = 3` (`[CharP K 3]`)**:
   * `ver3Bilin22`: odd × odd pairing `F_2(DM) →ₗ[K] F_2(DN) →ₗ[K] F_1(DQ)`, with naturality,
     super-symmetry (`ver3Bilin22_flip`), and the remaining 4 associativity laws.
   * `Ver3Alg K P`: turns any `K`-algebra `R` with `P : R →ₐ[K] R` into a `K`-algebra
     `F_1(P - 1) × F_2(P - 1)` with functorial homomorphisms `Ver3Alg.map`, square-zero odd
     elements for commutative `R` (`Ver3Alg.odd_sq_zero`), and commuting odd elements when lifts
     anti-commute (`Ver3Alg.odd_comm`).
   * `ver3TensorEquiv₁`, `ver3TensorEquiv₂`: explicit `K`-linear monoidal isomorphisms
     `F_1(M ⊗ N) ≃ₗ F_1(M) ⊗ F_1(N) × F_2(M) ⊗ F_2(N)` and
     `F_2(M ⊗ N) ≃ₗ F_1(M) ⊗ F_2(N) × F_2(M) ⊗ F_1(N)` for all `DM ^ 3 = 0`, `DN ^ 3 = 0`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section GeneralVerPBilin

variable {K : Type*} [Field K]
variable {M N Q L MN NL : Type*}
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]
variable [AddCommGroup Q] [Module K Q]
variable [AddCommGroup L] [Module K L]
variable [AddCommGroup MN] [Module K MN]
variable [AddCommGroup NL] [Module K NL]

/-- Unipotent equivariance predicate for a bilinear map `B : M →ₗ[K] N →ₗ[K] Q` with respect to
shifts `DM`, `DN`, `DQ` (equivalently `B ((1 + DM) m) ((1 + DN) n) = (1 + DQ) (B m n)`). -/
def IsUnipBilin (DM : Module.End K M) (DN : Module.End K N) (DQ : Module.End K Q)
    (B : M →ₗ[K] N →ₗ[K] Q) : Prop :=
  ∀ m n, DQ (B m n) = B (DM m) n + B m (DN n) + B (DM m) (DN n)

lemma isUnipBilin_flip {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B) :
    IsUnipBilin DN DM DQ B.flip := fun n m ↦ by
  simp only [LinearMap.flip_apply, hB m n]; abel

lemma isUnipBilin_tensorMk (DM : Module.End K M) (DN : Module.End K N) :
    IsUnipBilin DM DN (tensorDiff DM DN) (TensorProduct.mk K M N) := fun m n ↦ by
  simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, TensorProduct.mk_apply,
    TensorProduct.map_tmul, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

lemma isUnipBilin_algMul {R : Type*} [Ring R] [Algebra K R] (P : R →ₐ[K] R) :
    IsUnipBilin (P.toLinearMap - 1) (P.toLinearMap - 1) (P.toLinearMap - 1)
      (LinearMap.mul K R) := by
  intro x y
  simp only [LinearMap.mul_apply', LinearMap.sub_apply, AlgHom.toLinearMap_apply,
    Module.End.one_apply, map_mul, mul_sub, sub_mul]
  abel

lemma mem_layerNum_one {DM : Module.End K M} {m : M} (hm : DM m = 0) :
    m ∈ layerNum DM 1 :=
  ⟨LinearMap.mem_ker.mpr hm, ⟨m, by simp⟩⟩

lemma mem_layerNum_of_pow {DM : Module.End K M} {c : ℕ} {m m' : M}
    (hm : DM m = 0) (hm' : (DM ^ (c - 1)) m' = m) : m ∈ layerNum DM c :=
  ⟨LinearMap.mem_ker.mpr hm, ⟨m', hm'⟩⟩

lemma mkQ_eq_zero_of_mem_range_pow {DM : Module.End K M} {c : ℕ} {v : layerNum DM c}
    (hv : v.1 ∈ LinearMap.range (DM ^ c)) :
    (Submodule.Quotient.mk v : BottomLayer DM c) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨v.2.1, hv⟩

lemma isUnipBilin_pow_right {DM : Module.End K M} {DN : Module.End K N}
    {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {m : M} (hm : DM m = 0) (k : ℕ) (n : N) :
    (DQ ^ k) (B m n) = B m ((DN ^ k) n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hB, hm,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply, zero_add, add_zero]

lemma isUnipBilin_pow_left {DM : Module.End K M} {DN : Module.End K N}
    {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {n : N} (hn : DN n = 0) (k : ℕ) (m : M) :
    (DQ ^ k) (B m n) = B ((DM ^ k) m) n :=
  isUnipBilin_pow_right (isUnipBilin_flip hB) hn k m

/-- Exact `k`-fold power identity for `DQ ^ k (B m' n')` when `DM m' = m` and `DM m = 0`. -/
lemma isUnipBilin_pow_of_sq_zero_left {DM : Module.End K M} {DN : Module.End K N}
    {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {m m' : M} (hm : DM m = 0) (hm' : DM m' = m) (n' : N) :
    ∀ k : ℕ, 1 ≤ k →
      (DQ ^ k) (B m' n') =
        (k : K) • B m ((DN ^ (k - 1)) n') + B m' ((DN ^ k) n') + (k : K) • B m ((DN ^ k) n') := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, pow_one, Nat.cast_one, one_smul, Nat.sub_self, pow_zero,
        Module.End.one_apply]
      rw [hB, hm']
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := Nat.succ_pos _
      rw [pow_succ', Module.End.mul_apply, ih hk1]
      simp only [map_add, map_smul, Nat.add_sub_cancel]
      have h1 : ∀ u : N, DQ (B m u) = B m (DN u) := fun u ↦ by
        simpa [pow_one] using isUnipBilin_pow_right hB hm 1 u
      rw [h1, h1, hB, hm']
      have hstep : ∀ (t : ℕ), DN ((DN ^ t) n') = (DN ^ (t + 1)) n' := fun t ↦ by
        rw [pow_succ', Module.End.mul_apply]
      rw [hstep k', hstep (k' + 1)]
      have hcast : ((k' + 1 + 1 : ℕ) : K) = ((k' + 1 : ℕ) : K) + 1 := by push_cast; ring
      rw [hcast, add_smul, add_smul, one_smul, one_smul]
      abel

/-- General `F_1 × F_1 → F_1` bilinear pairing `[m], [n] ↦ [B m n]` (valid over any field `K`). -/
noncomputable def verPBilin11 {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) :
    BottomLayer DM 1 →ₗ[K] BottomLayer DN 1 →ₗ[K] BottomLayer DQ 1 :=
  let inner (m : layerNum DM 1) : BottomLayer DN 1 →ₗ[K] BottomLayer DQ 1 :=
    Submodule.liftQ (layerDen DN 1)
      { toFun := fun (y : layerNum DN 1) ↦
          Submodule.Quotient.mk ⟨B m.1 y.1, mem_layerNum_one (by
            rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp y.2.1]; simp)⟩
        map_add' := fun y₁ y₂ ↦ by
          rw [← Submodule.Quotient.mk_add]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add (B m.1) y₁.1 y₂.1))
        map_smul' := fun r y ↦ by
          rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul (B m.1) r y.1)) }
      (by
        intro y hy
        rw [LinearMap.mem_ker]
        rcases hy.2 with ⟨y', hy'⟩
        apply mkQ_eq_zero_of_mem_range_pow
        refine ⟨B m.1 y', ?_⟩
        rw [pow_one, hB, LinearMap.mem_ker.mp m.2.1]
        simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero]
        exact congrArg (B m.1) (by simpa [pow_one] using hy'))
  Submodule.liftQ (layerDen DM 1)
    { toFun := inner
      map_add' := fun m₁ m₂ ↦ by
        apply LinearMap.ext; intro n
        induction n using Submodule.Quotient.induction_on with
        | H y =>
          simp only [inner, LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.coe_mk,
            AddHom.coe_mk, ← Submodule.Quotient.mk_add]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
      map_smul' := fun r m ↦ by
        apply LinearMap.ext; intro n
        induction n using Submodule.Quotient.induction_on with
        | H y =>
          simp only [inner, RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply,
            LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.Quotient.mk_smul]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp)) }
    (by
      intro m hm
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro n
      induction n using Submodule.Quotient.induction_on with
      | H y =>
        simp only [inner, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply]
        rcases hm.2 with ⟨m', hm'⟩
        apply mkQ_eq_zero_of_mem_range_pow
        refine ⟨B m' y.1, ?_⟩
        rw [pow_one, hB, LinearMap.mem_ker.mp y.2.1]
        simp only [map_zero, add_zero]
        exact congrArg (fun u ↦ B u y.1) (by simpa [pow_one] using hm'))

@[simp]
lemma verPBilin11_mk {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    (m : layerNum DM 1) (n : layerNum DN 1) :
    verPBilin11 B hB (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n.1, mem_layerNum_one (by
        rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp n.2.1]; simp)⟩ := rfl

/-- General `F_1 × F_c → F_c` bilinear pairing `[m], [n] ↦ [B m n]` for any prime `p` and
`1 ≤ c ≤ p - 1`. -/
noncomputable def verPBilin1c (p : ℕ) [Fact p.Prime] [CharP K p]
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    BottomLayer DM 1 →ₗ[K] BottomLayer DN c →ₗ[K] BottomLayer DQ c :=
  let inner (m : layerNum DM 1) : BottomLayer DN c →ₗ[K] BottomLayer DQ c :=
    Submodule.liftQ (layerDen DN c)
      { toFun := fun (y : layerNum DN c) ↦
          Submodule.Quotient.mk ⟨B m.1 y.1, by
            rcases y.2.2 with ⟨y', hy'⟩
            refine mem_layerNum_of_pow (m' := B m.1 y') ?_ ?_
            · rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp y.2.1]; simp
            · rw [isUnipBilin_pow_right hB (LinearMap.mem_ker.mp m.2.1) (c - 1) y', hy']⟩
        map_add' := fun y₁ y₂ ↦ by
          rw [← Submodule.Quotient.mk_add]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add (B m.1) y₁.1 y₂.1))
        map_smul' := fun r y ↦ by
          rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul (B m.1) r y.1)) }
      (by
        intro y hy
        rw [LinearMap.mem_ker]
        rcases hy.2 with ⟨y'', hy''⟩
        apply mkQ_eq_zero_of_mem_range_pow
        refine ⟨B m.1 y'', ?_⟩
        rw [isUnipBilin_pow_right hB (LinearMap.mem_ker.mp m.2.1) c y'']
        exact congrArg (B m.1) hy'')
  Submodule.liftQ (layerDen DM 1)
    { toFun := inner
      map_add' := fun m₁ m₂ ↦ by
        apply LinearMap.ext; intro n
        induction n using Submodule.Quotient.induction_on with
        | H y =>
          simp only [inner, LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.coe_mk,
            AddHom.coe_mk, ← Submodule.Quotient.mk_add]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
      map_smul' := fun r m ↦ by
        apply LinearMap.ext; intro n
        induction n using Submodule.Quotient.induction_on with
        | H y =>
          simp only [inner, RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply,
            LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.Quotient.mk_smul]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp)) }
    (by
      intro m hm
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro n
      induction n using Submodule.Quotient.induction_on with
      | H y =>
        simp only [inner, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply]
        rcases hm.2 with ⟨m', hm'⟩
        rcases y.2.2 with ⟨y', hy'⟩
        have hc_ne : (c : K) ≠ 0 := by
          intro h0
          have hdvd : p ∣ c := (CharP.cast_eq_zero_iff K p c).mp h0
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hcp)
        have hDNc : (DN ^ c) y' = 0 := by
          rw [show c = (c - 1) + 1 by omega, pow_succ', Module.End.mul_apply, hy',
            LinearMap.mem_ker.mp y.2.1]
        apply mkQ_eq_zero_of_mem_range_pow
        refine ⟨(c : K)⁻¹ • B m' y', ?_⟩
        rw [map_smul, isUnipBilin_pow_of_sq_zero_left hB (LinearMap.mem_ker.mp m.2.1)
          (by simpa [pow_one] using hm') y' c hc1, hy', hDNc]
        simp [smul_smul, inv_mul_cancel₀ hc_ne])

@[simp]
lemma verPBilin1c_mk (p : ℕ) [Fact p.Prime] [CharP K p]
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (m : layerNum DM 1) (n : layerNum DN c) :
    verPBilin1c p B hB hc1 hcp (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n.1, by
        rcases n.2.2 with ⟨n', hn'⟩
        refine mem_layerNum_of_pow (m' := B m.1 n') ?_ ?_
        · rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp n.2.1]; simp
        · rw [isUnipBilin_pow_right hB (LinearMap.mem_ker.mp m.2.1) (c - 1) n', hn']⟩ := rfl

/-- General `F_c × F_1 → F_c` bilinear pairing `[m], [n] ↦ [B m n]` for any prime `p` and
`1 ≤ c ≤ p - 1`. -/
noncomputable def verPBilinc1 (p : ℕ) [Fact p.Prime] [CharP K p]
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    BottomLayer DM c →ₗ[K] BottomLayer DN 1 →ₗ[K] BottomLayer DQ c :=
  (verPBilin1c p B.flip (isUnipBilin_flip hB) hc1 hcp).flip

@[simp]
lemma verPBilinc1_mk (p : ℕ) [Fact p.Prime] [CharP K p]
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (m : layerNum DM c) (n : layerNum DN 1) :
    verPBilinc1 p B hB hc1 hcp (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n.1, by
        rcases m.2.2 with ⟨m', hm'⟩
        refine mem_layerNum_of_pow (m' := B m' n.1) ?_ ?_
        · rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp n.2.1]; simp
        · rw [isUnipBilin_pow_left hB (LinearMap.mem_ker.mp n.2.1) (c - 1) m', hm']⟩ := rfl

lemma verPBilin11_comp {M' N' Q' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N'] [AddCommGroup Q'] [Module K Q']
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    {DM' : Module.End K M'} {DN' : Module.End K N'} {DQ' : Module.End K Q'}
    {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {B' : M' →ₗ[K] N' →ₗ[K] Q'} (hB' : IsUnipBilin DM' DN' DQ' B')
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x))
    (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (h : Q →ₗ[K] Q') (hh : ∀ z, h (DQ z) = DQ' (h z))
    (heq : ∀ m n, h (B m n) = B' (f m) (g n))
    (x : BottomLayer DM 1) (y : BottomLayer DN 1) :
    bottomLayerHom DQ DQ' h hh 1 (verPBilin11 B hB x y) =
      verPBilin11 B' hB' (bottomLayerHom DM DM' f hf 1 x) (bottomLayerHom DN DN' g hg 1 y) := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      simp only [verPBilin11_mk, bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (heq m.1 n.1))

lemma verPBilin1c_comp (p : ℕ) [Fact p.Prime] [CharP K p]
    {M' N' Q' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N'] [AddCommGroup Q'] [Module K Q']
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    {DM' : Module.End K M'} {DN' : Module.End K N'} {DQ' : Module.End K Q'}
    {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {B' : M' →ₗ[K] N' →ₗ[K] Q'} (hB' : IsUnipBilin DM' DN' DQ' B')
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x))
    (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (h : Q →ₗ[K] Q') (hh : ∀ z, h (DQ z) = DQ' (h z))
    (heq : ∀ m n, h (B m n) = B' (f m) (g n))
    (x : BottomLayer DM 1) (y : BottomLayer DN c) :
    bottomLayerHom DQ DQ' h hh c (verPBilin1c p B hB hc1 hcp x y) =
      verPBilin1c p B' hB' hc1 hcp
        (bottomLayerHom DM DM' f hf 1 x) (bottomLayerHom DN DN' g hg c y) := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      simp only [verPBilin1c_mk, bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (heq m.1 n.1))

lemma verPBilinc1_comp (p : ℕ) [Fact p.Prime] [CharP K p]
    {M' N' Q' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N'] [AddCommGroup Q'] [Module K Q']
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    {DM' : Module.End K M'} {DN' : Module.End K N'} {DQ' : Module.End K Q'}
    {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {B' : M' →ₗ[K] N' →ₗ[K] Q'} (hB' : IsUnipBilin DM' DN' DQ' B')
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x))
    (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (h : Q →ₗ[K] Q') (hh : ∀ z, h (DQ z) = DQ' (h z))
    (heq : ∀ m n, h (B m n) = B' (f m) (g n))
    (x : BottomLayer DM c) (y : BottomLayer DN 1) :
    bottomLayerHom DQ DQ' h hh c (verPBilinc1 p B hB hc1 hcp x y) =
      verPBilinc1 p B' hB' hc1 hcp
        (bottomLayerHom DM DM' f hf c x) (bottomLayerHom DN DN' g hg 1 y) := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      simp only [verPBilinc1_mk, bottomLayerHom_mkQ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (heq m.1 n.1))

lemma verPBilin_assoc_111 {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L}
    {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL}
    {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23)
    (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l))
    (x : BottomLayer DM 1) (y : BottomLayer DN 1) (z : BottomLayer DL 1) :
    verPBilin11 BL hL (verPBilin11 B12 h12 x y) z =
      verPBilin11 BR hR x (verPBilin11 B23 h23 y z) := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      induction z using Submodule.Quotient.induction_on with
      | H l =>
        simp only [verPBilin11_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (hass m.1 n.1 l.1))

lemma verPBilin_assoc_11c (p : ℕ) [Fact p.Prime] [CharP K p] {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L}
    {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL}
    {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23)
    (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l))
    (x : BottomLayer DM 1) (y : BottomLayer DN 1) (z : BottomLayer DL c) :
    verPBilin1c p BL hL hc1 hcp (verPBilin11 B12 h12 x y) z =
      verPBilin1c p BR hR hc1 hcp x (verPBilin1c p B23 h23 hc1 hcp y z) := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      induction z using Submodule.Quotient.induction_on with
      | H l =>
        simp only [verPBilin11_mk, verPBilin1c_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (hass m.1 n.1 l.1))

lemma verPBilin_assoc_1c1 (p : ℕ) [Fact p.Prime] [CharP K p] {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L}
    {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL}
    {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23)
    (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l))
    (x : BottomLayer DM 1) (y : BottomLayer DN c) (z : BottomLayer DL 1) :
    verPBilinc1 p BL hL hc1 hcp (verPBilin1c p B12 h12 hc1 hcp x y) z =
      verPBilin1c p BR hR hc1 hcp x (verPBilinc1 p B23 h23 hc1 hcp y z) := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      induction z using Submodule.Quotient.induction_on with
      | H l =>
        simp only [verPBilin1c_mk, verPBilinc1_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (hass m.1 n.1 l.1))

lemma verPBilin_assoc_c11 (p : ℕ) [Fact p.Prime] [CharP K p] {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L}
    {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL}
    {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23)
    (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l))
    (x : BottomLayer DM c) (y : BottomLayer DN 1) (z : BottomLayer DL 1) :
    verPBilinc1 p BL hL hc1 hcp (verPBilinc1 p B12 h12 hc1 hcp x y) z =
      verPBilinc1 p BR hR hc1 hcp x (verPBilin11 B23 h23 y z) := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      induction z using Submodule.Quotient.induction_on with
      | H l =>
        simp only [verPBilin11_mk, verPBilinc1_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (hass m.1 n.1 l.1))

end GeneralVerPBilin

section Ver3Bilin

variable {K : Type*} [Field K]
variable {M N Q L MN NL : Type*}
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]
variable [AddCommGroup Q] [Module K Q]
variable [AddCommGroup L] [Module K L]
variable [AddCommGroup MN] [Module K MN]
variable [AddCommGroup NL] [Module K NL]

lemma ver3Bilin22_elem_ker {DM : Module.End K M} {DN : Module.End K N}
    {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {m m' : M} {n n' : N} (hm : DM m = 0) (hm' : DM m' = m)
    (hn : DN n = 0) (hn' : DN n' = n) :
    DQ (B m n' - B m' n) = 0 := by
  rw [map_sub, hB, hB, hm, hn, hm', hn']
  simp

lemma ver3Bilin22_mk_indep {DM : Module.End K M} {DN : Module.End K N}
    {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {m m₁' m₂' : M} {n n₁' n₂' : N} (hm : DM m = 0) (hm₁ : DM m₁' = m) (hm₂ : DM m₂' = m)
    (hn : DN n = 0) (hn₁ : DN n₁' = n) (hn₂ : DN n₂' = n) :
    (Submodule.Quotient.mk ⟨B m n₁' - B m₁' n,
        mem_layerNum_one (ver3Bilin22_elem_ker hB hm hm₁ hn hn₁)⟩ : BottomLayer DQ 1) =
      Submodule.Quotient.mk ⟨B m n₂' - B m₂' n,
        mem_layerNum_one (ver3Bilin22_elem_ker hB hm hm₂ hn hn₂)⟩ := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub]
  apply mkQ_eq_zero_of_mem_range_pow
  refine ⟨B m₁' (n₁' - n₂') - B (m₁' - m₂') n₂', ?_⟩
  have hdn : DN (n₁' - n₂') = 0 := by rw [map_sub, hn₁, hn₂, sub_self]
  have hdm : DM (m₁' - m₂') = 0 := by rw [map_sub, hm₁, hm₂, sub_self]
  rw [pow_one, map_sub, hB, hB, hdn, hdm, hm₁, hn₂]
  simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero, map_sub, LinearMap.sub_apply]
  change B m n₁' - B m n₂' - (B m₁' n - B m₂' n) = B m n₁' - B m₁' n - (B m n₂' - B m₂' n)
  abel

noncomputable def ver3Bilin22_raw {DM : Module.End K M} {DN : Module.End K N}
    {DQ : Module.End K Q} (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    (m : layerNum DM 2) (n : layerNum DN 2) : BottomLayer DQ 1 :=
  Submodule.Quotient.mk ⟨B m.1 (Classical.choose n.2.2) - B (Classical.choose m.2.2) n.1,
    mem_layerNum_one (ver3Bilin22_elem_ker hB (LinearMap.mem_ker.mp m.2.1)
      (by simpa [pow_one] using Classical.choose_spec m.2.2)
      (LinearMap.mem_ker.mp n.2.1)
      (by simpa [pow_one] using Classical.choose_spec n.2.2))⟩

lemma ver3Bilin22_raw_eq {DM : Module.End K M} {DN : Module.End K N}
    {DQ : Module.End K Q} (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    (m : layerNum DM 2) (n : layerNum DN 2) {m' : M} {n' : N}
    (hm' : DM m' = m.1) (hn' : DN n' = n.1) :
    ver3Bilin22_raw B hB m n =
      Submodule.Quotient.mk ⟨B m.1 n' - B m' n.1,
        mem_layerNum_one (ver3Bilin22_elem_ker hB (LinearMap.mem_ker.mp m.2.1) hm'
          (LinearMap.mem_ker.mp n.2.1) hn')⟩ :=
  ver3Bilin22_mk_indep hB (LinearMap.mem_ker.mp m.2.1)
    (by simpa [pow_one] using Classical.choose_spec m.2.2) hm'
    (LinearMap.mem_ker.mp n.2.1)
    (by simpa [pow_one] using Classical.choose_spec n.2.2) hn'

/-- Odd × Odd pairing `F_2(DM) →ₗ[K] F_2(DN) →ₗ[K] F_1(DQ)` in characteristic `3`:
`[m], [n] ↦ [B m n' - B m' n]` for lifts `DM m' = m`, `DN n' = n`. -/
noncomputable def ver3Bilin22 {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) :
    BottomLayer DM 2 →ₗ[K] BottomLayer DN 2 →ₗ[K] BottomLayer DQ 1 :=
  let inner (m : layerNum DM 2) : BottomLayer DN 2 →ₗ[K] BottomLayer DQ 1 :=
    Submodule.liftQ (layerDen DN 2)
      { toFun := fun (y : layerNum DN 2) ↦ ver3Bilin22_raw B hB m y
        map_add' := fun y₁ y₂ ↦ by
          rcases m.2.2 with ⟨m', hm'⟩
          rcases y₁.2.2 with ⟨y₁', hy₁'⟩
          rcases y₂.2.2 with ⟨y₂', hy₂'⟩
          have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
          have hy1 : DN y₁' = y₁.1 := by simpa [pow_one] using hy₁'
          have hy2 : DN y₂' = y₂.1 := by simpa [pow_one] using hy₂'
          rw [ver3Bilin22_raw_eq B hB m (y₁ + y₂) (m' := m') (n' := y₁' + y₂') hm1
              (by rw [map_add, hy1, hy2]; rfl),
            ver3Bilin22_raw_eq B hB m y₁ hm1 hy1, ver3Bilin22_raw_eq B hB m y₂ hm1 hy2,
            ← Submodule.Quotient.mk_add]
          refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
          change B m.1 (y₁' + y₂') - B m' (y₁.1 + y₂.1) =
            (B m.1 y₁' - B m' y₁.1) + (B m.1 y₂' - B m' y₂.1)
          simp only [map_add]; abel
        map_smul' := fun r y ↦ by
          rcases m.2.2 with ⟨m', hm'⟩
          rcases y.2.2 with ⟨y', hy'⟩
          have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
          have hy1 : DN y' = y.1 := by simpa [pow_one] using hy'
          rw [RingHom.id_apply,
            ver3Bilin22_raw_eq B hB m (r • y) hm1 (by rw [map_smul, hy1]; rfl),
            ver3Bilin22_raw_eq B hB m y hm1 hy1, ← Submodule.Quotient.mk_smul]
          refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
          change B m.1 (r • y') - B m' (r • y.1) = r • (B m.1 y' - B m' y.1)
          simp only [map_smul, smul_sub] }
      (by
        intro y hy
        rw [LinearMap.mem_ker]
        rcases m.2.2 with ⟨m', hm'⟩
        rcases hy.2 with ⟨y'', hy''⟩
        have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
        have hy1 : DN (DN y'') = y.1 := by simpa [pow_two, Module.End.mul_apply] using hy''
        change ver3Bilin22_raw B hB m y = 0
        rw [ver3Bilin22_raw_eq B hB m y hm1 hy1]
        apply mkQ_eq_zero_of_mem_range_pow
        refine ⟨(2 : K) • B m.1 y'' + B m.1 (DN y'') - B m' (DN y''), ?_⟩
        change (DQ ^ 1) ((2 : K) • B m.1 y'' + B m.1 (DN y'') - B m' (DN y'')) =
          B m.1 (DN y'') - B m' y.1
        rw [pow_one, map_sub, map_add, map_smul, hB, hB, hB, LinearMap.mem_ker.mp m.2.1, hm1, hy1]
        simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero, two_smul]
        abel)
  Submodule.liftQ (layerDen DM 2)
    { toFun := inner
      map_add' := fun m₁ m₂ ↦ by
        apply LinearMap.ext; intro n
        induction n using Submodule.Quotient.induction_on with
        | H y =>
          rcases m₁.2.2 with ⟨m₁', hm₁'⟩
          rcases m₂.2.2 with ⟨m₂', hm₂'⟩
          rcases y.2.2 with ⟨y', hy'⟩
          have hm1 : DM m₁' = m₁.1 := by simpa [pow_one] using hm₁'
          have hm2 : DM m₂' = m₂.1 := by simpa [pow_one] using hm₂'
          have hy1 : DN y' = y.1 := by simpa [pow_one] using hy'
          simp only [inner, LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
          rw [ver3Bilin22_raw_eq B hB (m₁ + m₂) y (m' := m₁' + m₂') (n' := y')
              (by rw [map_add, hm1, hm2]; rfl) hy1,
            ver3Bilin22_raw_eq B hB m₁ y hm1 hy1, ver3Bilin22_raw_eq B hB m₂ y hm2 hy1,
            ← Submodule.Quotient.mk_add]
          refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
          change B (m₁.1 + m₂.1) y' - B (m₁' + m₂') y.1 =
            (B m₁.1 y' - B m₁' y.1) + (B m₂.1 y' - B m₂' y.1)
          simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun r m ↦ by
        apply LinearMap.ext; intro n
        induction n using Submodule.Quotient.induction_on with
        | H y =>
          rcases m.2.2 with ⟨m', hm'⟩
          rcases y.2.2 with ⟨y', hy'⟩
          have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
          have hy1 : DN y' = y.1 := by simpa [pow_one] using hy'
          simp only [inner, RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [ver3Bilin22_raw_eq B hB (r • m) y (by rw [map_smul, hm1]; rfl) hy1,
            ver3Bilin22_raw_eq B hB m y hm1 hy1, ← Submodule.Quotient.mk_smul]
          refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
          change B (r • m.1) y' - B (r • m') y.1 = r • (B m.1 y' - B m' y.1)
          simp only [map_smul, LinearMap.smul_apply, smul_sub] }
    (by
      intro m hm
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro n
      induction n using Submodule.Quotient.induction_on with
      | H y =>
        simp only [inner, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply]
        rcases hm.2 with ⟨m'', hm''⟩
        rcases y.2.2 with ⟨y', hy'⟩
        have hm1 : DM (DM m'') = m.1 := by simpa [pow_two, Module.End.mul_apply] using hm''
        have hy1 : DN y' = y.1 := by simpa [pow_one] using hy'
        rw [ver3Bilin22_raw_eq B hB m y hm1 hy1]
        apply mkQ_eq_zero_of_mem_range_pow
        refine ⟨B (DM m'') y' - (2 : K) • B m'' y.1 - B (DM m'') y.1, ?_⟩
        change (DQ ^ 1) (B (DM m'') y' - (2 : K) • B m'' y.1 - B (DM m'') y.1) =
          B m.1 y' - B (DM m'') y.1
        rw [pow_one, map_sub, map_sub, map_smul, hB, hB, hB, LinearMap.mem_ker.mp y.2.1, hm1, hy1]
        simp only [map_zero, add_zero, two_smul]
        abel)

lemma ver3Bilin22_mk {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    (m : layerNum DM 2) (n : layerNum DN 2) {m' : M} {n' : N}
    (hm' : DM m' = m.1) (hn' : DN n' = n.1) :
    ver3Bilin22 B hB (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n' - B m' n.1,
        mem_layerNum_one (ver3Bilin22_elem_ker hB (LinearMap.mem_ker.mp m.2.1) hm'
          (LinearMap.mem_ker.mp n.2.1) hn')⟩ :=
  ver3Bilin22_raw_eq B hB m n hm' hn'

/-- Naturality of `ver3Bilin22` under intertwining linear maps. -/
lemma ver3Bilin22_comp {M' N' Q' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N'] [AddCommGroup Q'] [Module K Q']
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    {DM' : Module.End K M'} {DN' : Module.End K N'} {DQ' : Module.End K Q'}
    {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {B' : M' →ₗ[K] N' →ₗ[K] Q'} (hB' : IsUnipBilin DM' DN' DQ' B')
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x))
    (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (h : Q →ₗ[K] Q') (hh : ∀ z, h (DQ z) = DQ' (h z))
    (heq : ∀ m n, h (B m n) = B' (f m) (g n))
    (x : BottomLayer DM 2) (y : BottomLayer DN 2) :
    bottomLayerHom DQ DQ' h hh 1 (ver3Bilin22 B hB x y) =
      ver3Bilin22 B' hB' (bottomLayerHom DM DM' f hf 2 x) (bottomLayerHom DN DN' g hg 2 y) := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      rcases m.2.2 with ⟨m', hm'⟩
      rcases n.2.2 with ⟨n', hn'⟩
      have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
      have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
      have hm1' : DM' (f m') = f m.1 := by rw [← hf, hm1]
      have hn1' : DN' (g n') = g n.1 := by rw [← hg, hn1]
      rw [ver3Bilin22_mk B hB m n hm1 hn1, bottomLayerHom_mkQ, bottomLayerHom_mkQ,
        bottomLayerHom_mkQ, ver3Bilin22_mk B' hB' _ _ hm1' hn1']
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change h (B m.1 n' - B m' n.1) = B' (f m.1) (g n') - B' (f m') (g n.1)
      rw [map_sub, heq, heq]

/-- Super-symmetry on `F_2 × F_2`: flipping `B` negates `ver3Bilin22`. -/
lemma ver3Bilin22_flip {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    (x : BottomLayer DM 2) (y : BottomLayer DN 2) :
    ver3Bilin22 B.flip (isUnipBilin_flip hB) y x = -ver3Bilin22 B hB x y := by
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      rcases m.2.2 with ⟨m', hm'⟩
      rcases n.2.2 with ⟨n', hn'⟩
      have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
      have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
      rw [ver3Bilin22_mk B.flip _ n m hn1 hm1, ver3Bilin22_mk B hB m n hm1 hn1,
        ← Submodule.Quotient.mk_neg]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change B m' n.1 - B m.1 n' = -(B m.1 n' - B m' n.1)
      abel

section Assoc3

variable [CharP K 3]

private lemma three_smul_eq_zero_char3 {V : Type*} [AddCommGroup V] [Module K V] (v : V) :
    ((3 : ℕ) : K) • v = 0 := by
  rw [CharP.cast_eq_zero K 3, zero_smul]

variable {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L}
variable {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
variable {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL}
variable {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}

lemma ver3Bilin_assoc_122 (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23)
    (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l))
    (x : BottomLayer DM 1) (y : BottomLayer DN 2) (z : BottomLayer DL 2) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ver3Bilin22 BL hL (verPBilin1c 3 B12 h12 (by decide) (by decide) x y) z =
      verPBilin11 BR hR x (ver3Bilin22 B23 h23 y z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      induction z using Submodule.Quotient.induction_on with
      | H l =>
        rcases n.2.2 with ⟨n', hn'⟩
        rcases l.2.2 with ⟨l', hl'⟩
        have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
        have hl1 : DL l' = l.1 := by simpa [pow_one] using hl'
        have hmn' : DMN (B12 m.1 n') = B12 m.1 n.1 := by
          rw [h12, LinearMap.mem_ker.mp m.2.1, hn1]; simp
        rw [verPBilin1c_mk, ver3Bilin22_mk BL hL _ l hmn' hl1,
          ver3Bilin22_mk B23 h23 n l hn1 hl1, verPBilin11_mk]
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change BL (B12 m.1 n.1) l' - BL (B12 m.1 n') l.1 = BR m.1 (B23 n.1 l' - B23 n' l.1)
        rw [map_sub, hass, hass]

lemma ver3Bilin_assoc_221 (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23)
    (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l))
    (x : BottomLayer DM 2) (y : BottomLayer DN 2) (z : BottomLayer DL 1) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    verPBilin11 BL hL (ver3Bilin22 B12 h12 x y) z =
      ver3Bilin22 BR hR x (verPBilinc1 3 B23 h23 (by decide) (by decide) y z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      induction z using Submodule.Quotient.induction_on with
      | H l =>
        rcases m.2.2 with ⟨m', hm'⟩
        rcases n.2.2 with ⟨n', hn'⟩
        have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
        have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
        have hnl' : DNL (B23 n' l.1) = B23 n.1 l.1 := by
          rw [h23, LinearMap.mem_ker.mp l.2.1, hn1]; simp
        rw [ver3Bilin22_mk B12 h12 m n hm1 hn1, verPBilin11_mk,
          verPBilinc1_mk, ver3Bilin22_mk BR hR m _ hm1 hnl']
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change BL (B12 m.1 n' - B12 m' n.1) l.1 = BR m.1 (B23 n' l.1) - BR m' (B23 n.1 l.1)
        rw [map_sub, LinearMap.sub_apply, hass, hass]

lemma ver3Bilin_assoc_212 (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23)
    (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l))
    (x : BottomLayer DM 2) (y : BottomLayer DN 1) (z : BottomLayer DL 2) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ver3Bilin22 BL hL (verPBilinc1 3 B12 h12 (by decide) (by decide) x y) z =
      ver3Bilin22 BR hR x (verPBilin1c 3 B23 h23 (by decide) (by decide) y z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      induction z using Submodule.Quotient.induction_on with
      | H l =>
        rcases m.2.2 with ⟨m', hm'⟩
        rcases l.2.2 with ⟨l', hl'⟩
        have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
        have hl1 : DL l' = l.1 := by simpa [pow_one] using hl'
        have hmn' : DMN (B12 m' n.1) = B12 m.1 n.1 := by
          rw [h12, LinearMap.mem_ker.mp n.2.1, hm1]; simp
        have hnl' : DNL (B23 n.1 l') = B23 n.1 l.1 := by
          rw [h23, LinearMap.mem_ker.mp n.2.1, hl1]; simp
        rw [verPBilinc1_mk, ver3Bilin22_mk BL hL _ l hmn' hl1,
          verPBilin1c_mk, ver3Bilin22_mk BR hR m _ hm1 hnl']
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change BL (B12 m.1 n.1) l' - BL (B12 m' n.1) l.1 =
          BR m.1 (B23 n.1 l') - BR m' (B23 n.1 l.1)
        rw [hass, hass]

lemma ver3Bilin_assoc_222 (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23)
    (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l))
    (x : BottomLayer DM 2) (y : BottomLayer DN 2) (z : BottomLayer DL 2) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    verPBilin1c 3 BL hL (by decide) (by decide) (ver3Bilin22 B12 h12 x y) z =
      verPBilinc1 3 BR hR (by decide) (by decide) x (ver3Bilin22 B23 h23 y z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    induction y using Submodule.Quotient.induction_on with
    | H n =>
      induction z using Submodule.Quotient.induction_on with
      | H l =>
        rcases m.2.2 with ⟨m', hm'⟩
        rcases n.2.2 with ⟨n', hn'⟩
        rcases l.2.2 with ⟨l', hl'⟩
        have hm0 : DM m.1 = 0 := LinearMap.mem_ker.mp m.2.1
        have hn0 : DN n.1 = 0 := LinearMap.mem_ker.mp n.2.1
        have hl0 : DL l.1 = 0 := LinearMap.mem_ker.mp l.2.1
        have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
        have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
        have hl1 : DL l' = l.1 := by simpa [pow_one] using hl'
        rw [ver3Bilin22_mk B12 h12 m n hm1 hn1, verPBilin1c_mk,
          ver3Bilin22_mk B23 h23 n l hn1 hl1, verPBilinc1_mk,
          ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
        apply mkQ_eq_zero_of_mem_range_pow
        refine ⟨BL (B12 m' n') l', ?_⟩
        have hstep1 : DQ (BL (B12 m' n') l') =
            BL (B12 m.1 n') l' + BL (B12 m' n.1) l' + BL (B12 m.1 n.1) l' +
              BL (B12 m' n') l.1 + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1 +
              BL (B12 m.1 n.1) l.1 := by
          rw [hL, h12, hm1, hn1, hl1]
          simp only [map_add, LinearMap.add_apply]; abel
        have h3_sum : ∀ v : Q, v + v + v = 0 := fun v ↦ by
          have h := three_smul_eq_zero_char3 (K := K) v
          have h3 : ((3 : ℕ) : K) = 1 + 1 + 1 := by norm_num
          rw [h3, add_smul, add_smul, one_smul] at h
          exact h
        have hstep2 : (DQ ^ 2) (BL (B12 m' n') l') =
            (2 : K) • (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) := by
          have hL' : ∀ a b, DQ (BL a b) = BL (DMN a) b + BL a (DL b) + BL (DMN a) (DL b) := hL
          have h12' : ∀ a b, DMN (B12 a b) = B12 (DM a) b + B12 a (DN b) + B12 (DM a) (DN b) := h12
          rw [pow_two, Module.End.mul_apply, hstep1]
          simp only [map_add]
          simp_rw [hL', h12', hm0, hn0, hl0, hm1, hn1, hl1]
          simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero, map_add,
            LinearMap.add_apply]
          rw [two_smul]
          calc _ = (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) +
                  (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) +
                  (BL (B12 m.1 n.1) l.1 + BL (B12 m.1 n.1) l.1 + BL (B12 m.1 n.1) l.1) +
                  (BL (B12 m.1 n.1) l.1 + BL (B12 m.1 n.1) l.1 + BL (B12 m.1 n.1) l.1) := by
                abel
            _ = (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) +
                  (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) := by
                rw [h3_sum, add_zero, add_zero]
        rw [hstep2]
        change (2 : K) • (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) =
          BL (B12 m.1 n' - B12 m' n.1) l.1 - BR m.1 (B23 n.1 l' - B23 n' l.1)
        rw [map_sub, LinearMap.sub_apply, map_sub, ← hass, ← hass]
        have h2 : (2 : K) = -1 := by
          have h3 : ((3 : ℕ) : K) = 0 := CharP.cast_eq_zero K 3
          have : (2 : K) + 1 = ((3 : ℕ) : K) := by norm_num
          rw [h3] at this
          exact eq_neg_of_add_eq_zero_left this
        rw [h2, neg_one_smul]
        have hsub : -(BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) -
            (BL (B12 m.1 n') l.1 - BL (B12 m' n.1) l.1 -
              (BL (B12 m.1 n.1) l' - BL (B12 m.1 n') l.1)) =
            -(BL (B12 m.1 n') l.1 + BL (B12 m.1 n') l.1 + BL (B12 m.1 n') l.1) := by abel
        exact sub_eq_zero.mp (by rw [hsub, h3_sum, neg_zero])

end Assoc3

end Ver3Bilin

section Ver3Alg

variable {K : Type*} [Field K] [CharP K 3]

/-- The `Ver_3` super-algebra `F_1(P - 1) × F_2(P - 1)` associated to a `K`-algebra `R` with a
`K`-algebra endomorphism `P : R →ₐ[K] R`. -/
structure Ver3Alg (K : Type*) [Field K] [CharP K 3] {R : Type*} [Ring R] [Algebra K R]
    (P : R →ₐ[K] R) where
  even : BottomLayer (P.toLinearMap - 1) 1
  odd : BottomLayer (P.toLinearMap - 1) 2

namespace Ver3Alg

variable {R S : Type*} [Ring R] [Algebra K R] [Ring S] [Algebra K S]

@[ext]
lemma ext {P : R →ₐ[K] R} {x y : Ver3Alg K P} (h1 : x.even = y.even) (h2 : x.odd = y.odd) :
    x = y := by
  cases x; cases y; simp_all

instance (P : R →ₐ[K] R) : Zero (Ver3Alg K P) := ⟨⟨0, 0⟩⟩
instance (P : R →ₐ[K] R) : Add (Ver3Alg K P) := ⟨fun x y ↦ ⟨x.even + y.even, x.odd + y.odd⟩⟩
instance (P : R →ₐ[K] R) : Neg (Ver3Alg K P) := ⟨fun x ↦ ⟨-x.even, -x.odd⟩⟩
instance (P : R →ₐ[K] R) : Sub (Ver3Alg K P) := ⟨fun x y ↦ ⟨x.even - y.even, x.odd - y.odd⟩⟩
instance (P : R →ₐ[K] R) : SMul K (Ver3Alg K P) := ⟨fun r x ↦ ⟨r • x.even, r • x.odd⟩⟩

@[simp] lemma zero_even (P : R →ₐ[K] R) : (0 : Ver3Alg K P).even = 0 := rfl
@[simp] lemma zero_odd (P : R →ₐ[K] R) : (0 : Ver3Alg K P).odd = 0 := rfl
@[simp] lemma add_even {P : R →ₐ[K] R} (x y : Ver3Alg K P) :
    (x + y).even = x.even + y.even := rfl
@[simp] lemma add_odd {P : R →ₐ[K] R} (x y : Ver3Alg K P) :
    (x + y).odd = x.odd + y.odd := rfl
@[simp] lemma neg_even {P : R →ₐ[K] R} (x : Ver3Alg K P) : (-x).even = -x.even := rfl
@[simp] lemma neg_odd {P : R →ₐ[K] R} (x : Ver3Alg K P) : (-x).odd = -x.odd := rfl
@[simp] lemma sub_even {P : R →ₐ[K] R} (x y : Ver3Alg K P) :
    (x - y).even = x.even - y.even := rfl
@[simp] lemma sub_odd {P : R →ₐ[K] R} (x y : Ver3Alg K P) :
    (x - y).odd = x.odd - y.odd := rfl
@[simp] lemma smul_even {P : R →ₐ[K] R} (r : K) (x : Ver3Alg K P) :
    (r • x).even = r • x.even := rfl
@[simp] lemma smul_odd {P : R →ₐ[K] R} (r : K) (x : Ver3Alg K P) :
    (r • x).odd = r • x.odd := rfl

instance (P : R →ₐ[K] R) : AddCommGroup (Ver3Alg K P) where
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (P : R →ₐ[K] R) : Module K (Ver3Alg K P) where
  one_smul _ := ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)

def oneLayer (P : R →ₐ[K] R) : layerNum (P.toLinearMap - 1) 1 :=
  ⟨1, mem_layerNum_one (by simp)⟩

noncomputable instance (P : R →ₐ[K] R) : One (Ver3Alg K P) :=
  ⟨⟨Submodule.Quotient.mk (oneLayer P), 0⟩⟩

noncomputable instance (P : R →ₐ[K] R) : Mul (Ver3Alg K P) :=
  ⟨fun x y ↦
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ⟨verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P) x.even y.even +
      ver3Bilin22 (LinearMap.mul K R) (isUnipBilin_algMul P) x.odd y.odd,
     verPBilin1c 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide)
        x.even y.odd +
      verPBilinc1 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide)
        x.odd y.even⟩⟩

@[simp] lemma one_even (P : R →ₐ[K] R) :
    (1 : Ver3Alg K P).even = Submodule.Quotient.mk (oneLayer P) := rfl
@[simp] lemma one_odd (P : R →ₐ[K] R) : (1 : Ver3Alg K P).odd = 0 := rfl

@[simp] lemma mul_even {P : R →ₐ[K] R} (x y : Ver3Alg K P) :
    (x * y).even =
      verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P) x.even y.even +
      ver3Bilin22 (LinearMap.mul K R) (isUnipBilin_algMul P) x.odd y.odd := rfl

@[simp] lemma mul_odd {P : R →ₐ[K] R} (x y : Ver3Alg K P) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (x * y).odd =
      verPBilin1c 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide)
        x.even y.odd +
      verPBilinc1 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide)
        x.odd y.even := rfl

noncomputable instance (P : R →ₐ[K] R) : Ring (Ver3Alg K P) where
  left_distrib x y z := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ext
      (by simp only [mul_even, add_even, add_odd, map_add]; abel)
      (by simp only [mul_odd, add_even, add_odd, map_add]; abel)
  right_distrib x y z := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ext
      (by simp only [mul_even, add_even, add_odd, map_add, LinearMap.add_apply]; abel)
      (by simp only [mul_odd, add_even, add_odd, map_add, LinearMap.add_apply]; abel)
  zero_mul x := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ext (by simp) (by simp)
  mul_zero x := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ext (by simp) (by simp)
  one_mul x := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine ext ?_ ?_
    · simp only [mul_even, one_even, one_odd, map_zero, LinearMap.zero_apply, add_zero]
      induction x.even using Submodule.Quotient.induction_on with
      | H m =>
        rw [verPBilin11_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (one_mul m.1))
    · simp only [mul_odd, one_even, one_odd, map_zero, LinearMap.zero_apply, add_zero]
      induction x.odd using Submodule.Quotient.induction_on with
      | H m =>
        rw [verPBilin1c_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (one_mul m.1))
  mul_one x := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine ext ?_ ?_
    · simp only [mul_even, one_even, one_odd, map_zero, add_zero]
      induction x.even using Submodule.Quotient.induction_on with
      | H m =>
        rw [verPBilin11_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_one m.1))
    · simp only [mul_odd, one_even, one_odd, map_zero, zero_add]
      induction x.odd using Submodule.Quotient.induction_on with
      | H m =>
        rw [verPBilinc1_mk]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_one m.1))
  mul_assoc x y z := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hB := isUnipBilin_algMul P
    have hass : ∀ a b c : R,
        LinearMap.mul K R (LinearMap.mul K R a b) c =
          LinearMap.mul K R a (LinearMap.mul K R b c) := fun a b c ↦ mul_assoc a b c
    refine ext ?_ ?_
    · simp only [mul_even, mul_odd, map_add, LinearMap.add_apply]
      rw [verPBilin_assoc_111 hB hB hB hB hass, ver3Bilin_assoc_221 hB hB hB hB hass,
        ver3Bilin_assoc_122 hB hB hB hB hass, ver3Bilin_assoc_212 hB hB hB hB hass]
      abel
    · simp only [mul_even, mul_odd, map_add, LinearMap.add_apply]
      rw [verPBilin_assoc_11c 3 (by decide) (by decide) hB hB hB hB hass,
        ver3Bilin_assoc_222 hB hB hB hB hass,
        verPBilin_assoc_1c1 3 (by decide) (by decide) hB hB hB hB hass,
        verPBilin_assoc_c11 3 (by decide) (by decide) hB hB hB hB hass]
      abel

noncomputable instance (P : R →ₐ[K] R) : Algebra K (Ver3Alg K P) :=
  Algebra.ofModule
    (fun r x y ↦ by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact ext (by simp [smul_add]) (by simp [smul_add]))
    (fun r x y ↦ by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact ext (by simp [smul_add]) (by simp [smul_add]))

/-- Functorial `K`-algebra homomorphism `Ver3Alg K PR →ₐ[K] Ver3Alg K PS` induced by any
`K`-algebra homomorphism `φ : R →ₐ[K] S` intertwining `PR` and `PS`. -/
noncomputable def map {PR : R →ₐ[K] R} {PS : S →ₐ[K] S}
    (φ : R →ₐ[K] S) (hφ : ∀ x, φ (PR x) = PS (φ x)) :
    Ver3Alg K PR →ₐ[K] Ver3Alg K PS :=
  have hD : ∀ x, φ.toLinearMap ((PR.toLinearMap - 1) x) =
      (PS.toLinearMap - 1) (φ.toLinearMap x) := fun x ↦ by
    simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, Module.End.one_apply, map_sub, hφ]
  { toFun := fun z ↦
      ⟨bottomLayerHom (PR.toLinearMap - 1) (PS.toLinearMap - 1) φ.toLinearMap hD 1 z.even,
       bottomLayerHom (PR.toLinearMap - 1) (PS.toLinearMap - 1) φ.toLinearMap hD 2 z.odd⟩
    map_one' := ext
      (by
        simp only [one_even, bottomLayerHom_mkQ]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (map_one φ)))
      (by simp)
    map_mul' := fun x y ↦ by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine ext ?_ ?_
      · simp only [mul_even, map_add]
        rw [verPBilin11_comp (isUnipBilin_algMul PR) (isUnipBilin_algMul PS)
            φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b),
          ver3Bilin22_comp (isUnipBilin_algMul PR) (isUnipBilin_algMul PS)
            φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b)]
      · simp only [mul_odd, map_add]
        rw [verPBilin1c_comp 3 (isUnipBilin_algMul PR) (isUnipBilin_algMul PS)
            (by decide) (by decide)
            φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b),
          verPBilinc1_comp 3 (isUnipBilin_algMul PR) (isUnipBilin_algMul PS)
            (by decide) (by decide)
            φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b)]
    map_zero' := ext (map_zero _) (map_zero _)
    map_add' := fun x y ↦ ext (map_add _ _ _) (map_add _ _ _)
    commutes' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      refine ext ?_ ?_
      · simp only [smul_even, one_even, map_smul, bottomLayerHom_mkQ]
        congr 1; exact congrArg Submodule.Quotient.mk (Subtype.ext (map_one φ))
      · simp }

/-- In `Ver3Alg K P` of a commutative `K`-algebra `R`, every odd element squares to `0`. -/
lemma odd_sq_zero {C : Type*} [CommRing C] [Algebra K C] (P : C →ₐ[K] C)
    (z : BottomLayer (P.toLinearMap - 1) 2) :
    (⟨0, z⟩ : Ver3Alg K P) * ⟨0, z⟩ = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ext ?_ (by simp)
  simp only [mul_even, map_zero, zero_add, zero_even]
  induction z using Submodule.Quotient.induction_on with
  | H m =>
    rcases m.2.2 with ⟨m', hm'⟩
    have hm1 : (P.toLinearMap - 1) m' = m.1 := by simpa [pow_one] using hm'
    rw [ver3Bilin22_mk (LinearMap.mul K C) (isUnipBilin_algMul P) m m hm1 hm1]
    have h0 : (LinearMap.mul K C m.1 m' - LinearMap.mul K C m' m.1) = 0 := by
      change m.1 * m' - m' * m.1 = 0
      rw [mul_comm, sub_self]
    have hsub : (⟨LinearMap.mul K C m.1 m' - LinearMap.mul K C m' m.1,
        mem_layerNum_one (ver3Bilin22_elem_ker (isUnipBilin_algMul P)
          (LinearMap.mem_ker.mp m.2.1) hm1 (LinearMap.mem_ker.mp m.2.1) hm1)⟩ :
        layerNum (P.toLinearMap - 1) 1) = 0 := Subtype.ext h0
    rw [hsub, Submodule.Quotient.mk_zero]

/-- In `Ver3Alg K P` of a non-commutative `K`-algebra `R`, two odd elements whose representatives
and lifts anti-commute (`x * y' = -y' * x`, `x' * y = -y * x'`) commute in `Ver3Alg K P`. -/
lemma odd_comm {P : R →ₐ[K] R}
    (x y : layerNum (P.toLinearMap - 1) 2) {x' y' : R}
    (hx' : (P.toLinearMap - 1) x' = x.1) (hy' : (P.toLinearMap - 1) y' = y.1)
    (h1 : x.1 * y' = -(y' * x.1)) (h2 : x' * y.1 = -(y.1 * x')) :
    (⟨0, Submodule.Quotient.mk x⟩ : Ver3Alg K P) * ⟨0, Submodule.Quotient.mk y⟩ =
      ⟨0, Submodule.Quotient.mk y⟩ * ⟨0, Submodule.Quotient.mk x⟩ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ext ?_ (by simp)
  simp only [mul_even, map_zero, zero_add]
  rw [ver3Bilin22_mk (LinearMap.mul K R) (isUnipBilin_algMul P) x y hx' hy',
    ver3Bilin22_mk (LinearMap.mul K R) (isUnipBilin_algMul P) y x hy' hx']
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change x.1 * y' - x' * y.1 = y.1 * x' - y' * x.1
  rw [h1, h2]; abel

end Ver3Alg

end Ver3Alg

section Ver3TensorEquiv

variable {K : Type*} [Field K] [CharP K 3]
variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Forward monoidal map on `F_1`:
`F_1(DM) ⊗ F_1(DN) × F_2(DM) ⊗ F_2(DN) →ₗ[K] F_1(tensorDiff DM DN)`. -/
noncomputable def ver3TensorMap₁ (DM : Module.End K M) (DN : Module.End K N) :
    ((BottomLayer DM 1 ⊗[K] BottomLayer DN 1) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) →ₗ[K]
      BottomLayer (tensorDiff DM DN) 1 :=
  (TensorProduct.lift (verPBilin11 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN))).comp
      (LinearMap.fst K _ _) +
    (TensorProduct.lift (ver3Bilin22 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN))).comp
      (LinearMap.snd K _ _)

/-- Forward monoidal map on `F_2`:
`F_1(DM) ⊗ F_2(DN) × F_2(DM) ⊗ F_1(DN) →ₗ[K] F_2(tensorDiff DM DN)`. -/
noncomputable def ver3TensorMap₂ (DM : Module.End K M) (DN : Module.End K N) :
    ((BottomLayer DM 1 ⊗[K] BottomLayer DN 2) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) →ₗ[K]
      BottomLayer (tensorDiff DM DN) 2 :=
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  (TensorProduct.lift (verPBilin1c 3 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN)
      (by decide) (by decide))).comp (LinearMap.fst K _ _) +
    (TensorProduct.lift (verPBilinc1 3 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN)
      (by decide) (by decide))).comp (LinearMap.snd K _ _)

omit [CharP K 3] in
/-- Naturality of `ver3TensorMap₁`. -/
lemma ver3TensorMap₁_comp {M' N' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N']
    {DM : Module.End K M} {DN : Module.End K N}
    {DM' : Module.End K M'} {DN' : Module.End K N'}
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x))
    (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (z : (BottomLayer DM 1 ⊗[K] BottomLayer DN 1) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) :
    bottomLayerHom (tensorDiff DM DN) (tensorDiff DM' DN') (TensorProduct.map f g)
        (fun w ↦ by
          induction w using TensorProduct.inductionOn with
          | tmul m n =>
            simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub,
              TensorProduct.map_tmul, LinearMap.add_apply, map_add, hf, hg]
          | add a b ha hb => simp [map_add, ha, hb]) 1
        (ver3TensorMap₁ DM DN z) =
      ver3TensorMap₁ DM' DN'
        (TensorProduct.map (bottomLayerHom DM DM' f hf 1) (bottomLayerHom DN DN' g hg 1) z.1,
         TensorProduct.map (bottomLayerHom DM DM' f hf 2) (bottomLayerHom DN DN' g hg 2) z.2) := by
  have hfg : ∀ w, TensorProduct.map f g (tensorDiff DM DN w) =
      tensorDiff DM' DN' (TensorProduct.map f g w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub,
        TensorProduct.map_tmul, LinearMap.add_apply, map_add, hf, hg]
    | add a b ha hb => simp [map_add, ha, hb]
  rcases z with ⟨z1, z2⟩
  simp only [ver3TensorMap₁, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_add]
  congr 1
  · induction z1 using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.lift.tmul, TensorProduct.map_tmul]
      exact verPBilin11_comp (isUnipBilin_tensorMk DM DN) (isUnipBilin_tensorMk DM' DN')
        f hf g hg (TensorProduct.map f g) hfg (fun _ _ ↦ rfl) a b
    | add a b ha hb => simp [map_add, ha, hb]
  · induction z2 using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.lift.tmul, TensorProduct.map_tmul]
      exact ver3Bilin22_comp (isUnipBilin_tensorMk DM DN) (isUnipBilin_tensorMk DM' DN')
        f hf g hg (TensorProduct.map f g) hfg (fun _ _ ↦ rfl) a b
    | add a b ha hb => simp [map_add, ha, hb]

/-- Naturality of `ver3TensorMap₂`. -/
lemma ver3TensorMap₂_comp {M' N' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N']
    {DM : Module.End K M} {DN : Module.End K N}
    {DM' : Module.End K M'} {DN' : Module.End K N'}
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x))
    (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (z : (BottomLayer DM 1 ⊗[K] BottomLayer DN 2) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) :
    bottomLayerHom (tensorDiff DM DN) (tensorDiff DM' DN') (TensorProduct.map f g)
        (fun w ↦ by
          induction w using TensorProduct.inductionOn with
          | tmul m n =>
            simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub,
              TensorProduct.map_tmul, LinearMap.add_apply, map_add, hf, hg]
          | add a b ha hb => simp [map_add, ha, hb]) 2
        (ver3TensorMap₂ DM DN z) =
      ver3TensorMap₂ DM' DN'
        (TensorProduct.map (bottomLayerHom DM DM' f hf 1) (bottomLayerHom DN DN' g hg 2) z.1,
         TensorProduct.map (bottomLayerHom DM DM' f hf 2) (bottomLayerHom DN DN' g hg 1) z.2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfg : ∀ w, TensorProduct.map f g (tensorDiff DM DN w) =
      tensorDiff DM' DN' (TensorProduct.map f g w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub,
        TensorProduct.map_tmul, LinearMap.add_apply, map_add, hf, hg]
    | add a b ha hb => simp [map_add, ha, hb]
  rcases z with ⟨z1, z2⟩
  simp only [ver3TensorMap₂, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_add]
  congr 1
  · induction z1 using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.lift.tmul, TensorProduct.map_tmul]
      exact verPBilin1c_comp 3 (isUnipBilin_tensorMk DM DN) (isUnipBilin_tensorMk DM' DN')
        (by decide) (by decide) f hf g hg (TensorProduct.map f g) hfg (fun _ _ ↦ rfl) a b
    | add a b ha hb => simp [map_add, ha, hb]
  · induction z2 using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.lift.tmul, TensorProduct.map_tmul]
      exact verPBilinc1_comp 3 (isUnipBilin_tensorMk DM DN) (isUnipBilin_tensorMk DM' DN')
        (by decide) (by decide) f hf g hg (TensorProduct.map f g) hfg (fun _ _ ↦ rfl) a b
    | add a b ha hb => simp [map_add, ha, hb]

omit [CharP K 3] in
private lemma finrank_bottomLayer_shift_block (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    finrank K (BottomLayer (shift K a) c) = if c = a then 1 else 0 := by
  have h := finrank_bottomLayer_eq_blockCount (jordanBlock K a) hc
  rw [jordanBlock_sub_one] at h
  rw [h, blockCount_jordanBlock K (by omega : 0 < a) c]

omit [CharP K 3] in
private lemma bijective_of_finrank_le_one {U V : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : U →ₗ[K] V) (hdim : finrank K U = finrank K V)
    (hne : finrank K U = 1 → ∃ u, f u ≠ 0) (h01 : finrank K U = 0 ∨ finrank K U = 1) :
    Function.Bijective f := by
  have hinj : Function.Injective f := by
    rcases h01 with h0 | h1
    · have : Subsingleton U := (Module.finrank_zero_iff (R := K)).mp h0
      exact fun x y _ ↦ Subsingleton.elim x y
    · obtain ⟨u, hu⟩ := hne h1
      rw [← LinearMap.ker_eq_bot]
      by_contra hne_bot
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hpos : 0 < finrank K (LinearMap.ker f) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v, hv_mem⟩, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
      have hle : finrank K (LinearMap.ker f) ≤ finrank K U := Submodule.finrank_le _
      have heq : finrank K (LinearMap.ker f) = finrank K U := by omega
      have htop : LinearMap.ker f = ⊤ := Submodule.eq_top_of_finrank_eq heq
      exact hu (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

private lemma ver3TensorMap_bijective_single (a b : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    Function.Bijective (ver3TensorMap₁ (shift K a) (shift K b)) ∧
    Function.Bijective (ver3TensorMap₂ (shift K a) (shift K b)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfin_src₁ :
      finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 1) ×
        (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 2)) =
        (if 1 = a then 1 else 0) * (if 1 = b then 1 else 0) +
        (if 2 = a then 1 else 0) * (if 2 = b then 1 else 0) := by
    rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      finrank_bottomLayer_shift_block a 1 ha1 le_rfl,
      finrank_bottomLayer_shift_block b 1 hb1 le_rfl,
      finrank_bottomLayer_shift_block a 2 ha1 (by decide),
      finrank_bottomLayer_shift_block b 2 hb1 (by decide)]
  have hfin_src₂ :
      finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 2) ×
        (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 1)) =
        (if 1 = a then 1 else 0) * (if 2 = b then 1 else 0) +
        (if 2 = a then 1 else 0) * (if 1 = b then 1 else 0) := by
    rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      finrank_bottomLayer_shift_block a 1 ha1 le_rfl,
      finrank_bottomLayer_shift_block b 2 hb1 (by decide),
      finrank_bottomLayer_shift_block a 2 ha1 (by decide),
      finrank_bottomLayer_shift_block b 1 hb1 le_rfl]
  have htd_eq : tensorDiff (shift K a) (shift K b) =
      TensorProduct.map (jordanBlock K a) (jordanBlock K b) - 1 := by
    apply TensorProduct.ext'; intro u v
    simp [tensorDiff, jordanBlock]
  have hfin_tgt : ∀ c, 1 ≤ c → finrank K (BottomLayer (tensorDiff (shift K a) (shift K b)) c) =
      blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c := fun c hc ↦ by
    rw [htd_eq]; exact finrank_bottomLayer_eq_blockCount _ hc
  have hbc_jb : ∀ c, 1 ≤ c → c ≤ 2 →
      blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c =
        if (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨
           (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) then 1 else 0 := by
    intro c hc1 hc2
    interval_cases a <;> interval_cases b
    · rw [blockCount_tensor_jordanBlock_one_left, blockCount_jordanBlock K (by decide : 0 < 1)]
      interval_cases c <;> decide
    · rw [blockCount_tensor_jordanBlock_one_left, blockCount_jordanBlock K (by decide : 0 < 2)]
      interval_cases c <;> decide
    · rw [blockCount_tensor_jordanBlock_one_left, blockCount_jordanBlock K (by decide : 0 < 3)]
      interval_cases c <;> decide
    · rw [blockCount_tensor_jordanBlock_one_right, blockCount_jordanBlock K (by decide : 0 < 2)]
      interval_cases c <;> decide
    · have h22 := blockCount_tensor_jordanBlock_sub_one (K := K) 3 (i := 1) (b := 2)
        le_rfl (by decide) (by decide) c
      rw [show 3 ^ 1 - 1 = 2 by decide] at h22
      rw [h22]
      interval_cases c <;> decide
    · have h23 := blockCount_tensor_jordanBlock_prime_pow (K := K) 3 1
        (g := jordanBlock K 2)
        (jordanBlock_pow_prime_pow (K := K) 3 (d := 2) (e := 1) (by decide)) c
      rw [pow_one] at h23
      rw [blockCount_tensor_comm, h23]
      interval_cases c <;> simp
    · rw [blockCount_tensor_jordanBlock_one_right, blockCount_jordanBlock K (by decide : 0 < 3)]
      interval_cases c <;> decide
    · have h32 := blockCount_tensor_jordanBlock_prime_pow (K := K) 3 1
        (g := jordanBlock K 2)
        (jordanBlock_pow_prime_pow (K := K) 3 (d := 2) (e := 1) (by decide)) c
      rw [pow_one] at h32
      rw [h32]
      interval_cases c <;> simp
    · have h33 := blockCount_tensor_jordanBlock_prime_pow (K := K) 3 1
        (g := jordanBlock K 3)
        (jordanBlock_pow_prime_pow (K := K) 3 (d := 3) (e := 1) (by decide)) c
      rw [pow_one] at h33
      rw [h33]
      interval_cases c <;> simp
  have hdim1_eq : finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 1) ×
      (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 2)) =
      finrank K (BottomLayer (tensorDiff (shift K a) (shift K b)) 1) := by
    rw [hfin_src₁, hfin_tgt 1 le_rfl, hbc_jb 1 le_rfl (by decide)]
    interval_cases a <;> interval_cases b <;> decide
  have hdim2_eq : finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 2) ×
      (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 1)) =
      finrank K (BottomLayer (tensorDiff (shift K a) (shift K b)) 2) := by
    rw [hfin_src₂, hfin_tgt 2 (by decide), hbc_jb 2 (by decide) le_rfl]
    interval_cases a <;> interval_cases b <;> decide
  have h01_1 : finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 1) ×
      (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 2)) = 0 ∨
      finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 1) ×
        (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 2)) = 1 := by
    rw [hfin_src₁]; interval_cases a <;> interval_cases b <;> decide
  have h01_2 : finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 2) ×
      (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 1)) = 0 ∨
      finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 2) ×
        (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 1)) = 1 := by
    rw [hfin_src₂]; interval_cases a <;> interval_cases b <;> decide
  constructor
  · refine bijective_of_finrank_le_one (ver3TensorMap₁ (shift K a) (shift K b)) hdim1_eq ?_ h01_1
    intro h1
    have hab : (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by
      rw [hfin_src₁] at h1; interval_cases a <;> interval_cases b <;> simp at h1 <;> decide
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let e0 : layerNum (shift K 1) 1 :=
        ⟨Pi.single 0 1, mem_layerNum_one (by ext i; fin_cases i; rfl)⟩
      refine ⟨(Submodule.Quotient.mk e0 ⊗ₜ[K] Submodule.Quotient.mk e0, 0), ?_⟩
      simp only [ver3TensorMap₁, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_zero, add_zero, TensorProduct.lift.tmul, verPBilin11_mk, ne_eq,
        Submodule.Quotient.mk_eq_zero]
      intro hmem
      have h0 : tensorDiff (shift K 1) (shift K 1) = 0 := by
        apply TensorProduct.ext'; intro u v
        have hs1 : shift K 1 = 0 := by apply LinearMap.ext; intro w; funext i; fin_cases i; rfl
        simp [tensorDiff, hs1]
      rcases hmem.2 with ⟨z, hz⟩
      have h0z : tensorDiff (shift K 1) (shift K 1) z = 0 := by rw [h0]; rfl
      rw [pow_one] at hz
      rw [h0z] at hz
      let ev : ((Fin 1 → K) ⊗[K] (Fin 1 → K)) →ₗ[K] K :=
        TensorProduct.lift (LinearMap.mk₂ K (fun u v ↦ u 0 * v 0)
          (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
          (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
      have hev : ev (Pi.single 0 (1 : K) ⊗ₜ[K] Pi.single 0 (1 : K)) = 1 := by simp [ev]
      have hz' := congrArg ev hz
      rw [map_zero] at hz'
      exact one_ne_zero (hev.symm.trans hz'.symm)
    · let e0 : Fin 2 → K := Pi.single 0 1
      let e1 : Fin 2 → K := Pi.single 1 1
      have hs0 : shift K 2 e0 = 0 := by funext i; fin_cases i <;> simp [shift, e0]
      have hs1 : shift K 2 e1 = e0 := by funext i; fin_cases i <;> simp [shift, e0, e1]
      let u2 : layerNum (shift K 2) 2 := ⟨e0, mem_layerNum_of_pow (c := 2) hs0 (by simpa using hs1)⟩
      refine ⟨(0, Submodule.Quotient.mk u2 ⊗ₜ[K] Submodule.Quotient.mk u2), ?_⟩
      simp only [ver3TensorMap₁, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_zero, zero_add, TensorProduct.lift.tmul]
      rw [ver3Bilin22_mk (TensorProduct.mk K _ _) (isUnipBilin_tensorMk _ _) u2 u2 hs1 hs1]
      intro hzero
      rw [Submodule.Quotient.mk_eq_zero] at hzero
      let ev : ((Fin 2 → K) ⊗[K] (Fin 2 → K)) →ₗ[K] K :=
        TensorProduct.lift (LinearMap.mk₂ K (fun u v ↦ u 0 * v 1 - u 1 * v 0)
          (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
          (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring))
      have h2_ne : (2 : K) ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h0)
        omega
      have hev_w : ev (e0 ⊗ₜ[K] e1 - e1 ⊗ₜ[K] e0) = 2 := by
        simp only [map_sub, ev, TensorProduct.lift.tmul, LinearMap.mk₂_apply, e0, e1]
        norm_num
      rcases (by simpa [pow_one] using hzero.2 :
          (e0 ⊗ₜ[K] e1 - e1 ⊗ₜ[K] e0) ∈ LinearMap.range (tensorDiff (shift K 2) (shift K 2))) with
        ⟨z, hz⟩
      have hev_z : ∀ w, ev (tensorDiff (shift K 2) (shift K 2) w) = 0 := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul u v =>
          simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub,
            TensorProduct.map_tmul, LinearMap.add_apply, map_add, ev, TensorProduct.lift.tmul,
            LinearMap.mk₂_apply, shift]
          norm_num
        | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      exact h2_ne (hev_w.symm.trans (hz ▸ hev_z z))
  · refine bijective_of_finrank_le_one (ver3TensorMap₂ (shift K a) (shift K b)) hdim2_eq ?_ h01_2
    intro h1
    have hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
      rw [hfin_src₂] at h1; interval_cases a <;> interval_cases b <;> simp at h1 <;> decide
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let u1 : layerNum (shift K 1) 1 :=
        ⟨Pi.single 0 1, mem_layerNum_one (by ext i; fin_cases i; rfl)⟩
      let e0 : Fin 2 → K := Pi.single 0 1
      let e1 : Fin 2 → K := Pi.single 1 1
      have hs0 : shift K 2 e0 = 0 := by funext i; fin_cases i <;> simp [shift, e0]
      have hs1 : shift K 2 e1 = e0 := by funext i; fin_cases i <;> simp [shift, e0, e1]
      let u2 : layerNum (shift K 2) 2 := ⟨e0, mem_layerNum_of_pow (c := 2) hs0 (by simpa using hs1)⟩
      refine ⟨(Submodule.Quotient.mk u1 ⊗ₜ[K] Submodule.Quotient.mk u2, 0), ?_⟩
      simp only [ver3TensorMap₂, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_zero, add_zero, TensorProduct.lift.tmul, verPBilin1c_mk]
      intro hzero
      rw [Submodule.Quotient.mk_eq_zero] at hzero
      let ev : ((Fin 1 → K) ⊗[K] (Fin 2 → K)) →ₗ[K] K :=
        TensorProduct.lift (LinearMap.mk₂ K (fun u v ↦ u 0 * v 0)
          (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
          (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
      have hsq : tensorDiff (shift K 1) (shift K 2) ^ 2 = 0 := by
        apply TensorProduct.ext'; intro u v
        rw [pow_two, Module.End.mul_apply]
        have hs1_0 : shift K 1 = 0 := by apply LinearMap.ext; intro w; funext i; fin_cases i; rfl
        have hs2_2 : shift K 2 ^ 2 = 0 := shift_pow_self K 2
        have hstep : ∀ w : Fin 2 → K, tensorDiff (shift K 1) (shift K 2) (u ⊗ₜ[K] w) =
            u ⊗ₜ[K] shift K 2 w := fun w ↦ by
          simp [tensorDiff, hs1_0, TensorProduct.tmul_add]
        rw [hstep, hstep, ← Module.End.mul_apply, ← pow_two, hs2_2, LinearMap.zero_apply,
          TensorProduct.tmul_zero, LinearMap.zero_apply]
      rcases hzero.2 with ⟨z, hz⟩
      have hsqz : (tensorDiff (shift K 1) (shift K 2) ^ 2) z = 0 := by rw [hsq]; rfl
      rw [hsqz] at hz
      have hz' := congrArg ev hz
      simp [ev, e0, u1, u2] at hz'
    · let e0 : Fin 2 → K := Pi.single 0 1
      let e1 : Fin 2 → K := Pi.single 1 1
      have hs0 : shift K 2 e0 = 0 := by funext i; fin_cases i <;> simp [shift, e0]
      have hs1 : shift K 2 e1 = e0 := by funext i; fin_cases i <;> simp [shift, e0, e1]
      let u2 : layerNum (shift K 2) 2 := ⟨e0, mem_layerNum_of_pow (c := 2) hs0 (by simpa using hs1)⟩
      let u1 : layerNum (shift K 1) 1 :=
        ⟨Pi.single 0 1, mem_layerNum_one (by ext i; fin_cases i; rfl)⟩
      refine ⟨(0, Submodule.Quotient.mk u2 ⊗ₜ[K] Submodule.Quotient.mk u1), ?_⟩
      simp only [ver3TensorMap₂, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_zero, zero_add, TensorProduct.lift.tmul, verPBilinc1_mk]
      intro hzero
      rw [Submodule.Quotient.mk_eq_zero] at hzero
      let ev : ((Fin 2 → K) ⊗[K] (Fin 1 → K)) →ₗ[K] K :=
        TensorProduct.lift (LinearMap.mk₂ K (fun u v ↦ u 0 * v 0)
          (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
          (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
      have hsq : tensorDiff (shift K 2) (shift K 1) ^ 2 = 0 := by
        apply TensorProduct.ext'; intro u v
        rw [pow_two, Module.End.mul_apply]
        have hs1_0 : shift K 1 = 0 := by apply LinearMap.ext; intro w; funext i; fin_cases i; rfl
        have hs2_2 : shift K 2 ^ 2 = 0 := shift_pow_self K 2
        have hstep : ∀ w : Fin 2 → K, tensorDiff (shift K 2) (shift K 1) (w ⊗ₜ[K] v) =
            shift K 2 w ⊗ₜ[K] v := fun w ↦ by
          simp [tensorDiff, hs1_0, TensorProduct.add_tmul]
        rw [hstep, hstep, ← Module.End.mul_apply, ← pow_two, hs2_2, LinearMap.zero_apply,
          TensorProduct.zero_tmul, LinearMap.zero_apply]
      rcases hzero.2 with ⟨z, hz⟩
      have hsqz : (tensorDiff (shift K 2) (shift K 1) ^ 2) z = 0 := by rw [hsq]; rfl
      rw [hsqz] at hz
      have hz' := congrArg ev hz
      simp [ev, e0, u1, u2] at hz'

omit [CharP K 3] in
/-- Distributivity of tensor product over finite direct products (`Pi`). -/
private noncomputable def piTensorEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → Type*) [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] (R : Type*)
    [AddCommGroup R] [Module K R] :
    ((∀ i, Q i) ⊗[K] R) ≃ₗ[K] (∀ i, Q i ⊗[K] R) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ LinearMap.rTensor R (LinearMap.proj i))
    (∑ i : ι, (LinearMap.rTensor R (LinearMap.single K Q i)).comp (LinearMap.proj i))
    (by
      apply LinearMap.ext; intro f; funext i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single i]
      · rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        have hid : (LinearMap.proj (R := K) (φ := Q) i).comp (LinearMap.single K Q i) =
            LinearMap.id := by apply LinearMap.ext; intro v; simp
        rw [hid, LinearMap.rTensor_id, LinearMap.id_apply]
      · intro j _ hji
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        have h0 : (LinearMap.proj (R := K) (φ := Q) i).comp (LinearMap.single K Q j) = 0 := by
          apply LinearMap.ext; intro v; simp [Pi.single_eq_of_ne (Ne.symm hji)]
        rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]
      · intro h; exact absurd (Finset.mem_univ i) h)
    (by
      apply TensorProduct.ext'; intro v n
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
        LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.rTensor_tmul]
      rw [← TensorProduct.sum_tmul]
      congr 1; funext j
      simp only [Finset.sum_apply, LinearMap.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ j) h)

omit [CharP K 3] in
private lemma piTensorEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] {R : Type*}
    [AddCommGroup R] [Module K R] (w : (∀ i, Q i) ⊗[K] R) (i : ι) :
    piTensorEquiv Q R w i = LinearMap.rTensor R (LinearMap.proj i) w := rfl

private lemma ver3TensorMap_bijective_piLeft {ι : Type*} [Finite ι]
    {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (DQ : ∀ i, Module.End K (Q i)) (DN : Module.End K N)
    (h1 : ∀ i, Function.Bijective (ver3TensorMap₁ (DQ i) DN))
    (h2 : ∀ i, Function.Bijective (ver3TensorMap₂ (DQ i) DN)) :
    Function.Bijective (ver3TensorMap₁ (LinearMap.piMap DQ) DN) ∧
    Function.Bijective (ver3TensorMap₂ (LinearMap.piMap DQ) DN) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hproj_comm : ∀ i (v : ∀ j, Q j),
      LinearMap.proj (R := K) (φ := Q) i (LinearMap.piMap DQ v) =
        DQ i (LinearMap.proj (R := K) (φ := Q) i v) := fun _ _ ↦ rfl
  have heTenPi_D : ∀ w, piTensorEquiv Q N (tensorDiff (LinearMap.piMap DQ) DN w) =
      LinearMap.piMap (fun i ↦ tensorDiff (DQ i) DN) (piTensorEquiv Q N w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul v n => funext i; simp [piTensorEquiv_apply, tensorDiff]
    | add a b ha hb => simp [map_add, ha, hb]
  let eTgt (c : ℕ) : BottomLayer (tensorDiff (LinearMap.piMap DQ) DN) c ≃ₗ[K]
      (∀ i, BottomLayer (tensorDiff (DQ i) DN) c) :=
    (bottomLayerEquiv _ _ (piTensorEquiv Q N) heTenPi_D c).trans
      (bottomLayerPiEquiv (fun i ↦ tensorDiff (DQ i) DN) c)
  have heTgt_apply : ∀ (c : ℕ) (w : BottomLayer (tensorDiff (LinearMap.piMap DQ) DN) c) (i : ι)
      (hfg : ∀ z, TensorProduct.map (LinearMap.proj i) LinearMap.id
        (tensorDiff (LinearMap.piMap DQ) DN z) =
        tensorDiff (DQ i) DN (TensorProduct.map (LinearMap.proj i) LinearMap.id z)),
      eTgt c w i = bottomLayerHom (tensorDiff (LinearMap.piMap DQ) DN) (tensorDiff (DQ i) DN)
        (TensorProduct.map (LinearMap.proj i) LinearMap.id) hfg c w := fun c w i hfg ↦ by
    induction w using Submodule.Quotient.induction_on with
    | H u =>
      dsimp only [eTgt]
      rw [LinearEquiv.trans_apply, bottomLayerEquiv_mkQ, bottomLayerHom_mkQ]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change piTensorEquiv Q N u.1 i = TensorProduct.map (LinearMap.proj i) LinearMap.id u.1
      induction u.1 using TensorProduct.inductionOn with
      | tmul v n => rfl
      | add a b ha hb => simp [map_add, ha, hb]
  let eDist (c d : ℕ) : (BottomLayer (LinearMap.piMap DQ) c ⊗[K] BottomLayer DN d) ≃ₗ[K]
      (∀ i, BottomLayer (DQ i) c ⊗[K] BottomLayer DN d) :=
    (TensorProduct.congr (bottomLayerPiEquiv DQ c) (LinearEquiv.refl K _)).trans
      (piTensorEquiv (fun i ↦ BottomLayer (DQ i) c) (BottomLayer DN d))
  have heDist_apply : ∀ c d z i, eDist c d z i =
      TensorProduct.map (bottomLayerHom (LinearMap.piMap DQ) (DQ i) (LinearMap.proj i)
        (hproj_comm i) c) (bottomLayerHom DN DN LinearMap.id (fun _ ↦ rfl) d) z := fun c d z i ↦ by
    rw [bottomLayerHom_id]
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have hfg : ∀ i z, TensorProduct.map (LinearMap.proj (R := K) (φ := Q) i) LinearMap.id
      (tensorDiff (LinearMap.piMap DQ) DN z) =
      tensorDiff (DQ i) DN
        (TensorProduct.map (LinearMap.proj (R := K) (φ := Q) i) LinearMap.id z) :=
    fun i z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul v n => simp [tensorDiff]
      | add a b ha hb => simp [map_add, ha, hb]
  constructor
  · let eSrc₁ : ((BottomLayer (LinearMap.piMap DQ) 1 ⊗[K] BottomLayer DN 1) ×
        (BottomLayer (LinearMap.piMap DQ) 2 ⊗[K] BottomLayer DN 2)) ≃ₗ[K]
        (∀ i, (BottomLayer (DQ i) 1 ⊗[K] BottomLayer DN 1) ×
          (BottomLayer (DQ i) 2 ⊗[K] BottomLayer DN 2)) :=
      (LinearEquiv.prodCongr (eDist 1 1) (eDist 2 2)).trans
        { toFun := fun p i ↦ (p.1 i, p.2 i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hcomm₁ : ∀ z, eTgt 1 (ver3TensorMap₁ (LinearMap.piMap DQ) DN z) =
        LinearMap.piMap (fun i ↦ ver3TensorMap₁ (DQ i) DN) (eSrc₁ z) := fun z ↦ by
      funext i
      have hnat := ver3TensorMap₁_comp (DM := LinearMap.piMap DQ) (DM' := DQ i)
        (DN := DN) (DN' := DN) (LinearMap.proj i) (hproj_comm i) LinearMap.id (fun _ ↦ rfl) z
      rw [heTgt_apply 1 _ i (hfg i), hnat]
      exact congrArg (ver3TensorMap₁ (DQ i) DN)
        (Prod.ext (heDist_apply 1 1 z.1 i).symm (heDist_apply 2 2 z.2 i).symm)
    have hpi_bij : Function.Bijective (LinearMap.piMap (fun i ↦ ver3TensorMap₁ (DQ i) DN)) := by
      constructor
      · intro x y hxy; funext i; exact (h1 i).1 (congrFun hxy i)
      · intro y
        refine ⟨fun i ↦ Classical.choose ((h1 i).2 (y i)), funext fun i ↦ ?_⟩
        exact Classical.choose_spec ((h1 i).2 (y i))
    have hcomp_eq : (eTgt 1).toEquiv ∘ ver3TensorMap₁ (LinearMap.piMap DQ) DN =
        (LinearMap.piMap fun i ↦ ver3TensorMap₁ (DQ i) DN) ∘ eSrc₁.toEquiv := funext hcomm₁
    have hcomp_bij : Function.Bijective ((eTgt 1).toEquiv ∘
        ver3TensorMap₁ (LinearMap.piMap DQ) DN) := by
      rw [hcomp_eq]; exact hpi_bij.comp eSrc₁.bijective
    exact (Function.Bijective.of_comp_iff' (eTgt 1).bijective _).mp hcomp_bij
  · let eSrc₂ : ((BottomLayer (LinearMap.piMap DQ) 1 ⊗[K] BottomLayer DN 2) ×
        (BottomLayer (LinearMap.piMap DQ) 2 ⊗[K] BottomLayer DN 1)) ≃ₗ[K]
        (∀ i, (BottomLayer (DQ i) 1 ⊗[K] BottomLayer DN 2) ×
          (BottomLayer (DQ i) 2 ⊗[K] BottomLayer DN 1)) :=
      (LinearEquiv.prodCongr (eDist 1 2) (eDist 2 1)).trans
        { toFun := fun p i ↦ (p.1 i, p.2 i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hcomm₂ : ∀ z, eTgt 2 (ver3TensorMap₂ (LinearMap.piMap DQ) DN z) =
        LinearMap.piMap (fun i ↦ ver3TensorMap₂ (DQ i) DN) (eSrc₂ z) := fun z ↦ by
      funext i
      have hnat := ver3TensorMap₂_comp (DM := LinearMap.piMap DQ) (DM' := DQ i)
        (DN := DN) (DN' := DN) (LinearMap.proj i) (hproj_comm i) LinearMap.id (fun _ ↦ rfl) z
      rw [heTgt_apply 2 _ i (hfg i), hnat]
      exact congrArg (ver3TensorMap₂ (DQ i) DN)
        (Prod.ext (heDist_apply 1 2 z.1 i).symm (heDist_apply 2 1 z.2 i).symm)
    have hpi_bij : Function.Bijective (LinearMap.piMap (fun i ↦ ver3TensorMap₂ (DQ i) DN)) := by
      constructor
      · intro x y hxy; funext i; exact (h2 i).1 (congrFun hxy i)
      · intro y
        refine ⟨fun i ↦ Classical.choose ((h2 i).2 (y i)), funext fun i ↦ ?_⟩
        exact Classical.choose_spec ((h2 i).2 (y i))
    have hcomp_eq : (eTgt 2).toEquiv ∘ ver3TensorMap₂ (LinearMap.piMap DQ) DN =
        (LinearMap.piMap fun i ↦ ver3TensorMap₂ (DQ i) DN) ∘ eSrc₂.toEquiv := funext hcomm₂
    have hcomp_bij : Function.Bijective ((eTgt 2).toEquiv ∘
        ver3TensorMap₂ (LinearMap.piMap DQ) DN) := by
      rw [hcomp_eq]; exact hpi_bij.comp eSrc₂.bijective
    exact (Function.Bijective.of_comp_iff' (eTgt 2).bijective _).mp hcomp_bij

private lemma ver3TensorMap_bijective_swap (DM : Module.End K M) (DN : Module.End K N)
    (h1 : Function.Bijective (ver3TensorMap₁ DN DM))
    (h2 : Function.Bijective (ver3TensorMap₂ DN DM)) :
    Function.Bijective (ver3TensorMap₁ DM DN) ∧
    Function.Bijective (ver3TensorMap₂ DM DN) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eComm : (M ⊗[K] N) ≃ₗ[K] (N ⊗[K] M) := TensorProduct.comm K M N
  have heComm_D : ∀ w, eComm (tensorDiff DM DN w) = tensorDiff DN DM (eComm w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul m n => simp [eComm, tensorDiff]
    | add a b ha hb => simp [map_add, ha, hb]
  constructor
  · let eSrc : ((BottomLayer DM 1 ⊗[K] BottomLayer DN 1) ×
        (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) ≃ₗ[K]
        ((BottomLayer DN 1 ⊗[K] BottomLayer DM 1) ×
        (BottomLayer DN 2 ⊗[K] BottomLayer DM 2)) :=
      LinearEquiv.prodCongr (TensorProduct.comm K _ _)
        ((TensorProduct.comm K _ _).trans (LinearEquiv.neg K))
    have hcomm : ∀ z, bottomLayerEquiv (tensorDiff DM DN) (tensorDiff DN DM) eComm heComm_D 1
        (ver3TensorMap₁ DM DN z) = ver3TensorMap₁ DN DM (eSrc z) := fun ⟨z1, z2⟩ ↦ by
      simp only [ver3TensorMap₁, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_add, eSrc, LinearEquiv.prodCongr_apply,
        LinearEquiv.trans_apply, LinearEquiv.neg_apply, map_neg]
      congr 1
      · induction z1 using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [TensorProduct.lift.tmul, TensorProduct.comm_tmul]
          induction a using Submodule.Quotient.induction_on with
          | H m =>
            induction b using Submodule.Quotient.induction_on with
            | H n => simp [eComm]
        | add a b ha hb => simp [map_add, ha, hb]
      · induction z2 using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [TensorProduct.lift.tmul, TensorProduct.comm_tmul]
          induction a using Submodule.Quotient.induction_on with
          | H m =>
            induction b using Submodule.Quotient.induction_on with
            | H n =>
              rcases m.2.2 with ⟨m', hm'⟩
              rcases n.2.2 with ⟨n', hn'⟩
              have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
              have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
              rw [ver3Bilin22_mk (TensorProduct.mk K M N) _ m n hm1 hn1, bottomLayerEquiv_mkQ,
                ver3Bilin22_mk (TensorProduct.mk K N M) _ n m hn1 hm1, ← Submodule.Quotient.mk_neg]
              refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
              simp only [eComm, TensorProduct.mk_apply, map_sub, TensorProduct.comm_tmul]
              change n' ⊗ₜ[K] m.1 - n.1 ⊗ₜ[K] m' = -(n.1 ⊗ₜ[K] m' - n' ⊗ₜ[K] m.1)
              abel
        | add a b ha hb =>
          rw [map_add, map_add, map_add, map_add, ha, hb]
          abel
    have hcomp : (bottomLayerEquiv (tensorDiff DM DN) (tensorDiff DN DM) eComm heComm_D 1).toEquiv ∘
        ver3TensorMap₁ DM DN = ver3TensorMap₁ DN DM ∘ eSrc.toEquiv := funext hcomm
    have hcb : Function.Bijective ((bottomLayerEquiv (tensorDiff DM DN) (tensorDiff DN DM)
        eComm heComm_D 1).toEquiv ∘ ver3TensorMap₁ DM DN) := by
      rw [hcomp]; exact h1.comp eSrc.bijective
    exact (Function.Bijective.of_comp_iff' (bottomLayerEquiv _ _ eComm heComm_D 1).bijective _).mp
      hcb
  · let eSrc : ((BottomLayer DM 1 ⊗[K] BottomLayer DN 2) ×
        (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) ≃ₗ[K]
        ((BottomLayer DN 1 ⊗[K] BottomLayer DM 2) ×
        (BottomLayer DN 2 ⊗[K] BottomLayer DM 1)) :=
      (LinearEquiv.prodComm K _ _).trans
        (LinearEquiv.prodCongr (TensorProduct.comm K _ _) (TensorProduct.comm K _ _))
    have hcomm : ∀ z, bottomLayerEquiv (tensorDiff DM DN) (tensorDiff DN DM) eComm heComm_D 2
        (ver3TensorMap₂ DM DN z) = ver3TensorMap₂ DN DM (eSrc z) := fun ⟨z1, z2⟩ ↦ by
      simp only [ver3TensorMap₂, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, map_add, eSrc, LinearEquiv.trans_apply, LinearEquiv.prodComm_apply,
        Prod.swap_prod_mk, LinearEquiv.prodCongr_apply]
      rw [add_comm]
      congr 1
      · induction z2 using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [TensorProduct.lift.tmul, TensorProduct.comm_tmul]
          induction a using Submodule.Quotient.induction_on with
          | H m =>
            induction b using Submodule.Quotient.induction_on with
            | H n => simp [eComm]
        | add a b ha hb => simp [map_add, ha, hb]
      · induction z1 using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [TensorProduct.lift.tmul, TensorProduct.comm_tmul]
          induction a using Submodule.Quotient.induction_on with
          | H m =>
            induction b using Submodule.Quotient.induction_on with
            | H n => simp [eComm]
        | add a b ha hb => simp [map_add, ha, hb]
    have hcomp : (bottomLayerEquiv (tensorDiff DM DN) (tensorDiff DN DM) eComm heComm_D 2).toEquiv ∘
        ver3TensorMap₂ DM DN = ver3TensorMap₂ DN DM ∘ eSrc.toEquiv := funext hcomm
    have hcb : Function.Bijective ((bottomLayerEquiv (tensorDiff DM DN) (tensorDiff DN DM)
        eComm heComm_D 2).toEquiv ∘ ver3TensorMap₂ DM DN) := by
      rw [hcomp]; exact h2.comp eSrc.bijective
    exact (Function.Bijective.of_comp_iff' (bottomLayerEquiv _ _ eComm heComm_D 2).bijective _).mp
      hcb

private lemma ver3TensorMap_bijective_equiv {M' N' : Type*}
    [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    {DM : Module.End K M} {DN : Module.End K N}
    {DM' : Module.End K M'} {DN' : Module.End K N'}
    (eM : M ≃ₗ[K] M') (heM : ∀ x, eM (DM x) = DM' (eM x))
    (eN : N ≃ₗ[K] N') (heN : ∀ y, eN (DN y) = DN' (eN y))
    (h1 : Function.Bijective (ver3TensorMap₁ DM' DN'))
    (h2 : Function.Bijective (ver3TensorMap₂ DM' DN')) :
    Function.Bijective (ver3TensorMap₁ DM DN) ∧
    Function.Bijective (ver3TensorMap₂ DM DN) := by
  let eTen := TensorProduct.congr eM eN
  have heTen_D : ∀ w, eTen (tensorDiff DM DN w) = tensorDiff DM' DN' (eTen w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul m n => simp [eTen, tensorDiff, heM, heN]
    | add a b ha hb => simp [map_add, ha, hb]
  constructor
  · let eSrc := LinearEquiv.prodCongr
      (TensorProduct.congr (bottomLayerEquiv DM DM' eM heM 1) (bottomLayerEquiv DN DN' eN heN 1))
      (TensorProduct.congr (bottomLayerEquiv DM DM' eM heM 2) (bottomLayerEquiv DN DN' eN heN 2))
    have hcomm : ∀ z, bottomLayerEquiv (tensorDiff DM DN) (tensorDiff DM' DN') eTen heTen_D 1
        (ver3TensorMap₁ DM DN z) = ver3TensorMap₁ DM' DN' (eSrc z) := fun z ↦
      ver3TensorMap₁_comp eM.toLinearMap heM eN.toLinearMap heN z
    have hcomp : (bottomLayerEquiv _ _ eTen heTen_D 1).toEquiv ∘ ver3TensorMap₁ DM DN =
        ver3TensorMap₁ DM' DN' ∘ eSrc.toEquiv := funext hcomm
    have hcb : Function.Bijective ((bottomLayerEquiv _ _ eTen heTen_D 1).toEquiv ∘
        ver3TensorMap₁ DM DN) := by
      rw [hcomp]; exact h1.comp eSrc.bijective
    exact (Function.Bijective.of_comp_iff' (bottomLayerEquiv _ _ eTen heTen_D 1).bijective _).mp
      hcb
  · let eSrc := LinearEquiv.prodCongr
      (TensorProduct.congr (bottomLayerEquiv DM DM' eM heM 1) (bottomLayerEquiv DN DN' eN heN 2))
      (TensorProduct.congr (bottomLayerEquiv DM DM' eM heM 2) (bottomLayerEquiv DN DN' eN heN 1))
    have hcomm : ∀ z, bottomLayerEquiv (tensorDiff DM DN) (tensorDiff DM' DN') eTen heTen_D 2
        (ver3TensorMap₂ DM DN z) = ver3TensorMap₂ DM' DN' (eSrc z) := fun z ↦
      ver3TensorMap₂_comp eM.toLinearMap heM eN.toLinearMap heN z
    have hcomp : (bottomLayerEquiv _ _ eTen heTen_D 2).toEquiv ∘ ver3TensorMap₂ DM DN =
        ver3TensorMap₂ DM' DN' ∘ eSrc.toEquiv := funext hcomm
    have hcb : Function.Bijective ((bottomLayerEquiv _ _ eTen heTen_D 2).toEquiv ∘
        ver3TensorMap₂ DM DN) := by
      rw [hcomp]; exact h2.comp eSrc.bijective
    exact (Function.Bijective.of_comp_iff' (bottomLayerEquiv _ _ eTen heTen_D 2).bijective _).mp
      hcb

omit [CharP K 3] in
/-- General Jordan-block decomposition for any nilpotent `DV ^ p = 0`. -/
lemma exists_shift_piMap_decomp {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {p : ℕ} {DV : Module.End K V} (hDV : DV ^ p = 0) :
    ∃ (k : ℕ) (a : Fin k → ℕ) (e : V ≃ₗ[K] (∀ i : Fin k, Fin (a i) → K)),
      (∀ i, 1 ≤ a i ∧ a i ≤ p) ∧
      (∀ v, e (DV v) = LinearMap.piMap (fun i ↦ shift K (a i)) (e v)) := by
  have hsub : ((1 + DV) - 1) ^ p = 0 := by simpa using hDV
  obtain ⟨k, a, e, ha_pos, he, ha_card⟩ :=
    exists_piMap_jordanBlock (⟨p, hsub⟩ : IsUnipotent (1 + DV))
  have ha_le : ∀ i, a i ≤ p := fun i ↦ by
    by_contra hgt
    have h0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hsub (by omega : p < a i)
    rw [ha_card (a i) (ha_pos i)] at h0
    have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦ a j = a i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    omega
  refine ⟨k, a, e, fun i ↦ ⟨ha_pos i, ha_le i⟩, fun v ↦ ?_⟩
  have h := he v
  have h1 : (LinearMap.piMap fun i ↦ jordanBlock K (a i)) =
      1 + LinearMap.piMap (fun i ↦ shift K (a i)) := by
    apply LinearMap.ext; intro w; funext i; simp [jordanBlock]
  rw [h1] at h
  simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h
  exact add_left_cancel h

/-- Both `ver3TensorMap₁` and `ver3TensorMap₂` are bijective for any finite-dimensional `C_3`
modules `DM ^ 3 = 0`, `DN ^ 3 = 0`. -/
theorem ver3TensorMap_bijective [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (hM : DM ^ 3 = 0) (hN : DN ^ 3 = 0) :
    Function.Bijective (ver3TensorMap₁ DM DN) ∧ Function.Bijective (ver3TensorMap₂ DM DN) := by
  obtain ⟨k₁, a₁, e₁, ha₁, he₁⟩ := exists_shift_piMap_decomp hM
  obtain ⟨k₂, a₂, e₂, ha₂, he₂⟩ := exists_shift_piMap_decomp hN
  have hblocks : Function.Bijective (ver3TensorMap₁ (LinearMap.piMap fun i ↦ shift K (a₁ i))
        (LinearMap.piMap fun j ↦ shift K (a₂ j))) ∧
      Function.Bijective (ver3TensorMap₂ (LinearMap.piMap fun i ↦ shift K (a₁ i))
        (LinearMap.piMap fun j ↦ shift K (a₂ j))) := by
    have hright : ∀ i, Function.Bijective (ver3TensorMap₁ (shift K (a₁ i))
          (LinearMap.piMap fun j ↦ shift K (a₂ j))) ∧
        Function.Bijective (ver3TensorMap₂ (shift K (a₁ i))
          (LinearMap.piMap fun j ↦ shift K (a₂ j))) := fun i ↦ by
      have hsw := ver3TensorMap_bijective_piLeft (fun j ↦ shift K (a₂ j)) (shift K (a₁ i))
        (fun j ↦ (ver3TensorMap_bijective_single (a₂ j) (a₁ i) (ha₂ j).1 (ha₂ j).2
          (ha₁ i).1 (ha₁ i).2).1)
        (fun j ↦ (ver3TensorMap_bijective_single (a₂ j) (a₁ i) (ha₂ j).1 (ha₂ j).2
          (ha₁ i).1 (ha₁ i).2).2)
      exact ver3TensorMap_bijective_swap _ _ hsw.1 hsw.2
    exact ver3TensorMap_bijective_piLeft (fun i ↦ shift K (a₁ i))
      (LinearMap.piMap fun j ↦ shift K (a₂ j)) (fun i ↦ (hright i).1) (fun i ↦ (hright i).2)
  exact ver3TensorMap_bijective_equiv e₁ he₁ e₂ he₂ hblocks.1 hblocks.2

/-- Explicit monoidal isomorphism on `F_1`:
`(F_1(DM) ⊗ F_1(DN)) × (F_2(DM) ⊗ F_2(DN)) ≃ₗ[K] F_1(tensorDiff DM DN)`. -/
noncomputable def ver3TensorEquiv₁ [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (hM : DM ^ 3 = 0) (hN : DN ^ 3 = 0) :
    ((BottomLayer DM 1 ⊗[K] BottomLayer DN 1) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) ≃ₗ[K]
      BottomLayer (tensorDiff DM DN) 1 :=
  LinearEquiv.ofBijective (ver3TensorMap₁ DM DN) (ver3TensorMap_bijective hM hN).1

/-- Explicit monoidal isomorphism on `F_2`:
`(F_1(DM) ⊗ F_2(DN)) × (F_2(DM) ⊗ F_1(DN)) ≃ₗ[K] F_2(tensorDiff DM DN)`. -/
noncomputable def ver3TensorEquiv₂ [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (hM : DM ^ 3 = 0) (hN : DN ^ 3 = 0) :
    ((BottomLayer DM 1 ⊗[K] BottomLayer DN 2) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) ≃ₗ[K]
      BottomLayer (tensorDiff DM DN) 2 :=
  LinearEquiv.ofBijective (ver3TensorMap₂ DM DN) (ver3TensorMap_bijective hM hN).2

end Ver3TensorEquiv

end OddPJordan
