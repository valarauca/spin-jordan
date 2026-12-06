module

public import OddPJordan.Engine.VerP
public import Mathlib.Algebra.Algebra.Bilinear
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.TensorJordan
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.IntervalCases

set_option linter.style.header false

/-! # OddPJordan.Engine.VerPMonoidal
Bilinear bottom-layer pairings in `Ver_p` (`IsUnipBilin`, `verPBilin11`, `verPBilin1c`, `verPBilinc1`,
associativity), characteristic-3 odd-odd pairing (`ver3Bilin22`) and full `Ver_3` associativity,
the `Ver_3` super-algebra functor (`Ver3Alg`), and the canonical monoidal equivalence
`Ver_3 ≃ sVec_K` (`ver3TensorMap_bijective`, `ver3TensorEquiv`). -/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable {K M N Q : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q]

private lemma three_smul_eq_zero_char3 [CharP K 3] {V : Type*} [AddCommGroup V] [Module K V] (v : V) : ((3 : ℕ) : K) • v = 0 := by
  rw [CharP.cast_eq_zero K 3, zero_smul]
private lemma tensor_map_eq {A B C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (f g : (A ⊗[K] B) →ₗ[K] C) (h : ∀ a b, f (a ⊗ₜ[K] b) = g (a ⊗ₜ[K] b)) (z) : f z = g z := LinearMap.congr_fun (TensorProduct.ext' h) z
private lemma bottomLayerHom_id (D : Module.End K M) (c : ℕ) : bottomLayerHom D D LinearMap.id (fun _ ↦ rfl) c = LinearMap.id :=
  LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩; exact bottomLayerHom_mkQ D D LinearMap.id (fun _ ↦ rfl) c _
private lemma bottomLayerHom_congr {DM : Module.End K M} {DN : Module.End K N} {f₁ f₂ : M →ₗ[K] N} (h : f₁ = f₂)
    (h₁ : ∀ x, f₁ (DM x) = DN (f₁ x)) (h₂ : ∀ x, f₂ (DM x) = DN (f₂ x)) (c : ℕ) :
    bottomLayerHom DM DN f₁ h₁ c = bottomLayerHom DM DN f₂ h₂ c := by subst h; rfl
private def blEquiv {DM : Module.End K M} {DN : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ x, e (DM x) = DN (e x)) (c : ℕ) : BottomLayer DM c ≃ₗ[K] BottomLayer DN c :=
  LinearEquiv.ofLinearMap (bottomLayerHom DM DN e.toLinearMap he c) (bottomLayerHom DN DM e.symm.toLinearMap (fun y ↦ e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])) c)
    (LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; simp only [LinearMap.comp_apply, LinearMap.id_apply, bottomLayerHom_mkQ]; congr 1; exact Subtype.ext (e.apply_symm_apply v.1))
    (LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; simp only [LinearMap.comp_apply, LinearMap.id_apply, bottomLayerHom_mkQ]; congr 1; exact Subtype.ext (e.symm_apply_apply v.1))
private def blPiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    (D : ∀ i, Module.End K (P i)) (c : ℕ) : BottomLayer (LinearMap.piMap D) c ≃ₗ[K] ∀ i, BottomLayer (D i) c :=
  have hsI : ∀ i v, LinearMap.single K P i (D i v) = LinearMap.piMap D (LinearMap.single K P i v) := fun i v ↦ funext fun j ↦ by by_cases h : j = i <;> [(subst h; simp); simp [Pi.single_eq_of_ne h]]
  LinearEquiv.ofLinearMap (LinearMap.pi fun i ↦ bottomLayerHom (LinearMap.piMap D) (D i) (LinearMap.proj i) (fun _ ↦ rfl) c)
    (∑ i : ι, (bottomLayerHom (D i) (LinearMap.piMap D) (LinearMap.single K P i) (hsI i) c).comp (LinearMap.proj i))
    (LinearMap.ext fun f ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · rcases Submodule.Quotient.mk_surjective _ (f j) with ⟨v, hv⟩; rw [← hv, bottomLayerHom_mkQ, bottomLayerHom_mkQ]; congr 1; exact Subtype.ext (Pi.single_eq_same j v.1)
      · intro i _ hij; rcases Submodule.Quotient.mk_surjective _ (f i) with ⟨v, hv⟩; rw [← hv, bottomLayerHom_mkQ, bottomLayerHom_mkQ, Submodule.Quotient.mk_eq_zero]
        exact (show (⟨Pi.single i v.1 j, _⟩ : layerNum (D j) c) = 0 from Subtype.ext (Pi.single_eq_of_ne (Ne.symm hij) v.1)) ▸ Submodule.zero_mem _
      · intro h; exact absurd (Finset.mem_univ j) h)
    (LinearMap.ext fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply, bottomLayerHom_mkQ]
      have ht : ∀ i : ι, (Submodule.Quotient.mk ⟨Pi.single i (v.1 i), mapsTo_ker_inf_range_pow_hom (LinearMap.single K P i) (hsI i) (c - 1) ⟨v.1 i, mapsTo_ker_inf_range_pow_hom (LinearMap.proj i) (fun _ ↦ rfl) (c - 1) ⟨v.1, v.2, rfl⟩, rfl⟩⟩ : BottomLayer (LinearMap.piMap D) c) = (layerDen (LinearMap.piMap D) c).mkQ ⟨Pi.single i (v.1 i), _⟩ := fun _ ↦ rfl
      rw [Finset.sum_congr rfl fun i _ ↦ ht i, ← map_sum, Submodule.mkQ_apply]; congr 1; apply Subtype.ext; ext j
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne (Ne.symm hkj)]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp)
private noncomputable def piTensorEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] (R : Type*) [AddCommGroup R] [Module K R] :
    ((∀ i, P i) ⊗[K] R) ≃ₗ[K] (∀ i, P i ⊗[K] R) :=
  (TensorProduct.comm K (∀ i, P i) R).trans ((TensorProduct.piRight K K R P).trans (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.comm K R _))
private lemma piTensorEquiv_tmul {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] (R : Type*) [AddCommGroup R] [Module K R] (f : ∀ i, P i) (r : R) (i : ι) :
    piTensorEquiv (K := K) P R (f ⊗ₜ[K] r) i = f i ⊗ₜ[K] r := by
  simp [piTensorEquiv, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
private def piProdEquiv {ι : Type*} (A B : ι → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)] :
    ((∀ i, A i) × (∀ i, B i)) ≃ₗ[K] (∀ i, A i × B i) where
  toFun p i := (p.1 i, p.2 i); invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
private lemma piMap_bijective {ι : Type*} {A B : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    (f : ∀ i, A i →ₗ[K] B i) (hf : ∀ i, Function.Bijective (f i)) : Function.Bijective (LinearMap.piMap f) :=
  ⟨fun x y h ↦ funext fun i ↦ (hf i).1 (congr_fun h i), fun y ↦ ⟨fun i ↦ Classical.choose ((hf i).2 (y i)), funext fun i ↦ Classical.choose_spec ((hf i).2 (y i))⟩⟩
private lemma finrank_bottomLayer_shift_block (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) : finrank K (BottomLayer (shift K a) c) = if c = a then 1 else 0 := by
  have h := finrank_bottomLayer_eq_blockCount (K := K) (jordanBlock K a) hc; rwa [jordanBlock_sub_one, blockCount_jordanBlock K ha c] at h

end PrivateHelpers

public section

variable {K : Type*} [Field K]
variable {M N Q L MN NL : Type*}
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup Q] [Module K Q]
variable [AddCommGroup L] [Module K L] [AddCommGroup MN] [Module K MN] [AddCommGroup NL] [Module K NL]

/-! ### 1. General `Ver_p` Bilinear Pairings (`(1,1)`, `(1,c)`, `(c,1)`) -/

@[expose] def IsUnipBilin (DM : Module.End K M) (DN : Module.End K N) (DQ : Module.End K Q) (B : M →ₗ[K] N →ₗ[K] Q) : Prop :=
  ∀ m n, DQ (B m n) = B (DM m) n + B m (DN n) + B (DM m) (DN n)

theorem isUnipBilin_flip {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B) :
    IsUnipBilin DN DM DQ B.flip := fun n m ↦ by simp only [LinearMap.flip_apply, hB m n]; abel
theorem isUnipBilin_tensorMk (DM : Module.End K M) (DN : Module.End K N) : IsUnipBilin DM DN (tensorDiff DM DN) (TensorProduct.mk K M N) := fun m n ↦ by
  simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, TensorProduct.mk_apply, TensorProduct.map_tmul, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
theorem isUnipBilin_algMul {R : Type*} [Ring R] [Algebra K R] (P : R →ₐ[K] R) :
    IsUnipBilin (P.toLinearMap - 1) (P.toLinearMap - 1) (P.toLinearMap - 1) (LinearMap.mul K R) := fun x y ↦ by
  simp only [LinearMap.mul_apply', LinearMap.sub_apply, AlgHom.toLinearMap_apply, Module.End.one_apply, map_mul, mul_sub, sub_mul]; abel

theorem mem_layerNum_one {DM : Module.End K M} {m : M} (hm : DM m = 0) : m ∈ layerNum DM 1 := ⟨LinearMap.mem_ker.mpr hm, ⟨m, by simp⟩⟩
theorem mem_layerNum_of_pow {DM : Module.End K M} {c : ℕ} {m m' : M} (hm : DM m = 0) (hm' : (DM ^ (c - 1)) m' = m) : m ∈ layerNum DM c := ⟨LinearMap.mem_ker.mpr hm, ⟨m', hm'⟩⟩
theorem mkQ_eq_zero_of_mem_range_pow {DM : Module.End K M} {c : ℕ} {v : layerNum DM c} (hv : v.1 ∈ LinearMap.range (DM ^ c)) : (Submodule.Quotient.mk v : BottomLayer DM c) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨v.2.1, hv⟩

theorem isUnipBilin_pow_right {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B) {m : M} (hm : DM m = 0) (k : ℕ) (n : N) :
    (DQ ^ k) (B m n) = B m ((DN ^ k) n) := by
  induction k with | zero => simp | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hB, hm]; simp
theorem isUnipBilin_pow_left {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B) {n : N} (hn : DN n = 0) (k : ℕ) (m : M) :
    (DQ ^ k) (B m n) = B ((DM ^ k) m) n := isUnipBilin_pow_right (isUnipBilin_flip hB) hn k m
theorem isUnipBilin_pow_of_sq_zero_left {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {m m' : M} (hm : DM m = 0) (hm' : DM m' = m) (n' : N) :
    ∀ k : ℕ, 1 ≤ k → (DQ ^ k) (B m' n') = (k : K) • B m ((DN ^ (k - 1)) n') + B m' ((DN ^ k) n') + (k : K) • B m ((DN ^ k) n') := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp only [Nat.zero_add, pow_one, Nat.cast_one, one_smul, Nat.sub_self, pow_zero, Module.End.one_apply]; rw [hB, hm']
    | succ k' =>
      rw [pow_succ', Module.End.mul_apply, ih (Nat.succ_pos _)]; simp only [map_add, map_smul, Nat.add_sub_cancel]
      have h1 : ∀ u : N, DQ (B m u) = B m (DN u) := fun u ↦ by simpa [pow_one] using isUnipBilin_pow_right hB hm 1 u
      have hstep : ∀ t : ℕ, DN ((DN ^ t) n') = (DN ^ (t + 1)) n' := fun t ↦ by rw [pow_succ', Module.End.mul_apply]
      rw [h1, h1, hB, hm', hstep k', hstep (k' + 1), show ((k' + 1 + 1 : ℕ) : K) = ((k' + 1 : ℕ) : K) + 1 by push_cast; ring, add_smul, add_smul, one_smul, one_smul]; abel

noncomputable def verPBilin11 {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) :
    BottomLayer DM 1 →ₗ[K] BottomLayer DN 1 →ₗ[K] BottomLayer DQ 1 :=
  let inner (m : layerNum DM 1) : BottomLayer DN 1 →ₗ[K] BottomLayer DQ 1 := Submodule.liftQ (layerDen DN 1)
    { toFun := fun y ↦ Submodule.Quotient.mk ⟨B m.1 y.1, mem_layerNum_one (by rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp y.2.1]; simp)⟩
      map_add' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (map_add (B m.1) _ _))
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (map_smul (B m.1) _ _)) }
    (fun y hy ↦ by
      rw [LinearMap.mem_ker]; rcases hy.2 with ⟨y', hy'⟩; apply mkQ_eq_zero_of_mem_range_pow; refine ⟨B m.1 y', ?_⟩
      rw [pow_one, hB, LinearMap.mem_ker.mp m.2.1]; simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero]; exact congrArg (B m.1) (by simpa [pow_one] using hy'))
  Submodule.liftQ (layerDen DM 1)
    { toFun := inner
      map_add' := fun _ _ ↦ LinearMap.ext fun n ↦ by rcases Submodule.Quotient.mk_surjective _ n with ⟨y, rfl⟩; simp only [inner, LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (by simp))
      map_smul' := fun _ _ ↦ LinearMap.ext fun n ↦ by rcases Submodule.Quotient.mk_surjective _ n with ⟨y, rfl⟩; simp only [inner, RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (by simp)) }
    (fun m hm ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun n ↦ by
      rcases Submodule.Quotient.mk_surjective _ n with ⟨y, rfl⟩; simp only [inner, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      rcases hm.2 with ⟨m', hm'⟩; apply mkQ_eq_zero_of_mem_range_pow; refine ⟨B m' y.1, ?_⟩
      rw [pow_one, hB, LinearMap.mem_ker.mp y.2.1]; simp only [map_zero, add_zero]; exact congrArg (fun u ↦ B u y.1) (by simpa [pow_one] using hm'))

@[simp] theorem verPBilin11_mk {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) (m : layerNum DM 1) (n : layerNum DN 1) :
    verPBilin11 B hB (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) = Submodule.Quotient.mk ⟨B m.1 n.1, mem_layerNum_one (by rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp n.2.1]; simp)⟩ := rfl

noncomputable def verPBilin1c (p : ℕ) [Fact p.Prime] [CharP K p] {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    BottomLayer DM 1 →ₗ[K] BottomLayer DN c →ₗ[K] BottomLayer DQ c :=
  let inner (m : layerNum DM 1) : BottomLayer DN c →ₗ[K] BottomLayer DQ c := Submodule.liftQ (layerDen DN c)
    { toFun := fun y ↦ Submodule.Quotient.mk ⟨B m.1 y.1, let ⟨y', hy'⟩ := y.2.2; mem_layerNum_of_pow (m' := B m.1 y')
        (by rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp y.2.1]; simp) (by rw [isUnipBilin_pow_right hB (LinearMap.mem_ker.mp m.2.1) (c - 1) y', hy'])⟩
      map_add' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (map_add (B m.1) _ _))
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (map_smul (B m.1) _ _)) }
    (fun y hy ↦ by
      rw [LinearMap.mem_ker]; rcases hy.2 with ⟨y'', hy''⟩; apply mkQ_eq_zero_of_mem_range_pow
      exact ⟨B m.1 y'', by rw [isUnipBilin_pow_right hB (LinearMap.mem_ker.mp m.2.1) c y'', hy'']⟩)
  Submodule.liftQ (layerDen DM 1)
    { toFun := inner
      map_add' := fun _ _ ↦ LinearMap.ext fun n ↦ by rcases Submodule.Quotient.mk_surjective _ n with ⟨y, rfl⟩; simp only [inner, LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (by simp))
      map_smul' := fun _ _ ↦ LinearMap.ext fun n ↦ by rcases Submodule.Quotient.mk_surjective _ n with ⟨y, rfl⟩; simp only [inner, RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, ← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (by simp)) }
    (fun m hm ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun n ↦ by
      rcases Submodule.Quotient.mk_surjective _ n with ⟨y, rfl⟩; simp only [inner, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      rcases hm.2 with ⟨m', hm'⟩; rcases y.2.2 with ⟨y', hy'⟩
      have hc_ne : (c : K) ≠ 0 := fun h0 ↦ absurd (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K p c).mp h0)) (not_le_of_gt hcp)
      have hDNc : (DN ^ c) y' = 0 := by rw [show c = (c - 1) + 1 by omega, pow_succ', Module.End.mul_apply, hy', LinearMap.mem_ker.mp y.2.1]
      apply mkQ_eq_zero_of_mem_range_pow; refine ⟨(c : K)⁻¹ • B m' y', ?_⟩
      rw [map_smul, isUnipBilin_pow_of_sq_zero_left hB (LinearMap.mem_ker.mp m.2.1) (by simpa [pow_one] using hm') y' c hc1, hy', hDNc]; simp [smul_smul, inv_mul_cancel₀ hc_ne])

@[simp] theorem verPBilin1c_mk (p : ℕ) [Fact p.Prime] [CharP K p] {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) (m : layerNum DM 1) (n : layerNum DN c) :
    verPBilin1c p B hB hc1 hcp (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n.1, let ⟨n', hn'⟩ := n.2.2; mem_layerNum_of_pow (m' := B m.1 n')
        (by rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp n.2.1]; simp) (by rw [isUnipBilin_pow_right hB (LinearMap.mem_ker.mp m.2.1) (c - 1) n', hn'])⟩ := rfl

noncomputable def verPBilinc1 (p : ℕ) [Fact p.Prime] [CharP K p] {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    BottomLayer DM c →ₗ[K] BottomLayer DN 1 →ₗ[K] BottomLayer DQ c :=
  (verPBilin1c p B.flip (isUnipBilin_flip hB) hc1 hcp).flip

@[simp] theorem verPBilinc1_mk (p : ℕ) [Fact p.Prime] [CharP K p] {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q}
    (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) (m : layerNum DM c) (n : layerNum DN 1) :
    verPBilinc1 p B hB hc1 hcp (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n.1, let ⟨m', hm'⟩ := m.2.2; mem_layerNum_of_pow (m' := B m' n.1)
        (by rw [hB, LinearMap.mem_ker.mp m.2.1, LinearMap.mem_ker.mp n.2.1]; simp) (by rw [isUnipBilin_pow_left hB (LinearMap.mem_ker.mp n.2.1) (c - 1) m', hm'])⟩ := rfl

theorem verPBilin11_comp {M' N' Q' : Type*} [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N'] [AddCommGroup Q'] [Module K Q']
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {DM' : Module.End K M'} {DN' : Module.End K N'} {DQ' : Module.End K Q'}
    {B : M →ₗ[K] N →ₗ[K] Q} {B' : M' →ₗ[K] N' →ₗ[K] Q'} (hB : IsUnipBilin DM DN DQ B) (hB' : IsUnipBilin DM' DN' DQ' B')
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x)) (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (h : Q →ₗ[K] Q') (hh : ∀ z, h (DQ z) = DQ' (h z)) (heq : ∀ x y, h (B x y) = B' (f x) (g y)) (x : BottomLayer DM 1) (y : BottomLayer DN 1) :
    bottomLayerHom DQ DQ' h hh 1 (verPBilin11 B hB x y) = verPBilin11 B' hB' (bottomLayerHom DM DM' f hf 1 x) (bottomLayerHom DN DN' g hg 1 y) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩
  simp only [verPBilin11_mk, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (heq m.1 n.1))

theorem verPBilin1c_comp (p : ℕ) [Fact p.Prime] [CharP K p] {M' N' Q' : Type*} [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N'] [AddCommGroup Q'] [Module K Q']
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {DM' : Module.End K M'} {DN' : Module.End K N'} {DQ' : Module.End K Q'}
    {B : M →ₗ[K] N →ₗ[K] Q} {B' : M' →ₗ[K] N' →ₗ[K] Q'} (hB : IsUnipBilin DM DN DQ B) (hB' : IsUnipBilin DM' DN' DQ' B') {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x)) (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (h : Q →ₗ[K] Q') (hh : ∀ z, h (DQ z) = DQ' (h z)) (heq : ∀ x y, h (B x y) = B' (f x) (g y)) (x : BottomLayer DM 1) (y : BottomLayer DN c) :
    bottomLayerHom DQ DQ' h hh c (verPBilin1c p B hB hc1 hcp x y) = verPBilin1c p B' hB' hc1 hcp (bottomLayerHom DM DM' f hf 1 x) (bottomLayerHom DN DN' g hg c y) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩
  simp only [verPBilin1c_mk, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (heq m.1 n.1))

theorem verPBilinc1_comp (p : ℕ) [Fact p.Prime] [CharP K p] {M' N' Q' : Type*} [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N'] [AddCommGroup Q'] [Module K Q']
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {DM' : Module.End K M'} {DN' : Module.End K N'} {DQ' : Module.End K Q'}
    {B : M →ₗ[K] N →ₗ[K] Q} {B' : M' →ₗ[K] N' →ₗ[K] Q'} (hB : IsUnipBilin DM DN DQ B) (hB' : IsUnipBilin DM' DN' DQ' B') {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x)) (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (h : Q →ₗ[K] Q') (hh : ∀ z, h (DQ z) = DQ' (h z)) (heq : ∀ x y, h (B x y) = B' (f x) (g y)) (x : BottomLayer DM c) (y : BottomLayer DN 1) :
    bottomLayerHom DQ DQ' h hh c (verPBilinc1 p B hB hc1 hcp x y) = verPBilinc1 p B' hB' hc1 hcp (bottomLayerHom DM DM' f hf c x) (bottomLayerHom DN DN' g hg 1 y) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩
  simp only [verPBilinc1_mk, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (heq m.1 n.1))

theorem verPBilin_assoc_111 {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L} {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL} {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23) (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l)) (x : BottomLayer DM 1) (y : BottomLayer DN 1) (z : BottomLayer DL 1) :
    verPBilin11 BL hL (verPBilin11 B12 h12 x y) z = verPBilin11 BR hR x (verPBilin11 B23 h23 y z) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩; rcases Submodule.Quotient.mk_surjective _ z with ⟨l, rfl⟩
  simp only [verPBilin11_mk]; exact congrArg _ (Subtype.ext (hass m.1 n.1 l.1))

theorem verPBilin_assoc_11c (p : ℕ) [Fact p.Prime] [CharP K p] {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L} {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL} {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23) (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l)) (x : BottomLayer DM 1) (y : BottomLayer DN 1) (z : BottomLayer DL c) :
    verPBilin1c p BL hL hc1 hcp (verPBilin11 B12 h12 x y) z = verPBilin1c p BR hR hc1 hcp x (verPBilin1c p B23 h23 hc1 hcp y z) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩; rcases Submodule.Quotient.mk_surjective _ z with ⟨l, rfl⟩
  simp only [verPBilin11_mk, verPBilin1c_mk]; exact congrArg _ (Subtype.ext (hass m.1 n.1 l.1))

theorem verPBilin_assoc_1c1 (p : ℕ) [Fact p.Prime] [CharP K p] {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L} {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL} {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23) (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l)) (x : BottomLayer DM 1) (y : BottomLayer DN c) (z : BottomLayer DL 1) :
    verPBilinc1 p BL hL hc1 hcp (verPBilin1c p B12 h12 hc1 hcp x y) z = verPBilin1c p BR hR hc1 hcp x (verPBilinc1 p B23 h23 hc1 hcp y z) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩; rcases Submodule.Quotient.mk_surjective _ z with ⟨l, rfl⟩
  simp only [verPBilin1c_mk, verPBilinc1_mk]; exact congrArg _ (Subtype.ext (hass m.1 n.1 l.1))

theorem verPBilin_assoc_c11 (p : ℕ) [Fact p.Prime] [CharP K p] {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L} {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL} {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23) (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l)) (x : BottomLayer DM c) (y : BottomLayer DN 1) (z : BottomLayer DL 1) :
    verPBilinc1 p BL hL hc1 hcp (verPBilinc1 p B12 h12 hc1 hcp x y) z = verPBilinc1 p BR hR hc1 hcp x (verPBilin11 B23 h23 y z) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩; rcases Submodule.Quotient.mk_surjective _ z with ⟨l, rfl⟩
  simp only [verPBilin11_mk, verPBilinc1_mk]; exact congrArg _ (Subtype.ext (hass m.1 n.1 l.1))

/-! ### 2. Characteristic-3 Odd-Odd Pairing (`ver3Bilin22`) and Full Associativity -/

theorem ver3Bilin22_elem_ker {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {m m' : M} {n n' : N} (hm : DM m = 0) (hm' : DM m' = m) (hn : DN n = 0) (hn' : DN n' = n) : DQ (B m n' - B m' n) = 0 := by
  rw [map_sub, hB, hB, hm, hn, hm', hn']; simp

theorem ver3Bilin22_mk_indep {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {B : M →ₗ[K] N →ₗ[K] Q} (hB : IsUnipBilin DM DN DQ B)
    {m m₁' m₂' : M} {n n₁' n₂' : N} (hm : DM m = 0) (hm₁ : DM m₁' = m) (hm₂ : DM m₂' = m) (hn : DN n = 0) (hn₁ : DN n₁' = n) (hn₂ : DN n₂' = n) :
    (Submodule.Quotient.mk ⟨B m n₁' - B m₁' n, mem_layerNum_one (ver3Bilin22_elem_ker hB hm hm₁ hn hn₁)⟩ : BottomLayer DQ 1) =
      Submodule.Quotient.mk ⟨B m n₂' - B m₂' n, mem_layerNum_one (ver3Bilin22_elem_ker hB hm hm₂ hn hn₂)⟩ := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub]; apply mkQ_eq_zero_of_mem_range_pow; refine ⟨B m₁' (n₁' - n₂') - B (m₁' - m₂') n₂', ?_⟩
  have hdn : DN (n₁' - n₂') = 0 := by rw [map_sub, hn₁, hn₂, sub_self]
  have hdm : DM (m₁' - m₂') = 0 := by rw [map_sub, hm₁, hm₂, sub_self]
  rw [pow_one, map_sub, hB, hB, hdn, hdm, hm₁, hn₂]; simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero, map_sub, LinearMap.sub_apply]
  change B m n₁' - B m n₂' - (B m₁' n - B m₂' n) = B m n₁' - B m₁' n - (B m n₂' - B m₂' n); abel

noncomputable def ver3Bilin22_raw {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    (m : layerNum DM 2) (n : layerNum DN 2) : BottomLayer DQ 1 :=
  Submodule.Quotient.mk ⟨B m.1 (Classical.choose n.2.2) - B (Classical.choose m.2.2) n.1,
    mem_layerNum_one (ver3Bilin22_elem_ker hB (LinearMap.mem_ker.mp m.2.1) (by simpa [pow_one] using Classical.choose_spec m.2.2) (LinearMap.mem_ker.mp n.2.1) (by simpa [pow_one] using Classical.choose_spec n.2.2))⟩

theorem ver3Bilin22_raw_eq {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    (m : layerNum DM 2) (n : layerNum DN 2) {m' : M} {n' : N} (hm' : DM m' = m.1) (hn' : DN n' = n.1) :
    ver3Bilin22_raw B hB m n = Submodule.Quotient.mk ⟨B m.1 n' - B m' n.1, mem_layerNum_one (ver3Bilin22_elem_ker hB (LinearMap.mem_ker.mp m.2.1) hm' (LinearMap.mem_ker.mp n.2.1) hn')⟩ :=
  ver3Bilin22_mk_indep hB (LinearMap.mem_ker.mp m.2.1) (by simpa [pow_one] using Classical.choose_spec m.2.2) hm' (LinearMap.mem_ker.mp n.2.1) (by simpa [pow_one] using Classical.choose_spec n.2.2) hn'

noncomputable def ver3Bilin22 {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) :
    BottomLayer DM 2 →ₗ[K] BottomLayer DN 2 →ₗ[K] BottomLayer DQ 1 :=
  let inner (m : layerNum DM 2) : BottomLayer DN 2 →ₗ[K] BottomLayer DQ 1 := Submodule.liftQ (layerDen DN 2)
    { toFun := fun y ↦ ver3Bilin22_raw B hB m y
      map_add' := fun y₁ y₂ ↦ by
        rcases m.2.2 with ⟨m', hm'⟩; rcases y₁.2.2 with ⟨y₁', hy₁'⟩; rcases y₂.2.2 with ⟨y₂', hy₂'⟩
        have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
        have hy1 : DN y₁' = y₁.1 := by simpa [pow_one] using hy₁'
        have hy2 : DN y₂' = y₂.1 := by simpa [pow_one] using hy₂'
        rw [ver3Bilin22_raw_eq B hB m (y₁ + y₂) (m' := m') (n' := y₁' + y₂') hm1 (by rw [map_add, hy1, hy2]; rfl), ver3Bilin22_raw_eq B hB m y₁ hm1 hy1, ver3Bilin22_raw_eq B hB m y₂ hm1 hy2, ← Submodule.Quotient.mk_add]
        refine congrArg _ (Subtype.ext ?_); change B m.1 (y₁' + y₂') - B m' (y₁.1 + y₂.1) = (B m.1 y₁' - B m' y₁.1) + (B m.1 y₂' - B m' y₂.1); simp only [map_add]; abel
      map_smul' := fun r y ↦ by
        rcases m.2.2 with ⟨m', hm'⟩; rcases y.2.2 with ⟨y', hy'⟩
        have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
        have hy1 : DN y' = y.1 := by simpa [pow_one] using hy'
        rw [RingHom.id_apply, ver3Bilin22_raw_eq B hB m (r • y) hm1 (by rw [map_smul, hy1]; rfl), ver3Bilin22_raw_eq B hB m y hm1 hy1, ← Submodule.Quotient.mk_smul]
        refine congrArg _ (Subtype.ext ?_); change B m.1 (r • y') - B m' (r • y.1) = r • (B m.1 y' - B m' y.1); simp only [map_smul, smul_sub] }
    (fun y hy ↦ by
      rw [LinearMap.mem_ker]; rcases m.2.2 with ⟨m', hm'⟩; rcases hy.2 with ⟨y'', hy''⟩
      have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
      have hy1 : DN (DN y'') = y.1 := by simpa [pow_two, Module.End.mul_apply] using hy''
      change ver3Bilin22_raw B hB m y = 0; rw [ver3Bilin22_raw_eq B hB m y hm1 hy1]; apply mkQ_eq_zero_of_mem_range_pow
      refine ⟨(2 : K) • B m.1 y'' + B m.1 (DN y'') - B m' (DN y''), ?_⟩
      change (DQ ^ 1) _ = B m.1 (DN y'') - B m' y.1
      rw [pow_one, map_sub, map_add, map_smul, hB, hB, hB, LinearMap.mem_ker.mp m.2.1, hm1, hy1]; simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero, two_smul]; abel)
  Submodule.liftQ (layerDen DM 2)
    { toFun := inner
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun n ↦ by
        rcases Submodule.Quotient.mk_surjective _ n with ⟨y, rfl⟩; rcases m₁.2.2 with ⟨m₁', hm₁'⟩; rcases m₂.2.2 with ⟨m₂', hm₂'⟩; rcases y.2.2 with ⟨y', hy'⟩
        have hm1 : DM m₁' = m₁.1 := by simpa [pow_one] using hm₁'
        have hm2 : DM m₂' = m₂.1 := by simpa [pow_one] using hm₂'
        have hy1 : DN y' = y.1 := by simpa [pow_one] using hy'
        simp only [inner, LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [ver3Bilin22_raw_eq B hB (m₁ + m₂) y (m' := m₁' + m₂') (n' := y') (by rw [map_add, hm1, hm2]; rfl) hy1, ver3Bilin22_raw_eq B hB m₁ y hm1 hy1, ver3Bilin22_raw_eq B hB m₂ y hm2 hy1, ← Submodule.Quotient.mk_add]
        refine congrArg _ (Subtype.ext ?_); change B (m₁.1 + m₂.1) y' - B (m₁' + m₂') y.1 = (B m₁.1 y' - B m₁' y.1) + (B m₂.1 y' - B m₂' y.1); simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun r m ↦ LinearMap.ext fun n ↦ by
        rcases Submodule.Quotient.mk_surjective _ n with ⟨y, rfl⟩; rcases m.2.2 with ⟨m', hm'⟩; rcases y.2.2 with ⟨y', hy'⟩
        have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
        have hy1 : DN y' = y.1 := by simpa [pow_one] using hy'
        simp only [inner, RingHom.id_apply, LinearMap.smul_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [ver3Bilin22_raw_eq B hB (r • m) y (by rw [map_smul, hm1]; rfl) hy1, ver3Bilin22_raw_eq B hB m y hm1 hy1, ← Submodule.Quotient.mk_smul]
        refine congrArg _ (Subtype.ext ?_); change B (r • m.1) y' - B (r • m') y.1 = r • (B m.1 y' - B m' y.1); simp only [map_smul, LinearMap.smul_apply, smul_sub] }
    (fun m hm ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun n ↦ by
      rcases Submodule.Quotient.mk_surjective _ n with ⟨y, rfl⟩; simp only [inner, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      rcases hm.2 with ⟨m'', hm''⟩; rcases y.2.2 with ⟨y', hy'⟩
      have hm1 : DM (DM m'') = m.1 := by simpa [pow_two, Module.End.mul_apply] using hm''
      have hy1 : DN y' = y.1 := by simpa [pow_one] using hy'
      rw [ver3Bilin22_raw_eq B hB m y hm1 hy1]; apply mkQ_eq_zero_of_mem_range_pow
      refine ⟨B (DM m'') y' - (2 : K) • B m'' y.1 - B (DM m'') y.1, ?_⟩
      change (DQ ^ 1) _ = B m.1 y' - B (DM m'') y.1
      rw [pow_one, map_sub, map_sub, map_smul, hB, hB, hB, LinearMap.mem_ker.mp y.2.1, hm1, hy1]; simp only [map_zero, add_zero, two_smul]; abel)

theorem ver3Bilin22_mk {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B)
    (m : layerNum DM 2) (n : layerNum DN 2) {m' : M} {n' : N} (hm' : DM m' = m.1) (hn' : DN n' = n.1) :
    ver3Bilin22 B hB (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk ⟨B m.1 n' - B m' n.1, mem_layerNum_one (ver3Bilin22_elem_ker hB (LinearMap.mem_ker.mp m.2.1) hm' (LinearMap.mem_ker.mp n.2.1) hn')⟩ :=
  ver3Bilin22_raw_eq B hB m n hm' hn'

theorem ver3Bilin22_comp {M' N' Q' : Type*} [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N'] [AddCommGroup Q'] [Module K Q']
    {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} {DM' : Module.End K M'} {DN' : Module.End K N'} {DQ' : Module.End K Q'}
    {B : M →ₗ[K] N →ₗ[K] Q} {B' : M' →ₗ[K] N' →ₗ[K] Q'} (hB : IsUnipBilin DM DN DQ B) (hB' : IsUnipBilin DM' DN' DQ' B')
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x)) (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (h : Q →ₗ[K] Q') (hh : ∀ z, h (DQ z) = DQ' (h z)) (heq : ∀ x y, h (B x y) = B' (f x) (g y)) (x : BottomLayer DM 2) (y : BottomLayer DN 2) :
    bottomLayerHom DQ DQ' h hh 1 (ver3Bilin22 B hB x y) = ver3Bilin22 B' hB' (bottomLayerHom DM DM' f hf 2 x) (bottomLayerHom DN DN' g hg 2 y) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩
  rcases m.2.2 with ⟨m', hm'⟩; rcases n.2.2 with ⟨n', hn'⟩
  have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
  have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
  rw [ver3Bilin22_mk B hB m n hm1 hn1, bottomLayerHom_mkQ, bottomLayerHom_mkQ, bottomLayerHom_mkQ, ver3Bilin22_mk B' hB' _ _ (by rw [← hf, hm1]) (by rw [← hg, hn1])]
  refine congrArg _ (Subtype.ext ?_); change h (B m.1 n' - B m' n.1) = B' (f m.1) (g n') - B' (f m') (g n.1); rw [map_sub, heq, heq]

theorem ver3Bilin22_flip {DM : Module.End K M} {DN : Module.End K N} {DQ : Module.End K Q} (B : M →ₗ[K] N →ₗ[K] Q) (hB : IsUnipBilin DM DN DQ B) (x : BottomLayer DM 2) (y : BottomLayer DN 2) :
    ver3Bilin22 B.flip (isUnipBilin_flip hB) y x = -ver3Bilin22 B hB x y := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩
  rcases m.2.2 with ⟨m', hm'⟩; rcases n.2.2 with ⟨n', hn'⟩
  have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
  have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
  rw [ver3Bilin22_mk B.flip _ n m hn1 hm1, ver3Bilin22_mk B hB m n hm1 hn1, ← Submodule.Quotient.mk_neg]
  refine congrArg _ (Subtype.ext ?_); change B m' n.1 - B m.1 n' = -(B m.1 n' - B m' n.1); abel

theorem ver3Bilin_assoc_122 [CharP K 3] {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L} {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL} {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23) (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l)) (x : BottomLayer DM 1) (y : BottomLayer DN 2) (z : BottomLayer DL 2) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ver3Bilin22 BL hL (verPBilin1c 3 B12 h12 (by decide) (by decide) x y) z = verPBilin11 BR hR x (ver3Bilin22 B23 h23 y z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; dsimp only
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩; rcases Submodule.Quotient.mk_surjective _ z with ⟨l, rfl⟩
  rcases n.2.2 with ⟨n', hn'⟩; rcases l.2.2 with ⟨l', hl'⟩
  have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
  have hl1 : DL l' = l.1 := by simpa [pow_one] using hl'
  rw [verPBilin1c_mk, ver3Bilin22_mk BL hL _ l (by rw [h12, LinearMap.mem_ker.mp m.2.1, hn1]; simp) hl1, ver3Bilin22_mk B23 h23 n l hn1 hl1, verPBilin11_mk]
  refine congrArg _ (Subtype.ext ?_); change BL (B12 m.1 n.1) l' - BL (B12 m.1 n') l.1 = BR m.1 (B23 n.1 l' - B23 n' l.1); rw [map_sub, hass, hass]

theorem ver3Bilin_assoc_221 [CharP K 3] {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L} {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL} {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23) (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l)) (x : BottomLayer DM 2) (y : BottomLayer DN 2) (z : BottomLayer DL 1) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    verPBilin11 BL hL (ver3Bilin22 B12 h12 x y) z = ver3Bilin22 BR hR x (verPBilinc1 3 B23 h23 (by decide) (by decide) y z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; dsimp only
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩; rcases Submodule.Quotient.mk_surjective _ z with ⟨l, rfl⟩
  rcases m.2.2 with ⟨m', hm'⟩; rcases n.2.2 with ⟨n', hn'⟩
  have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
  have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
  rw [ver3Bilin22_mk B12 h12 m n hm1 hn1, verPBilin11_mk, verPBilinc1_mk, ver3Bilin22_mk BR hR m _ hm1 (by rw [h23, LinearMap.mem_ker.mp l.2.1, hn1]; simp)]
  refine congrArg _ (Subtype.ext ?_); change BL (B12 m.1 n' - B12 m' n.1) l.1 = BR m.1 (B23 n' l.1) - BR m' (B23 n.1 l.1); rw [map_sub, LinearMap.sub_apply, hass, hass]

theorem ver3Bilin_assoc_212 [CharP K 3] {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L} {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL} {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23) (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l)) (x : BottomLayer DM 2) (y : BottomLayer DN 1) (z : BottomLayer DL 2) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ver3Bilin22 BL hL (verPBilinc1 3 B12 h12 (by decide) (by decide) x y) z = ver3Bilin22 BR hR x (verPBilin1c 3 B23 h23 (by decide) (by decide) y z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; dsimp only
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩; rcases Submodule.Quotient.mk_surjective _ z with ⟨l, rfl⟩
  rcases m.2.2 with ⟨m', hm'⟩; rcases l.2.2 with ⟨l', hl'⟩
  have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
  have hl1 : DL l' = l.1 := by simpa [pow_one] using hl'
  rw [verPBilinc1_mk, ver3Bilin22_mk BL hL _ l (by rw [h12, LinearMap.mem_ker.mp n.2.1, hm1]; simp) hl1, verPBilin1c_mk, ver3Bilin22_mk BR hR m _ hm1 (by rw [h23, LinearMap.mem_ker.mp n.2.1, hl1]; simp)]
  refine congrArg _ (Subtype.ext ?_); change BL (B12 m.1 n.1) l' - BL (B12 m' n.1) l.1 = BR m.1 (B23 n.1 l') - BR m' (B23 n.1 l.1); rw [hass, hass]

theorem ver3Bilin_assoc_222 [CharP K 3] {DM : Module.End K M} {DN : Module.End K N} {DL : Module.End K L} {DMN : Module.End K MN} {DNL : Module.End K NL} {DQ : Module.End K Q}
    {B12 : M →ₗ[K] N →ₗ[K] MN} {B23 : N →ₗ[K] L →ₗ[K] NL} {BL : MN →ₗ[K] L →ₗ[K] Q} {BR : M →ₗ[K] NL →ₗ[K] Q}
    (h12 : IsUnipBilin DM DN DMN B12) (h23 : IsUnipBilin DN DL DNL B23) (hL : IsUnipBilin DMN DL DQ BL) (hR : IsUnipBilin DM DNL DQ BR)
    (hass : ∀ m n l, BL (B12 m n) l = BR m (B23 n l)) (x : BottomLayer DM 2) (y : BottomLayer DN 2) (z : BottomLayer DL 2) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    verPBilin1c 3 BL hL (by decide) (by decide) (ver3Bilin22 B12 h12 x y) z = verPBilinc1 3 BR hR (by decide) (by decide) x (ver3Bilin22 B23 h23 y z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; dsimp only
  rcases Submodule.Quotient.mk_surjective _ x with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨n, rfl⟩; rcases Submodule.Quotient.mk_surjective _ z with ⟨l, rfl⟩
  rcases m.2.2 with ⟨m', hm'⟩; rcases n.2.2 with ⟨n', hn'⟩; rcases l.2.2 with ⟨l', hl'⟩
  have hm0 : DM m.1 = 0 := LinearMap.mem_ker.mp m.2.1; have hn0 : DN n.1 = 0 := LinearMap.mem_ker.mp n.2.1; have hl0 : DL l.1 = 0 := LinearMap.mem_ker.mp l.2.1
  have hm1 : DM m' = m.1 := by simpa [pow_one] using hm'
  have hn1 : DN n' = n.1 := by simpa [pow_one] using hn'
  have hl1 : DL l' = l.1 := by simpa [pow_one] using hl'
  rw [ver3Bilin22_mk B12 h12 m n hm1 hn1, verPBilin1c_mk, ver3Bilin22_mk B23 h23 n l hn1 hl1, verPBilinc1_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
  apply mkQ_eq_zero_of_mem_range_pow; refine ⟨BL (B12 m' n') l', ?_⟩
  have h3_sum : ∀ v : Q, v + v + v = 0 := fun v ↦ by
    have h := three_smul_eq_zero_char3 (K := K) v; rw [show ((3 : ℕ) : K) = 1 + 1 + 1 by push_cast; ring, add_smul, add_smul, one_smul] at h; exact h
  have hstep1 : DQ (BL (B12 m' n') l') = BL (B12 m.1 n') l' + BL (B12 m' n.1) l' + BL (B12 m.1 n.1) l' + BL (B12 m' n') l.1 + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1 + BL (B12 m.1 n.1) l.1 := by
    rw [hL, h12, hm1, hn1, hl1]; simp only [map_add, LinearMap.add_apply]; abel
  have hstep2 : (DQ ^ 2) (BL (B12 m' n') l') = (2 : K) • (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) := by
    have hL' : ∀ a b, DQ (BL a b) = BL (DMN a) b + BL a (DL b) + BL (DMN a) (DL b) := hL
    have h12' : ∀ a b, DMN (B12 a b) = B12 (DM a) b + B12 a (DN b) + B12 (DM a) (DN b) := h12
    rw [pow_two, Module.End.mul_apply, hstep1]; simp only [map_add]; simp_rw [hL', h12', hm0, hn0, hl0, hm1, hn1, hl1]
    simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero, map_add, LinearMap.add_apply]; rw [two_smul]
    calc _ = (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) + (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) +
            (BL (B12 m.1 n.1) l.1 + BL (B12 m.1 n.1) l.1 + BL (B12 m.1 n.1) l.1) + (BL (B12 m.1 n.1) l.1 + BL (B12 m.1 n.1) l.1 + BL (B12 m.1 n.1) l.1) := by abel
      _ = _ := by rw [h3_sum, add_zero, add_zero]
  rw [hstep2]; change (2 : K) • (BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) = BL (B12 m.1 n' - B12 m' n.1) l.1 - BR m.1 (B23 n.1 l' - B23 n' l.1)
  rw [map_sub, LinearMap.sub_apply, map_sub, ← hass, ← hass, show (2 : K) = -1 from eq_neg_of_add_eq_zero_left (by rw [show (2 : K) + 1 = ((3 : ℕ) : K) by push_cast; ring, CharP.cast_eq_zero K 3]), neg_one_smul]
  have hsub : -(BL (B12 m.1 n.1) l' + BL (B12 m.1 n') l.1 + BL (B12 m' n.1) l.1) - (BL (B12 m.1 n') l.1 - BL (B12 m' n.1) l.1 - (BL (B12 m.1 n.1) l' - BL (B12 m.1 n') l.1)) =
      -(BL (B12 m.1 n') l.1 + BL (B12 m.1 n') l.1 + BL (B12 m.1 n') l.1) := by abel
  exact sub_eq_zero.mp (by rw [hsub, h3_sum, neg_zero])

/-! ### 3. The `Ver_3` Super-Algebra Functor `Ver3Alg` -/

@[expose] structure Ver3Alg (K : Type*) [Field K] [CharP K 3] {R : Type*} [Ring R] [Algebra K R] (P : R →ₐ[K] R) where
  even : BottomLayer (P.toLinearMap - 1) 1
  odd : BottomLayer (P.toLinearMap - 1) 2

namespace Ver3Alg

variable [CharP K 3] {R S : Type*} [Ring R] [Algebra K R] [Ring S] [Algebra K S]

@[ext] theorem ext {P : R →ₐ[K] R} {x y : Ver3Alg K P} (h1 : x.even = y.even) (h2 : x.odd = y.odd) : x = y := by cases x; cases y; simp_all

instance (P : R →ₐ[K] R) : Zero (Ver3Alg K P) := ⟨⟨0, 0⟩⟩
instance (P : R →ₐ[K] R) : Add (Ver3Alg K P) := ⟨fun x y ↦ ⟨x.even + y.even, x.odd + y.odd⟩⟩
instance (P : R →ₐ[K] R) : Neg (Ver3Alg K P) := ⟨fun x ↦ ⟨-x.even, -x.odd⟩⟩
instance (P : R →ₐ[K] R) : Sub (Ver3Alg K P) := ⟨fun x y ↦ ⟨x.even - y.even, x.odd - y.odd⟩⟩
instance (P : R →ₐ[K] R) : SMul K (Ver3Alg K P) := ⟨fun r x ↦ ⟨r • x.even, r • x.odd⟩⟩

@[simp] theorem zero_even (P : R →ₐ[K] R) : (0 : Ver3Alg K P).even = 0 := rfl
@[simp] theorem zero_odd (P : R →ₐ[K] R) : (0 : Ver3Alg K P).odd = 0 := rfl
@[simp] theorem add_even {P : R →ₐ[K] R} (x y : Ver3Alg K P) : (x + y).even = x.even + y.even := rfl
@[simp] theorem add_odd {P : R →ₐ[K] R} (x y : Ver3Alg K P) : (x + y).odd = x.odd + y.odd := rfl
@[simp] theorem neg_even {P : R →ₐ[K] R} (x : Ver3Alg K P) : (-x).even = -x.even := rfl
@[simp] theorem neg_odd {P : R →ₐ[K] R} (x : Ver3Alg K P) : (-x).odd = -x.odd := rfl
@[simp] theorem sub_even {P : R →ₐ[K] R} (x y : Ver3Alg K P) : (x - y).even = x.even - y.even := rfl
@[simp] theorem sub_odd {P : R →ₐ[K] R} (x y : Ver3Alg K P) : (x - y).odd = x.odd - y.odd := rfl
@[simp] theorem smul_even {P : R →ₐ[K] R} (r : K) (x : Ver3Alg K P) : (r • x).even = r • x.even := rfl
@[simp] theorem smul_odd {P : R →ₐ[K] R} (r : K) (x : Ver3Alg K P) : (r • x).odd = r • x.odd := rfl

instance (P : R →ₐ[K] R) : AddCommGroup (Ver3Alg K P) where
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec; zsmul := zsmulRec

instance (P : R →ₐ[K] R) : Module K (Ver3Alg K P) where
  one_smul _ := ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)

def oneLayer (P : R →ₐ[K] R) : layerNum (P.toLinearMap - 1) 1 := ⟨1, mem_layerNum_one (by simp)⟩
@[simp] theorem oneLayer_val (P : R →ₐ[K] R) : (oneLayer P).1 = 1 := rfl
noncomputable instance (P : R →ₐ[K] R) : One (Ver3Alg K P) := ⟨⟨Submodule.Quotient.mk (oneLayer P), 0⟩⟩
noncomputable instance (P : R →ₐ[K] R) : Mul (Ver3Alg K P) :=
  ⟨fun x y ↦ let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ⟨verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P) x.even y.even + ver3Bilin22 (LinearMap.mul K R) (isUnipBilin_algMul P) x.odd y.odd,
     verPBilin1c 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide) x.even y.odd + verPBilinc1 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide) x.odd y.even⟩⟩

@[simp] theorem one_even (P : R →ₐ[K] R) : (1 : Ver3Alg K P).even = Submodule.Quotient.mk (oneLayer P) := rfl
@[simp] theorem one_odd (P : R →ₐ[K] R) : (1 : Ver3Alg K P).odd = 0 := rfl
@[simp] theorem mul_even {P : R →ₐ[K] R} (x y : Ver3Alg K P) :
    (x * y).even = verPBilin11 (LinearMap.mul K R) (isUnipBilin_algMul P) x.even y.even + ver3Bilin22 (LinearMap.mul K R) (isUnipBilin_algMul P) x.odd y.odd := rfl
@[simp] theorem mul_odd {P : R →ₐ[K] R} (x y : Ver3Alg K P) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (x * y).odd = verPBilin1c 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide) x.even y.odd + verPBilinc1 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide) x.odd y.even := rfl

noncomputable instance (P : R →ₐ[K] R) : Ring (Ver3Alg K P) where
  left_distrib _ _ _ := by have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact ext (by simp only [mul_even, add_even, add_odd, map_add]; abel) (by simp only [mul_odd, add_even, add_odd, map_add]; abel)
  right_distrib _ _ _ := by have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact ext (by simp only [mul_even, add_even, add_odd, map_add, LinearMap.add_apply]; abel) (by simp only [mul_odd, add_even, add_odd, map_add, LinearMap.add_apply]; abel)
  zero_mul _ := by have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact ext (by simp) (by simp)
  mul_zero _ := by have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact ext (by simp) (by simp)
  one_mul x := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; refine ext ?_ ?_
    · simp only [mul_even, one_even, one_odd, map_zero, LinearMap.zero_apply, add_zero]; rcases Submodule.Quotient.mk_surjective _ x.even with ⟨m, hm⟩; rw [← hm, verPBilin11_mk]; exact congrArg _ (Subtype.ext (one_mul m.1))
    · simp only [mul_odd, one_even, one_odd, map_zero, LinearMap.zero_apply, add_zero]; rcases Submodule.Quotient.mk_surjective _ x.odd with ⟨m, hm⟩; rw [← hm, verPBilin1c_mk]; exact congrArg _ (Subtype.ext (one_mul m.1))
  mul_one x := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; refine ext ?_ ?_
    · simp only [mul_even, one_even, one_odd, map_zero, add_zero]; rcases Submodule.Quotient.mk_surjective _ x.even with ⟨m, hm⟩; rw [← hm, verPBilin11_mk]; exact congrArg _ (Subtype.ext (mul_one m.1))
    · simp only [mul_odd, one_even, one_odd, map_zero, zero_add]; rcases Submodule.Quotient.mk_surjective _ x.odd with ⟨m, hm⟩; rw [← hm, verPBilinc1_mk]; exact congrArg _ (Subtype.ext (mul_one m.1))
  mul_assoc x y z := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have hB := isUnipBilin_algMul P
    have hass : ∀ a b c : R, LinearMap.mul K R (LinearMap.mul K R a b) c = LinearMap.mul K R a (LinearMap.mul K R b c) := fun a b c ↦ mul_assoc a b c
    refine ext ?_ ?_
    · simp only [mul_even, mul_odd, map_add, LinearMap.add_apply]
      rw [verPBilin_assoc_111 hB hB hB hB hass, ver3Bilin_assoc_221 hB hB hB hB hass, ver3Bilin_assoc_122 hB hB hB hB hass, ver3Bilin_assoc_212 hB hB hB hB hass]; abel
    · simp only [mul_even, mul_odd, map_add, LinearMap.add_apply]
      rw [verPBilin_assoc_11c 3 (by decide) (by decide) hB hB hB hB hass, ver3Bilin_assoc_222 hB hB hB hB hass, verPBilin_assoc_1c1 3 (by decide) (by decide) hB hB hB hB hass, verPBilin_assoc_c11 3 (by decide) (by decide) hB hB hB hB hass]; abel

noncomputable instance (P : R →ₐ[K] R) : Algebra K (Ver3Alg K P) :=
  Algebra.ofModule (fun _ _ _ ↦ by have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact ext (by simp [smul_add]) (by simp [smul_add]))
    (fun _ _ _ ↦ by have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact ext (by simp [smul_add]) (by simp [smul_add]))

noncomputable def map {PR : R →ₐ[K] R} {PS : S →ₐ[K] S} (φ : R →ₐ[K] S) (hφ : ∀ x, φ (PR x) = PS (φ x)) : Ver3Alg K PR →ₐ[K] Ver3Alg K PS :=
  have hD : ∀ x, φ.toLinearMap ((PR.toLinearMap - 1) x) = (PS.toLinearMap - 1) (φ.toLinearMap x) := fun x ↦ by simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, Module.End.one_apply, map_sub, hφ]
  { toFun := fun z ↦ ⟨bottomLayerHom (PR.toLinearMap - 1) (PS.toLinearMap - 1) φ.toLinearMap hD 1 z.even, bottomLayerHom (PR.toLinearMap - 1) (PS.toLinearMap - 1) φ.toLinearMap hD 2 z.odd⟩
    map_one' := ext (by simp only [one_even, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (map_one φ))) (by simp)
    map_mul' := fun x y ↦ by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; refine ext ?_ ?_
      · simp only [mul_even, map_add]; rw [verPBilin11_comp (isUnipBilin_algMul PR) (isUnipBilin_algMul PS) φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b), ver3Bilin22_comp (isUnipBilin_algMul PR) (isUnipBilin_algMul PS) φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b)]
      · simp only [mul_odd, map_add]; rw [verPBilin1c_comp 3 (isUnipBilin_algMul PR) (isUnipBilin_algMul PS) (by decide) (by decide) φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b), verPBilinc1_comp 3 (isUnipBilin_algMul PR) (isUnipBilin_algMul PS) (by decide) (by decide) φ.toLinearMap hD φ.toLinearMap hD φ.toLinearMap hD (fun a b ↦ map_mul φ a b)]
    map_zero' := ext (map_zero _) (map_zero _)
    map_add' := fun _ _ ↦ ext (map_add _ _ _) (map_add _ _ _)
    commutes' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; refine ext ?_ (by simp)
      simp only [smul_even, one_even, map_smul, bottomLayerHom_mkQ]; congr 1; exact congrArg _ (Subtype.ext (map_one φ)) }

@[simp] theorem map_even {PR : R →ₐ[K] R} {PS : S →ₐ[K] S} (φ : R →ₐ[K] S) (hφ : ∀ x, φ (PR x) = PS (φ x)) (z : Ver3Alg K PR) :
    (Ver3Alg.map φ hφ z).even = bottomLayerHom (PR.toLinearMap - 1) (PS.toLinearMap - 1) φ.toLinearMap
      (fun x ↦ by simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, Module.End.one_apply, map_sub, hφ]) 1 z.even := rfl
@[simp] theorem map_odd {PR : R →ₐ[K] R} {PS : S →ₐ[K] S} (φ : R →ₐ[K] S) (hφ : ∀ x, φ (PR x) = PS (φ x)) (z : Ver3Alg K PR) :
    (Ver3Alg.map φ hφ z).odd = bottomLayerHom (PR.toLinearMap - 1) (PS.toLinearMap - 1) φ.toLinearMap
      (fun x ↦ by simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, Module.End.one_apply, map_sub, hφ]) 2 z.odd := rfl

theorem odd_sq_zero {C : Type*} [CommRing C] [Algebra K C] (P : C →ₐ[K] C) (z : BottomLayer (P.toLinearMap - 1) 2) : (⟨0, z⟩ : Ver3Alg K P) * ⟨0, z⟩ = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; refine ext ?_ (by simp); simp only [mul_even, map_zero, zero_add, zero_even]
  rcases Submodule.Quotient.mk_surjective _ z with ⟨m, rfl⟩; rcases m.2.2 with ⟨m', hm'⟩
  have hm1 : (P.toLinearMap - 1) m' = m.1 := by simpa [pow_one] using hm'
  rw [ver3Bilin22_mk (LinearMap.mul K C) (isUnipBilin_algMul P) m m hm1 hm1]
  exact (show (⟨LinearMap.mul K C m.1 m' - LinearMap.mul K C m' m.1, _⟩ : layerNum (P.toLinearMap - 1) 1) = 0 from Subtype.ext (by change m.1 * m' - m' * m.1 = 0; rw [mul_comm, sub_self])) ▸ Submodule.Quotient.mk_zero _

theorem odd_comm {P : R →ₐ[K] R} (x y : layerNum (P.toLinearMap - 1) 2) {x' y' : R} (hx' : (P.toLinearMap - 1) x' = x.1) (hy' : (P.toLinearMap - 1) y' = y.1)
    (h1 : x.1 * y' = -(y' * x.1)) (h2 : x' * y.1 = -(y.1 * x')) :
    (⟨0, Submodule.Quotient.mk x⟩ : Ver3Alg K P) * ⟨0, Submodule.Quotient.mk y⟩ = ⟨0, Submodule.Quotient.mk y⟩ * ⟨0, Submodule.Quotient.mk x⟩ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; refine ext ?_ (by simp); simp only [mul_even, map_zero, zero_add]
  rw [ver3Bilin22_mk (LinearMap.mul K R) (isUnipBilin_algMul P) x y hx' hy', ver3Bilin22_mk (LinearMap.mul K R) (isUnipBilin_algMul P) y x hy' hx']
  refine congrArg _ (Subtype.ext ?_); change x.1 * y' - x' * y.1 = y.1 * x' - y' * x.1; rw [h1, h2]; abel

end Ver3Alg

theorem ver3Alg_odd_mul_odd_mem {R : Type*} [Ring R] [Algebra K R] {P : R →ₐ[K] R} {x y x' y' : R}
    (hx0 : (P.toLinearMap - 1) x = 0) (hx' : (P.toLinearMap - 1) x' = x) (hy0 : (P.toLinearMap - 1) y = 0) (hy' : (P.toLinearMap - 1) y' = y) :
    x * y' - x' * y ∈ layerNum (P.toLinearMap - 1) 1 :=
  mem_layerNum_one (ver3Bilin22_elem_ker (isUnipBilin_algMul P) hx0 hx' hy0 hy')

theorem ver3Alg_odd_mul_odd [CharP K 3] {R : Type*} [Ring R] [Algebra K R] {P : R →ₐ[K] R} (x y : layerNum (P.toLinearMap - 1) 2) {x' y' : R}
    (hx' : (P.toLinearMap - 1) x' = x.1) (hy' : (P.toLinearMap - 1) y' = y.1) :
    ((⟨0, Submodule.Quotient.mk x⟩ : Ver3Alg K P) * ⟨0, Submodule.Quotient.mk y⟩) =
      ⟨Submodule.Quotient.mk ⟨x.1 * y' - x' * y.1, ver3Alg_odd_mul_odd_mem (LinearMap.mem_ker.mp x.2.1) hx' (LinearMap.mem_ker.mp y.2.1) hy'⟩, 0⟩ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; refine Ver3Alg.ext ?_ (by simp)
  simp only [Ver3Alg.mul_even, map_zero, zero_add]; exact ver3Bilin22_mk (LinearMap.mul K R) (isUnipBilin_algMul P) x y hx' hy'

theorem ver3Alg_even_mul_odd_eq_zero [CharP K 3] {R : Type*} [Ring R] [Algebra K R] {P : R →ₐ[K] R} (x : layerNum (P.toLinearMap - 1) 1) (y : layerNum (P.toLinearMap - 1) 2) (h0 : x.1 * y.1 = 0) :
    ((⟨Submodule.Quotient.mk x, 0⟩ : Ver3Alg K P) * ⟨0, Submodule.Quotient.mk y⟩) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; let DP : Module.End K R := P.toLinearMap - 1; refine Ver3Alg.ext (by simp) ?_
  simp only [Ver3Alg.mul_odd, map_zero, add_zero, Ver3Alg.zero_odd]
  rw [verPBilin1c_mk 3 (LinearMap.mul K R) (isUnipBilin_algMul P) (by decide) (by decide), Submodule.Quotient.mk_eq_zero]
  exact ⟨LinearMap.mem_ker.mpr (by change DP (x.1 * y.1) = 0; rw [h0, map_zero]), ⟨0, by change (DP ^ 2) 0 = x.1 * y.1; rw [map_zero, h0]⟩⟩

/-! ### 4. Monoidal Equivalence `Ver_3 ≃ sVec_K` -/

noncomputable def ver3TensorMap₁ (DM : Module.End K M) (DN : Module.End K N) :
    ((BottomLayer DM 1 ⊗[K] BottomLayer DN 1) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) →ₗ[K] BottomLayer (tensorDiff DM DN) 1 :=
  (TensorProduct.lift (verPBilin11 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN))).comp (LinearMap.fst K _ _) +
    (TensorProduct.lift (ver3Bilin22 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN))).comp (LinearMap.snd K _ _)

noncomputable def ver3TensorMap₂ [CharP K 3] (DM : Module.End K M) (DN : Module.End K N) :
    ((BottomLayer DM 1 ⊗[K] BottomLayer DN 2) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) →ₗ[K] BottomLayer (tensorDiff DM DN) 2 :=
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  (TensorProduct.lift (verPBilin1c 3 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN) (by decide) (by decide))).comp (LinearMap.fst K _ _) +
    (TensorProduct.lift (verPBilinc1 3 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN) (by decide) (by decide))).comp (LinearMap.snd K _ _)

@[simp] theorem ver3TensorMap₁_apply (DM : Module.End K M) (DN : Module.End K N) (z : (BottomLayer DM 1 ⊗[K] BottomLayer DN 1) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) :
    ver3TensorMap₁ DM DN z = TensorProduct.lift (verPBilin11 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN)) z.1 + TensorProduct.lift (ver3Bilin22 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN)) z.2 := rfl

@[simp] theorem ver3TensorMap₂_apply [CharP K 3] (DM : Module.End K M) (DN : Module.End K N) (z : (BottomLayer DM 1 ⊗[K] BottomLayer DN 2) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ver3TensorMap₂ DM DN z = TensorProduct.lift (verPBilin1c 3 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN) (by decide) (by decide)) z.1 + TensorProduct.lift (verPBilinc1 3 (TensorProduct.mk K M N) (isUnipBilin_tensorMk DM DN) (by decide) (by decide)) z.2 := rfl

theorem ver3TensorMap₁_comp {M' N' : Type*} [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    {DM : Module.End K M} {DN : Module.End K N} {DM' : Module.End K M'} {DN' : Module.End K N'}
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x)) (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (z : (BottomLayer DM 1 ⊗[K] BottomLayer DN 1) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) :
    bottomLayerHom (tensorDiff DM DN) (tensorDiff DM' DN') (TensorProduct.map f g)
        (fun w ↦ LinearMap.congr_fun (TensorProduct.ext' (f := (TensorProduct.map f g).comp (tensorDiff DM DN)) (g := (tensorDiff DM' DN').comp (TensorProduct.map f g)) fun _ _ ↦ by simp [tensorDiff, hf, hg]) w) 1 (ver3TensorMap₁ DM DN z) =
      ver3TensorMap₁ DM' DN' (TensorProduct.map (bottomLayerHom DM DM' f hf 1) (bottomLayerHom DN DN' g hg 1) z.1, TensorProduct.map (bottomLayerHom DM DM' f hf 2) (bottomLayerHom DN DN' g hg 2) z.2) := by
  have hfg : ∀ w, TensorProduct.map f g (tensorDiff DM DN w) = tensorDiff DM' DN' (TensorProduct.map f g w) :=
    tensor_map_eq ((TensorProduct.map f g).comp (tensorDiff DM DN)) ((tensorDiff DM' DN').comp (TensorProduct.map f g)) fun _ _ ↦ by simp [tensorDiff, hf, hg]
  rcases z with ⟨z1, z2⟩; simp only [ver3TensorMap₁_apply, map_add]; congr 1
  · exact tensor_map_eq ((bottomLayerHom _ _ _ hfg 1).comp (TensorProduct.lift _)) ((TensorProduct.lift _).comp (TensorProduct.map _ _)) (fun a b ↦ by simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul]; exact verPBilin11_comp (isUnipBilin_tensorMk DM DN) (isUnipBilin_tensorMk DM' DN') f hf g hg (TensorProduct.map f g) hfg (fun _ _ ↦ rfl) a b) z1
  · exact tensor_map_eq ((bottomLayerHom _ _ _ hfg 1).comp (TensorProduct.lift _)) ((TensorProduct.lift _).comp (TensorProduct.map _ _)) (fun a b ↦ by simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul]; exact ver3Bilin22_comp (isUnipBilin_tensorMk DM DN) (isUnipBilin_tensorMk DM' DN') f hf g hg (TensorProduct.map f g) hfg (fun _ _ ↦ rfl) a b) z2

theorem ver3TensorMap₂_comp [CharP K 3] {M' N' : Type*} [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
    {DM : Module.End K M} {DN : Module.End K N} {DM' : Module.End K M'} {DN' : Module.End K N'}
    (f : M →ₗ[K] M') (hf : ∀ x, f (DM x) = DM' (f x)) (g : N →ₗ[K] N') (hg : ∀ y, g (DN y) = DN' (g y))
    (z : (BottomLayer DM 1 ⊗[K] BottomLayer DN 2) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) :
    bottomLayerHom (tensorDiff DM DN) (tensorDiff DM' DN') (TensorProduct.map f g)
        (fun w ↦ LinearMap.congr_fun (TensorProduct.ext' (f := (TensorProduct.map f g).comp (tensorDiff DM DN)) (g := (tensorDiff DM' DN').comp (TensorProduct.map f g)) fun _ _ ↦ by simp [tensorDiff, hf, hg]) w) 2 (ver3TensorMap₂ DM DN z) =
      ver3TensorMap₂ DM' DN' (TensorProduct.map (bottomLayerHom DM DM' f hf 1) (bottomLayerHom DN DN' g hg 2) z.1, TensorProduct.map (bottomLayerHom DM DM' f hf 2) (bottomLayerHom DN DN' g hg 1) z.2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfg : ∀ w, TensorProduct.map f g (tensorDiff DM DN w) = tensorDiff DM' DN' (TensorProduct.map f g w) :=
    tensor_map_eq ((TensorProduct.map f g).comp (tensorDiff DM DN)) ((tensorDiff DM' DN').comp (TensorProduct.map f g)) fun _ _ ↦ by simp [tensorDiff, hf, hg]
  rcases z with ⟨z1, z2⟩; simp only [ver3TensorMap₂_apply, map_add]; congr 1
  · exact tensor_map_eq ((bottomLayerHom _ _ _ hfg 2).comp (TensorProduct.lift _)) ((TensorProduct.lift _).comp (TensorProduct.map _ _)) (fun a b ↦ by simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul]; exact verPBilin1c_comp 3 (isUnipBilin_tensorMk DM DN) (isUnipBilin_tensorMk DM' DN') (by decide) (by decide) f hf g hg (TensorProduct.map f g) hfg (fun _ _ ↦ rfl) a b) z1
  · exact tensor_map_eq ((bottomLayerHom _ _ _ hfg 2).comp (TensorProduct.lift _)) ((TensorProduct.lift _).comp (TensorProduct.map _ _)) (fun a b ↦ by simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul]; exact verPBilinc1_comp 3 (isUnipBilin_tensorMk DM DN) (isUnipBilin_tensorMk DM' DN') (by decide) (by decide) f hf g hg (TensorProduct.map f g) hfg (fun _ _ ↦ rfl) a b) z2

theorem ver3TensorMap_bijective [CharP K 3] [FiniteDimensional K M] [FiniteDimensional K N] {DM : Module.End K M} {DN : Module.End K N} (hM : DM ^ 3 = 0) (hN : DN ^ 3 = 0) :
    Function.Bijective (ver3TensorMap₁ DM DN) ∧ Function.Bijective (ver3TensorMap₂ DM DN) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsingle : ∀ a b, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → Function.Bijective (ver3TensorMap₁ (shift K a) (shift K b)) ∧ Function.Bijective (ver3TensorMap₂ (shift K a) (shift K b)) := fun a b ha1 ha3 hb1 hb3 ↦ by
    have hfin₁ : finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 1) × (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 2)) =
        (if 1 = a then 1 else 0) * (if 1 = b then 1 else 0) + (if 2 = a then 1 else 0) * (if 2 = b then 1 else 0) := by
      rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_bottomLayer_shift_block a 1 ha1 le_rfl, finrank_bottomLayer_shift_block b 1 hb1 le_rfl, finrank_bottomLayer_shift_block a 2 ha1 (by decide), finrank_bottomLayer_shift_block b 2 hb1 (by decide)]
    have hfin₂ : finrank K ((BottomLayer (shift K a) 1 ⊗[K] BottomLayer (shift K b) 2) × (BottomLayer (shift K a) 2 ⊗[K] BottomLayer (shift K b) 1)) =
        (if 1 = a then 1 else 0) * (if 2 = b then 1 else 0) + (if 2 = a then 1 else 0) * (if 1 = b then 1 else 0) := by
      rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_bottomLayer_shift_block a 1 ha1 le_rfl, finrank_bottomLayer_shift_block b 2 hb1 (by decide), finrank_bottomLayer_shift_block a 2 ha1 (by decide), finrank_bottomLayer_shift_block b 1 hb1 le_rfl]
    have hfin_tgt : ∀ c, 1 ≤ c → c ≤ 2 → finrank K (BottomLayer (tensorDiff (shift K a) (shift K b)) c) =
        if (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) then 1 else 0 := fun c hc1 hc2 ↦ by
      rw [show tensorDiff (shift K a) (shift K b) = TensorProduct.map (jordanBlock K a) (jordanBlock K b) - 1 from TensorProduct.ext' fun _ _ ↦ by simp [tensorDiff, jordanBlock], finrank_bottomLayer_eq_blockCount _ hc1]
      by_cases hb : b = 3; · subst hb; rw [inIp_tensor_jordanBlock_prime 3 (isUnipotent_jordanBlock K a) c (by omega)]; simp
      by_cases ha : a = 3; · subst ha; rw [blockCount_tensor_comm, inIp_tensor_jordanBlock_prime 3 (isUnipotent_jordanBlock K b) c (by omega)]; simp
      rw [verP_clebsch_gordan 3 ha1 (by omega) hb1 (by omega) hc1 (by omega)]; interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
    have hs1_0 : shift K 1 = 0 := LinearMap.ext fun _ ↦ funext fun i ↦ by rw [shift_apply_val, dif_neg (by omega)]; rfl
    let e0 : Fin 2 → K := Pi.single 0 1; let e1 : Fin 2 → K := Pi.single 1 1
    have hs20 : shift K 2 e0 = 0 := funext fun i ↦ by rw [shift_apply_val]; split_ifs with h <;> [exact Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ K) (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega) 1; rfl]
    have hs21 : shift K 2 e1 = e0 := funext fun i ↦ by
      rw [shift_apply_val]; by_cases h : i.1 + 1 < 2
      · rw [dif_pos h, show (⟨i.1 + 1, h⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega), show i = 0 from Fin.ext (by dsimp; omega), Pi.single_eq_same, Pi.single_eq_same]
      · rw [dif_neg h, Pi.single_eq_of_ne (fun heq ↦ by subst heq; omega)]
    let u1 : layerNum (shift K 1) 1 := ⟨Pi.single 0 1, mem_layerNum_one (by rw [hs1_0]; rfl)⟩
    let u2 : layerNum (shift K 2) 2 := ⟨e0, mem_layerNum_of_pow (c := 2) hs20 (by simpa using hs21)⟩
    refine ⟨bijective_of_finrank_le_one (ver3TensorMap₁ (shift K a) (shift K b)) (by rw [hfin₁, hfin_tgt 1 le_rfl (by decide)]; interval_cases a <;> interval_cases b <;> decide) (fun h1 ↦ ?_) (by rw [hfin₁]; interval_cases a <;> interval_cases b <;> decide),
      bijective_of_finrank_le_one (ver3TensorMap₂ (shift K a) (shift K b)) (by rw [hfin₂, hfin_tgt 2 (by decide) le_rfl]; interval_cases a <;> interval_cases b <;> decide) (fun h1 ↦ ?_) (by rw [hfin₂]; interval_cases a <;> interval_cases b <;> decide)⟩
    · have hab : (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by rw [hfin₁] at h1; interval_cases a <;> interval_cases b <;> simp at h1 <;> decide
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨(Submodule.Quotient.mk u1 ⊗ₜ[K] Submodule.Quotient.mk u1, 0), fun h0 ↦ ?_⟩
        simp only [ver3TensorMap₁_apply, map_zero, add_zero, TensorProduct.lift.tmul, verPBilin11_mk, Submodule.Quotient.mk_eq_zero] at h0
        rcases h0.2 with ⟨z, hz⟩
        have htd0 : tensorDiff (shift K 1) (shift K 1) = 0 := TensorProduct.ext' fun _ _ ↦ by simp [tensorDiff, hs1_0]
        rw [pow_one, htd0, LinearMap.zero_apply] at hz
        let ev : ((Fin 1 → K) ⊗[K] (Fin 1 → K)) →ₗ[K] K := TensorProduct.lift (LinearMap.mk₂ K (fun u v ↦ u 0 * v 0) (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
        have hz' := congrArg ev hz; simp [ev, u1] at hz'
      · refine ⟨(0, Submodule.Quotient.mk u2 ⊗ₜ[K] Submodule.Quotient.mk u2), fun h0 ↦ ?_⟩
        simp only [ver3TensorMap₁_apply, map_zero, zero_add, TensorProduct.lift.tmul] at h0
        rw [ver3Bilin22_mk (TensorProduct.mk K _ _) (isUnipBilin_tensorMk _ _) u2 u2 hs21 hs21, Submodule.Quotient.mk_eq_zero] at h0
        rcases (by simpa [pow_one] using h0.2 : (e0 ⊗ₜ[K] e1 - e1 ⊗ₜ[K] e0) ∈ LinearMap.range (tensorDiff (shift K 2) (shift K 2))) with ⟨z, hz⟩
        let ev : ((Fin 2 → K) ⊗[K] (Fin 2 → K)) →ₗ[K] K := TensorProduct.lift (LinearMap.mk₂ K (fun u v ↦ u 0 * v 1 - u 1 * v 0) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring))
        have hs2 : ∀ w : Fin 2 → K, shift K 2 w 0 = w 1 ∧ shift K 2 w 1 = 0 := fun w ↦ ⟨by change (if h : 0 + 1 < 2 then w ⟨0 + 1, h⟩ else 0) = w 1; rw [dif_pos (by decide)]; rfl, by change (if h : 1 + 1 < 2 then w ⟨1 + 1, h⟩ else 0) = 0; rw [dif_neg (by decide)]⟩
        have hev_z : ev (tensorDiff (shift K 2) (shift K 2) z) = 0 := tensor_map_eq (ev.comp (tensorDiff (shift K 2) (shift K 2))) 0 (fun u v ↦ by simp only [LinearMap.comp_apply, LinearMap.zero_apply, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, TensorProduct.map_tmul, LinearMap.add_apply, Pi.add_apply, ev, TensorProduct.lift.tmul, LinearMap.mk₂_apply, (hs2 u).1, (hs2 u).2, (hs2 v).1, (hs2 v).2]; ring) z
        have hev_w : ev (e0 ⊗ₜ[K] e1 - e1 ⊗ₜ[K] e0) = 2 := by simp only [map_sub, ev, TensorProduct.lift.tmul, LinearMap.mk₂_apply, e0, e1, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
        have h2_ne : (2 : K) ≠ 0 := fun h2 ↦ by have : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by simpa using h2); omega
        exact h2_ne (hev_w.symm.trans (hz ▸ hev_z))
    · have hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by rw [hfin₂] at h1; interval_cases a <;> interval_cases b <;> simp at h1 <;> decide
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨(Submodule.Quotient.mk u1 ⊗ₜ[K] Submodule.Quotient.mk u2, 0), fun h0 ↦ ?_⟩
        simp only [ver3TensorMap₂_apply, map_zero, add_zero, TensorProduct.lift.tmul, verPBilin1c_mk, Submodule.Quotient.mk_eq_zero] at h0
        rcases h0.2 with ⟨z, hz⟩
        have hsq : tensorDiff (shift K 1) (shift K 2) ^ 2 = 0 := TensorProduct.ext' fun u v ↦ by
          have hst : ∀ w, tensorDiff (shift K 1) (shift K 2) (u ⊗ₜ[K] w) = u ⊗ₜ[K] shift K 2 w := fun w ↦ by simp [tensorDiff, hs1_0, TensorProduct.tmul_add]
          rw [pow_two, Module.End.mul_apply, hst, hst, ← Module.End.mul_apply, ← pow_two, shift_pow_self, LinearMap.zero_apply, TensorProduct.tmul_zero, LinearMap.zero_apply]
        rw [hsq, LinearMap.zero_apply] at hz
        let ev : ((Fin 1 → K) ⊗[K] (Fin 2 → K)) →ₗ[K] K := TensorProduct.lift (LinearMap.mk₂ K (fun u v ↦ u 0 * v 0) (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
        have hz' := congrArg ev hz; simp [ev, u1, u2, e0] at hz'
      · refine ⟨(0, Submodule.Quotient.mk u2 ⊗ₜ[K] Submodule.Quotient.mk u1), fun h0 ↦ ?_⟩
        simp only [ver3TensorMap₂_apply, map_zero, zero_add, TensorProduct.lift.tmul, verPBilinc1_mk, Submodule.Quotient.mk_eq_zero] at h0
        rcases h0.2 with ⟨z, hz⟩
        have hsq : tensorDiff (shift K 2) (shift K 1) ^ 2 = 0 := TensorProduct.ext' fun u v ↦ by
          have hst : ∀ w, tensorDiff (shift K 2) (shift K 1) (w ⊗ₜ[K] v) = shift K 2 w ⊗ₜ[K] v := fun w ↦ by simp [tensorDiff, hs1_0, TensorProduct.add_tmul]
          rw [pow_two, Module.End.mul_apply, hst, hst, ← Module.End.mul_apply, ← pow_two, shift_pow_self, LinearMap.zero_apply, TensorProduct.zero_tmul, LinearMap.zero_apply]
        rw [hsq, LinearMap.zero_apply] at hz
        let ev : ((Fin 2 → K) ⊗[K] (Fin 1 → K)) →ₗ[K] K := TensorProduct.lift (LinearMap.mk₂ K (fun u v ↦ u 0 * v 0) (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
        have hz' := congrArg ev hz; simp [ev, u1, u2, e0] at hz'
  have hequiv : ∀ {A A' B B' : Type _} [AddCommGroup A] [Module K A] [AddCommGroup A'] [Module K A'] [AddCommGroup B] [Module K B] [AddCommGroup B'] [Module K B']
      {DA : Module.End K A} {DA' : Module.End K A'} {DB : Module.End K B} {DB' : Module.End K B'} (eA : A ≃ₗ[K] A') (heA : ∀ x, eA (DA x) = DA' (eA x))
      (eB : B ≃ₗ[K] B') (heB : ∀ y, eB (DB y) = DB' (eB y)), Function.Bijective (ver3TensorMap₁ DA' DB') → Function.Bijective (ver3TensorMap₂ DA' DB') →
      Function.Bijective (ver3TensorMap₁ DA DB) ∧ Function.Bijective (ver3TensorMap₂ DA DB) := fun {A A' B B'} _ _ _ _ _ _ _ _ {DA DA' DB DB'} eA heA eB heB h1 h2 ↦ by
    let eTen := TensorProduct.congr eA eB
    have heTen : ∀ w, eTen (tensorDiff DA DB w) = tensorDiff DA' DB' (eTen w) := tensor_map_eq (eTen.toLinearMap.comp _) (_.comp eTen.toLinearMap) fun _ _ ↦ by simp [eTen, tensorDiff, heA, heB]
    have heTen_eq : eTen.toLinearMap = TensorProduct.map eA.toLinearMap eB.toLinearMap := TensorProduct.ext' fun _ _ ↦ by simp [eTen]
    let eSrc₁ := LinearEquiv.prodCongr (TensorProduct.congr (blEquiv eA heA 1) (blEquiv eB heB 1)) (TensorProduct.congr (blEquiv eA heA 2) (blEquiv eB heB 2))
    let eSrc₂ := LinearEquiv.prodCongr (TensorProduct.congr (blEquiv eA heA 1) (blEquiv eB heB 2)) (TensorProduct.congr (blEquiv eA heA 2) (blEquiv eB heB 1))
    refine ⟨(Function.Bijective.of_comp_iff' (blEquiv eTen heTen 1).bijective _).mp ?_, (Function.Bijective.of_comp_iff' (blEquiv eTen heTen 2).bijective _).mp ?_⟩
    · rw [show (blEquiv eTen heTen 1 : _ → _) ∘ ver3TensorMap₁ DA DB = ver3TensorMap₁ DA' DB' ∘ eSrc₁ from funext fun z ↦ by
        have h := ver3TensorMap₁_comp eA.toLinearMap heA eB.toLinearMap heB z
        have he1 : (blEquiv eTen heTen 1) (ver3TensorMap₁ DA DB z) = bottomLayerHom _ _ (TensorProduct.map eA.toLinearMap eB.toLinearMap) _ 1 (ver3TensorMap₁ DA DB z) :=
          LinearMap.congr_fun (bottomLayerHom_congr heTen_eq heTen _ 1) _
        rw [he1, h]; congr 1; exact Prod.ext (tensor_map_eq _ _ (fun _ _ ↦ by simp [eSrc₁, blEquiv]) z.1) (tensor_map_eq _ _ (fun _ _ ↦ by simp [eSrc₁, blEquiv]) z.2)]
      exact h1.comp eSrc₁.bijective
    · rw [show (blEquiv eTen heTen 2 : _ → _) ∘ ver3TensorMap₂ DA DB = ver3TensorMap₂ DA' DB' ∘ eSrc₂ from funext fun z ↦ by
        have h := ver3TensorMap₂_comp eA.toLinearMap heA eB.toLinearMap heB z
        have he2 : (blEquiv eTen heTen 2) (ver3TensorMap₂ DA DB z) = bottomLayerHom _ _ (TensorProduct.map eA.toLinearMap eB.toLinearMap) _ 2 (ver3TensorMap₂ DA DB z) :=
          LinearMap.congr_fun (bottomLayerHom_congr heTen_eq heTen _ 2) _
        rw [he2, h]; congr 1; exact Prod.ext (tensor_map_eq _ _ (fun _ _ ↦ by simp [eSrc₂, blEquiv]) z.1) (tensor_map_eq _ _ (fun _ _ ↦ by simp [eSrc₂, blEquiv]) z.2)]
      exact h2.comp eSrc₂.bijective
  have hswap : ∀ {A B : Type _} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] (DA : Module.End K A) (DB : Module.End K B),
      Function.Bijective (ver3TensorMap₁ DB DA) → Function.Bijective (ver3TensorMap₂ DB DA) → Function.Bijective (ver3TensorMap₁ DA DB) ∧ Function.Bijective (ver3TensorMap₂ DA DB) := fun {A B} _ _ _ _ DA DB h1 h2 ↦ by
    let eTen := TensorProduct.comm K A B
    have heTen : ∀ w, eTen (tensorDiff DA DB w) = tensorDiff DB DA (eTen w) := tensor_map_eq (eTen.toLinearMap.comp _) (_.comp eTen.toLinearMap) fun _ _ ↦ by simp [eTen, tensorDiff]
    let eSrc₁ : ((BottomLayer DA 1 ⊗[K] BottomLayer DB 1) × (BottomLayer DA 2 ⊗[K] BottomLayer DB 2)) ≃ₗ[K] ((BottomLayer DB 1 ⊗[K] BottomLayer DA 1) × (BottomLayer DB 2 ⊗[K] BottomLayer DA 2)) :=
      { toFun := fun z ↦ (TensorProduct.comm K _ _ z.1, -(TensorProduct.comm K _ _ z.2))
        invFun := fun z ↦ ((TensorProduct.comm K _ _).symm z.1, -((TensorProduct.comm K _ _).symm z.2))
        map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (by simp [neg_add])
        map_smul' := fun _ _ ↦ Prod.ext (map_smul _ _ _) (by simp)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp) }
    let eSrc₂ := (LinearEquiv.prodComm K (BottomLayer DA 1 ⊗[K] BottomLayer DB 2) (BottomLayer DA 2 ⊗[K] BottomLayer DB 1)).trans (LinearEquiv.prodCongr (TensorProduct.comm K _ _) (TensorProduct.comm K _ _))
    refine ⟨(Function.Bijective.of_comp_iff' (blEquiv eTen heTen 1).bijective _).mp ?_, (Function.Bijective.of_comp_iff' (blEquiv eTen heTen 2).bijective _).mp ?_⟩
    · rw [show (blEquiv eTen heTen 1 : _ → _) ∘ ver3TensorMap₁ DA DB = ver3TensorMap₁ DB DA ∘ eSrc₁ from funext fun ⟨z1, z2⟩ ↦ by
        simp only [Function.comp_apply, ver3TensorMap₁_apply, blEquiv, LinearEquiv.ofLinearMap_apply, map_add, eSrc₁, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_neg]; congr 1
        · exact tensor_map_eq ((bottomLayerHom _ _ eTen.toLinearMap heTen 1).comp (TensorProduct.lift _)) ((TensorProduct.lift _).comp (TensorProduct.comm K _ _).toLinearMap) (fun a b ↦ by
            rcases Submodule.Quotient.mk_surjective _ a with ⟨_, rfl⟩; rcases Submodule.Quotient.mk_surjective _ b with ⟨_, rfl⟩; simp [bottomLayerHom_mkQ, eTen]) z1
        · exact tensor_map_eq ((bottomLayerHom _ _ eTen.toLinearMap heTen 1).comp (TensorProduct.lift _)) (-((TensorProduct.lift _).comp (TensorProduct.comm K _ _).toLinearMap)) (fun a b ↦ by
            rcases Submodule.Quotient.mk_surjective _ a with ⟨m, rfl⟩; rcases Submodule.Quotient.mk_surjective _ b with ⟨n, rfl⟩; rcases m.2.2 with ⟨m', hm'⟩; rcases n.2.2 with ⟨n', hn'⟩
            have hm1 : DA m' = m.1 := by simpa [pow_one] using hm'
            have hn1 : DB n' = n.1 := by simpa [pow_one] using hn'
            simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.lift.tmul]
            rw [ver3Bilin22_mk (TensorProduct.mk K A B) _ m n hm1 hn1, ver3Bilin22_mk (TensorProduct.mk K B A) _ n m hn1 hm1, bottomLayerHom_mkQ, ← Submodule.Quotient.mk_neg]
            refine congrArg _ (Subtype.ext ?_); change eTen (m.1 ⊗ₜ[K] n' - m' ⊗ₜ[K] n.1) = -(n.1 ⊗ₜ[K] m' - n' ⊗ₜ[K] m.1); simp [eTen]) z2]
      exact h1.comp eSrc₁.bijective
    · rw [show (blEquiv eTen heTen 2 : _ → _) ∘ ver3TensorMap₂ DA DB = ver3TensorMap₂ DB DA ∘ eSrc₂ from funext fun ⟨z1, z2⟩ ↦ by
        simp only [Function.comp_apply, ver3TensorMap₂_apply, blEquiv, LinearEquiv.ofLinearMap_apply, map_add, eSrc₂, LinearEquiv.trans_apply, LinearEquiv.prodComm_apply, LinearEquiv.prodCongr_apply, Prod.map_apply, Prod.swap_prod_mk]; rw [add_comm]; congr 1
        · exact tensor_map_eq ((bottomLayerHom _ _ eTen.toLinearMap heTen 2).comp (TensorProduct.lift _)) ((TensorProduct.lift _).comp (TensorProduct.comm K _ _).toLinearMap) (fun a b ↦ by
            rcases Submodule.Quotient.mk_surjective _ a with ⟨_, rfl⟩; rcases Submodule.Quotient.mk_surjective _ b with ⟨_, rfl⟩; simp [bottomLayerHom_mkQ, eTen]) z2
        · exact tensor_map_eq ((bottomLayerHom _ _ eTen.toLinearMap heTen 2).comp (TensorProduct.lift _)) ((TensorProduct.lift _).comp (TensorProduct.comm K _ _).toLinearMap) (fun a b ↦ by
            rcases Submodule.Quotient.mk_surjective _ a with ⟨_, rfl⟩; rcases Submodule.Quotient.mk_surjective _ b with ⟨_, rfl⟩; simp [bottomLayerHom_mkQ, eTen]) z1]
      exact h2.comp eSrc₂.bijective
  have hpiLeft : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type _} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] {B : Type _} [AddCommGroup B] [Module K B]
      (DP : ∀ i, Module.End K (P i)) (DB : Module.End K B), (∀ i, Function.Bijective (ver3TensorMap₁ (DP i) DB)) → (∀ i, Function.Bijective (ver3TensorMap₂ (DP i) DB)) →
      Function.Bijective (ver3TensorMap₁ (LinearMap.piMap DP) DB) ∧ Function.Bijective (ver3TensorMap₂ (LinearMap.piMap DP) DB) := fun {ι} _ _ {P} _ _ {B} _ _ DP DB h1 h2 ↦ by
    let eTen := piTensorEquiv (K := K) P B
    have heTen : ∀ w, eTen (tensorDiff (LinearMap.piMap DP) DB w) = LinearMap.piMap (fun i ↦ tensorDiff (DP i) DB) (eTen w) :=
      tensor_map_eq (eTen.toLinearMap.comp _) (_.comp eTen.toLinearMap) fun _ _ ↦ funext fun _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, Pi.sub_apply, TensorProduct.map_tmul, LinearMap.add_apply, piTensorEquiv_tmul, Pi.add_apply, LinearMap.piMap_apply]; rfl
    let eTgt (c : ℕ) := (blEquiv eTen heTen c).trans (blPiEquiv (fun i ↦ tensorDiff (DP i) DB) c)
    let eSrc (a b c d : ℕ) := (LinearEquiv.prodCongr ((TensorProduct.congr (blPiEquiv DP a) (LinearEquiv.refl K (BottomLayer DB b))).trans (piTensorEquiv (fun i ↦ BottomLayer (DP i) a) (BottomLayer DB b)))
      ((TensorProduct.congr (blPiEquiv DP c) (LinearEquiv.refl K (BottomLayer DB d))).trans (piTensorEquiv (fun i ↦ BottomLayer (DP i) c) (BottomLayer DB d)))).trans (piProdEquiv _ _)
    have hproj_ten : ∀ i, (LinearMap.proj i).comp eTen.toLinearMap = TensorProduct.map (LinearMap.proj i) (LinearMap.id : Module.End K B) := fun i ↦ TensorProduct.ext' fun _ _ ↦ by simp [eTen, piTensorEquiv_tmul]
    have hproj_src : ∀ (a b : ℕ) (i : ι) (z : BottomLayer (LinearMap.piMap DP) a ⊗[K] BottomLayer DB b),
        (piTensorEquiv (fun j ↦ BottomLayer (DP j) a) (BottomLayer DB b) (TensorProduct.congr (blPiEquiv DP a) (LinearEquiv.refl K _) z)) i =
          TensorProduct.map (bottomLayerHom (LinearMap.piMap DP) (DP i) (LinearMap.proj i) (fun _ ↦ rfl) a) (bottomLayerHom DB DB LinearMap.id (fun _ ↦ rfl) b) z := fun a b i z ↦
      tensor_map_eq ((LinearMap.proj i).comp ((piTensorEquiv _ _).toLinearMap.comp (TensorProduct.congr (blPiEquiv DP a) (LinearEquiv.refl K _)).toLinearMap)) (TensorProduct.map _ _) (fun u v ↦ by simp [piTensorEquiv_tmul, blPiEquiv, bottomLayerHom_id]) z
    refine ⟨(Function.Bijective.of_comp_iff' (eTgt 1).bijective _).mp ?_, (Function.Bijective.of_comp_iff' (eTgt 2).bijective _).mp ?_⟩
    · rw [show (eTgt 1 : _ → _) ∘ ver3TensorMap₁ (LinearMap.piMap DP) DB = LinearMap.piMap (fun i ↦ ver3TensorMap₁ (DP i) DB) ∘ eSrc 1 1 2 2 from funext fun z ↦ funext fun i ↦ by
        have hcomp := ver3TensorMap₁_comp (LinearMap.proj i) (fun _ ↦ rfl) LinearMap.id (fun _ ↦ rfl) z
        have heq : eTgt 1 (ver3TensorMap₁ (LinearMap.piMap DP) DB z) i = bottomLayerHom (tensorDiff (LinearMap.piMap DP) DB) (tensorDiff (DP i) DB) (TensorProduct.map (LinearMap.proj i) LinearMap.id) _ 1 (ver3TensorMap₁ (LinearMap.piMap DP) DB z) := by
          change bottomLayerHom _ _ (LinearMap.proj i) (fun _ ↦ rfl) 1 (bottomLayerHom _ _ eTen.toLinearMap heTen 1 _) = _
          rw [← LinearMap.comp_apply, bottomLayerHom_comp]; exact LinearMap.congr_fun (bottomLayerHom_congr (hproj_ten i) _ _ 1) _
        rw [heq, hcomp]; exact congrArg (ver3TensorMap₁ (DP i) DB) (Prod.ext (hproj_src 1 1 i z.1).symm (hproj_src 2 2 i z.2).symm)]
      exact (piMap_bijective _ h1).comp (eSrc 1 1 2 2).bijective
    · rw [show (eTgt 2 : _ → _) ∘ ver3TensorMap₂ (LinearMap.piMap DP) DB = LinearMap.piMap (fun i ↦ ver3TensorMap₂ (DP i) DB) ∘ eSrc 1 2 2 1 from funext fun z ↦ funext fun i ↦ by
        have hcomp := ver3TensorMap₂_comp (LinearMap.proj i) (fun _ ↦ rfl) LinearMap.id (fun _ ↦ rfl) z
        have heq : eTgt 2 (ver3TensorMap₂ (LinearMap.piMap DP) DB z) i = bottomLayerHom (tensorDiff (LinearMap.piMap DP) DB) (tensorDiff (DP i) DB) (TensorProduct.map (LinearMap.proj i) LinearMap.id) _ 2 (ver3TensorMap₂ (LinearMap.piMap DP) DB z) := by
          change bottomLayerHom _ _ (LinearMap.proj i) (fun _ ↦ rfl) 2 (bottomLayerHom _ _ eTen.toLinearMap heTen 2 _) = _
          rw [← LinearMap.comp_apply, bottomLayerHom_comp]; exact LinearMap.congr_fun (bottomLayerHom_congr (hproj_ten i) _ _ 2) _
        rw [heq, hcomp]; exact congrArg (ver3TensorMap₂ (DP i) DB) (Prod.ext (hproj_src 1 2 i z.1).symm (hproj_src 2 1 i z.2).symm)]
      exact (piMap_bijective _ h2).comp (eSrc 1 2 2 1).bijective
  obtain ⟨k₁, a₁, e₁, ha₁, he₁⟩ := exists_piMap_shift_of_pow_eq_zero hM
  obtain ⟨k₂, a₂, e₂, ha₂, he₂⟩ := exists_piMap_shift_of_pow_eq_zero hN
  have hright : ∀ i, Function.Bijective (ver3TensorMap₁ (shift K (a₁ i)) (LinearMap.piMap fun j ↦ shift K (a₂ j))) ∧ Function.Bijective (ver3TensorMap₂ (shift K (a₁ i)) (LinearMap.piMap fun j ↦ shift K (a₂ j))) := fun i ↦
    let hsw := hpiLeft (fun j ↦ shift K (a₂ j)) (shift K (a₁ i)) (fun j ↦ (hsingle (a₂ j) (a₁ i) (ha₂ j).1 (ha₂ j).2 (ha₁ i).1 (ha₁ i).2).1) (fun j ↦ (hsingle (a₂ j) (a₁ i) (ha₂ j).1 (ha₂ j).2 (ha₁ i).1 (ha₁ i).2).2)
    hswap _ _ hsw.1 hsw.2
  have hblocks := hpiLeft (fun i ↦ shift K (a₁ i)) (LinearMap.piMap fun j ↦ shift K (a₂ j)) (fun i ↦ (hright i).1) (fun i ↦ (hright i).2)
  exact hequiv e₁ he₁ e₂ he₂ hblocks.1 hblocks.2

noncomputable def ver3TensorEquiv₁ [CharP K 3] [FiniteDimensional K M] [FiniteDimensional K N] {DM : Module.End K M} {DN : Module.End K N} (hM : DM ^ 3 = 0) (hN : DN ^ 3 = 0) :
    ((BottomLayer DM 1 ⊗[K] BottomLayer DN 1) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) ≃ₗ[K] BottomLayer (tensorDiff DM DN) 1 :=
  LinearEquiv.ofBijective (ver3TensorMap₁ DM DN) (ver3TensorMap_bijective hM hN).1

noncomputable def ver3TensorEquiv₂ [CharP K 3] [FiniteDimensional K M] [FiniteDimensional K N] {DM : Module.End K M} {DN : Module.End K N} (hM : DM ^ 3 = 0) (hN : DN ^ 3 = 0) :
    ((BottomLayer DM 1 ⊗[K] BottomLayer DN 2) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 1)) ≃ₗ[K] BottomLayer (tensorDiff DM DN) 2 :=
  LinearEquiv.ofBijective (ver3TensorMap₂ DM DN) (ver3TensorMap_bijective hM hN).2

@[simp] theorem ver3TensorEquiv₁_apply [CharP K 3] [FiniteDimensional K M] [FiniteDimensional K N] {DM : Module.End K M} {DN : Module.End K N} (hM : DM ^ 3 = 0) (hN : DN ^ 3 = 0) (z) :
    ver3TensorEquiv₁ hM hN z = ver3TensorMap₁ DM DN z := rfl

@[simp] theorem ver3TensorEquiv₂_apply [CharP K 3] [FiniteDimensional K M] [FiniteDimensional K N] {DM : Module.End K M} {DN : Module.End K N} (hM : DM ^ 3 = 0) (hN : DN ^ 3 = 0) (z) :
    ver3TensorEquiv₂ hM hN z = ver3TensorMap₂ DM DN z := rfl

noncomputable def ver3TensorEquiv [CharP K 3] [FiniteDimensional K M] [FiniteDimensional K N] {DM : Module.End K M} {DN : Module.End K N} (hM : DM ^ 3 = 0) (hN : DN ^ 3 = 0) :
    (((BottomLayer DM 1 ⊗[K] BottomLayer DN 1) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 2)) ×
     ((BottomLayer DM 1 ⊗[K] BottomLayer DN 2) × (BottomLayer DM 2 ⊗[K] BottomLayer DN 1))) ≃ₗ[K]
      (BottomLayer (tensorDiff DM DN) 1 × BottomLayer (tensorDiff DM DN) 2) :=
  (ver3TensorEquiv₁ hM hN).prodCongr (ver3TensorEquiv₂ hM hN)

end

end OddPJordan
