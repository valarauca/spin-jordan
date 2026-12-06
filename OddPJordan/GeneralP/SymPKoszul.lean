module

public import JordanCore.PolySym
public import JordanCore.Exterior
import all JordanCore.PolySym
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.Orbit
import JordanCore.TensorJordan
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.TensorProduct.Finite

set_option linter.style.header false

/-!
# OddPJordan.GeneralP.SymPKoszul

Degree-`p` symmetric power decomposition (`polyDeg_jordanBlock_prime_pow_free`,
`polyDeg_jordanBlock_prime_pow_deg_p`), exact degree-`p` Symonds isomorphism
(`symP_jordanBlock_blockCount`, `symP_jordanBlock_le_prime`), integral lifting lemma
(`frob_kernel_gen_mem_range_pow`), and exact Frobenius-quotient theorem
(`symP_mod_frob_jordanBlock_blockCount`, `symP_mod_frob_jordanBlock_le_prime`).
-/

namespace OddPJordan

open Module JordanCore MvPolynomial
open scoped TensorProduct

universe u

/-! ### Private Helpers: Jordan Block Action, Retraction, and Explicit Cyclic Model -/

section BasicAndCyclicHelpers

variable {K : Type*} [Field K]

private noncomputable instance instFiniteDimensionalPolyDeg {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ℕ) : FiniteDimensional K (PolyDeg K ι n) :=
  Module.Finite.equiv (polyDegEquivFunOn K ι n).symm

private lemma shift_pow_single {d : ℕ} (k : ℕ) (j : Fin d) :
    (shift K d ^ k) (Pi.single j (1 : K)) =
      if h : k ≤ j.1 then Pi.single ⟨j.1 - k, by omega⟩ 1 else 0 := by
  funext i; rw [shift_pow_apply]
  by_cases h1 : i.1 + k < d <;> by_cases h2 : k ≤ j.1
  · simp only [h1, h2, ↓reduceDIte, Pi.single_apply]
    have : (⟨i.1 + k, h1⟩ : Fin d) = j ↔ i = ⟨j.1 - k, by omega⟩ :=
      ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
       fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    simp [this]
  · simp only [h1, h2, ↓reduceDIte, Pi.zero_apply]
    exact Pi.single_eq_of_ne (fun h ↦ h2 (by have := congrArg Fin.val h; dsimp at this; omega)) 1
  · simp only [h1, h2, ↓reduceDIte]
    exact (Pi.single_eq_of_ne (M := fun _ : Fin d ↦ K)
      (fun h ↦ h1 (by have := congrArg Fin.val h; dsimp at this; omega)) 1).symm
  · simp [h1, h2]

private lemma jordanBlock_single {d : ℕ} (j : Fin d) :
    jordanBlock K d (Pi.single j (1 : K)) =
      Pi.single j 1 + if h : 0 < j.1 then Pi.single ⟨j.1 - 1, by omega⟩ 1 else 0 := by
  have h1 := shift_pow_single (K := K) 1 j; rw [pow_one] at h1
  simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, h1]
  congr 1; by_cases h : 0 < j.1 <;> simp [h, show 1 ≤ j.1 ↔ 0 < j.1 by omega]

private lemma polyAct_jordanBlock_X (w : ℕ) (j : Fin w) :
    polyAct K (jordanBlock K w) (MvPolynomial.X j) =
      MvPolynomial.X j + if h : 0 < j.1 then MvPolynomial.X ⟨j.1 - 1, by omega⟩ else 0 := by
  simp only [polyAct, polyHom, MvPolynomial.aeval_X, jordanBlock_single]
  by_cases hj : 0 < j.1
  · simp only [hj, ↓reduceDIte, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j (fun _ _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩ (fun _ _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp only [hj, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single j (fun _ _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma jordanBlock_blockTriangular (m w : ℕ) :
    (∀ v : Fin m → K, jordanBlock K (m + w) (subIncl K m w v) = subIncl K m w (jordanBlock K m v)) ∧
    (∀ v : Fin (m + w) → K, quotProj K m w (jordanBlock K (m + w) v) = jordanBlock K w (quotProj K m w v)) := by
  refine ⟨fun v ↦ funext fun i ↦ ?_, fun v ↦ funext fun i ↦ ?_⟩
  · simp only [jordanBlock, subIncl, shift, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply]
    by_cases hi : i.1 < m
    · simp only [hi, ↓reduceDIte]
      by_cases hi1 : i.1 + 1 < m
      · simp [hi1, show i.1 + 1 < m + w by omega]
      · by_cases hi1' : i.1 + 1 < m + w <;> simp [hi1, hi1']
    · simp only [hi, ↓reduceDIte, zero_add]
      split_ifs with h1
      · simp [show ¬ (⟨i.1 + 1, h1⟩ : Fin (m + w)).1 < m by dsimp; omega]
      · rfl
  · simp only [jordanBlock, quotProj, shift, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply]
    congr 1; by_cases hi : i.1 + 1 < w
    · simp only [hi, show m + i.1 + 1 < m + w by omega, ↓reduceDIte, LinearMap.proj_apply]; rfl
    · simp [hi, show ¬ m + i.1 + 1 < m + w by omega]

private lemma polyQuotAlgHom_X (m w : ℕ) (i : Fin (m + w)) :
    polyQuotAlgHom K m w (MvPolynomial.X i) = if h : m ≤ i.1 then MvPolynomial.X ⟨i.1 - m, by omega⟩ else 0 := by
  simp only [polyQuotAlgHom, polyHom, MvPolynomial.aeval_X]
  by_cases hi : m ≤ i.1
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.1 - m, by omega⟩
      (fun j _ hj ↦ by rw [show quotProj K m w (Pi.single i (1 : K)) j = 0 from Pi.single_eq_of_ne (fun h ↦ hj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) 1, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [show quotProj K m w (Pi.single i (1 : K)) ⟨i.1 - m, by omega⟩ = 1 from by
      change Pi.single i (1 : K) ⟨m + (i.1 - m), _⟩ = 1
      rw [show (⟨m + (i.1 - m), _⟩ : Fin (m + w)) = i from Fin.ext (by dsimp; omega), Pi.single_eq_same], one_smul]
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [show quotProj K m w (Pi.single i (1 : K)) j = 0 from Pi.single_eq_of_ne (fun h ↦ hi (by have := congrArg Fin.val h; dsimp at this; omega)) 1, zero_smul]

private lemma polyQuotAlgHom_comm (m w : ℕ) (g : MvPolynomial (Fin (m + w)) K) :
    polyQuotAlgHom K m w (polyAct K (jordanBlock K (m + w)) g) = polyAct K (jordanBlock K w) (polyQuotAlgHom K m w g) :=
  AlgHom.congr_fun (by rw [polyQuotAlgHom, polyAct, polyAct, ← polyHom_comp, ← polyHom_comp]; congr 1; exact LinearMap.ext (jordanBlock_blockTriangular (K := K) m w).2) g

private lemma polyDegAct_jordanBlock_sub_one_pow (p : ℕ) [Fact p.Prime] [CharP K p] {N w : ℕ} (hw : w ≤ p ^ N) (k : ℕ) :
    (polyDegAct K (jordanBlock K w) k - 1) ^ (p ^ N) = 0 := by
  rw [sub_one_pow_prime_pow p _ N, ← polyDegAct_pow, jordanBlock_pow_prime_pow p hw, polyDegAct_one, sub_self]

private lemma intertwine_sub_one_pow {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {u : Module.End K M} {v : Module.End K N} (f : M →ₗ[K] N) (hf : ∀ x, f (u x) = v (f x)) (k : ℕ) (x : M) :
    f (((u - 1) ^ k) x) = ((v - 1) ^ k) (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; simp [map_sub, hf]

private lemma injective_of_jordanBlock_intertwine {M : Type*} [AddCommGroup M] [Module K M]
    {q : ℕ} (hq : 1 ≤ q) {u : Module.End K M} (f : (Fin q → K) →ₗ[K] M)
    (hf : ∀ v, f (jordanBlock K q v) = u (f v)) (hne : f (Pi.single ⟨0, hq⟩ 1) ≠ 0) :
    Function.Injective f := by
  classical
  refine (injective_iff_map_eq_zero f).mpr fun v hv ↦ by_contra fun hvne ↦ ?_
  obtain ⟨j, hj⟩ : ∃ j : Fin q, v j ≠ 0 := by by_contra h; push Not at h; exact hvne (funext h)
  let S := Finset.univ.filter fun j : Fin q ↦ v j ≠ 0
  have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ := S.max' hSne
  have hkill : f ((shift K q ^ j₀.1) v) = 0 := by
    rw [← jordanBlock_sub_one K q, intertwine_sub_one_pow f hf j₀.1 v, hv, map_zero]
  rw [show v = ∑ i : Fin q, v i • Pi.single i (1 : K) from funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply],
    map_sum, map_sum, Finset.sum_eq_single j₀] at hkill
  · rw [map_smul, map_smul, shift_pow_single, dif_pos le_rfl, show (⟨j₀.1 - j₀.1, by omega⟩ : Fin q) = ⟨0, hq⟩ from Fin.ext (Nat.sub_self _)] at hkill
    exact (smul_eq_zero.mp hkill).elim (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2 hne
  · intro i _ hne'
    by_cases hlt : i < j₀
    · rw [map_smul, shift_pow_single, dif_neg (not_le_of_gt hlt), smul_zero, map_zero]
    · have hi0 : v i = 0 := by by_contra hni; exact not_lt_of_ge (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)) (lt_of_le_of_ne (not_lt.mp hlt) hne'.symm)
      rw [hi0, zero_smul, map_zero, map_zero]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma exists_equivariant_retraction_of_free {M : Type*} [AddCommGroup M] [Module K M]
    {q : ℕ} (hq : 1 ≤ q) {u : Module.End K M} (huq : (u - 1) ^ q = 0)
    (ι : (Fin q → K) →ₗ[K] M) (hι_map : ∀ v, ι (jordanBlock K q v) = u (ι v)) (hne : ι (Pi.single ⟨0, hq⟩ 1) ≠ 0) :
    ∃ r : M →ₗ[K] (Fin q → K), (∀ x, r (u x) = jordanBlock K q (r x)) ∧ (∀ v, r (ι v) = v) := by
  obtain ⟨φ, hφ⟩ := (LinearMap.toSpanSingleton K M (ι (Pi.single ⟨0, hq⟩ 1))).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun a b hab ↦ sub_eq_zero.mp <| (smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr hab)).resolve_right hne)
  have hφ0 : φ (ι (Pi.single ⟨0, hq⟩ 1)) = 1 := by simpa using LinearMap.congr_fun hφ 1
  let r₀ : M →ₗ[K] (Fin q → K) := LinearMap.pi fun i : Fin q ↦ φ.comp ((u - 1) ^ i.1)
  have hr₀_u : ∀ x, r₀ (u x) = jordanBlock K q (r₀ x) := fun x ↦ by
    have hsh : r₀ ((u - 1) x) = shift K q (r₀ x) := funext fun i ↦ by
      simp only [r₀, LinearMap.pi_apply, LinearMap.comp_apply, shift, ← Module.End.mul_apply, ← pow_succ]
      by_cases hlt : i.1 + 1 < q <;> [simp [hlt]; simp [hlt, show i.1 + 1 = q by omega, huq]]
    rw [show u x = x + (u - 1) x by simp, map_add, hsh]; rfl
  have hA_inj : Function.Injective (r₀.comp ι) := injective_of_jordanBlock_intertwine hq (r₀.comp ι)
    (fun v ↦ by simp only [LinearMap.comp_apply, hι_map, hr₀_u]) (fun h0 ↦ one_ne_zero (by simpa [r₀, hφ0] using congrFun h0 ⟨0, hq⟩))
  let eA := LinearEquiv.ofBijective (r₀.comp ι) ⟨hA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hA_inj⟩
  refine ⟨eA.symm.toLinearMap.comp r₀, fun x ↦ eA.injective ?_, fun v ↦ eA.symm_apply_apply v⟩
  change eA (eA.symm (r₀ (u x))) = eA (jordanBlock K q (eA.symm (r₀ x)))
  rw [eA.apply_symm_apply, hr₀_u, show eA (jordanBlock K q (eA.symm (r₀ x))) = jordanBlock K q (eA (eA.symm (r₀ x))) from by
    change r₀ (ι (jordanBlock K q _)) = _; rw [hι_map, hr₀_u], eA.apply_symm_apply]

private noncomputable def explicitCycMap (K : Type*) [Field K] (q : ℕ) : (Fin q → K) →ₗ[K] (ZMod q → K) :=
  (Pi.basisFun K (Fin q)).constr K fun j ↦ ((cycOp K q - 1) ^ (q - 1 - j.1)) (Pi.single 0 1)

private lemma explicitCycMap_map (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (v : Fin (p ^ k) → K) :
    explicitCycMap K (p ^ k) (jordanBlock K (p ^ k) v) = cycOp K (p ^ k) (explicitCycMap K (p ^ k) v) :=
  LinearMap.congr_fun ((Pi.basisFun K (Fin (p ^ k))).ext fun j ↦ by
    let q := p ^ k; simp only [LinearMap.comp_apply, Pi.basisFun_apply]
    rw [jordanBlock_single, map_add]
    have hs : ∀ i : Fin q, explicitCycMap K q (Pi.single i 1) = ((cycOp K q - 1) ^ (q - 1 - i.1)) (Pi.single 0 1) := fun i ↦ by simp [explicitCycMap]
    rw [hs j, show cycOp K q (((cycOp K q - 1) ^ (q - 1 - j.1)) (Pi.single 0 1)) =
      ((cycOp K q - 1) ^ (q - 1 - j.1)) (Pi.single 0 1) + (cycOp K q - 1) (((cycOp K q - 1) ^ (q - 1 - j.1)) (Pi.single 0 1)) by simp [LinearMap.sub_apply]]
    congr 1; rw [← Module.End.mul_apply, ← pow_succ']
    by_cases hj : 0 < j.1
    · simp only [hj, ↓reduceDIte, hs]; congr 2; dsimp [q]; omega
    · simp only [hj, ↓reduceDIte, map_zero, show j.1 = 0 by omega, Nat.sub_zero,
        Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos k), sub_one_pow_prime_pow p (cycOp K q) k, cycOp_pow_eq_one q, sub_self, LinearMap.zero_apply]) v

private noncomputable def explicitCycEquiv (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    (Fin (p ^ k) → K) ≃ₗ[K] (ZMod (p ^ k) → K) := by
  let q := p ^ k; have hq : 1 ≤ q := pow_pos (Fact.out : p.Prime).pos k
  have hpow_s : ∀ n (g : ZMod q), (cycOp K q ^ n) (Pi.single g (1 : K)) = Pi.single (g + n) 1 := fun n ↦ by
    induction n with | zero => intro _; simp | succ n ih => intro g; rw [pow_succ', Module.End.mul_apply, ih, cycOp_single, Nat.cast_succ, add_assoc]
  have hne : explicitCycMap K q (Pi.single ⟨0, hq⟩ 1) ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hv := congrFun h0 0
    simp only [explicitCycMap, Basis.constr_basis, Pi.basisFun_apply, Nat.sub_zero, ← sum_pow_eq_sub_one_pow_pred (K := K) p k (cycOp K q),
      LinearMap.coe_sum, Finset.sum_apply, hpow_s, zero_add, Pi.zero_apply] at hv
    rw [Finset.sum_eq_single ⟨0, hq⟩ (fun j _ hj ↦ Pi.single_eq_of_ne (fun h ↦ hj (Fin.ext (by simpa [ZMod.val_natCast_of_lt j.2] using (congrArg ZMod.val h).symm))) 1)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hv; simpa using hv
  have hinj := injective_of_jordanBlock_intertwine hq (explicitCycMap K q) (explicitCycMap_map p k) hne
  exact LinearEquiv.ofBijective (explicitCycMap K q) ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_fin_fun, Module.finrank_fintype_fun_eq_card, ZMod.card q])).mp hinj⟩

private lemma explicitCycEquiv_single (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (j : Fin (p ^ k)) :
    explicitCycEquiv K p k (Pi.single j 1) = ((cycOp K (p ^ k) - 1) ^ (p ^ k - 1 - j.1)) (Pi.single 0 1) := by
  change explicitCycMap K (p ^ k) (Pi.single j 1) = _; simp [explicitCycMap]

private lemma explicitCycEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (v : Fin (p ^ k) → K) :
    explicitCycEquiv K p k (jordanBlock K (p ^ k) v) = cycOp K (p ^ k) (explicitCycEquiv K p k v) :=
  explicitCycMap_map p k v

end BasicAndCyclicHelpers

/-! ### Private Helpers: Monomial Orbit Decomposition of `S^k(J_{p^N})` -/

section PrimePowOrbits

variable {K : Type*} [Field K]

private def shiftAddPerm (q : ℕ) : Equiv.Perm (ZMod q) :=
  { toFun := (· + 1), invFun := (· - 1), left_inv := fun a ↦ add_sub_cancel_right a 1, right_inv := fun a ↦ sub_add_cancel a 1 }

private lemma shiftAddPerm_pow (q t : ℕ) (a : ZMod q) : (shiftAddPerm q ^ t) a = a + (t : ZMod q) := by
  induction t with | zero => simp | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; change a + t + 1 = _; rw [Nat.cast_succ, add_assoc]

private abbrev monShiftPerm (q k : ℕ) [NeZero q] : Equiv.Perm {α : ZMod q → Fin (k + 1) // ∑ a : ZMod q, (α a).1 = k} :=
  monIdxPermOn (k + 1) k (shiftAddPerm q)

private lemma monShiftPerm_pow (q k t : ℕ) [NeZero q] (α : {α : ZMod q → Fin (k + 1) // ∑ a, (α a).1 = k}) (a : ZMod q) :
    ((monShiftPerm q k ^ t) α).1 a = α.1 (a - (t : ZMod q)) := by
  rw [monIdxPermOn_pow]; congr 1
  exact (shiftAddPerm q ^ t).injective (by rw [Equiv.apply_symm_apply, shiftAddPerm_pow, sub_add_cancel])

private lemma monShiftPerm_pow_self (q k : ℕ) [NeZero q] : monShiftPerm q k ^ q = 1 :=
  Equiv.ext fun α ↦ Subtype.ext <| funext fun a ↦ by rw [monShiftPerm_pow, ZMod.natCast_self, sub_zero]; rfl

private lemma polyDegPermModel_cyc_map (p : ℕ) [Fact p.Prime] [CharP K p] (N k : ℕ) (f : PolyDeg K (Fin (p ^ N)) k) :
    polyDegPermModel K (explicitCycEquiv K p N) k (polyDegAct K (jordanBlock K (p ^ N)) k f) =
      permOp K (monShiftPerm (p ^ N) k) (polyDegPermModel K (explicitCycEquiv K p N) k f) :=
  funext fun α ↦ polyDegPermModel_map K (explicitCycEquiv K p N) (shiftAddPerm (p ^ N))
    (fun v x ↦ congrFun (explicitCycEquiv_map p N v) x) k f α

private def divModZModEquiv {q g d : ℕ} (hg : 0 < g) (hgd : g * d = q) [NeZero q] : (Fin g × Fin d) ≃ ZMod q where
  toFun rs := ((rs.1.1 + rs.2.1 * g : ℕ) : ZMod q)
  invFun a := (⟨a.val % g, Nat.mod_lt _ hg⟩, ⟨a.val / g, (Nat.div_lt_iff_lt_mul hg).mpr (by rw [mul_comm, hgd]; exact a.val_lt)⟩)
  left_inv := fun ⟨r, s⟩ ↦ by
    have hlt : r.1 + s.1 * g < q := by have h1 : (s.1 + 1) * g ≤ d * g := Nat.mul_le_mul_right g s.2; rw [mul_comm d g, hgd] at h1; have := r.2; nlinarith
    have hval := ZMod.val_natCast_of_lt hlt
    exact Prod.ext (Fin.ext (by simp only [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]))
      (Fin.ext (by simp only [hval, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt r.2, zero_add]))
  right_inv a := by dsimp only; rw [show a.val % g + a.val / g * g = a.val by rw [mul_comm, Nat.mod_add_div], ZMod.natCast_zmod_val]

private lemma monShiftPerm_stabilizer_dvd (p : ℕ) [Fact p.Prime] {N k t : ℕ} [NeZero (p ^ N)] (ht0 : 0 < t) (htq : t < p ^ N)
    (α : {α : ZMod (p ^ N) → Fin (k + 1) // ∑ a, (α a).1 = k}) (hstab : (monShiftPerm (p ^ N) k ^ t) α = α) :
    let g := Nat.gcd t (p ^ N)
    g ∣ p ^ N ∧ p ∣ p ^ N / g ∧ (∀ a, α.1 (a + (g : ZMod (p ^ N))) = α.1 a) ∧
    (p ^ N / g) * (∑ r : Fin g, (α.1 (r.1 : ZMod (p ^ N))).1) = k := by
  have hp : p.Prime := Fact.out; have hq_pos : 0 < p ^ N := pow_pos hp.pos N; intro g
  have hgdvd : g ∣ p ^ N := Nat.gcd_dvd_right t (p ^ N)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ ht0
  have hg_lt : g < p ^ N := lt_of_le_of_lt (Nat.le_of_dvd ht0 (Nat.gcd_dvd_left t (p ^ N))) htq
  have hp_dvd : p ∣ p ^ N / g := by
    obtain ⟨m, hmle, hgm⟩ := (Nat.dvd_prime_pow hp).mp hgdvd
    have : m < N := by by_contra hge; have := hgm ▸ Nat.pow_le_pow_right hp.pos (not_lt.mp hge); omega
    rw [hgm, Nat.pow_div hmle hp.pos]; exact dvd_pow_self p (by omega)
  have hper_t : ∀ a, α.1 (a + (t : ZMod (p ^ N))) = α.1 a := fun a ↦ by
    have h := congrFun (congrArg Subtype.val hstab) (a + t); rw [monShiftPerm_pow, add_sub_cancel_right] at h; exact h.symm
  have hper_mul : ∀ (n : ℕ) a, α.1 (a + ((n * t : ℕ) : ZMod (p ^ N))) = α.1 a := fun n ↦ by
    induction n with | zero => intro _; simp | succ n ih => intro a; rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hper_t, ih]
  have hper_g : ∀ a, α.1 (a + (g : ZMod (p ^ N))) = α.1 a := fun a ↦ by
    let u : ℤ := Nat.gcdA t (p ^ N); let uPos : ℕ := (u % (p ^ N : ℤ)).toNat
    have huPos : ((uPos : ℕ) : ZMod (p ^ N)) = (u : ZMod (p ^ N)) := by
      rw [← Int.cast_natCast (R := ZMod (p ^ N)), Int.toNat_of_nonneg (Int.emod_nonneg u (Nat.cast_ne_zero.mpr hq_pos.ne'))]; exact ZMod.intCast_mod u (p ^ N)
    have hcz := congrArg (Int.cast (R := ZMod (p ^ N))) (Nat.gcd_eq_gcd_ab t (p ^ N))
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcz
    rw [show (g : ZMod (p ^ N)) = ((uPos * t : ℕ) : ZMod (p ^ N)) by rw [hcz, Nat.cast_mul, huPos, mul_comm]]; exact hper_mul uPos a
  have hper_gmul : ∀ (s : ℕ) a, α.1 (a + ((s * g : ℕ) : ZMod (p ^ N))) = α.1 a := fun s ↦ by
    induction s with | zero => intro _; simp | succ s ih => intro a; rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hper_g, ih]
  refine ⟨hgdvd, hp_dvd, hper_g, ?_⟩
  let ePart := divModZModEquiv hg_pos (Nat.mul_div_cancel' hgdvd)
  rw [← α.2, ← Fintype.sum_equiv ePart _ (fun a ↦ (α.1 a).1) fun _ ↦ rfl, Fintype.sum_prod_type]
  simp_rw [show ∀ (r : Fin g) (s : Fin (p ^ N / g)), α.1 (ePart (r, s)) = α.1 (r.1 : ZMod (p ^ N)) from fun r s ↦ by
    change α.1 (((r.1 + s.1 * g : ℕ) : ZMod (p ^ N))) = _; rw [Nat.cast_add]; exact hper_gmul s.1 _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]

private lemma polyDeg_prime_pow_free_aux (p : ℕ) [Fact p.Prime] [CharP K p] {N k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    ((polyDegAct K (jordanBlock K (p ^ N)) k - 1) ^ (p ^ N) = 0) ∧
    (∀ c, c ≠ p ^ N → blockCount (polyDegAct K (jordanBlock K (p ^ N)) k) c = 0) := by
  haveI : NeZero (p ^ N) := ⟨(pow_pos (Fact.out : p.Prime).pos N).ne'⟩
  refine ⟨polyDegAct_jordanBlock_sub_one_pow p le_rfl k, fun c hcq ↦ ?_⟩
  rw [blockCount_conj _ _ (polyDegPermModel K (explicitCycEquiv K p N) k) (polyDegPermModel_cyc_map p N k) c]
  exact (permOp_free_of_free_action (K := K) p N (monShiftPerm (p ^ N) k) (monShiftPerm_pow_self (p ^ N) k)
    fun α t ht hstab ↦ by
      obtain ⟨_, hp_dvd, _, hsum⟩ := monShiftPerm_stabilizer_dvd p ht t.2 α hstab
      have := Nat.le_of_dvd (by omega) (dvd_trans hp_dvd ⟨_, hsum.symm⟩); omega).2 c hcq

private lemma polyDeg_prime_pow_deg_p_aux {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {N : ℕ} (hN : 1 ≤ N) :
    let q := p ^ N; let u := jordanBlock K q
    ((polyDegAct K u p - 1) ^ q = 0) ∧
    ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module K F) (_ : FiniteDimensional K F)
      (fF : Module.End K F) (e : PolyDeg K (Fin q) p ≃ₗ[K] ((Fin (q / p) → K) × F)),
      (∀ z, e (polyDegAct K u p z) = LinearMap.prodMap (jordanBlock K (q / p)) fF (e z)) ∧
      ((fF - 1) ^ q = 0) ∧ (∀ c, c ≠ q → blockCount fF c = 0) ∧
      (e.symm (Pi.single ⟨q / p - 1, by
        have hp : p.Prime := Fact.out
        have : 0 < q / p := Nat.div_pos (by simpa [q] using Nat.pow_le_pow_right hp.pos hN) hp.pos
        omega⟩ 1, 0)).1 =
        ∏ i : Fin p, polyAct K (u ^ (i.1 * (q / p))) (MvPolynomial.X ⟨q - 1, by have := pow_pos (Fact.out : p.Prime).pos N; omega⟩) := by
  classical
  intro q u; have hp : p.Prime := Fact.out; have hq_pos : 0 < q := pow_pos hp.pos N; haveI : NeZero q := ⟨hq_pos.ne'⟩
  have hqp_eq : q / p = p ^ (N - 1) := by change p ^ N / p = p ^ (N - 1); conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]; exact Nat.mul_div_cancel _ hp.pos
  have hqp_pos : 0 < q / p := by rw [hqp_eq]; exact pow_pos hp.pos (N - 1)
  haveI : NeZero (q / p) := ⟨hqp_pos.ne'⟩
  have hqp_mul : p * (q / p) = q := by rw [hqp_eq, mul_comm, ← pow_succ, Nat.sub_add_cancel hN]
  let castDiv : ZMod q →+* ZMod (q / p) := ZMod.castHom ⟨p, by rw [mul_comm, hqp_mul]⟩ (ZMod (q / p))
  let cosetMon (r : ZMod (q / p)) : {α : ZMod q → Fin (p + 1) // ∑ a, (α a).1 = p} :=
    ⟨fun a ↦ if castDiv a = r then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      let ePart := divModZModEquiv hqp_pos (by rw [mul_comm]; exact hqp_mul)
      rw [← Fintype.sum_equiv ePart _ (fun a ↦ (if castDiv a = r then (⟨1, by omega⟩ : Fin (p + 1)) else ⟨0, by omega⟩).1) fun _ ↦ rfl, Fintype.sum_prod_type]
      have hcp : ∀ (t : Fin (q / p)) (s : Fin p), castDiv (ePart (t, s)) = (t.1 : ZMod (q / p)) := fun t s ↦ by
        change castDiv ((t.1 + s.1 * (q / p) : ℕ) : ZMod q) = _; rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      rw [Finset.sum_eq_single (⟨r.val, r.val_lt⟩ : Fin (q / p))
        (fun t _ htr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hcp, show (t.1 : ZMod (q / p)) ≠ r from fun h ↦ htr (Fin.ext (by simpa [ZMod.val_natCast_of_lt t.2] using congrArg ZMod.val h))])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hcp, ZMod.natCast_zmod_val]⟩
  have hcoset_inj : Function.Injective cosetMon := fun r₁ r₂ h ↦ by_contra fun hne ↦ by
    have hv := congrFun (congrArg Subtype.val h) (r₁.val : ZMod q)
    simp only [cosetMon, map_natCast, ZMod.natCast_zmod_val, ↓reduceIte, hne] at hv; exact absurd (congrArg Fin.val hv) (by decide)
  have hcoset_shift : ∀ r, monShiftPerm q p (cosetMon r) = cosetMon (r + 1) := fun r ↦ Subtype.ext <| funext fun a ↦ by
    simp only [monShiftPerm, monIdxPermOn_apply, cosetMon]; change (if castDiv (a - 1) = r then _ else _) = _; rw [map_sub, map_one, sub_eq_iff_eq_add]
  let isCoset α := ∃ r, α = cosetMon r; let FreeIdx := {α // ¬ isCoset α}
  let τF : Equiv.Perm FreeIdx :=
    { toFun := fun x ↦ ⟨monShiftPerm q p x.1, fun ⟨r, hr⟩ ↦ x.2 ⟨r - 1, (monShiftPerm q p).injective (by rw [hr, hcoset_shift, sub_add_cancel])⟩⟩
      invFun := fun x ↦ ⟨(monShiftPerm q p).symm x.1, fun ⟨r, hr⟩ ↦ x.2 ⟨r + 1, by have := congrArg (monShiftPerm q p) hr; rwa [Equiv.apply_symm_apply, hcoset_shift] at this⟩⟩
      left_inv := fun x ↦ Subtype.ext ((monShiftPerm q p).symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext ((monShiftPerm q p).apply_symm_apply x.1) }
  have hτF_pow : ∀ t (x : FreeIdx), ((τF ^ t) x).1 = (monShiftPerm q p ^ t) x.1 := fun t ↦ by
    induction t with | zero => intro _; rfl | succ t ih => intro x; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact congrArg (monShiftPerm q p) (ih x)
  have hτF_free : ∀ x : FreeIdx, ∀ t : Fin q, 0 < t.1 → (τF ^ t.1) x ≠ x := fun x t ht hstab ↦ by
    obtain ⟨hgdvd, hp_dvd, hper_g, hsum⟩ := monShiftPerm_stabilizer_dvd p ht t.2 x.1 (by rw [← hτF_pow, hstab]); set g := Nat.gcd t.1 q
    have hqg_p : q / g = p := ((Nat.dvd_prime hp).mp ⟨_, hsum.symm⟩).resolve_left fun h1 ↦ by have := h1 ▸ Nat.le_of_dvd (by omega) hp_dvd; have := hp.two_le; omega
    have hg_eq : g = q / p := Nat.eq_of_mul_eq_mul_right hp.pos (((hqg_p ▸ Nat.mul_div_cancel' hgdvd) : g * p = q).trans (by rw [mul_comm]; exact hqp_mul.symm))
    have hsum1 : ∑ r : Fin g, (x.1.1 (r.1 : ZMod q)).1 = 1 := Nat.eq_of_mul_eq_mul_left hp.pos ((hqg_p ▸ hsum).trans (mul_one p).symm)
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin g, (x.1.1 (r₀.1 : ZMod q)).1 = 1 := by
      obtain ⟨r₀, hr₀_pos⟩ : ∃ r₀ : Fin g, 0 < (x.1.1 (r₀.1 : ZMod q)).1 := by by_contra hall; push Not at hall; simp [fun r ↦ Nat.le_zero.mp (hall r)] at hsum1
      exact ⟨r₀, le_antisymm (hsum1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀)) hr₀_pos⟩
    have hother0 : ∀ r : Fin g, r ≠ r₀ → (x.1.1 (r.1 : ZMod q)).1 = 0 := fun r hr ↦ by
      have hs := Finset.add_sum_erase (s := Finset.univ) (f := fun s : Fin g ↦ (x.1.1 (s.1 : ZMod q)).1) (Finset.mem_univ r₀); rw [hr₀, hsum1] at hs
      exact Finset.sum_eq_zero_iff.mp (by omega : ∑ s ∈ Finset.univ.erase r₀, (x.1.1 (s.1 : ZMod q)).1 = 0) r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
    have hper_gmul : ∀ s (b : ZMod q), x.1.1 (b + ((s * g : ℕ) : ZMod q)) = x.1.1 b := fun s ↦ by
      induction s with | zero => intro _; simp | succ s ih => intro b; rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hper_g, ih]
    refine x.2 ⟨(r₀.1 : ZMod (q / p)), Subtype.ext <| funext fun a ↦ Fin.ext ?_⟩
    let rA : Fin g := ⟨a.val % g, Nat.mod_lt _ (hg_eq ▸ hqp_pos)⟩
    have ha_eq : a = (rA.1 : ZMod q) + (((a.val / g) * g : ℕ) : ZMod q) := by rw [← Nat.cast_add, show rA.1 + a.val / g * g = a.val by dsimp [rA]; rw [mul_comm, Nat.mod_add_div], ZMod.natCast_zmod_val]
    have hcast_eq : castDiv a = (r₀.1 : ZMod (q / p)) ↔ rA = r₀ := by
      rw [ha_eq, map_add, map_natCast, map_natCast, Nat.cast_mul, show (g : ZMod (q / p)) = 0 by rw [hg_eq, ZMod.natCast_self], mul_zero, add_zero]
      exact ⟨fun h ↦ Fin.ext (by have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (hg_eq ▸ rA.2), ZMod.val_natCast_of_lt (hg_eq ▸ r₀.2)] at hv), fun h ↦ by rw [h]⟩
    rw [show x.1.1 a = x.1.1 (rA.1 : ZMod q) by rw [ha_eq, hper_gmul]]; simp only [cosetMon, hcast_eq]
    by_cases heq : rA = r₀ <;> [simp [heq, hr₀]; simp [heq, hother0 rA heq]]
  let eSplit : ({α : ZMod q → Fin (p + 1) // ∑ a, (α a).1 = p} → K) ≃ₗ[K] ((ZMod (q / p) → K) × (FreeIdx → K)) :=
    { toFun := fun v ↦ (fun r ↦ v (cosetMon r), fun x ↦ v x.1)
      invFun := fun fg α ↦ if h : isCoset α then fg.1 (Classical.choose h) else fg.2 ⟨α, h⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ by by_cases h : isCoset α <;> [simp only [h, ↓reduceDIte, ← Classical.choose_spec h]; simp [h]]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun r ↦ by have h : isCoset (cosetMon r) := ⟨r, rfl⟩; simp only [h, ↓reduceDIte]; congr 1; exact hcoset_inj (Classical.choose_spec h).symm) (funext fun x ↦ by simp [x.2]) }
  let castZ : ∀ {a b : ℕ}, a = b → (ZMod a → K) ≃ₗ[K] (ZMod b → K) := by rintro a _ rfl; exact LinearEquiv.refl K _
  let castF : ∀ {a b : ℕ}, a = b → (Fin a → K) ≃ₗ[K] (Fin b → K) := by rintro a _ rfl; exact LinearEquiv.refl K _
  let eJ : (ZMod (q / p) → K) ≃ₗ[K] (Fin (q / p) → K) := ((castZ hqp_eq).trans (explicitCycEquiv K p (N - 1)).symm).trans (castF hqp_eq.symm)
  have heJ_map : ∀ v, eJ (cycOp K (q / p) v) = jordanBlock K (q / p) (eJ v) :=
    (by rintro _ rfl _ w; apply (explicitCycEquiv K p (N - 1)).injective; rw [LinearEquiv.apply_symm_apply, explicitCycEquiv_map, LinearEquiv.apply_symm_apply] :
      ∀ {n} (hn : n = p ^ (N - 1)) [NeZero n] (w : ZMod n → K), (((castZ hn).trans (explicitCycEquiv K p (N - 1)).symm).trans (castF hn.symm)) (cycOp K n w) =
        jordanBlock K n ((((castZ hn).trans (explicitCycEquiv K p (N - 1)).symm).trans (castF hn.symm)) w)) hqp_eq
  let eTot := ((polyDegPermModel K (explicitCycEquiv K p N) p).trans eSplit).trans (LinearEquiv.prodCongr eJ (LinearEquiv.refl K _))
  have hfree_F := permOp_free_of_free_action (K := K) p N τF (Equiv.ext fun x ↦ Subtype.ext (by rw [hτF_pow, monShiftPerm_pow_self]; rfl)) hτF_free
  refine ⟨polyDegAct_jordanBlock_sub_one_pow p le_rfl p, FreeIdx → K, inferInstance, inferInstance, inferInstance, permOp K τF, eTot, ?_, hfree_F.1, hfree_F.2, ?_⟩
  · intro z; simp only [eTot, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearMap.prodMap_apply]; rw [polyDegPermModel_cyc_map]
    refine Prod.ext (by rw [← heJ_map]; congr 1; funext r; change _ ((monShiftPerm q p).symm (cosetMon r)) = _ (cosetMon (r - 1))
      congr 1; exact (monShiftPerm q p).injective (by rw [Equiv.apply_symm_apply, hcoset_shift, sub_add_cancel])) rfl
  · let eAlg := mvPolyAlgEquivOfLinearEquiv K (explicitCycEquiv K p N); apply eAlg.injective
    have heJ_last : eJ.symm (Pi.single ⟨q / p - 1, by omega⟩ (1 : K)) = Pi.single (0 : ZMod (q / p)) 1 :=
      (by rintro _ rfl _; change explicitCycEquiv K p (N - 1) (Pi.single ⟨p ^ (N - 1) - 1, _⟩ 1) = _; rw [explicitCycEquiv_single, Nat.sub_self, pow_zero, Module.End.one_apply] :
        ∀ {n} (hn : n = p ^ (N - 1)) [NeZero n], (((castZ hn).trans (explicitCycEquiv K p (N - 1)).symm).trans (castF hn.symm)).symm (Pi.single ⟨n - 1, by omega⟩ (1 : K)) = Pi.single 0 1) hqp_eq
    have h1 : polyDegPermModel K (explicitCycEquiv K p N) p (eTot.symm (Pi.single ⟨q / p - 1, by omega⟩ 1, 0)) = Pi.single (cosetMon 0) (1 : K) := by
      change polyDegPermModel K (explicitCycEquiv K p N) p ((polyDegPermModel K (explicitCycEquiv K p N) p).symm (eSplit.symm (eJ.symm (Pi.single ⟨q / p - 1, by omega⟩ 1), 0))) = _
      rw [LinearEquiv.apply_symm_apply, heJ_last]; funext α; dsimp only [eSplit, LinearEquiv.coe_symm_mk]
      by_cases h : isCoset α
      · simp only [h, ↓reduceDIte, Pi.single_apply, show Classical.choose h = 0 ↔ α = cosetMon 0 from ⟨fun h0 ↦ (Classical.choose_spec h).trans (by rw [h0]), fun hα ↦ hcoset_inj ((Classical.choose_spec h).symm.trans hα)⟩]
      · simp [h, Pi.single_eq_of_ne (show α ≠ cosetMon 0 from fun hα ↦ h ⟨0, hα⟩)]
    have hLHS : eAlg (eTot.symm (Pi.single ⟨q / p - 1, by omega⟩ 1, 0)).1 = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a ↦ ((cosetMon 0).1 a).1) 1 := by
      have h2 := congrArg (fun v ↦ ((polyDegEquivFunOn K (ZMod q) p).symm v).1) h1
      rw [show ((polyDegEquivFunOn K (ZMod q) p).symm (polyDegPermModel K (explicitCycEquiv K p N) p _)).1 = eAlg (eTot.symm (Pi.single ⟨q / p - 1, by omega⟩ 1, 0)).1 from
        congrArg Subtype.val ((polyDegEquivFunOn K (ZMod q) p).symm_apply_apply _)] at h2; rw [h2]
      change ∑ α, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a ↦ (α.1 a).1) (Pi.single (cosetMon 0) (1 : K) α) = _
      rw [Finset.sum_eq_single (cosetMon 0) (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hpow_alg : ∀ m g, eAlg (polyAct K (u ^ m) g) = MvPolynomial.rename (· + (m : ZMod q)) (eAlg g) := fun m ↦ by
      have hren : ∀ g, eAlg (polyAct K u g) = MvPolynomial.rename (· + (1 : ZMod q)) (eAlg g) := AlgHom.congr_fun <| by
        change (polyHom K (explicitCycEquiv K p N).toLinearMap).comp (polyAct K u) = (MvPolynomial.rename (· + (1 : ZMod q))).comp (polyHom K (explicitCycEquiv K p N).toLinearMap)
        rw [polyAct, ← polyHom_comp, show (explicitCycEquiv K p N).toLinearMap.comp u = (cycOp K q).comp (explicitCycEquiv K p N).toLinearMap from LinearMap.ext (explicitCycEquiv_map p N), polyHom_comp]
        congr 1; exact MvPolynomial.algHom_ext fun a ↦ by simp only [polyHom, MvPolynomial.aeval_X, MvPolynomial.rename_X, cycOp_single]; rw [Finset.sum_eq_single (a + 1) (fun _ _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      induction m with
      | zero => intro g; rw [pow_zero, polyAct_one, Nat.cast_zero, show (· + (0 : ZMod q)) = id from funext add_zero, MvPolynomial.rename_id]; rfl
      | succ m ih => intro g; rw [pow_succ', polyAct_mul, hren, ih, MvPolynomial.rename_rename]; congr 2; funext a; simp [add_assoc]
    have hXlast : eAlg (MvPolynomial.X ⟨q - 1, by omega⟩) = MvPolynomial.X (0 : ZMod q) := by
      change polyHom K (explicitCycEquiv K p N).toLinearMap (MvPolynomial.X ⟨q - 1, by omega⟩) = _
      simp only [polyHom, MvPolynomial.aeval_X, LinearEquiv.coe_coe, explicitCycEquiv_single, Nat.sub_self, pow_zero, Module.End.one_apply]
      rw [Finset.sum_eq_single (0 : ZMod q) (fun _ _ ha ↦ by simp [Pi.single_eq_of_ne ha]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    rw [hLHS, map_prod, Finset.prod_congr rfl fun i _ ↦ by rw [hpow_alg, hXlast, MvPolynomial.rename_X, zero_add]]
    have haux : ∀ s : Finset (Fin p), (∏ i ∈ s, (MvPolynomial.X ((i.1 * (q / p) : ℕ) : ZMod q) : MvPolynomial (ZMod q) K)) = MvPolynomial.monomial (∑ i ∈ s, Finsupp.single ((i.1 * (q / p) : ℕ) : ZMod q) 1) 1 := fun s ↦ by
      induction s using Finset.induction_on with | empty => simp | insert i t hit ih => rw [Finset.prod_insert hit, Finset.sum_insert hit, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [haux Finset.univ]; congr 2; apply Finsupp.ext; intro a
    rw [Finsupp.finsetSum_apply]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply, cosetMon, Finsupp.single_apply]
    by_cases h0 : castDiv a = 0
    · simp only [h0, ↓reduceIte]
      have hdvd_a : q / p ∣ a.val := (ZMod.natCast_eq_zero_iff a.val (q / p)).mp (by rw [← map_natCast castDiv, ZMod.natCast_zmod_val]; exact h0)
      let i₀ : Fin p := ⟨a.val / (q / p), (Nat.div_lt_iff_lt_mul hqp_pos).mpr (by rw [hqp_mul]; exact a.val_lt)⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ if_neg fun h ↦ hne (Fin.ext (by
        have hlt : i.1 * (q / p) < q := by have := i.2; nlinarith [hqp_mul]
        have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hlt] at hv; dsimp [i₀]; rw [← hv, Nat.mul_div_cancel _ hqp_pos])))
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [i₀, Nat.div_mul_cancel hdvd_a, ZMod.natCast_zmod_val]
    · simp only [h0, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun i _ ↦ if_neg fun h ↦ h0 (by rw [← h, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero])

end PrimePowOrbits

/-! ### Private Helpers: Frobenius Embedding, Koszul Walk, and Exact Symonds Core -/

section KoszulAndSymondsCore

variable {K : Type*} [Field K]

private noncomputable def frobEmbAux (K : Type*) [Field K] (w p : ℕ) : (Fin w → K) →ₗ[K] PolyDeg K (Fin w) p where
  toFun v := ⟨∑ i : Fin w, v i • (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by rw [← MvPolynomial.C_mul']; simpa using (MvPolynomial.isHomogeneous_C (Fin w) (v i)).mul ((MvPolynomial.isHomogeneous_X K i).pow p)⟩
  map_add' _ _ := Subtype.ext <| by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
  map_smul' c v := Subtype.ext <| by
    change (∑ i : Fin w, (c * v i) • (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p) = c • ∑ i, v i • MvPolynomial.X i ^ p
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul]

private lemma frobEmbAux_single (w p : ℕ) (j : Fin w) :
    (frobEmbAux K w p (Pi.single j (1 : K))).1 = (MvPolynomial.X j : MvPolynomial (Fin w) K) ^ p := by
  change (∑ i : Fin w, Pi.single j (1 : K) i • (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p) = _
  rw [Finset.sum_eq_single j (fun _ _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma frobEmbAux_equivariant (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (v : Fin w → K) :
    frobEmbAux K w p (jordanBlock K w v) = polyDegAct K (jordanBlock K w) p (frobEmbAux K w p v) :=
  LinearMap.congr_fun ((Pi.basisFun K (Fin w)).ext fun j ↦ Subtype.ext <| by
    simp only [LinearMap.comp_apply, Pi.basisFun_apply]
    change (frobEmbAux K w p (jordanBlock K w (Pi.single j 1))).1 = polyAct K (jordanBlock K w) (frobEmbAux K w p (Pi.single j 1)).1
    rw [frobEmbAux_single, map_pow, jordanBlock_single, map_add, Submodule.coe_add, frobEmbAux_single, polyAct_jordanBlock_X, add_pow_char]
    congr 1; by_cases h2 : 0 < j.1 <;> [simp only [h2, ↓reduceDIte, frobEmbAux_single]; simp [h2, zero_pow (Fact.out : p.Prime).ne_zero]]) v

private lemma frobEmbAux_shift_pow (p : ℕ) [Fact p.Prime] [CharP K p] (w k : ℕ) (v : Fin w → K) :
    ((polyDegAct K (jordanBlock K w) p - 1) ^ k) (frobEmbAux K w p v) = frobEmbAux K w p ((shift K w ^ k) v) := by
  rw [← jordanBlock_sub_one K w, intertwine_sub_one_pow (frobEmbAux K w p) (frobEmbAux_equivariant p w) k v]

private lemma koszulSub_term_free (p : ℕ) [Fact p.Prime] [CharP K p] {N m w b : ℕ} (hmw : m + w = p ^ N) (hb : 1 ≤ b) (hbp : b < p) :
    ((koszulSubAct K (jordanBlock K (m + w)) (jordanBlock K m) p b - 1) ^ p ^ N = 0) ∧
    (∀ c', c' ≠ p ^ N → blockCount (koszulSubAct K (jordanBlock K (m + w)) (jordanBlock K m) p b) c' = 0) := by
  let q := p ^ N; let uQ := jordanBlock K (m + w); let uA := jordanBlock K m
  have hpf : ((polyDegAct K uQ (p - b) - 1) ^ q = 0) ∧ (∀ c', c' ≠ q → blockCount (polyDegAct K uQ (p - b)) c' = 0) :=
    (by rintro _ rfl; exact polyDeg_prime_pow_free_aux p (by omega) (by omega) :
      ∀ {n}, n = p ^ N → ((polyDegAct K (jordanBlock K n) (p - b) - 1) ^ (p ^ N) = 0) ∧
        (∀ c', c' ≠ p ^ N → blockCount (polyDegAct K (jordanBlock K n) (p - b)) c' = 0)) hmw
  have huA_pow : extMap b uA ^ q = 1 := by rw [extMap_pow, jordanBlock_pow_prime_pow p (by omega : m ≤ p ^ N), extMap_one]
  have hpf1 : polyDegAct K uQ (p - b) ^ q = 1 := sub_eq_zero.mp ((sub_one_pow_prime_pow p _ N).symm.trans hpf.1)
  refine ⟨by rw [koszulSubAct, sub_one_pow_prime_pow p _ N, tensorMap_pow, hpf1, huA_pow,
      show TensorProduct.map (1 : Module.End K _) (1 : Module.End K _) = 1 from TensorProduct.ext' fun _ _ ↦ by simp, sub_self],
    fun c' hc'q ↦ by rw [koszulSubAct, blockCount_tensor_comm,
      blockCount_tensor_of_free_right p N (extMap b uA) huA_pow _ hpf.1 hpf.2 c', if_neg hc'q]⟩

private lemma koszulSub_blockCount_of_free (p : ℕ) [Fact p.Prime] [CharP K p] {N m w : ℕ} (hmw : m + w = p ^ N)
    (hker_q : ∀ x ∈ LinearMap.ker (polyDegQuot K m w p), polyDegAct K (jordanBlock K (m + w)) p x ∈ LinearMap.ker (polyDegQuot K m w p))
    {c : ℕ} (hc1 : 1 ≤ c) (hcq : c < p ^ N) :
    blockCount (LinearMap.restrict (polyDegAct K (jordanBlock K (m + w)) p) hker_q) c =
      if Even (p - 1) then blockCount (extMap p (jordanBlock K m)) c else blockCount (extMap p (jordanBlock K m)) (p ^ N - c) := by
  have hp : p.Prime := Fact.out; let q := p ^ N; let uQ := jordanBlock K (m + w); let uA := jordanBlock K m
  have hbt := jordanBlock_blockTriangular (K := K) m w
  obtain ⟨heq_diff, _, _, hker_quot, hker_mid, hker_top⟩ := koszulSub_exact K hp.pos uQ uA (jordanBlock K w) hbt.1 hbt.2
  have hind : ∀ (d : ℕ) (hd : d ≤ p - 1), let b := p - d; have hb1 : 1 ≤ b := by have := hp.pos; omega
      have hbp : b ≤ p := by omega
      have hinv_r : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p b hb1 hbp), koszulSubAct K uQ uA p (b - 1) x ∈ LinearMap.range (koszulSubDiff K m w p b hb1 hbp) := by
        rintro _ ⟨y, rfl⟩; exact ⟨koszulSubAct K uQ uA p b y, heq_diff b hb1 hbp y⟩
      ∀ c', 1 ≤ c' → c' < q → blockCount (LinearMap.restrict (koszulSubAct K uQ uA p (b - 1)) hinv_r) c' =
        if Even d then blockCount (extMap p uA) c' else blockCount (extMap p uA) (q - c') := fun d ↦ by
    induction d with
    | zero =>
      intro _ b hb1 hbp hinv_r c' _ _
      have hbp_eq : b = p := Nat.sub_zero p
      have hker_top_b : LinearMap.ker (koszulSubDiff K m w p b hb1 hbp) = ⊥ :=
        (by rintro _ rfl _ _; exact hker_top : ∀ {b'}, p = b' → ∀ h1 h2, LinearMap.ker (koszulSubDiff K m w p b' h1 h2) = ⊥) hbp_eq.symm hb1 hbp
      let eTop : KoszulSubTerm K m w p b ≃ₗ[K] LinearMap.range (koszulSubDiff K m w p b hb1 hbp) :=
        LinearEquiv.ofBijective (koszulSubDiff K m w p b hb1 hbp).rangeRestrict
          ⟨fun x y h ↦ sub_eq_zero.mp ((Submodule.mem_bot K).mp (hker_top_b ▸ LinearMap.mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h))),
           (koszulSubDiff K m w p b hb1 hbp).surjective_rangeRestrict⟩
      let eExt : KoszulSubTerm K m w p b ≃ₗ[K] (⋀[K]^p (Fin m → K)) := (koszulSubCongr K hbp_eq).trans (koszulSubTopEquiv K m w p)
      have heExt_map : ∀ x, eExt (koszulSubAct K uQ uA p b x) = extMap p uA (eExt x) :=
        (by rintro _ rfl t; induction t using TensorProduct.inductionOn with
            | tmul f ω =>
              have hfC : f.1 = MvPolynomial.C (f.1.coeff 0) := MvPolynomial.ext _ _ fun α ↦ by
                by_cases hα : α = 0
                · subst hα; simp
                · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hα)]; by_contra hne; have h0 := f.2 hne
                  have hs : ∑ i, α i = 0 := by rw [← h0, Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun _ ↦ by simp]; simp
                  exact hα (Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (by rw [← hs]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))
              have hact : polyDegAct K uQ (p - p) f = f := Subtype.ext (by change polyAct K uQ f.1 = f.1; rw [hfC]; exact AlgHom.commutes (polyAct K uQ) _)
              simp only [koszulSubCongr, LinearEquiv.trans_apply, LinearEquiv.refl_apply, koszulSubAct, TensorProduct.map_tmul, hact, koszulSubTopEquiv, TensorProduct.congr_tmul, TensorProduct.lid_tmul, map_smul]; rfl
            | add _ _ h₁ h₂ => simp [map_add, h₁, h₂] :
          ∀ {b'} (hb' : p = b') t, ((koszulSubCongr K hb'.symm).trans (koszulSubTopEquiv K m w p)) (koszulSubAct K uQ uA p b' t) =
            extMap p uA (((koszulSubCongr K hb'.symm).trans (koszulSubTopEquiv K m w p)) t)) hbp_eq.symm
      rw [← blockCount_conj _ _ eTop (fun x ↦ Subtype.ext (heq_diff b hb1 hbp x)) c', blockCount_conj _ _ eExt heExt_map c', if_pos Even.zero]
    | succ d ih =>
      intro hd b hb1 hbp hinv_r c' hc'1 hc'q
      have hblt : b < p := by dsimp [b]; omega
      have hker_inv_b : ∀ x ∈ LinearMap.ker (koszulSubDiff K m w p b hb1 hbp), koszulSubAct K uQ uA p b x ∈ LinearMap.ker (koszulSubDiff K m w p b hb1 hbp) :=
        fun x hx ↦ by rw [LinearMap.mem_ker, heq_diff b hb1 hbp, LinearMap.mem_ker.mp hx, map_zero]
      have hterm := koszulSub_term_free p hmw hb1 hblt
      have hhs := heller_shift_blockCount (fA := LinearMap.restrict (koszulSubAct K uQ uA p b) hker_inv_b)
        (fF := koszulSubAct K uQ uA p b) (fB := LinearMap.restrict (koszulSubAct K uQ uA p (b - 1)) hinv_r)
        (LinearMap.ker (koszulSubDiff K m w p b hb1 hbp)).subtype (koszulSubDiff K m w p b hb1 hbp).rangeRestrict
        Subtype.val_injective (koszulSubDiff K m w p b hb1 hbp).surjective_rangeRestrict
        (by ext x; exact ⟨fun ⟨y, hy⟩ ↦ Subtype.ext (hy ▸ LinearMap.mem_ker.mp y.2), fun hx ↦ ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩⟩)
        (fun _ ↦ rfl) (fun y ↦ Subtype.ext (heq_diff b hb1 hbp y)) hterm.1 hterm.2
      rw [hhs.2 c' hc'1 hc'q]
      have hinv_next : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p (p - d) (by omega) (by omega)),
          koszulSubAct K uQ uA p (p - d - 1) x ∈ LinearMap.range (koszulSubDiff K m w p (p - d) (by omega) (by omega)) := by
        rintro _ ⟨y, rfl⟩; exact ⟨koszulSubAct K uQ uA p (p - d) y, heq_diff (p - d) (by omega) (by omega) y⟩
      let eCong := koszulSubCongr K (m := m) (w := w) (r := p) (by omega : p - d - 1 = b)
      have hker_eq : LinearMap.ker (koszulSubDiff K m w p b hb1 hbp) =
          (LinearMap.range (koszulSubDiff K m w p (p - d) (by omega) (by omega))).map eCong.toLinearMap := by
        rw [hker_mid b hb1 hblt]
        exact (by rintro _ rfl _ _; rw [LinearMap.range_comp] :
          ∀ {b1 : ℕ} (_ : b + 1 = b1) h1 h2, LinearMap.range ((koszulSubCongr K (Nat.add_sub_cancel b 1)).toLinearMap.comp (koszulSubDiff K m w p (b + 1) (by omega) hblt)) =
            (LinearMap.range (koszulSubDiff K m w p b1 h1 h2)).map (koszulSubCongr K (by omega : b1 - 1 = b)).toLinearMap) (by dsimp [b]; omega) (by omega) (by omega)
      let eStep := (Submodule.equivMapOfInjective eCong.toLinearMap eCong.injective _).trans (LinearEquiv.ofEq _ _ hker_eq.symm)
      have heStep_map : ∀ x, eStep (LinearMap.restrict (koszulSubAct K uQ uA p (p - d - 1)) hinv_next x) =
          LinearMap.restrict (koszulSubAct K uQ uA p b) hker_inv_b (eStep x) := fun x ↦
        Subtype.ext ((by rintro _ rfl _; rfl : ∀ {b'} (hb' : b' = b) y, koszulSubCongr K hb' (koszulSubAct K uQ uA p b' y) = koszulSubAct K uQ uA p b (koszulSubCongr K hb' y)) _ x.1)
      rw [← blockCount_conj _ _ eStep heStep_map (q - c'), ih (by omega) (q - c') (by omega) (by omega), Nat.sub_sub_self hc'q.le]
      by_cases hev : Even d <;> simp [hev, Nat.even_add_one]
  have hinv_r1 : ∀ x ∈ LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.pos), koszulSubAct K uQ uA p 0 x ∈ LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.pos) := by
    rintro _ ⟨y, rfl⟩; exact ⟨koszulSubAct K uQ uA p 1 y, heq_diff 1 le_rfl hp.pos y⟩
  let eZ := koszulSubZeroEquiv K m w p
  have hker_q_eq : LinearMap.ker (polyDegQuot K m w p) = (LinearMap.range (koszulSubDiff K m w p 1 le_rfl hp.pos)).map eZ.toLinearMap := by rw [hker_quot, LinearMap.range_comp]
  let e0 := (Submodule.equivMapOfInjective eZ.toLinearMap eZ.injective _).trans (LinearEquiv.ofEq _ _ hker_q_eq.symm)
  have he0_map : ∀ x, e0 (LinearMap.restrict (koszulSubAct K uQ uA p 0) hinv_r1 x) = LinearMap.restrict (polyDegAct K uQ p) hker_q (e0 x) := fun x ↦ Subtype.ext <| by
    change eZ (koszulSubAct K uQ uA p 0 x.1) = polyDegAct K uQ p (eZ x.1)
    induction x.1 using TensorProduct.inductionOn with
    | tmul f ω =>
      simp only [eZ, koszulSubAct, koszulSubZeroEquiv, TensorProduct.map_tmul, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.rid_tmul, map_smul]
      rw [show exteriorPower.zeroEquiv K (Fin m → K) (exteriorPower.map 0 uA ω) = exteriorPower.zeroEquiv K (Fin m → K) ω from LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality uA) ω]; rfl
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [← blockCount_conj _ _ e0 he0_map c]
  exact (by rintro _ rfl _ _ _ h; exact h : ∀ {b1 : ℕ} (_ : b1 = 1) h1 h2 hinv1,
    blockCount (LinearMap.restrict (koszulSubAct K uQ uA p (b1 - 1)) hinv1) c = _ → blockCount (LinearMap.restrict (koszulSubAct K uQ uA p 0) hinv_r1) c = _)
    (by have := hp.pos; omega) _ _ _ (hind (p - 1) le_rfl c hc1 hcq)

private theorem symP_jordanBlock_split_core (p : ℕ) [Fact p.Prime] [CharP K p]
    {N w : ℕ} (hN : 1 ≤ N) (hw_lo : p ^ N / p ≤ w) (hw_hi : w ≤ p ^ N) :
    let q := p ^ N; let u := jordanBlock K w
    let hcast_w : (w - q / p) + (q / p) = w := Nat.sub_add_cancel hw_lo
    let eCastW : (Fin ((w - q / p) + (q / p)) → K) ≃ₗ[K] (Fin w → K) := LinearEquiv.funCongrLeft K K (finCongr hcast_w.symm)
    ∃ (ψ : PolyDeg K (Fin w) p →ₗ[K] (Fin (q / p) → K)) (sec : (Fin (q / p) → K) →ₗ[K] PolyDeg K (Fin w) p)
      (hker_inv : ∀ x ∈ LinearMap.ker ψ, polyDegAct K u p x ∈ LinearMap.ker ψ),
      (∀ x, ψ (polyDegAct K u p x) = jordanBlock K (q / p) (ψ x)) ∧
      (∀ v, sec (jordanBlock K (q / p) v) = polyDegAct K u p (sec v)) ∧ (∀ v, ψ (sec v) = v) ∧
      (∀ v, ψ (frobEmbAux K w p v) = quotProj K (w - q / p) (q / p) (eCastW.symm v)) ∧
      (∀ c, 1 ≤ c → c < q → blockCount (LinearMap.restrict (polyDegAct K u p) hker_inv) c =
        if Even (p - 1) then blockCount (extMap p (jordanBlock K (q - w))) (q - c) else blockCount (extMap p (jordanBlock K (q - w))) c) := by
  intro q u hcast_w eCastW
  have hp : p.Prime := Fact.out; have hq_pos : 0 < q := pow_pos hp.pos N
  have hqp_eq : q / p = p ^ (N - 1) := by change p ^ N / p = p ^ (N - 1); conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]; exact Nat.mul_div_cancel _ hp.pos
  have hqp_pos : 0 < q / p := by rw [hqp_eq]; exact pow_pos hp.pos (N - 1)
  have hqp_pow1 : (jordanBlock K (q / p)) ^ (q / p) = 1 := by rw [hqp_eq]; exact jordanBlock_pow_prime_pow p le_rfl
  have hfrob0_ne : frobEmbAux K (q / p) p (Pi.single ⟨0, hqp_pos⟩ (1 : K)) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun f : PolyDeg K (Fin (q / p)) p ↦ f.1.coeff (Finsupp.single ⟨0, hqp_pos⟩ p)) h0
    rw [frobEmbAux_single, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hv; simp at hv
  obtain ⟨σ, hσ_map, hσ_ret⟩ := exists_equivariant_retraction_of_free hqp_pos
    (by rw [hqp_eq]; exact polyDegAct_jordanBlock_sub_one_pow p le_rfl p) (frobEmbAux K (q / p) p) (frobEmbAux_equivariant p (q / p)) hfrob0_ne
  let castPoly : ∀ {a b : ℕ}, a = b → PolyDeg K (Fin a) p ≃ₗ[K] PolyDeg K (Fin b) p := by rintro a _ rfl; exact LinearEquiv.refl K _
  let castAlg : ∀ {a b : ℕ}, a = b → MvPolynomial (Fin a) K →ₐ[K] MvPolynomial (Fin b) K := by rintro a _ rfl; exact AlgHom.id K _
  let ρ : PolyDeg K (Fin w) p →ₗ[K] PolyDeg K (Fin (q / p)) p := (polyDegQuot K (w - q / p) (q / p) p).comp (castPoly hcast_w.symm).toLinearMap
  have hρ_map : ∀ x, ρ (polyDegAct K u p x) = polyDegAct K (jordanBlock K (q / p)) p (ρ x) :=
    (by rintro _ rfl x; exact (koszulSub_exact K hp.pos _ _ _ (jordanBlock_blockTriangular _ _).1 (jordanBlock_blockTriangular _ _).2).2.1 x :
      ∀ {w'} (hw' : (w - q / p) + q / p = w') x, polyDegQuot K (w - q / p) (q / p) p (castPoly hw'.symm (polyDegAct K (jordanBlock K w') p x)) =
        polyDegAct K (jordanBlock K (q / p)) p (polyDegQuot K (w - q / p) (q / p) p (castPoly hw'.symm x))) hcast_w
  let ψ : PolyDeg K (Fin w) p →ₗ[K] (Fin (q / p) → K) := σ.comp ρ
  have hψ_map : ∀ x, ψ (polyDegAct K u p x) = jordanBlock K (q / p) (ψ x) := fun x ↦ by change σ (ρ _) = _; rw [hρ_map, hσ_map]
  have hψ_frob : ∀ v, ψ (frobEmbAux K w p v) = quotProj K (w - q / p) (q / p) (eCastW.symm v) :=
    (by rintro _ rfl v
        have hqf : polyDegQuot K (w - q / p) (q / p) p (frobEmbAux K ((w - q / p) + q / p) p v) = frobEmbAux K (q / p) p (quotProj K (w - q / p) (q / p) v) := Subtype.ext <| by
          change polyQuotAlgHom K (w - q / p) (q / p) (∑ i, v i • MvPolynomial.X i ^ p) = ∑ j, v ⟨(w - q / p) + j.1, by omega⟩ • MvPolynomial.X j ^ p
          rw [map_sum, Fin.sum_univ_add, Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, map_pow, polyQuotAlgHom_X, dif_neg (Nat.not_le_of_lt i.2), zero_pow hp.ne_zero, smul_zero], zero_add]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_pow, polyQuotAlgHom_X, dif_pos (Nat.le_add_right _ _)]; congr 2; exact Fin.ext (by simp [Fin.natAdd])
        change σ (polyDegQuot K (w - q / p) (q / p) p (frobEmbAux K _ p v)) = _; rw [hqf, hσ_ret]; rfl :
      ∀ {w'} (hw' : (w - q / p) + q / p = w') v, σ (polyDegQuot K (w - q / p) (q / p) p (castPoly hw'.symm (frobEmbAux K w' p v))) =
        quotProj K (w - q / p) (q / p) ((LinearEquiv.funCongrLeft K K (finCongr hw'.symm)).symm v)) hcast_w
  have hcast_q : (q - w) + w = q := Nat.sub_add_cancel hw_hi
  let π₀ : PolyDeg K (Fin q) p →ₗ[K] PolyDeg K (Fin w) p := (polyDegQuot K (q - w) w p).comp (castPoly hcast_q.symm).toLinearMap
  have hπ₀_map : ∀ x, π₀ (polyDegAct K (jordanBlock K q) p x) = polyDegAct K u p (π₀ x) :=
    (by rintro _ rfl x; exact (koszulSub_exact K hp.pos _ _ _ (jordanBlock_blockTriangular _ _).1 (jordanBlock_blockTriangular _ _).2).2.1 x :
      ∀ {q'} (hq' : (q - w) + w = q') x, polyDegQuot K (q - w) w p (castPoly hq'.symm (polyDegAct K (jordanBlock K q') p x)) =
        polyDegAct K u p (polyDegQuot K (q - w) w p (castPoly hq'.symm x))) hcast_q
  have hπ₀_surj : Function.Surjective π₀ :=
    (by rintro _ rfl; exact (koszulSub_exact K hp.pos _ _ _ (jordanBlock_blockTriangular _ _).1 (jordanBlock_blockTriangular _ _).2).2.2.1 :
      ∀ {q'} (hq' : (q - w) + w = q'), Function.Surjective ((polyDegQuot K (q - w) w p).comp (castPoly hq'.symm).toLinearMap)) hcast_q
  obtain ⟨_, F, _, _, _, fF, eQ, heQ_map, hfF_pow, hfF_free, hgen⟩ := polyDeg_prime_pow_deg_p_aux (K := K) p hN
  let ι₀ : (Fin (q / p) → K) →ₗ[K] PolyDeg K (Fin q) p := eQ.symm.toLinearMap.comp (LinearMap.inl K (Fin (q / p) → K) F)
  have hι₀_map : ∀ v, ι₀ (jordanBlock K (q / p) v) = polyDegAct K (jordanBlock K q) p (ι₀ v) := fun v ↦ eQ.injective <| by
    change eQ (eQ.symm (jordanBlock K (q / p) v, 0)) = eQ (polyDegAct K (jordanBlock K q) p (eQ.symm (v, 0)))
    rw [eQ.apply_symm_apply, heQ_map, eQ.apply_symm_apply]; simp [LinearMap.prodMap_apply]
  let sec : (Fin (q / p) → K) →ₗ[K] PolyDeg K (Fin w) p := π₀.comp ι₀
  have hsec_map : ∀ v, sec (jordanBlock K (q / p) v) = polyDegAct K u p (sec v) := fun v ↦ by change π₀ (ι₀ _) = _; rw [hι₀_map, hπ₀_map]
  have hψ_sec : ∀ v, ψ (sec v) = v := by
    let eLast : Fin (q / p) := ⟨q / p - 1, by omega⟩
    let φ : MvPolynomial (Fin q) K →ₐ[K] MvPolynomial (Fin (q / p)) K :=
      (polyQuotAlgHom K (w - q / p) (q / p)).comp ((castAlg hcast_w.symm).comp ((polyQuotAlgHom K (q - w) w).comp (castAlg hcast_q.symm)))
    have hφ_val : ∀ x : PolyDeg K (Fin q) p, (ρ (π₀ x)).1 = φ x.1 := fun x ↦ by
      have h1 : ∀ {q'} (hq' : (q - w) + w = q') (y : PolyDeg K (Fin q') p), (polyDegQuot K (q - w) w p (castPoly hq'.symm y)).1 = polyQuotAlgHom K (q - w) w (castAlg hq'.symm y.1) := by rintro _ rfl _; rfl
      have h2 : ∀ {w'} (hw' : (w - q / p) + q / p = w') (y : PolyDeg K (Fin w') p), (polyDegQuot K (w - q / p) (q / p) p (castPoly hw'.symm y)).1 = polyQuotAlgHom K (w - q / p) (q / p) (castAlg hw'.symm y.1) := by rintro _ rfl _; rfl
      change (polyDegQuot K (w - q / p) (q / p) p (castPoly hcast_w.symm (polyDegQuot K (q - w) w p (castPoly hcast_q.symm x)))).1 = _; rw [h2 hcast_w, h1 hcast_q]; rfl
    have hφ_comm : ∀ g, φ (polyAct K (jordanBlock K q) g) = polyAct K (jordanBlock K (q / p)) (φ g) := fun g ↦ by
      have h1 : ∀ {q'} (hq' : (q - w) + w = q') y, polyQuotAlgHom K (q - w) w (castAlg hq'.symm (polyAct K (jordanBlock K q') y)) = polyAct K u (polyQuotAlgHom K (q - w) w (castAlg hq'.symm y)) := by rintro _ rfl y; exact polyQuotAlgHom_comm (q - w) w y
      have h2 : ∀ {w'} (hw' : (w - q / p) + q / p = w') y, polyQuotAlgHom K (w - q / p) (q / p) (castAlg hw'.symm (polyAct K (jordanBlock K w') y)) = polyAct K (jordanBlock K (q / p)) (polyQuotAlgHom K (w - q / p) (q / p) (castAlg hw'.symm y)) := by rintro _ rfl y; exact polyQuotAlgHom_comm (w - q / p) (q / p) y
      change polyQuotAlgHom K (w - q / p) (q / p) (castAlg hcast_w.symm (polyQuotAlgHom K (q - w) w (castAlg hcast_q.symm (polyAct K (jordanBlock K q) g)))) = _; rw [h1 hcast_q, h2 hcast_w]; rfl
    have hφ_pow : ∀ k g, φ (polyAct K (jordanBlock K q ^ k) g) = polyAct K (jordanBlock K (q / p) ^ k) (φ g) := fun k ↦ by
      induction k with | zero => intro g; rw [pow_zero, pow_zero, polyAct_one, polyAct_one] | succ k ih => intro g; rw [pow_succ', pow_succ', polyAct_mul, polyAct_mul, hφ_comm, ih]
    have hφ_Xlast : φ (MvPolynomial.X ⟨q - 1, by omega⟩) = MvPolynomial.X eLast := by
      have h1 : ∀ {q'} (hq' : (q - w) + w = q') (_ : 0 < q'), polyQuotAlgHom K (q - w) w (castAlg hq'.symm (MvPolynomial.X ⟨q' - 1, by omega⟩)) = MvPolynomial.X ⟨w - 1, by omega⟩ := by
        rintro _ rfl _; rw [show castAlg rfl = AlgHom.id K _ from rfl, AlgHom.id_apply, polyQuotAlgHom_X, dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      have h2 : ∀ {w'} (hw' : (w - q / p) + q / p = w') (_ : 0 < w'), polyQuotAlgHom K (w - q / p) (q / p) (castAlg hw'.symm (MvPolynomial.X ⟨w' - 1, by omega⟩)) = MvPolynomial.X eLast := by
        rintro _ rfl _; rw [show castAlg rfl = AlgHom.id K _ from rfl, AlgHom.id_apply, polyQuotAlgHom_X, dif_pos (by omega)]; congr 1; exact Fin.ext (by dsimp [eLast]; omega)
      change polyQuotAlgHom K (w - q / p) (q / p) (castAlg hcast_w.symm (polyQuotAlgHom K (q - w) w (castAlg hcast_q.symm (MvPolynomial.X ⟨q - 1, by omega⟩)))) = _; rw [h1 hcast_q hq_pos, h2 hcast_w (by omega)]
    have hgen_eq : ψ (sec (Pi.single eLast 1)) = Pi.single eLast 1 := by
      have hρ_gen : ρ (sec (Pi.single eLast 1)) = frobEmbAux K (q / p) p (Pi.single eLast 1) := Subtype.ext <| by
        change (ρ (π₀ (ι₀ (Pi.single eLast 1)))).1 = _; rw [hφ_val, hgen, map_prod, frobEmbAux_single]
        rw [Finset.prod_congr rfl fun i _ ↦ by rw [hφ_pow, hφ_Xlast, mul_comm, pow_mul, hqp_pow1, one_pow, polyAct_one]]; simp
      change σ (ρ (sec (Pi.single eLast 1))) = _; rw [hρ_gen, hσ_ret]
    exact LinearMap.congr_fun ((Pi.basisFun K (Fin (q / p))).ext fun j ↦ by
      have hj : (shift K (q / p) ^ (q / p - 1 - j.1)) (Pi.single eLast (1 : K)) = Pi.single j 1 := by
        rw [shift_pow_single, dif_pos (by dsimp [eLast]; omega)]; congr 1; exact Fin.ext (by dsimp [eLast]; omega)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.basisFun_apply]
      rw [← hj, ← jordanBlock_sub_one K (q / p), intertwine_sub_one_pow (ψ.comp sec) (fun v ↦ by simp only [LinearMap.comp_apply, hsec_map, hψ_map]), LinearMap.comp_apply, hgen_eq]) v
  have hker_inv : ∀ x ∈ LinearMap.ker ψ, polyDegAct K u p x ∈ LinearMap.ker ψ := fun x hx ↦ by rw [LinearMap.mem_ker, hψ_map, LinearMap.mem_ker.mp hx, map_zero]
  refine ⟨ψ, sec, hker_inv, hψ_map, hsec_map, hψ_sec, hψ_frob, ?_⟩
  let uq := jordanBlock K q; let ψq := ψ.comp π₀
  have hψq_map : ∀ x, ψq (polyDegAct K uq p x) = jordanBlock K (q / p) (ψq x) := fun x ↦ by change ψ (π₀ _) = _; rw [hπ₀_map, hψ_map]
  have hkerψq_inv : ∀ x ∈ LinearMap.ker ψq, polyDegAct K uq p x ∈ LinearMap.ker ψq := fun x hx ↦ by rw [LinearMap.mem_ker, hψq_map, LinearMap.mem_ker.mp hx, map_zero]
  let fKerψq := LinearMap.restrict (polyDegAct K uq p) hkerψq_inv
  let gF : F ≃ₗ[K] LinearMap.ker ψq :=
    { toFun := fun x ↦ ⟨eQ.symm (0, x) - ι₀ (ψq (eQ.symm (0, x))), by rw [LinearMap.mem_ker, map_sub, show ψq (ι₀ _) = _ from hψ_sec _, sub_self]⟩
      invFun := fun y ↦ (eQ y.1).2
      map_add' := fun _ _ ↦ Subtype.ext (by simp only [Prod.mk_add_mk, zero_add, map_add]; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp only [Prod.smul_mk, smul_zero, map_smul, smul_sub]; rfl)
      left_inv := fun x ↦ by change (eQ (eQ.symm (0, x) - eQ.symm (ψq (eQ.symm (0, x)), 0))).2 = x; rw [map_sub, eQ.apply_symm_apply, eQ.apply_symm_apply]; simp
      right_inv := fun y ↦ Subtype.ext <| by
        have h0 : ψq y.1 = 0 := LinearMap.mem_ker.mp y.2
        have hz : y.1 = ι₀ (eQ y.1).1 + eQ.symm (0, (eQ y.1).2) := eQ.injective (by rw [map_add, eQ.apply_symm_apply, eQ.apply_symm_apply]; ext <;> simp)
        have h1 : (eQ y.1).1 = -ψq (eQ.symm (0, (eQ y.1).2)) := eq_neg_of_add_eq_zero_left (by rw [← h0, hz, map_add, show ψq (ι₀ _) = _ from hψ_sec _])
        change eQ.symm (0, (eQ y.1).2) - ι₀ (ψq (eQ.symm (0, (eQ y.1).2))) = y.1; rw [hz, h1, map_neg]; abel }
  have hgF_map : ∀ x, gF (fF x) = fKerψq (gF x) := fun x ↦ Subtype.ext <| by
    have h0 : eQ.symm (0, fF x) = polyDegAct K uq p (eQ.symm (0, x)) := eQ.injective (by rw [eQ.apply_symm_apply, heQ_map, eQ.apply_symm_apply]; simp [LinearMap.prodMap_apply])
    change eQ.symm (0, fF x) - ι₀ (ψq (eQ.symm (0, fF x))) = polyDegAct K uq p (eQ.symm (0, x) - ι₀ (ψq (eQ.symm (0, x))))
    rw [map_sub, h0, ← hι₀_map, ← hψq_map, h0]
  have hfKerψq_pow : (fKerψq - 1) ^ q = 0 := LinearMap.ext fun y ↦ by obtain ⟨x, rfl⟩ := gF.surjective y; rw [← pow_sub_one_conj gF hgF_map q x, hfF_pow]; simp
  have hfKerψq_free : ∀ c, c ≠ q → blockCount fKerψq c = 0 := fun c hcq ↦ by rw [← blockCount_conj fF fKerψq gF hgF_map c]; exact hfF_free c hcq
  have hkerπ₀_inv : ∀ x ∈ LinearMap.ker π₀, polyDegAct K uq p x ∈ LinearMap.ker π₀ := fun x hx ↦ by rw [LinearMap.mem_ker, hπ₀_map, LinearMap.mem_ker.mp hx, map_zero]
  let ιK : LinearMap.ker π₀ →ₗ[K] LinearMap.ker ψq := { toFun := fun x ↦ ⟨x.1, by rw [LinearMap.mem_ker]; change ψ (π₀ x.1) = 0; rw [LinearMap.mem_ker.mp x.2, map_zero]⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let πK : LinearMap.ker ψq →ₗ[K] LinearMap.ker ψ := { toFun := fun y ↦ ⟨π₀ y.1, LinearMap.mem_ker.mp y.2⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add π₀ _ _), map_smul' := fun _ _ ↦ Subtype.ext (map_smul π₀ _ _) }
  have hhs := heller_shift_blockCount (fA := LinearMap.restrict (polyDegAct K uq p) hkerπ₀_inv) (fF := fKerψq) (fB := LinearMap.restrict (polyDegAct K u p) hker_inv)
    ιK πK (fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
    (fun y ↦ let ⟨z, hz⟩ := hπ₀_surj y.1; ⟨⟨z, by rw [LinearMap.mem_ker]; change ψ (π₀ z) = 0; rw [hz]; exact LinearMap.mem_ker.mp y.2⟩, Subtype.ext hz⟩)
    (by ext z; exact ⟨fun ⟨x, hx⟩ ↦ Subtype.ext (hx ▸ LinearMap.mem_ker.mp x.2), fun hk ↦ ⟨⟨z.1, congrArg Subtype.val hk⟩, rfl⟩⟩)
    (fun _ ↦ rfl) (fun y ↦ Subtype.ext (hπ₀_map y.1)) hfKerψq_pow hfKerψq_free
  intro c hc1 hcq; rw [hhs.2 c hc1 hcq]
  have hkbc : blockCount (LinearMap.restrict (polyDegAct K uq p) hkerπ₀_inv) (q - c) =
      if Even (p - 1) then blockCount (extMap p (jordanBlock K (q - w))) (q - c) else blockCount (extMap p (jordanBlock K (q - w))) (q - (q - c)) :=
    (by rintro _ rfl hNq hinv'; exact koszulSub_blockCount_of_free p hNq hinv' (by omega) (by omega) :
      ∀ {q'} (hq' : (q - w) + w = q') (_ : q' = p ^ N) (hinv' : ∀ x ∈ LinearMap.ker ((polyDegQuot K (q - w) w p).comp (castPoly hq'.symm).toLinearMap),
          polyDegAct K (jordanBlock K q') p x ∈ LinearMap.ker ((polyDegQuot K (q - w) w p).comp (castPoly hq'.symm).toLinearMap)),
        blockCount (LinearMap.restrict (polyDegAct K (jordanBlock K q') p) hinv') (q - c) =
          if Even (p - 1) then blockCount (extMap p (jordanBlock K (q - w))) (q - c) else blockCount (extMap p (jordanBlock K (q - w))) (q - (q - c))) hcast_q rfl hkerπ₀_inv
  rwa [Nat.sub_sub_self hcq.le] at hkbc

end KoszulAndSymondsCore

/-! ### Private Helpers: Integral Forward Differences & Integral Shift Algebra -/

section IntegralLiftingHelpers

private def fwdDiff (r : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ) * g j

private lemma fwdDiff_succ (r : ℕ) (g : ℕ → ℤ) : fwdDiff (r + 1) g = fwdDiff r (fun j ↦ g (j + 1)) - fwdDiff r g := by
  unfold fwdDiff; rw [Finset.sum_range_succ']
  have h0 : (-1 : ℤ) ^ (r + 1 - 0) * (Nat.choose (r + 1) 0 : ℤ) * g 0 = -((-1 : ℤ) ^ (r - 0) * (Nat.choose r 0 : ℤ) * g 0) := by simp [pow_succ]
  have hsplit : (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r + 1 - (k + 1)) * (Nat.choose (r + 1) (k + 1) : ℤ) * g (k + 1)) =
      (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) * g (k + 1)) +
      (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - k) * (Nat.choose r (k + 1) : ℤ) * g (k + 1)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
  have hshift : (∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - k) * (Nat.choose r (k + 1) : ℤ) * g (k + 1)) =
      -(∑ k ∈ Finset.range r, (-1 : ℤ) ^ (r - (k + 1)) * (Nat.choose r (k + 1) : ℤ) * g (k + 1)) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]; simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [show r - k = (r - (k + 1)) + 1 by have := Finset.mem_range.mp hk; omega, pow_succ]; ring
  rw [h0, hsplit, hshift, Finset.sum_range_succ' (fun j ↦ (-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ) * g j) r]; ring

private lemma fwdDiff_add (r : ℕ) (g₁ g₂ : ℕ → ℤ) : fwdDiff r (fun j ↦ g₁ j + g₂ j) = fwdDiff r g₁ + fwdDiff r g₂ := by
  unfold fwdDiff; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fwdDiff_mul_left (r : ℕ) (c : ℤ) (g : ℕ → ℤ) : fwdDiff r (fun j ↦ c * g j) = c * fwdDiff r g := by
  unfold fwdDiff; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (r : ℕ) (g : ι → ℕ → ℤ) :
    fwdDiff r (fun j ↦ ∑ i ∈ s, g i j) = ∑ i ∈ s, fwdDiff r (g i) := by
  classical; induction s using Finset.induction_on with | empty => simp [fwdDiff] | insert a t ha ih => simp only [Finset.sum_insert ha]; rw [fwdDiff_add, ih]

private lemma fwdDiff_pow_both (r : ℕ) :
    (∀ n < r, fwdDiff r (fun j ↦ (j : ℤ) ^ n) = 0) ∧ fwdDiff r (fun j ↦ (j : ℤ) ^ r) = (r.factorial : ℤ) := by
  induction r with
  | zero => exact ⟨fun _ hn ↦ by omega, by simp [fwdDiff]⟩
  | succ r ih =>
    have hstep : ∀ n, fwdDiff (r + 1) (fun j ↦ (j : ℤ) ^ n) = ∑ k ∈ Finset.range n, (Nat.choose n k : ℤ) * fwdDiff r (fun j ↦ (j : ℤ) ^ k) := fun n ↦ by
      rw [fwdDiff_succ, show fwdDiff r (fun j ↦ ((j + 1 : ℕ) : ℤ) ^ n) - fwdDiff r (fun j ↦ (j : ℤ) ^ n) =
        fwdDiff r (fun j ↦ ((j + 1 : ℕ) : ℤ) ^ n - (j : ℤ) ^ n) by unfold fwdDiff; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      have hdiff : ∀ j : ℕ, ((j + 1 : ℕ) : ℤ) ^ n - (j : ℤ) ^ n = ∑ k ∈ Finset.range n, (Nat.choose n k : ℤ) * (j : ℤ) ^ k := fun j ↦ by
        rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]; simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hdiff, fwdDiff_sum, fwdDiff_mul_left]
    refine ⟨fun n hn ↦ by rw [hstep n]; exact Finset.sum_eq_zero fun k hk ↦ by rw [ih.1 k (by have := Finset.mem_range.mp hk; omega), mul_zero], ?_⟩
    rw [hstep (r + 1), Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by rw [ih.1 k (by have := Finset.mem_range.mp hk; omega), mul_zero],
      zero_add, ih.2, Nat.choose_succ_self_right, Nat.factorial_succ]; push_cast; ring

private lemma fwdDiff_choose_pow_props (p b r : ℕ) :
    (p * b < r → fwdDiff r (fun j ↦ (Nat.choose j b : ℤ) ^ p) = 0) ∧
    (p * b = r → ((b.factorial : ℤ) ^ p) * fwdDiff r (fun j ↦ (Nat.choose j b : ℤ) ^ p) = (r.factorial : ℤ)) := by
  have hP_eval : ∀ (m j : ℕ), (∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (k : ℤ))).eval (j : ℤ) = (m.factorial : ℤ) * (Nat.choose j m : ℤ) := fun m j ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ]
      by_cases hjm : m ≤ j
      · rw [Nat.cast_mul, Nat.cast_sub hjm]; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), mul_zero, Nat.cast_zero, zero_mul]
  let P : Polynomial ℤ := ∏ k ∈ Finset.range b, (Polynomial.X - Polynomial.C (k : ℤ))
  have hP_m : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQ_m : (P ^ p).Monic := hP_m.pow p
  have hQ_deg : (P ^ p).natDegree = p * b := by rw [hP_m.natDegree_pow, Polynomial.natDegree_prod_of_monic fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp [Polynomial.natDegree_X_sub_C]
  have hQ_eval : ∀ j : ℕ, ((b.factorial : ℤ) ^ p) * (Nat.choose j b : ℤ) ^ p = (j : ℤ) ^ (p * b) + ∑ k ∈ Finset.range (p * b), (P ^ p).coeff k * (j : ℤ) ^ k := fun j ↦ by
    rw [← mul_pow, ← hP_eval b j, ← Polynomial.eval_pow, Polynomial.eval_eq_sum_range, hQ_deg, Finset.sum_range_succ, show (P ^ p).coeff (p * b) = 1 from hQ_deg ▸ hQ_m.coeff_natDegree, one_mul, add_comm]
  have hmul : ((b.factorial : ℤ) ^ p) * fwdDiff r (fun j ↦ (Nat.choose j b : ℤ) ^ p) =
      fwdDiff r (fun j ↦ (j : ℤ) ^ (p * b)) + ∑ k ∈ Finset.range (p * b), (P ^ p).coeff k * fwdDiff r (fun j ↦ (j : ℤ) ^ k) := by
    rw [← fwdDiff_mul_left, show (fun j ↦ (b.factorial : ℤ) ^ p * (Nat.choose j b : ℤ) ^ p) = _ from funext hQ_eval, fwdDiff_add, fwdDiff_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ fwdDiff_mul_left r ((P ^ p).coeff k) _
  refine ⟨fun hlt ↦ (mul_eq_zero.mp ?_).resolve_left (by positivity), fun heq ↦ ?_⟩
  · rw [hmul, (fwdDiff_pow_both r).1 (p * b) hlt, zero_add]; exact Finset.sum_eq_zero fun k hk ↦ by rw [(fwdDiff_pow_both r).1 k (lt_trans (Finset.mem_range.mp hk) hlt), mul_zero]
  · rw [hmul, heq, (fwdDiff_pow_both r).2, Finset.sum_eq_zero fun k hk ↦ by rw [(fwdDiff_pow_both r).1 k (Finset.mem_range.mp hk), mul_zero], add_zero]

private lemma fwdDiff_prime_pow_v_p_one (p : ℕ) [Fact p.Prime] {N : ℕ} (hN : 1 ≤ N) :
    let q := p ^ N; let m0 := q / p
    ∃ c₀ : ℕ, fwdDiff q (fun j ↦ (Nat.choose j m0 : ℤ) ^ p) = (p : ℤ) * (c₀ : ℤ) ∧ (c₀ : ZMod p) ≠ 0 := by
  intro q m0; have hp : p.Prime := Fact.out
  have hm0_eq : m0 = p ^ (N - 1) := by dsimp [m0, q]; rw [show p ^ N = p * p ^ (N - 1) by rw [← pow_succ', Nat.sub_add_cancel hN], Nat.mul_div_cancel_left _ hp.pos]
  have hq_eq : q = p * m0 := by dsimp [q]; rw [hm0_eq, ← pow_succ', Nat.sub_add_cancel hN]
  have hleg : ∀ k, (p - 1) * padicValNat p (p ^ k).factorial = p ^ k - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', padicValNat_factorial_mul, mul_add, ih, Nat.sub_mul, one_mul]
      have : 1 ≤ p ^ k := pow_pos hp.pos k; have : p ^ k ≤ p * p ^ k := Nat.le_mul_of_pos_left _ hp.pos; omega
  have hvp : padicValNat p q.factorial = p * padicValNat p m0.factorial + 1 := by
    have h1 := hleg N; have h2 := hleg (N - 1); rw [← hm0_eq] at h2
    have h3 : (p - 1) * padicValNat p q.factorial = (p - 1) * (p * padicValNat p m0.factorial + 1) := by
      rw [h1, mul_add, mul_one, mul_left_comm, h2, Nat.mul_sub_left_distrib, mul_one, ← hq_eq]
      have : 1 ≤ m0 := by rw [hm0_eq]; exact pow_pos hp.pos _
      have : m0 ≤ p * m0 := Nat.le_mul_of_pos_left m0 hp.pos; omega
    exact Nat.eq_of_mul_eq_mul_left (by have := hp.two_le; omega) h3
  set d := fwdDiff q (fun j ↦ (Nat.choose j m0 : ℤ) ^ p)
  have hmul := (fwdDiff_choose_pow_props p m0 q).2 hq_eq.symm
  have hd_pos : 0 < d := pos_of_mul_pos_right (hmul.symm ▸ (by positivity : (0 : ℤ) < q.factorial)) (by positivity)
  have hd_nat : m0.factorial ^ p * d.toNat = q.factorial := Int.ofNat.inj <| by push_cast; rw [Int.toNat_of_nonneg hd_pos.le]; exact hmul
  have hd_ne : d.toNat ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd_nat; exact Nat.factorial_ne_zero q hd_nat.symm
  have hvd : padicValNat p d.toNat = 1 := by
    have hv := congrArg (padicValNat p) hd_nat; rw [padicValNat.mul (pow_ne_zero p (Nat.factorial_ne_zero m0)) hd_ne, padicValNat.pow, hvp] at hv; omega
  have hp_dvd : p ∣ d.toNat := dvd_of_one_le_padicValNat hvd.ge
  refine ⟨d.toNat / p, by rw [← Nat.cast_mul, Nat.mul_div_cancel' hp_dvd, Int.toNat_of_nonneg hd_pos.le], fun h0 ↦ ?_⟩
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ p).mp h0
  exact pow_succ_padicValNat_not_dvd hd_ne (hvd.symm ▸ ⟨k, by rw [sq, mul_assoc, ← hk, Nat.mul_div_cancel' hp_dvd]⟩)

private lemma coeff_X_add_one_pow (p n k : ℕ) : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ n).coeff k = (Nat.choose n k : ZMod p) := by
  rw [add_pow, Polynomial.finsetSum_coeff, Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow], Finset.sum_ite_eq]
  by_cases hk : k ≤ n <;> [simp [Finset.mem_range, hk]; rw [if_neg (by simp [Finset.mem_range]; omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]]

private lemma choose_add_prime_pow_zmod (p : ℕ) [Fact p.Prime] (e j b : ℕ) (hb : b < p ^ e) :
    (Nat.choose (j + p ^ e) b : ZMod p) = (Nat.choose j b : ZMod p) := by
  have hc := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff b) (by rw [pow_add, add_pow_char_pow, one_pow] : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (j + p ^ e) = (Polynomial.X + 1) ^ j * (Polynomial.X ^ (p ^ e) + 1))
  rwa [coeff_X_add_one_pow, mul_add, mul_one, Polynomial.coeff_add, coeff_X_add_one_pow, Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr hb), zero_add] at hc

private lemma fwdDiff_dvd_of_periodic (p : ℕ) [Fact p.Prime] (e : ℕ) {g : ℕ → ℤ}
    (hper : ∀ j, (g (j + p ^ e) : ZMod p) = (g j : ZMod p)) {r : ℕ} (hr : p ^ e ≤ r) : (p : ℤ) ∣ fwdDiff r g := by
  have hbase : ∀ h : ℕ → ℤ, (∀ j, (h (j + p ^ e) : ZMod p) = (h j : ZMod p)) → (p : ℤ) ∣ fwdDiff (p ^ e) h := fun h hper' ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; unfold fwdDiff; rw [Int.cast_sum]
    have hbin : ∀ j ∈ Finset.range (p ^ e + 1), (((-1 : ℤ) ^ (p ^ e - j) * (Nat.choose (p ^ e) j : ℤ) * h j : ℤ) : ZMod p) =
        if j = 0 then (-1 : ZMod p) ^ (p ^ e) * (h 0 : ZMod p) else if j = p ^ e then (h (p ^ e) : ZMod p) else 0 := fun j _ ↦ by
      push_cast; by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hje : j = p ^ e
        · subst hje; simp [hj0]
        · simp only [hj0, hje, ↓reduceIte]
          have hc := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff j) (by rw [add_pow_char_pow, one_pow] : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ e) = Polynomial.X ^ (p ^ e) + 1)
          rw [coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
          simp only [hj0, hje, ↓reduceIte, add_zero] at hc; rw [hc, mul_zero, zero_mul]
    have hpe_pos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
    rw [Finset.sum_congr rfl hbin, Finset.sum_range_succ, Finset.sum_eq_single 0 (fun k hk hk0 ↦ by simp [hk0, ne_of_lt (Finset.mem_range.mp hk)]) (fun h0 ↦ absurd (Finset.mem_range.mpr hpe_pos) h0)]
    simp only [↓reduceIte, hpe_pos.ne', show (h (p ^ e) : ZMod p) = (h 0 : ZMod p) by simpa using hper' 0]
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
    · rw [show (-1 : ZMod 2) = 1 from rfl, one_pow, one_mul, ← two_mul]; simp
    · rw [(Nat.odd_iff.mpr hodd).pow.neg_one_pow]; ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d generalizing g with
  | zero => rw [add_zero]; exact hbase g hper
  | succ d ih => rw [← add_assoc, fwdDiff_succ]; exact dvd_sub (ih fun j ↦ by simpa [show j + p ^ e + 1 = (j + 1) + p ^ e by omega] using hper (j + 1)) (ih hper)

private lemma int_orbit_sum_dvd_prime {α : Type*} (p : ℕ) [Fact p.Prime] (act : ZMod p → α → α)
    (h0 : ∀ x, act 0 x = x) (hadd : ∀ a b x, act (a + b) x = act a (act b x)) (H : α → ℤ) (hH : ∀ a x, H (act a x) = H x)
    (S : Finset α) (hinv : ∀ x ∈ S, ∀ a, act a x ∈ S) (hfree : ∀ x ∈ S, Function.Injective (fun a ↦ act a x)) : (p : ℤ) ∣ ∑ x ∈ S, H x := by
  classical
  have hmain : ∀ n (T : Finset α), T.card = n → (∀ x ∈ T, ∀ a, act a x ∈ T) → (∀ x ∈ T, Function.Injective (fun a ↦ act a x)) → (p : ℤ) ∣ ∑ x ∈ T, H x := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hTi hTf; by_cases hne : T.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne; let O := Finset.univ.image (fun a : ZMod p ↦ act a x₀)
        have hOsub : O ⊆ T := fun y hy ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp hy; ha ▸ hTi x₀ hx₀ a
        have hOcard : O.card = p := by rw [Finset.card_image_of_injective _ (hTf x₀ hx₀), Finset.card_univ, ZMod.card]
        have hOsum : ∑ y ∈ O, H y = (p : ℤ) * H x₀ := by rw [Finset.sum_image fun _ _ _ _ h ↦ hTf x₀ hx₀ h]; simp [hH]
        rw [← Finset.sum_sdiff hOsub, add_comm, hOsum]
        refine dvd_add (dvd_mul_right _ _) (ih _ (by rw [Finset.card_sdiff_of_subset hOsub, hcard, hOcard]; have := (Fact.out : p.Prime).pos; have := Finset.card_le_card hOsub; omega) (T \ O) rfl
          (fun y hy a ↦ Finset.mem_sdiff.mpr ⟨hTi y (Finset.mem_sdiff.mp hy).1 a, fun hm ↦ (Finset.mem_sdiff.mp hy).2 <|
            let ⟨b, _, hb⟩ := Finset.mem_image.mp hm
            Finset.mem_image.mpr ⟨b - a, Finset.mem_univ _, by rw [sub_eq_add_neg, add_comm, hadd, hb, ← hadd, neg_add_cancel, h0]⟩⟩)
          (fun y hy ↦ hTf y (Finset.mem_sdiff.mp hy).1))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact dvd_zero _
  exact hmain S.card S rfl hinv hfree

private noncomputable def intShiftAlg (w : ℕ) : MvPolynomial (Fin w) ℤ →ₐ[ℤ] MvPolynomial (Fin w) ℤ :=
  MvPolynomial.aeval fun i : Fin w ↦ MvPolynomial.X i + if h : 0 < i.1 then MvPolynomial.X ⟨i.1 - 1, by omega⟩ else 0

private noncomputable def intShiftDiff (w : ℕ) : Module.End ℤ (MvPolynomial (Fin w) ℤ) :=
  (intShiftAlg w).toLinearMap - LinearMap.id

private lemma intShiftAlg_pow_X (w j : ℕ) (s : Fin w) :
    ((intShiftAlg w).toLinearMap ^ j) (MvPolynomial.X s) = ∑ b : Fin (s.1 + 1), (Nat.choose j b.1 : ℤ) • (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ) := by
  induction j with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩ (fun b _ hb ↦ by rw [Nat.choose_eq_zero_of_lt (by have : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h); omega)]; simp) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    have hstep : ∀ b : Fin (s.1 + 1), (intShiftAlg w).toLinearMap ((Nat.choose j b.1 : ℤ) • (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ)) =
        (Nat.choose j b.1 : ℤ) • MvPolynomial.X ⟨s.1 - b.1, by omega⟩ + if h : b.1 < s.1 then (Nat.choose j b.1 : ℤ) • MvPolynomial.X ⟨s.1 - (b.1 + 1), by omega⟩ else 0 := fun b ↦ by
      rw [map_smul]; change (Nat.choose j b.1 : ℤ) • intShiftAlg w (MvPolynomial.X ⟨s.1 - b.1, by omega⟩) = _
      simp only [intShiftAlg, MvPolynomial.aeval_X, smul_add]; congr 1
      by_cases hlt : b.1 < s.1
      · simp only [hlt, show 0 < s.1 - b.1 by omega, ↓reduceDIte]; congr 2
      · simp [hlt]
    rw [Finset.sum_congr rfl fun b _ ↦ hstep b, Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := s.1)]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_castSucc, Fin.is_lt, Fin.val_zero, Nat.choose_zero_right, add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by
      simp only [Fin.val_succ, Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]

private lemma intShiftDiff_pow_X_pow_split (p : ℕ) [Fact p.Prime] (w r : ℕ) (s : Fin w) :
    ((intShiftDiff w) ^ r) ((MvPolynomial.X s : MvPolynomial (Fin w) ℤ) ^ p) =
      (∑ b : Fin (s.1 + 1), fwdDiff r (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) • (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ) ^ p) +
      (∑ f ∈ Finset.univ.filter (fun f : ZMod p → Fin (s.1 + 1) ↦ ¬ ∀ t, f t = f 0),
        fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) • (∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ))) := by
  have hneg : ∀ k (x : MvPolynomial (Fin w) ℤ), ((-1 : Module.End ℤ _) ^ k) x = (-1 : ℤ) ^ k • x := fun k ↦ by
    induction k with | zero => intro _; simp | succ k ih => intro x; rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]; simp
  have hbin : (intShiftDiff w) ^ r = ∑ j ∈ Finset.range (r + 1), ((-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ)) • ((intShiftAlg w).toLinearMap ^ j) := by
    rw [show intShiftDiff w = (intShiftAlg w).toLinearMap + (-1 : Module.End ℤ _) from sub_eq_add_neg _ _, (Commute.neg_right (Commute.one_right _)).add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ LinearMap.ext fun g ↦ by simp only [Module.End.mul_apply, hneg, Module.End.natCast_apply, LinearMap.smul_apply, map_zsmul, map_nsmul, ← natCast_zsmul, smul_smul]
  have hpow_alg : ∀ j, ((intShiftAlg w).toLinearMap ^ j) ((MvPolynomial.X s : MvPolynomial (Fin w) ℤ) ^ p) = (((intShiftAlg w).toLinearMap ^ j) (MvPolynomial.X s)) ^ p := fun j ↦ by
    have hmul : ∀ g₁ g₂, ((intShiftAlg w).toLinearMap ^ j) (g₁ * g₂) = ((intShiftAlg w).toLinearMap ^ j) g₁ * ((intShiftAlg w).toLinearMap ^ j) g₂ := by
      induction j with | zero => intro _ _; simp | succ j ih => intro g₁ g₂; simp only [pow_succ', Module.End.mul_apply, ih]; exact map_mul (intShiftAlg w) _ _
    have h1 : ((intShiftAlg w).toLinearMap ^ j) 1 = 1 := by induction j with | zero => simp | succ j ih => rw [pow_succ', Module.End.mul_apply, ih]; exact map_one (intShiftAlg w)
    induction p with | zero => simpa using h1 | succ k ihk => rw [pow_succ, pow_succ, hmul, ihk]
  have hexp : ∀ j, (((intShiftAlg w).toLinearMap ^ j) (MvPolynomial.X s)) ^ p =
      ∑ f : ZMod p → Fin (s.1 + 1), (∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) • (∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ)) := fun j ↦ by
    rw [intShiftAlg_pow_X w j s]; conv_lhs => rw [show p = (Finset.univ : Finset (ZMod p)).card by simp, ← Finset.prod_const, Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by simp_rw [zsmul_eq_mul]; rw [Finset.prod_mul_distrib]; simp
  rw [hbin, LinearMap.sum_apply]; simp_rw [LinearMap.smul_apply, hpow_alg, hexp, Finset.smul_sum]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun f _ ↦ by unfold fwdDiff; rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul],
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : ZMod p → Fin (s.1 + 1) ↦ ∀ t, f t = f 0)]
  congr 1; refine Finset.sum_nbij (fun f ↦ f 0) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ hf₁ _ hf₂ h ↦ funext fun t ↦ by rw [(Finset.mem_filter.mp hf₁).2 t, (Finset.mem_filter.mp hf₂).2 t, h])
    (fun b _ ↦ ⟨fun _ ↦ b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩), rfl⟩) fun f hf ↦ ?_
  have h1 : ∀ j, ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ) = (Nat.choose j (f 0).1 : ℤ) ^ p := fun j ↦ by rw [Finset.prod_congr rfl fun t _ ↦ by rw [(Finset.mem_filter.mp hf).2 t], Finset.prod_const, Finset.card_univ, ZMod.card]
  have h2 : ∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ) = (MvPolynomial.X ⟨s.1 - (f 0).1, by omega⟩ : MvPolynomial (Fin w) ℤ) ^ p := by
    rw [Finset.prod_congr rfl fun t _ ↦ by rw [(Finset.mem_filter.mp hf).2 t], Finset.prod_const, Finset.card_univ, ZMod.card]
  simp_rw [h1, h2]

private lemma map_intShiftDiff_pow {R : Type*} [Field R] (w r : ℕ) (g : MvPolynomial (Fin w) ℤ) :
    MvPolynomial.map (Int.castRingHom R) (((intShiftDiff w) ^ r) g) =
      ((((polyAct R (jordanBlock R w)).toLinearMap : Module.End R (MvPolynomial (Fin w) R)) - 1) ^ r) (MvPolynomial.map (Int.castRingHom R) g) := by
  have hU : ∀ f, MvPolynomial.map (Int.castRingHom R) (intShiftAlg w f) = polyAct R (jordanBlock R w) (MvPolynomial.map (Int.castRingHom R) f) :=
    RingHom.congr_fun <| MvPolynomial.ringHom_ext (fun c ↦ by simp [intShiftAlg, polyAct, polyHom]) fun i ↦ by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, intShiftAlg, MvPolynomial.aeval_X, MvPolynomial.map_X, map_add, polyAct_jordanBlock_X]; by_cases h2 : 0 < i.1 <;> simp [h2]
  induction r generalizing g with
  | zero => simp
  | succ r ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih g]; change MvPolynomial.map _ (intShiftAlg w _ - _) = _; rw [map_sub, hU]; rfl

private lemma intShiftDiff_pow_isHomogeneous (w d r : ℕ) (g : MvPolynomial (Fin w) ℤ) (hg : g.IsHomogeneous d) :
    (((intShiftDiff w) ^ r) g).IsHomogeneous d := by
  have hUhom : ∀ f : MvPolynomial (Fin w) ℤ, f.IsHomogeneous d → (intShiftAlg w f).IsHomogeneous d := fun f hf ↦ by
    rw [f.as_sum, map_sum]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
    have hp : ∀ s : Finset (Fin w), (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin w) ℤ) ^ α i) = MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (α i)) 1 := fun s ↦ by
      induction s using Finset.induction_on with | empty => simp | insert i t hit ih => rw [Finset.prod_insert hit, Finset.sum_insert hit, ih, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [show MvPolynomial.monomial α (f.coeff α) = MvPolynomial.C (f.coeff α) * ∏ i : Fin w, MvPolynomial.X i ^ α i by rw [hp Finset.univ, show ∑ i : Fin w, Finsupp.single i (α i) = α by ext i; simp, MvPolynomial.C_mul_monomial, mul_one],
      map_mul, map_prod, show intShiftAlg w (MvPolynomial.C (f.coeff α)) = MvPolynomial.C (f.coeff α) by simp [intShiftAlg],
      ← (by rw [← hf (MvPolynomial.mem_support_iff.mp hα), Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun _ ↦ by simp]; simp : ∑ i : Fin w, α i = d)]
    simpa using (MvPolynomial.isHomogeneous_C (Fin w) (f.coeff α)).mul (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun i ↦ α i) fun i _ ↦ by
      rw [map_pow, intShiftAlg, MvPolynomial.aeval_X]
      have h1 : ((MvPolynomial.X i : MvPolynomial (Fin w) ℤ) + if h : 0 < i.1 then MvPolynomial.X ⟨i.1 - 1, by omega⟩ else 0).IsHomogeneous 1 := by
        by_cases h2 : 0 < i.1 <;> [exact (MvPolynomial.isHomogeneous_X ℤ i).add (by simp only [h2, ↓reduceDIte]; exact MvPolynomial.isHomogeneous_X ℤ _);
          (simp only [h2, ↓reduceDIte, add_zero]; exact MvPolynomial.isHomogeneous_X ℤ i)]
      simpa using h1.pow (α i))
  induction r with | zero => exact hg | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact (hUhom _ ih).sub ih

private lemma intShiftDiff_nonconst_dvd_sq (p : ℕ) [Fact p.Prime] {w : ℕ} (r e : ℕ) (s : Fin w)
    (hs : s.1 < p ^ e) (hr : p ^ e ≤ r) (α : Fin w →₀ ℕ) :
    ((p : ℤ) ^ 2) ∣ (∑ f ∈ Finset.univ.filter (fun f : ZMod p → Fin (s.1 + 1) ↦ ¬ ∀ t, f t = f 0),
      fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) • (∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ))).coeff α := by
  classical
  let NC := Finset.univ.filter (fun f : ZMod p → Fin (s.1 + 1) ↦ ¬ ∀ t, f t = f 0)
  rw [MvPolynomial.coeff_sum, show (∑ f ∈ NC, (fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) •
      (∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ))).coeff α) =
      (p : ℤ) * ∑ f ∈ NC, (fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) / (p : ℤ)) *
        (∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ)).coeff α by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, ← mul_assoc]; congr 1
      exact (Int.mul_ediv_cancel' (fwdDiff_dvd_of_periodic p e (fun j ↦ by push_cast; exact Finset.prod_congr rfl fun t _ ↦ choose_add_prime_pow_zmod p e j (f t).1 (by omega)) hr)).symm, sq]
  refine mul_dvd_mul_left (p : ℤ) <| int_orbit_sum_dvd_prime p (fun d f t ↦ f (t + d))
    (fun _ ↦ funext fun _ ↦ by simp) (fun _ _ _ ↦ funext fun _ ↦ by simp [add_assoc])
    (fun f ↦ (fwdDiff r (fun j ↦ ∏ t : ZMod p, (Nat.choose j (f t).1 : ℤ)) / (p : ℤ)) *
      (∏ t : ZMod p, (MvPolynomial.X ⟨s.1 - (f t).1, by omega⟩ : MvPolynomial (Fin w) ℤ)).coeff α)
    (fun d _ ↦ congrArg₂ (· * ·) (congrArg (· / (p : ℤ)) (congrArg (fwdDiff r) (funext fun _ ↦ Fintype.prod_equiv (Equiv.addRight d) _ _ fun _ ↦ rfl)))
      (congrArg (MvPolynomial.coeff α) (Fintype.prod_equiv (Equiv.addRight d) _ _ fun _ ↦ rfl)))
    NC (fun f hf d ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hall ↦ (Finset.mem_filter.mp hf).2 fun t ↦ by
      have h1 := hall (t - d); have h2 := hall (-d); simp only [sub_add_cancel, neg_add_cancel, zero_add] at h1 h2; exact h1.trans h2.symm⟩)
    (fun f hf d₁ d₂ hd ↦ by_contra fun hne ↦ by
      have hd0 : d₁ - d₂ ≠ 0 := sub_ne_zero.mpr hne
      have hper : ∀ t, f (t + (d₁ - d₂)) = f t := fun t ↦ by have h := congrFun hd (t - d₂); simpa [show t - d₂ + d₁ = t + (d₁ - d₂) by ring] using h
      have hpern : ∀ (k : ℕ) t, f (t + (k : ZMod p) * (d₁ - d₂)) = f t := fun k ↦ by
        induction k with | zero => intro _; simp | succ k ih => intro t; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
      exact (Finset.mem_filter.mp hf).2 fun t ↦ by have h := hpern (t * (d₁ - d₂)⁻¹).val 0; rwa [zero_add, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd0, mul_one] at h)

private lemma mem_range_pow_of_unit_perturb {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {t : Module.End K M} {q m : ℕ} (htq : t ^ q = 0) {c : K} (hc : c ≠ 0) {z x : M}
    {ι : Type*} (S : Finset ι) (d : ι → K) (e : ι → ℕ) (he : ∀ i ∈ S, 1 ≤ e i)
    (hrel : (t ^ m) z = c • x + ∑ i ∈ S, d i • (t ^ e i) x) : x ∈ LinearMap.range (t ^ m) := by
  let Nop : Module.End K M := c⁻¹ • ∑ i ∈ S, d i • t ^ e i
  let B : Module.End K M := c⁻¹ • ∑ i ∈ S, d i • t ^ (e i - 1)
  have hNcomm : Commute Nop t := (Commute.sum_left _ _ _ fun i _ ↦ (Commute.pow_left (Commute.refl t) _).smul_left _).smul_left _
  have hBcomm : Commute B t := (Commute.sum_left _ _ _ fun i _ ↦ (Commute.pow_left (Commute.refl t) _).smul_left _).smul_left _
  have hNpow : Nop ^ q = 0 := by
    have hfac : Nop = t * B := by dsimp only [Nop, B]; rw [mul_smul_comm, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [mul_smul_comm, ← pow_succ', Nat.sub_add_cancel (he i hi)]
    rw [hfac, hBcomm.symm.mul_pow, htq, zero_mul]
  let invA : Module.End K M := c⁻¹ • ∑ k ∈ Finset.range q, (-Nop) ^ k
  have hinv_comm : Commute invA t := (Commute.sum_left _ _ _ fun k _ ↦ hNcomm.neg_left.pow_left k).smul_left _
  have htele : ∀ n, (∑ k ∈ Finset.range n, (-Nop) ^ k) * (1 + Nop) = 1 - (-Nop) ^ n := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, ← add_assoc, sub_add_cancel, pow_succ, mul_neg, sub_neg_eq_add]
  have hinv_mul : invA * (c • (1 + Nop)) = 1 := by dsimp only [invA]; rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, htele q, neg_pow, hNpow, mul_zero, sub_zero]
  refine ⟨invA z, ?_⟩
  rw [(LinearMap.congr_fun (hinv_comm.pow_right m).eq z).symm, hrel,
    show c • x + ∑ i ∈ S, d i • (t ^ e i) x = (c • (1 + Nop)) x by
      rw [show c • (1 + Nop) = c • 1 + ∑ i ∈ S, d i • t ^ e i by dsimp only [Nop]; rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]]; simp,
    ← Module.End.mul_apply, hinv_mul, Module.End.one_apply]

end IntegralLiftingHelpers

/-! ### Public API -/

public section

section PublicAPI

variable {K : Type*} [Field K]

/-- For `q = p^N` (`N ≥ 1`) and `1 ≤ k < p`, `S^k(J_q) = PolyDeg K (Fin q) k` is a free
`K[C_q]`-module: `(u - 1)^q = 0` and `blockCount (S^k(J_q)) c = 0` for all `c ≠ q`. -/
theorem polyDeg_jordanBlock_prime_pow_free (p : ℕ) [Fact p.Prime] [CharP K p]
    {N k : ℕ} (_hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkp : k < p) :
    ((polyDegAct K (jordanBlock K (p ^ N)) k - 1) ^ (p ^ N) = 0) ∧
    (∀ c, c ≠ p ^ N → blockCount (polyDegAct K (jordanBlock K (p ^ N)) k) c = 0) :=
  polyDeg_prime_pow_free_aux p hk1 hkp

/-- For `q = p^N` (`N ≥ 1`), `S^p(J_q) = PolyDeg K (Fin q) p` decomposes `C_q`-equivariantly as
`J_{q / p} × F` where `F` is a free `K[C_q]`-module, and the `J_{q / p}` summand is generated by
the `P`-norm of `X_{q - 1}`. -/
theorem polyDeg_jordanBlock_prime_pow_deg_p {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {N : ℕ} (hN : 1 ≤ N) :
    let q := p ^ N; let u := jordanBlock K q
    ((polyDegAct K u p - 1) ^ q = 0) ∧
    ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module K F) (_ : FiniteDimensional K F)
      (fF : Module.End K F) (e : PolyDeg K (Fin q) p ≃ₗ[K] ((Fin (q / p) → K) × F)),
      (∀ z, e (polyDegAct K u p z) = LinearMap.prodMap (jordanBlock K (q / p)) fF (e z)) ∧
      ((fF - 1) ^ q = 0) ∧ (∀ c, c ≠ q → blockCount fF c = 0) ∧
      (e.symm (Pi.single ⟨q / p - 1, by
          have hp : p.Prime := Fact.out
          have : 0 < q / p := Nat.div_pos (by simpa [q] using Nat.pow_le_pow_right hp.pos hN) hp.pos
          omega⟩ 1, 0)).1 =
        ∏ i : Fin p, polyAct K (u ^ (i.1 * (q / p))) (MvPolynomial.X ⟨q - 1, by
          have : 0 < q := pow_pos (Fact.out : p.Prime).pos N; omega⟩) :=
  polyDeg_prime_pow_deg_p_aux p hN

/-- **Exact `S^p(J_w)` for `1 ≤ w ≤ p`**: for every prime `p` (including `p = 2`), field `K` of
characteristic `p`, and `1 ≤ w ≤ p`, `S^p(J_w) ≅ J_1 ⊕ (free C_p-module)`. -/
theorem symP_jordanBlock_le_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {w : ℕ} (hw1 : 1 ≤ w) (hwp : w ≤ p) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    blockCount (polyDegAct K (jordanBlock K w) p) c = if c = 1 then 1 else 0 := by
  have h1 : p ^ 1 / p = 1 := by rw [pow_one, Nat.div_self (Fact.out : p.Prime).pos]
  obtain ⟨ψ, sec, _, hψ_map, hsec_map, hψ_sec, _, hker_bc⟩ :=
    symP_jordanBlock_split_core (K := K) p (N := 1) (w := w) le_rfl (by rw [h1]; omega) (by simpa using hwp)
  rw [blockCount_eq_add_of_retract sec ψ hψ_sec hsec_map hψ_map c, hker_bc c hc1 (by simpa using hcp), blockCount_jordanBlock K (by rw [h1]; omega), h1]
  have hL0 : ∀ j, blockCount (extMap p (jordanBlock K (p ^ 1 - w))) j = 0 := fun j ↦
    blockCount_extMap_of_finrank_lt (jordanBlock K (p ^ 1 - w)) (by rw [finrank_fin_fun, pow_one]; omega) j
  simp [hL0]

/-- **Exact Degree-`p` Symonds Isomorphism**: for every odd prime `p`, field `K` of characteristic
`p`, `N ≥ 1`, `q = p ^ N`, and `q / p ≤ w ≤ q`, every `1 ≤ c < q` satisfies
`blockCount (S^p(J_w)) c = blockCount (Λ^p(J_{q - w})) (q - c) + [c = q / p]`. -/
theorem symP_jordanBlock_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 1 ≤ N) (hw_lo : p ^ N / p ≤ w) (hw_hi : w ≤ p ^ N) {c : ℕ} (hc1 : 1 ≤ c) (hcq : c < p ^ N) :
    blockCount (polyDegAct K (jordanBlock K w) p) c =
      blockCount (extMap p (jordanBlock K (p ^ N - w))) (p ^ N - c) + if c = p ^ N / p then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hqp_pos : 0 < p ^ N / p := Nat.div_pos (by simpa using Nat.pow_le_pow_right hp.pos hN) hp.pos
  obtain ⟨ψ, sec, _, hψ_map, hsec_map, hψ_sec, _, hker_bc⟩ := symP_jordanBlock_split_core (K := K) p hN hw_lo hw_hi
  have hev : Even (p - 1) := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t, by omega⟩
  rw [blockCount_eq_add_of_retract sec ψ hψ_sec hsec_map hψ_map c, hker_bc c hc1 hcq, blockCount_jordanBlock K hqp_pos, if_pos hev, add_comm]

/-- **Frobenius submodule `J_w^(1) ⊂ S^p(J_w)`**: the `u`-stable subspace spanned by `{X_i^p}`. -/
@[expose] noncomputable abbrev frobSub (K : Type*) [Field K] (w p : ℕ) : Submodule K (PolyDeg K (Fin w) p) :=
  purePSubmodule K (Fin w) p

/-- Canonical Frobenius embedding `J_w ↪ S^p(J_w)` sending `v ↦ ∑ i, v i • X_i^p`. -/
noncomputable def frobEmb (K : Type*) [Field K] (w p : ℕ) : (Fin w → K) →ₗ[K] PolyDeg K (Fin w) p :=
  frobEmbAux K w p

@[simp] theorem frobEmb_val (K : Type*) [Field K] (w p : ℕ) (v : Fin w → K) :
    (frobEmb K w p v).1 = ∑ i : Fin w, v i • (MvPolynomial.X i : MvPolynomial (Fin w) K) ^ p := rfl

theorem frobEmb_equivariant (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (v : Fin w → K) :
    frobEmb K w p (jordanBlock K w v) = polyDegAct K (jordanBlock K w) p (frobEmb K w p v) :=
  frobEmbAux_equivariant p w v

/-- `frobSub K w p` coincides with `LinearMap.range (frobEmb K w p)`. -/
theorem frobSub_eq_range_frobEmb (w p : ℕ) : frobSub K w p = LinearMap.range (frobEmb K w p) := by
  apply le_antisymm
  · rw [frobSub, purePSubmodule, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, Subtype.ext (frobEmbAux_single w p j)⟩
  · rintro _ ⟨v, rfl⟩
    rw [show frobEmb K w p v = ∑ j : Fin w, v j • frobEmb K w p (Pi.single j 1) by simp_rw [← map_smul]; rw [← map_sum]; congr 1; funext i; simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ <| Submodule.subset_span ⟨j, Subtype.ext (frobEmbAux_single w p j).symm⟩

/-- `u`-stability of `frobSub K w p` under `polyDegAct K (jordanBlock K w) p`. -/
theorem frobSub_invariant (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) :
    Submodule.map (polyDegAct K (jordanBlock K w) p) (frobSub K w p) ≤ frobSub K w p := by
  rw [frobSub_eq_range_frobEmb]; rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨jordanBlock K w v, frobEmb_equivariant (K := K) p w v⟩

/-- The Frobenius-quotient space `S^p(J_w) / J_w^(1)`. -/
@[expose] abbrev SymPModFrob (K : Type*) [Field K] (w p : ℕ) : Type _ :=
  PolyDeg K (Fin w) p ⧸ frobSub K w p

/-- The induced action of `J_w` on `S^p(J_w) / J_w^(1)`. -/
noncomputable def symPModFrobAct (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) : Module.End K (SymPModFrob K w p) :=
  Submodule.mapQ (frobSub K w p) (frobSub K w p) (polyDegAct K (jordanBlock K w) p) fun x hx ↦ frobSub_invariant (K := K) p w ⟨x, hx, rfl⟩

@[simp] theorem symPModFrobAct_mk (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (g : PolyDeg K (Fin w) p) :
    symPModFrobAct (K := K) p w (Submodule.Quotient.mk g) = Submodule.Quotient.mk (polyDegAct K (jordanBlock K w) p g) := rfl

/-- **Integral Lifting Lemma**: for every prime `p`, field `K` of characteristic `p`, `N ≥ 1`,
`q = p ^ N`, and `q / p < w ≤ q`, the Frobenius-kernel generator `X_{w - 1 - q/p}^p` lies in
`im((u - 1)^(q + q/p - w) | S^p(J_w))`. -/
theorem frob_kernel_gen_mem_range_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    {N w : ℕ} (hN : 1 ≤ N) (hw_lo : p ^ N / p < w) (hw_hi : w ≤ p ^ N) :
    let idx : Fin w := ⟨w - 1 - p ^ N / p, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hw_lo) one_pos)⟩
    frobEmb K w p (Pi.single idx 1) ∈ LinearMap.range ((polyDegAct K (jordanBlock K w) p - 1) ^ (p ^ N + p ^ N / p - w)) := by
  classical
  have hp : p.Prime := Fact.out; let q := p ^ N; let m0 := q / p; let a := w - m0; let m := q + m0 - w
  have hm0_eq : m0 = p ^ (N - 1) := by dsimp [m0, q]; rw [show p ^ N = p * p ^ (N - 1) by rw [← pow_succ', Nat.sub_add_cancel hN], Nat.mul_div_cancel_left _ hp.pos]
  have hq_eq : q = p * m0 := by dsimp [q]; rw [hm0_eq, ← pow_succ', Nat.sub_add_cancel hN]
  have hma_eq : m + a = q := by dsimp [a, m, m0, q] at *; omega
  let idx : Fin w := ⟨w - 1 - m0, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hw_lo) one_pos)⟩
  let s₁ : Fin w := ⟨w - 1, by omega⟩; let s₂ : Fin w := ⟨m0 - 1, by omega⟩
  let T := intShiftDiff w; let D : MvPolynomial (Fin w) ℤ := (T ^ a) (MvPolynomial.X s₁ ^ p) - MvPolynomial.X s₂ ^ p
  have hD_hom : D.IsHomogeneous p := (intShiftDiff_pow_isHomogeneous w p a _ (by simpa using (MvPolynomial.isHomogeneous_X ℤ s₁).pow p)).sub (by simpa using (MvPolynomial.isHomogeneous_X ℤ s₂).pow p)
  have hD_dvd : ∀ α : Fin w →₀ ℕ, (p : ℤ) ∣ D.coeff α := fun α ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap0 : MvPolynomial.map (Int.castRingHom (ZMod p)) D = 0 := by
      dsimp only [D]; rw [map_sub, map_intShiftDiff_pow (R := ZMod p) w a,
        show MvPolynomial.map (Int.castRingHom (ZMod p)) ((MvPolynomial.X s₁ : MvPolynomial (Fin w) ℤ) ^ p) = (frobEmbAux (ZMod p) w p (Pi.single s₁ 1)).1 by rw [map_pow, MvPolynomial.map_X, frobEmbAux_single],
        show MvPolynomial.map (Int.castRingHom (ZMod p)) ((MvPolynomial.X s₂ : MvPolynomial (Fin w) ℤ) ^ p) = (frobEmbAux (ZMod p) w p (Pi.single s₂ 1)).1 by rw [map_pow, MvPolynomial.map_X, frobEmbAux_single]]
      have hsub : (((polyAct (ZMod p) (jordanBlock (ZMod p) w)).toLinearMap - 1) ^ a) (frobEmbAux (ZMod p) w p (Pi.single s₁ 1)).1 =
          (((polyDegAct (ZMod p) (jordanBlock (ZMod p) w) p - 1) ^ a) (frobEmbAux (ZMod p) w p (Pi.single s₁ 1))).1 :=
        (intertwine_sub_one_pow (PolyDeg (ZMod p) (Fin w) p).subtype (fun _ ↦ rfl) a _).symm
      rw [hsub, frobEmbAux_shift_pow p w a, shift_pow_single, dif_pos (by dsimp [s₁, a]; omega),
        show (⟨s₁.1 - a, by omega⟩ : Fin w) = s₂ from Fin.ext (by dsimp [s₁, s₂, a]; omega), sub_self]
    simpa [MvPolynomial.coeff_map] using congrArg (fun g : MvPolynomial (Fin w) (ZMod p) ↦ g.coeff α) hmap0
  let Z : MvPolynomial (Fin w) ℤ := ∑ α ∈ D.support, MvPolynomial.monomial α (D.coeff α / (p : ℤ))
  have hZ_hom : Z.IsHomogeneous p := MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦
    MvPolynomial.isHomogeneous_monomial (R := ℤ) _ (by rw [← hD_hom (MvPolynomial.mem_support_iff.mp hα), Finsupp.weight_apply, Finsupp.degree_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp)
  have hpTmZ : (p : ℤ) • ((T ^ m) Z) = (T ^ q) (MvPolynomial.X s₁ ^ p) - (T ^ m) (MvPolynomial.X s₂ ^ p) := by
    have hpZ : (p : ℤ) • Z = D := MvPolynomial.ext _ _ fun α ↦ by
      rw [MvPolynomial.coeff_smul, smul_eq_mul]; simp only [Z, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      by_cases hα : α ∈ D.support <;> [simpa [hα] using Int.mul_ediv_cancel' (hD_dvd α); simp [hα, (MvPolynomial.notMem_support_iff.mp hα).symm]]
    rw [← map_zsmul, hpZ, map_sub, ← Module.End.mul_apply, ← pow_add, hma_eq]
  obtain ⟨c₀, hfwd_m0, hc₀_ne⟩ := fwdDiff_prime_pow_v_p_one p hN
  have hpure2_zero : ∀ b : Fin (s₂.1 + 1), idx.1 ≤ s₂.1 - b.1 → fwdDiff m (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) = 0 := fun b hge ↦
    (fwdDiff_choose_pow_props p b.1 m).1 <| by
      have hpm : p * b.1 + p * w ≤ 2 * q := by rw [← mul_add, hq_eq]; exact Nat.mul_le_mul_left p (by dsimp [s₂, idx] at *; omega)
      have hpm2 : p * m0 - m0 < p * w - w := by simpa [Nat.sub_mul, one_mul] using Nat.mul_lt_mul_of_pos_left hw_lo (by have := hp.two_le; omega)
      dsimp [m]; omega
  have hsingle_inj : ∀ i j : Fin w, Finsupp.single i p = Finsupp.single j p → i = j := fun i j h ↦ by_contra fun hne ↦ by
    have hv := congrArg (fun f : Fin w →₀ ℕ ↦ f i) h; simp [Finsupp.single_eq_of_ne (Ne.symm hne), hp.ne_zero] at hv
  have hcoeff_mod : ∀ α : Fin w →₀ ℕ,
      (α = Finsupp.single idx p → ((((T ^ m) Z).coeff α : ℤ) : ZMod p) = (c₀ : ZMod p)) ∧
      ((∀ j : Fin w, j.1 < idx.1 → α ≠ Finsupp.single j p) → α ≠ Finsupp.single idx p → ((((T ^ m) Z).coeff α : ℤ) : ZMod p) = 0) := fun α ↦ by
    have hce := congrArg (fun g : MvPolynomial (Fin w) ℤ ↦ g.coeff α) hpTmZ
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sub, intShiftDiff_pow_X_pow_split p w q s₁, intShiftDiff_pow_X_pow_split p w m s₂, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hce
    obtain ⟨k₁, hk₁⟩ := intShiftDiff_nonconst_dvd_sq p q N s₁ (by dsimp [s₁]; omega) le_rfl α
    obtain ⟨k₂, hk₂⟩ := intShiftDiff_nonconst_dvd_sq p m (N - 1) s₂ (by rw [← hm0_eq]; dsimp [s₂]; omega) (by rw [← hm0_eq]; dsimp [m]; omega) α
    have hpure : ∀ r (s : Fin w), (∑ b : Fin (s.1 + 1), fwdDiff r (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) • (MvPolynomial.X ⟨s.1 - b.1, by omega⟩ : MvPolynomial (Fin w) ℤ) ^ p).coeff α =
        ∑ b : Fin (s.1 + 1), if α = Finsupp.single ⟨s.1 - b.1, by omega⟩ p then fwdDiff r (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0 := fun r s ↦ by
      rw [MvPolynomial.coeff_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; by_cases h : α = Finsupp.single ⟨s.1 - b.1, by omega⟩ p <;> [simp [h]; simp [h, Ne.symm h]]
    rw [hpure q s₁, hpure m s₂, hk₁, hk₂] at hce
    refine ⟨fun hα ↦ ?_, fun hnot hne_idx ↦ ?_⟩
    · subst hα
      have hs1 : (∑ b : Fin (s₁.1 + 1), if Finsupp.single idx p = Finsupp.single ⟨s₁.1 - b.1, by omega⟩ p then fwdDiff q (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0) = (p : ℤ) * (c₀ : ℤ) := by
        rw [Finset.sum_eq_single ⟨m0, by dsimp [s₁]; omega⟩ (fun b _ hb ↦ if_neg fun h ↦ hb (Fin.ext (by have := congrArg Fin.val (hsingle_inj _ _ h); dsimp [idx, s₁] at this; have := b.2; omega))) (fun h ↦ absurd (Finset.mem_univ _) h), if_pos (by congr 1; exact Fin.ext rfl), hfwd_m0]
      have hs2 : (∑ b : Fin (s₂.1 + 1), if Finsupp.single idx p = Finsupp.single ⟨s₂.1 - b.1, by omega⟩ p then fwdDiff m (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by split_ifs with h; · exact hpure2_zero b (by have := congrArg Fin.val (hsingle_inj _ _ h); dsimp at this; omega); · rfl
      rw [hs1, hs2, zero_add] at hce
      rw [show ((T ^ m) Z).coeff (Finsupp.single idx p) = (c₀ : ℤ) + (p : ℤ) * (k₁ - k₂) from mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) (by linarith)]; push_cast; simp
    · have hs1 : (∑ b : Fin (s₁.1 + 1), if α = Finsupp.single ⟨s₁.1 - b.1, by omega⟩ p then fwdDiff q (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          split_ifs with h
          · by_cases hlt : b.1 < m0
            · exact (fwdDiff_choose_pow_props p b.1 q).1 (by rw [hq_eq]; exact Nat.mul_lt_mul_of_pos_left hlt hp.pos)
            · by_cases heq : b.1 = m0
              · exact absurd (h.trans (by congr 1; exact Fin.ext (by dsimp [idx, s₁]; omega))) hne_idx
              · exact absurd h (hnot ⟨s₁.1 - b.1, by omega⟩ (by dsimp [s₁, idx]; omega))
          · rfl
      have hs2 : (∑ b : Fin (s₂.1 + 1), if α = Finsupp.single ⟨s₂.1 - b.1, by omega⟩ p then fwdDiff m (fun j ↦ (Nat.choose j b.1 : ℤ) ^ p) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by split_ifs with h; · (by_cases hge : idx.1 ≤ s₂.1 - b.1 <;> [exact hpure2_zero b hge; exact absurd h (hnot ⟨s₂.1 - b.1, by omega⟩ (by omega))]); · rfl
      rw [hs1, hs2, zero_add, zero_add] at hce
      rw [show ((T ^ m) Z).coeff α = (p : ℤ) * (k₁ - k₂) from mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) (by linarith)]; push_cast; simp
  let ZK : PolyDeg K (Fin w) p := ⟨MvPolynomial.map (Int.castRingHom K) Z, MvPolynomial.IsHomogeneous.map hZ_hom (Int.castRingHom K)⟩
  let tK : Module.End K (PolyDeg K (Fin w) p) := polyDegAct K (jordanBlock K w) p - 1
  have htK_map : ((tK ^ m) ZK).1 = MvPolynomial.map (Int.castRingHom K) ((T ^ m) Z) := by
    rw [map_intShiftDiff_pow (R := K) w m Z]; exact intertwine_sub_one_pow (PolyDeg K (Fin w) p).subtype (fun _ ↦ rfl) m ZK
  let dCoeff (j : Fin w) : K := ((((T ^ m) Z).coeff (Finsupp.single j p) : ℤ) : K)
  have hcast_eq : ∀ z : ℤ, (z : K) = ZMod.castHom (dvd_refl p) K (z : ZMod p) := fun z ↦ by rw [map_intCast]
  have htKm_ZK : (tK ^ m) ZK = (c₀ : K) • frobEmb K w p (Pi.single idx 1) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin w ↦ j.1 < idx.1), dCoeff j • (tK ^ (idx.1 - j.1)) (frobEmb K w p (Pi.single idx 1)) := by
    have hshift_s : ∀ j : Fin w, j.1 < idx.1 → (tK ^ (idx.1 - j.1)) (frobEmb K w p (Pi.single idx 1)) = frobEmb K w p (Pi.single j 1) := fun j hj ↦ by
      change ((polyDegAct K (jordanBlock K w) p - 1) ^ (idx.1 - j.1)) (frobEmbAux K w p (Pi.single idx 1)) = _
      rw [frobEmbAux_shift_pow p w, shift_pow_single, dif_pos (by omega)]; congr 2; exact Fin.ext (by dsimp; omega)
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hshift_s j (Finset.mem_filter.mp hj).2]]
    refine Subtype.ext <| MvPolynomial.ext _ _ fun α ↦ ?_
    rw [htK_map, MvPolynomial.coeff_map, Submodule.coe_add, SetLike.val_smul, Submodule.coe_sum, MvPolynomial.coeff_add,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, frobEmbAux_single, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp_rw [SetLike.val_smul, MvPolynomial.coeff_smul, frobEmbAux_single, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases hα : α = Finsupp.single idx p
    · subst hα
      rw [if_pos rfl, mul_one, Finset.sum_eq_zero fun j hj ↦ by rw [if_neg fun h ↦ by have := congrArg Fin.val (hsingle_inj _ _ h); have := (Finset.mem_filter.mp hj).2; omega, mul_zero], add_zero]
      rw [show (Int.castRingHom K) _ = (((T ^ m) Z).coeff (Finsupp.single idx p) : K) from rfl, hcast_eq, (hcoeff_mod _).1 rfl, map_natCast]
    · rw [if_neg (Ne.symm hα), mul_zero, zero_add]
      by_cases hex : ∃ j : Fin w, j.1 < idx.1 ∧ α = Finsupp.single j p
      · obtain ⟨j₀, hj₀, rfl⟩ := hex
        rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by rw [if_neg fun h ↦ hne (hsingle_inj _ _ h), mul_zero]) (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩) h), if_pos rfl, mul_one]; rfl
      · push Not at hex; rw [Finset.sum_eq_zero fun j hj ↦ by rw [if_neg (Ne.symm (hex j (Finset.mem_filter.mp hj).2)), mul_zero]]
        rw [show (Int.castRingHom K) _ = (((T ^ m) Z).coeff α : K) from rfl, hcast_eq, (hcoeff_mod α).2 hex hα, map_zero]
  exact mem_range_pow_of_unit_perturb (polyDegAct_jordanBlock_sub_one_pow p hw_hi p)
    (fun h0 ↦ hc₀_ne ((RingHom.injective (ZMod.castHom (dvd_refl p) K)) (by rw [map_natCast, map_zero]; exact h0)))
    (Finset.univ.filter fun j : Fin w ↦ j.1 < idx.1) dCoeff (fun j ↦ idx.1 - j.1) (fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; omega) htKm_ZK

/-- **Exact Frobenius-Quotient Theorem (`S^p(J_w) / J_w^(1)` for `q / p < w ≤ q`)**: for every odd
prime `p`, field `K` of characteristic `p`, `N ≥ 1`, `q = p ^ N`, and `q / p < w ≤ q`, every
`1 ≤ c < q` satisfies
`blockCount (S^p(J_w) / J_w^(1)) c = blockCount (Λ^p(J_{q - w})) (q - c) + [c = q + q/p - w]`. -/
theorem symP_mod_frob_jordanBlock_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 1 ≤ N) (hw_lo : p ^ N / p < w) (hw_hi : w ≤ p ^ N) {c : ℕ} (hc1 : 1 ≤ c) (hcq : c < p ^ N) :
    blockCount (symPModFrobAct (K := K) p w) c =
      blockCount (extMap p (jordanBlock K (p ^ N - w))) (p ^ N - c) + if c = p ^ N + p ^ N / p - w then 1 else 0 := by
  have hp : p.Prime := Fact.out; let q := p ^ N; let m0 := q / p; let a := w - m0; let m := q + m0 - w
  have hq_pos : 0 < q := pow_pos hp.pos N; have ha_pos : 1 ≤ a := by dsimp [a, m0, q] at *; omega
  have hma_eq : a + m = q := by dsimp [a, m, m0, q] at *; omega
  have hcast_w : (w - m0) + m0 = w := Nat.sub_add_cancel hw_lo.le
  let eCastW : (Fin ((w - m0) + m0) → K) ≃ₗ[K] (Fin w → K) := LinearEquiv.funCongrLeft K K (finCongr hcast_w.symm)
  let u := jordanBlock K w; let f := polyDegAct K u p; let t : Module.End K (PolyDeg K (Fin w) p) := f - 1
  obtain ⟨ψ, sec, hker_inv, hψ_map, hsec_map, hψ_sec, hψ_frob, hker_bc⟩ := symP_jordanBlock_split_core (K := K) p hN hw_lo.le hw_hi
  let K0 := LinearMap.ker ψ; let uK0 : Module.End K K0 := LinearMap.restrict f hker_inv; let tK0 := uK0 - 1
  let W0 : Submodule K K0 := Submodule.comap K0.subtype (frobSub K w p)
  have hW0_inv : ∀ x ∈ W0, uK0 x ∈ W0 := fun x hx ↦ frobSub_invariant (K := K) p w ⟨x.1, hx, rfl⟩
  let uQuotK0 : Module.End K (K0 ⧸ W0) := Submodule.mapQ W0 W0 uK0 hW0_inv
  let liftR : (Fin m0 → K) →ₗ[K] (Fin w → K) := eCastW.toLinearMap.comp
    { toFun := fun v i ↦ if h : w - m0 ≤ i.1 then v ⟨i.1 - (w - m0), by omega⟩ else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp }
  have hψ_liftR : ∀ v, ψ (frobEmb K w p (liftR v)) = v := fun v ↦ by
    rw [hψ_frob]; funext j; change (eCastW.symm (eCastW _)) ⟨(w - m0) + j.1, by omega⟩ = v j; rw [eCastW.symm_apply_apply]; simp [Nat.le_add_right]
  let qMap : K0 ⧸ W0 →ₗ[K] SymPModFrob K w p := Submodule.liftQ W0 ((frobSub K w p).mkQ.comp K0.subtype)
    fun _ hx ↦ by rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx
  let eQuot : (K0 ⧸ W0) ≃ₗ[K] SymPModFrob K w p := LinearEquiv.ofBijective qMap
    ⟨(injective_iff_map_eq_zero qMap).mpr fun z hz ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩; exact (Submodule.Quotient.mk_eq_zero W0).mpr ((Submodule.Quotient.mk_eq_zero _).mp hz),
     fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨y, rfl⟩
      refine ⟨Submodule.Quotient.mk ⟨y - frobEmb K w p (liftR (ψ y)), by rw [LinearMap.mem_ker, map_sub, hψ_liftR, sub_self]⟩, ?_⟩
      change Submodule.Quotient.mk (y - frobEmb K w p (liftR (ψ y))) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq, show (y - frobEmb K w p (liftR (ψ y))) - y = -(frobEmb K w p (liftR (ψ y))) by abel, Submodule.neg_mem_iff, frobSub_eq_range_frobEmb]; exact ⟨liftR (ψ y), rfl⟩⟩
  have htK0_pow : ∀ k (x : K0), ((tK0 ^ k) x).1 = (t ^ k) x.1 := fun k x ↦ intertwine_sub_one_pow K0.subtype (fun _ ↦ rfl) k x
  have htK0_pow_q : tK0 ^ q = 0 := LinearMap.ext fun x ↦ Subtype.ext <| by rw [htK0_pow, polyDegAct_jordanBlock_sub_one_pow p hw_hi p]; rfl
  let idx : Fin w := ⟨w - 1 - m0, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hw_lo) one_pos)⟩
  obtain ⟨zRaw, hzRaw⟩ := frob_kernel_gen_mem_range_pow (K := K) p hN hw_lo hw_hi
  let z0 : K0 := ⟨zRaw - sec (ψ zRaw), by rw [LinearMap.mem_ker, map_sub, hψ_sec, sub_self]⟩
  have hz0_tm : ((tK0 ^ m) z0).1 = frobEmb K w p (Pi.single idx 1) := by
    rw [htK0_pow]; change (t ^ m) (zRaw - sec (ψ zRaw)) = _
    rw [map_sub, ← intertwine_sub_one_pow sec hsec_map m, jordanBlock_sub_one, shift_pow_eq_zero_of_le K (show m0 ≤ m by dsimp [m, m0, q]; omega), LinearMap.zero_apply, map_zero, sub_zero]; exact hzRaw
  let γ : (Fin q → K) →ₗ[K] K0 := (Pi.basisFun K (Fin q)).constr K fun k ↦ (tK0 ^ (q - 1 - k.1)) z0
  have hγ_s : ∀ k : Fin q, γ (Pi.single k 1) = (tK0 ^ (q - 1 - k.1)) z0 := fun k ↦ by simp [γ]
  have hγ_map : ∀ v, γ (jordanBlock K q v) = uK0 (γ v) := LinearMap.congr_fun <| (Pi.basisFun K (Fin q)).ext fun j ↦ by
    simp only [LinearMap.comp_apply, Pi.basisFun_apply]; rw [jordanBlock_single, map_add, hγ_s]
    have hu_eq : uK0 ((tK0 ^ (q - 1 - j.1)) z0) = (tK0 ^ (q - 1 - j.1)) z0 + (tK0 ^ (q - 1 - j.1 + 1)) z0 := by rw [pow_succ', Module.End.mul_apply]; change _ = _ + (uK0 _ - _); abel
    rw [hu_eq]; congr 1; by_cases h2 : 0 < j.1
    · simp only [h2, ↓reduceDIte, hγ_s]; congr 2; omega
    · simp only [h2, ↓reduceDIte, map_zero, show q - 1 - j.1 + 1 = q by omega, htK0_pow_q]; rfl
  have hγ_low : ∀ (j : Fin q), j.1 < a → (γ (Pi.single j 1)).1 = frobEmb K w p (Pi.single ⟨j.1, by omega⟩ 1) := fun j hja ↦ by
    rw [hγ_s, show q - 1 - j.1 = (a - 1 - j.1) + m by omega, pow_add, Module.End.mul_apply, htK0_pow, hz0_tm, frobEmbAux_shift_pow p w,
      shift_pow_single, dif_pos (by dsimp [idx]; omega)]; congr 2; exact Fin.ext (by dsimp [idx]; omega)
  have hγ0_ne : γ (Pi.single ⟨0, hq_pos⟩ 1) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun x : K0 ↦ x.1.1.coeff (Finsupp.single ⟨0, by omega⟩ p)) h0
    rw [hγ_low ⟨0, hq_pos⟩ ha_pos, frobEmbAux_single, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at h1; simp at h1
  obtain ⟨r, hr_map, hr_γ⟩ := exists_equivariant_retraction_of_free hq_pos htK0_pow_q γ hγ_map hγ0_ne
  let eCastQ : (Fin (a + m) → K) ≃ₗ[K] (Fin q → K) := LinearEquiv.funCongrLeft K K (finCongr hma_eq.symm)
  let πQ : (Fin q → K) →ₗ[K] (Fin m → K) := (quotProj K a m).comp eCastQ.symm.toLinearMap
  have hπQ_map : ∀ v, πQ (jordanBlock K q v) = jordanBlock K m (πQ v) :=
    (by rintro _ rfl v; exact (jordanBlock_blockTriangular (K := K) a m).2 v :
      ∀ {q'} (hq' : a + m = q') v, quotProj K a m ((LinearEquiv.funCongrLeft K K (finCongr hq'.symm)).symm (jordanBlock K q' v)) =
        jordanBlock K m (quotProj K a m ((LinearEquiv.funCongrLeft K K (finCongr hq'.symm)).symm v))) hma_eq
  have hW0_iff : ∀ x : K0, x ∈ W0 ↔ πQ (r x) = 0 ∧ x - γ (r x) = 0 := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun ⟨hπ0, hker0⟩ ↦ ?_⟩
    · obtain ⟨v, hv⟩ := (frobSub_eq_range_frobEmb w p).symm ▸ (hx : x.1 ∈ frobSub K w p)
      have hv_hi : ∀ i : Fin w, a ≤ i.1 → v i = 0 := fun i hi ↦ by
        have hψ0 : ψ (frobEmb K w p v) = 0 := by rw [hv]; exact LinearMap.mem_ker.mp x.2
        rw [hψ_frob] at hψ0; have hj := congrFun hψ0 ⟨i.1 - a, by dsimp [a] at hi ⊢; omega⟩
        change v (finCongr hcast_w ⟨(w - m0) + (i.1 - a), by dsimp [a] at hi ⊢; omega⟩) = 0 at hj
        rwa [show finCongr hcast_w ⟨(w - m0) + (i.1 - a), _⟩ = i from Fin.ext (by simp [a]; omega)] at hj
      let vQ : Fin q → K := fun k ↦ if h : k.1 < a then v ⟨k.1, by omega⟩ else 0
      have hx_eq : x = γ vQ := Subtype.ext <| by
        rw [← hv, show v = ∑ i : Fin w, v i • Pi.single i (1 : K) from funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply],
          show vQ = ∑ k : Fin q, vQ k • Pi.single k (1 : K) from funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : Fin w ↦ i.1 < a)) (fun i _ hi ↦ by rw [map_smul, hv_hi i (by simp at hi; omega), zero_smul]),
          ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k : Fin q ↦ k.1 < a)) (fun k _ hk ↦ by rw [map_smul, SetLike.val_smul, show vQ k = 0 by simp [vQ]; intro h; simp at hk; omega, zero_smul])]
        refine Finset.sum_nbij (fun i : Fin w ↦ (⟨i.1, by omega⟩ : Fin q))
          (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk ↦ ⟨⟨k.1, by have := (Finset.mem_filter.mp hk).2; omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩), Fin.ext rfl⟩)
          (fun i hi ↦ by have hia := (Finset.mem_filter.mp hi).2; rw [map_smul, map_smul, SetLike.val_smul, hγ_low ⟨i.1, by omega⟩ hia]; simp [vQ, hia])
      exact ⟨by rw [hx_eq, hr_γ]; funext j; change vQ (finCongr hma_eq ⟨a + j.1, by omega⟩) = 0; simp [vQ], by rw [hx_eq, hr_γ, sub_self]⟩
    · rw [sub_eq_zero.mp hker0]; change (γ (r x)).1 ∈ frobSub K w p
      rw [show r x = ∑ k : Fin q, (r x k) • Pi.single k (1 : K) from funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum, AddSubmonoidClass.coe_finsetSum, frobSub_eq_range_frobEmb]
      refine Submodule.sum_mem _ fun k _ ↦ ?_; rw [map_smul, SetLike.val_smul]
      by_cases hlt : k.1 < a
      · rw [hγ_low k hlt]; exact Submodule.smul_mem _ _ ⟨Pi.single ⟨k.1, by omega⟩ 1, rfl⟩
      · have hj := congrFun hπ0 ⟨k.1 - a, by omega⟩; change r x (finCongr hma_eq ⟨a + (k.1 - a), by omega⟩) = 0 at hj
        rw [show r x k = 0 by rwa [show finCongr hma_eq ⟨a + (k.1 - a), _⟩ = k from Fin.ext (by simp; omega)] at hj, zero_smul]; exact Submodule.zero_mem _
  have hker_r_inv : ∀ x ∈ LinearMap.ker r, uK0 x ∈ LinearMap.ker r := fun x hx ↦ by rw [LinearMap.mem_ker, hr_map, LinearMap.mem_ker.mp hx, map_zero]
  let splitMap : K0 →ₗ[K] ((Fin m → K) × LinearMap.ker r) :=
    { toFun := fun x ↦ (πQ (r x), ⟨x - γ (r x), by rw [LinearMap.mem_ker, map_sub, hr_γ, sub_self]⟩)
      map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]) (Subtype.ext (by simp [map_add]; abel))
      map_smul' := fun s _ ↦ Prod.ext (by simp [map_smul]) (Subtype.ext (by simp [map_smul, smul_sub])) }
  have hsplit_ker : LinearMap.ker splitMap = W0 := by ext x; rw [LinearMap.mem_ker, hW0_iff]; exact ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg (fun p ↦ p.2.1) h⟩, fun ⟨h1, h2⟩ ↦ Prod.ext h1 (Subtype.ext h2)⟩
  have hsplit_surj : Function.Surjective splitMap := fun ⟨v, y⟩ ↦ by
    let vQ := eCastQ (fun i : Fin (a + m) ↦ if h : a ≤ i.1 then v ⟨i.1 - a, by omega⟩ else 0)
    have hr_val : r (γ vQ + y.1) = vQ := by rw [map_add, hr_γ, LinearMap.mem_ker.mp y.2, add_zero]
    refine ⟨γ vQ + y.1, Prod.ext (by change πQ (r _) = v; rw [hr_val]; funext j; simp [πQ, vQ, quotProj, Nat.le_add_right]) (Subtype.ext (by change _ - γ (r _) = _; rw [hr_val]; abel))⟩
  let eSplitQuot : (K0 ⧸ W0) ≃ₗ[K] ((Fin m → K) × LinearMap.ker r) :=
    LinearEquiv.ofBijective (Submodule.liftQ W0 splitMap (by rw [← hsplit_ker]))
      ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hsplit_ker, Submodule.mkQ_map_self], fun p ↦ let ⟨x, hx⟩ := hsplit_surj p; ⟨Submodule.Quotient.mk x, hx⟩⟩
  have hbc_K0 : blockCount uK0 c = blockCount (LinearMap.restrict uK0 hker_r_inv) c := by
    have hret := blockCount_eq_add_of_retract γ r hr_γ hγ_map hr_map c; rwa [blockCount_jordanBlock K hq_pos, if_neg hcq.ne, zero_add] at hret
  have hev : Even (p - 1) := by obtain ⟨t', ht'⟩ := hp_odd; exact ⟨t', by omega⟩
  rw [← blockCount_conj uQuotK0 (symPModFrobAct (K := K) p w) eQuot (fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; rfl) c,
    blockCount_conj uQuotK0 _ eSplitQuot (fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
      exact Prod.ext (by change πQ (r (uK0 x)) = jordanBlock K m (πQ (r x)); rw [hr_map, hπQ_map])
        (Subtype.ext (by change uK0 x - γ (r (uK0 x)) = uK0 (x - γ (r x)); rw [hr_map, hγ_map, map_sub]))) c,
    blockCount_prodMap, blockCount_jordanBlock K (by omega : 0 < m), ← hbc_K0, hker_bc c hc1 hcq, if_pos hev, add_comm]

/-- **Exact `S^p(J_w) / J_w^(1)` for `1 ≤ w ≤ p`**:
`blockCount (S^p(J_w) / J_w^(1)) c = [c = p + 1 - w]` for all `1 ≤ c < p`. -/
theorem symP_mod_frob_jordanBlock_le_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {w : ℕ} (hw1 : 1 ≤ w) (hwp : w ≤ p) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    blockCount (symPModFrobAct (K := K) p w) c = if c = p + 1 - w then 1 else 0 := by
  have h1 : p ^ 1 / p = 1 := by rw [pow_one, Nat.div_self (Fact.out : p.Prime).pos]
  by_cases hw_eq1 : w = 1
  · subst hw_eq1
    have hmem : ∀ g : PolyDeg K (Fin 1) p, g ∈ frobSub K 1 p := fun g ↦ by
      rw [frobSub_eq_range_frobEmb]; refine ⟨fun _ ↦ g.1.coeff (Finsupp.single (0 : Fin 1) p), Subtype.ext <| MvPolynomial.ext _ _ fun α ↦ ?_⟩
      rw [frobEmb_val]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases hα : α = Finsupp.single (0 : Fin 1) p
      · subst hα; simp
      · simp only [Ne.symm hα, ↓reduceIte, mul_zero]; by_contra hne
        have hwt : Finsupp.weight 1 α = p := by simpa using g.2 (Ne.symm hne)
        apply hα; ext i; rw [Subsingleton.elim i 0, Finsupp.single_eq_same, ← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun _ ↦ by simp]; simp
    haveI : Subsingleton (SymPModFrob K 1 p) := ⟨fun a b ↦ by rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩; rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩; rw [Submodule.Quotient.eq]; exact hmem (x - y)⟩
    rw [blockCount_of_subsingleton, if_neg (by omega)]
  · have hres := symP_mod_frob_jordanBlock_blockCount (K := K) p hp_odd (N := 1) (w := w) le_rfl (by rw [h1]; omega) (by simpa using hwp) hc1 (by simpa using hcp)
    rwa [blockCount_extMap_of_finrank_lt (jordanBlock K (p ^ 1 - w)) (by rw [finrank_fin_fun]; simp; omega) _, zero_add, h1, pow_one] at hres

end PublicAPI

end

end OddPJordan
