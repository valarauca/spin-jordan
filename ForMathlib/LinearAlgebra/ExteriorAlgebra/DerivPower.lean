/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.TensorPower.GradedDeriv
import ForMathlib.RepresentationTheory.Symmetric.GradedCoinvariants
import ForMathlib.RingTheory.ForwardDiffBinomial

/-!
# Heterogeneous Tensor-Power and Exterior-Power Derivation Calculus and Unconditional Grading

1. Heterogeneous `[CommSemiring R]` `PiTensorProduct` single-factor calculus (`singleMap`,
   `deriv_eq_sum_singleMap`, `singleMap_commute`, `singleMap_pow`, `noncommProd_singleMap`),
   functoriality (`map_comp_deriv`, `map_sumGrade_le`), Freshman's dream
   (`deriv_pow_of_choose_eq_zero`), and operator-level square-zero power expansion
   (`deriv_pow_of_sq_eq_zero`).
2. Descent to `exteriorPower` over arbitrary `[CommRing R]` (`deriv_pow_of_choose_eq_zero`,
   `map_comp_deriv`, `map_pow`, `deriv_pow_ιMulti_of_sq_eq_zero`, `ιMulti_mem_grade`,
   `map_grade_le`).
3. Division-free swap-pairing polarization (`exteriorPower.sum_tprod_mem_ker_of_swap_symm`),
   homogeneity of `ker (fromTensorPower)` (`exteriorPower.iSup_inf_ker_fromTensorPower`), and
   unconditional internal grading `exteriorPower.isInternal_grade` (no `IsUnit a!`).
-/

open scoped DirectSum TensorProduct

/-! ### Section 1: Heterogeneous `PiTensorProduct` Single-Factor and Derivation Power Calculus -/

namespace PiTensorProduct

section Semiring

variable {R ι : Type*} {M : ι → Type*} [CommSemiring R]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Single-factor endomorphism acting as `N i` in slot `i` and `id` in all other slots. -/
noncomputable def singleMap [DecidableEq ι] (N : ∀ i, Module.End R (M i)) (i : ι) :
    Module.End R (⨂[R] j : ι, M j) :=
  PiTensorProduct.map fun j => if j = i then N j else LinearMap.id

theorem deriv_eq_sum_singleMap [Fintype ι] [DecidableEq ι] (N : ∀ i, Module.End R (M i)) :
    PiTensorProduct.deriv N = ∑ i : ι, singleMap N i :=
  PiTensorProduct.ext <| MultilinearMap.ext fun x => by
    simp only [LinearMap.compMultilinearMap_apply, deriv_tprod, LinearMap.sum_apply, singleMap,
      PiTensorProduct.map_tprod]
    refine Finset.sum_congr rfl fun i _ => congrArg (PiTensorProduct.tprod R) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

theorem singleMap_commute [DecidableEq ι] (N : ∀ i, Module.End R (M i)) (i j : ι) :
    Commute (singleMap N i) (singleMap N j) := by
  change PiTensorProduct.map _ ∘ₗ PiTensorProduct.map _ =
    PiTensorProduct.map _ ∘ₗ PiTensorProduct.map _
  rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  refine congrArg PiTensorProduct.map (funext fun k => ?_)
  split_ifs <;> simp

theorem singleMap_pow [DecidableEq ι] (N : ∀ i, Module.End R (M i)) (i : ι) (r : ℕ) :
    singleMap N i ^ r = singleMap (fun j => N j ^ r) i := by
  rw [singleMap, ← PiTensorProduct.map_pow]
  refine congrArg PiTensorProduct.map (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj, ← Module.End.one_eq_id]

theorem noncommProd_singleMap [DecidableEq ι] (T : ∀ i, Module.End R (M i)) (t : Finset ι) :
    t.noncommProd (singleMap T) (fun a _ b _ _ => singleMap_commute T a b) =
      PiTensorProduct.map fun i => if i ∈ t then T i else LinearMap.id := by
  induction t using Finset.induction_on with
  | empty =>
    refine (Finset.noncommProd_empty _ _).trans ?_
    rw [Module.End.one_eq_id]
    simp
  | insert a t ha ih =>
    refine (Finset.noncommProd_insert_of_notMem _ _ _ _ ha).trans ?_
    rw [ih, Module.End.mul_eq_comp, singleMap, ← PiTensorProduct.map_comp]
    refine congrArg PiTensorProduct.map (funext fun j => ?_)
    by_cases hja : j = a
    · subst hja
      simp [ha]
    · simp [hja]

/-- Naturality of `PiTensorProduct.deriv` with respect to heterogeneous `PiTensorProduct.map`. -/
theorem map_comp_deriv [Fintype ι] [DecidableEq ι] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] (f : ∀ i, M i →ₗ[R] N i)
    {D_M : ∀ i, Module.End R (M i)} {D_N : ∀ i, Module.End R (N i)}
    (hf : ∀ i, f i ∘ₗ D_M i = D_N i ∘ₗ f i) :
    PiTensorProduct.map f ∘ₗ PiTensorProduct.deriv D_M =
      PiTensorProduct.deriv D_N ∘ₗ PiTensorProduct.map f := by
  rw [deriv_eq_sum_singleMap, deriv_eq_sum_singleMap]
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => LinearMap.congr_fun
    (show PiTensorProduct.map f ∘ₗ singleMap D_M i = singleMap D_N i ∘ₗ PiTensorProduct.map f by
      simp only [singleMap, ← PiTensorProduct.map_comp]
      refine congrArg PiTensorProduct.map (funext fun j => ?_)
      by_cases hji : j = i
      · subst hji
        simpa using hf j
      · simp [hji]) z

/-- Heterogeneous `PiTensorProduct.map` of grade-shifting maps shifts `sumGrade` by `∑ i, δ i`. -/
theorem map_sumGrade_le {N : ι → Type*} {κ : Type*} [Fintype ι] [AddCommMonoid κ]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    {G : ∀ i, κ → Submodule R (M i)} {G' : ∀ i, κ → Submodule R (N i)}
    {f : ∀ i, M i →ₗ[R] N i} {δ : ι → κ}
    (hf : ∀ i d, (G i d).map (f i) ≤ G' i (d + δ i)) (d : κ) :
    (PiTensorProduct.sumGrade G d).map (PiTensorProduct.map f) ≤
      PiTensorProduct.sumGrade G' (d + ∑ i, δ i) :=
  (PiTensorProduct.map_sumGrade_le_iff G d _ _).mpr fun p hp x hx => by
    rw [PiTensorProduct.map_tprod]
    have hsum : ∑ i, (p i + δ i) = d + ∑ i, δ i := by rw [Finset.sum_add_distrib, hp]
    exact hsum ▸ PiTensorProduct.tprod_mem_sumGrade G' (fun i => p i + δ i) _ fun i =>
      hf i (p i) ⟨x i, hx i, rfl⟩

/-- Freshman's dream for heterogeneous `PiTensorProduct.deriv` under exact binomial vanishing. -/
theorem deriv_pow_of_choose_eq_zero [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : q ≠ 0)
    (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0) (N : ∀ i, Module.End R (M i)) :
    PiTensorProduct.deriv N ^ q = PiTensorProduct.deriv fun i => N i ^ q := by
  rw [deriv_eq_sum_singleMap, Finset.sum_pow_eq_sum_pow_of_commute_of_choose_eq_zero hq
    (fun k h1 h2 => natCast_end_eq_zero_of_natCast_eq_zero (hchoose k h1 h2))
    Finset.univ (singleMap N) fun i _ j _ => singleMap_commute N i j, deriv_eq_sum_singleMap]
  exact Finset.sum_congr rfl fun i _ => singleMap_pow N i q

/-- Operator-level square-zero power expansion for heterogeneous `PiTensorProduct.deriv`. -/
theorem deriv_pow_of_sq_eq_zero [Fintype ι] [DecidableEq ι] {T : ∀ i, Module.End R (M i)}
    (hT : ∀ i, T i ^ 2 = 0) (k : ℕ) :
    PiTensorProduct.deriv T ^ k = (k.factorial : R) •
      ∑ t ∈ (Finset.univ : Finset ι).powersetCard k,
        PiTensorProduct.map fun i => if i ∈ t then T i else LinearMap.id := by
  have hsq : ∀ i ∈ (Finset.univ : Finset ι), singleMap T i ^ 2 = 0 := fun i _ => by
    rw [singleMap_pow]
    exact PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply, singleMap,
        PiTensorProduct.map_tprod]
      exact MultilinearMap.map_coord_zero _ i (by simp [hT i])
  rw [deriv_eq_sum_singleMap, Finset.sum_pow_eq_factorial_mul_sum_powersetCard_of_sq_eq_zero
    Finset.univ (singleMap T) (singleMap_commute T) hsq k]
  have hcast : ∀ A : Module.End R (⨂[R] i : ι, M i),
      (k.factorial : Module.End R (⨂[R] i : ι, M i)) * A = (k.factorial : R) • A := fun A => by
    ext x
    simp [Module.End.mul_apply, Module.End.natCast_apply, Nat.cast_smul_eq_nsmul]
  rw [hcast]
  exact congrArg ((k.factorial : R) • ·)
    (Finset.sum_congr rfl fun t _ => noncommProd_singleMap T t)

end Semiring

end PiTensorProduct

/-! ### Section 2: `exteriorPower` Derivation Powers, Naturality, and Unconditional Grading -/

namespace exteriorPower

section ExteriorCalc

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Freshman's dream for `exteriorPower.deriv` under exact binomial vanishing in `R`. -/
theorem deriv_pow_of_choose_eq_zero (a : ℕ) {q : ℕ} (hq : q ≠ 0)
    (hchoose : ∀ k, 0 < k → k < q → (q.choose k : R) = 0) (D : Module.End R M) :
    exteriorPower.deriv a D ^ q = exteriorPower.deriv a (D ^ q) :=
  LinearMap.ext fun y => by
    obtain ⟨z, rfl⟩ := exteriorPower.fromTensorPower_surjective a y
    have h1 := LinearMap.congr_fun
      (Module.End.comp_pow_eq_pow_comp (exteriorPower.fromTensorPower_comp_deriv a D) q) z
    have h2 := LinearMap.congr_fun (exteriorPower.fromTensorPower_comp_deriv a (D ^ q)) z
    simp only [LinearMap.comp_apply] at h1 h2
    rw [← h1, PiTensorProduct.deriv_pow_of_choose_eq_zero hq hchoose, h2]

/-- Naturality of `exteriorPower.deriv` with respect to `exteriorPower.map`. -/
theorem map_comp_deriv {N : Type*} [AddCommGroup N] [Module R N] (a : ℕ) {f : M →ₗ[R] N}
    {D_M : Module.End R M} {D_N : Module.End R N} (hf : f ∘ₗ D_M = D_N ∘ₗ f) :
    exteriorPower.map a f ∘ₗ exteriorPower.deriv a D_M =
      exteriorPower.deriv a D_N ∘ₗ exteriorPower.map a f := by
  have hfrom : exteriorPower.map a f ∘ₗ exteriorPower.fromTensorPower R M a =
      exteriorPower.fromTensorPower R N a ∘ₗ PiTensorProduct.map fun _ : Fin a => f :=
    PiTensorProduct.ext <| MultilinearMap.ext fun _ => by simp [Function.comp_def]
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ := exteriorPower.fromTensorPower_surjective a y
  have h1 := LinearMap.congr_fun (exteriorPower.fromTensorPower_comp_deriv a D_M) z
  have h2 := LinearMap.congr_fun hfrom (PiTensorProduct.deriv (fun _ : Fin a => D_M) z)
  have h3 := LinearMap.congr_fun (PiTensorProduct.map_comp_deriv (fun _ : Fin a => f) fun _ => hf) z
  have h4 := LinearMap.congr_fun (exteriorPower.fromTensorPower_comp_deriv a D_N)
    (PiTensorProduct.map (fun _ : Fin a => f) z)
  have h5 := LinearMap.congr_fun hfrom z
  simp only [LinearMap.comp_apply] at h1 h2 h3 h4 h5 ⊢
  rw [← h1, h2, h3, h4, ← h5]

/-- Powers of `exteriorPower.map a D` equal `exteriorPower.map a (D ^ k)`. -/
theorem map_pow (a : ℕ) (D : Module.End R M) (k : ℕ) :
    exteriorPower.map a D ^ k = exteriorPower.map a (D ^ k) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih, ← exteriorPower.map_comp]
    rfl

/-- Square-zero derivation power evaluation on `exteriorPower.ιMulti R a v`. -/
theorem deriv_pow_ιMulti_of_sq_eq_zero {a : ℕ} {T : Module.End R M} (hT : T ^ 2 = 0)
    (k : ℕ) (v : Fin a → M) :
    (exteriorPower.deriv a T ^ k) (exteriorPower.ιMulti R a v) =
      (k.factorial : R) • ∑ t ∈ (Finset.univ : Finset (Fin a)).powersetCard k,
        exteriorPower.ιMulti R a fun i => if i ∈ t then T (v i) else v i := by
  have h := LinearMap.congr_fun
    (Module.End.comp_pow_eq_pow_comp (exteriorPower.fromTensorPower_comp_deriv a T) k)
    (PiTensorProduct.tprod R v)
  simp only [LinearMap.comp_apply, exteriorPower.fromTensorPower_tprod] at h
  rw [← h, PiTensorProduct.deriv_pow_of_sq_eq_zero (fun _ => hT) k, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum]
  refine congrArg ((k.factorial : R) • ·) (Finset.sum_congr rfl fun t _ => ?_)
  rw [PiTensorProduct.map_tprod, exteriorPower.fromTensorPower_tprod]
  exact congrArg (exteriorPower.ιMulti R a) (funext fun i => by split_ifs <;> rfl)

/-- A pure wedge of homogeneous vectors lies in the sum-of-degrees grade. -/
theorem ιMulti_mem_grade {ι : Type*} [AddCommMonoid ι] (a : ℕ) {G : ι → Submodule R M}
    (p : Fin a → ι) (x : Fin a → M) (hx : ∀ i, x i ∈ G (p i)) :
    exteriorPower.ιMulti R a x ∈
      (TensorPower.PermSplitting.exteriorPower R M a).grade G (∑ i : Fin a, p i) :=
  ⟨PiTensorProduct.tprod R x, PiTensorProduct.tprod_mem_sumGrade (fun _ => G) p x hx,
    exteriorPower.fromTensorPower_tprod a x⟩

/-- `exteriorPower.map a f` shifts the induced exterior-power grading by `a • δ`. -/
theorem map_grade_le {N ι : Type*} [AddCommGroup N] [Module R N] [AddCommMonoid ι] (a : ℕ)
    {G : ι → Submodule R M} {G' : ι → Submodule R N} {f : M →ₗ[R] N} {δ : ι}
    (hf : ∀ d, (G d).map f ≤ G' (d + δ)) (d : ι) :
    ((TensorPower.PermSplitting.exteriorPower R M a).grade G d).map (exteriorPower.map a f) ≤
      (TensorPower.PermSplitting.exteriorPower R N a).grade G' (d + a • δ) := by
  have hfrom : exteriorPower.map a f ∘ₗ exteriorPower.fromTensorPower R M a =
      exteriorPower.fromTensorPower R N a ∘ₗ PiTensorProduct.map fun _ : Fin a => f :=
    PiTensorProduct.ext <| MultilinearMap.ext fun _ => by simp [Function.comp_def]
  change ((PiTensorProduct.sumGrade (fun _ : Fin a => G) d).map
      (exteriorPower.fromTensorPower R M a)).map (exteriorPower.map a f) ≤
    (PiTensorProduct.sumGrade (fun _ : Fin a => G') (d + a • δ)).map
      (exteriorPower.fromTensorPower R N a)
  rw [← Submodule.map_comp, hfrom, Submodule.map_comp]
  simpa [Finset.sum_const, Finset.card_univ] using
    Submodule.map_mono (PiTensorProduct.map_sumGrade_le (δ := fun _ : Fin a => δ) (fun _ => hf) d)

/-- Division-free swap-pairing polarization: any `swap i j`-symmetric sum of pure tensors with
identical factor maps at `i ≠ j` lies in `ker (exteriorPower.fromTensorPower R M n)`. -/
theorem sum_tprod_mem_ker_of_swap_symm {α : Type*} [LinearOrder α] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) {F : Fin n → α → M} (hF : F i = F j)
    {s : Finset (Fin n → α)} (hs : ∀ a ∈ s, a ∘ Equiv.swap i j ∈ s) :
    ∑ a ∈ s, PiTensorProduct.tprod R (fun k => F k (a k)) ∈
      LinearMap.ker (exteriorPower.fromTensorPower R M n) := by
  have hrep : ∀ w : Fin n → M, w i = w j →
      PiTensorProduct.tprod R w ∈ LinearMap.ker (exteriorPower.fromTensorPower R M n) :=
    fun w hw => by
      rw [LinearMap.mem_ker, exteriorPower.fromTensorPower_tprod]
      exact (exteriorPower.ιMulti R n).map_eq_zero_of_eq w hw hij
  have hpair : ∀ (w : Fin n → M) (u v : M),
      PiTensorProduct.tprod R (Function.update (Function.update w i u) j v) +
        PiTensorProduct.tprod R (Function.update (Function.update w i v) j u) ∈
      LinearMap.ker (exteriorPower.fromTensorPower R M n) := fun w u v => by
    have hdiag (z : M) : PiTensorProduct.tprod R (Function.update (Function.update w i z) j z) ∈
        LinearMap.ker (exteriorPower.fromTensorPower R M n) :=
      hrep _ (by simp [hij])
    have hswap (a b : M) : Function.update (Function.update w i a) j b =
        Function.update (Function.update w j b) i a :=
      Function.update_comm (β := fun _ => M) hij a b w
    have hexp : PiTensorProduct.tprod R (Function.update (Function.update w i (u + v)) j (u + v)) =
        PiTensorProduct.tprod R (Function.update (Function.update w i u) j u) +
        PiTensorProduct.tprod R (Function.update (Function.update w i u) j v) +
        (PiTensorProduct.tprod R (Function.update (Function.update w i v) j u) +
        PiTensorProduct.tprod R (Function.update (Function.update w i v) j v)) := by
      rw [MultilinearMap.map_update_add, hswap (u + v) u, hswap (u + v) v,
        MultilinearMap.map_update_add, MultilinearMap.map_update_add,
        ← hswap u u, ← hswap v u, ← hswap u v, ← hswap v v]
      abel
    have hsub := sub_mem (sub_mem (hdiag (u + v)) (hdiag u)) (hdiag v)
    rw [hexp] at hsub
    convert hsub using 1
    abel
  have hsplit : s = (s.filter fun a => a i = a j) ∪
      ((s.filter fun a => a i < a j) ∪ (s.filter fun a => a j < a i)) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      rcases lt_trichotomy (a i) (a j) with h | h | h
      · exact Or.inr (Or.inl ⟨ha, h⟩)
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr (Or.inr ⟨ha, h⟩)
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hd1 : Disjoint (s.filter fun a => a i = a j)
      ((s.filter fun a => a i < a j) ∪ (s.filter fun a => a j < a i)) :=
    Finset.disjoint_left.mpr fun a ha h => by
      simp only [Finset.mem_filter, Finset.mem_union] at ha h
      rcases h with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · exact ne_of_lt hlt ha.2
      · exact ne_of_gt hgt ha.2
  have hd2 : Disjoint (s.filter fun a => a i < a j) (s.filter fun a => a j < a i) :=
    Finset.disjoint_left.mpr fun a h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
  refine add_mem (Submodule.sum_mem _ fun a ha => hrep _ ?_) ?_
  · rw [hF, (Finset.mem_filter.mp ha).2]
  · have hbij : ∑ a ∈ s.filter (fun a => a j < a i), PiTensorProduct.tprod R (fun k => F k (a k)) =
        ∑ a ∈ s.filter (fun a => a i < a j),
          PiTensorProduct.tprod R (fun k => F k (a (Equiv.swap i j k))) :=
      Finset.sum_nbij' (· ∘ Equiv.swap i j) (· ∘ Equiv.swap i j)
        (fun a ha => by
          rcases Finset.mem_filter.mp ha with ⟨has, hgt⟩
          exact Finset.mem_filter.mpr ⟨hs a has, by simpa using hgt⟩)
        (fun a ha => by
          rcases Finset.mem_filter.mp ha with ⟨has, hlt⟩
          exact Finset.mem_filter.mpr ⟨hs a has, by simpa using hlt⟩)
        (fun a _ => funext fun k => by simp) (fun a _ => funext fun k => by simp)
        (fun a _ => congrArg (PiTensorProduct.tprod R) (funext fun k => by simp))
    rw [hbij, ← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hupd (σ : Equiv.Perm (Fin n)) (hfix : ∀ k, k ≠ i → k ≠ j → σ k = k) :
        (fun k => F k (a (σ k))) =
          Function.update (Function.update (fun k => F k (a k)) i (F i (a (σ i)))) j
            (F i (a (σ j))) :=
      funext fun k => by
        by_cases hkj : k = j
        · subst hkj
          simp [hF]
        · by_cases hki : k = i
          · subst hki
            simp [hkj]
          · simp [hki, hkj, hfix k hki hkj]
    have h1 := hupd 1 (fun _ _ _ => rfl)
    dsimp only [Equiv.Perm.coe_one, id_eq] at h1
    rw [h1, hupd (Equiv.swap i j) (fun _ => Equiv.swap_apply_of_ne_of_ne)]
    simpa using hpair (fun k => F k (a k)) (F i (a i)) (F i (a j))

/-- Unconditional homogeneity of `ker (exteriorPower.fromTensorPower R M a)` with respect to any
internal `[AddCommMonoid ι]`-grading `G` on `M` (no `IsUnit a!` or characteristic hypothesis). -/
theorem iSup_inf_ker_fromTensorPower {ι : Type*} [AddCommMonoid ι] [DecidableEq ι] (a : ℕ)
    {G : ι → Submodule R M} (hG : DirectSum.IsInternal G) :
    ⨆ d : ι, LinearMap.ker (exteriorPower.fromTensorPower R M a) ⊓
        PiTensorProduct.sumGrade (fun _ : Fin a => G) d =
      LinearMap.ker (exteriorPower.fromTensorPower R M a) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ := hG.chooseDecomposition G
  refine le_antisymm (iSup_le fun _ => inf_le_left) ?_
  conv_lhs => rw [exteriorPower.ker_fromTensorPower R M a]
  rw [Submodule.span_le]
  rintro _ ⟨v, i, j, hij, hv, rfl⟩
  let s : Finset (Fin a → ι) := Fintype.piFinset fun k => (DirectSum.decompose G (v k)).support
  have hdecomp : v = fun k =>
      ∑ ν ∈ (DirectSum.decompose G (v k)).support, (DirectSum.decompose G (v k) ν : M) :=
    funext fun k => (DirectSum.sum_support_decompose G (v k)).symm
  change PiTensorProduct.tprod R v ∈ _
  rw [hdecomp, (PiTensorProduct.tprod R).map_sum_finset,
    ← Finset.sum_fiberwise_of_maps_to (t := s.image fun f => ∑ k : Fin a, f k)
      (fun _ hf => Finset.mem_image_of_mem _ hf)]
  refine Submodule.sum_mem _ fun d _ => Submodule.mem_iSup_of_mem d ⟨?_, ?_⟩
  · refine sum_tprod_mem_ker_of_swap_symm (F := fun k ν => (DirectSum.decompose G (v k) ν : M)) hij
      (funext fun ν => by rw [hv]) fun f hf => ?_
    rcases Finset.mem_filter.mp hf with ⟨hfs, hsum⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_,
      (Equiv.sum_comp (Equiv.swap i j) f).trans hsum⟩
    have hk := Fintype.mem_piFinset.mp hfs (Equiv.swap i j k)
    by_cases hki : k = i
    · subst hki
      simpa [hv] using hk
    · by_cases hkj : k = j
      · subst hkj
        simpa [hv] using hk
      · simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using hk
  · refine Submodule.sum_mem _ fun f hf => ?_
    exact (Finset.mem_filter.mp hf).2 ▸
      PiTensorProduct.tprod_mem_sumGrade (fun _ : Fin a => G) f _ fun k =>
        (DirectSum.decompose G (v k) (f k)).2

/-- Unconditional internal sum-grading on `⋀[R]^a M` over any `[CommRing R]`,
`[AddCommMonoid ι] [DecidableEq ι]`, and all `a : ℕ` (dropping `IsUnit a!`). -/
theorem isInternal_grade {ι : Type*} [AddCommMonoid ι] [DecidableEq ι] (a : ℕ)
    {G : ι → Submodule R M} (hG : DirectSum.IsInternal G) :
    DirectSum.IsInternal ((TensorPower.PermSplitting.exteriorPower R M a).grade G) :=
  (PiTensorProduct.isInternal_sumGrade fun _ : Fin a => hG).map_of_surjective
    (exteriorPower.fromTensorPower_surjective a) (iSup_inf_ker_fromTensorPower a hG)

end ExteriorCalc

end exteriorPower
