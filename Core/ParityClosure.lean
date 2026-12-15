/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExpAlgInstances
import Core.ExpAlgParity
import ForMathlib.LinearAlgebra.ExteriorAlgebra.PoincareDuality

/-!
# Ring-Level Retracts, Parameter-Free Lucas Parity Closure, and Exterior Poincaré Closure

Establishes the universal parity closure engines in `Core/`:
1. Ring-level comultiplication retract `Core.GradedExpAlg.comulRetract`, ring-level nilpotency
   `Core.GradedExpAlg.isNilpotent_map_one_add_sub_one`, zero-nilpotent `Core.hasLayerParity_zero`,
   and universal `c = 1` layer parity `Core.GradedExpAlg.hasLayerParity_tensor_one`.
2. Parameter-free Lucas parity closure `Core.GradedExpAlg.hasParity_of_prime_pow` and low-degree
   transfer `Core.GradedExpAlg.hasParity_of_lt_prime` (all primes `p`; at `p = 2`, non-vacuous
   specifically when `δ` is even and `m` is odd, asserting `2`-freeness), plus the odd-prime
   (`p ≠ 2`) sub-`p^2` corollary `Core.GradedExpAlg.hasParity_of_lt_sq`.
3. Exterior Poincaré duality for `blockCount` and `HasParity`
   (`Core.blockCount_exteriorPower_poincareDual`, `Core.hasParity_exteriorPower_poincareDual_iff`),
   parameter-free all-degree exterior parity closure `Core.hasParity_exteriorPower_all` (all primes
   `p`; at `p = 2`, non-vacuous specifically when `δ` is even — forcing `Even (finrank K V)` — and
   `m` is odd), and odd-prime (`p ≠ 2`) single-block closure `Core.hasParity_exteriorPower_jordan`.
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Module.End

/-- For the zero endomorphism over an arbitrary nontrivial `[Ring R]`, `blockCount 0 c` is
`Module.finrank R M` when `c = 1` and `0` otherwise. -/
theorem blockCount_zero {R M : Type*} [Ring R] [Nontrivial R] [AddCommGroup M] [Module R M]
    (c : ℕ) :
    blockCount (0 : Module.End R M) c = if c = 1 then Module.finrank R M else 0 := by
  rcases c with _ | _ | c
  · simp [blockCount]
  · simpa [blockCount] using (BottomLayer.zeroZeroEquiv (R := R) (M := M)).finrank_eq
  · have := BottomLayer.subsingleton_zero (R := R) (M := M) (k := c + 1) (Nat.succ_pos c)
    simp [blockCount, Module.finrank_zero_of_subsingleton]

/-- From `HasParity p N ε`, any non-`p`-divisible block size `c` of opposite parity to `ε`
occurs with multiplicity `0` (automatically ruling out `c = 0` via `dvd_zero p`, so this holds
uniformly for `p = 0` and every prime `p`). -/
theorem HasParity.blockCount_eq_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {p ε c : ℕ} {N : Module.End R M} (h : HasParity p N ε)
    (hpc : ¬ p ∣ c) (hmod : c % 2 ≠ ε % 2) :
    blockCount N c = 0 :=
  by_contra fun hne =>
    hmod (h c (Nat.pos_of_ne_zero fun hc0 => hpc (hc0 ▸ dvd_zero p)) hpc hne)

/-- An endomorphism `g : Module.End R M` is *even-block unipotent* when `g - 1` is nilpotent and
has zero Jordan blocks of every odd size. -/
structure IsEvenUnipotent {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (g : Module.End R M) : Prop where
  isNilpotent : IsNilpotent (g - 1)
  odd_blockCount_eq_zero : ∀ m, Odd m → blockCount (g - 1) m = 0

/-- Every occurring Jordan block size of `g - 1` for an even-block unipotent `g` is even. -/
theorem IsEvenUnipotent.even_of_blockCount_ne_zero {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {g : Module.End R M} (hg : IsEvenUnipotent g) {c : ℕ}
    (hc : blockCount (g - 1) c ≠ 0) : Even c :=
  Nat.not_odd_iff_even.mp fun ho => hc (hg.odd_blockCount_eq_zero c ho)

/-- Polymorphic single-layer `HasLayerParity` characterization over an arbitrary nontrivial
`[Ring R]` and independent module universes: if `j₀ < p - 1`, `BottomLayer N (j - 1)` vanishes for
all `j - 1 ≠ j₀` (`1 ≤ j < p`), and `e : BottomLayer N j₀ ≃ₗ[R] W` intertwines
`BottomLayer.map hcomm j₀` with `f : Module.End R W`, then `HasLayerParity p N g ε` holds iff
`HasParity p (f - 1) (ε + j₀)`. -/
theorem hasLayerParity_iff_of_single_layer {R M W : Type*} [Ring R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
    {N g : Module.End R M} {f : Module.End R W} {p j₀ ε : ℕ}
    (hj₀ : j₀ < p - 1) (hcomm : g ∘ₗ N = N ∘ₗ g)
    (hsub : ∀ j, 1 ≤ j → j < p → j - 1 ≠ j₀ → Subsingleton (BottomLayer N (j - 1)))
    (e : BottomLayer N j₀ ≃ₗ[R] W)
    (he : e.toLinearMap ∘ₗ BottomLayer.map hcomm j₀ = f ∘ₗ e.toLinearMap) :
    HasLayerParity p N g ε ↔ HasParity p (f - 1) (ε + j₀) := by
  have hsub_eq : BottomLayer.map (intertwine_sub_one hcomm) j₀ =
      BottomLayer.map hcomm j₀ - 1 :=
    LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl
  have he' : e.toLinearMap ∘ₗ BottomLayer.map (intertwine_sub_one hcomm) j₀ =
      (f - 1) ∘ₗ e.toLinearMap := by
    rw [hsub_eq]
    exact intertwine_sub_one_iff.mpr he
  constructor
  · intro h
    have hpar0 := h.2 (j₀ + 1) (Nat.succ_pos j₀) (by omega)
    have hε : ε + (j₀ + 1) - 1 = ε + j₀ := by omega
    rw [Nat.add_sub_cancel, hε] at hpar0
    exact (hasParity_iff_of_equiv e he').mp hpar0
  · intro hf
    refine ⟨hcomm, fun j hj1 hjp => ?_⟩
    by_cases hj : j - 1 = j₀
    · have hε : ε + j - 1 = ε + j₀ := by omega
      rw [hj, hε]
      exact (hasParity_iff_of_equiv e he').mpr hf
    · have := hsub j hj1 hjp hj
      exact HasParity.of_subsingleton _

end Module.End

namespace Core

universe u

section RingClosure

/-- Canonical right-unit equivalence `U ⊗[R] (Fin 1 → R) ≃ₗ[R] U`. -/
noncomputable def tensorOneEquiv (R U : Type*) [CommRing R] [AddCommGroup U] [Module R U] :
    U ⊗[R] (Fin 1 → R) ≃ₗ[R] U :=
  (TensorProduct.congr (.refl R U) (LinearEquiv.funUnique (Fin 1) R R)).trans
    (TensorProduct.rid R U)

/-- Shift-vanishing and right-tensor intertwining identities for `tensorOneEquiv`. -/
theorem tensorOne_identities {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    (g : Module.End R U) :
    (1 : Module.End R (U ⊗[R] (Fin 1 → R))) + (JordanBlock.shift R 1).lTensor U = LinearMap.id ∧
      (tensorOneEquiv R U).toLinearMap ∘ₗ g.rTensor (Fin 1 → R) =
        g ∘ₗ (tensorOneEquiv R U).toLinearMap := by
  refine ⟨?_, TensorProduct.ext' fun _ _ => by simp [tensorOneEquiv]⟩
  rw [show JordanBlock.shift R 1 = 0 by
      simpa using JordanBlock.shift_pow_eq_zero_of_le R (le_refl 1),
    LinearMap.lTensor_zero, add_zero, Module.End.one_eq_id]

/-- For the zero nilpotent `D = 0` over an arbitrary nontrivial `[Ring R]`, `HasLayerParity p 0 x ε`
holds whenever `HasParity p (x - 1) ε`. -/
theorem hasLayerParity_zero {R M : Type*} [Ring R] [Nontrivial R] [AddCommGroup M] [Module R M]
    {p ε : ℕ} {x : Module.End R M} (hpar : HasParity p (x - 1) ε) :
    HasLayerParity p (0 : Module.End R M) x ε := by
  have hcomm : x ∘ₗ (0 : Module.End R M) = (0 : Module.End R M) ∘ₗ x := by
    rw [comp_zero, zero_comp]
  refine ⟨hcomm, fun c hc1 _ => ?_⟩
  rcases eq_or_lt_of_le hc1 with rfl | hc2
  · exact (hasParity_iff_of_equiv (BottomLayer.zeroZeroEquiv (R := R) (M := M))
      (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl)).mpr hpar
  · have := BottomLayer.subsingleton_zero (R := R) (M := M) (k := c - 1) (by omega)
    exact HasParity.of_subsingleton _

/-- For the zero nilpotent `D = 0` over an arbitrary nontrivial `[Ring R]` with `1 < p`,
`HasLayerParity p 0 x ε` is equivalent to `HasParity p (x - 1) ε`. -/
theorem hasLayerParity_zero_iff {R M : Type*} [Ring R] [Nontrivial R] [AddCommGroup M]
    [Module R M] {p ε : ℕ} (hp1 : 1 < p) {x : Module.End R M} :
    HasLayerParity p (0 : Module.End R M) x ε ↔ HasParity p (x - 1) ε :=
  ⟨fun h => (hasParity_iff_of_equiv (BottomLayer.zeroZeroEquiv (R := R) (M := M))
      (LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl)).mp
        (h.layer_parity 1 le_rfl hp1), hasLayerParity_zero⟩

/-- Ring-level `c = 1` layer-parity reduction for any `GradedExpAlg R`, arbitrary module `U`,
arbitrary `g : Module.End R U`, and arbitrary `p, m, ε : ℕ`. -/
theorem GradedExpAlg.hasLayerParity_tensor_one {R U : Type u} [CommRing R] [Nontrivial R]
    [AddCommGroup U] [Module R U] (F : GradedExpAlg R) {p m ε : ℕ} (g : Module.End R U)
    (hpar : HasParity p (F.map m g - 1) ε) :
    HasLayerParity p
      (F.map m (1 + (JordanBlock.shift R 1).lTensor U) - 1)
      (F.map m (g.rTensor (Fin 1 → R))) ε := by
  obtain ⟨h1, h2⟩ := tensorOne_identities g
  refine (hasLayerParity_iff_of_equiv (F.mapEquiv m (tensorOneEquiv R U)) ?_ ?_).mpr
    (hasLayerParity_zero hpar)
  · rw [h1, F.map_id, ← Module.End.one_eq_id, sub_self, comp_zero, zero_comp]
  · exact (F.map_comp m _ _).symm.trans ((congrArg (F.map m) h2).trans (F.map_comp m _ _))

/-- Ring-level binomial comultiplication retract of `F.obj V n` into
`F.obj V k ⊗ F.obj V (n - k)` whenever `IsUnit ((n.choose k : ℕ) : R)`. -/
noncomputable def GradedExpAlg.comulRetract {R V : Type u} [CommRing R]
    [AddCommGroup V] [Module R V] (F : GradedExpAlg R) {D : Module.End R V}
    {n : ℕ} (k : Fin (n + 1)) (hu : IsUnit ((n.choose k.1 : ℕ) : R)) :
    SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R)
      (F.map n (1 + D) - 1)
      (groupTensor (F.map k.1 (1 + D) - 1) (F.map (n - k.1) (1 + D) - 1)) where
  i := F.comulComponent (V := V) n k
  r := (hu.unit⁻¹ : Rˣ) • F.mulComponent (V := V) n k
  retract := by
    rw [smul_comp]
    dsimp only [GradedExpAlg.mulComponent, GradedExpAlg.comulComponent]
    rw [F.mul_comp_comul V n k, Units.smul_def, ← Nat.cast_smul_eq_nsmul R, smul_smul,
      show ((hu.unit⁻¹ : Rˣ) : R) * ((n.choose k.1 : ℕ) : R) = 1 by simp, one_smul]
  intertwine_i := tensorMap_sub_one (F.map k.1 (1 + D)) (F.map (n - k.1) (1 + D)) ▸
    intertwine_sub_one_iff.mpr (F.comulComponent_natural (1 + D) n k).symm
  intertwine_r := tensorMap_sub_one (F.map k.1 (1 + D)) (F.map (n - k.1) (1 + D)) ▸
    intertwine_sub_one_iff.mpr (by rw [smul_comp, comp_smul, F.mulComponent_natural])

/-- Ring-level nilpotency propagation: if `D` is nilpotent over `[CommRing R]` with `p.Prime` and
`(p : R) = 0`, then `F.map m (1 + D) - 1` is nilpotent for every degree `m`. -/
theorem GradedExpAlg.isNilpotent_map_one_add_sub_one {R V : Type u} [CommRing R]
    [AddCommGroup V] [Module R V] {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (F : GradedExpAlg R) {D : Module.End R V} (hD : IsNilpotent D) (m : ℕ) :
    IsNilpotent (F.map m (1 + D) - 1) := by
  obtain ⟨r, hr⟩ := hD
  exact ⟨p ^ r, F.map_one_add_sub_one_pow_eq_zero (Nat.one_le_pow r p hp.pos)
    (choose_prime_pow_eq_zero_of_natCast_eq_zero hp hp0 r)
    (pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hr) m⟩

/-- Nilpotency, exact Jordan-block support, and `1 + shift = unip` identity for a finite product
of Jordan shift blocks over any `[DivisionRing K]` and `[Finite ι]`. -/
theorem piMap_shift_unip_data {K : Type*} [DivisionRing K] {ι : Type*} [Finite ι] (d : ι → ℕ) :
    IsNilpotent (LinearMap.piMap fun i => JordanBlock.shift K (d i)) ∧
    (∀ c, blockCount (LinearMap.piMap fun i => JordanBlock.shift K (d i)) c ≠ 0 ↔
      ∃ i, d i ≠ 0 ∧ c = d i) ∧
    (1 : Module.End K _) + (LinearMap.piMap fun i => JordanBlock.shift K (d i)) =
      LinearMap.piMap fun i => JordanBlock.unip K (d i) := by
  cases nonempty_fintype ι
  refine ⟨⟨∑ i, d i, piMap_shift_pow_eq_zero fun i =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩, ?_,
    LinearMap.ext fun _ => funext fun _ => rfl⟩
  intro c
  rw [blockCount_piMap, ne_eq, Finset.sum_eq_zero_iff]
  simp [blockCount_shift]

end RingClosure

section LucasClosure

variable {K V : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Equivariant binomial layer-parity step for any `GradedExpAlg K` via `F.comulRetract`
(`k ≤ n` is derived from `¬ p ∣ n.choose k`). Subsumes univariate `HasParity` at `D = 0`. -/
theorem GradedExpAlg.hasLayerParity_of_choose_not_dvd (F : GradedExpAlg K)
    {D x : Module.End K V} (hD : D ^ p = 0) (hx : IsNilpotent (x - 1))
    {n k ε₁ ε₂ : ℕ} (hch : ¬ p ∣ n.choose k)
    (h₁ : HasLayerParity p (F.map k (1 + D) - 1) (F.map k x) ε₁)
    (h₂ : HasLayerParity p (F.map (n - k) (1 + D) - 1) (F.map (n - k) x) ε₂) :
    HasLayerParity p (F.map n (1 + D) - 1) (F.map n x) (ε₁ + ε₂ + 1) := by
  have hkn : k ≤ n := not_lt.mp fun hlt =>
    hch (by rw [Nat.choose_eq_zero_of_lt hlt]; exact dvd_zero p)
  have hnil : ∀ m, IsNilpotent (F.map m x - 1) := fun m => by
    simpa [add_sub_cancel] using
      F.isNilpotent_map_one_add_sub_one Fact.out (CharP.cast_eq_zero K p) hx m
  have hten := hasLayerParity_tensor
    (F.map_one_add_sub_one_pow_p_eq_zero hD k)
    (F.map_one_add_sub_one_pow_p_eq_zero hD (n - k)) h₁ h₂
    (fun c _ _ => let ⟨r, hr⟩ := hnil k; ⟨r, BottomLayer.map_pow_eq_zero _ hr (c - 1)⟩)
    (fun c _ _ => let ⟨r, hr⟩ := hnil (n - k); ⟨r, BottomLayer.map_pow_eq_zero _ hr (c - 1)⟩)
  exact hten.1.of_retract
    (F.comulRetract ⟨k, Nat.lt_succ_of_le hkn⟩ (Ring.isUnit_natCast_of_not_dvd hch))
    (F.comulComponent_natural x n _).symm
    (by simp [GradedExpAlg.comulRetract, smul_comp, comp_smul, F.mulComponent_natural])

/-- Parameter-free equivariant Lucas layer-parity closure for any `GradedExpAlg K` and prime `p`.
At `p = 2`, non-vacuous specifically when `m * (δ + 1) + 1` is even (asserting `2`-freeness on
layer `0`). Subsumes univariate `HasParity` closure at `D = 0`. -/
theorem GradedExpAlg.hasLayerParity_of_prime_pow (F : GradedExpAlg K) {D x : Module.End K V}
    {δ : ℕ} (hD : D ^ p = 0) (hx : IsNilpotent (x - 1)) {m : ℕ}
    (hpow : ∀ j, p ^ j ≤ m →
      HasLayerParity p (F.map (p ^ j) (1 + D) - 1) (F.map (p ^ j) x) (p ^ j * (δ + 1) + 1)) :
    HasLayerParity p (F.map m (1 + D) - 1) (F.map m x) (m * (δ + 1) + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [F.map_zero_eq (1 + D) LinearMap.id, F.map_zero_eq x LinearMap.id, F.map_id,
        ← Module.End.one_eq_id, sub_self]
      simpa using hasLayerParity_zero (R := K) (M := F.obj V 0) (p := p) (x := 1)
        (by simpa using HasParity.zero (R := K) (M := F.obj V 0) (p := p))
    · let s := m.factorization p
      have hle : p ^ s ≤ m := Nat.le_of_dvd hmpos (Nat.ordProj_dvd m p)
      rcases eq_or_lt_of_le hle with hEq | hlt
      · exact hEq ▸ hpow s hle
      · have hstep := F.hasLayerParity_of_choose_not_dvd hD hx
          (Nat.not_dvd_choose_ordProj Fact.out (Nat.ne_of_gt hmpos)) (hpow s hle)
          (ih (m - p ^ s) (Nat.sub_lt hmpos (pow_pos (Fact.out : p.Prime).pos s)) fun j hj =>
            hpow j (hj.trans (Nat.sub_le m _)))
        have hadd : p ^ s * (δ + 1) + (m - p ^ s) * (δ + 1) = m * (δ + 1) := by
          rw [← add_mul, Nat.add_sub_of_le hle]
        exact hstep.congr_mod (by omega)

private theorem GradedExpAlg.hasParity_of_prime_pow_zero (F : GradedExpAlg K)
    {D : Module.End K V} {δ m : ℕ} (hD : IsNilpotent D)
    (hpow : ∀ j, p ^ j ≤ m → HasParity p (F.map (p ^ j) (1 + D) - 1) (p ^ j * (δ + 1) + 1)) :
    HasParity p (F.map m (1 + D) - 1) (m * (δ + 1) + 1) := by
  have hzero : ∀ r, F.map r (1 + (0 : Module.End K V)) - 1 = 0 := fun r => by
    rw [add_zero, Module.End.one_eq_id, F.map_id, ← Module.End.one_eq_id, sub_self]
  have h := F.hasLayerParity_of_prime_pow (D := 0) (x := 1 + D) (δ := δ) (m := m)
    (zero_pow (Fact.out : p.Prime).ne_zero) (by simpa using hD) fun j hj => by
      rw [hzero]; exact hasLayerParity_zero (hpow j hj)
  rw [hzero] at h
  exact (hasLayerParity_zero_iff (Fact.out : p.Prime).one_lt).mp h

/-- Low-degree (`a < p`) automatic parity transfer for any nilpotent endomorphism `D` and prime `p`
(at `p = 2`, `a < 2` restricts to `a = 0, 1`, non-vacuous when `ε` is even and `a = 1`). -/
theorem GradedExpAlg.hasParity_of_lt_prime (F : GradedExpAlg K) {D : Module.End K V} {ε a : ℕ}
    (ha : a < p) (hD : IsNilpotent D) (h : HasParity p D ε) :
    HasParity p (F.map a (1 + D) - 1) (a * (ε + 1) + 1) :=
  F.hasParity_of_prime_pow_zero hD fun j hj => by
    obtain rfl : j = 0 := by
      by_contra hj0
      have : p ≤ p ^ j := le_self_pow₀ (Fact.out : p.Prime).one_le hj0
      omega
    have h1 : (F.oneEquiv V).toLinearMap ∘ₗ (F.map 1 (1 + D) - 1) =
        D ∘ₗ (F.oneEquiv V).toLinearMap := by
      have hnat := intertwine_sub_one_iff.mpr (F.oneEquiv_natural (1 + D))
      rwa [show (1 + D : Module.End K V) - 1 = D by abel] at hnat
    exact ((hasParity_iff_of_equiv (F.oneEquiv V) h1).mpr h).congr_mod (by simp [pow_zero]; omega)

/-- Sub-`p^2` parity closure from degree `1` and degree `p` (odd prime `p ≠ 2`). -/
theorem GradedExpAlg.hasParity_of_lt_sq (F : GradedExpAlg K) {D : Module.End K V} {δ m : ℕ}
    (hp2 : p ≠ 2) (hD : IsNilpotent D) (hDpar : HasParity p D δ)
    (hp_par : HasParity p (F.map p (1 + D) - 1) (p * (δ + 1) + 1)) (hm : m < p ^ 2) :
    HasParity p (F.map m (1 + D) - 1) (m * (δ + 1) + 1) :=
  F.hasParity_of_prime_pow_zero hD fun j hj => by
    rcases j with _ | _ | j'
    · exact F.hasParity_of_lt_prime (Fact.out : p.Prime).one_lt hD hDpar
    · exact (pow_one p).symm ▸ hp_par
    · have : p ^ 2 ≤ p ^ (j' + 1 + 1) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      omega

end LucasClosure

section PoincareParity

/-- Exact `blockCount` Poincaré duality for `exteriorPower.map` over an arbitrary `[Field K]`
whenever `LinearMap.det g.toLinearMap = 1`. -/
theorem blockCount_exteriorPower_poincareDual {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {k l : ℕ} (hkl : k + l = Module.finrank K V)
    (g : V ≃ₗ[K] V) (hdet : LinearMap.det g.toLinearMap = 1) (c : ℕ) :
    blockCount (exteriorPower.map k g.toLinearMap - 1) c =
      blockCount (exteriorPower.map l g.toLinearMap - 1) c := by
  rcases c with _ | r
  · simp [blockCount]
  · simp only [blockCount, Nat.succ_ne_zero, ↓reduceIte]
    exact exteriorPower.finrank_bottomLayer_poincareDual hkl g hdet r

/-- Exact `HasParity` Poincaré duality for `exteriorPower.map` over an arbitrary `[Field K]`
whenever `LinearMap.det g.toLinearMap = 1`. -/
theorem hasParity_exteriorPower_poincareDual_iff {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {p k l ε : ℕ} (hkl : k + l = Module.finrank K V)
    (g : V ≃ₗ[K] V) (hdet : LinearMap.det g.toLinearMap = 1) :
    HasParity p (exteriorPower.map k g.toLinearMap - 1) ε ↔
      HasParity p (exteriorPower.map l g.toLinearMap - 1) ε :=
  ⟨fun h c hc hpc hne => h c hc hpc (blockCount_exteriorPower_poincareDual hkl g hdet c ▸ hne),
   fun h c hc hpc hne => h c hc hpc
     ((blockCount_exteriorPower_poincareDual hkl g hdet c).symm ▸ hne)⟩

/-- Parameter-free all-degree exterior parity closure for any `[Module.Finite K V]`, nilpotent `D`,
and prime `p`: prime-power degrees with `2 * p ^ j ≤ finrank K V` determine all exterior degrees
`m : ℕ` whenever `Even (finrank K V * (δ + 1))`. At `p = 2`, this is non-vacuous specifically when
`δ` is even (forcing `Even (finrank K V)`) and `m` is odd (asserting `2`-freeness). -/
theorem hasParity_exteriorPower_all {K V : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {D : Module.End K V} {δ : ℕ}
    (hD : IsNilpotent D) (heven : Even (Module.finrank K V * (δ + 1)))
    (hpow : ∀ j, 2 * p ^ j ≤ Module.finrank K V →
      HasParity p (exteriorPower.map (p ^ j) (1 + D) - 1) (p ^ j * (δ + 1) + 1)) (m : ℕ) :
    HasParity p (exteriorPower.map m (1 + D) - 1) (m * (δ + 1) + 1) := by
  have hle_half : ∀ r, 2 * r ≤ Module.finrank K V →
      HasParity p (exteriorPower.map r (1 + D) - 1) (r * (δ + 1) + 1) := fun r hr => by
    rw [← exteriorExpAlg_map]
    exact (exteriorExpAlg K).hasParity_of_prime_pow_zero (δ := δ) hD fun j hj => by
      rw [exteriorExpAlg_map]
      exact hpow j (by omega)
  by_cases hgt : Module.finrank K V < m
  · have := exteriorPower.subsingleton_of_finrank_lt (R := K) hgt
    exact HasParity.of_subsingleton _
  · by_cases hhalf : 2 * m ≤ Module.finrank K V
    · exact hle_half m hhalf
    · have hmd : m ≤ Module.finrank K V := not_lt.mp hgt
      have hl := hle_half (Module.finrank K V - m) (by omega)
      obtain ⟨u, hu⟩ := hD.isUnit_one_add
      let g : V ≃ₗ[K] V := LinearEquiv.ofLinearMap (1 + D) (↑u⁻¹ : Module.End K V)
        (by rw [← Module.End.mul_eq_comp, ← hu]; exact u.mul_inv)
        (by rw [← Module.End.mul_eq_comp, ← hu]; exact u.inv_mul)
      have hpar := (hasParity_exteriorPower_poincareDual_iff (p := p)
        (k := m) (l := Module.finrank K V - m) (by omega) g
        (sub_eq_zero.mp (isNilpotent_det_sub_one_of_sub_one
          (by simpa [g] using hD)).eq_zero)).mpr hl
      refine hpar.congr_mod ?_
      rcases heven with ⟨t, ht⟩
      have hsum : (Module.finrank K V - m) * (δ + 1) + m * (δ + 1) = t + t := by
        rw [← add_mul, Nat.sub_add_cancel hmd, ht]
      omega

/-- Parameter-free prime-power exterior parity closure for a single Jordan block `J_d`
(odd prime `p ≠ 2`, both even and odd `d`): prime-power degrees `p ^ j` (`1 ≤ j`, `2 * p ^ j ≤ d`)
determine all exterior powers `⋀^m(J_d)`. -/
theorem hasParity_exteriorPower_jordan {K : Type u} [Field K] {p d : ℕ}
    [Fact p.Prime] [CharP K p] (_hp2 : p ≠ 2)
    (hpow : ∀ j, 1 ≤ j → 2 * p ^ j ≤ d →
      HasParity p (exteriorPower.map (p ^ j) (JordanBlock.unip K d) - 1)
        (p ^ j * (d - 1) + 1)) (m : ℕ) :
    HasParity p (exteriorPower.map m (JordanBlock.unip K d) - 1) (m * (d - 1) + 1) := by
  have hmod : ∀ r, 1 ≤ d → (r * (d - 1) + 1) % 2 = (r * (d + 1) + 1) % 2 := fun r hd => by
    have : r * (d + 1) + 1 = r * (d - 1) + 1 + 2 * r := by
      rw [show d + 1 = (d - 1) + 2 by omega]
      ring
    omega
  have hpar := hasParity_exteriorPower_all (K := K) (V := Fin d → K) (p := p)
    (D := JordanBlock.shift K d) (δ := d) ⟨d, JordanBlock.shift_pow_self K d⟩
    (by simpa [Module.finrank_fin_fun] using Nat.even_mul_succ_self d)
    (fun j hj => by
      rw [Module.finrank_fin_fun] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [← exteriorExpAlg_map]
        exact (exteriorExpAlg K).hasParity_of_lt_prime (a := 1) (Fact.out : p.Prime).one_lt
          ⟨d, JordanBlock.shift_pow_self K d⟩ (HasParity.shift fun _ => rfl)
      · have hd1 : 1 ≤ d := by
          have := Nat.one_le_pow j p (Fact.out : p.Prime).pos
          omega
        exact (hpow j hj1 hj).congr_mod (hmod (p ^ j) hd1)) m
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · rcases m with _ | m
    · exact hpar
    · have := exteriorPower.subsingleton_of_finrank_lt (R := K) (M := Fin 0 → K) (m := m + 1)
        (by simp)
      exact HasParity.of_subsingleton _
  · exact hpar.congr_mod (hmod m hd1).symm

end PoincareParity

section JordanBlockLift

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Lift single-Jordan-block parity to an arbitrary finite-dimensional nilpotent endomorphism `D`
with uniform Jordan-block parity `∀ c, blockCount D c ≠ 0 → c % 2 = δ % 2` for any
`F : GradedExpAlg K` and any prime `p`. At `p = 2`, every even block is `2`-free so `HasParity 2`
constrains only odd blocks (which satisfy `c % 2 = 1`), matching `hasParity_of_prime_pow` and
`hasParity_exteriorPower_all`; for odd primes `p`, all non-free block sizes are constrained. -/
theorem GradedExpAlg.hasParity_of_jordanBlock {V : Type u}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (F : GradedExpAlg K) {D : Module.End K V} {δ : ℕ} (hD : IsNilpotent D)
    (hpar : ∀ c, blockCount D c ≠ 0 → c % 2 = δ % 2)
    (hsingle : ∀ d, blockCount D d ≠ 0 → ∀ m,
      HasParity p (F.map m (JordanBlock.unip K d) - 1) (m * (d - 1) + 1)) (m : ℕ) :
    HasParity p (F.map m (1 + D) - 1) (m * (δ + 1) + 1) := by
  have hpi : ∀ (r : ℕ) (sz : Fin r → ℕ), (∀ i, 1 ≤ sz i) → (∀ i, sz i % 2 = δ % 2) →
      (∀ i m, HasParity p (F.map m (JordanBlock.unip K (sz i)) - 1) (m * (sz i - 1) + 1)) →
      ∀ m, HasParity p (F.map m (1 + LinearMap.piMap fun i => JordanBlock.shift K (sz i)) - 1)
        (m * (δ + 1) + 1) := by
    intro r
    induction r with
    | zero =>
      intro sz _ _ _ m
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rw [F.map_zero_eq _ LinearMap.id, F.map_id, ← Module.End.one_eq_id, sub_self]
        simpa using HasParity.zero (R := K) (M := F.obj (∀ i : Fin 0, Fin (sz i) → K) 0)
      · have := F.subsingleton_of_subsingleton_of_pos (V := ∀ i : Fin 0, Fin (sz i) → K) hmpos
        exact HasParity.of_subsingleton _
    | succ r ih =>
      intro sz hsz hszp hszs m
      let e := (F.mapEquiv m (piSuccEquiv (R := K) sz)).trans (F.prodEquiv _ _ m)
      have he : e.toLinearMap ∘ₗ
          (F.map m (1 + LinearMap.piMap fun i => JordanBlock.shift K (sz i)) - 1) =
          (DirectSum.lmap fun k : Fin (m + 1) =>
            groupTensor (F.map k.1 (JordanBlock.unip K (sz 0)) - 1)
              (F.map (m - k.1) (1 + LinearMap.piMap fun i : Fin r =>
                JordanBlock.shift K (sz i.succ)) - 1)) ∘ₗ e.toLinearMap := by
        change ((F.prodEquiv _ _ m).toLinearMap ∘ₗ F.map m (piSuccEquiv sz).toLinearMap) ∘ₗ _ = _
        rw [LinearMap.comp_assoc, F.map_intertwine_sub_one (piSuccEquiv_intertwine sz) m,
          ← LinearMap.comp_assoc, F.prodEquiv_intertwine_sub_one _ _ m, LinearMap.comp_assoc]
        rfl
      rw [hasParity_iff_of_equiv e he, hasParity_directSum_iff]
      intro k
      have htail : IsNilpotent (LinearMap.piMap fun i : Fin r => JordanBlock.shift K (sz i.succ)) :=
        ⟨∑ i : Fin r, sz i.succ, piMap_shift_pow_eq_zero fun i =>
          Finset.single_le_sum (f := fun j : Fin r => sz j.succ) (fun _ _ => by omega) (by simp)⟩
      refine (hasParity_groupTensor (p := p)
        (F.isNilpotent_map_one_add_sub_one Fact.out (CharP.cast_eq_zero K p)
          ⟨sz 0, JordanBlock.shift_pow_self K (sz 0)⟩ k.1)
        (F.isNilpotent_map_one_add_sub_one Fact.out (CharP.cast_eq_zero K p) htail (m - k.1))
        (hszs 0 k.1) (ih (fun i => sz i.succ) (fun i => hsz i.succ) (fun i => hszp i.succ)
          (fun i => hszs i.succ) (m - k.1))).congr_mod ?_
      have hpar0 : (k.1 * (sz 0 - 1)) % 2 = (k.1 * (δ + 1)) % 2 := by
        rw [Nat.mul_mod, Nat.mul_mod k.1 (δ + 1),
          show (sz 0 - 1) % 2 = (δ + 1) % 2 from by have := hsz 0; have := hszp 0; omega]
      have hadd : k.1 * (δ + 1) + (m - k.1) * (δ + 1) = m * (δ + 1) := by
        rw [← add_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.2)]
      omega
  obtain ⟨r, sz, hsz, e, he⟩ := JordanBlock.exists_jordanDecomposition hD.choose_spec
  have hbc (i : Fin r) : blockCount D (sz i) ≠ 0 := by
    rw [blockCount_eq_of_equiv e he, blockCount_piMap]
    exact Nat.ne_of_gt <| lt_of_lt_of_le (by simp [blockCount_shift, Nat.ne_of_gt (hsz i).1])
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact (hasParity_iff_of_equiv (F.mapEquiv m e) (F.map_intertwine_sub_one he m)).mpr
    (hpi r sz (fun i => (hsz i).1) (fun i => hpar (sz i) (hbc i))
      (fun i => hsingle (sz i) (hbc i)) m)

/-- Universe-polymorphic transfer of `GradedExpAlg.hasParity_of_jordanBlock` to any module
`V : Type*` via an equivalence `e : V ≃ₗ[K] W` (`W : Type u`) and an intertwined equivalence
`eA : A ≃ₗ[K] F.obj W m`. -/
theorem GradedExpAlg.hasParity_of_jordanBlock_of_equiv {V A : Type*}
    [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup A] [Module K A]
    {W : Type u} [AddCommGroup W] [Module K W]
    (F : GradedExpAlg K) {D : Module.End K V} {δ m : ℕ} {N : Module.End K A}
    (e : V ≃ₗ[K] W) (eA : A ≃ₗ[K] F.obj W m)
    (heA : eA.toLinearMap ∘ₗ N = (F.map m (1 + e.conj D) - 1) ∘ₗ eA.toLinearMap)
    (hD : IsNilpotent D) (hpar : ∀ c, blockCount D c ≠ 0 → c % 2 = δ % 2)
    (hsingle : ∀ d, blockCount D d ≠ 0 → ∀ k,
      HasParity p (F.map k (JordanBlock.unip K d) - 1) (k * (d - 1) + 1)) :
    HasParity p N (m * (δ + 1) + 1) := by
  have : Module.Finite K W := Module.Finite.equiv e
  have he : e.toLinearMap ∘ₗ D = e.conj D ∘ₗ e.toLinearMap := intertwine_of_conj_eq rfl
  exact (hasParity_iff_of_equiv eA heA).mpr <|
    F.hasParity_of_jordanBlock (δ := δ) ((isNilpotent_iff_of_equiv e he).mp hD)
      (fun c hc => hpar c ((blockCount_eq_of_equiv e he c).symm ▸ hc))
      (fun d hd => hsingle d ((blockCount_eq_of_equiv e he d).symm ▸ hd)) m

end JordanBlockLift

end Core
