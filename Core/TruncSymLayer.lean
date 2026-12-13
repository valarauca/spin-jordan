/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExpAlgInstances
import Core.SymondsDuality
import ForMathlib.LinearAlgebra.Derivation.CartierSplitting
import ForMathlib.RepresentationTheory.PiTensorDistrib

/-!
# Truncated Symmetric Composition & Frobenius-Twist Bottom-Layer Infrastructure

General `Core/` layer-decomposition and Frobenius-twist bottom-layer equivalences for
`TruncatedSymmetricAlgebra` over `[CommRing R]` and `[Field K]` with arbitrary `1 < n` and
vanishing middle binomials (covering all primes `p` and prime powers `p ^ e`):

* `Core.isFreeNilpotent_truncSym_jordan_of_lt_add`: ring-level Lemma A freeness for `S̄^m(J_c)`.
* `Core.subsingleton_truncSymPiComp_of_free`: bottom-layer vanishing of composition pieces with a
  free factor.
* `Core.comm_truncSymDegP_lTensor_rTensor`, `Core.truncSymDegP_mk_intertwine`: ring-level
  commutativity and single-vector intertwining on `TruncSym^m(V ⊗ U)`.
* `Core.truncSymPurePiBottomLayerEquiv`, `Core.truncSymTensorBasisBottomLayerEquiv`,
  `Core.truncSymTensorBasisBottomLayerEquiv_mk`: ring-level basis-induced composition decomposition
  of `BottomLayer` on `TruncSym^n(V ⊗ U)`.
* `Core.truncSymFrobTwistBottomLayerEquiv`, `Core.truncSymFrobTwistBottomLayerEquiv_symm_pow`,
  `Core.truncSymFrobTwistBottomLayerEquiv_intertwine`: basis-free Frobenius-twist identification
  `BottomLayer (mapDeg (1 + D.lTensor V) n - 1) j ≃ₗ[K] frobTwist K V n` intertwining
  `mapDeg (f.rTensor U) n` with `frobTwistMap K n f` for every `f : Module.End K V` under
  `finrank K V * t < n`.
-/

open LinearMap Module Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u

section RingLayerAPI

variable {R : Type u} [CommRing R]

/-- Ring-level Lemma A freeness for `TruncatedSymmetricAlgebra`: `p < c + m` (`c ≤ p`, `m < p`)
implies `S̄^m(J_c)` is `p`-free. -/
theorem isFreeNilpotent_truncSym_jordan_of_lt_add {p c m : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (hc : c ≤ p) (hm : m < p) (hgt : p < c + m) :
    IsFreeNilpotent
      (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R c) m - 1) p := by
  have hsym := isFreeNilpotent_symJordan_of_lt_add hp hp0 (N := 1) le_rfl (by simpa using hc) hm
    (by simpa using hgt)
  have he : (TruncatedSymmetricAlgebra.lowDegEquiv R p (Fin c → R) hm).toLinearMap ∘ₗ
        (SymmetricAlgebra.mapDeg R (JordanBlock.unip R c) m - 1) =
      (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R c) m - 1) ∘ₗ
        (TruncatedSymmetricAlgebra.lowDegEquiv R p (Fin c → R) hm).toLinearMap :=
    intertwine_sub_one_iff.mpr (LinearMap.ext fun x => Subtype.ext <| by
      change TruncatedSymmetricAlgebra.mk R p (Fin c → R)
          (SymmetricAlgebra.map R (JordanBlock.unip R c) x.1) =
        TruncatedSymmetricAlgebra.map R p (JordanBlock.unip R c)
          (TruncatedSymmetricAlgebra.mk R p (Fin c → R) x.1)
      exact (AlgHom.congr_fun
        (TruncatedSymmetricAlgebra.map_comp_mk R p (JordanBlock.unip R c)) x.1).symm)
  exact (isFreeNilpotent_iff_of_equiv
    (TruncatedSymmetricAlgebra.lowDegEquiv R p (Fin c → R) hm) he).mp (by simpa using hsym)

/-- Ring-level 1-dimensional bottom layer `BottomLayer (S̄^p(J_c)) (p - c) ≃ₗ[R] R` for
`2 ≤ c ≤ p` via `N = 1` Symonds duality. -/
noncomputable def truncSymDegP_jordan_bottomLayerEquiv {p c : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
    (hc2 : 2 ≤ c) (hcp : c ≤ p) :
    BottomLayer (TruncatedSymmetricAlgebra.mapDeg R p (1 + JordanBlock.shift R c) p - 1)
      (p - c) ≃ₗ[R] R :=
  have hpc : p - c = p ^ 1 + p ^ (1 - 1) - c - 1 := by
    simp only [pow_one, Nat.sub_self, pow_zero]
    omega
  (truncSymDegP_bottomLayerEquiv_of_lt_add hp hp0 (N := 1) le_rfl (by simpa using hcp) (by omega)
    (by simpa using (show p - c < p - 1 by omega))).trans <|
    (Submodule.subquotientEquivOfEq (by rw [hpc]) (by rw [hpc])).trans
      (JordanBlock.bottomLayerEquiv R (by simp only [pow_one, Nat.sub_self, pow_zero]; omega))

/-- Commutativity of `mapDeg (f.rTensor U) m` with `mapDeg (1 + D.lTensor V) m - 1` over any
`[CommRing R]`. -/
theorem comm_truncSymDegP_lTensor_rTensor {V U : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] (n m : ℕ) (f : Module.End R V) (D : Module.End R U) :
    TruncatedSymmetricAlgebra.mapDeg R n (f.rTensor U) m ∘ₗ
        (TruncatedSymmetricAlgebra.mapDeg R n (1 + D.lTensor V) m - 1) =
      (TruncatedSymmetricAlgebra.mapDeg R n (1 + D.lTensor V) m - 1) ∘ₗ
        TruncatedSymmetricAlgebra.mapDeg R n (f.rTensor U) m := by
  refine intertwine_sub_one_iff.mpr ?_
  rw [← TruncatedSymmetricAlgebra.mapDeg_comp, ← TruncatedSymmetricAlgebra.mapDeg_comp]
  exact congrArg (TruncatedSymmetricAlgebra.mapDeg R n · m)
    (TensorProduct.ext' fun _ _ => by simp)

/-- Single-vector tensor injection `TensorProduct.mk R V U v` intertwines `1 + D` with
`1 + D.lTensor V` on every degree `m` of `TruncatedSymmetricAlgebra`. -/
theorem truncSymDegP_mk_intertwine {V U : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] (n m : ℕ) (v : V) (D : Module.End R U) :
    TruncatedSymmetricAlgebra.mapDeg R n (TensorProduct.mk R V U v) m ∘ₗ
        (TruncatedSymmetricAlgebra.mapDeg R n (1 + D) m - 1) =
      (TruncatedSymmetricAlgebra.mapDeg R n (1 + D.lTensor V) m - 1) ∘ₗ
        TruncatedSymmetricAlgebra.mapDeg R n (TensorProduct.mk R V U v) m := by
  refine intertwine_sub_one_iff.mpr ?_
  rw [← TruncatedSymmetricAlgebra.mapDeg_comp, ← TruncatedSymmetricAlgebra.mapDeg_comp]
  exact congrArg (TruncatedSymmetricAlgebra.mapDeg R n · m)
    (LinearMap.ext fun _ => by simp [TensorProduct.tmul_add])

/-- Ring-level degree-`m` homogeneity of `BottomLayer.map (mapDeg (mk (r • w)) m) j` over any
`[CommRing R]`. -/
theorem bottomLayer_map_mk_smul {V U : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] (n m j : ℕ) (r : R) (w : V) (D : Module.End R U) :
    BottomLayer.map (truncSymDegP_mk_intertwine n m (r • w) D) j =
      r ^ m • BottomLayer.map (truncSymDegP_mk_intertwine n m w D) j := by
  have hmk : TruncatedSymmetricAlgebra.mapDeg R n (TensorProduct.mk R V U (r • w)) m =
      r ^ m • TruncatedSymmetricAlgebra.mapDeg R n (TensorProduct.mk R V U w) m := by
    rw [show TensorProduct.mk R V U (r • w) = r • TensorProduct.mk R V U w from
      LinearMap.ext fun _ => TensorProduct.smul_tmul' r w _,
      TruncatedSymmetricAlgebra.mapDeg_smul]
  have hsc : (r ^ m • TruncatedSymmetricAlgebra.mapDeg R n (TensorProduct.mk R V U w) m) ∘ₗ
        (TruncatedSymmetricAlgebra.mapDeg R n (1 + D) m - 1) =
      (TruncatedSymmetricAlgebra.mapDeg R n (1 + D.lTensor V) m - 1) ∘ₗ
        (r ^ m • TruncatedSymmetricAlgebra.mapDeg R n (TensorProduct.mk R V U w) m) := by
    rw [smul_comp, comp_smul, truncSymDegP_mk_intertwine]
  exact (BottomLayer.map_congr hmk (truncSymDegP_mk_intertwine n m (r • w) D) hsc j).trans
    (BottomLayer.map_smul (r ^ m) (truncSymDegP_mk_intertwine n m w D) hsc j)

section BasisBottomLayer

variable (R) {n : ℕ} (hn : 1 < n) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V U : Type u} [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- Pure-composition `BottomLayer` equivalence collapsing `⨂ j, TruncSym^{single i n j}(U)` to
`TruncSym^n(U)` over any `[CommRing R]` and `1 < n`. -/
noncomputable def truncSymPurePiBottomLayerEquiv (D : Module.End R U) (k : ℕ) (i : ι) :
    BottomLayer (PiTensorProduct.map (fun j =>
      TruncatedSymmetricAlgebra.mapDeg R n (1 + D)
        (Pi.single (M := fun _ => ℕ) i n j)) - 1) k ≃ₗ[R]
      BottomLayer (TruncatedSymmetricAlgebra.mapDeg R n (1 + D) n - 1) k :=
  BottomLayer.equiv (truncSymPurePiEquiv R n hn (M := fun _ : ι => U) i)
    (truncSymPurePiEquiv_intertwine R n hn (fun _ : ι => 1 + D) i) k

variable (b : Module.Basis ι R V)

/-- Basis-induced composition decomposition of `BottomLayer` on `TruncSym^n(V ⊗ U)` over any
`[CommRing R]` and `1 < n` with vanishing middle binomials. -/
noncomputable def truncSymTensorBasisBottomLayerEquiv (D : Module.End R U) (k : ℕ) :
    BottomLayer (TruncatedSymmetricAlgebra.mapDeg R n (1 + D.lTensor V) n - 1) k ≃ₗ[R]
      ⨁ d : { d : ι → ℕ // ∑ i, d i = n },
        BottomLayer (PiTensorProduct.map (fun i =>
          TruncatedSymmetricAlgebra.mapDeg R n (1 + D) (d.1 i)) - 1) k :=
  have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (ι → U)
    (by omega) hchoose
  (BottomLayer.equiv (truncSymTensorBasisEquiv R n hn hchoose (U := U) b)
    (truncSymTensorBasisEquiv_intertwine R n hn hchoose b D) k).trans
    (BottomLayer.directSumEquiv _ k)

theorem truncSymTensorBasisBottomLayerEquiv_mk (D : Module.End R U) (k : ℕ) (i : ι)
    (z : BottomLayer (TruncatedSymmetricAlgebra.mapDeg R n (1 + D) n - 1) k) :
    truncSymTensorBasisBottomLayerEquiv R hn hchoose b D k
        (BottomLayer.map (truncSymDegP_mk_intertwine n n (b i) D) k z) =
      DirectSum.lof R _ _ ⟨Pi.single (M := fun _ => ℕ) i n, by simp⟩
        ((truncSymPurePiBottomLayerEquiv R hn D k i).symm z) :=
  have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (ι → U)
    (by omega) hchoose
  BottomLayer.equivDirectSum_map_eq_lof
    (truncSymTensorBasisEquiv R n hn hchoose (U := U) b)
    (truncSymTensorBasisEquiv_intertwine R n hn hchoose b D)
    (i₀ := ⟨Pi.single (M := fun _ => ℕ) i n, by simp⟩)
    (truncSymPurePiEquiv R n hn (M := fun _ : ι => U) i)
    (truncSymPurePiEquiv_intertwine R n hn (fun _ : ι => 1 + D) i)
    (truncSymDegP_mk_intertwine n n (b i) D)
    (truncSymTensorBasisEquiv_mk R n hn hchoose b i) k z

end BasisBottomLayer

end RingLayerAPI

/-- Any linear map `ψ : frobTwist K V n →ₗ[K] M` matching an `n`-homogeneous function `φ : V → M`
(additive whenever `2 ≤ finrank K V`) on `powBasis (finBasis K V)` matches `φ` on every
`frobTwistPow K V n v`. -/
theorem frobTwist_apply_pow_of_homog {K V M : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup M] [Module K M]
    {n : ℕ} (hn : n ≠ 0) (hchoose : ∀ k, 0 < k → k < n → (n.choose k : K) = 0)
    (ψ : TruncatedSymmetricAlgebra.frobTwist K V n →ₗ[K] M) (φ : V → M)
    (hbasis : ∀ i, ψ (TruncatedSymmetricAlgebra.powBasis K hn hchoose (Module.finBasis K V) i) =
      φ (Module.finBasis K V i))
    (hsmul : ∀ (r : K) (w : V), φ (r • w) = r ^ n • φ w)
    (hadd : 2 ≤ Module.finrank K V → ∀ w₁ w₂ : V, φ (w₁ + w₂) = φ w₁ + φ w₂) (v : V) :
    ψ (TruncatedSymmetricAlgebra.frobTwistPow K V n v) = φ v := by
  let b := Module.finBasis K V
  have hzero : φ 0 = 0 := by
    simpa [zero_pow hn] using hsmul 0 0
  rw [TruncatedSymmetricAlgebra.frobTwistPow_eq_sum K hn hchoose b v, map_sum]
  have hlhs : ∑ i ∈ (b.repr v).support,
        ψ ((b.repr v i ^ n) • TruncatedSymmetricAlgebra.frobTwistPow K V n (b i)) =
      ∑ i ∈ (b.repr v).support, (b.repr v i ^ n) • φ (b i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [map_smul, ← TruncatedSymmetricAlgebra.powBasis_apply K hn hchoose b i, hbasis i]
  rw [hlhs]
  by_cases hdim : Module.finrank K V ≤ 1
  · rcases Nat.eq_zero_or_pos (Module.finrank K V) with h0 | h1
    · have hv0 : v = 0 := by
        rw [← b.sum_repr v]
        exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
      subst hv0
      simpa using hzero.symm
    · have hfin : Module.finrank K V = 1 := by omega
      let i₀ : Fin (Module.finrank K V) := ⟨0, by omega⟩
      have hv : v = b.repr v i₀ • b i₀ := by
        conv_lhs => rw [← b.sum_repr v]
        rw [Finset.sum_eq_single i₀]
        · exact fun i _ hne => absurd (Fin.ext (by omega)) hne
        · exact fun h => absurd (Finset.mem_univ _) h
      conv_rhs => rw [hv, hsmul]
      by_cases hc : b.repr v i₀ = 0
      · rw [hc, zero_pow hn, zero_smul]
        exact Finset.sum_eq_zero fun i _ => by
          rw [show i = i₀ from Fin.ext (by omega), hc, zero_pow hn, zero_smul]
      · rw [Finset.sum_eq_single i₀]
        · exact fun i _ hne => absurd (Fin.ext (by omega)) hne
        · exact fun h => absurd (Finsupp.mem_support_iff.mpr hc) h
  · have hsum_phi : ∀ (s : Finset (Fin (Module.finrank K V))) (f : Fin (Module.finrank K V) → V),
        φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := fun s f => by
      induction s using Finset.induction_on with
      | empty => simpa using hzero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hadd (by omega), ih, Finset.sum_insert ha]
    conv_rhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum,
      hsum_phi]
    exact (Finset.sum_congr rfl fun i _ => hsmul (b.repr v i) (b i)).symm

section FieldLayerAPI

variable {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : K) = 0)
include hn hchoose

/-- Any composition piece `⨂ i, TruncSym^{d i}(U)` containing at least one `n`-free factor has
subsingleton `BottomLayer _ k` for every `k < n - 1`. -/
theorem subsingleton_truncSymPiComp_of_free {ι : Type*} {U : Type u}
    [AddCommGroup U] [Module K U] [Module.Finite K U] {D : Module.End K U} (hD : D ^ n = 0)
    {d : ι → ℕ} {i₀ : ι}
    (hfree : IsFreeNilpotent (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) (d i₀) - 1) n)
    {k : ℕ} (hk : k < n - 1) :
    Subsingleton (BottomLayer (PiTensorProduct.map (fun i =>
      TruncatedSymmetricAlgebra.mapDeg K n (1 + D) (d i)) - 1) k) := by
  have hpow : ∀ i, (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) (d i) - 1) ^ n = 0 := fun i =>
    (truncSymExpAlg K n hn hchoose).map_one_add_sub_one_pow_eq_zero (by omega) hchoose hD (d i)
  have hpi : IsFreeNilpotent (PiTensorProduct.map (fun i =>
      1 + (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) (d i) - 1)) - 1) n :=
    IsFreeNilpotent.piTensorProduct_one_add_sub_one (by omega) hchoose hpow i₀ hfree
  have hpi' : IsFreeNilpotent (PiTensorProduct.map (fun i =>
      TruncatedSymmetricAlgebra.mapDeg K n (1 + D) (d i)) - 1) n := by
    simpa only [add_sub_cancel] using hpi
  exact ((isFreeNilpotent_iff_subsingleton_bottomLayer _ n).mp hpi').2 k hk

section WithFreeThreshold

variable {U : Type u} [AddCommGroup U] [Module K U] [Module.Finite K U]
  {D : Module.End K U} {t j : ℕ}
  (hD : D ^ n = 0) (hj : j < n - 1)
  (hfree : ∀ m, t < m → m < n →
    IsFreeNilpotent (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) m - 1) n)
include hD hj hfree

/-- Under `2 * t < n` and freeness of `S̄^m(U)` for `t < m < n`, the single-vector map
`v ↦ BottomLayer.map (mapDeg (mk v) n) j` is additive on every bottom layer `j < n - 1`
(for arbitrary `V`, without finite-dimensionality or 1-dimensional layer assumptions). -/
theorem bottomLayer_map_mk_add {V : Type u} [AddCommGroup V] [Module K V]
    (h2t : 2 * t < n) (w₁ w₂ : V) :
    BottomLayer.map (truncSymDegP_mk_intertwine n n (w₁ + w₂) D) j =
      BottomLayer.map (truncSymDegP_mk_intertwine n n w₁ D) j +
        BottomLayer.map (truncSymDegP_mk_intertwine n n w₂ D) j := by
  let F := truncSymExpAlg K n hn hchoose
  let N₁ := TruncatedSymmetricAlgebra.mapDeg K n (1 + D) n - 1
  let N₂ := TruncatedSymmetricAlgebra.mapDeg K n (1 + D.lTensor V) n - 1
  let mkM (w : V) := TruncatedSymmetricAlgebra.mapDeg K n (TensorProduct.mk K V U w) n
  have hmk_add : TensorProduct.mk K V U (w₁ + w₂) =
      TensorProduct.mk K V U w₁ + TensorProduct.mk K V U w₂ :=
    LinearMap.ext fun _ => TensorProduct.add_tmul w₁ w₂ _
  have hvan : VanishesBelow (n - 1) N₁ N₂ (mkM (w₁ + w₂) - (mkM w₁ + mkM w₂)) := by
    have hraw := F.vanishesBelow_map_add_sub_sub (m := n - 1) (n := n) (D₁ := D) (D₂ := D.lTensor V)
      (f := TensorProduct.mk K V U w₁) (g := TensorProduct.mk K V U w₂) (by omega)
      fun k hk0 hkn => by
        have hpow (m : ℕ) : (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) m - 1) ^ n = 0 :=
          F.map_one_add_sub_one_pow_eq_zero (by omega) hchoose hD m
        have hfree_gt : IsFreeNilpotent
            (groupTensor (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) k - 1)
              (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) (n - k) - 1)) n := by
          rcases lt_or_ge t k with htk | hkt
          · exact (hfree k htk hkn).groupTensor_left (by omega) hchoose (hpow (n - k))
          · exact (hfree (n - k) (by omega) (by omega)).groupTensor_right (by omega) hchoose
              (hpow k)
        have hT := tensorMap_comp_groupTensor
          (truncSymDegP_mk_intertwine n k w₁ D) (truncSymDegP_mk_intertwine n (n - k) w₂ D)
        exact VanishesBelow.of_subsingleton_bottomLayer hT fun r hr =>
          Or.inl (((isFreeNilpotent_iff_subsingleton_bottomLayer _ n).mp hfree_gt).2 r hr)
    refine ⟨?_, fun k hk => ?_⟩
    · rw [sub_comp, add_comp, comp_sub (g := mkM (w₁ + w₂)), comp_add,
        truncSymDegP_mk_intertwine, truncSymDegP_mk_intertwine, truncSymDegP_mk_intertwine]
    · have hk0 := hraw.bottomLayer_eq_zero k hk
      have heq : mkM (w₁ + w₂) - (mkM w₁ + mkM w₂) =
          F.map n (TensorProduct.mk K V U w₁ + TensorProduct.mk K V U w₂) -
            F.map n (TensorProduct.mk K V U w₁) - F.map n (TensorProduct.mk K V U w₂) := by
        rw [sub_add_eq_sub_sub, show mkM (w₁ + w₂) =
          TruncatedSymmetricAlgebra.mapDeg K n
            (TensorProduct.mk K V U w₁ + TensorProduct.mk K V U w₂) n from by
              simp only [mkM, hmk_add]]
        rfl
      exact (BottomLayer.map_congr heq _ hraw.intertwine k).trans hk0
  have hsum_int : (mkM w₁ + mkM w₂) ∘ₗ N₁ = N₂ ∘ₗ (mkM w₁ + mkM w₂) := by
    rw [add_comp, comp_add, truncSymDegP_mk_intertwine, truncSymDegP_mk_intertwine]
  exact (VanishesBelow.bottomLayer_map_eq hsum_int
    (truncSymDegP_mk_intertwine n n (w₁ + w₂) D) hvan hj).trans
    (BottomLayer.map_add (truncSymDegP_mk_intertwine n n w₁ D)
      (truncSymDegP_mk_intertwine n n w₂ D) hsum_int j)

section FrobTwistBottomLayer

variable {V : Type u} [AddCommGroup V] [Module K V] [Module.Finite K V]
  (hmul : Module.finrank K V * t < n)
include hmul

/-- General basis-free bottom-layer vanishing for `TruncSym^n(V ⊗ U)` under `finrank K V * t < n`
whenever the pure piece `BottomLayer (mapDeg (1 + D) n - 1) j` is subsingleton. -/
theorem subsingleton_bottomLayer_truncSymTensor_of_mul_lt
    (hsub_pure : Subsingleton
      (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) n - 1) j)) :
    Subsingleton
      (BottomLayer (TruncatedSymmetricAlgebra.mapDeg K n (1 + D.lTensor V) n - 1) j) := by
  classical
  refine (truncSymTensorBasisBottomLayerEquiv K hn hchoose (Module.finBasis K V) D
    j).toEquiv.subsingleton_congr.mpr ?_
  have : ∀ d : { d : Fin (Module.finrank K V) → ℕ // ∑ i, d i = n },
      Subsingleton (BottomLayer (PiTensorProduct.map (fun i =>
        TruncatedSymmetricAlgebra.mapDeg K n (1 + D) (d.1 i)) - 1) j) := fun d => by
    rcases Pi.eq_singleComp_or_lt d with ⟨i₀, rfl⟩ | hlt
    · exact (truncSymPurePiBottomLayerEquiv K hn D j i₀).toEquiv.subsingleton_congr.mpr hsub_pure
    · obtain ⟨i₀, hi₀⟩ := Pi.exists_gt_of_sum_gt_mul d.2 (by rwa [Fintype.card_fin])
      exact subsingleton_truncSymPiComp_of_free hn hchoose hD (hfree (d.1 i₀) hi₀ (hlt i₀)) hj
  exact inferInstance

variable (eGen : BottomLayer (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) n - 1) j ≃ₗ[K] K)
include eGen

/-- Basis-free Frobenius-twist identification
`BottomLayer (mapDeg (1 + D.lTensor V) n - 1) j ≃ₗ[K] frobTwist K V n` under
`finrank K V * t < n` and 1-dimensional `eGen : BottomLayer (mapDeg (1 + D) n - 1) j ≃ₗ[K] K`. -/
noncomputable def truncSymFrobTwistBottomLayerEquiv :
    BottomLayer (TruncatedSymmetricAlgebra.mapDeg K n (1 + D.lTensor V) n - 1) j ≃ₗ[K]
      TruncatedSymmetricAlgebra.frobTwist K V n :=
  DirectSum.equivBasisOfSubsingleton (Pi.singleComp n) (Pi.singleComp_injective (by omega))
    (fun d hd => by
      have hlt : ∀ i, d.1 i < n := (Pi.eq_singleComp_or_lt d).resolve_left fun ⟨i, hi⟩ => hd i hi
      obtain ⟨i₀, hi₀⟩ := Pi.exists_gt_of_sum_gt_mul d.2 (by rwa [Fintype.card_fin])
      exact subsingleton_truncSymPiComp_of_free hn hchoose hD (hfree (d.1 i₀) hi₀ (hlt i₀)) hj)
    (truncSymTensorBasisBottomLayerEquiv K hn hchoose (Module.finBasis K V) D j)
    (fun i => (truncSymPurePiBottomLayerEquiv K hn D j i).trans eGen)
    (TruncatedSymmetricAlgebra.powBasis K (by omega : n ≠ 0) hchoose (Module.finBasis K V))

theorem truncSymFrobTwistBottomLayerEquiv_symm_powBasis (i : Fin (Module.finrank K V)) :
    (truncSymFrobTwistBottomLayerEquiv (V := V) hn hchoose hD hj hfree hmul eGen).symm
        (TruncatedSymmetricAlgebra.powBasis K (by omega : n ≠ 0) hchoose (Module.finBasis K V) i) =
      BottomLayer.map (truncSymDegP_mk_intertwine n n (Module.finBasis K V i) D) j
        (eGen.symm 1) :=
  DirectSum.equivBasisOfSubsingleton_symm_basis_eq (Pi.singleComp n)
    (Pi.singleComp_injective (by omega)) _ _ _ _
    (truncSymTensorBasisBottomLayerEquiv_mk K hn hchoose (Module.finBasis K V) D j i
      (eGen.symm 1))

theorem truncSymFrobTwistBottomLayerEquiv_symm_pow (v : V) :
    (truncSymFrobTwistBottomLayerEquiv (V := V) hn hchoose hD hj hfree hmul eGen).symm
        (TruncatedSymmetricAlgebra.frobTwistPow K V n v) =
      BottomLayer.map (truncSymDegP_mk_intertwine n n v D) j (eGen.symm 1) :=
  frobTwist_apply_pow_of_homog (by omega : n ≠ 0) hchoose
    (truncSymFrobTwistBottomLayerEquiv (V := V) hn hchoose hD hj hfree hmul eGen).symm.toLinearMap
    (fun w => BottomLayer.map (truncSymDegP_mk_intertwine n n w D) j (eGen.symm 1))
    (truncSymFrobTwistBottomLayerEquiv_symm_powBasis hn hchoose hD hj hfree hmul eGen)
    (fun r w => LinearMap.congr_fun (bottomLayer_map_mk_smul n n j r w D) (eGen.symm 1))
    (fun h2 w₁ w₂ =>
      have h2t : 2 * t < n := lt_of_le_of_lt (Nat.mul_le_mul_right t h2) hmul
      LinearMap.congr_fun (bottomLayer_map_mk_add hn hchoose hD hj hfree h2t w₁ w₂) (eGen.symm 1))
    v

theorem truncSymFrobTwistBottomLayerEquiv_intertwine (f : Module.End K V) :
    (truncSymFrobTwistBottomLayerEquiv (V := V) hn hchoose hD hj hfree hmul eGen).toLinearMap ∘ₗ
        BottomLayer.map (comm_truncSymDegP_lTensor_rTensor n n f D) j =
      TruncatedSymmetricAlgebra.frobTwistMap K n f ∘ₗ
        (truncSymFrobTwistBottomLayerEquiv (V := V) hn hchoose hD hj hfree hmul
          eGen).toLinearMap := by
  let e := truncSymFrobTwistBottomLayerEquiv (V := V) hn hchoose hD hj hfree hmul eGen
  have hrev : e.symm.toLinearMap ∘ₗ TruncatedSymmetricAlgebra.frobTwistMap K n f =
      BottomLayer.map (comm_truncSymDegP_lTensor_rTensor n n f D) j ∘ₗ e.symm.toLinearMap := by
    refine TruncatedSymmetricAlgebra.frobTwist_linearMap_ext K fun v => ?_
    change e.symm (TruncatedSymmetricAlgebra.frobTwistMap K n f
        (TruncatedSymmetricAlgebra.frobTwistPow K V n v)) =
      BottomLayer.map (comm_truncSymDegP_lTensor_rTensor n n f D) j
        (e.symm (TruncatedSymmetricAlgebra.frobTwistPow K V n v))
    refine Eq.trans (congrArg e.symm (TruncatedSymmetricAlgebra.frobTwistMap_pow K n f v)) ?_
    refine Eq.trans
      (truncSymFrobTwistBottomLayerEquiv_symm_pow hn hchoose hD hj hfree hmul eGen (f v)) ?_
    refine Eq.trans ?_
      (congrArg (BottomLayer.map (comm_truncSymDegP_lTensor_rTensor n n f D) j)
        (truncSymFrobTwistBottomLayerEquiv_symm_pow hn hchoose hD hj hfree hmul eGen v)).symm
    have hcomp : TruncatedSymmetricAlgebra.mapDeg K n (f.rTensor U) n ∘ₗ
          TruncatedSymmetricAlgebra.mapDeg K n (TensorProduct.mk K V U v) n =
        TruncatedSymmetricAlgebra.mapDeg K n (TensorProduct.mk K V U (f v)) n := by
      rw [← TruncatedSymmetricAlgebra.mapDeg_comp]
      exact congrArg (TruncatedSymmetricAlgebra.mapDeg K n · n) (LinearMap.ext fun _ => rfl)
    have h12 : (TruncatedSymmetricAlgebra.mapDeg K n (f.rTensor U) n ∘ₗ
          TruncatedSymmetricAlgebra.mapDeg K n (TensorProduct.mk K V U v) n) ∘ₗ
          (TruncatedSymmetricAlgebra.mapDeg K n (1 + D) n - 1) =
        (TruncatedSymmetricAlgebra.mapDeg K n (1 + D.lTensor V) n - 1) ∘ₗ
          (TruncatedSymmetricAlgebra.mapDeg K n (f.rTensor U) n ∘ₗ
            TruncatedSymmetricAlgebra.mapDeg K n (TensorProduct.mk K V U v) n) := by
      rw [LinearMap.comp_assoc, truncSymDegP_mk_intertwine, ← LinearMap.comp_assoc,
        comm_truncSymDegP_lTensor_rTensor, LinearMap.comp_assoc]
    exact LinearMap.congr_fun
      ((BottomLayer.map_congr hcomp.symm (truncSymDegP_mk_intertwine n n (f v) D) h12 j).trans
        (BottomLayer.map_comp (truncSymDegP_mk_intertwine n n v D)
          (comm_truncSymDegP_lTensor_rTensor n n f D) h12 j))
      (eGen.symm 1)
  exact LinearMap.ext fun z => e.symm.injective <|
    (e.symm_apply_apply _).trans <|
      (congrArg (BottomLayer.map (comm_truncSymDegP_lTensor_rTensor n n f D) j)
        (e.symm_apply_apply z).symm).trans (LinearMap.congr_fun hrev (e z)).symm

end FrobTwistBottomLayer

end WithFreeThreshold

end FieldLayerAPI

section LTensorParity

theorem lTensor_pow {R V U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] (D : Module.End R U) (m : ℕ) :
    (D.lTensor V) ^ m = (D ^ m).lTensor V := by
  induction m with
  | zero => exact TensorProduct.ext' fun _ _ => rfl
  | succ m ih =>
    rw [pow_succ', ih, pow_succ']
    exact TensorProduct.ext' fun _ _ => rfl

variable {K V U : Type u} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup U] [Module K U] [Module.Finite K U]

theorem blockCount_lTensor (D : Module.End K U) (c : ℕ) :
    blockCount (D.lTensor V) c = Module.finrank K V * blockCount D c := by
  let e := tensorBasisPiEquiv K (U := U) (Module.finBasis K V)
  have he : e.toLinearMap ∘ₗ D.lTensor V =
      LinearMap.piMap (fun _ : Fin (Module.finrank K V) => D) ∘ₗ e.toLinearMap :=
    TensorProduct.ext' fun _ _ => funext fun _ => by simp [e, tensorBasisPiEquiv]
  rw [blockCount_eq_of_equiv e he c, blockCount_piMap, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

theorem hasParity_lTensor {p ε : ℕ} {D : Module.End K U} (h : HasParity p D ε) :
    HasParity p (D.lTensor V) ε := fun c hc hndvd hne =>
  h c hc hndvd (right_ne_zero_of_mul (blockCount_lTensor (V := V) D c ▸ hne))

/-- Every nilpotent endomorphism of a `≤ 1`-dimensional vector space is zero. -/
theorem eq_zero_of_isNilpotent_of_finrank_le_one {D : Module.End K V}
    (hdim : Module.finrank K V ≤ 1) (hD : IsNilpotent D) : D = 0 := by
  obtain ⟨k, hk⟩ := hD
  obtain ⟨m, d, hd, eJ, heJ⟩ := JordanBlock.exists_jordanDecomposition hk
  have hsum : ∑ i : Fin m, d i = Module.finrank K V := by
    simpa [Module.finrank_pi_fintype, Module.finrank_fin_fun] using eJ.finrank_eq.symm
  have hpi0 : LinearMap.piMap (fun i : Fin m => JordanBlock.shift K (d i)) = 0 :=
    LinearMap.ext fun _ => funext fun i => funext fun j => by
      have hdi : d i = 1 := by
        have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have := (hd i).1
        omega
      simp [JordanBlock.shift, show ¬ 0 < j.1 by omega]
  exact LinearMap.ext fun v => by simpa [hpi0] using LinearMap.congr_fun heJ v

/-- `N = 1` Symonds duality parity for `S̄^p(J_w)` (`1 ≤ w ≤ p`, all primes `p`). -/
theorem hasParity_truncSymDegP_jordan {p w δ : ℕ} [Fact p.Prime] [CharP K p] (hw1 : 1 ≤ w)
    (hwp : w ≤ p) (hlt : w < p → w % 2 = δ % 2) (heq : w = p → p = 2 ∨ δ % 2 = 1) :
    HasParity p (TruncatedSymmetricAlgebra.mapDeg K p (JordanBlock.unip K w) p - 1)
      (p * (δ + 1) + 1) := by
  have hp : p.Prime := Fact.out
  refine (HasParity.shift fun hndvd => ?_).of_sameModIp
    (sameModIp_truncSymDegP_of_lt_add hp (CharP.cast_eq_zero K p) (N := 1) le_rfl
      (by simpa using hwp) (by simpa using Nat.lt_add_of_pos_left (n := p) hw1)).symm
  rw [show p ^ 1 + p ^ (1 - 1) - w = p + 1 - w by simp] at hndvd ⊢
  rcases hp.eq_two_or_odd with rfl | hodd
  · rcases eq_or_lt_of_le hwp with rfl | hltp
    · omega
    · exact absurd (show 2 ∣ 2 + 1 - w by rw [show w = 1 by omega]) hndvd
  · have hpm : (p * (δ + 1) + 1) % 2 = δ % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, hodd]
      omega
    rcases eq_or_lt_of_le hwp with rfl | hltp
    · exact (heq rfl).elim (by omega) (by omega)
    · have := hlt hltp
      omega

end LTensorParity

end Core
