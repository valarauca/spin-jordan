/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.CartierLayer
import Core.ExpAlgParity
import Core.ParityClosure
import Core.TruncSymLayer
import ForMathlib.RepresentationTheory.SL2.PiPowerWeight

/-!
# Theorem 5: Universal Selection Rule, Half-Hyperbola, and `SL₂`-Weight-Gap Layer Parity

Establishes all three parts of Theorem 5 for `S̄^p(V ⊗ U)` over any field `K` of characteristic `p`:
1. Universal Selection Rule (`hasParity_truncSymDegP_of_hasParity`) and `c = 1` Base Case
   (`hasLayerParity_truncSymDegP_of_c_eq_one`) for arbitrary `(U, D)` and odd primes `p ≠ 2`.
2. Basis-free Half-Hyperbola structural equivalences
   (`subsingleton_bottomLayer_truncSymDegP_of_mul_lt`, `bottomLayerEquiv_truncSymDegP_of_mul_lt`,
   `_intertwine`) for arbitrary `V` and all primes `p` (including `p = 2`), plus the odd-prime
   (`p ≠ 2`) layer-parity theorem `hasLayerParity_truncSymDegP_of_mul_lt`.
3. General-target `SL₂`-Weight-Gap Theorem (`hasFrobWeightGap_bottomLayer_truncSymDegP`,
   `hasLayerParity_truncSymDegP_of_weightGap`), unified closed-form criterion
   `hasLayerParity_truncSymDegP_of_mul_sub_le` (`c = 1 ∨ (w * (p - c) - p) * (w - 1) ≤ p - 1`,
   exact parity `p * (w + c) + 1`), and four explicit families (`w = 2, 3`, `c = p - 1, p - 2`)
   for odd primes `p ≠ 2`.
-/

open LinearMap Module Module.End
open TruncatedSymmetricAlgebra (mapDeg frobTwist frobTwistMap)
open scoped DirectSum TensorProduct

namespace Theory.TruncatedSymmetricPower

universe u

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
/-- Polymorphic single-layer `HasLayerParity` builder: if `BottomLayer N (j - 1)` vanishes for all
`j - 1 ≠ j₀` (`1 ≤ j < p`) and `e : BottomLayer N j₀ ≃ₗ[K] W` intertwines `BottomLayer.map hcomm j₀`
with `f : Module.End K W`, then `HasParity p (f - 1) (ε + j₀)` gives `HasLayerParity p N g ε`. -/
private theorem hasLayerParity_of_single_layer {M W : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] {N g : Module.End K M} {f : Module.End K W} {j₀ ε : ℕ}
    (hcomm : g ∘ₗ N = N ∘ₗ g)
    (hsub : ∀ j, 1 ≤ j → j < p → j - 1 ≠ j₀ → Subsingleton (BottomLayer N (j - 1)))
    (e : BottomLayer N j₀ ≃ₗ[K] W)
    (he : e.toLinearMap ∘ₗ BottomLayer.map hcomm j₀ = f ∘ₗ e.toLinearMap)
    (hf : HasParity p (f - 1) (ε + j₀)) : HasLayerParity p N g ε := by
  refine ⟨hcomm, fun j hj1 hjp => ?_⟩
  by_cases hj : j - 1 = j₀
  · have hsub_eq : BottomLayer.map (intertwine_sub_one hcomm) j₀ =
        BottomLayer.map hcomm j₀ - 1 :=
      LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl
    have he' : e.toLinearMap ∘ₗ BottomLayer.map (intertwine_sub_one hcomm) j₀ =
        (f - 1) ∘ₗ e.toLinearMap := by
      rw [hsub_eq]
      exact intertwine_sub_one_iff.mpr he
    have hpar0 : HasParity p (BottomLayer.map (intertwine_sub_one hcomm) j₀) (ε + j₀) :=
      (hasParity_iff_of_equiv e he').mpr hf
    have hε : ε + j - 1 = ε + j₀ := by omega
    rw [hj, hε]
    exact hpar0
  · have := hsub j hj1 hjp hj
    exact HasParity.of_subsingleton _

/-- Polymorphic `HasFrobWeightGap` → `HasLayerParity` transfer for any `[DistSl2Module K M]`. -/
private theorem hasLayerParity_of_hasFrobWeightGap {M : Type u} [AddCommGroup M] [Module K M]
    [Module.Finite K M] [DistSl2.DistSl2Module K M] {N : Module.End K M} {b₁ δ B : ℕ}
    (hp2 : p ≠ 2) (hN : DistSl2.IsHom K N) (hB : DistSl2.HasWeightBound K M B)
    (hpar_wt : DistSl2.HasWeightParity K M ((p : ℤ) * (b₁ : ℤ)))
    (hN_par : HasParity p N (p * (δ + 1) + 1))
    (hfg : ∀ k, k < p - 1 → (k + 1) % 2 = (p * (δ + 1) + 1) % 2 →
      letI := hN.distSl2ModuleBottomLayer k
      DistSl2.HasFrobWeightGap K (BottomLayer N k) p b₁) :
    HasLayerParity p N (1 + DistSl2.unipNilp K) (p * (b₁ + 1 + δ) + 1) := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have hcomm : (1 + DistSl2.unipNilp K) ∘ₗ N = N ∘ₗ (1 + DistSl2.unipNilp K) := by
    rw [add_comp, comp_add, Module.End.one_eq_id, id_comp, comp_id, (hN.map_unipNilp hB hB).symm]
  refine ⟨hcomm, fun j hj1 hjp => ?_⟩
  by_cases hmod : j % 2 = (p * (δ + 1) + 1) % 2
  · let _ := hN.distSl2ModuleBottomLayer (j - 1)
    have hfg_j := hfg (j - 1) (by omega) (by rwa [Nat.sub_add_cancel hj1])
    have hmap_eq : BottomLayer.map (intertwine_sub_one hcomm) (j - 1) = DistSl2.unipNilp K := by
      rw [hN.bottomLayer_unipNilp_eq_map (j - 1) hB]
      exact BottomLayer.map_congr (by simp) _ _ (j - 1)
    rw [hmap_eq]
    intro r hr1 _ hne
    by_contra hr_ne
    have hsub : Subsingleton (BottomLayer (DistSl2.unipNilp K (M := BottomLayer N (j - 1)))
        (r - 1)) := by
      refine hfg_j.subsingleton_bottomLayer_unipNilp (hN.bottomLayer_hasWeightParity _ hpar_wt) ?_
      by_cases hpr : p ≤ r - 1
      · exact Or.inl hpr
      · refine Or.inr ⟨?_, fun _ => hp2⟩
        have hpm (k : ℕ) : (p * k) % 2 = k % 2 := by
          rw [Nat.mul_mod, hodd]
          omega
        have hrmod : (r - 1) % 2 ≠ b₁ % 2 := by
          have := hpm (δ + 1)
          have := hpm (b₁ + 1 + δ)
          omega
        rw [Int.mul_emod, show (p : ℤ) % 2 = 1 by omega]
        omega
    exact hne (by simp [blockCount, Nat.ne_of_gt hr1, Module.finrank_zero_of_subsingleton])
  · have := hN_par.subsingleton_bottomLayer hj1 (Nat.not_dvd_of_pos_of_lt hj1 hjp) hmod
    exact HasParity.of_subsingleton _

section GeneralTarget

variable {U : Type u} [AddCommGroup U] [Module K U] [Module.Finite K U]
  {D : Module.End K U} {δ : ℕ}
  (hp2 : p ≠ 2) (hD : D ^ p = 0) (hpar : HasParity p D δ)
  (hpblk : blockCount D p ≠ 0 → δ % 2 = 1)
include hp2 hD hpar hpblk

/-- **Theorem 5(1):** Universal layer-parity selection rule for `S̄^p(U)` over any field `K` of odd
prime characteristic `p ≠ 2`, any `[Module.Finite K U]`, and any `D : Module.End K U` with
`D ^ p = 0`, `HasParity p D δ`, and `blockCount D p ≠ 0 → δ % 2 = 1`. -/
theorem hasParity_truncSymDegP_of_hasParity :
    HasParity p (mapDeg K p (1 + D) p - 1) (p * (δ + 1) + 1) := by
  classical
  have hp : p.Prime := Fact.out
  have hch : ∀ k, 0 < k → k < p → (p.choose k : K) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)
  obtain ⟨m, d, hd, eJ, heJ⟩ := JordanBlock.exists_jordanDecomposition hD
  have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero K p
    (∀ i : Fin m, Fin (d i) → K) hp.ne_zero hch
  have hpar_d : ∀ i : Fin m, HasParity p (JordanBlock.shift K (d i)) δ :=
    (hasParity_piMap_iff _).mp ((hasParity_iff_of_equiv eJ heJ).mp hpar)
  have hblk_d : ∀ i : Fin m, blockCount D (d i) ≠ 0 := fun i => by
    rw [blockCount_eq_of_equiv eJ heJ (d i), blockCount_piMap]
    exact ne_of_gt (lt_of_lt_of_le (by simp [blockCount_shift, Nat.ne_of_gt (hd i).1])
      (Finset.single_le_sum (f := fun j => blockCount (JordanBlock.shift K (d j)) (d i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  have heJ1 : eJ.toLinearMap ∘ₗ (1 + D) =
      LinearMap.piMap (fun i => JordanBlock.unip K (d i)) ∘ₗ eJ.toLinearMap := by
    rw [comp_add, Module.End.one_eq_id, comp_id, heJ,
      show LinearMap.piMap (fun i => JordanBlock.unip K (d i)) =
        1 + LinearMap.piMap (fun i => JordanBlock.shift K (d i)) from
        LinearMap.ext fun _ => funext fun _ => rfl,
      add_comp, Module.End.one_eq_id, id_comp]
  let e := (TruncatedSymmetricAlgebra.mapDegEquiv p eJ p).trans
    (TruncatedSymmetricAlgebra.piHomogeneousEquiv K p (fun i => Fin (d i) → K) p)
  have he : e.toLinearMap ∘ₗ (mapDeg K p (1 + D) p - 1) =
      DirectSum.lmap (fun α : { α : Fin m → ℕ // ∑ i, α i = p } =>
          PiTensorProduct.map (fun i => mapDeg K p (JordanBlock.unip K (d i)) (α.1 i)) - 1) ∘ₗ
        e.toLinearMap :=
    trans_intertwine
      (intertwine_sub_one_iff.mpr (TruncatedSymmetricAlgebra.mapDegEquiv_intertwine p p eJ heJ1))
      (Core.truncSymPiHomogeneousEquiv_intertwine_sub_one K p hp.one_lt hch
        (fun i => JordanBlock.unip K (d i)))
  have := GradedAlgebra.finite_sum_eq (Fin m) p
  refine (hasParity_iff_of_equiv e he).mpr ((hasParity_directSum_iff _).mpr fun α => ?_)
  rcases Pi.eq_singleComp_or_lt α with ⟨i₀, rfl⟩ | hlt
  · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hpm : (p * (δ + 1) + 1) % 2 = δ % 2 := by
      rw [Nat.add_mod, Nat.mul_mod, hodd]
      omega
    refine (hasParity_iff_of_equiv
      (Core.truncSymPurePiEquiv K p hp.one_lt (M := fun i => Fin (d i) → K) i₀)
      (Core.truncSymPurePiEquiv_intertwine K p hp.one_lt
        (fun i => JordanBlock.unip K (d i)) i₀)).mpr
      ((Core.hasParity_truncSymDegP_of_lt_add hp hp2 (CharP.cast_eq_zero K p) (N := 1) le_rfl
        (by simpa using (hd i₀).2)
        (by simpa using Nat.lt_add_of_pos_left (n := p) (hd i₀).1)).congr_mod ?_)
    rcases eq_or_lt_of_le (hd i₀).2 with hdp | hltp
    · exact (hdp ▸ hodd).trans ((hpblk (hdp ▸ hblk_d i₀)).symm.trans hpm.symm)
    · exact (hpar_d i₀ (d i₀) (hd i₀).1 (Nat.not_dvd_of_pos_of_lt (hd i₀).1 hltp)
        (by simp [blockCount_shift, Nat.ne_of_gt (hd i₀).1])).trans hpm.symm
  · let F := Core.truncSymExpAlg K p hp.one_lt hch
    have hnil : ∀ i : Fin m, IsNilpotent (mapDeg K p (JordanBlock.unip K (d i)) (α.1 i) - 1) :=
      fun i => ⟨p, F.map_one_add_sub_one_pow_eq_zero hp.one_le hch
        (JordanBlock.shift_pow_eq_zero_of_le K (hd i).2) (α.1 i)⟩
    have hpar_i : ∀ i : Fin m,
        HasParity p (mapDeg K p (JordanBlock.unip K (d i)) (α.1 i) - 1)
          (α.1 i * (δ + 1) + 1) := fun i =>
      F.hasParity_of_lt_prime (hlt i) ⟨p, JordanBlock.shift_pow_eq_zero_of_le K (hd i).2⟩
        (hpar_d i)
    have hpi : HasParity p
        (PiTensorProduct.map (fun i => mapDeg K p (JordanBlock.unip K (d i)) (α.1 i)) - 1)
        (∑ i : Fin m, (α.1 i * (δ + 1) + 1 + 1) + 1) := by
      simpa only [add_sub_cancel] using
        (Core.hasParity_piTensorProduct_one_add_sub_one hnil hpar_i).2
    refine hpi.congr_mod ?_
    have hsum : ∑ i : Fin m, (α.1 i * (δ + 1) + 1 + 1) + 1 = p * (δ + 1) + 2 * m + 1 := by
      have h2 : ∀ i : Fin m, α.1 i * (δ + 1) + 1 + 1 = α.1 i * (δ + 1) + 2 := fun _ => rfl
      simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, α.2, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hsum]
    omega

/-- **`c = 1` Base Case** (odd prime `p ≠ 2`, arbitrary `[Module.Finite K U]` and
`D : Module.End K U`), derived directly from `hasParity_truncSymDegP_of_hasParity`. -/
theorem hasLayerParity_truncSymDegP_of_c_eq_one :
    HasLayerParity p
      (mapDeg K p (1 + (JordanBlock.shift K 1).lTensor U) p - 1)
      (mapDeg K p ((1 + D).rTensor (Fin 1 → K)) p)
      (p * (δ + 1) + 1) :=
  (Core.truncSymExpAlg K p (Fact.out : p.Prime).one_lt fun _ =>
    choose_prime_eq_zero_of_natCast_eq_zero Fact.out
      (CharP.cast_eq_zero K p)).hasLayerParity_tensor_one (1 + D)
    (hasParity_truncSymDegP_of_hasParity hp2 hD hpar hpblk)

end GeneralTarget

section HalfHyperbola

variable {V : Type u} [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- **Theorem 5(2a):** Basis-free Half-Hyperbola bottom-layer vanishing for `S̄^p(V ⊗ J_c)` under
`Module.finrank K V * (p - c) < p` (all primes `p` including `p = 2`). -/
theorem subsingleton_bottomLayer_truncSymDegP_of_mul_lt {c j : ℕ}
    (hc1 : 1 ≤ c) (hcp : c ≤ p) (hmul : Module.finrank K V * (p - c) < p)
    (hj : j < p - 1) (hne : c = 1 ∨ j ≠ p - c) :
    Subsingleton (BottomLayer
      (mapDeg K p (1 + (JordanBlock.shift K c).lTensor V) p - 1) j) :=
  Core.subsingleton_bottomLayer_truncSymTensor_of_mul_lt (Fact.out : p.Prime).one_lt
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p))
    (JordanBlock.shift_pow_eq_zero_of_le K hcp) hj
    (fun m hm hmp => Core.isFreeNilpotent_truncSym_jordan_of_lt_add Fact.out
      (CharP.cast_eq_zero K p) hcp hmp (by omega))
    hmul
    (Core.subsingleton_bottomLayer_truncSymDegP_of_lt_add Fact.out (CharP.cast_eq_zero K p) (N := 1)
      le_rfl (by simpa using hcp) (by simpa using Nat.lt_add_of_pos_left (n := p) hc1)
      (by simpa using hj) (by rw [pow_one, Nat.sub_self, pow_zero]; omega))

/-- **Theorem 5(2b):** Basis-free Frobenius-twist identification
`BottomLayer (S̄^p(V ⊗ J_c)) (p - c) ≃ₗ[K] frobTwist K V p` under `2 ≤ c ≤ p` and
`Module.finrank K V * (p - c) < p` (all primes `p` including `p = 2`). -/
noncomputable def bottomLayerEquiv_truncSymDegP_of_mul_lt {c : ℕ}
    (hc2 : 2 ≤ c) (hcp : c ≤ p) (hmul : Module.finrank K V * (p - c) < p) :
    BottomLayer (mapDeg K p (1 + (JordanBlock.shift K c).lTensor V) p - 1) (p - c) ≃ₗ[K]
      frobTwist K V p :=
  Core.truncSymFrobTwistBottomLayerEquiv (Fact.out : p.Prime).one_lt
    (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p))
    (JordanBlock.shift_pow_eq_zero_of_le K hcp) (by omega)
    (fun m hm hmp => Core.isFreeNilpotent_truncSym_jordan_of_lt_add Fact.out
      (CharP.cast_eq_zero K p) hcp hmp (by omega))
    hmul
    (Core.truncSymDegP_jordan_bottomLayerEquiv Fact.out (CharP.cast_eq_zero K p) hc2 hcp)

theorem bottomLayerEquiv_truncSymDegP_of_mul_lt_intertwine {c : ℕ}
    (hc2 : 2 ≤ c) (hcp : c ≤ p) (hmul : Module.finrank K V * (p - c) < p)
    (f : Module.End K V) :
    (bottomLayerEquiv_truncSymDegP_of_mul_lt (V := V) hc2 hcp hmul).toLinearMap ∘ₗ
        BottomLayer.map (Core.comm_truncSymDegP_lTensor_rTensor p p f (JordanBlock.shift K c))
          (p - c) =
      frobTwistMap K p f ∘ₗ
        (bottomLayerEquiv_truncSymDegP_of_mul_lt (V := V) hc2 hcp hmul).toLinearMap :=
  Core.truncSymFrobTwistBottomLayerEquiv_intertwine _ _ _ _ _ _ _ f

/-- **Theorem 5(2):** Basis-free Half-Hyperbola layer-parity theorem for `S̄^p(V ⊗ J_c)` for
arbitrary `[Module.Finite K V]`, arbitrary nilpotent `D : Module.End K V` with `HasParity p D δ`,
`1 ≤ c ≤ p`, and `Module.finrank K V * (p - c) < p` (odd prime `p ≠ 2`). -/
theorem hasLayerParity_truncSymDegP_of_mul_lt {D : Module.End K V} {c δ : ℕ}
    (hp2 : p ≠ 2) (hc1 : 1 ≤ c) (hcp : c ≤ p) (hmul : Module.finrank K V * (p - c) < p)
    (hD : IsNilpotent D) (hpar : HasParity p D δ) :
    HasLayerParity p
      (mapDeg K p (1 + (JordanBlock.shift K c).lTensor V) p - 1)
      (mapDeg K p ((1 + D).rTensor (Fin c → K)) p)
      (p * (δ + c) + 1) := by
  have hp : p.Prime := Fact.out
  have hch : ∀ k, 0 < k → k < p → (p.choose k : K) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)
  rcases eq_or_lt_of_le hc1 with rfl | hc2
  · have hdim : Module.finrank K V ≤ 1 := by
      have := hp.two_le
      nlinarith [Nat.sub_add_cancel hp.one_le]
    have hD0 : D = 0 := Core.eq_zero_of_isNilpotent_of_finrank_le_one hdim hD
    have hDp : D ^ p = 0 := by rw [hD0, zero_pow hp.ne_zero]
    have hpblk : blockCount D p ≠ 0 → δ % 2 = 1 := fun hne => by
      have : Subsingleton (BottomLayer D (p - 1)) :=
        hD0 ▸ BottomLayer.subsingleton_zero (by have := hp.two_le; omega)
      exact absurd (by simp [blockCount, hp.ne_zero, Module.finrank_zero_of_subsingleton]) hne
    exact hasLayerParity_truncSymDegP_of_c_eq_one hp2 hDp hpar hpblk
  · obtain ⟨eF, heF⟩ := Core.exists_equiv_frobTwistMap_of_isNilpotent hp.ne_zero hch hD
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hFpar : HasParity p (frobTwistMap K p (1 + D) - 1) (p * (δ + c) + 1 + (p - c)) := by
      rw [TruncatedSymmetricAlgebra.frobTwistMap_one_add_sub_one K hp.ne_zero hch D]
      refine ((hasParity_iff_of_equiv eF heF).mpr hpar).congr_mod ?_
      have h1 : (p * (δ + c)) % 2 = (δ + c) % 2 := by
        rw [Nat.mul_mod, hodd]
        omega
      omega
    exact hasLayerParity_of_single_layer (j₀ := p - c)
      (Core.comm_truncSymDegP_lTensor_rTensor p p (1 + D) (JordanBlock.shift K c))
      (fun j hj1 hjp hj => subsingleton_bottomLayer_truncSymDegP_of_mul_lt hc1 hcp hmul
        (by omega) (Or.inr hj))
      (bottomLayerEquiv_truncSymDegP_of_mul_lt hc2 hcp hmul)
      (bottomLayerEquiv_truncSymDegP_of_mul_lt_intertwine hc2 hcp hmul (1 + D)) hFpar

end HalfHyperbola

section WeightGap

variable {U : Type u} [AddCommGroup U] [Module K U] [Module.Finite K U]
  {D : Module.End K U} {δ : ℕ}

/-- **Theorem 5(3a):** `HasFrobWeightGap` on every bottom layer `k < p - 1` of
`S̄^p(Trivial U ⊗ L(b₁))` for arbitrary `[Module.Finite K U]`, `D ^ p = 0`, and freeness
threshold `t`. -/
theorem hasFrobWeightGap_bottomLayer_truncSymDegP {b₁ t k : ℕ}
    (hp2 : p ≠ 2) (hb₁ : 1 ≤ b₁) (hb₁p : b₁ < p) (hD : D ^ p = 0) (hk : k < p - 1)
    (hfree : ∀ m, t < m → m < p → IsFreeNilpotent (mapDeg K p (1 + D) m - 1) p)
    (hgap : ∀ d : Fin (b₁ + 1) → ℕ, ∑ i, d i = p → (∀ i, d i ≤ t) →
      DistSl2.IsCompWeightGap p b₁ d) :
    let hN : DistSl2.IsHom K (mapDeg K p
        ((DistSl2.Trivial.map K (1 + D)).rTensor (DistSl2.StandardModule K b₁)) p - 1) :=
      DistSl2.TruncatedSymmetricAlgebra.mapDeg_trivialTensorStd_sub_one_isHom
        (Fact.out : p.Prime).ne_zero
        (fun _ => choose_prime_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p)) (1 + D)
    letI := hN.distSl2ModuleBottomLayer k
    DistSl2.HasFrobWeightGap K
      (BottomLayer (mapDeg K p
        ((DistSl2.Trivial.map K (1 + D)).rTensor (DistSl2.StandardModule K b₁)) p - 1) k)
      p b₁ := by
  have hS : GradedAlgebra.IsShearExponent K p := .of_prime K p
  have := hS.isCoideal_truncIdeal (Fin (b₁ + 1) → U)
  have hN : DistSl2.IsHom K (mapDeg K p
      ((DistSl2.Trivial.map K (1 + D)).rTensor (DistSl2.StandardModule K b₁)) p - 1) :=
    DistSl2.TruncatedSymmetricAlgebra.mapDeg_trivialTensorStd_sub_one_isHom hS.ne_zero
      (fun _ => hS.choose_eq_zero) (1 + D)
  refine DistSl2.HasFrobWeightGap.of_bottomLayer_directSum hp2 hb₁ hb₁p hN
    ((TruncatedSymmetricAlgebra.mapDegEquiv p
        (DistSl2.StandardModule.trivialTensorStdPiEquiv K U b₁) p).trans
      (TruncatedSymmetricAlgebra.piHomogeneousEquiv K p (fun _ : Fin (b₁ + 1) => U) p))
    (DistSl2.TruncatedSymmetricAlgebra.trivialTensorStd_piDecompEquiv_intertwine
      hS.ne_zero (fun _ => hS.choose_eq_zero) (1 + D))
    (fun d z => DistSl2.TruncatedSymmetricAlgebra.piHomogeneousEquiv_symm_mem_weightSpace
      hS.ne_zero (fun _ => hS.choose_eq_zero) d z) k
    ⟨fun i₀ => ⟨Core.truncSymPurePiBottomLayerEquiv K (Fact.out : p.Prime).one_lt D k i₀⟩,
      fun d hlt => by
      by_cases hle : ∀ i, d.1 i ≤ t
      · exact Or.inr (hgap d.1 d.2 hle)
      · push Not at hle
        obtain ⟨i₀, hi₀⟩ := hle
        exact Or.inl (Core.subsingleton_truncSymPiComp_of_free (Fact.out : p.Prime).one_lt
          (fun _ => hS.choose_eq_zero) hD (hfree (d.1 i₀) hi₀ (hlt i₀)) hk)⟩

/-- **Theorem 5(3):** General-target `SL₂`-weight-gap layer-parity theorem for `S̄^p(J_w ⊗ U)` over
any field `K` of odd prime characteristic `p` (`2 ≤ w ≤ p`), arbitrary `[Module.Finite K U]`,
`D ^ p = 0`, `HasParity p D δ`, and freeness threshold `t`. -/
theorem hasLayerParity_truncSymDegP_of_weightGap {w t : ℕ}
    (hp2 : p ≠ 2) (hw2 : 2 ≤ w) (hwp : w ≤ p)
    (hD : D ^ p = 0) (hpar : HasParity p D δ)
    (hpblk : blockCount D p ≠ 0 → δ % 2 = 1)
    (hfree : ∀ m, t < m → m < p → IsFreeNilpotent (mapDeg K p (1 + D) m - 1) p)
    (hgap : ∀ d : Fin w → ℕ, ∑ i, d i = p → (∀ i, d i ≤ t) →
      |∑ i : Fin w, (d i : ℤ) * (((w - 1 : ℕ) : ℤ) - 2 * (i.1 : ℤ))| ≤ ((p - 1 : ℕ) : ℤ) ∧
        (∑ i : Fin w, (d i : ℤ) * (((w - 1 : ℕ) : ℤ) - 2 * (i.1 : ℤ))) ≠
          (((w - 1) * p : ℕ) : ℤ) - 2) :
    HasLayerParity p
      (mapDeg K p (1 + D.lTensor (Fin w → K)) p - 1)
      (mapDeg K p ((JordanBlock.unip K w).rTensor U) p)
      (p * (w + δ) + 1) := by
  have hp : p.Prime := Fact.out
  have hch : ∀ m, 0 < m → m < p → (p.choose m : K) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp (CharP.cast_eq_zero K p)
  obtain ⟨b₁, rfl⟩ : ∃ b₁, w = b₁ + 1 := ⟨w - 1, by omega⟩
  have hb₁ : 1 ≤ b₁ := by omega
  have hb₁p : b₁ < p := by omega
  have hu : IsUnit ((b₁.factorial : ℕ) : K) := Ring.isUnit_factorial_of_lt hb₁p
  let e := TruncatedSymmetricAlgebra.mapDegEquiv p
    (DistSl2.StandardModule.commTrivialTensorJordanEquiv (R := K) (V := U) hu) p
  obtain ⟨heN, heg⟩ :=
    DistSl2.TruncatedSymmetricAlgebra.commTrivialTensorJordan_mapDegEquiv_intertwine
      (R := K) (V := U) hp.ne_zero hch hu D
  have hN_isHom := DistSl2.TruncatedSymmetricAlgebra.mapDeg_trivialTensorStd_sub_one_isHom
    (R := K) (V := U) (b₁ := b₁) hp.ne_zero hch (1 + D)
  obtain ⟨hB, hpar_wt⟩ := DistSl2.TruncatedSymmetricAlgebra.weightBound_and_parity_trivialTensorStd
    (R := K) (V := U) (b₁ := b₁) hp.ne_zero hch
  have hN_par := (hasParity_iff_of_equiv e heN).mp <| hasParity_truncSymDegP_of_hasParity hp2
    (by rw [Core.lTensor_pow, hD, LinearMap.lTensor_zero]) (Core.hasParity_lTensor hpar)
    (fun hne => hpblk (right_ne_zero_of_mul
      (Core.blockCount_lTensor (V := Fin (b₁ + 1) → K) D p ▸ hne)))
  exact (hasLayerParity_iff_of_equiv e heN heg).mpr <|
    hasLayerParity_of_hasFrobWeightGap hp2 hN_isHom hB hpar_wt hN_par fun k hk _ =>
      hasFrobWeightGap_bottomLayer_truncSymDegP hp2 hb₁ hb₁p hD hk hfree hgap

end WeightGap

section JordanFamilies

/-- **Unified Closed-Form Criterion:** Single algebraic criterion
`c = 1 ∨ (w * (p - c) - p) * (w - 1) ≤ p - 1` proving `HasLayerParity` for `S̄^p(J_w ⊗ J_c)` over
every odd prime `p ≥ 3`, `1 ≤ w ≤ p`, `1 ≤ c ≤ p`, with exact target parity `p * (w + c) + 1`. -/
theorem hasLayerParity_truncSymDegP_of_mul_sub_le {w c : ℕ}
    (hp2 : p ≠ 2) (hw1 : 1 ≤ w) (hwp : w ≤ p) (hc1 : 1 ≤ c) (hcp : c ≤ p)
    (hbound : c = 1 ∨ (w * (p - c) - p) * (w - 1) ≤ p - 1) :
    HasLayerParity p
      (mapDeg K p (1 + (JordanBlock.shift K c).lTensor (Fin w → K)) p - 1)
      (mapDeg K p ((JordanBlock.unip K w).rTensor (Fin c → K)) p)
      (p * (w + c) + 1) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp2).1
  have hpblk_shift : ∀ m, blockCount (JordanBlock.shift K m) p ≠ 0 → m % 2 = 1 :=
    fun m hne => by
      have hmp : m = p := by_contra fun hne' => hne (by simp [blockCount_shift, Ne.symm hne'])
      exact hmp ▸ hp.eq_two_or_odd.resolve_left hp2
  rcases eq_or_lt_of_le hc1 with rfl | hc2
  · exact hasLayerParity_truncSymDegP_of_c_eq_one hp2 (JordanBlock.shift_pow_eq_zero_of_le K hwp)
      (HasParity.shift fun _ => rfl) (hpblk_shift w)
  · rcases eq_or_lt_of_le hw1 with rfl | hw2
    · exact hasLayerParity_truncSymDegP_of_mul_lt hp2 hc1 hcp
        (by simpa [Module.finrank_fin_fun] using (show p - c < p by omega))
        ⟨1, JordanBlock.shift_pow_self K 1⟩ (HasParity.shift fun _ => rfl)
    · have hbd : (w * (p - c) - p) * (w - 1) ≤ p - 1 := hbound.resolve_left (by omega)
      obtain ⟨b₁, rfl⟩ : ∃ b₁, w = b₁ + 1 := ⟨w - 1, by omega⟩
      exact hasLayerParity_truncSymDegP_of_weightGap (t := p - c) hp2 hw2 hwp
        (JordanBlock.shift_pow_eq_zero_of_le K hcp) (HasParity.shift fun _ => rfl)
        (hpblk_shift c)
        (fun m hm hmp => Core.isFreeNilpotent_truncSym_jordan_of_lt_add hp
          (CharP.cast_eq_zero K p) hcp hmp (by omega))
        (fun d hsum hle => DistSl2.compWeight_gap_of_mul_sub_le hp3 (by omega) (by omega)
          (by simpa using hbd) hsum hle)

/-- **Theorem 5(3) Family 1 (`w = 2`, all `1 ≤ c ≤ p`, odd `p`).** -/
theorem hasLayerParity_truncSymDegP_w2 (hp2 : p ≠ 2) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) :
    HasLayerParity p
      (mapDeg K p (1 + (JordanBlock.shift K c).lTensor (Fin 2 → K)) p - 1)
      (mapDeg K p ((JordanBlock.unip K 2).rTensor (Fin c → K)) p)
      (p * (2 + c) + 1) :=
  hasLayerParity_truncSymDegP_of_mul_sub_le hp2 (by omega) (Fact.out : p.Prime).two_le hc1 hcp
    (Or.inr (by omega))

/-- **Theorem 5(3) Family 2 (`w = 3`, `(p + 1) / 2 ≤ c ≤ p`, odd `p`).** -/
theorem hasLayerParity_truncSymDegP_w3 (hp2 : p ≠ 2) {c : ℕ}
    (hc : (p + 1) / 2 ≤ c) (hcp : c ≤ p) :
    HasLayerParity p
      (mapDeg K p (1 + (JordanBlock.shift K c).lTensor (Fin 3 → K)) p - 1)
      (mapDeg K p ((JordanBlock.unip K 3).rTensor (Fin c → K)) p)
      (p * (3 + c) + 1) := by
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  exact hasLayerParity_truncSymDegP_of_mul_sub_le hp2 (by omega) hp3 (by omega) hcp
    (Or.inr (by omega))

/-- **Theorem 5(3) Family 3 (`c = p - 1`, all `1 ≤ w ≤ p`, odd `p`).** -/
theorem hasLayerParity_truncSymDegP_cSubOne (hp2 : p ≠ 2) {w : ℕ}
    (hw1 : 1 ≤ w) (hwp : w ≤ p) :
    HasLayerParity p
      (mapDeg K p (1 + (JordanBlock.shift K (p - 1)).lTensor (Fin w → K)) p - 1)
      (mapDeg K p ((JordanBlock.unip K w).rTensor (Fin (p - 1) → K)) p)
      (p * (w + (p - 1)) + 1) := by
  have hp3 := (DistSl2.odd_prime_bounds hp2).1
  refine hasLayerParity_truncSymDegP_of_mul_sub_le hp2 hw1 hwp (by omega) (by omega) (Or.inr ?_)
  rw [show p - (p - 1) = 1 by omega, mul_one, Nat.sub_eq_zero_of_le hwp, zero_mul]
  omega

/-- **Theorem 5(3) Family 4 (`c = p - 2`, all `1 ≤ w ≤ (p + 1) / 2`, odd `p`).** -/
theorem hasLayerParity_truncSymDegP_cSubTwo (hp2 : p ≠ 2) {w : ℕ}
    (hw1 : 1 ≤ w) (hw : w ≤ (p + 1) / 2) :
    HasLayerParity p
      (mapDeg K p (1 + (JordanBlock.shift K (p - 2)).lTensor (Fin w → K)) p - 1)
      (mapDeg K p ((JordanBlock.unip K w).rTensor (Fin (p - 2) → K)) p)
      (p * (w + (p - 2)) + 1) := by
  obtain ⟨hp3, hodd⟩ := DistSl2.odd_prime_bounds hp2
  refine hasLayerParity_truncSymDegP_of_mul_sub_le hp2 hw1 (by omega) (by omega) (by omega)
    (Or.inr ?_)
  rw [show p - (p - 2) = 2 by omega]
  by_cases h2w : w * 2 ≤ p
  · rw [Nat.sub_eq_zero_of_le h2w, zero_mul]
    omega
  · have : w * 2 - p = 1 := by omega
    rw [this, one_mul]
    omega

end JordanFamilies

end Theory.TruncatedSymmetricPower
