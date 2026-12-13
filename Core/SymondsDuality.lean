/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.ExpAlgInstances
import Core.JordanBlock
import ForMathlib.LinearAlgebra.CyclicModule.JordanSymmetric

/-!
# Ring-Level Prime-Power Symonds Duality

Establishes ring-level prime-power (`p.Prime`, `(p : R) = 0`, `1 ≤ N`) symmetric and truncated
symmetric duality over an arbitrary `[CommRing R]`:
* `Module.End.SameModIp.of_bottomLayerEquiv` for any `p ∣ n` over an arbitrary `[Ring R]`.
* Lemma A (`Core.symJordanFreeResolution_of_lt_prime`,
  `Core.symJordan_bottomLayerEquiv_exterior_of_lt_prime`,
  `Core.isFreeNilpotent_symJordan_of_lt_add`) for `N ≥ 1`, `w ≤ p ^ N`, `k < p` (uniform at `0`).
* Unified degree-`p` splitting `S^p(J_w) ≃ₗ[R] J_{p^(N-1)} × Q_w`, `p`-step `p^N`-free resolution
  of `Q_w`, additive-functor identification `L_w ≃ₗ[R] J_{w - p^(N-1)}`, and canonical quotient
  `Q_w ⧸ L_w ≃ₗ[R] S̄^p(J_w)` (`Core.truncSymDegPShortExact`, `Core.truncSymDegPQuotEquiv`).
* All-`N ≥ 1` top-range Symonds Duality (`w ≤ p ^ N`, `p ^ N < w + p`):
  `Core.symDegP_bottomLayerEquiv_of_lt_add`, `Core.truncSymDegP_bottomLayerEquiv_of_lt_add`,
  `Core.sameModIp_truncSymDegP_of_lt_add`, `Core.blockCount_truncSymDegP_of_lt_add`,
  `Core.subsingleton_bottomLayer_truncSymDegP_of_lt_add`, and all-`N` distinct-size negligibility
  `Core.isNegligible_truncSymDegP_of_lt_add_ne`.
-/

open LinearMap Module Module.End
open scoped TensorProduct

namespace Module.End

/-- General `SameModIp p` criterion for any `p ∣ n` from `n`-nilpotency and `BottomLayer`
equivalences on non-`p`-divisible block sizes `j + 1 < n`, over an arbitrary `[Ring R]`. -/
theorem SameModIp.of_bottomLayerEquiv {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {p n : ℕ} (hpn : p ∣ n) {N₁ : Module.End R M₁} {N₂ : Module.End R M₂}
    (h₁ : N₁ ^ n = 0) (h₂ : N₂ ^ n = 0)
    (e : ∀ j < n - 1, ¬ p ∣ (j + 1) → BottomLayer N₁ j ≃ₗ[R] BottomLayer N₂ j) :
    SameModIp p N₁ N₂ := fun c hc => by
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · simp [blockCount]
  · simp only [blockCount, Nat.ne_of_gt hcpos, ↓reduceIte]
    rcases lt_trichotomy c n with hlt | rfl | hgt
    · exact (e (c - 1) (by omega) (by rwa [Nat.sub_add_cancel hcpos])).finrank_eq
    · exact absurd hpn hc
    · have h₁' : Subsingleton (BottomLayer N₁ (c - 1)) := by
        simpa only [Nat.zero_add] using (Layer.subsingleton_iff_bottomLayer N₁ 0 (c - 1)).mp
          (Layer.subsingleton_of_pow_eq_zero_of_le N₁ h₁ (by omega))
      have h₂' : Subsingleton (BottomLayer N₂ (c - 1)) := by
        simpa only [Nat.zero_add] using (Layer.subsingleton_iff_bottomLayer N₂ 0 (c - 1)).mp
          (Layer.subsingleton_of_pow_eq_zero_of_le N₂ h₂ (by omega))
      exact (LinearEquiv.ofLinearMap
        (0 : BottomLayer N₁ (c - 1) →ₗ[R] BottomLayer N₂ (c - 1)) 0
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)).finrank_eq

end Module.End

namespace Core

universe u

section PrimePow

variable {R : Type u} [CommRing R] {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0)
include hp hp0

section LemmaA

/-- Lemma A resolution (`N ≥ 1`, `w ≤ p ^ N`, `k < p`, uniform at `k = 0`). -/
noncomputable def symJordanFreeResolution_of_lt_prime {N w k : ℕ}
    (hN : 1 ≤ N) (hw : w ≤ p ^ N) (hkp : k < p) :
    Module.End.FreeResolution (p ^ N) k
      (exteriorPower.map k (JordanBlock.unip R (p ^ N - w)) - 1)
      (SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) k - 1) :=
  KoszulComplex.koszulFreeResolution (JordanBlock.unipShortExact R hw)
    (JordanBlock.«section» R hw) (JordanBlock.proj_comp_section R hw) (p ^ N) k fun r hr =>
      JordanBlock.isFreeNilpotent_koszulEnd hp hp0 hN r
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- Lemma A `BottomLayer` equivalence `S^k(J_w) ↔ ⋀^k(J_{p^N - w})` for `j < p ^ N - 1`. -/
noncomputable def symJordan_bottomLayerEquiv_exterior_of_lt_prime {N w k j : ℕ}
    (hN : 1 ≤ N) (hw : w ≤ p ^ N) (hkp : k < p) (hj : j < p ^ N - 1) :
    Module.End.BottomLayer (SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) k - 1) j ≃ₗ[R]
      Module.End.BottomLayer (exteriorPower.map k (JordanBlock.unip R (p ^ N - w)) - 1)
        (if Even k then j else p ^ N - 2 - j) :=
  (symJordanFreeResolution_of_lt_prime hp hp0 hN hw hkp).bottomLayerEquiv hj

/-- Lemma A freeness: `p ^ N < w + k` implies `S^k(J_w)` is `p ^ N`-free (`k < p`). -/
theorem isFreeNilpotent_symJordan_of_lt_add {N w k : ℕ}
    (hN : 1 ≤ N) (hw : w ≤ p ^ N) (hkp : k < p) (hgt : p ^ N < w + k) :
    Module.End.IsFreeNilpotent
      (SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) k - 1) (p ^ N) := by
  have := exteriorPower.subsingleton_of_span_eq_top (m := k) (Pi.basisFun R (Fin (p ^ N - w)))
    (Module.Basis.span_eq _) (by simp; omega)
  exact (symJordanFreeResolution_of_lt_prime hp hp0 hN hw hkp).isFreeNilpotent_of_subsingleton

end LemmaA

section UnifiedDegPSplitting

/-- Unified degree-`p` kernel `Q_w := ker (JordanBlock.symDegPProj ...) ≤ S^p(J_w)`. -/
noncomputable abbrev symDegPKer {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    Submodule R ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin w → R) p) :=
  LinearMap.ker (JordanBlock.symDegPProj hp hp0 hN hw₁)

/-- Restricted nilpotent shift `(Sym^p(unip w) - 1)|_{Q_w}`. -/
noncomputable def symDegPKerEnd {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    Module.End R ↥(symDegPKer hp hp0 hN hw₁) :=
  (SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) p - 1).restrict fun x hx =>
    LinearMap.mem_ker.mpr <| by
      have : NeZero p := ⟨hp.ne_zero⟩
      have h1 := LinearMap.congr_fun (JordanBlock.symDegPProj_intertwine hp hp0 hN hw₁) x
      simp only [LinearMap.sub_apply, map_sub, Module.End.one_eq_id, id_apply, comp_apply,
        LinearMap.mem_ker.mp hx, map_zero, sub_zero] at h1 ⊢
      exact h1

/-- Equivariant splitting `S^p(J_w) ≃ₗ[R] J_{p^(N-1)} × Q_w` for all `N ≥ 1`, `q' ≤ w ≤ q`. -/
noncomputable def symDegPSplitEquiv {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w)
    (hw₂ : w ≤ p ^ N) :
    ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin w → R) p) ≃ₗ[R]
      (Fin (p ^ (N - 1)) → R) × ↥(symDegPKer hp hp0 hN hw₁) :=
  (LinearEquiv.ofSplitExact (symDegPKer hp hp0 hN hw₁).subtype
    (JordanBlock.symDegPProj hp hp0 hN hw₁) (JordanBlock.symDegPSection hp hp0 hN hw₂)
    Subtype.val_injective (Submodule.range_subtype _)
    (JordanBlock.symDegPProj_comp_section hp hp0 hN hw₁ hw₂)).trans <|
    (LinearEquiv.prodComm R _ _).trans <|
      (JordanBlock.frobTwistZModEquivFin hp hp0 (N - 1)).prodCongr (LinearEquiv.refl R _)

theorem symDegPSplitEquiv_intertwine {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w)
    (hw₂ : w ≤ p ^ N) :
    (symDegPSplitEquiv hp hp0 hN hw₁ hw₂).toLinearMap ∘ₗ
        (SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) p - 1) =
      ((JordanBlock.shift R (p ^ (N - 1))).prodMap (symDegPKerEnd hp hp0 hN hw₁)) ∘ₗ
        (symDegPSplitEquiv hp hp0 hN hw₁ hw₂).toLinearMap := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine LinearMap.ext fun x => ?_
  have hsec_sub : (SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) p - 1).comp
        (JordanBlock.symDegPSection hp hp0 hN hw₂) =
      (JordanBlock.symDegPSection hp hp0 hN hw₂).comp
        (TruncatedSymmetricAlgebra.frobTwistMap R p (regularShift R (p ^ (N - 1))) - 1) := by
    rw [sub_comp, comp_sub, Module.End.one_eq_id, id_comp, Module.End.one_eq_id, comp_id,
      JordanBlock.symDegPSection_intertwine hp hp0 hN hw₂]
  have hnat := LinearEquiv.ofSplitExact_natural
    (i := (symDegPKer hp hp0 hN hw₁).subtype) (π := JordanBlock.symDegPProj hp hp0 hN hw₁)
    (s := JordanBlock.symDegPSection hp hp0 hN hw₂)
    (i' := (symDegPKer hp hp0 hN hw₁).subtype) (π' := JordanBlock.symDegPProj hp hp0 hN hw₁)
    (s' := JordanBlock.symDegPSection hp hp0 hN hw₂)
    (hi := Subtype.val_injective) (hex := Submodule.range_subtype _)
    (hsec := JordanBlock.symDegPProj_comp_section hp hp0 hN hw₁ hw₂)
    Subtype.val_injective (Submodule.range_subtype _)
    (JordanBlock.symDegPProj_comp_section hp hp0 hN hw₁ hw₂)
    (fA := symDegPKerEnd hp hp0 hN hw₁)
    (fB := SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) p - 1)
    (fC := TruncatedSymmetricAlgebra.frobTwistMap R p (regularShift R (p ^ (N - 1))) - 1)
    (LinearMap.ext fun _ => rfl) hsec_sub x
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, symDegPSplitEquiv, LinearEquiv.trans_apply,
    hnat, LinearEquiv.prodComm_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    prodMap_apply]
  exact Prod.ext (LinearMap.congr_fun (JordanBlock.frobTwistZModEquivFin_intertwine hp hp0 _) _) rfl

/-- `p`-step `p^N`-free resolution `0 → ⋀^p(J_{q - w}) → … → Q_w → 0` (`N ≥ 1`, `q' ≤ w ≤ q`). -/
noncomputable def symDegPKerFreeResolution {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w)
    (hw₂ : w ≤ p ^ N) :
    Module.End.FreeResolution (p ^ N) p
      (exteriorPower.map p (JordanBlock.unip R (p ^ N - w)) - 1)
      (symDegPKerEnd hp hp0 hN hw₁) := by
  cases p with
  | zero => exact absurd rfl hp.ne_zero
  | succ m =>
    have hq_int : JordanBlock.proj R hw₂ ∘ₗ JordanBlock.unip R ((m + 1) ^ N) =
        JordanBlock.unip R w ∘ₗ JordanBlock.proj R hw₂ :=
      (JordanBlock.unipShortExact R hw₂).intertwine_q
    have hπ_int : SymmetricAlgebra.mapDeg R (JordanBlock.proj R hw₂) (m + 1) ∘ₗ
          (SymmetricAlgebra.mapDeg R (JordanBlock.unip R ((m + 1) ^ N)) (m + 1) - 1) =
        (SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) (m + 1) - 1) ∘ₗ
          SymmetricAlgebra.mapDeg R (JordanBlock.proj R hw₂) (m + 1) := by
      rw [comp_sub, sub_comp, Module.End.one_eq_id, comp_id, Module.End.one_eq_id, id_comp,
        ← SymmetricAlgebra.mapDeg_comp, ← SymmetricAlgebra.mapDeg_comp, hq_int]
    exact Module.End.FreeResolution.succ
      (KoszulComplex.koszulKerFreeResolution (JordanBlock.unipShortExact R hw₂)
        (JordanBlock.«section» R hw₂) (JordanBlock.proj_comp_section R hw₂) ((m + 1) ^ N) m
        fun r h1 h2 => JordanBlock.isFreeNilpotent_koszulEnd hp hp0 hN r
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
      (Module.End.ShortExact.kerOfComp
        (SymmetricAlgebra.mapDeg_surjective R (JordanBlock.unipShortExact R hw₂).surjective_q
          (m + 1)) hπ_int (JordanBlock.symDegPProj_comp_proj hp hp0 hN hw₁ hw₂))
      (JordanBlock.isFreeNilpotent_ker_symDegPProj_self hp hp0 hN)

/-- `BottomLayer` equivalence for `Q_w` against `⋀^p(J_{p^N - w})` (`j < p ^ N - 1`). -/
noncomputable def symDegPKer_bottomLayerEquiv_exterior {N w j : ℕ}
    (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) (hw₂ : w ≤ p ^ N) (hj : j < p ^ N - 1) :
    Module.End.BottomLayer (symDegPKerEnd hp hp0 hN hw₁) j ≃ₗ[R]
      Module.End.BottomLayer (exteriorPower.map p (JordanBlock.unip R (p ^ N - w)) - 1)
        (if Even p then j else p ^ N - 2 - j) :=
  (symDegPKerFreeResolution hp hp0 hN hw₁ hw₂).bottomLayerEquiv hj

/-- Canonical Frobenius-power submodule `L_w = frobTwist ∩ Q_w = ker (mkDeg_w)|_{Q_w} ≤ Q_w`. -/
noncomputable abbrev symDegPKerFrobSub {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    Submodule R ↥(symDegPKer hp hp0 hN hw₁) :=
  (TruncatedSymmetricAlgebra.frobTwist R (Fin w → R) p).submoduleOf (symDegPKer hp hp0 hN hw₁)

/-- Equivariant additive-functor identification `J_{w - q'} ≃ₗ[R] L_w` (`q' ≤ w`), sending
`e_j ↦ (ι e_{q' + j})^p` and intertwining `JordanBlock.shift R (w - q')` via `frobTwistMap`. -/
noncomputable def symDegPKerFrobSubEquiv {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    (Fin (w - p ^ (N - 1)) → R) ≃ₗ[R] ↥(symDegPKerFrobSub hp hp0 hN hw₁) :=
  let E : KoszulComplex.SplitShortExact R (Fin (w - p ^ (N - 1)) → R) (Fin w → R)
      (Fin (p ^ (N - 1)) → R) :=
    ⟨JordanBlock.incl R hw₁, JordanBlock.proj R hw₁, JordanBlock.«section» R hw₁,
      JordanBlock.incl_injective R hw₁, JordanBlock.exact_incl_proj R hw₁,
      JordanBlock.proj_comp_section R hw₁⟩
  let e₂ : ↥(LinearMap.ker
        (TruncatedSymmetricAlgebra.frobTwistMap R p (JordanBlock.proj R hw₁))) ≃ₗ[R]
      ↥(symDegPKerFrobSub hp hp0 hN hw₁) :=
    { toFun := fun z =>
        ⟨⟨z.1.1, (JordanBlock.mem_ker_symDegPProj_iff_of_mem_frobTwist hp hp0 hN hw₁ z.1).mpr
          (LinearMap.mem_ker.mp z.2)⟩, z.1.2⟩
      invFun := fun z =>
        ⟨⟨z.1.1, z.2⟩, LinearMap.mem_ker.mpr <|
          (JordanBlock.mem_ker_symDegPProj_iff_of_mem_frobTwist hp hp0 hN hw₁ ⟨z.1.1, z.2⟩).mp
            z.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (TruncatedSymmetricAlgebra.frobTwistBasisEquiv R hp.ne_zero
      (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0)
      (Pi.basisFun R (Fin (w - p ^ (N - 1))))).trans <|
    (TruncatedSymmetricAlgebra.frobTwistKerEquivOfSplit R hp.ne_zero
      (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0) E).trans e₂

theorem symDegPKerFrobSubEquiv_single {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w)
    (j : Fin (w - p ^ (N - 1))) :
    ((symDegPKerFrobSubEquiv hp hp0 hN hw₁ (Pi.single j 1)).1.1 :
        SymmetricAlgebra R (Fin w → R)) =
      (SymmetricAlgebra.ι R (Fin w → R) (Pi.single ⟨p ^ (N - 1) + j.1, by omega⟩ 1)) ^ p := by
  have hincl : JordanBlock.incl R hw₁ (Pi.single j (1 : R)) =
      Pi.single ⟨p ^ (N - 1) + j.1, by omega⟩ 1 := funext fun i => by
    simp only [JordanBlock.incl, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
    split_ifs with h1 h2 h3 <;> first | rfl | omega
  rw [← Pi.basisFun_apply R (Fin (w - p ^ (N - 1))) j]
  simp only [symDegPKerFrobSubEquiv, LinearEquiv.trans_apply,
    TruncatedSymmetricAlgebra.frobTwistBasisEquiv_apply_basis,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TruncatedSymmetricAlgebra.coe_frobTwistKerEquivOfSplit_apply,
    TruncatedSymmetricAlgebra.frobTwistMap_pow, Pi.basisFun_apply, hincl]
  rfl

theorem symDegPKerFrobSubEquiv_intertwine {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    (symDegPKerFrobSub hp hp0 hN hw₁).subtype ∘ₗ
        (symDegPKerFrobSubEquiv hp hp0 hN hw₁).toLinearMap ∘ₗ
        JordanBlock.shift R (w - p ^ (N - 1)) =
      symDegPKerEnd hp hp0 hN hw₁ ∘ₗ (symDegPKerFrobSub hp hp0 hN hw₁).subtype ∘ₗ
        (symDegPKerFrobSubEquiv hp hp0 hN hw₁).toLinearMap := by
  refine LinearMap.ext fun v => Subtype.ext <| ?_
  have hch : ∀ m, 0 < m → m < p → (p.choose m : R) = 0 :=
    fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0
  have h1 := LinearMap.congr_fun
    (TruncatedSymmetricAlgebra.frobTwistBasisEquiv_intertwine R hp.ne_zero hch
      (Pi.basisFun R (Fin (w - p ^ (N - 1)))) (D := JordanBlock.shift R (w - p ^ (N - 1)))
      fun i j => by
        simp only [Pi.basisFun_repr, Pi.basisFun_apply, JordanBlock.shift_single]
        split_ifs
        · simp only [Pi.single_apply]
          split_ifs <;> simp [zero_pow hp.ne_zero]
        · simp [zero_pow hp.ne_zero]) v
  have h2 : TruncatedSymmetricAlgebra.frobTwistMap R p (JordanBlock.incl R hw₁) ∘ₗ
        TruncatedSymmetricAlgebra.frobTwistMap R p (JordanBlock.shift R (w - p ^ (N - 1))) =
      (TruncatedSymmetricAlgebra.frobTwistMap R p (JordanBlock.unip R w) - 1) ∘ₗ
        TruncatedSymmetricAlgebra.frobTwistMap R p (JordanBlock.incl R hw₁) := by
    rw [show JordanBlock.unip R w = 1 + JordanBlock.shift R w by ext u i; simp [JordanBlock.unip],
      TruncatedSymmetricAlgebra.frobTwistMap_one_add_sub_one R hp.ne_zero hch
        (JordanBlock.shift R w),
      ← TruncatedSymmetricAlgebra.frobTwistMap_comp,
      ← TruncatedSymmetricAlgebra.frobTwistMap_comp, JordanBlock.incl_intertwine_shift]
  have h3 := congrArg Subtype.val
    (LinearMap.congr_fun h2 (TruncatedSymmetricAlgebra.frobTwistBasisEquiv R hp.ne_zero hch
      (Pi.basisFun R (Fin (w - p ^ (N - 1)))) v))
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype, symDegPKerFrobSubEquiv,
    LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h1 h3 ⊢
  rw [h1]
  exact h3

/-- Canonical short exact sequence `0 → J_{w - q'} → Q_w → S̄^p(J_w) → 0` for `N ≥ 1`, `q' ≤ w`. -/
noncomputable def truncSymDegPShortExact {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    Module.End.ShortExact (JordanBlock.shift R (w - p ^ (N - 1)))
      (symDegPKerEnd hp hp0 hN hw₁)
      (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1) where
  i := (symDegPKerFrobSub hp hp0 hN hw₁).subtype ∘ₗ
    (symDegPKerFrobSubEquiv hp hp0 hN hw₁).toLinearMap
  q := TruncatedSymmetricAlgebra.mkDeg R p (Fin w → R) p ∘ₗ (symDegPKer hp hp0 hN hw₁).subtype
  injective_i := Subtype.val_injective.comp (symDegPKerFrobSubEquiv hp hp0 hN hw₁).injective
  surjective_q z := by
    let eq' := JordanBlock.primePowRegEquiv hp hp0 (N - 1)
    obtain ⟨x, rfl⟩ := TruncatedSymmetricAlgebra.mkDeg_surjective R p (Fin w → R) p z
    let y := TruncatedSymmetricAlgebra.frobTwistMap R p
      (JordanBlock.«section» R hw₁ ∘ₗ eq'.symm.toLinearMap)
      (JordanBlock.symDegPProj hp hp0 hN hw₁ x)
    have hy : JordanBlock.symDegPProj hp hp0 hN hw₁ y.1 =
        JordanBlock.symDegPProj hp hp0 hN hw₁ x := by
      have hsub := LinearMap.congr_fun
        (JordanBlock.symDegPProj_comp_frobTwist_subtype hp hp0 hN hw₁) y
      simp only [comp_apply, Submodule.coe_subtype] at hsub
      rw [hsub]
      dsimp only [y]
      have hid : (eq'.toLinearMap ∘ₗ JordanBlock.proj R hw₁) ∘ₗ
          (JordanBlock.«section» R hw₁ ∘ₗ eq'.symm.toLinearMap) = LinearMap.id :=
        LinearMap.ext fun v => by
          simp only [comp_apply, id_apply, ← comp_apply (f := JordanBlock.proj R hw₁),
            JordanBlock.proj_comp_section, LinearEquiv.coe_toLinearMap,
            LinearEquiv.apply_symm_apply]
      rw [← comp_apply (f := TruncatedSymmetricAlgebra.frobTwistMap R p _),
        ← TruncatedSymmetricAlgebra.frobTwistMap_comp, hid,
        TruncatedSymmetricAlgebra.frobTwistMap_id, id_apply]
    refine ⟨⟨x - y.1, LinearMap.mem_ker.mpr (by rw [map_sub, hy, sub_self])⟩, ?_⟩
    simp [map_sub, LinearMap.mem_ker.mp y.2]
  exact x :=
    ⟨fun h0 => ⟨(symDegPKerFrobSubEquiv hp hp0 hN hw₁).symm ⟨x, LinearMap.mem_ker.mpr h0⟩, by simp⟩,
      fun ⟨v, hv⟩ => hv ▸ LinearMap.mem_ker.mp (symDegPKerFrobSubEquiv hp hp0 hN hw₁ v).2⟩
  intertwine_i := symDegPKerFrobSubEquiv_intertwine hp hp0 hN hw₁
  intertwine_q := LinearMap.ext fun x => Subtype.ext <| by
    simp only [comp_apply, Submodule.coe_subtype, symDegPKerEnd, LinearMap.restrict_apply,
      LinearMap.sub_apply, Module.End.one_eq_id, id_apply, map_sub, Submodule.coe_sub,
      TruncatedSymmetricAlgebra.coe_mkDeg_apply]
    exact congrArg (· - TruncatedSymmetricAlgebra.mk R p (Fin w → R) x.1.1)
      (AlgHom.congr_fun
        (TruncatedSymmetricAlgebra.map_comp_mk R p (JordanBlock.unip R w)) x.1.1).symm

/-- Canonical quotient isomorphism `Q_w ⧸ L_w ≃ₗ[R] S̄^p(J_w)` for all `N ≥ 1`, `q' ≤ w`. -/
noncomputable def truncSymDegPQuotEquiv {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    (↥(symDegPKer hp hp0 hN hw₁) ⧸ symDegPKerFrobSub hp hp0 hN hw₁) ≃ₗ[R]
      ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R p (Fin w → R) p) :=
  (Submodule.quotEquivOfEq _ _ (Submodule.ext fun _ => Iff.rfl)).trans
    ((truncSymDegPShortExact hp hp0 hN hw₁).q.quotKerEquivOfSurjective
      (truncSymDegPShortExact hp hp0 hN hw₁).surjective_q)

theorem truncSymDegPQuotEquiv_intertwine {N w : ℕ} (hN : 1 ≤ N) (hw₁ : p ^ (N - 1) ≤ w) :
    (truncSymDegPQuotEquiv hp hp0 hN hw₁).toLinearMap ∘ₗ
        Submodule.mapQ (symDegPKerFrobSub hp hp0 hN hw₁) (symDegPKerFrobSub hp hp0 hN hw₁)
          (symDegPKerEnd hp hp0 hN hw₁) (fun x hx => LinearMap.mem_ker.mpr <| by
            have hq := LinearMap.congr_fun (truncSymDegPShortExact hp hp0 hN hw₁).intertwine_q x
            have hx0 : TruncatedSymmetricAlgebra.mkDeg R p (Fin w → R) p x.1 = 0 := hx
            simpa [truncSymDegPShortExact, hx0] using hq) =
      (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1) ∘ₗ
        (truncSymDegPQuotEquiv hp hp0 hN hw₁).toLinearMap :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun x =>
    LinearMap.congr_fun (truncSymDegPShortExact hp hp0 hN hw₁).intertwine_q x

end UnifiedDegPSplitting

section SymondsDualityTopRange

omit hp0 in
/-- `p ^ N < w + p` automatically implies `p ^ (N - 1) ≤ w` for every prime `p` and `N ≥ 1`. -/
theorem pow_sub_one_le_of_lt_add {N w : ℕ} (hN : 1 ≤ N) (hlt : p ^ N < w + p) :
    p ^ (N - 1) ≤ w := by
  have h1 : 1 ≤ p ^ (N - 1) := Nat.one_le_pow _ _ hp.pos
  have h2 : p ^ N = p ^ (N - 1) + p ^ (N - 1) * (p - 1) := by
    rw [← mul_one_add, show 1 + (p - 1) = p by have := hp.two_le; omega,
      ← pow_succ, Nat.sub_add_cancel hN]
  have h3 : p - 1 ≤ p ^ (N - 1) * (p - 1) := by simpa using Nat.mul_le_mul_right (p - 1) h1
  omega

variable {N w : ℕ} (hN : 1 ≤ N) (hw : w ≤ p ^ N) (hlt : p ^ N < w + p)
include hN hw hlt

/-- Top-range freeness of `Q_w`: `w ≤ p ^ N` and `p ^ N < w + p` imply `Q_w` is `p ^ N`-free. -/
theorem isFreeNilpotent_symDegPKer_of_lt_add :
    Module.End.IsFreeNilpotent
      (symDegPKerEnd hp hp0 hN (pow_sub_one_le_of_lt_add hp hN hlt)) (p ^ N) := by
  have := exteriorPower.subsingleton_of_span_eq_top (m := p) (Pi.basisFun R (Fin (p ^ N - w)))
    (Module.Basis.span_eq _) (by simp; omega)
  exact (symDegPKerFreeResolution hp hp0 hN
    (pow_sub_one_le_of_lt_add hp hN hlt) hw).isFreeNilpotent_of_subsingleton

/-- All-`N ≥ 1` top-range Symonds Duality for `S^p(J_w)` (`≡ J_{p^(N-1)}` mod `p^N`-free). -/
noncomputable def symDegP_bottomLayerEquiv_of_lt_add {j : ℕ} (hj : j < p ^ N - 1) :
    Module.End.BottomLayer (SymmetricAlgebra.mapDeg R (JordanBlock.unip R w) p - 1) j ≃ₗ[R]
      Module.End.BottomLayer (JordanBlock.shift R (p ^ (N - 1))) j :=
  have hw₁ := pow_sub_one_le_of_lt_add hp hN hlt
  have : Subsingleton (Module.End.BottomLayer (symDegPKerEnd hp hp0 hN hw₁) j) :=
    ((isFreeNilpotent_iff_subsingleton_bottomLayer _ (p ^ N)).mp
      (isFreeNilpotent_symDegPKer_of_lt_add hp hp0 hN hw hlt)).2 j hj
  ((BottomLayer.equiv (symDegPSplitEquiv hp hp0 hN hw₁ hw)
    (symDegPSplitEquiv_intertwine hp hp0 hN hw₁ hw) j).trans
    (BottomLayer.prodEquiv (JordanBlock.shift R (p ^ (N - 1)))
      (symDegPKerEnd hp hp0 hN hw₁) j)).trans
    { toFun := Prod.fst
      invFun := fun x => (x, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }

/-- All-`N ≥ 1` top-range Symonds Duality for `S̄^p(J_w)` (`≡ J_{p^N + p^(N-1) - w}`). -/
noncomputable def truncSymDegP_bottomLayerEquiv_of_lt_add {j : ℕ} (hj : j < p ^ N - 1) :
    Module.End.BottomLayer
        (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1) j ≃ₗ[R]
      Module.End.BottomLayer (JordanBlock.shift R (p ^ N + p ^ (N - 1) - w)) j :=
  have hw₁ := pow_sub_one_le_of_lt_add hp hN hlt
  have hfree := isFreeNilpotent_symDegPKer_of_lt_add hp hp0 hN hw hlt
  have hq'1 : 1 ≤ p ^ (N - 1) := Nat.one_le_pow _ _ hp.pos
  have hq2 : 2 ≤ p ^ N := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have h1 : j = p ^ N - 2 - (p ^ N - 2 - j) := by omega
  let e₀ : Module.End.BottomLayer
        (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1) j ≃ₗ[R]
      Module.End.BottomLayer
        (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1)
        (p ^ N - 2 - (p ^ N - 2 - j)) :=
    Submodule.subquotientEquivOfEq (by rw [← h1]) (by rw [← h1])
  let e₁ := e₀.trans ((truncSymDegPShortExact hp hp0 hN hw₁).hellerEquiv hfree
    (k := p ^ N - 2 - j) (by omega))
  e₁.trans <|
    if h : p ^ (N - 1) < w ∧ j = p ^ N + p ^ (N - 1) - w - 1 then
      have hidx : p ^ N - 2 - j = w - p ^ (N - 1) - 1 := by
        have := h.1; have := h.2; omega
      have hidx' : p ^ N + p ^ (N - 1) - w - 1 = j := h.2.symm
      let eA : Module.End.BottomLayer (JordanBlock.shift R (w - p ^ (N - 1))) (p ^ N - 2 - j) ≃ₗ[R]
          Module.End.BottomLayer (JordanBlock.shift R (w - p ^ (N - 1))) (w - p ^ (N - 1) - 1) :=
        Submodule.subquotientEquivOfEq (by rw [hidx]) (by rw [hidx])
      let eB : Module.End.BottomLayer (JordanBlock.shift R (p ^ N + p ^ (N - 1) - w))
            (p ^ N + p ^ (N - 1) - w - 1) ≃ₗ[R]
          Module.End.BottomLayer (JordanBlock.shift R (p ^ N + p ^ (N - 1) - w)) j :=
        Submodule.subquotientEquivOfEq (by rw [hidx']) (by rw [hidx'])
      (eA.trans (JordanBlock.bottomLayerEquiv R (by have := h.1; omega))).trans
        ((JordanBlock.bottomLayerEquiv R (by omega)).symm.trans eB)
    else
      have : Subsingleton (Module.End.BottomLayer
          (JordanBlock.shift R (w - p ^ (N - 1))) (p ^ N - 2 - j)) :=
        JordanBlock.subsingleton_bottomLayer R (by omega)
      have : Subsingleton (Module.End.BottomLayer
          (JordanBlock.shift R (p ^ N + p ^ (N - 1) - w)) j) :=
        JordanBlock.subsingleton_bottomLayer R (by omega)
      { toFun := 0, invFun := 0, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp,
        left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _ }

/-- Ring-level `SameModIp p` for `S̄^p(J_w)` in the top range `p ^ N < w + p`, `w ≤ p ^ N`
over an arbitrary `[CommRing R]`. -/
theorem sameModIp_truncSymDegP_of_lt_add :
    Module.End.SameModIp p
      (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1)
      (JordanBlock.shift R (p ^ N + p ^ (N - 1) - w)) := by
  have hw₁ := pow_sub_one_le_of_lt_add hp hN hlt
  have hfree := isFreeNilpotent_symDegPKer_of_lt_add hp hp0 hN hw hlt
  refine Module.End.SameModIp.of_bottomLayerEquiv (dvd_pow_self p (by omega : N ≠ 0))
    ((truncSymDegPShortExact hp hp0 hN hw₁).pow_eq_zero_right hfree.pow_eq_zero)
    (by
      let d := p ^ N + p ^ (N - 1) - w
      change JordanBlock.shift R d ^ (p ^ N) = 0
      rw [show p ^ N = d + (p ^ N - d) by omega, pow_add, JordanBlock.shift_pow_self, zero_mul])
    fun j hj _ => truncSymDegP_bottomLayerEquiv_of_lt_add hp hp0 hN hw hlt hj

/-- Non-`p`-divisible block counts of `S̄^p(J_w)` for all `N ≥ 1`, `w ≤ p ^ N`, `p ^ N < w + p`. -/
theorem blockCount_truncSymDegP_of_lt_add [StrongRankCondition R] {c : ℕ} (hc : ¬ p ∣ c) :
    Module.End.blockCount
      (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1) c =
        if c = p ^ N + p ^ (N - 1) - w then 1 else 0 := by
  rw [sameModIp_truncSymDegP_of_lt_add hp hp0 hN hw hlt c hc, Module.End.blockCount_shift]
  have hpos : p ^ N + p ^ (N - 1) - w ≠ 0 := by
    have := pow_pos hp.pos (N - 1)
    omega
  simp [hpos]

/-- Every `BottomLayer` of `S̄^p(J_w)` below `p ^ N - 1` vanishes except at
`j = p ^ N + p ^ (N - 1) - w - 1`. -/
theorem subsingleton_bottomLayer_truncSymDegP_of_lt_add {j : ℕ} (hj : j < p ^ N - 1)
    (hne : j ≠ p ^ N + p ^ (N - 1) - w - 1) :
    Subsingleton (Module.End.BottomLayer
      (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R w) p - 1) j) :=
  have := JordanBlock.subsingleton_bottomLayer R (Or.inr hne)
  (truncSymDegP_bottomLayerEquiv_of_lt_add hp hp0 hN hw hlt hj).injective.subsingleton

end SymondsDualityTopRange

/-- All-`N : ℕ` ring-level top-range distinct-size negligibility for `S̄^p`: any intertwining map
`J_a → J_b` between distinct blocks in `(p ^ N - p, p ^ N]` induces a `p ^ N`-negligible map on
`S̄^p` (requiring only intertwining, not `IsInRad`). -/
theorem isNegligible_truncSymDegP_of_lt_add_ne {N a b : ℕ}
    (ha : a ≤ p ^ N) (halt : p ^ N < a + p) (hb : b ≤ p ^ N) (hblt : p ^ N < b + p)
    (hab : a ≠ b) {T : (Fin a → R) →ₗ[R] (Fin b → R)}
    (hT : T ∘ₗ JordanBlock.shift R a = JordanBlock.shift R b ∘ₗ T) :
    IsNegligible (p ^ N)
      (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R a) p - 1)
      (TruncatedSymmetricAlgebra.mapDeg R p (JordanBlock.unip R b) p - 1)
      (TruncatedSymmetricAlgebra.mapDeg R p T p) := by
  refine VanishesBelow.of_subsingleton_bottomLayer
    ((truncSymExpAlg R p hp.one_lt
      (fun _ => choose_prime_eq_zero_of_natCast_eq_zero hp hp0)).map_intertwine_sub_one hT p)
    fun k hk => ?_
  have hN : 1 ≤ N := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have hq'1 : 1 ≤ p ^ (N - 1) := Nat.one_le_pow _ _ hp.pos
  exact if hka : k = p ^ N + p ^ (N - 1) - a - 1 then
    Or.inr (subsingleton_bottomLayer_truncSymDegP_of_lt_add hp hp0 hN hb hblt hk (by omega))
  else Or.inl (subsingleton_bottomLayer_truncSymDegP_of_lt_add hp hp0 hN ha halt hk hka)

end PrimePow

end Core
