/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.ExteriorAlgebra.Codiff
import ForMathlib.RepresentationTheory.ProjectiveHomology
import ForMathlib.RepresentationTheory.Symmetric.GradedCoinvariants

/-!
# Signed Permutation Complex and Exterior Coinvariant Identification

Defines `Representation.Coinvariants.tprodCharTwistEquiv` (+ `_natural`), the signed permutation
complex (`signRep`, `permSignRep`, `permSignEta`, `permSignEps`, `permSignHomologyRep`), and under
`IsUnit (2 : R)` the natural isomorphism `exteriorPower.coinvariantsPermSignEquiv` intertwining
`permSignEta ↔ codiff` and `permSignEps ↔ wedgeRight`.
-/

open scoped TensorProduct

namespace Representation

section CharTwistBridge

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

/-- Bridge `Coinvariants (ρM ⊗ (trivial R ⊗ χ)) ≃ₗ[R] Coinvariants (ρM ⊗ χ)` via `rid`. -/
noncomputable def Coinvariants.tprodCharTwistEquiv (ρM : Representation R G M) (χ : G →* Rˣ) :
    Coinvariants (ρM.tprod ((trivial R G R).charTwist χ)) ≃ₗ[R] Coinvariants (ρM.charTwist χ) :=
  Coinvariants.congr <| Representation.Equiv.mk (_root_.TensorProduct.rid R M)
    fun g => TensorProduct.ext' fun m r => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tprod_apply,
        TensorProduct.map_tmul, charTwist_apply, trivial_apply, LinearMap.smul_apply,
        _root_.TensorProduct.rid_tmul, smul_eq_mul, map_smul, mul_comm (χ g : R) r, mul_smul]

@[simp] theorem Coinvariants.tprodCharTwistEquiv_mk (ρM : Representation R G M) (χ : G →* Rˣ)
    (m : M) (r : R) :
    Coinvariants.tprodCharTwistEquiv ρM χ (Coinvariants.mk _ (m ⊗ₜ[R] r)) =
      Coinvariants.mk (ρM.charTwist χ) (r • m) :=
  rfl

theorem Coinvariants.tprodCharTwistEquiv_natural {M' : Type*} [AddCommGroup M'] [Module R M']
    {ρM : Representation R G M} {ρM' : Representation R G M'}
    (T : IntertwiningMap ρM ρM') (χ : G →* Rˣ) :
    (Coinvariants.tprodCharTwistEquiv ρM' χ).toLinearMap ∘ₗ
        Coinvariants.map _ _ (T.rTensor _) =
      Coinvariants.map (ρM.charTwist χ) (ρM'.charTwist χ) (T.charTwist χ) ∘ₗ
        (Coinvariants.tprodCharTwistEquiv ρM χ).toLinearMap :=
  Coinvariants.hom_ext <| TensorProduct.ext' fun _ _ => by
    simp [IntertwiningMap.charTwist]

/-- Action of `permRep` on a basis indicator `Pi.single i c`. -/
theorem permRep_single (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]
    (σ : Equiv.Perm ι) (i : ι) (c : R) :
    permRep R ι σ (Pi.single i c) = Pi.single (σ i) c := by
  ext k
  simp [permRep, Pi.single_apply, Equiv.Perm.inv_def, σ.symm_apply_eq]

variable (R : Type*) [CommRing R]

/-- Sign representation `sgn_n` of `S_n` on `R`. -/
noncomputable abbrev signRep (n : ℕ) : Representation R (Equiv.Perm (Fin n)) R :=
  (trivial R (Equiv.Perm (Fin n)) R).charTwist (TauCeti.signLinearCharacter R (Fin n))

/-- Sign-twisted permutation representation `perm_n ⊗ sgn_n` of `S_n` on `Fin n → R`. -/
noncomputable abbrev permSignRep (n : ℕ) : Representation R (Equiv.Perm (Fin n)) (Fin n → R) :=
  (permRep R (Fin n)).charTwist (TauCeti.signLinearCharacter R (Fin n))

/-- Sign-twisted diagonal intertwiner `signRep R n → permSignRep R n`. -/
noncomputable abbrev permSignEta (n : ℕ) : IntertwiningMap (signRep R n) (permSignRep R n) :=
  (permEta R (Fin n)).charTwist (TauCeti.signLinearCharacter R (Fin n))

/-- Sign-twisted augmentation intertwiner `permSignRep R n → signRep R n`. -/
noncomputable abbrev permSignEps (n : ℕ) : IntertwiningMap (permSignRep R n) (signRep R n) :=
  (permEps R (Fin n)).charTwist (TauCeti.signLinearCharacter R (Fin n))

/-- Sign-twisted homology representation `ker (permSignEps) ⧸ range (permSignEta)`. -/
noncomputable abbrev permSignHomologyRep (n : ℕ) :
    Representation R (Equiv.Perm (Fin n)) (permHomology R (Fin n)) :=
  (permHomologyRep R (Fin n)).charTwist (TauCeti.signLinearCharacter R (Fin n))

theorem permSignEps_comp_permSignEta {n : ℕ} (hn0 : (n : R) = 0) :
    (permSignEps R n).comp (permSignEta R n) = 0 :=
  IntertwiningMap.ext <| LinearMap.ext fun c => by
    change ∑ _ : Fin n, c = 0
    simp [hn0]

/-- Equivalence between the subquotient of the signed permutation complex and
`permSignHomologyRep`. -/
noncomputable def permSignHomologyEquiv (n : ℕ) :
    (subquotientRep (permSignEta R n) (permSignEps R n)).Equiv (permSignHomologyRep R n) :=
  Representation.Equiv.mk (LinearEquiv.refl R _) fun _ =>
    LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl

end CharTwistBridge

section PermSignHomology

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] {m : ℕ}
  (ρP : Representation R (Equiv.Perm (Fin (m + 1))) P)
  [Module.Projective (MonoidAlgebra R (Equiv.Perm (Fin (m + 1)))) ρP.asModule]

/-- Combined projective splitting of both exact sequences of the signed permutation complex. -/
theorem permSign_splitExact (hn0 : ((m + 1 : ℕ) : R) = 0) :
    Nonempty (SplitExact ((kerSubrepIncl (permSignEps R (m + 1))).lTensor ρP)
        ((permSignEps R (m + 1)).lTensor ρP) ×
      SplitExact ((rangeToKer (permSignEta R (m + 1)) (permSignEps R (m + 1))
          (permSignEps_comp_permSignEta R hn0)).lTensor ρP)
        ((subquotientProj (permSignEta R (m + 1)) (permSignEps R (m + 1))).lTensor ρP)) := by
  let ε := permSignEps R (m + 1)
  let η := permSignEta R (m + 1)
  have : Module.Projective R (↥(LinearMap.ker ε.toLinearMap) ⧸
      (LinearMap.range η.toLinearMap).submoduleOf (LinearMap.ker ε.toLinearMap)) :=
    permHomology_projective R (Fin (m + 1)) (by simpa using hn0)
  obtain ⟨h1⟩ := tprod_splitExact_of_projective (ρP := ρP) (kerSubrepIncl ε) ε Subtype.val_injective
    (permEps_surjective R (Fin (m + 1)))
    (Submodule.range_subtype (LinearMap.ker ε.toLinearMap))
  obtain ⟨h2⟩ := tprod_splitExact_of_projective (ρP := ρP)
    (rangeToKer η ε (permSignEps_comp_permSignEta R hn0)) (subquotientProj η ε)
    (fun _ _ h => congrFun (congrArg Subtype.val h) 0) (Submodule.mkQ_surjective _)
    (by
      rw [subquotientProj, Submodule.ker_mkQ]
      ext ⟨x, hx⟩
      exact ⟨fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩)
  exact ⟨⟨h1, h2⟩⟩

/-- Canonical projective-split homology isomorphism for `Coinvariants (ρV ⊗ (ρP ⊗ permSign))`. -/
noncomputable def coinvariantsPermSignHomologyEquiv (hn0 : ((m + 1 : ℕ) : R) = 0)
    {V : Type*} [AddCommGroup V] [Module R V]
    (ρV : Representation R (Equiv.Perm (Fin (m + 1))) V) :
    (↥(LinearMap.ker (Coinvariants.map _ _ (((permSignEps R (m + 1)).lTensor ρP).lTensor ρV))) ⧸
      (LinearMap.range (Coinvariants.map _ _
        (((permSignEta R (m + 1)).lTensor ρP).lTensor ρV))).submoduleOf
        (LinearMap.ker (Coinvariants.map _ _
          (((permSignEps R (m + 1)).lTensor ρP).lTensor ρV)))) ≃ₗ[R]
      Coinvariants (ρV.tprod (ρP.tprod (permSignHomologyRep R (m + 1)))) :=
  let hP := (Retract.refl ρP).tensor (Retract.ofEquiv (permSignHomologyEquiv R (m + 1)))
  let hP' := (Retract.refl ρP).tensor (Retract.ofEquiv (permSignHomologyEquiv R (m + 1)).symm)
  (coinvariantsTprodHomologyEquiv (permSignEps_comp_permSignEta R hn0)
    (Classical.choice (permSign_splitExact ρP hn0)).1
    (Classical.choice (permSign_splitExact ρP hn0)).2 ρV).trans
    (LinearEquiv.ofLinearMap (hP.coinvariantsSectionOf ρV) (hP.coinvariantsRetractionOf ρV)
      (hP'.coinvariantsRetractionOf_comp_sectionOf ρV)
      (hP.coinvariantsRetractionOf_comp_sectionOf ρV) : _ ≃ₗ[R] _)

theorem coinvariantsPermSignHomologyEquiv_natural (hn0 : ((m + 1 : ℕ) : R) = 0)
    {V V' : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] {ρV : Representation R (Equiv.Perm (Fin (m + 1))) V}
    {ρV' : Representation R (Equiv.Perm (Fin (m + 1))) V'} (T : IntertwiningMap ρV ρV') :
    (coinvariantsPermSignHomologyEquiv ρP hn0 ρV').toLinearMap ∘ₗ
        Submodule.subquotientMapOfKerRange
          (ψ := Coinvariants.map _ _ (T.rTensor (ρP.tprod (signRep R (m + 1)))))
          (φ := Coinvariants.map _ _ (T.rTensor (ρP.tprod (signRep R (m + 1)))))
          (Coinvariants.map _ _ (T.rTensor (ρP.tprod (permSignRep R (m + 1)))))
          (Coinvariants.hom_ext <| TensorProduct.ext' fun _ _ => by simp)
          (Coinvariants.hom_ext <| TensorProduct.ext' fun _ _ => by simp) =
      Coinvariants.map _ _ (T.rTensor (ρP.tprod (permSignHomologyRep R (m + 1)))) ∘ₗ
        (coinvariantsPermSignHomologyEquiv ρP hn0 ρV).toLinearMap := by
  have h1 := coinvariantsTprodHomologyEquiv_natural (permSignEps_comp_permSignEta R hn0)
    (Classical.choice (permSign_splitExact ρP hn0)).1
    (Classical.choice (permSign_splitExact ρP hn0)).2 T
  have h2 := ((Retract.refl ρP).tensor
    (Retract.ofEquiv (permSignHomologyEquiv R (m + 1)))).coinvariantsSectionOf_natural T
  simp only [coinvariantsPermSignHomologyEquiv, ← LinearEquiv.comp_coe]
  rw [LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc]
  exact (congrArg (· ∘ₗ _) h2).trans (LinearMap.comp_assoc _ _ _)

end PermSignHomology

end Representation

namespace exteriorPower

section PermSignEquiv

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

private theorem ιMulti_perm_succAbove (m : ℕ) (x : Fin (m + 1) → M) (σ : Equiv.Perm (Fin (m + 1)))
    (k : Fin (m + 1)) :
    exteriorPower.ιMulti R m (x ∘ σ.symm ∘ (σ k).succAbove) =
      (((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ (m - (σ k).1) * (-1 : R) ^ (m - k.1)) •
        exteriorPower.ιMulti R m (x ∘ k.succAbove) := by
  let π : Equiv.Perm (Fin (m + 1)) := (insertLastPerm k)⁻¹ * σ⁻¹ * insertLastPerm (σ k)
  obtain ⟨τ, hτ⟩ := exists_embedLastPerm_of_fix_last π (by
    simp [π, Equiv.Perm.inv_def, (insertLastPerm k).symm_apply_eq])
  have hcomp : x ∘ σ.symm ∘ (σ k).succAbove = (x ∘ k.succAbove) ∘ τ := funext fun j => by
    have h := congrArg (insertLastPerm k) (Equiv.congr_fun hτ j.castSucc)
    simp only [embedLastPerm_castSucc, π, Equiv.Perm.coe_mul, Function.comp_apply,
      insertLastPerm_castSucc, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    exact congrArg x h.symm
  rw [hcomp, (exteriorPower.ιMulti R m).map_perm (x ∘ k.succAbove) τ, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R, ← sign_embedLastPerm, hτ]
  refine congrArg (· • _) ?_
  simp only [π, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul,
    coe_sign_insertLastPerm R]
  ring

/-- Alternating slot-extraction map `(⨂^(m+1) M) ⊗ (Fin (m+1) → R) →ₗ[R] (⋀^m M) ⊗ M`. -/
noncomputable def permSignToExtTensor (m : ℕ) :
    (⨂[R] _ : Fin (m + 1), M) ⊗[R] (Fin (m + 1) → R) →ₗ[R] ↥(⋀[R]^m M) ⊗[R] M :=
  ∑ i : Fin (m + 1), (-1 : R) ^ (m - i.1) •
    (TensorProduct.map (exteriorPower.fromTensorPower R M m) LinearMap.id ∘ₗ
      (PiTensorProduct.extractSlot R M i).toLinearMap ∘ₗ
      (TensorProduct.rid R _).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (LinearMap.proj i))

@[simp] theorem permSignToExtTensor_tprod (m : ℕ) (x : Fin (m + 1) → M) (f : Fin (m + 1) → R) :
    permSignToExtTensor R M m (PiTensorProduct.tprod R x ⊗ₜ[R] f) =
      ∑ i : Fin (m + 1), ((-1 : R) ^ (m - i.1) * f i) •
        (exteriorPower.ιMulti R m (x ∘ i.succAbove) ⊗ₜ[R] x i) := by
  simp only [permSignToExtTensor, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, map_smul, PiTensorProduct.extractSlot_tprod,
    exteriorPower.fromTensorPower_tprod, smul_smul]

private theorem permSignToExtTensor_inv (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    permSignToExtTensor R M m ∘ₗ
        ((PiTensorProduct.reindexRepresentation R M (Fin (m + 1))).tprod
          (Representation.permSignRep R (m + 1))) σ =
      permSignToExtTensor R M m :=
  TensorProduct.ext' fun t f => PiTensorProduct.induction_on t (fun r x => by
    simp only [LinearMap.comp_apply, ← TensorProduct.smul_tmul', map_smul]
    refine congrArg (r • ·) ?_
    rw [Representation.tprod_apply, TensorProduct.map_tmul,
      PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_coe,
      PiTensorProduct.reindex_tprod]
    simp only [permSignToExtTensor_tprod, Representation.permSignRep,
      Representation.charTwist_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      TauCeti.coe_signLinearCharacter_apply]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfk : Representation.permRep R (Fin (m + 1)) σ f (σ k) = f k := by
      change f (σ⁻¹ (σ k)) = f k
      simp
    rw [hfk, Equiv.symm_apply_apply,
      show ((fun i => x (σ.symm i)) ∘ (σ k).succAbove) = x ∘ σ.symm ∘ (σ k).succAbove from rfl,
      ιMulti_perm_succAbove R M m x σ k, TensorProduct.smul_tmul', smul_smul]
    refine congrArg (fun c : R => c • (exteriorPower.ιMulti R m (x ∘ k.succAbove) ⊗ₜ[R] x k)) ?_
    have h1 : (-1 : R) ^ (m - (σ k).1) * (-1 : R) ^ (m - (σ k).1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h2 : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    linear_combination f k * (-1 : R) ^ (m - k.1) *
      (((Equiv.Perm.sign σ : ℤ) : R) ^ 2 * h1 + h2))
    fun _ _ ha hb => by
      simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at ha hb ⊢
      exact congrArg₂ (· + ·) ha hb

private theorem coinvariantsPermSign_mk_act (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (x : Fin (m + 1) → M) (i : Fin (m + 1)) :
    Representation.Coinvariants.mk
        ((PiTensorProduct.reindexRepresentation R M (Fin (m + 1))).tprod
          (Representation.permSignRep R (m + 1)))
        (PiTensorProduct.tprod R x ⊗ₜ[R] Pi.single i 1) =
      ((Equiv.Perm.sign σ : ℤ) : R) • Representation.Coinvariants.mk _
        (PiTensorProduct.tprod R (x ∘ σ.symm) ⊗ₜ[R] Pi.single (σ i) 1) := by
  let ρ := (PiTensorProduct.reindexRepresentation R M (Fin (m + 1))).tprod
    (Representation.permSignRep R (m + 1))
  have hmk : Representation.Coinvariants.mk ρ (ρ σ (PiTensorProduct.tprod R x ⊗ₜ[R]
      Pi.single i 1)) = Representation.Coinvariants.mk ρ
      (PiTensorProduct.tprod R x ⊗ₜ[R] Pi.single i 1) := by simp
  rw [← hmk]
  simp only [ρ, Representation.tprod_apply, TensorProduct.map_tmul,
    PiTensorProduct.reindexRepresentation_apply, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
    Representation.permSignRep, Representation.charTwist_apply, LinearMap.smul_apply,
    Representation.permRep_single, TauCeti.coe_signLinearCharacter_apply, TensorProduct.tmul_smul]
  exact map_smul (Representation.Coinvariants.mk _) _ _

/-- Under `IsUnit (2 : R)`, `Coinvariants (M^{⊗(m+1)} ⊗ permSignRep) ≃ₗ[R] (⋀^m M) ⊗ M`. -/
noncomputable def coinvariantsPermSignEquiv (m : ℕ) (h2 : IsUnit (2 : R)) :
    Representation.Coinvariants
        ((PiTensorProduct.reindexRepresentation R M (Fin (m + 1))).tprod
          (Representation.permSignRep R (m + 1))) ≃ₗ[R]
      ↥(⋀[R]^m M) ⊗[R] M := by
  let ρM := PiTensorProduct.reindexRepresentation R M (Fin (m + 1))
  let ρU := Representation.permSignRep R (m + 1)
  let fwd := Representation.Coinvariants.lift (ρM.tprod ρU)
    (permSignToExtTensor R M m) (permSignToExtTensor_inv R M m)
  let insLin : (⨂[R] _ : Fin m, M) ⊗[R] M →ₗ[R] Representation.Coinvariants (ρM.tprod ρU) :=
    Representation.Coinvariants.mk (ρM.tprod ρU) ∘ₗ
      (TensorProduct.mk R (⨂[R] _ : Fin (m + 1), M) (Fin (m + 1) → R)).flip
        (Pi.single (Fin.last m) 1) ∘ₗ
      (PiTensorProduct.extractSlot R M (Fin.last m)).symm.toLinearMap
  let ρs := (PiTensorProduct.reindexRepresentation R M (Fin m)).charTwist
    (TauCeti.signLinearCharacter R (Fin m))
  have hins_inv : ∀ τ : Equiv.Perm (Fin m), TensorProduct.curry insLin ∘ₗ ρs τ =
      TensorProduct.curry insLin := fun τ =>
    PiTensorProduct.ext <| MultilinearMap.ext fun y => LinearMap.ext fun w => by
      have hsnoc : Fin.snoc y w ∘ (embedLastPerm τ).symm = Fin.snoc (y ∘ τ.symm) w := funext <|
        Fin.lastCases
          (by rw [Function.comp_apply,
            (embedLastPerm τ).symm_apply_eq.mpr (embedLastPerm_last τ).symm,
            Fin.snoc_last, Fin.snoc_last])
          fun j => by
            rw [Function.comp_apply, (embedLastPerm τ).symm_apply_eq.mpr
                (by rw [embedLastPerm_castSucc, Equiv.apply_symm_apply]),
              Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply]
      simpa [insLin, ρs, hsnoc, sign_embedLastPerm, TauCeti.coe_signLinearCharacter_apply,
        Function.comp_def] using
        (coinvariantsPermSign_mk_act R M m (embedLastPerm τ) (Fin.snoc y w) (Fin.last m)).symm
  let inv : ↥(⋀[R]^m M) ⊗[R] M →ₗ[R] Representation.Coinvariants (ρM.tprod ρU) :=
    TensorProduct.lift (Representation.Coinvariants.lift ρs (TensorProduct.curry insLin) hins_inv)
      ∘ₗ TensorProduct.map (coinvariantsSignEquiv R M m h2).symm.toLinearMap LinearMap.id
  have hinv_ι : ∀ (y : Fin m → M) (w : M), inv (exteriorPower.ιMulti R m y ⊗ₜ[R] w) =
      Representation.Coinvariants.mk (ρM.tprod ρU)
        (PiTensorProduct.tprod R (Fin.snoc y w) ⊗ₜ[R] Pi.single (Fin.last m) 1) := fun y w => by
    have hsymm : (coinvariantsSignEquiv R M m h2).symm (exteriorPower.ιMulti R m y) =
        Representation.Coinvariants.mk ρs (PiTensorProduct.tprod R y) := by
      rw [← exteriorPower.fromTensorPower_tprod, ← coinvariantsSignEquiv_mk R M m h2,
        LinearEquiv.symm_apply_apply]
    simp [inv, hsymm, insLin]
  refine LinearEquiv.ofLinearMap fwd inv (TensorProduct.ext' fun a w => ?_)
    (Representation.Coinvariants.tprod_piTensor_hom_ext fun x f => ?_)
  · obtain ⟨t, rfl⟩ := exteriorPower.fromTensorPower_surjective m a
    refine PiTensorProduct.induction_on t (fun r y => ?_) fun _ _ ha hb => by
      simp only [map_add, TensorProduct.add_tmul] at ha hb ⊢
      exact congrArg₂ (· + ·) ha hb
    simp only [map_smul, ← TensorProduct.smul_tmul', exteriorPower.fromTensorPower_tprod,
      LinearMap.comp_apply, LinearMap.id_apply]
    refine congrArg (r • ·) ?_
    rw [hinv_ι]
    simp only [fwd, Representation.Coinvariants.lift_mk, permSignToExtTensor_tprod]
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, Pi.single_eq_same, mul_one, one_smul,
        Fin.snoc_last]
      exact congrArg (· ⊗ₜ[R] w) (congrArg (exteriorPower.ιMulti R m)
        (funext fun _ => by simp [Fin.succAbove_last]))
    · exact fun _ _ hi => by simp [Pi.single_eq_of_ne hi]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [show f = ∑ i : Fin (m + 1), f i • Pi.single i (1 : R) by
      ext j
      simp [Finset.sum_apply, Pi.single_apply], TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul]
    refine congrArg (f i • ·) ?_
    change inv (fwd (Representation.Coinvariants.mk (ρM.tprod ρU)
      (PiTensorProduct.tprod R x ⊗ₜ[R] Pi.single i 1))) = _
    simp only [fwd, Representation.Coinvariants.lift_mk, permSignToExtTensor_tprod]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one, map_smul, hinv_ι]
      have hx_eq : Fin.snoc (x ∘ i.succAbove) (x i) ∘ (insertLastPerm i).symm = x := funext <|
        i.succAboveCases
          (by rw [Function.comp_apply,
            (insertLastPerm i).symm_apply_eq.mpr (insertLastPerm_last i).symm, Fin.snoc_last])
          fun j => by
            rw [Function.comp_apply,
              (insertLastPerm i).symm_apply_eq.mpr (insertLastPerm_castSucc i j).symm,
              Fin.snoc_castSucc, Function.comp_apply]
      rw [coinvariantsPermSign_mk_act R M m (insertLastPerm i), hx_eq, insertLastPerm_last,
        coe_sign_insertLastPerm R, smul_smul, ← mul_pow]
      simp
    · exact fun _ _ hji => by simp [Pi.single_eq_of_ne hji]
    · exact fun h => absurd (Finset.mem_univ _) h

@[simp] theorem coinvariantsPermSignEquiv_mk (m : ℕ) (h2 : IsUnit (2 : R))
    (z : (⨂[R] _ : Fin (m + 1), M) ⊗[R] (Fin (m + 1) → R)) :
    coinvariantsPermSignEquiv R M m h2 (Representation.Coinvariants.mk _ z) =
      permSignToExtTensor R M m z :=
  rfl

/-- `coinvariantsPermSignEquiv` intertwines `permSignEta` with `ExteriorAlgebra.codiff`. -/
theorem coinvariantsPermSignEquiv_eta (m : ℕ) (h2 : IsUnit (2 : R)) :
    (coinvariantsPermSignEquiv R M m h2).toLinearMap ∘ₗ
        Representation.Coinvariants.map _ _
          ((Representation.permSignEta R (m + 1)).lTensor _) =
      ExteriorAlgebra.codiff R M (m + 1) ∘ₗ
        (coinvariantsSignEquiv R M (m + 1) h2).toLinearMap ∘ₗ
        (Representation.Coinvariants.tprodCharTwistEquiv _ _).toLinearMap :=
  Representation.Coinvariants.tprod_piTensor_hom_ext fun x c => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Representation.Coinvariants.map_mk, Representation.IntertwiningMap.lTensor_apply,
      coinvariantsPermSignEquiv_mk, permSignToExtTensor_tprod,
      Representation.Coinvariants.tprodCharTwistEquiv_mk, coinvariantsSignEquiv_mk, map_smul,
      exteriorPower.fromTensorPower_tprod, ExteriorAlgebra.codiff_ιMulti, Finset.smul_sum,
      smul_smul]
    exact Finset.sum_congr rfl fun _ _ => congrArg (fun r : R => r • _) (mul_comm _ c)

/-- `coinvariantsPermSignEquiv` intertwines `permSignEps` with `ExteriorAlgebra.wedgeRight`. -/
theorem coinvariantsPermSignEquiv_eps (m : ℕ) (h2 : IsUnit (2 : R)) :
    (coinvariantsSignEquiv R M (m + 1) h2).toLinearMap ∘ₗ
        (Representation.Coinvariants.tprodCharTwistEquiv _ _).toLinearMap ∘ₗ
        Representation.Coinvariants.map _ _
          ((Representation.permSignEps R (m + 1)).lTensor _) =
      ExteriorAlgebra.wedgeRight R M (m + 1) ∘ₗ
        (coinvariantsPermSignEquiv R M m h2).toLinearMap :=
  Representation.Coinvariants.tprod_piTensor_hom_ext fun x f => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Representation.Coinvariants.map_mk, Representation.IntertwiningMap.lTensor_apply,
      Representation.Coinvariants.tprodCharTwistEquiv_mk, coinvariantsSignEquiv_mk, map_smul,
      exteriorPower.fromTensorPower_tprod, coinvariantsPermSignEquiv_mk,
      permSignToExtTensor_tprod, map_sum]
    change (∑ i : Fin (m + 1), f i) • exteriorPower.ιMulti R (m + 1) x = _
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsnoc : Fin.snoc (x ∘ i.succAbove) (x i) = x ∘ insertLastPerm i :=
      funext <| Fin.lastCases (by simp) fun _ => by simp
    rw [ExteriorAlgebra.wedgeRight_ιMulti, hsnoc,
      (exteriorPower.ιMulti R (m + 1)).map_perm x (insertLastPerm i),
      Units.smul_def, ← Int.cast_smul_eq_zsmul R, coe_sign_insertLastPerm R, smul_smul]
    have hsq : (-1 : R) ^ (m - i.1) * (-1 : R) ^ (m - i.1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    exact congrArg (fun r : R => r • _) (by linear_combination -f i * hsq)

end PermSignEquiv

end exteriorPower

/-- Induced homology equivalence between two 3-term complexes connected by linear equivalences. -/
noncomputable def Submodule.subquotientEquivOfIntertwine {R A B C A' B' C' : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
    {δ : A →ₗ[R] B} {μ : B →ₗ[R] C} {δ' : A' →ₗ[R] B'} {μ' : B' →ₗ[R] C'}
    (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C')
    (hδ : eB.toLinearMap ∘ₗ δ = δ' ∘ₗ eA.toLinearMap)
    (hμ : eC.toLinearMap ∘ₗ μ = μ' ∘ₗ eB.toLinearMap) :
    (↥(LinearMap.ker μ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker μ)) ≃ₗ[R]
      (↥(LinearMap.ker μ') ⧸ (LinearMap.range δ').submoduleOf (LinearMap.ker μ')) :=
  Submodule.subquotientEquiv eB
    (fun x hx => LinearMap.mem_ker.mpr <| by
      simpa [LinearMap.mem_ker.mp hx] using (LinearMap.congr_fun hμ x).symm)
    (fun x ⟨_, a, ha⟩ => ⟨eA a, by simpa [ha] using (LinearMap.congr_fun hδ a).symm⟩)
    (fun y hy => LinearMap.mem_ker.mpr <| eC.injective <| by
      rw [map_zero, ← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply, hμ, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, eB.apply_symm_apply,
        LinearMap.mem_ker.mp hy])
    (fun y ⟨_, a, ha⟩ => ⟨eA.symm a, eB.injective <| by
      rw [LinearEquiv.coe_toLinearMap, eB.apply_symm_apply, ← LinearEquiv.coe_toLinearMap,
        ← LinearMap.comp_apply, hδ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        eA.apply_symm_apply, ha]⟩)

section PermSignNatural

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Naturality of `coinvariantsPermSignEquiv` in an arbitrary linear map `f : M →ₗ[R] N`. -/
theorem exteriorPower.coinvariantsPermSignEquiv_natural (m : ℕ) (h2 : IsUnit (2 : R))
    (f : M →ₗ[R] N) :
    (exteriorPower.coinvariantsPermSignEquiv R N m h2).toLinearMap ∘ₗ
        Representation.Coinvariants.map _ _
          ((PiTensorProduct.mapIntertwining f).rTensor (Representation.permSignRep R (m + 1))) =
      TensorProduct.map (exteriorPower.map m f) f ∘ₗ
        (exteriorPower.coinvariantsPermSignEquiv R M m h2).toLinearMap :=
  Representation.Coinvariants.tprod_piTensor_hom_ext fun x g => by
    simp [exteriorPower.coinvariantsPermSignEquiv_mk, PiTensorProduct.mapIntertwining,
      exteriorPower.map_apply_ιMulti, map_sum, map_smul]
    rfl

/-- Ring-level coinvariant homology model of `ExteriorAlgebra.exteriorF R M (m + 1)` under
`IsUnit (2 : R)`, identifying `codiff ↔ permSignEta` and `wedgeRight ↔ permSignEps`. -/
noncomputable def ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (m : ℕ) (h2 : IsUnit (2 : R)) :
    let ρM := PiTensorProduct.reindexRepresentation R M (Fin (m + 1))
    let η := Representation.Coinvariants.map _ _ ((Representation.permSignEta R (m + 1)).lTensor ρM)
    let ε := Representation.Coinvariants.map _ _ ((Representation.permSignEps R (m + 1)).lTensor ρM)
    ExteriorAlgebra.exteriorF R M (m + 1) ≃ₗ[R]
      ↥(LinearMap.ker ε) ⧸ (LinearMap.range η).submoduleOf (LinearMap.ker ε) := by
  let ρM := PiTensorProduct.reindexRepresentation R M (Fin (m + 1))
  let eA := (Representation.Coinvariants.tprodCharTwistEquiv ρM
    (TauCeti.signLinearCharacter R (Fin (m + 1)))).trans
    (exteriorPower.coinvariantsSignEquiv R M (m + 1) h2)
  let eB := exteriorPower.coinvariantsPermSignEquiv R M m h2
  exact (Submodule.subquotientEquivOfIntertwine eA eB eA
    (by
      rw [← LinearEquiv.comp_coe, ← LinearMap.comp_assoc]
      exact exteriorPower.coinvariantsPermSignEquiv_eta R M m h2)
    (by
      rw [← LinearEquiv.comp_coe, LinearMap.comp_assoc]
      exact exteriorPower.coinvariantsPermSignEquiv_eps R M m h2)).symm

theorem ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology_natural (m : ℕ) (h2 : IsUnit (2 : R))
    (f : M →ₗ[R] N) :
    let fB := Representation.Coinvariants.map _ _
      ((PiTensorProduct.mapIntertwining f).rTensor (Representation.permSignRep R (m + 1)))
    let fA := Representation.Coinvariants.map _ _
      ((PiTensorProduct.mapIntertwining f).rTensor (Representation.signRep R (m + 1)))
    (ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R N m h2).toLinearMap ∘ₗ
        ExteriorAlgebra.exteriorFMap R f (m + 1) =
      Submodule.subquotientMapOfKerRange (ψ := fA) (φ := fA) fB
        (Representation.Coinvariants.hom_ext <| TensorProduct.ext' fun _ _ => by simp [fA, fB])
        (Representation.Coinvariants.hom_ext <| TensorProduct.ext' fun _ _ => by simp [fA, fB]) ∘ₗ
        (ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R M m h2).toLinearMap := by
  refine LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun x =>
    congrArg Submodule.Quotient.mk <| Subtype.ext <| by
      have h := LinearMap.congr_fun (exteriorPower.coinvariantsPermSignEquiv_natural m h2 f)
        ((exteriorPower.coinvariantsPermSignEquiv R M m h2).symm x.1)
      apply (exteriorPower.coinvariantsPermSignEquiv R N m h2).injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        at h
      change (exteriorPower.coinvariantsPermSignEquiv R N m h2)
          ((exteriorPower.coinvariantsPermSignEquiv R N m h2).symm
            (TensorProduct.map (exteriorPower.map m f) f x.1)) = _
      rw [LinearEquiv.apply_symm_apply]
      exact h.symm

end PermSignNatural
