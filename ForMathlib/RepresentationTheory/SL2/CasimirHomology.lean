/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.RepresentationTheory.SL2.PowerBidegree
import ForMathlib.RepresentationTheory.Symmetric.ExteriorCoinvariants

/-!
# Ring-Level Casimir Homology on `exteriorF`

1. `DistSl2.exteriorPower.coinvariantsPermSignEquiv_isHom`: `Dist(SL₂)`-equivariance of
   `exteriorPower.coinvariantsPermSignEquiv` over any `[CommRing R]` with `IsUnit (2 : R)`.
2. `DistSl2.exteriorF_equiv_coinvariantsHomology_casimir`: Casimir intertwining of
   `ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology`.
3. `DistSl2.exteriorF_casimirBlock_equiv_coinvariants` (+ `_natural`): prime- and
   characteristic-free ring-level Casimir–Specht coinvariant block identification of
   `exteriorF R (Trivial V ⊗ L(1)) n` for arbitrary `S : Nat.Partition.TwoRowDefectZero R n`
   with `S.ComplSep c₀`, `1 ≤ n`, `(n : R) = 0`, and `IsUnit (2 : R)`, natural in arbitrary
   `g : V →ₗ[R] V'`.
-/

open LinearMap Module Module.End
open Representation (Coinvariants IntertwiningMap signRep permSignRep permSignEta permSignEps)
open scoped DirectSum TensorProduct

namespace DistSl2

/-! ### Section 1: `Dist(SL₂)`-Equivariance of `coinvariantsPermSignEquiv` & Homology Casimir -/

section PermSignHom

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]

/-- `exteriorPower.coinvariantsPermSignEquiv` is a `Dist(SL₂)`-homomorphism over any
`[CommRing R]` with `IsUnit (2 : R)`. -/
theorem exteriorPower.coinvariantsPermSignEquiv_isHom (m : ℕ) (h2 : IsUnit (2 : R)) :
    IsHom R (_root_.exteriorPower.coinvariantsPermSignEquiv R M m h2).toLinearMap := by
  let ρM := PiTensorProduct.reindexRepresentation R M (Fin (m + 1))
  let _ := rTensorDistSl2Module (R := R) (⨂[R] _ : Fin (m + 1), M) (Fin (m + 1) → R)
  refine IsHom.of_surjective_comp (q := Coinvariants.mk (ρM.tprod (permSignRep R (m + 1))))
    (q' := LinearMap.id) (Coinvariants.mk_surjective _)
    (coinvariantsTprod_mk_isHom ρM (fun σ => PiTensorProduct.reindex_isHom σ)
      (permSignRep R (m + 1))) IsHom.id ?_ (TensorProduct.ext' fun _ _ => rfl)
  refine rTensorDistSl2Module_isHom_of_tmul fun f => ?_
  have heq : _root_.exteriorPower.permSignToExtTensor R M m ∘ₗ
      (TensorProduct.mk R (⨂[R] _ : Fin (m + 1), M) (Fin (m + 1) → R)).flip f =
      ∑ i : Fin (m + 1), ((-1 : R) ^ (m - i.1) * f i) •
        (TensorProduct.map (_root_.exteriorPower.fromTensorPower R M m) LinearMap.id ∘ₗ
          (PiTensorProduct.extractSlot R M i).toLinearMap) :=
    PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp [LinearMap.sum_apply, _root_.exteriorPower.permSignToExtTensor_tprod]
  rw [heq]
  exact exteriorPower.sum_extractSlot_isHom m fun i => (-1 : R) ^ (m - i.1) * f i

/-- `exteriorF_equiv_coinvariantsHomology` intertwines `casimir R` on `exteriorF` with the
induced Casimir endomorphism on the coinvariant homology complex for any `DistSl2Module R M`. -/
theorem exteriorF_equiv_coinvariantsHomology_casimir (m : ℕ) (h2 : IsUnit (2 : R))
    {hη : IsHom R (Coinvariants.map _ _ ((Representation.permSignEta R (m + 1)).lTensor
      (PiTensorProduct.reindexRepresentation R M (Fin (m + 1)))))}
    {hε : IsHom R (Coinvariants.map _ _ ((Representation.permSignEps R (m + 1)).lTensor
      (PiTensorProduct.reindexRepresentation R M (Fin (m + 1)))))} :
    (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R M m h2).toLinearMap ∘ₗ
        casimir R =
      _root_.Submodule.subquotientMapOfKerRange
        (casimir R (M := Coinvariants ((PiTensorProduct.reindexRepresentation R M
          (Fin (m + 1))).tprod (Representation.permSignRep R (m + 1)))))
        hε.map_casimir hη.map_casimir.symm ∘ₗ
      (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R M m h2).toLinearMap := by
  have hinv : casimir R ∘ₗ
        (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R M m h2).symm.toLinearMap =
      (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R M m h2).symm.toLinearMap ∘ₗ
        _root_.Submodule.subquotientMapOfKerRange
          (casimir R (M := Coinvariants ((PiTensorProduct.reindexRepresentation R M
            (Fin (m + 1))).tprod (Representation.permSignRep R (m + 1)))))
          hε.map_casimir hη.map_casimir.symm := by
    refine LinearMap.ext fun z => _root_.Submodule.Quotient.induction_on _ z fun y => ?_
    let K := Submodule.ker (exteriorPower.wedgeRight_isHom (R := R) (M := M) (m + 1))
    let Q := (Submodule.range (exteriorPower.codiff_isHom (R := R) (M := M) (m + 1))).submoduleOf K
    let xK : K := ⟨_root_.exteriorPower.coinvariantsPermSignEquiv R M m h2 y.1, by
      have hy := LinearMap.mem_ker.mp y.2
      have heps := LinearMap.congr_fun (_root_.exteriorPower.coinvariantsPermSignEquiv_eps R M m h2)
        y.1
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at heps
      change _ = 0
      rw [← heps, hy, map_zero, map_zero]⟩
    have hq_mk := LinearMap.congr_fun (Submodule.mkQ_isHom Q).map_casimir xK
    have hK_sub := LinearMap.congr_fun (Submodule.subtype_isHom K).map_casimir xK
    have hperm := LinearMap.congr_fun
      (exteriorPower.coinvariantsPermSignEquiv_isHom (R := R) (M := M) m h2).map_casimir y.1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hq_mk hK_sub hperm
    change casimir R (Q.toSubmodule.mkQ xK) = Q.toSubmodule.mkQ _
    rw [← hq_mk]
    refine congrArg Q.toSubmodule.mkQ (Subtype.ext ?_)
    change K.toSubmodule.subtype (casimir R (M := ↥K) xK) =
      _root_.exteriorPower.coinvariantsPermSignEquiv R M m h2 (casimir R y.1)
    rw [hK_sub]
    exact hperm.symm
  refine LinearMap.ext fun z => ?_
  have hz := LinearMap.congr_fun hinv
    (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R M m h2 z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hz
  exact (congrArg (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R M m h2) hz).trans
    (LinearEquiv.apply_symm_apply _ _)

end PermSignHom

/-! ### Section 2: Ring-Level Casimir–Specht Identification of `exteriorF` -/

section ExteriorFCasimir

variable {R : Type*} [CommRing R]

/-- Casimir block `maxGenEigenspace ((n - 2k + 1)^2)` of `exteriorF R (Trivial V ⊗ L(1)) n`. -/
noncomputable def exteriorFCasimirBlock (V : Type*) [AddCommGroup V] [Module R V] (n k : ℕ) :
    _root_.Submodule R (_root_.ExteriorAlgebra.exteriorF R
      (Trivial V ⊗[R] StandardModule R 1) n) :=
  (casimir R).maxGenEigenspace ((((n : ℤ) - 2 * (k : ℤ) + 1) ^ 2 : ℤ) : R)

/-- Any defect-zero two-row Specht block subrep is projective as a group-algebra module. -/
theorem spechtBlockSubrep_projective_asModule {n : ℕ} (S : Nat.Partition.TwoRowDefectZero R n)
    (k : S.indices) :
    Module.Projective (MonoidAlgebra R (Equiv.Perm (Fin n))) (spechtBlockSubrep R S k).asModule :=
  letI : Module.Free (MonoidAlgebra R (Equiv.Perm (Fin n)))
      (Representation.free R (Equiv.Perm (Fin n)) (Fin n → Fin 2)).asModule :=
    Representation.free_asModule_free R _ _
  (spechtBlockFreeRetract S k).projective_asModule

variable {V : Type*} [AddCommGroup V] [Module R V]

section RightNatural

variable {n : ℕ} {U : Type*} [AddCommGroup U] [Module R U] {U' : Type*} [AddCommGroup U']
  [Module R U'] {ρU : Representation R (Equiv.Perm (Fin n)) U}
  {ρU' : Representation R (Equiv.Perm (Fin n)) U'}

/-- Induced map on `coinvariantsCasimirBlock` from any `S_n`-intertwining map `φ : ρU → ρU'`. -/
noncomputable def coinvariantsCasimirBlockMap
    (φ : Representation.IntertwiningMap ρU ρU') (k : ℕ) :
    ↥(coinvariantsCasimirBlock (R := R) (V := V) ρU k) →ₗ[R]
      ↥(coinvariantsCasimirBlock (R := R) (V := V) ρU' k) :=
  (Coinvariants.map _ _ (φ.lTensor
    (PiTensorProduct.reindexRepresentation R (Trivial V ⊗[R] StandardModule R 1)
      (Fin n)))).restrict (mapsTo_maxGenEigenspace_of_intertwine
    (coinvariantsReindexTprod_lTensor_isHom φ).map_casimir _)

/-- Right-factor naturality of `coinvariantsCasimirBlockEquiv` in `φ : IntertwiningMap ρU ρU'`. -/
theorem coinvariantsCasimirBlockEquiv_natural_right
    (S : Nat.Partition.TwoRowDefectZero R n) {c₀ : R} (hsep : S.ComplSep c₀) (k : S.indices)
    (φ : Representation.IntertwiningMap ρU ρU') :
    (coinvariantsCasimirBlockEquiv (V := V) S hsep ρU' k).toLinearMap ∘ₗ
        coinvariantsCasimirBlockMap (V := V) φ k.1 =
      Coinvariants.map _ _ ((φ.lTensor (spechtBlockSubrep R S k)).lTensor
          (PiTensorProduct.reindexRepresentation R V (Fin n))) ∘ₗ
        (coinvariantsCasimirBlockEquiv (V := V) S hsep ρU k).toLinearMap := by
  have hIdM : trivialMapTensorIntertwining (R := R) (n := n) (LinearMap.id : V →ₗ[R] V) =
      IntertwiningMap.id _ := IntertwiningMap.ext <| PiTensorProduct.ext <| MultilinearMap.ext
    fun _ => by simp [trivialMapTensorIntertwining, Trivial.map]
  have hIdV : PiTensorProduct.mapIntertwining (R := R) (κ := Fin n) (LinearMap.id : V →ₗ[R] V) =
      IntertwiningMap.id _ := IntertwiningMap.ext <| PiTensorProduct.ext <| MultilinearMap.ext
    fun _ => by simp [PiTensorProduct.mapIntertwining]
  exact LinearMap.ext fun x => by
    simpa only [coinvariantsCasimirBlockMap, LinearMap.comp_apply, LinearMap.restrict_apply,
      hIdM, hIdV, ← Coinvariants.map_comp, IntertwiningMap.rTensor_id, Coinvariants.map_id,
      LinearMap.id_comp] using LinearMap.congr_fun
      (coinvariantsCasimirBlockEquiv_natural (V := V) (V' := V) S hsep k LinearMap.id φ) x

end RightNatural

section HomologyStep

variable {m : ℕ} (S : Nat.Partition.TwoRowDefectZero R (m + 1)) {c₀ : R} (hsep : S.ComplSep c₀)
  (h2 : IsUnit (2 : R)) (k : S.indices)

/-- Ring-level Casimir-block homology equivalence for `exteriorF R (Trivial V ⊗ L(1)) (m + 1)`. -/
noncomputable def exteriorF_casimirBlock_equiv_homology :
    ↥(exteriorFCasimirBlock (R := R) V (m + 1) k.1) ≃ₗ[R]
      ↥(LinearMap.ker (coinvariantsCasimirBlockMap (V := V) (permSignEps R (m + 1)) k.1)) ⧸
        (LinearMap.range (coinvariantsCasimirBlockMap (V := V) (permSignEta R (m + 1))
          k.1)).submoduleOf _ :=
  (maxGenEigenspaceEquivOfSurjective
    (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R
      (Trivial V ⊗[R] StandardModule R 1) m h2).surjective
    (exteriorF_equiv_coinvariantsHomology_casimir (R := R)
      (M := Trivial V ⊗[R] StandardModule R 1) m h2
      (hη := coinvariantsReindexTprod_lTensor_isHom (permSignEta R (m + 1)))
      (hε := coinvariantsReindexTprod_lTensor_isHom (permSignEps R (m + 1))))
    (c₁ := ((((m + 1 : ℕ) : ℤ) - 2 * (k.1 : ℤ) + 1) ^ 2 : ℤ))
    (c₂ := ((((m + 1 : ℕ) : ℤ) - 2 * (k.1 : ℤ) + 1) ^ 2 : ℤ) - 1) (by simp)
    ((LinearEquiv.ker (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R
      (Trivial V ⊗[R] StandardModule R 1) m h2)).le.trans bot_le)).trans
  (maxGenEigenspace_homology_equiv (s := Finset.univ)
    (μ := fun o : Option S.indices => o.elim c₀ fun j =>
      ((((m + 1 : ℕ) : ℤ) - 2 * (j.1 : ℤ) + 1) ^ 2 : ℤ))
    (e := (casimir_specht_option_annihilate S c₀ hsep).choose)
    (coinvariantsReindexTprod_lTensor_isHom (permSignEta R (m + 1))).map_casimir.symm
    (coinvariantsReindexTprod_lTensor_isHom (permSignEps R (m + 1))).map_casimir
    (fun _ _ _ _ hne => (casimir_specht_option_annihilate S c₀ hsep).choose_spec.2.1 hne)
    (aeval_casimir_coinvariants_eq_zero (V := V) S hsep (signRep R (m + 1)))
    (aeval_casimir_coinvariants_eq_zero (V := V) S hsep (permSignRep R (m + 1)))
    (Finset.mem_univ (some k)) (c := ((((m + 1 : ℕ) : ℤ) - 2 * (k.1 : ℤ) + 1) ^ 2 : ℤ)) rfl)

theorem exteriorF_casimirBlock_equiv_homology_symm_mk
    (u : ↥(coinvariantsCasimirBlock (R := R) (V := V) (permSignRep R (m + 1)) k.1))
    (hu : u ∈ LinearMap.ker (coinvariantsCasimirBlockMap (V := V) (permSignEps R (m + 1)) k.1)) :
    _root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R
      (Trivial V ⊗[R] StandardModule R 1) m h2
      ((exteriorF_casimirBlock_equiv_homology (V := V) S hsep h2 k).symm
        (_root_.Submodule.Quotient.mk (p := (LinearMap.range (coinvariantsCasimirBlockMap (V := V)
          (permSignEta R (m + 1)) k.1)).submoduleOf _) ⟨u, hu⟩)).1 =
      _root_.Submodule.Quotient.mk ⟨u.1, LinearMap.mem_ker.mpr
        (congrArg Subtype.val (LinearMap.mem_ker.mp hu))⟩ := by
  unfold exteriorF_casimirBlock_equiv_homology
  refine (congrArg (fun z : ↥(exteriorFCasimirBlock (R := R) V (m + 1) k.1) =>
    _root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R
      (Trivial V ⊗[R] StandardModule R 1) m h2 z.1) (LinearEquiv.symm_trans_apply _)).trans ?_
  refine (fun {N : _root_.Submodule R _}
      (e₁ : ↥(exteriorFCasimirBlock (R := R) V (m + 1) k.1) ≃ₗ[R] ↥N)
      (he₁ : ∀ x, (e₁ x).1 = _root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R
        (Trivial V ⊗[R] StandardModule R 1) m h2 x.1) (w : ↥N) =>
      (he₁ _).symm.trans (congrArg Subtype.val (LinearEquiv.apply_symm_apply e₁ w))) _
    (fun _ => ?_) _
  rfl

end HomologyStep

section CoinvariantBlock

variable {n : ℕ} (S : Nat.Partition.TwoRowDefectZero R n) {c₀ : R} (hsep : S.ComplSep c₀)
  (hn : 1 ≤ n) (hn0 : (n : R) = 0) (h2 : IsUnit (2 : R)) (k : S.indices)

/-- Ring-level Casimir–Specht coinvariant block identification of `exteriorF R (Trivial V ⊗ L(1)) n`
for arbitrary `S : Nat.Partition.TwoRowDefectZero R n` with `S.ComplSep c₀`, `1 ≤ n`,
`(n : R) = 0`, and `IsUnit (2 : R)`. -/
noncomputable def exteriorF_casimirBlock_equiv_coinvariants :
    ↥(exteriorFCasimirBlock (R := R) V n k.1) ≃ₗ[R]
      Coinvariants ((PiTensorProduct.reindexRepresentation R V (Fin n)).tprod
        ((spechtBlockSubrep R S k).tprod (Representation.permSignHomologyRep R n))) :=
  match n, S, hsep, hn, hn0, k with
  | 0, _, _, hn, _, _ => absurd hn (by omega)
  | m + 1, S, hsep, _, hn0, k =>
    letI := spechtBlockSubrep_projective_asModule S k
    ((exteriorF_casimirBlock_equiv_homology S hsep h2 k).trans
      (_root_.Submodule.subquotientEquivOfIntertwine
        (coinvariantsCasimirBlockEquiv (V := V) S hsep (signRep R (m + 1)) k)
        (coinvariantsCasimirBlockEquiv (V := V) S hsep (permSignRep R (m + 1)) k)
        (coinvariantsCasimirBlockEquiv (V := V) S hsep (signRep R (m + 1)) k)
        (coinvariantsCasimirBlockEquiv_natural_right S hsep k (permSignEta R (m + 1)))
        (coinvariantsCasimirBlockEquiv_natural_right S hsep k (permSignEps R (m + 1))))).trans
      (Representation.coinvariantsPermSignHomologyEquiv (spechtBlockSubrep R S k) hn0
        (PiTensorProduct.reindexRepresentation R V (Fin (m + 1))))

/-- Naturality of `exteriorF_casimirBlock_equiv_coinvariants` in an arbitrary `g : V →ₗ[R] V'`. -/
theorem exteriorF_casimirBlock_equiv_coinvariants_natural {V' : Type*}
    [AddCommGroup V'] [Module R V'] (g : V →ₗ[R] V') :
    (exteriorF_casimirBlock_equiv_coinvariants (V := V') S hsep hn hn0 h2 k).toLinearMap ∘ₗ
        (_root_.ExteriorAlgebra.exteriorFMap R
          ((Trivial.map R g).rTensor (StandardModule R 1)) n).restrict
          (p := exteriorFCasimirBlock (R := R) V n k.1)
          (q := exteriorFCasimirBlock (R := R) V' n k.1)
          (mapsTo_maxGenEigenspace_of_intertwine (ExteriorAlgebra.exteriorFMap_isHom n
            (TensorProduct.map_isHom (Trivial.map_isHom g)
              (IsHom.id (M := StandardModule R 1)))).map_casimir _) =
      Coinvariants.map _ _ ((PiTensorProduct.mapIntertwining g).rTensor
        ((spechtBlockSubrep R S k).tprod (Representation.permSignHomologyRep R n))) ∘ₗ
      (exteriorF_casimirBlock_equiv_coinvariants (V := V) S hsep hn hn0 h2 k).toLinearMap := by
  revert n S hsep hn hn0 k
  rintro (⟨⟩ | m) S hsep hn hn0 k
  · exact absurd hn (by omega)
  refine (LinearMap.cancel_right
    (exteriorF_casimirBlock_equiv_homology (V := V) S hsep h2 k).symm.surjective).mp ?_
  refine LinearMap.ext fun z => _root_.Submodule.Quotient.induction_on _ z fun ⟨b, hb⟩ => ?_
  let fM := Coinvariants.map _ _ ((trivialMapTensorIntertwining g).rTensor (permSignRep R (m + 1)))
  have hP_cas : fM ∘ₗ casimir R = casimir R ∘ₗ fM := by
    simpa only [fM, IntertwiningMap.lTensor_id, IntertwiningMap.comp_id_right] using
      (coinvariants_trivialMapTensor_isHom g (.id (permSignRep R (m + 1)))).map_casimir
  let b' : ↥(coinvariantsCasimirBlock (R := R) (V := V') (permSignRep R (m + 1)) k.1) :=
    ⟨fM b.1, mapsTo_maxGenEigenspace_of_intertwine hP_cas _ b.1 b.2⟩
  have hb' : b' ∈ LinearMap.ker (coinvariantsCasimirBlockMap (V := V') (permSignEps R (m + 1))
      k.1) := LinearMap.mem_ker.mpr <| Subtype.ext <| by
    have hhb := congrArg Subtype.val (LinearMap.mem_ker.mp hb)
    simp only [coinvariantsCasimirBlockMap, LinearMap.restrict_apply,
      ZeroMemClass.coe_zero] at hhb ⊢
    have hcomm : Coinvariants.map _ _ ((permSignEps R (m + 1)).lTensor
        (PiTensorProduct.reindexRepresentation R (Trivial V' ⊗[R] StandardModule R 1)
          (Fin (m + 1)))) ∘ₗ fM =
        Coinvariants.map _ _ ((trivialMapTensorIntertwining g).rTensor (signRep R (m + 1))) ∘ₗ
          Coinvariants.map _ _ ((permSignEps R (m + 1)).lTensor _) :=
      Coinvariants.hom_ext <| TensorProduct.ext' fun _ _ => rfl
    rw [show b'.1 = fM b.1 from rfl, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hhb,
      map_zero]
  have h12 : exteriorF_casimirBlock_equiv_homology (V := V') S hsep h2 k
      (((_root_.ExteriorAlgebra.exteriorFMap R
        ((Trivial.map R g).rTensor (StandardModule R 1)) (m + 1)).restrict
          (p := exteriorFCasimirBlock (R := R) V (m + 1) k.1)
          (q := exteriorFCasimirBlock (R := R) V' (m + 1) k.1)
          (mapsTo_maxGenEigenspace_of_intertwine (ExteriorAlgebra.exteriorFMap_isHom (m + 1)
            (TensorProduct.map_isHom (Trivial.map_isHom g)
              (IsHom.id (M := StandardModule R 1)))).map_casimir _))
        ((exteriorF_casimirBlock_equiv_homology (V := V) S hsep h2 k).symm
          (_root_.Submodule.Quotient.mk ⟨b, hb⟩))) =
      _root_.Submodule.Quotient.mk ⟨b', hb'⟩ := by
    refine (exteriorF_casimirBlock_equiv_homology (V := V') S hsep h2 k).symm.injective <|
      Subtype.ext <| (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R
        (Trivial V' ⊗[R] StandardModule R 1) m h2).injective ?_
    refine (congrArg (fun z => _root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology R
      (Trivial V' ⊗[R] StandardModule R 1) m h2 z.1)
      (LinearEquiv.symm_apply_apply (exteriorF_casimirBlock_equiv_homology (V := V') S hsep h2 k)
        _)).trans ?_
    have hnat := LinearMap.congr_fun
      (_root_.ExteriorAlgebra.exteriorF_equiv_coinvariantsHomology_natural m h2
        ((Trivial.map R g).rTensor (StandardModule R 1)))
      ((exteriorF_casimirBlock_equiv_homology (V := V) S hsep h2 k).symm
        (_root_.Submodule.Quotient.mk ⟨b, hb⟩)).1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hnat
    exact (hnat.trans (congrArg _
      (exteriorF_casimirBlock_equiv_homology_symm_mk (V := V) S hsep h2 k b hb))).trans
      (exteriorF_casimirBlock_equiv_homology_symm_mk (V := V') S hsep h2 k b' hb').symm
  let _ := spechtBlockSubrep_projective_asModule S k
  simp only [exteriorF_casimirBlock_equiv_coinvariants, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hmid : coinvariantsCasimirBlockEquiv (V := V') S hsep (permSignRep R (m + 1)) k b' =
      Coinvariants.map _ _ ((PiTensorProduct.mapIntertwining g).rTensor
        ((spechtBlockSubrep R S k).tprod (permSignRep R (m + 1))))
        (coinvariantsCasimirBlockEquiv (V := V) S hsep (permSignRep R (m + 1)) k b) := by
    simpa only [b', fM, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.restrict_apply, IntertwiningMap.lTensor_id, IntertwiningMap.comp_id_right] using
      LinearMap.congr_fun (coinvariantsCasimirBlockEquiv_natural (V := V) (V' := V') S hsep k g
        (.id (permSignRep R (m + 1)))) b
  refine (congrArg _ (congrArg _ h12)).trans (Eq.trans ?_
    (LinearMap.congr_fun (Representation.coinvariantsPermSignHomologyEquiv_natural
      (spechtBlockSubrep R S k) hn0 (PiTensorProduct.mapIntertwining (κ := Fin (m + 1)) g)) _))
  exact congrArg _ (congrArg _root_.Submodule.Quotient.mk (Subtype.ext hmid))

end CoinvariantBlock

end ExteriorFCasimir

end DistSl2
