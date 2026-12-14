/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.CartierLayer
import Core.ExpAlgInstances
import Core.ExpAlgParity
import Core.ParityClosure
import Core.ShearLayer
import Core.SymondsDuality
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality
import ForMathlib.RepresentationTheory.SL2.CasimirHomology
import ForMathlib.RepresentationTheory.SL2.ExteriorWeightBound

/-!
# `c = 2` Casimir Block Retraction, Subsingleton Layer Parity, Shear Bridge, and `psl_n` Counts

Provides:
* `Core.hasParity_bottomLayer_of_weightSpaceEquiv`: ring-level top-layer parity transfer along an
  intertwining weight-space equivalence.
* `Core.exteriorF_casimirBlock_retract`, `Core.hasParity_exteriorF_casimirBlock`,
  `Core.hasLayerParity_exteriorF_c2_iff_of_principalFinranks`, and unconditional `c = 2` layer
  parity `Core.hasLayerParity_exteriorF_tensor_two_of_subsingleton` under
  `[Subsingleton ↥(⋀[K]^(p - 1) V)]`.
* `Core.exteriorShearLayerEquivF` (+ `_natural`), `Core.vanishesBelow_exteriorFMap_of_le_sub_one`,
  and `Core.singleBlockJordan_exteriorShearLayer` bridging `(exteriorExpAlg _).shearLayer` to
  `ExteriorAlgebra.exteriorF`.
* `Core.blockCount_exteriorFMap_unip`, `Core.sameModIp_exteriorFMap_unip`, and
  `Core.hasParity_exteriorFMap_unip`: exact `[CommRing R]` `psl_n` Jordan block counts,
  `SameModIp p` equivalence, and single-block `exteriorF` parity for all `w ≤ n`.
-/

open LinearMap Module Module.End Representation
open DistSl2 (Trivial StandardModule)
open ExteriorAlgebra (exteriorF exteriorFMap exteriorFEquiv exteriorFMap_comp)
open scoped TensorProduct

namespace Core

section RingTopLayer

/-- Abstract top-layer parity transfer over an arbitrary `[Ring R]` for any `DistSl2Module R M`
with weight bound `a` (`IsUnit (a! : R)`), transporting `BottomLayer.map (intertwine_sub_one _) a`
along an intertwining equivalence `e : weightSpace R M a ≃ₗ[R] Target`. -/
theorem hasParity_bottomLayer_of_weightSpaceEquiv {R M Target : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [DistSl2.DistSl2Module R M]
    [AddCommGroup Target] [Module R Target] {p a δ : ℕ}
    {hB : DistSl2.HasWeightBound R M a} (ha : IsUnit ((a.factorial : ℕ) : R))
    {T : Module.End R M} (hT : DistSl2.IsHom R T)
    (e : ↥(DistSl2.weightSpace R M (a : ℤ)) ≃ₗ[R] Target) {fTarget : Module.End R Target}
    (he : e.toLinearMap ∘ₗ T.restrict (fun _ hv => hT.mapsTo_weightSpace hv) =
      fTarget ∘ₗ e.toLinearMap) :
    HasParity p (BottomLayer.map (intertwine_sub_one (hT.map_unipNilp hB hB)) a) δ ↔
      HasParity p (fTarget - 1) δ := by
  let e₁ := hB.bottomLayerTopEquiv ha
  have hsub : BottomLayer.map (intertwine_sub_one (hT.map_unipNilp hB hB)) a =
      BottomLayer.map (hT.map_unipNilp hB hB) a - 1 :=
    LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun ⟨_, _⟩ => rfl
  refine hasParity_iff_of_equiv (e₁.trans e) ?_
  rw [hsub, intertwine_sub_one_iff]
  change (e.toLinearMap ∘ₗ e₁.toLinearMap) ∘ₗ _ = _ ∘ₗ (e.toLinearMap ∘ₗ e₁.toLinearMap)
  rw [comp_assoc, hB.bottomLayerTopEquiv_natural hB ha hT, ← comp_assoc, he, comp_assoc]

end RingTopLayer

section RingRetract

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- Ring-level `Dist(SL₂)`-equivariance of `exteriorFMap R ((Trivial.map R g).rTensor L(b)) n`. -/
theorem exteriorFMap_rTensor_isHom {W : Type*} [AddCommGroup W] [Module R W]
    (g : V →ₗ[R] W) (b n : ℕ) :
    DistSl2.IsHom R (exteriorFMap R ((Trivial.map R g).rTensor (StandardModule R b)) n) :=
  DistSl2.ExteriorAlgebra.exteriorFMap_isHom n
    (DistSl2.TensorProduct.map_isHom (Trivial.map_isHom g)
      (DistSl2.IsHom.id (M := StandardModule R b)))

/-- Ring-level `End_R(V)`-natural retraction of each defect-0 Casimir block `B_k` of
`exteriorF R (Trivial V ⊗ L(1)) n` into `((Fin n → Fin 2) × Fin n) → V^{⊗ n}` for arbitrary
`[CommRing R]`, `1 ≤ n`, `(n : R) = 0`, `IsUnit (2 : R)`, and `S : TwoRowDefectZero R n`. -/
noncomputable def exteriorF_casimirBlock_retract {n : ℕ}
    (S : Nat.Partition.TwoRowDefectZero R n) {c₀ : R} (hsep : S.ComplSep c₀)
    (h2 : IsUnit (2 : R)) (hn : 1 ≤ n) (hn0 : (n : R) = 0) (k : S.indices) :
    FamilyRetract
      (fun g : Module.End R V =>
        (exteriorFMap R ((Trivial.map R g).rTensor (StandardModule R 1)) n).restrict
          (p := DistSl2.exteriorFCasimirBlock (R := R) V n k.1)
          (q := DistSl2.exteriorFCasimirBlock (R := R) V n k.1)
          (mapsTo_maxGenEigenspace_of_intertwine (exteriorFMap_rTensor_isHom g 1 n).map_casimir _))
      (fun g : Module.End R V => LinearMap.piMap fun _ : (Fin n → Fin 2) × Fin n =>
        PiTensorProduct.map fun _ : Fin n => g) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  FamilyRetract.of_coinvariants_freeRetract
    (F_V := fun g : Module.End R V => PiTensorProduct.mapIntertwining (κ := Fin n) g)
    ((DistSl2.spechtBlockFreeRetract S k).tprod_free_of_retract
      (Representation.permSignHomologyRep R n)
      (Representation.permHomologyRep_retract_trivial R (Fin n) (by simpa using hn0)))
    (DistSl2.exteriorF_casimirBlock_equiv_coinvariants (V := V) S hsep hn hn0 h2 k)
    (fun g => DistSl2.exteriorF_casimirBlock_equiv_coinvariants_natural S hsep hn hn0 h2 k g)

/-- Ring-level retraction of `(T - 1)` on each non-principal Casimir block `2 ≤ k ≤ (p - 1) / 2`
of `exteriorF R (Trivial V ⊗ L(1)) p`. -/
theorem exteriorF_casimirBlock_semilinearRetract {p : ℕ} [Fact p.Prime] [CharP R p]
    (hp : p ≠ 2) (g : Module.End R V) {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ (p - 1) / 2) :
    Nonempty (SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R)
      (((exteriorFMap_rTensor_isHom (R := R) (V := V) g 1 p).sub
        DistSl2.IsHom.id).restrictCasimirBlock k)
      (LinearMap.piMap fun _ : (Fin p → Fin 2) × Fin p =>
        PiTensorProduct.map (fun _ : Fin p => g) - 1)) := by
  have h2 : IsUnit (2 : R) := by
    simpa using Ring.isUnit_factorial_of_lt (R := R) (n := 2) (p := p)
      (lt_of_lt_of_le (by norm_num) (DistSl2.odd_prime_bounds hp).1)
  let eEq : ↥(DistSl2.exteriorFCasimirBlock (R := R) V p k) ≃ₗ[R]
      ↥(DistSl2.casimirBlock R (exteriorF R (Trivial V ⊗[R] StandardModule R 1) p) k) :=
    LinearEquiv.ofEq _ _ (congrArg (DistSl2.casimir R).maxGenEigenspace
      (DistSl2.cast_add_one_sq_eq_of_add_two_mul (R := R) (p := p) (a := (p : ℤ) - 2 * k)
        (by omega) (by omega)))
  have hpi : (LinearMap.piMap fun _ : (Fin p → Fin 2) × Fin p =>
        PiTensorProduct.map (fun _ : Fin p => g) - 1) =
      LinearMap.piMap (fun _ => PiTensorProduct.map fun _ : Fin p => g) - 1 :=
    LinearMap.ext fun _ => funext fun _ => rfl
  exact (congrArg (fun U => Nonempty (SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R)
    _ U)) hpi).mpr ⟨(exteriorF_casimirBlock_retract (V := V) (DistSl2.primeTwoRowDefectZero R p)
      (DistSl2.primeTwoRowDefectZero_sep R p) h2 (Fact.out : p.Prime).one_le
      (CharP.cast_eq_zero R p) ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkp⟩⟩).subOneConj (a := g) eEq <|
      LinearMap.ext fun x => Subtype.ext <| by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
          LinearEquiv.coe_toLinearMap, DistSl2.IsHom.restrictCasimirBlock]
        rfl⟩

end RingRetract

section FieldBridge

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- Finite dimensionality of `exteriorF K V n` for finite-dimensional `V` over a field `K`. -/
theorem exteriorF_finite (n : ℕ) : Module.Finite K (exteriorF K V n) := by
  let e := (Module.finBasis K (↥(⋀[K]^(n - 1) V) ⊗[K] V)).equivFun
  have : Module.Finite K ↥(LinearMap.ker (ExteriorAlgebra.wedgeRight K V n)) :=
    Module.Finite.of_injective (e.toLinearMap ∘ₗ (LinearMap.ker _).subtype)
      (e.injective.comp Subtype.val_injective)
  exact Module.Finite.of_surjective ((LinearMap.range (ExteriorAlgebra.codiff K V n)).submoduleOf
    (LinearMap.ker (ExteriorAlgebra.wedgeRight K V n))).mkQ (Submodule.mkQ_surjective _)

variable {p δ : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2)
  {D : Module.End K V} (hD : IsNilpotent D) (hpar : HasParity p D δ)
include hp hD hpar

/-- Universe-polymorphic double `groupTensor` parity on `(⋀[K]^(p - 2) V) ⊗ V ⊗ V`. -/
private theorem hasParity_exteriorPower_sub_two_groupTensor :
    HasParity p (groupTensor (groupTensor (exteriorPower.map (p - 2) (1 + D) - 1) D) D) δ := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨hp3, _⟩ := DistSl2.odd_prime_bounds hp
  let eV := (Module.finBasis K V).equivFun
  have heV : eV.toLinearMap ∘ₗ D = eV.conj D ∘ₗ eV.toLinearMap := intertwine_of_conj_eq rfl
  obtain ⟨m, hm⟩ := hD
  let q := p ^ (m + 1)
  have hq : 1 ≤ q := Nat.one_le_pow _ _ hp_prime.pos
  have hch := choose_prime_pow_eq_zero_of_natCast_eq_zero hp_prime (CharP.cast_eq_zero K p) (m + 1)
  have hDq : D ^ q = 0 :=
    pow_eq_zero_of_le ((Nat.le_succ m).trans (Nat.lt_pow_self hp_prime.one_lt).le) hm
  have hD'q : eV.conj D ^ q = 0 := pow_eq_zero_of_equiv eV heV hDq
  have hExtConj : (exteriorPower.mapEquiv (p - 2) eV).toLinearMap ∘ₗ
        (exteriorPower.map (p - 2) (1 + D) - 1) =
      (exteriorPower.map (p - 2) (1 + eV.conj D) - 1) ∘ₗ
        (exteriorPower.mapEquiv (p - 2) eV).toLinearMap :=
    intertwine_sub_one_iff.mpr <| by
      simp only [exteriorPower.mapEquiv_toLinearMap, ← exteriorPower.map_comp, comp_add, add_comp,
        Module.End.one_eq_id, comp_id, id_comp, heV]
  have hExtq : (exteriorPower.map (p - 2) (1 + D) - 1) ^ q = 0 :=
    pow_eq_zero_of_equiv (exteriorPower.mapEquiv (p - 2) eV).symm (symm_comp_eq_comp_symm hExtConj)
      (exteriorExpAlg_map (p - 2) (1 + eV.conj D) ▸
        (exteriorExpAlg K).map_one_add_sub_one_pow_eq_zero hq hch hD'q (p - 2))
  have hExt : HasParity p (exteriorPower.map (p - 2) (1 + D) - 1) ((p - 2) * (δ + 1) + 1) :=
    (hasParity_iff_of_equiv (exteriorPower.mapEquiv (p - 2) eV) hExtConj).mpr
      (exteriorExpAlg_map (p - 2) (1 + eV.conj D) ▸
        (exteriorExpAlg K).hasParity_of_lt_prime (a := p - 2) (by omega) ⟨q, hD'q⟩
          ((hasParity_iff_of_equiv eV heV).mp hpar))
  have hG1q : groupTensor (exteriorPower.map (p - 2) (1 + D) - 1) D ^ q = 0 := by
    rw [groupTensor_pow_of_choose_eq_zero hq hch, hExtq, hDq, groupTensor_zero_zero]
  refine (hasParity_groupTensor ⟨q, hG1q⟩ ⟨q, hDq⟩
    (hasParity_groupTensor ⟨q, hExtq⟩ ⟨q, hDq⟩ hExt hpar) hpar).congr_mod ?_
  have heq : (p - 2) * (δ + 1) + 1 + δ + 1 + δ + 1 = 2 * ((p / 2) * (δ + 1) + 1) + δ := by
    have : p - 2 + 1 = 2 * (p / 2) := by omega
    nlinarith
  change ((p - 2) * (δ + 1) + 1 + δ + 1 + δ + 1) % 2 = δ % 2
  rw [heq]
  omega

/-- Parity transfer for every non-principal Casimir block `2 ≤ k ≤ (p - 1) / 2` of
`exteriorF K (Trivial V ⊗ L(1)) p`. -/
theorem hasParity_exteriorF_casimirBlock {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ (p - 1) / 2) :
    HasParity p (((exteriorFMap_rTensor_isHom (R := K) (V := V) (1 + D) 1 p).sub
      DistSl2.IsHom.id).restrictCasimirBlock k) δ := by
  have h := exteriorF_casimirBlock_semilinearRetract (R := K) (V := V) hp (1 + D) hk2 hkp
  rcases h with ⟨ret⟩
  exact hasParity_of_piTensorProduct_retract hp hD hpar ret

/-- Canonical `c`-block Jordan layer-parity predicate on `exteriorF R (V ⊗ (Fin c → R)) n`. -/
abbrev ExteriorFJordanLayerParity {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (p c n : ℕ) (g : Module.End R V) (ε : ℕ) : Prop :=
  HasLayerParity p (exteriorFMap R ((JordanBlock.unip R c).lTensor V) n - 1)
    (exteriorFMap R (g.rTensor (Fin c → R)) n) ε

/-- Master `c = 2` layer-parity criterion for `exteriorF K (V ⊗ J_2) p` under
`HasPrincipalLayerFinranks`, reducing to `BottomLayer (unipNilp K) (p - 2)`. -/
theorem hasLayerParity_exteriorF_c2_iff_of_principalFinranks
    (hfin : DistSl2.HasPrincipalLayerFinranks
      (M := exteriorF K (Trivial V ⊗[K] StandardModule K 1) p) p
      (DistSl2.unipNilp K (M := exteriorF K (Trivial V ⊗[K] StandardModule K 1) p))) :
    ExteriorFJordanLayerParity p 2 p (1 + D) (δ + 1) ↔
      HasParity p (BottomLayer.map
        (intertwine_sub_one
          ((exteriorFMap_rTensor_isHom (R := K) (V := V) (1 + D) 1 p).map_unipNilp
            (DistSl2.ExteriorAlgebra.exteriorF_hasWeightBound
              (DistSl2.trivialTensorStd_hasWeightBound (R := K) (V := V) 1)
              (Fact.out : p.Prime).one_le)
            (DistSl2.ExteriorAlgebra.exteriorF_hasWeightBound
              (DistSl2.trivialTensorStd_hasWeightBound (R := K) (V := V) 1)
              (Fact.out : p.Prime).one_le))) (p - 2)) δ := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hb : IsUnit ((1 : ℕ).factorial : K) := by simp
  let eJ := DistSl2.trivialTensorJordanEquiv K V hb
  have htr := hasLayerParity_iff_of_equiv (p := p) (ε := δ + 1) (exteriorFEquiv K eJ p)
    (D := DistSl2.unipNilp K (M := exteriorF K (Trivial V ⊗[K] StandardModule K 1) p))
    (x := exteriorFMap K ((Trivial.map K (1 + D)).rTensor (StandardModule K 1)) p)
    (DistSl2.unipNilp_conj_of_equiv
      (DistSl2.ExteriorAlgebra.exteriorF_unipNilp_eq
        (DistSl2.trivialTensorStd_hasWeightBound (R := K) (V := V) 1) p)
      (intertwine_sub_one_iff.mp (ExteriorAlgebra.exteriorFEquiv_intertwine K eJ p
        (DistSl2.trivialTensorJordanEquiv_one_add_unipNilp (R := K) (V := V) hb))))
    (intertwine_sub_one_iff.mp (ExteriorAlgebra.exteriorFEquiv_intertwine K eJ p
      (DistSl2.trivialTensorJordanEquiv_rTensor (R := K) (V := V) hb (1 + D))))
  have hB : DistSl2.HasWeightBound K (exteriorF K (Trivial V ⊗[K] StandardModule K 1) p) p := by
    simpa [mul_one] using DistSl2.ExteriorAlgebra.exteriorF_hasWeightBound
      (DistSl2.trivialTensorStd_hasWeightBound (R := K) (V := V) 1) hp1
  have hP : DistSl2.HasWeightParity K (exteriorF K (Trivial V ⊗[K] StandardModule K 1) p) p := by
    simpa [mul_one] using DistSl2.ExteriorAlgebra.exteriorF_hasWeightParity
      (DistSl2.trivialTensorStd_hasWeightParity (R := K) (V := V) 1) hp1
  have : Module.Finite K (exteriorF K (Trivial V ⊗[K] StandardModule K 1) p) := exteriorF_finite p
  exact htr.symm.trans <| hasLayerParity_c2_of_block_retract
    (α := (Fin p → Fin 2) × Fin p) hp hD hpar
    ⟨hB, hP, hfin⟩ (exteriorFMap_rTensor_isHom (R := K) (V := V) (1 + D) 1 p)
    fun k hk2 hkp => exteriorF_casimirBlock_semilinearRetract (V := V) hp (1 + D) hk2 hkp

/-- Unconditional `c = 2` layer parity for `exteriorF K (V ⊗ J_2) p` whenever
`[Subsingleton ↥(⋀[K]^(p - 1) V)]`, eliminating any finrank case split. -/
theorem hasLayerParity_exteriorF_tensor_two_of_subsingleton [Subsingleton ↥(⋀[K]^(p - 1) V)] :
    ExteriorFJordanLayerParity p 2 p (1 + D) (δ + 1) := by
  have hp3 : 3 ≤ p := (DistSl2.odd_prime_bounds hp).1
  have hBsub := DistSl2.exteriorF_hasWeightBound_sub_two (R := K) (V := V) (n := p) (by omega)
  have hfac : IsUnit (((p - 2).factorial : ℕ) : K) :=
    Ring.isUnit_factorial_of_lt (R := K) (by omega : p - 2 < p)
  refine (hasLayerParity_exteriorF_c2_iff_of_principalFinranks hp hD hpar
    (DistSl2.hasPrincipalLayerFinranks_of_weightBound_sub_two (by omega) hfac hBsub)).mpr ?_
  have hT := exteriorFMap_rTensor_isHom (R := K) (V := V) (1 + D) 1 p
  have hgt : TensorProduct.map (TensorProduct.map (exteriorPower.map (p - 2) (1 + D)) (1 + D))
        (1 + D) - (1 : Module.End K _) =
      groupTensor (groupTensor (exteriorPower.map (p - 2) (1 + D) - 1) D) D := by
    rw [tensorMap_sub_one, tensorMap_sub_one]
    simp only [add_sub_cancel_left]
  exact (hasParity_bottomLayer_of_weightSpaceEquiv (R := K) (hB := hBsub) hfac hT
    (DistSl2.exteriorF_weightSpaceSubTwoEquiv (R := K) (V := V) (n := p) (by omega))
    (DistSl2.exteriorF_weightSpaceSubTwoEquiv_natural (R := K) (by omega) (1 + D))).mpr
    (hgt.symm ▸ hasParity_exteriorPower_sub_two_groupTensor hp hD hpar)

end FieldBridge

section ShearBridge

universe u

/-- Ring-level `c = 1` layer parity for `exteriorF R (V ⊗ (Fin 1 → R)) n`: reduces directly to
`HasParity p (exteriorFMap R g n - 1) ε` over an arbitrary nontrivial `[CommRing R]`. -/
theorem hasLayerParity_exteriorF_tensor_one {R V : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup V] [Module R V] {p n ε : ℕ} (g : Module.End R V)
    (hpar : HasParity p (exteriorFMap R g n - 1) ε) :
    HasLayerParity (M := exteriorF R (V ⊗[R] (Fin 1 → R)) n) p
      (exteriorFMap R (1 + (JordanBlock.shift R 1).lTensor V) n - 1)
      (exteriorFMap R (g.rTensor (Fin 1 → R)) n) ε := by
  obtain ⟨h1, h2⟩ := tensorOne_identities g
  have hD0 : (exteriorFMap R (1 + (JordanBlock.shift R 1).lTensor V) n :
      Module.End R (exteriorF R (V ⊗[R] (Fin 1 → R)) n)) - 1 = 0 :=
    sub_eq_zero.mpr ((congrArg (exteriorFMap R · n) h1).trans
      (ExteriorAlgebra.exteriorFMap_id R n))
  have heU : (exteriorFEquiv R (tensorOneEquiv R V) n).toLinearMap ∘ₗ
      exteriorFMap R (g.rTensor (Fin 1 → R)) n =
      exteriorFMap R g n ∘ₗ (exteriorFEquiv R (tensorOneEquiv R V) n).toLinearMap :=
    (exteriorFMap_comp R (tensorOneEquiv R V).toLinearMap _ n).symm.trans <|
      (congrArg (exteriorFMap R · n) h2).trans (exteriorFMap_comp R g _ n)
  exact (hasLayerParity_iff_of_equiv (exteriorFEquiv R (tensorOneEquiv R V) n)
    ((congrArg ((exteriorFEquiv R (tensorOneEquiv R V) n).toLinearMap ∘ₗ ·) hD0).trans
      ((LinearMap.comp_zero _).trans (LinearMap.zero_comp _).symm)) heU).mpr
    (hasLayerParity_zero hpar)

/-- Canonical ring-level equivalence `(exteriorExpAlg R).shearLayer M n (n - 2) ≃ₗ[R] exteriorF`
for any `[Module.Projective R M]` and `GradedAlgebra.IsShearExponent R n`. -/
noncomputable def exteriorShearLayerEquivF (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Projective R M] {n : ℕ}
    (h : GradedAlgebra.IsShearExponent R n) :
    (exteriorExpAlg R).shearLayer M n (n - 2) ≃ₗ[R] exteriorF R M n :=
  (BottomLayer.equiv (LinearEquiv.refl R _) (by
    change LinearMap.id ∘ₗ ((exteriorExpAlg R).map n (LinearMap.prodShear R M) - 1) =
      (exteriorPower.map n (LinearMap.prodShear R M) - 1) ∘ₗ LinearMap.id
    rw [exteriorExpAlg_map, id_comp, comp_id]) (n - 2)).trans
    (ExteriorAlgebra.bottomLayerSubTwoEquiv R M h)

theorem exteriorShearLayerEquivF_natural {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Projective R N]
    {n : ℕ} (h : GradedAlgebra.IsShearExponent R n) (f : M →ₗ[R] N) :
    (exteriorShearLayerEquivF R N h).toLinearMap ∘ₗ
        (exteriorExpAlg R).shearLayerMap f n (n - 2) =
      exteriorFMap R f n ∘ₗ (exteriorShearLayerEquivF R M h).toLinearMap :=
  comp_square
    (bottomLayer_equiv_natural _ _ _ _ _ _ (by
      change LinearMap.id ∘ₗ (exteriorExpAlg R).map n (f.prodMap f) =
        exteriorPower.map n (f.prodMap f) ∘ₗ LinearMap.id
      rw [exteriorExpAlg_map, id_comp, comp_id]) (n - 2))
    (LinearMap.ext (ExteriorAlgebra.bottomLayerSubTwoEquiv_natural R h f))

/-- Transfers `VanishesBelow t` backward along equivalences `e₁ : N₁ ≃ₗ[R] M₁`, `e₂ : N₂ ≃ₗ[R] M₂`
intertwining `F₁, F₂` with `1 + D₁, 1 + D₂` and `F_T` with `c • T`, over `[CommRing R]`. -/
theorem vanishesBelow_of_equiv_smul {R M₁ M₂ N₁ N₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {t : ℕ} {D₁ : Module.End R M₁} {D₂ : Module.End R M₂} {T : M₁ →ₗ[R] M₂}
    {F₁ : Module.End R N₁} {F₂ : Module.End R N₂} {F_T : N₁ →ₗ[R] N₂} (c : R)
    (e₁ : N₁ ≃ₗ[R] M₁) (e₂ : N₂ ≃ₗ[R] M₂)
    (h₁ : e₁.toLinearMap ∘ₗ F₁ = (1 + D₁) ∘ₗ e₁.toLinearMap)
    (h₂ : e₂.toLinearMap ∘ₗ F₂ = (1 + D₂) ∘ₗ e₂.toLinearMap)
    (hT_nat : e₂.toLinearMap ∘ₗ F_T = (c • T) ∘ₗ e₁.toLinearMap)
    (hT : VanishesBelow t D₁ D₂ T) :
    VanishesBelow t (F₁ - 1) (F₂ - 1) F_T := by
  have hD₁ : e₁.toLinearMap ∘ₗ (F₁ - 1) = D₁ ∘ₗ e₁.toLinearMap := by
    simpa only [add_sub_cancel_left] using intertwine_sub_one_iff.mpr h₁
  have hD₂ : e₂.symm.toLinearMap ∘ₗ D₂ = (F₂ - 1) ∘ₗ e₂.symm.toLinearMap :=
    symm_comp_eq_comp_symm (by simpa only [add_sub_cancel_left] using intertwine_sub_one_iff.mpr h₂)
  have hTeq : e₂.symm.toLinearMap ∘ₗ (c • T) ∘ₗ e₁.toLinearMap = F_T := by
    rw [← hT_nat, ← comp_assoc, e₂.symm_comp, id_comp]
  rw [← hTeq]
  exact ((hT.smul c).comp_right hD₁).comp_left hD₂

/-- Ring-level single-block negligibility of `exteriorFMap R T n` for all `2 ≤ n`, arbitrary
threshold `t : ℕ`, `a, b ≤ n - 1`, and arbitrary determinant-`1` endomorphisms `1 + D₁, 1 + D₂`. -/
theorem vanishesBelow_exteriorFMap_of_le_sub_one {R : Type*} [CommRing R] {n t a b : ℕ}
    (hn : 2 ≤ n) (ha : a ≤ n - 1) (hb : b ≤ n - 1)
    {D₁ : Module.End R (Fin a → R)} {D₂ : Module.End R (Fin b → R)}
    (hdet₁ : LinearMap.det (1 + D₁) = 1) (hdet₂ : LinearMap.det (1 + D₂) = 1)
    {T : (Fin a → R) →ₗ[R] (Fin b → R)} (hT : VanishesBelow t D₁ D₂ T) :
    VanishesBelow t (exteriorFMap R (1 + D₁) n - 1) (exteriorFMap R (1 + D₂) n - 1)
      (exteriorFMap R T n) := by
  have hsub {d : ℕ} (hd : d < n - 1) : Subsingleton (exteriorF R (Fin d → R) n) := by
    have := exteriorPower.subsingleton_of_span_eq_top (m := n - 1) (Pi.basisFun R (Fin d))
      (Module.Basis.span_eq _) (by simpa using hd)
    exact ExteriorAlgebra.subsingleton_exteriorF_of_subsingleton R (Fin d → R) n
  rcases Nat.lt_or_eq_of_le ha with ha_lt | rfl
  · exact VanishesBelow.of_subsingleton (Or.inl (hsub ha_lt)) _
  rcases Nat.lt_or_eq_of_le hb with hb_lt | rfl
  · exact VanishesBelow.of_subsingleton (Or.inr (hsub hb_lt)) _
  let ω : ↥(⋀[R]^(n - 1) (Fin (n - 1) → R)) ≃ₗ[R] R :=
    exteriorPower.topBasisEquiv (Pi.basisFun R (Fin (n - 1))) (Fintype.card_fin _)
  exact vanishesBelow_of_equiv_smul (LinearMap.det T)
    (ExteriorAlgebra.exteriorFEquivSelfOfSubOne hn ω)
    (ExteriorAlgebra.exteriorFEquivSelfOfSubOne hn ω)
    (by simpa only [hdet₁, one_smul] using
      ExteriorAlgebra.exteriorFEquivSelfOfSubOne_natural hn ω (1 + D₁))
    (by simpa only [hdet₂, one_smul] using
      ExteriorAlgebra.exteriorFEquivSelfOfSubOne_natural hn ω (1 + D₂))
    (ExteriorAlgebra.exteriorFEquivSelfOfSubOne_natural hn ω T) hT

/-- Single-block Jordan negligibility witness for `(exteriorExpAlg K).shearLayerMap · n (n - 2)`
at cutoff `m = n - 1`, arbitrary `GradedAlgebra.IsShearExponent K n`, and arbitrary threshold
`t : ℕ`. -/
theorem singleBlockJordan_exteriorShearLayer {K : Type u} [Field K] {n t : ℕ}
    (h : GradedAlgebra.IsShearExponent K n) :
    SingleBlockJordan K (n - 1) t fun D₁ D₂ T =>
      VanishesBelow t ((exteriorExpAlg K).shearLayerMap (1 + D₁) n (n - 2) - 1)
        ((exteriorExpAlg K).shearLayerMap (1 + D₂) n (n - 2) - 1)
        ((exteriorExpAlg K).shearLayerMap T n (n - 2)) := by
  intro a b _ ha _ hb T hT
  exact vanishesBelow_of_equiv_smul (1 : K) (exteriorShearLayerEquivF K (Fin a → K) h)
    (exteriorShearLayerEquivF K (Fin b → K) h)
    (by simpa only [add_sub_cancel] using
      exteriorShearLayerEquivF_natural h (1 + JordanBlock.shift K a))
    (by simpa only [add_sub_cancel] using
      exteriorShearLayerEquivF_natural h (1 + JordanBlock.shift K b))
    (by simpa only [one_smul] using exteriorShearLayerEquivF_natural h T)
    (vanishesBelow_exteriorFMap_of_le_sub_one h.two_le ha hb
      (JordanBlock.det_unip K a) (JordanBlock.det_unip K b) hT)

end ShearBridge

section RingBlockCounts

variable {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)
include hn hchoose

/-- **Theorem 7(4a) — Exact all-`c` Jordan block counts of `F(J_n) ≃ₗ psl_n(R)`** uniformly for
all `n ≥ 2` with vanishing middle binomials (`n - 1` at `c = n`, `1` at `c = n - 2` for `3 ≤ n`,
and `0` elsewhere, including `n = 2`). -/
theorem blockCount_exteriorFMap_unip [StrongRankCondition R] (c : ℕ) :
    blockCount (ExteriorAlgebra.exteriorFMap R (JordanBlock.unip R n) n - 1) c =
      (if c = n then n - 1 else 0) + blockCount (JordanBlock.shift R (n - 2)) c := by
  have : NeZero n := ⟨by omega⟩
  rw [blockCount_eq_of_equiv (ExteriorAlgebra.exteriorFUnipEquivPsl R hn hchoose)
    (ExteriorAlgebra.exteriorFUnipEquivPsl_intertwine R hn hchoose) c]
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · simp [blockCount, show 0 ≠ n by omega]
  · rcases lt_trichotomy n c with hgt | rfl | hlt
    · rw [ite_eq_right (Nat.ne_of_gt hgt), zero_add,
        blockCount_eq_zero_of_pow_eq_zero (Matrix.pslShiftSubOne_pow_eq_zero R hn hchoose) hgt,
        blockCount_eq_zero_of_pow_eq_zero
          (JordanBlock.shift_pow_eq_zero_of_le R (by omega : n - 2 ≤ n)) hgt]
    · simp only [↓reduceIte, blockCount, Nat.ne_of_gt hcpos,
        (Matrix.pslShiftSubOne_bottomLayer_sub_one_equiv R hn hchoose).finrank_eq,
        Module.finrank_pi, Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
      have := JordanBlock.subsingleton_bottomLayer R (d := n - 2) (k := n - 1) (by omega)
      rw [Module.finrank_zero_of_subsingleton, add_zero]
    · simp only [Nat.ne_of_lt hlt, ↓reduceIte, zero_add, blockCount, Nat.ne_of_gt hcpos]
      exact (Matrix.pslShiftSubOne_bottomLayerEquiv_shift R hn hchoose (by omega)).finrank_eq

/-- Uniform `SameModIp p` equivalence `F(J_n) ≡ J_{n - 2} (mod I_p)` for any `p ∣ n` over an
arbitrary `[CommRing R]` (no `StrongRankCondition`). -/
theorem sameModIp_exteriorFMap_unip {p : ℕ} (hpn : p ∣ n) :
    SameModIp p (ExteriorAlgebra.exteriorFMap R (JordanBlock.unip R n) n - 1)
      (JordanBlock.shift R (n - 2)) := by
  have : NeZero n := ⟨by omega⟩
  exact (SameModIp.of_equiv (ExteriorAlgebra.exteriorFUnipEquivPsl R hn hchoose)
      (ExteriorAlgebra.exteriorFUnipEquivPsl_intertwine R hn hchoose)).trans
    (SameModIp.of_bottomLayerEquiv hpn (Matrix.pslShiftSubOne_pow_eq_zero R hn hchoose)
      (JordanBlock.shift_pow_eq_zero_of_le R (by omega))
      fun _ hj _ => Matrix.pslShiftSubOne_bottomLayerEquiv_shift R hn hchoose hj)

/-- Exact parity `w` of `F(J_w)` for ALL `w ≤ n`, all `n ≥ 2` with vanishing middle binomials,
and any `p ∣ n` (unifying `w < n - 1`, `w = n - 1`, and `w = n`). -/
theorem hasParity_exteriorFMap_unip [StrongRankCondition R] {p w : ℕ}
    (hpn : p ∣ n) (hwn : w ≤ n) :
    HasParity p (ExteriorAlgebra.exteriorFMap R (JordanBlock.unip R w) n - 1) w := by
  by_cases hlt : w < n - 1
  · have := exteriorPower.subsingleton_of_span_eq_top (m := n - 1) (Pi.basisFun R (Fin w))
      (Module.Basis.span_eq _) (by simpa using hlt)
    have := ExteriorAlgebra.subsingleton_exteriorF_of_subsingleton R (Fin w → R) n
    exact HasParity.of_subsingleton _
  · by_cases heq : w = n - 1
    · let ω : ↥(⋀[R]^(n - 1) (Fin w → R)) ≃ₗ[R] R :=
        exteriorPower.topBasisEquiv (Pi.basisFun R (Fin w)) (by simp [heq])
      have hnat := ExteriorAlgebra.exteriorFEquivSelfOfSubOne_natural hn ω (JordanBlock.unip R w)
      generalize ExteriorAlgebra.exteriorFEquivSelfOfSubOne hn ω = e at hnat
      have hint : e.toLinearMap ∘ₗ (ExteriorAlgebra.exteriorFMap R (JordanBlock.unip R w) n - 1) =
          JordanBlock.shift R w ∘ₗ e.toLinearMap := LinearMap.ext fun z => by
        have hz := LinearMap.congr_fun hnat z
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, JordanBlock.det_unip] at hz
        simpa [JordanBlock.unip] using congrArg (· - e z) hz
      exact (hasParity_iff_of_equiv e hint).mpr (HasParity.shift fun _ => rfl)
    · rw [show w = n by omega]
      exact (HasParity.shift fun hnd => by
        have : n - 2 ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero p)
        omega).of_sameModIp (sameModIp_exteriorFMap_unip hn hchoose hpn).symm

end RingBlockCounts

end Core
