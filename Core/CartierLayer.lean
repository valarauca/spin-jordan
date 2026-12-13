/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.JordanBlock
import Core.Negligible
import ForMathlib.LinearAlgebra.CyclicModule.JordanSymmetric
import ForMathlib.LinearAlgebra.Derivation.CartierSplitting
import ForMathlib.RepresentationTheory.SL2.PowerBidegree

/-!
# Unified `c = 2` Casimir–Specht Layer-Parity Engine and Master Criteria

Provides `hasParity_piTensorProduct_one_add_sub_one`, `exists_equiv_frobTwistMap_of_isNilpotent`,
`FamilyRetract`, `coinvariants_casimirBlock_retract`, `casimir_c2_layer_decomposition`,
`hasLayerParity_c2_of_block_retract`, and `hasLayerParity_{truncSym,exterior}_tensor_two_iff`.
-/

open LinearMap Module Module.End
open Representation (Coinvariants Retract IntertwiningMap)
open DistSl2 (Trivial StandardModule)
open scoped TensorProduct

namespace Core

section TensorPowerParity

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem hasParity_piTensorProduct_fin :
    ∀ {n : ℕ} {W : Fin n → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
      [∀ i, Module.Finite K (W i)] {E : ∀ i, Module.End K (W i)} {γ : Fin n → ℕ},
      (∀ i, IsNilpotent (E i)) → (∀ i, HasParity p (E i) (γ i)) →
      IsNilpotent (PiTensorProduct.map (fun i => 1 + E i) - 1) ∧
        HasParity p (PiTensorProduct.map (fun i => 1 + E i) - 1) (∑ i, (γ i + 1) + 1)
  | 0, W, _, _, _, E, γ, _, _ => by
    have h0 : PiTensorProduct.map (fun i : Fin 0 => 1 + E i) - 1 = 0 :=
      sub_eq_zero.mpr (PiTensorProduct.ext <| MultilinearMap.ext fun x =>
        (PiTensorProduct.map_tprod _ x).trans (congrArg _ (funext fun i => Fin.elim0 i)))
    rw [h0, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    exact ⟨IsNilpotent.zero, HasParity.zero⟩
  | n + 1, W, _, _, _, E, γ, hE, hpar => by
    let eOpt : Option (Fin n) ≃ Fin (n + 1) :=
      ⟨Option.rec 0 Fin.succ, Fin.cases none some, fun o => by cases o <;> rfl,
        fun i => Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨hA_nil, hA_par⟩ := hasParity_piTensorProduct_fin (n := n)
      (W := fun i => W i.succ) (E := fun i => E i.succ) (γ := fun i => γ i.succ)
      (fun i => hE i.succ) (fun i => hpar i.succ)
    let A : Module.End K (⨂[K] i : Fin n, W i.succ) :=
      PiTensorProduct.map (fun i : Fin n => 1 + E i.succ) - 1
    let eO := (PiTensorProduct.reindex K W eOpt.symm).trans
      (PiTensorProduct.optionEquiv K fun o => W (eOpt o))
    have hconj : eO.toLinearMap ∘ₗ (PiTensorProduct.map (fun i : Fin (n + 1) => 1 + E i) - 1) =
        groupTensor A (E 0) ∘ₗ eO.toLinearMap := by
      rw [comp_sub, show groupTensor A (E 0) = TensorProduct.map (1 + A) (1 + E 0) - 1 from
        eq_sub_of_add_eq' (one_add_groupTensor A (E 0)), sub_comp]
      exact congrArg₂ (· - ·) (PiTensorProduct.ext <| MultilinearMap.ext fun x => by
        simp [eO, PiTensorProduct.optionEquiv_tprod, show 1 + A = _ from add_sub_cancel 1 _]; rfl)
        rfl
    obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := And.intro hA_nil (hE 0)
    have hle : max k₁ k₂ ≤ p ^ (max k₁ k₂ + 1) :=
      le_trans (Nat.le_succ _) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have hgt_pow : groupTensor A (E 0) ^ (p ^ (max k₁ k₂ + 1)) = 0 := by
      rw [groupTensor_pow_of_choose_eq_zero (Nat.one_le_pow _ p (Fact.out : p.Prime).pos)
        (choose_prime_pow_eq_zero_of_natCast_eq_zero Fact.out (CharP.cast_eq_zero K p) _),
        pow_eq_zero_of_le (le_trans (le_max_left _ _) hle) hk₁,
        pow_eq_zero_of_le (le_trans (le_max_right _ _) hle) hk₂, groupTensor_zero_zero]
    refine ⟨⟨_, pow_eq_zero_of_equiv eO.symm (symm_comp_eq_comp_symm hconj) hgt_pow⟩,
      (hasParity_iff_of_equiv eO hconj).mpr ?_⟩
    rw [Fin.sum_univ_succ]
    exact (hasParity_groupTensor hA_nil (hE 0) hA_par (hpar 0)).congr_mod (by omega)

/-- Heterogeneous `[Fintype ι]` tensor-product parity closure for unipotent maps `1 + D i`,
proved via `PiTensorProduct.optionEquiv` and `Module.End.hasParity_groupTensor`. -/
theorem hasParity_piTensorProduct_one_add_sub_one {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    {D : ∀ i, Module.End K (V i)} {δ : ι → ℕ}
    (hD : ∀ i, IsNilpotent (D i)) (hpar : ∀ i, HasParity p (D i) (δ i)) :
    IsNilpotent (PiTensorProduct.map (fun i => 1 + D i) - 1) ∧
      HasParity p (PiTensorProduct.map (fun i => 1 + D i) - 1) (∑ i, (δ i + 1) + 1) := by
  let e := Fintype.equivFin ι
  let eR := PiTensorProduct.reindex K V e
  have hconj : eR.toLinearMap ∘ₗ (PiTensorProduct.map (fun i => 1 + D i) - 1) =
      (PiTensorProduct.map (fun j => 1 + D (e.symm j)) - 1) ∘ₗ eR.toLinearMap := by
    rw [comp_sub, sub_comp]
    exact congrArg (· - eR.toLinearMap) (PiTensorProduct.ext <| MultilinearMap.ext fun x => by
      simp [eR, PiTensorProduct.reindex_tprod])
  obtain ⟨⟨k, hk⟩, hp'⟩ := hasParity_piTensorProduct_fin (W := fun j => V (e.symm j))
    (E := fun j => D (e.symm j)) (γ := fun j => δ (e.symm j))
    (fun j => hD (e.symm j)) (fun j => hpar (e.symm j))
  refine ⟨⟨k, pow_eq_zero_of_equiv eR.symm (symm_comp_eq_comp_symm hconj) hk⟩, ?_⟩
  rw [Fintype.sum_equiv e (fun i => δ i + 1) (fun j => δ (e.symm j) + 1) (fun i => by simp)]
  exact (hasParity_iff_of_equiv eR hconj).mpr hp'

end TensorPowerParity

/-- Over any `[Field K]`, every nilpotent endomorphism `D` of a finite-dimensional `K`-vector space
is `K`-linearly conjugate to `TruncatedSymmetricAlgebra.frobTwistMap K n D` whenever `n ≠ 0` and
all middle binomials `n.choose k` (`0 < k < n`) vanish in `K`. -/
theorem exists_equiv_frobTwistMap_of_isNilpotent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {n : ℕ} (hn : n ≠ 0)
    (hchoose : ∀ k, 0 < k → k < n → (n.choose k : K) = 0)
    {D : Module.End K V} (hD : IsNilpotent D) :
    ∃ e : TruncatedSymmetricAlgebra.frobTwist K V n ≃ₗ[K] V,
      e.toLinearMap ∘ₗ TruncatedSymmetricAlgebra.frobTwistMap K n D = D ∘ₗ e.toLinearMap := by
  obtain ⟨r, hr⟩ := hD
  obtain ⟨m, d, _, eJ, heJ⟩ := JordanBlock.exists_jordanDecomposition hr
  let eB := TruncatedSymmetricAlgebra.frobTwistBasisEquiv K hn hchoose
    (Pi.basis fun i : Fin m => Pi.basisFun K (Fin (d i)))
  let eF := TruncatedSymmetricAlgebra.frobTwistEquiv K n eJ
  refine ⟨(eF.trans eB.symm).trans eJ.symm, LinearMap.ext fun z => ?_⟩
  have h1 := LinearMap.congr_fun ((TruncatedSymmetricAlgebra.frobTwistMap_comp K n eJ.toLinearMap D
    ).symm.trans (heJ ▸ TruncatedSymmetricAlgebra.frobTwistMap_comp K n _ eJ.toLinearMap)) z
  have h2 := LinearMap.congr_fun (symm_comp_eq_comp_symm
    (TruncatedSymmetricAlgebra.frobTwistBasisEquiv_intertwine_piShift (R := K) hn hchoose d))
    (eF z)
  have h3 := LinearMap.congr_fun (symm_comp_eq_comp_symm heJ) (eB.symm (eF z))
  exact (congrArg (eJ.symm ∘ eB.symm) h1).trans ((congrArg eJ.symm h2).trans h3)

/-- Simultaneous `R`-linear retraction `(i, r)` intertwining two families of endomorphisms. -/
structure FamilyRetract {R M N ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (T : ι → Module.End R M) (U : ι → Module.End R N) where
  i : M →ₗ[R] N
  r : N →ₗ[R] M
  intertwine_i : ∀ a, i ∘ₗ T a = U a ∘ₗ i
  intertwine_r : ∀ a, r ∘ₗ U a = T a ∘ₗ r
  retract : r ∘ₗ i = LinearMap.id

/-- Evaluates a `FamilyRetract` at index `a` after subtracting `1` and conjugating the source
by a linear equivalence `e`. -/
def FamilyRetract.subOneConj {R M M' N ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
    {T : ι → Module.End R M} {U : ι → Module.End R N} (F : FamilyRetract T U)
    {a : ι} (e : M ≃ₗ[R] M') {T' : Module.End R M'}
    (he : e.toLinearMap ∘ₗ (T a - 1) = T' ∘ₗ e.toLinearMap) :
    SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R) T' (U a - 1) where
  i := F.i ∘ₗ e.symm.toLinearMap
  r := e.toLinearMap ∘ₗ F.r
  intertwine_i := by
    rw [comp_assoc, symm_comp_eq_comp_symm he, ← comp_assoc, comp_sub, F.intertwine_i a,
      Module.End.one_eq_id, comp_id, sub_comp, comp_assoc, sub_comp, Module.End.one_eq_id, id_comp]
  intertwine_r := by
    have := congrArg (· ∘ₗ F.r) he
    simpa [comp_sub, sub_comp, comp_assoc, F.intertwine_r a, Module.End.one_eq_id] using this
  retract := by
    rw [← comp_assoc, comp_assoc (h := e.toLinearMap), F.retract, comp_id, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap]

/-- Lifts a `G`-equivariant retract `ρP → free R G α` (`[Fintype α]`) and a family-natural
equivalence `e : M ≃ₗ[R] Coinvariants (ρV.tprod ρP)` to a `FamilyRetract` into `α → V`. -/
noncomputable def FamilyRetract.of_coinvariants_freeRetract {R G M V P α ι : Type*} [CommRing R]
    [Group G] [Fintype α] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
    [AddCommGroup P] [Module R P] {ρV : Representation R G V} {ρP : Representation R G P}
    (hret : Retract ρP (Representation.free R G α)) {T : ι → Module.End R M}
    {F_V : ι → IntertwiningMap ρV ρV} (e : M ≃ₗ[R] Coinvariants (ρV.tprod ρP))
    (he : ∀ a, e.toLinearMap ∘ₗ T a = Coinvariants.map _ _ ((F_V a).rTensor ρP) ∘ₗ e.toLinearMap) :
    FamilyRetract T (fun a => LinearMap.piMap fun _ : α => (F_V a).toLinearMap) :=
  let eFun := Representation.coinvariantsTprodFreeFunLEquiv ρV α
  { i := eFun.toLinearMap ∘ₗ hret.coinvariantsSectionOf ρV ∘ₗ e.toLinearMap
    r := e.symm.toLinearMap ∘ₗ hret.coinvariantsRetractionOf ρV ∘ₗ eFun.symm.toLinearMap
    intertwine_i := fun a => by
      rw [comp_assoc, comp_assoc, he a, ← comp_assoc (f := e.toLinearMap),
        hret.coinvariantsSectionOf_natural (F_V a), comp_assoc,
        ← comp_assoc (h := eFun.toLinearMap),
        Representation.coinvariantsTprodFreeFunLEquiv_natural (α := α) (F_V a), comp_assoc]
    intertwine_r := fun a => by
      have hfun := Representation.coinvariantsTprodFreeFunLEquiv_natural (α := α) (F_V a)
      rw [comp_assoc, comp_assoc, symm_comp_eq_comp_symm hfun,
        ← comp_assoc (f := eFun.symm.toLinearMap), hret.coinvariantsRetractionOf_natural (F_V a),
        comp_assoc, ← comp_assoc (h := e.symm.toLinearMap), symm_comp_eq_comp_symm (he a),
        comp_assoc]
    retract := LinearMap.ext fun x => by
      simpa [LinearMap.comp_apply] using congrArg e.symm
        (LinearMap.congr_fun (hret.coinvariantsRetraction_comp_of_equiv ρV eFun) (e x)) }

/-- Ring-level `End_R(V)`-natural retraction of each defect-0 Casimir block `B_k` of
`Coinvariants ((Trivial V ⊗ L(1))^{⊗ n} ⊗ ρU)` into `((Fin n → Fin 2) × β) → V^{⊗ n}`. -/
noncomputable def coinvariants_casimirBlock_retract {R V U β : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U] [Fintype β] {n : ℕ}
    (S : Nat.Partition.TwoRowDefectZero R n) {c₀ : R} (hsep : S.ComplSep c₀)
    (ρU : Representation R (Equiv.Perm (Fin n)) U)
    (hU : Retract (Representation.trivial R (Equiv.Perm (Fin n)) U)
      (Representation.trivial R (Equiv.Perm (Fin n)) (MonoidAlgebra R β))) (k : S.indices) :
    FamilyRetract
      (fun g : Module.End R V =>
        (Coinvariants.map _ _ ((DistSl2.trivialMapTensorIntertwining g).rTensor ρU)).restrict
          (p := DistSl2.coinvariantsCasimirBlock (V := V) ρU k.1)
          (q := DistSl2.coinvariantsCasimirBlock (V := V) ρU k.1)
          (mapsTo_maxGenEigenspace_of_intertwine
            (show DistSl2.IsHom R _ by
              simpa only [IntertwiningMap.lTensor_id, IntertwiningMap.comp_id_right] using
                DistSl2.coinvariants_trivialMapTensor_isHom g (.id ρU)).map_casimir _))
      (fun g : Module.End R V => LinearMap.piMap fun _ : (Fin n → Fin 2) × β =>
        PiTensorProduct.map fun _ : Fin n => g) :=
  FamilyRetract.of_coinvariants_freeRetract
    (F_V := fun g : Module.End R V => PiTensorProduct.mapIntertwining (κ := Fin n) g)
    ((DistSl2.spechtBlockFreeRetract S k).tprod_free_of_retract ρU hU)
    (DistSl2.coinvariantsCasimirBlockEquiv (V := V) S hsep ρU k) fun g =>
      LinearMap.ext fun x => by
        have h := LinearMap.congr_fun (DistSl2.coinvariantsCasimirBlockEquiv_natural
          (V := V) (V' := V) S hsep k g (.id ρU)) x
        simpa only [LinearMap.comp_apply, LinearMap.restrict_apply, IntertwiningMap.lTensor_id,
          IntertwiningMap.comp_id_right] using h

/-- Ring-level `End_R(V)`-natural retraction of any non-principal Casimir block of a quotient `q`
of `Coinvariants ((Trivial V ⊗ L(1))^{⊗ n} ⊗ ρU)` into `((Fin n → Fin 2) × β) → V^{⊗ n}`. -/
theorem quot_casimirBlock_retract {R V U Q β : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] [AddCommGroup Q] [Module R Q] [DistSl2.DistSl2Module R Q]
    [Finite β] {n : ℕ} (S : Nat.Partition.TwoRowDefectZero R n) {c₀ : R} (hsep : S.ComplSep c₀)
    {ρU : Representation R (Equiv.Perm (Fin n)) U}
    (hU : Retract (Representation.trivial R (Equiv.Perm (Fin n)) U)
      (Representation.trivial R (Equiv.Perm (Fin n)) (MonoidAlgebra R β))) (k : S.indices)
    {g : Module.End R V} {T : Module.End R Q} (hT : DistSl2.IsHom R T)
    (hq : DistSl2.CoinvariantsQuotDatum ρU c₀ g T)
    {c : R} (hc : ((((n : ℤ) - 2 * (k.1 : ℤ) + 1) ^ 2 : ℤ) : R) = c) :
    Nonempty (SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R)
      ((T - 1).restrict (p := (DistSl2.casimir R (M := Q)).maxGenEigenspace c) fun _ hx =>
        mapsTo_maxGenEigenspace_of_comm (hT.sub DistSl2.IsHom.id).map_casimir.symm _ hx)
      (LinearMap.piMap fun _ : (Fin n → Fin 2) × β =>
        PiTensorProduct.map (fun _ : Fin n => g) - 1)) := by
  subst hc
  let _ := Fintype.ofFinite β
  rw [show (LinearMap.piMap fun _ : (Fin n → Fin 2) × β => PiTensorProduct.map (fun _ => g) - 1) =
      LinearMap.piMap (fun _ => PiTensorProduct.map fun _ : Fin n => g) - 1 from
    LinearMap.ext fun _ => funext fun _ => rfl]
  exact ⟨(coinvariants_casimirBlock_retract (V := V) S hsep ρU hU k).subOneConj
    (maxGenEigenspaceEquivOfSurjective hq.surjective hq.isHom.map_casimir (hsep.sep_compl k.1 k.2)
      hq.ker_le) <|
    LinearMap.ext fun x => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
        LinearEquiv.coe_toLinearMap, coe_maxGenEigenspaceEquivOfSurjective_apply]
      exact (map_sub hq.q _ x.1).trans
        (congrArg (· - hq.q x.1) (LinearMap.congr_fun hq.intertwine x.1))⟩

/-- Unified `c = 2` Casimir-block exhaustion and layer-parity reduction to `BottomLayer ... (p - 2)`
for any finite-dimensional `DistSl2Module K M` satisfying `HasPrincipalLayerFinranks`. -/
theorem casimir_c2_layer_decomposition {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Module.Finite K M] [DistSl2.DistSl2Module K M]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2)
    (hB : DistSl2.HasWeightBound K M p) (hpar : DistSl2.HasWeightParity K M p)
    (hfin : DistSl2.HasPrincipalLayerFinranks (M := M) p (DistSl2.unipNilp K (M := M))) :
    (∀ j < p - 1, Even j → Subsingleton (BottomLayer (DistSl2.unipNilp K (M := M)) j)) ∧
    ∀ {T : Module.End K M} (hT : DistSl2.IsHom K T) {ε : ℕ},
      (∀ k, 2 ≤ k → k ≤ (p - 1) / 2 →
        HasParity p ((hT.sub DistSl2.IsHom.id).restrictCasimirBlock k) (ε + 1)) →
      (HasLayerParity p (DistSl2.unipNilp K (M := M)) T ε ↔
        HasParity p (BottomLayer.map (intertwine_sub_one (hT.map_unipNilp hB hB)) (p - 2))
          (ε + 1)) := by
  classical
  obtain ⟨hp3, hpodd⟩ := DistSl2.odd_prime_bounds hp
  obtain ⟨hBk_sub, hB1_sub, heven⟩ := DistSl2.casimir_c2_blocks_subsingleton hp hB hpar hfin
  refine ⟨heven, fun {T} hT {ε} hT_blk => ⟨fun hL => ?_, fun hsub2 => ⟨hT.map_unipNilp hB hB, ?_⟩⟩⟩
  · have h := hL.layer_parity (p - 1) (by omega) (by omega)
    rw [show p - 1 - 1 = p - 2 by omega] at h
    exact h.congr_mod (by omega)
  · intro c hc1 hcp
    by_cases hctop : c = p - 1
    · subst hctop
      rw [show p - 1 - 1 = p - 2 by omega]
      exact hsub2.congr_mod (by omega)
    by_cases hce : Even (c - 1)
    · have := heven (c - 1) (by omega) hce
      exact HasParity.of_subsingleton _
    · let I := Finset.Icc 1 ((p - 1) / 2)
      let ePi := DistSl2.casimirBlockPiEquiv hp hB hpar
      have heU := DistSl2.casimirBlockPiEquiv_unipNilp hp hB hpar
      let Tk : ∀ k : I, Module.End K (DistSl2.casimirBlock K M k.1) :=
        fun k => (hT.sub DistSl2.IsHom.id).restrictCasimirBlock k.1
      have hcommK (k : I) : Tk k ∘ₗ DistSl2.unipNilp K = DistSl2.unipNilp K ∘ₗ Tk k :=
        ((hT.sub DistSl2.IsHom.id).restrictCasimirBlock_isHom k.1).map_unipNilp
          ((DistSl2.casimirBlock K M k.1).hasWeightBound hB)
          ((DistSl2.casimirBlock K M k.1).hasWeightBound hB)
      let eBot := (BottomLayer.equiv ePi heU (c - 1)).trans (BottomLayer.piEquiv _ (c - 1))
      have heBot : eBot.toLinearMap ∘ₗ BottomLayer.map (intertwine_sub_one (hT.map_unipNilp hB hB))
            (c - 1) = LinearMap.piMap (fun k : I => BottomLayer.map (hcommK k) (c - 1)) ∘ₗ
              eBot.toLinearMap := by
        rw [← LinearEquiv.comp_coe, comp_assoc, BottomLayer.equiv_natural ePi heU _
          ((piMap_intertwine_iff _ _ _).mpr hcommK)
          (DistSl2.casimirBlockPiEquiv_intertwine hp hB hpar (T := T - 1) Tk fun _ _ => rfl)
          (c - 1), ← comp_assoc, BottomLayer.piEquiv_natural hcommK (c - 1), comp_assoc]
      have : ∀ k : I, Module.Finite K (DistSl2.casimirBlock K M k.1) := fun k =>
        (inferInstance : Module.Finite K ↥(DistSl2.casimirBlock K M k.1).toSubmodule)
      refine (hasParity_iff_of_equiv eBot heBot).mpr ((hasParity_piMap_iff _).mpr fun k => ?_)
      have hk_mem := Finset.mem_Icc.mp k.2
      by_cases hk1 : k.1 = 1
      · have := hB1_sub k hk1 (c - 1)
          (mt Finset.mem_insert.mp (not_or.mpr ⟨by omega, mt Finset.mem_singleton.mp (by omega)⟩))
        exact HasParity.of_subsingleton _
      · have hk2 : 2 ≤ k.1 := by omega
        by_cases hck : c - 1 = p - 2 * k.1
        · obtain ⟨ek⟩ := DistSl2.casimir_block_isotypic (R := K) (M := M) hp hB hpar hk2 hk_mem.2
          have hret := (ek.hasWeightBound
              (DistSl2.StandardModule.hasWeightBound K (p - 2 * k.1))).bottomLayerRetract
            (Ring.isUnit_factorial_of_lt (R := K) (show p - 2 * k.1 < p by omega))
            ((hT.sub DistSl2.IsHom.id).restrictCasimirBlock_isHom k.1)
          rw [hck]
          exact (HasParity.of_retract hret (hT_blk k.1 hk2 hk_mem.2)).congr_mod (by omega)
        · have := hBk_sub k hk2 (c - 1) hck
          exact HasParity.of_subsingleton _

section MasterC2Criteria

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  {p δ : ℕ} [Fact p.Prime] [CharP K p] {D : Module.End K V}
  (hp : p ≠ 2) (hD : IsNilpotent D) (hpar : HasParity p D δ)
include hp hD hpar

/-- Transfers `HasParity p D δ` to any endomorphism `T` retracting into
`α → (V^{⊗ p} - 1)` for a finite index type `α` and odd prime `p`. -/
theorem hasParity_of_piTensorProduct_retract {M α : Type*} [Finite α]
    [AddCommGroup M] [Module K M] {T : Module.End K M}
    (ret : SemilinearRetract (σ := RingHom.id K) (σ' := RingHom.id K) T
      (LinearMap.piMap fun _ : α => PiTensorProduct.map (fun _ : Fin p => 1 + D) - 1)) :
    HasParity p T δ := by
  let _ := Fintype.ofFinite α
  obtain ⟨_, hpodd⟩ := DistSl2.odd_prime_bounds hp
  exact HasParity.of_retract ret ((hasParity_piMap_iff _).mpr fun _ =>
    (hasParity_piTensorProduct_one_add_sub_one (fun _ : Fin p => hD)
      (fun _ : Fin p => hpar)).2.congr_mod (by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.add_mod, Nat.mul_mod, hpodd]
        omega))

section C2Block

variable {Q : Type*} [AddCommGroup Q] [Module K Q] [Module.Finite K Q] [DistSl2.DistSl2Module K Q]
  (hQ : DistSl2.HasWeightBound K Q p ∧ DistSl2.HasWeightParity K Q p ∧
    DistSl2.HasPrincipalLayerFinranks (M := Q) p (DistSl2.unipNilp K (M := Q)))
  {T : Module.End K Q} (hT : DistSl2.IsHom K T)
include hQ hT

/-- Unified `c = 2` reduction from `HasLayerParity` on any `DistSl2Module K Q` whose non-principal
Casimir blocks retract into `α → V^{⊗ p}` (`[Finite α]`) to `BottomLayer ... (p - 2)`. -/
theorem hasLayerParity_c2_of_block_retract {α : Type*} [Finite α]
    (hret : ∀ k, 2 ≤ k → k ≤ (p - 1) / 2 →
      Nonempty (SemilinearRetract (σ := RingHom.id K) (σ' := RingHom.id K)
        ((hT.sub DistSl2.IsHom.id).restrictCasimirBlock k)
        (LinearMap.piMap fun _ : α => PiTensorProduct.map (fun _ : Fin p => 1 + D) - 1))) :
    HasLayerParity p (DistSl2.unipNilp K (M := Q)) T (δ + 1) ↔
      HasParity p (BottomLayer.map (intertwine_sub_one (hT.map_unipNilp hQ.1 hQ.1)) (p - 2)) δ :=
  ((casimir_c2_layer_decomposition hp hQ.1 hQ.2.1 hQ.2.2).2 hT fun k hk2 hkp =>
    let ⟨ret⟩ := hret k hk2 hkp
    (hasParity_of_piTensorProduct_retract hp hD hpar ret).congr_mod (by omega)).trans
    ⟨fun h => h.congr_mod (by omega), fun h => h.congr_mod (by omega)⟩

/-- Master `c = 2` reduction for any coinvariant quotient `q` with kernel in `maxGenEigenspace 1`
and arbitrary `S_p`-representation `ρU`, transported to `Target`. -/
theorem hasLayerParity_c2_of_coinvariants_quot {U QProd Target β : Type*} [Finite β]
    [AddCommGroup U] [Module K U] [AddCommGroup QProd] [Module K QProd] [AddCommGroup Target]
    [Module K Target] {ρU : Representation K (Equiv.Perm (Fin p)) U}
    (hU : Retract (Representation.trivial K (Equiv.Perm (Fin p)) U)
      (Representation.trivial K (Equiv.Perm (Fin p)) (MonoidAlgebra K β)))
    (hq : DistSl2.CoinvariantsQuotDatum ρU (1 : K) (1 + D) T)
    {shear xProd : Module.End K QProd} {eProd : Q ≃ₗ[K] QProd}
    (heProd : eProd.toLinearMap ∘ₗ DistSl2.unipNilp K (M := Q) = shear ∘ₗ eProd.toLinearMap ∧
      eProd.toLinearMap ∘ₗ T = xProd ∘ₗ eProd.toLinearMap)
    {hxD : xProd ∘ₗ shear = shear ∘ₗ xProd} {fTarget : Module.End K Target}
    {eTarget : BottomLayer shear (p - 2) ≃ₗ[K] Target}
    (heTarget : ∀ z, eTarget (BottomLayer.map hxD (p - 2) z) = fTarget (eTarget z)) :
    HasLayerParity p (DistSl2.unipNilp K (M := Q)) T (δ + 1) ↔ HasParity p (fTarget - 1) δ := by
  refine (hasLayerParity_c2_of_block_retract (α := (Fin p → Fin 2) × β) hp hD hpar hQ hT
    fun k hk2 hkp =>
    quot_casimirBlock_retract (DistSl2.primeTwoRowDefectZero K p)
      (DistSl2.primeTwoRowDefectZero_sep K p) hU ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkp⟩⟩ hT hq
      (DistSl2.cast_add_one_sq_eq_of_add_two_mul (p := p) (a := (p : ℤ) - 2 * k)
        (by omega) (by omega))).trans ?_
  refine hasParity_iff_of_equiv ((BottomLayer.equiv eProd heProd.1 (p - 2)).trans eTarget)
    (LinearMap.ext fun z => ?_)
  have h1 := LinearMap.congr_fun (BottomLayer.equiv_natural eProd heProd.1
    (intertwine_sub_one (hT.map_unipNilp hQ.1 hQ.1)) (intertwine_sub_one hxD)
    (by simp only [comp_sub, sub_comp, Module.End.one_eq_id, comp_id, id_comp, heProd.2]) (p - 2)) z
  have hsub : ∀ w, BottomLayer.map (intertwine_sub_one hxD) (p - 2) w =
      BottomLayer.map hxD (p - 2) w - w := fun w =>
    Submodule.Quotient.induction_on _ w fun ⟨_, _⟩ => rfl
  simpa [LinearMap.comp_apply, hsub, heTarget] using congrArg eTarget h1

end C2Block

open TruncatedSymmetricAlgebra in
/-- Master `c = 2` layer-parity criterion for `S̄^p(V ⊗ J_2)` reducing to `cartierHMap`. -/
theorem hasLayerParity_truncSym_tensor_two_iff :
    HasLayerParity p (mapDeg K p ((JordanBlock.unip K 2).lTensor V) p - 1)
        (mapDeg K p ((1 + D).rTensor (Fin 2 → K)) p) (δ + 1) ↔
      HasParity p (cartierHMap K (.of_prime K p) (1 + D) - 1) δ := by
  let M := Trivial V ⊗[K] StandardModule K 1
  have hS : GradedAlgebra.IsShearExponent K p := .of_prime K p
  have := hS.isCoideal_truncIdeal V
  have := hS.isCoideal_truncIdeal (V × V)
  have hT := DistSl2.TruncatedSymmetricAlgebra.mapDeg_isHom (R := K) (n := p) hS.ne_zero
    (fun _ => hS.choose_eq_zero) (f := (Trivial.map K (1 + D)).rTensor (StandardModule K 1))
    (DistSl2.TensorProduct.map_isHom (Trivial.map_isHom _) DistSl2.IsHom.id)
  obtain ⟨q, hq, hn⟩ := DistSl2.TruncatedSymmetricAlgebra.c2_coinvariants_quot (R := K) (V := V) hp
  have hmk := DistSl2.TruncatedSymmetricAlgebra.mkDeg_isHom (R := K) (M := M) hS.ne_zero
    (fun _ => hS.choose_eq_zero)
  have hB1 := DistSl2.trivialTensorStd_hasWeightBound (R := K) (V := V) 1
  have hU := DistSl2.TruncatedSymmetricAlgebra.unipNilp_eq hS.ne_zero
    (fun _ => hS.choose_eq_zero) hB1
  have heU := DistSl2.unipNilp_conj_of_equiv hU (mapDegEquiv_intertwine p p
    (DistSl2.trivialTensorStdOneEquiv K V) (DistSl2.trivialTensorStdOneEquiv_one_add_unipNilp K V))
  let fH := cartierHMap K (.of_prime K p) (1 + D)
  let fF := frobTwistMap K p (1 + D)
  let eJ := DistSl2.trivialTensorJordanEquiv K V (b := 1) (by simp)
  refine ((hasLayerParity_iff_of_equiv (mapDegEquiv p eJ p)
      (DistSl2.unipNilp_conj_of_equiv hU (mapDegEquiv_intertwine p p eJ
        (DistSl2.trivialTensorJordanEquiv_one_add_unipNilp _)))
      (mapDegEquiv_intertwine p p _
        (DistSl2.trivialTensorJordanEquiv_rTensor _ (1 + D)))).symm.trans <|
    hasLayerParity_c2_of_coinvariants_quot (Q := ↥(homogeneousSubmodule K p M p)) hp hD hpar
      ⟨by simpa [mul_one] using hmk.hasWeightBound_of_surjective (mkDeg_surjective K p _ p)
            (DistSl2.SymmetricAlgebra.hasWeightBound hB1 p),
       by simpa [mul_one] using hmk.hasWeightParity_of_surjective (mkDeg_surjective K p _ p)
            (DistSl2.SymmetricAlgebra.hasWeightParity
              (DistSl2.trivialTensorStd_hasWeightParity 1) p),
       DistSl2.finrank_c2_layers_of_regularComulShear (isRegularComulShear K V hS) heU
         (DistSl2.TruncatedSymmetricAlgebra.weightSpaceEquivBidegree hS.ne_zero
           (fun _ => hS.choose_eq_zero))⟩
      hT (Retract.trivialOfBasis (Module.Basis.singleton Unit K))
      ⟨q, hq.1, hq.2.1, hq.2.2, hn (1 + D)⟩
      (eProd := mapDegEquiv p (DistSl2.trivialTensorStdOneEquiv K V) p)
      ⟨heU, mapDegEquiv_intertwine p p _ (DistSl2.trivialTensorStdOneEquiv_rTensor (1 + D))⟩
      (hxD := shearEnd_naturality K p (1 + D))
      (eTarget := bottomLayerSubTwoSplitting K (.of_prime K p) V) (fTarget := fH.prodMap fF)
      (bottomLayerSubTwoSplitting_natural K _ (1 + D))).trans ?_
  obtain ⟨eFrob, heFrob⟩ := exists_equiv_frobTwistMap_of_isNilpotent hS.ne_zero
    (fun _ => hS.choose_eq_zero) hD
  have hFrob : HasParity p (fF - 1) δ :=
    frobTwistMap_one_add_sub_one K hS.ne_zero (fun _ => hS.choose_eq_zero) D ▸
      (hasParity_iff_of_equiv eFrob heFrob).mpr hpar
  rw [show fH.prodMap fF - 1 = (fH - 1).prodMap (fF - 1) from LinearMap.ext fun ⟨_, _⟩ => rfl,
    hasParity_prodMap_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hFrob⟩⟩

open ExteriorAlgebra (exteriorFMap bottomLayerSubTwoEquiv bottomLayerSubTwoEquiv_natural) in
/-- Master `c = 2` layer-parity criterion for `⋀^p(V ⊗ J_2)` reducing to `exteriorFMap`. -/
theorem hasLayerParity_exterior_tensor_two_iff :
    HasLayerParity p (exteriorPower.map p ((JordanBlock.unip K 2).lTensor V) - 1)
        (exteriorPower.map p ((1 + D).rTensor (Fin 2 → K))) (δ + 1) ↔
      HasParity p (exteriorFMap K (1 + D) p - 1) δ := by
  let M := Trivial V ⊗[K] StandardModule K 1
  have hS : GradedAlgebra.IsShearExponent K p := .of_prime K p
  have hB1 := DistSl2.trivialTensorStd_hasWeightBound (R := K) (V := V) 1
  have hT := DistSl2.exteriorPower.map_isHom p
    (f := (Trivial.map K (1 + D)).rTensor (StandardModule K 1))
    (DistSl2.TensorProduct.map_isHom (Trivial.map_isHom (1 + D)) DistSl2.IsHom.id)
  have h2 : IsUnit (2 : K) := by
    simpa using Ring.isUnit_factorial_of_lt (R := K) (n := 2) (p := p)
      (lt_of_lt_of_le (by norm_num) (DistSl2.odd_prime_bounds hp).1)
  let eSign := (Representation.Coinvariants.tprodCharTwistEquiv
      (PiTensorProduct.reindexRepresentation K M (Fin p))
      (TauCeti.signLinearCharacter K (Fin p))).trans (exteriorPower.coinvariantsSignEquiv K M p h2)
  let eJ := DistSl2.trivialTensorJordanEquiv K V (b := 1) (by simp)
  let eP := DistSl2.trivialTensorStdOneEquiv K V
  have hU := DistSl2.exteriorPower.unipNilp_eq hB1 p
  have heU := DistSl2.unipNilp_conj_of_equiv hU (eF := exteriorPower.mapEquiv p eP)
    (fN := exteriorPower.map p (prodShear K V))
    (by simp [← exteriorPower.map_comp, eP, DistSl2.trivialTensorStdOneEquiv_one_add_unipNilp])
  exact (hasLayerParity_iff_of_equiv (exteriorPower.mapEquiv p eJ)
      (DistSl2.unipNilp_conj_of_equiv hU (eF := exteriorPower.mapEquiv p eJ)
        (fN := exteriorPower.map p ((JordanBlock.unip K 2).lTensor V))
        (by simp [← exteriorPower.map_comp, eJ, DistSl2.trivialTensorJordanEquiv_one_add_unipNilp]))
      (by simp [← exteriorPower.map_comp, eJ, DistSl2.trivialTensorJordanEquiv_rTensor])
    ).symm.trans <|
    hasLayerParity_c2_of_coinvariants_quot (Q := ↥(⋀[K]^p M)) hp hD hpar
      ⟨by simpa [mul_one] using DistSl2.exteriorPower.hasWeightBound hB1 p,
       by simpa [mul_one] using DistSl2.exteriorPower.hasWeightParity
            (DistSl2.trivialTensorStd_hasWeightParity (R := K) (V := V) 1) p,
       DistSl2.finrank_c2_layers_of_regularComulShear (ExteriorAlgebra.isRegularComulShear K V hS)
         heU (DistSl2.exteriorPower.weightSpaceEquivBidegree p)⟩
      hT (Retract.trivialOfBasis (Module.Basis.singleton Unit K))
      ⟨eSign.toLinearMap, eSign.surjective,
        (DistSl2.exteriorPower.coinvariantsSignEquiv_isHom p h2).comp
          (DistSl2.coinvariantsTprodCharTwistEquiv_isHom _
            (fun σ => DistSl2.PiTensorProduct.reindex_isHom σ) _),
        (LinearEquiv.ker eSign).le.trans bot_le, by
          rw [← LinearEquiv.comp_coe, comp_assoc,
            Representation.Coinvariants.tprodCharTwistEquiv_natural, ← comp_assoc]
          exact (congrArg (· ∘ₗ _) (exteriorPower.coinvariantsSignEquiv_natural p h2
            ((Trivial.map K (1 + D)).rTensor (StandardModule K 1)))).trans (comp_assoc _ _ _)⟩
      (eProd := exteriorPower.mapEquiv p eP)
      ⟨heU, by simp [← exteriorPower.map_comp, eP,
        DistSl2.trivialTensorStdOneEquiv_rTensor (1 + D)]⟩
      (hxD := ExteriorAlgebra.shearEnd_naturality K (1 + D) p)
      (eTarget := bottomLayerSubTwoEquiv K V hS) (fTarget := exteriorFMap K (1 + D) p)
      (bottomLayerSubTwoEquiv_natural K hS (1 + D))

end MasterC2Criteria

end Core
