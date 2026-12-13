/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.GradedCentered
import ForMathlib.LinearAlgebra.End.Layer
import ForMathlib.RepresentationTheory.SL2.DistModule

/-!
# `Dist(SL₂)`-Module Morphisms, Transport, Trivial Modules, Quotients, and Layers

Develops the ring-level (`[Ring R]`) functorial API for `DistSl2Module`:
* Unified `DistSl2.IsHom` closure (`of_mapsTo_weightSpace`, `mapsTo_weightSpace`, `id`, `comp`,
  `pow`, `symm`, `map_casimir`, `map_unipNilp`, weight-vanishing transfer).
* `DistSl2Module.ofLinearEquiv`, `DistSl2Module.trivial`, and the `Trivial V` wrapper.
* Quotient `M ⧸ S.toSubmodule`, `Submodule` lattice ops (`map`, `comap`, `submoduleOf`, `inf`,
  `sup`), `subquotientMap_isHom`, and functorial `DistSl2Module` structures on
  `Module.End.Layer N a b` and `Module.End.BottomLayer N k`.
-/

open scoped DirectSum

namespace DistSl2

variable {R M N P : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [DistSl2Module R M]
  [AddCommGroup N] [Module R N] [DistSl2Module R N]
  [AddCommGroup P] [Module R P] [DistSl2Module R P]

namespace IsHom

theorem of_mapsTo_weightSpace {f : M →ₗ[R] N}
    (hW : ∀ μ, ∀ v ∈ weightSpace R M μ, f v ∈ weightSpace R N μ)
    (hE : ∀ r, f ∘ₗ E R r = E R r ∘ₗ f) (hF : ∀ r, f ∘ₗ F R r = F R r ∘ₗ f) : IsHom R f :=
  ⟨map_weightProj_of_mapsTo_weightSpace hW, hE, hF⟩

theorem mapsTo_weightSpace {f : M →ₗ[R] N} (hf : IsHom R f) {μ : ℤ} {v : M}
    (hv : v ∈ weightSpace R M μ) : f v ∈ weightSpace R N μ := by
  have h := LinearMap.congr_fun (hf.map_weightProj μ) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, weightProj_apply_of_mem hv] at h
  exact h ▸ weightProj_mem μ (f v)

theorem id : IsHom R (LinearMap.id : M →ₗ[R] M) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem comp {g : N →ₗ[R] P} {f : M →ₗ[R] N} (hg : IsHom R g) (hf : IsHom R f) :
    IsHom R (g ∘ₗ f) :=
  ⟨fun μ => by
      rw [LinearMap.comp_assoc, hf.map_weightProj, ← LinearMap.comp_assoc, hg.map_weightProj,
        LinearMap.comp_assoc],
   fun r => by
      rw [LinearMap.comp_assoc, hf.map_E, ← LinearMap.comp_assoc, hg.map_E, LinearMap.comp_assoc],
   fun r => by
      rw [LinearMap.comp_assoc, hf.map_F, ← LinearMap.comp_assoc, hg.map_F, LinearMap.comp_assoc]⟩

theorem pow {T : Module.End R M} (hT : IsHom R T) (k : ℕ) : IsHom R (T ^ k) := by
  induction k with
  | zero => exact id
  | succ k ih =>
    rw [pow_succ']
    exact hT.comp ih

theorem sub {f g : M →ₗ[R] N} (hf : IsHom R f) (hg : IsHom R g) : IsHom R (f - g) :=
  ⟨fun μ => by rw [LinearMap.sub_comp, LinearMap.comp_sub, hf.map_weightProj, hg.map_weightProj],
   fun r => by rw [LinearMap.sub_comp, LinearMap.comp_sub, hf.map_E, hg.map_E],
   fun r => by rw [LinearMap.sub_comp, LinearMap.comp_sub, hf.map_F, hg.map_F]⟩

theorem smul {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DistSl2Module R M]
    [AddCommGroup N] [Module R N] [DistSl2Module R N] (r : R) {f : M →ₗ[R] N} (hf : IsHom R f) :
    IsHom R (r • f) :=
  ⟨fun μ => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.map_weightProj],
   fun k => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.map_E],
   fun k => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.map_F]⟩

theorem of_surjective_comp {Q Q' : Type*} [AddCommGroup Q] [Module R Q] [DistSl2Module R Q]
    [AddCommGroup Q'] [Module R Q'] [DistSl2Module R Q']
    {q : M →ₗ[R] Q} {q' : N →ₗ[R] Q'} {f : M →ₗ[R] N} {g : Q →ₗ[R] Q'}
    (hq : Function.Surjective q) (hqH : IsHom R q) (hq'H : IsHom R q')
    (hf : IsHom R f) (hcomm : g ∘ₗ q = q' ∘ₗ f) : IsHom R g := by
  have hstep {A : Module.End R M} {B : Module.End R N}
      {A' : Module.End R Q} {B' : Module.End R Q'}
      (hqA : q ∘ₗ A = A' ∘ₗ q) (hq'B : q' ∘ₗ B = B' ∘ₗ q') (hfAB : f ∘ₗ A = B ∘ₗ f) :
      g ∘ₗ A' = B' ∘ₗ g :=
    LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := hq y
      have h1 := LinearMap.congr_fun hqA x
      have h2 := LinearMap.congr_fun hcomm (A x)
      have h3 := LinearMap.congr_fun hfAB x
      have h4 := LinearMap.congr_fun hq'B (f x)
      have h5 := LinearMap.congr_fun hcomm x
      simp only [LinearMap.comp_apply] at h1 h2 h3 h4 h5 ⊢
      rw [← h1, h2, h3, h4, ← h5]
  exact ⟨fun μ => hstep (hqH.map_weightProj μ) (hq'H.map_weightProj μ) (hf.map_weightProj μ),
    fun r => hstep (hqH.map_E r) (hq'H.map_E r) (hf.map_E r),
    fun r => hstep (hqH.map_F r) (hq'H.map_F r) (hf.map_F r)⟩

theorem symm {e : M ≃ₗ[R] N} (he : IsHom R e.toLinearMap) : IsHom R e.symm.toLinearMap :=
  have h {A : Module.End R M} {B : Module.End R N} (hAB : e.toLinearMap ∘ₗ A = B ∘ₗ e.toLinearMap) :
      e.symm.toLinearMap ∘ₗ B = A ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun y => e.injective <| by
      simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hAB (e.symm y)).symm
  ⟨fun μ => h (he.map_weightProj μ), fun r => h (he.map_E r), fun r => h (he.map_F r)⟩

theorem map_casimir {f : M →ₗ[R] N} (hf : IsHom R f) :
    f ∘ₗ casimir R (M := M) = casimir R (M := N) ∘ₗ f :=
  linearMap_ext_of_weightSpace fun μ v hv => by
    simp only [LinearMap.comp_apply]
    rw [casimir_apply_of_mem hv, casimir_apply_of_mem (hf.mapsTo_weightSpace hv), map_add,
      map_zsmul, map_zsmul]
    have hE := LinearMap.congr_fun (hf.map_E 1) v
    have hF := LinearMap.congr_fun (hf.map_F 1) (E R 1 v)
    simp only [LinearMap.comp_apply] at hE hF
    rw [hF, hE]

theorem map_unipNilp {f : M →ₗ[R] N} (hf : IsHom R f) {B₁ B₂ : ℕ}
    (hB₁ : HasWeightBound R M B₁) (hB₂ : HasWeightBound R N B₂) :
    f ∘ₗ unipNilp R (M := M) = unipNilp R (M := N) ∘ₗ f := by
  have hm₁ : HasWeightBound R M (max B₁ B₂) :=
    fun μ hμ => hB₁ μ (lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left _ _)) hμ)
  have hm₂ : HasWeightBound R N (max B₁ B₂) :=
    fun μ hμ => hB₂ μ (lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right _ _)) hμ)
  rw [hm₁.unipNilp_eq_sum, hm₂.unipNilp_eq_sum]
  exact LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => LinearMap.congr_fun (hf.map_F r.succ) x

theorem weightSpace_eq_bot_of_injective {f : M →ₗ[R] N} (hf : IsHom R f)
    (hinj : Function.Injective f) {μ : ℤ} (hbot : weightSpace R N μ = ⊥) :
    weightSpace R M μ = ⊥ :=
  eq_bot_iff.mpr fun _ hv =>
    hinj (((_root_.Submodule.mem_bot R).mp (hbot ▸ hf.mapsTo_weightSpace hv)).trans
      (map_zero f).symm)

theorem weightSpace_eq_bot_of_surjective {f : M →ₗ[R] N} (hf : IsHom R f)
    (hsurj : Function.Surjective f) {μ : ℤ} (hbot : weightSpace R M μ = ⊥) :
    weightSpace R N μ = ⊥ :=
  eq_bot_iff.mpr fun y hy => by
    obtain ⟨x, rfl⟩ := hsurj y
    have h0 : weightProj R μ x = 0 := (_root_.Submodule.mem_bot R).mp (hbot ▸ weightProj_mem μ x)
    have hp := LinearMap.congr_fun (hf.map_weightProj μ) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h0, map_zero, weightProj_apply_of_mem hy] at hp
    exact hp.symm

theorem hasWeightBound_of_surjective {f : M →ₗ[R] N} (hf : IsHom R f)
    (hsurj : Function.Surjective f) {B : ℕ} (hB : HasWeightBound R M B) :
    HasWeightBound R N B :=
  fun _ hμ => hf.weightSpace_eq_bot_of_surjective hsurj (hB _ hμ)

theorem hasWeightParity_of_surjective {f : M →ₗ[R] N} (hf : IsHom R f)
    (hsurj : Function.Surjective f) {c : ℤ} (hpar : HasWeightParity R M c) :
    HasWeightParity R N c :=
  fun _ hμ => hf.weightSpace_eq_bot_of_surjective hsurj (hpar _ hμ)

/-- Every `Dist(SL₂)`-endomorphism restricts to a direct-summand retract on each weight space. -/
noncomputable def weightSpaceRetract {T : Module.End R M} (hT : IsHom R T) (μ : ℤ) :
    Module.End.SemilinearRetract (σ := RingHom.id R) (σ' := RingHom.id R)
      (T.restrict (p := weightSpace R M μ) fun _ hv => hT.mapsTo_weightSpace hv) T where
  i := (weightSpace R M μ).subtype
  r := (weightProj R μ).codRestrict (weightSpace R M μ) (weightProj_mem μ)
  intertwine_i := rfl
  intertwine_r := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (hT.map_weightProj μ) x).symm
  retract := LinearMap.ext fun v => Subtype.ext (weightProj_apply_of_mem v.2)

end IsHom

theorem unipNilp_eq_of_surjective {q : M →ₗ[R] N} (hq : Function.Surjective q)
    (hqH : IsHom R q) {B : ℕ} (hB : HasWeightBound R M B) {g : Module.End R N}
    (hg : g ∘ₗ q = q ∘ₗ (1 + unipNilp R (M := M))) :
    unipNilp R (M := N) = g - 1 := by
  have hB' := hqH.hasWeightBound_of_surjective hq hB
  refine eq_sub_of_add_eq' <| LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := hq y
  have h1 := LinearMap.congr_fun (hqH.map_unipNilp hB hB') x
  have h2 := LinearMap.congr_fun hg x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.one_apply, map_add] at h1 h2 ⊢
  rw [← h1, ← h2]

/-- Transport a `DistSl2Module` structure across a linear equivalence `e : M' ≃ₗ[R] N`. -/
@[instance_reducible]
noncomputable def DistSl2Module.ofLinearEquiv {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M' ≃ₗ[R] N) : DistSl2Module R M' where
  weightSpace μ := (DistSl2.weightSpace R N μ).comap e.toLinearMap
  weightSpace_isInternal := by
    convert isInternal_extendByBot Function.injective_id e.symm
      (DistSl2Module.weightSpace_isInternal (R := R) (M := N)) using 1
    exact funext fun μ => by
      simp only [id_eq, iSup_iSup_eq_left]
      exact _root_.Submodule.comap_equiv_eq_map_symm e (DistSl2.weightSpace R N μ)
  E r := e.symm.toLinearMap ∘ₗ DistSl2.E R r ∘ₗ e.toLinearMap
  F r := e.symm.toLinearMap ∘ₗ DistSl2.F R r ∘ₗ e.toLinearMap
  E_zero := LinearMap.ext fun x => by simp
  F_zero := LinearMap.ext fun x => by simp
  E_mul a b := LinearMap.ext fun x => by
    simpa [Module.End.mul_apply, map_nsmul] using
      congrArg e.symm (LinearMap.congr_fun (DistSl2Module.E_mul (R := R) (M := N) a b) (e x))
  F_mul a b := LinearMap.ext fun x => by
    simpa [Module.End.mul_apply, map_nsmul] using
      congrArg e.symm (LinearMap.congr_fun (DistSl2Module.F_mul (R := R) (M := N) a b) (e x))
  E_mapsTo r μ v hv := by
    rw [_root_.Submodule.mem_comap]
    simpa using DistSl2Module.E_mapsTo (R := R) r μ (e v) hv
  F_mapsTo r μ v hv := by
    rw [_root_.Submodule.mem_comap]
    simpa using DistSl2Module.F_mapsTo (R := R) r μ (e v) hv
  E_F_comm a b μ v hv := e.injective <| by
    change e (e.symm (DistSl2.E R a (e (e.symm (DistSl2.F R b (e v)))))) = _
    simp only [e.apply_symm_apply, map_sum, map_zsmul]
    exact (DistSl2Module.E_F_comm a b μ (e v) hv).trans (Finset.sum_congr rfl fun j _ => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply])

theorem DistSl2Module.ofLinearEquiv_isHom {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M' ≃ₗ[R] N) :
    letI := DistSl2Module.ofLinearEquiv e
    IsHom R e.toLinearMap := by
  let _ : DistSl2Module R M' := DistSl2Module.ofLinearEquiv e
  refine IsHom.of_mapsTo_weightSpace (fun _ _ hv => hv)
    (fun r => LinearMap.ext fun x => ?_) (fun r => LinearMap.ext fun x => ?_)
  · exact e.apply_symm_apply (DistSl2.E R r (e x))
  · exact e.apply_symm_apply (DistSl2.F R r (e x))

/-- Trivial `DistSl2Module` structure on any `R`-module (weight `0`, `E 0 = F 0 = 1`). -/
@[instance_reducible]
def DistSl2Module.trivial (R V : Type*) [Ring R] [AddCommGroup V] [Module R V] :
    DistSl2Module R V where
  weightSpace μ := if μ = 0 then ⊤ else ⊥
  weightSpace_isInternal :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_def.mpr fun μ => by
          by_cases hμ : μ = 0
          · subst hμ
            rw [ite_eq_left rfl, disjoint_iff, top_inf_eq]
            exact eq_bot_iff.mpr (iSup₂_le fun ν (hν : ν ≠ 0) => by simp [hν])
          · simp [hμ],
        eq_top_iff.mpr fun _ _ => _root_.Submodule.mem_iSup_of_mem 0 (by simp)⟩
  E r := if r = 0 then 1 else 0
  F r := if r = 0 then 1 else 0
  E_zero := rfl
  F_zero := rfl
  E_mul a b := Nat.casesOn a (by simp) fun _ => by simp
  F_mul a b := Nat.casesOn a (by simp) fun _ => by simp
  E_mapsTo r _ _ hv := Nat.casesOn r (by simpa using hv) fun _ => by simp
  F_mapsTo r _ _ hv := Nat.casesOn r (by simpa using hv) fun _ => by simp
  E_F_comm a b μ v hv := by
    by_cases hμ : μ = 0
    · subst hμ
      cases a <;> cases b
      · simp
      · simp
      · simp
      · rename_i a b
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, LinearMap.zero_apply]
        refine (Finset.sum_eq_zero fun j hj => ?_).symm
        have hle := Finset.mem_range.mp hj
        split_ifs with h1 h2
        · rw [show b = a by omega, show j = a + 1 by omega]
          simp
        · simp
        · simp
        · simp
    · simp only [hμ, ↓reduceIte, _root_.Submodule.mem_bot] at hv
      subst hv
      simp

/-- Type wrapper carrying the trivial `Dist(SL₂)`-module structure without typeclass diamonds. -/
def Trivial (V : Type*) : Type _ := V

namespace Trivial

variable {V : Type*} [AddCommGroup V] [Module R V]

instance : AddCommGroup (Trivial V) := inferInstanceAs (AddCommGroup V)

instance : Module R (Trivial V) := inferInstanceAs (Module R V)

instance [Module.Finite R V] : Module.Finite R (Trivial V) := inferInstanceAs (Module.Finite R V)

/-- Underlying linear equivalence `V ≃ₗ[R] Trivial V`. -/
def equiv (R V : Type*) [Ring R] [AddCommGroup V] [Module R V] : V ≃ₗ[R] Trivial V :=
  LinearEquiv.refl R V

instance instDistSl2Module : DistSl2Module R (Trivial V) := DistSl2Module.trivial R (Trivial V)

theorem weightSpace_eq_bot {μ : ℤ} (hμ : μ ≠ 0) : weightSpace R (Trivial V) μ = ⊥ :=
  ite_eq_right hμ

theorem hasWeightBound : HasWeightBound R (Trivial V) 0 :=
  fun _ hμ => weightSpace_eq_bot (abs_pos.mp (by simpa using hμ))

theorem hasWeightParity : HasWeightParity R (Trivial V) 0 :=
  fun _ hμ => weightSpace_eq_bot (by omega)

end Trivial

namespace Submodule

theorem subtype_isHom (S : Submodule R M) : IsHom R (M := S) S.toSubmodule.subtype :=
  ⟨fun μ => LinearMap.ext (S.coe_weightProj μ), fun _ => rfl, fun _ => rfl⟩

/-- Quotient `DistSl2Module` structure on `M ⧸ S.toSubmodule`. -/
instance instDistSl2ModuleQuotient (S : Submodule R M) :
    DistSl2Module R (M ⧸ S.toSubmodule) :=
  have hzero : ∀ {T : Module.End R M} (hS : ∀ x ∈ S.toSubmodule, T x ∈ S.toSubmodule),
      T = 1 → S.toSubmodule.mapQ S.toSubmodule T hS = 1 :=
    fun _ hT => LinearMap.ext fun z => _root_.Submodule.Quotient.induction_on _ z fun x =>
      congrArg S.toSubmodule.mkQ (LinearMap.congr_fun hT x)
  have hmul : ∀ {T : ℕ → Module.End R M} (hS : ∀ r, ∀ x ∈ S.toSubmodule, T r x ∈ S.toSubmodule),
      (∀ a b, T a * T b = ((a + b).choose a) • T (a + b)) → ∀ a b,
        S.toSubmodule.mapQ S.toSubmodule (T a) (hS a) *
          S.toSubmodule.mapQ S.toSubmodule (T b) (hS b) =
        ((a + b).choose a) • S.toSubmodule.mapQ S.toSubmodule (T (a + b)) (hS (a + b)) :=
    fun _ hT a b => LinearMap.ext fun z => _root_.Submodule.Quotient.induction_on _ z fun x =>
      (congrArg S.toSubmodule.mkQ (LinearMap.congr_fun (hT a b) x)).trans (map_nsmul _ _ _)
  { weightSpace := fun μ => (weightSpace R M μ).map S.toSubmodule.mkQ
    weightSpace_isInternal := by
      classical
      refine (DistSl2Module.weightSpace_isInternal (R := R) (M := M)).map_of_surjective
        S.toSubmodule.mkQ_surjective ?_
      rw [_root_.Submodule.ker_mkQ]
      refine le_antisymm (iSup_le fun _ => inf_le_left) fun x hx => ?_
      rw [← sum_support_weightProj (R := R) x]
      exact _root_.Submodule.sum_mem _ fun μ _ =>
        _root_.Submodule.mem_iSup_of_mem μ ⟨S.weightProj_mem μ x hx, DistSl2.weightProj_mem μ x⟩
    E := fun r => S.toSubmodule.mapQ S.toSubmodule (E R r) (S.E_mem r)
    F := fun r => S.toSubmodule.mapQ S.toSubmodule (F R r) (S.F_mem r)
    E_zero := hzero (S.E_mem 0) DistSl2Module.E_zero
    F_zero := hzero (S.F_mem 0) DistSl2Module.F_zero
    E_mul := hmul S.E_mem DistSl2Module.E_mul
    F_mul := hmul S.F_mem DistSl2Module.F_mul
    E_mapsTo := fun r μ _ ⟨v, hv, h⟩ => ⟨E R r v, DistSl2Module.E_mapsTo r μ v hv, h ▸ rfl⟩
    F_mapsTo := fun r μ _ ⟨v, hv, h⟩ => ⟨F R r v, DistSl2Module.F_mapsTo r μ v hv, h ▸ rfl⟩
    E_F_comm := fun a b μ _ ⟨v, hv, h⟩ => h ▸
      (congrArg S.toSubmodule.mkQ (DistSl2Module.E_F_comm a b μ v hv)).trans (by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => map_zsmul _ _ _) }

theorem mkQ_isHom (S : Submodule R M) : IsHom R S.toSubmodule.mkQ :=
  IsHom.of_mapsTo_weightSpace (fun _ v hv => ⟨v, hv, rfl⟩) (fun _ => rfl) (fun _ => rfl)

/-- Image of a `DistSl2.Submodule` under an equivariant linear map. -/
def map {f : M →ₗ[R] N} (hf : IsHom R f) (S : Submodule R M) : Submodule R N :=
  ⟨S.toSubmodule.map f,
    fun μ _ ⟨x, hx, h⟩ => ⟨weightProj R μ x, S.weightProj_mem μ x hx,
      (LinearMap.congr_fun (hf.map_weightProj μ) x).trans (congrArg (weightProj R μ) h)⟩,
    fun r _ ⟨x, hx, h⟩ => ⟨E R r x, S.E_mem r x hx,
      (LinearMap.congr_fun (hf.map_E r) x).trans (congrArg (E R r) h)⟩,
    fun r _ ⟨x, hx, h⟩ => ⟨F R r x, S.F_mem r x hx,
      (LinearMap.congr_fun (hf.map_F r) x).trans (congrArg (F R r) h)⟩⟩

/-- Preimage of a `DistSl2.Submodule` under an equivariant linear map. -/
def comap {f : M →ₗ[R] N} (hf : IsHom R f) (S : Submodule R N) : Submodule R M :=
  ⟨S.toSubmodule.comap f,
    fun μ x hx => by
      rw [_root_.Submodule.mem_comap, ← LinearMap.comp_apply, hf.map_weightProj]
      exact S.weightProj_mem μ (f x) hx,
    fun r x hx => by
      rw [_root_.Submodule.mem_comap, ← LinearMap.comp_apply, hf.map_E]
      exact S.E_mem r (f x) hx,
    fun r x hx => by
      rw [_root_.Submodule.mem_comap, ← LinearMap.comp_apply, hf.map_F]
      exact S.F_mem r (f x) hx⟩

/-- Pullback `Q.submoduleOf P` of `DistSl2.Submodule`s via `P.subtype_isHom`. -/
def submoduleOf (Q P : Submodule R M) : Submodule R P := Q.comap P.subtype_isHom

instance instInf : Min (Submodule R M) where
  min S₁ S₂ := ⟨S₁.toSubmodule ⊓ S₂.toSubmodule,
    fun μ x hx => ⟨S₁.weightProj_mem μ x hx.1, S₂.weightProj_mem μ x hx.2⟩,
    fun r x hx => ⟨S₁.E_mem r x hx.1, S₂.E_mem r x hx.2⟩,
    fun r x hx => ⟨S₁.F_mem r x hx.1, S₂.F_mem r x hx.2⟩⟩

instance instSup : Max (Submodule R M) where
  max S₁ S₂ :=
    have hsup {A : Module.End R M}
        (h₁ : ∀ x ∈ S₁.toSubmodule, A x ∈ S₁.toSubmodule)
        (h₂ : ∀ x ∈ S₂.toSubmodule, A x ∈ S₂.toSubmodule)
        {x : M} (hx : x ∈ S₁.toSubmodule ⊔ S₂.toSubmodule) :
        A x ∈ S₁.toSubmodule ⊔ S₂.toSubmodule := by
      rcases _root_.Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [map_add]
      exact _root_.Submodule.add_mem_sup (h₁ x₁ hx₁) (h₂ x₂ hx₂)
    ⟨S₁.toSubmodule ⊔ S₂.toSubmodule,
      fun μ _ => hsup (S₁.weightProj_mem μ) (S₂.weightProj_mem μ),
      fun r _ => hsup (S₁.E_mem r) (S₂.E_mem r),
      fun r _ => hsup (S₁.F_mem r) (S₂.F_mem r)⟩

theorem subquotientMap_isHom {f : M →ₗ[R] N} (hf : IsHom R f)
    {P Q : Submodule R M} {P' Q' : Submodule R N}
    (hp : P.toSubmodule ≤ P'.toSubmodule.comap f)
    (hq : P.toSubmodule ⊓ Q.toSubmodule ≤ Q'.toSubmodule.comap f) :
    letI : DistSl2Module R (↥P.toSubmodule ⧸ Q.toSubmodule.submoduleOf P.toSubmodule) :=
      instDistSl2ModuleQuotient (Q.submoduleOf P)
    letI : DistSl2Module R (↥P'.toSubmodule ⧸ Q'.toSubmodule.submoduleOf P'.toSubmodule) :=
      instDistSl2ModuleQuotient (Q'.submoduleOf P')
    IsHom R (_root_.Submodule.subquotientMap f hp hq) :=
  let _ : DistSl2Module R (↥P.toSubmodule ⧸ Q.toSubmodule.submoduleOf P.toSubmodule) :=
    instDistSl2ModuleQuotient (Q.submoduleOf P)
  let _ : DistSl2Module R (↥P'.toSubmodule ⧸ Q'.toSubmodule.submoduleOf P'.toSubmodule) :=
    instDistSl2ModuleQuotient (Q'.submoduleOf P')
  IsHom.of_mapsTo_weightSpace
    (fun _ _ ⟨⟨x, hxp⟩, hxW, hq'⟩ =>
      ⟨⟨f x, hp hxp⟩, hf.mapsTo_weightSpace hxW, hq' ▸ rfl⟩)
    (fun r => LinearMap.ext fun z => _root_.Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ =>
      congrArg _root_.Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (hf.map_E r) x)))
    (fun r => LinearMap.ext fun z => _root_.Submodule.Quotient.induction_on _ z fun ⟨x, _⟩ =>
      congrArg _root_.Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (hf.map_F r) x)))

theorem subquotient_hasWeightBound (P Q : Submodule R M) {B : ℕ} (hB : HasWeightBound R M B) :
    HasWeightBound R (↥P ⧸ (Q.submoduleOf P).toSubmodule) B :=
  (Q.submoduleOf P).mkQ_isHom.hasWeightBound_of_surjective (_root_.Submodule.mkQ_surjective _)
    (P.hasWeightBound hB)

theorem subquotient_hasWeightParity (P Q : Submodule R M) {c : ℤ} (hpar : HasWeightParity R M c) :
    HasWeightParity R (↥P ⧸ (Q.submoduleOf P).toSubmodule) c :=
  (Q.submoduleOf P).mkQ_isHom.hasWeightParity_of_surjective (_root_.Submodule.mkQ_surjective _)
    (P.hasWeightParity hpar)

theorem subquotient_unipNilp_eq (P Q : Submodule R M) {B : ℕ} (hB : HasWeightBound R M B) :
    unipNilp R (M := ↥P ⧸ (Q.submoduleOf P).toSubmodule) =
      _root_.Submodule.subquotientMap (unipNilp R (M := M)) (fun _ hx => P.unipNilp_mem hB hx)
        (fun _ hx => Q.unipNilp_mem hB hx.2) :=
  LinearMap.ext fun z => _root_.Submodule.Quotient.induction_on _ z fun ⟨x, hx⟩ => by
    have hq := LinearMap.congr_fun
      ((Q.submoduleOf P).mkQ_isHom.map_unipNilp (P.hasWeightBound hB)
        (subquotient_hasWeightBound P Q hB)) ⟨x, hx⟩
    simp only [LinearMap.comp_apply, P.unipNilp_eq_restrict hB] at hq
    exact hq.symm

/-- Build a `DistSl2.Submodule` on `Submodule.span R S` from invariance on generators `S`. -/
def ofSpan (S : Set M)
    (hW : ∀ μ, ∀ x ∈ S, weightProj R μ x ∈ _root_.Submodule.span R S)
    (hE : ∀ r, ∀ x ∈ S, E R r x ∈ _root_.Submodule.span R S)
    (hF : ∀ r, ∀ x ∈ S, F R r x ∈ _root_.Submodule.span R S) : Submodule R M :=
  have hmem {A : Module.End R M} (hA : ∀ x ∈ S, A x ∈ _root_.Submodule.span R S) {x : M}
      (hx : x ∈ _root_.Submodule.span R S) : A x ∈ _root_.Submodule.span R S :=
    (_root_.Submodule.map_le_iff_le_comap (f := A)
      (p := _root_.Submodule.span R S) (q := _root_.Submodule.span R S)).mpr
      (_root_.Submodule.span_le.mpr fun _ hy => hA _ hy) ⟨x, hx, rfl⟩
  ⟨_root_.Submodule.span R S, fun μ _ => hmem (hW μ), fun r _ => hmem (hE r),
    fun r _ => hmem (hF r)⟩

end Submodule

section SurjectiveModule

variable {Q : Type*} [AddCommGroup Q] [Module R Q]
  {q : M →ₗ[R] Q} (hq : Function.Surjective q) (S : Submodule R M)
  (hker : S.toSubmodule = LinearMap.ker q)

/-- Transport a `DistSl2Module` structure onto a surjective quotient `q : M →ₗ[R] Q` whose kernel
is a `DistSl2.Submodule R M`. -/
@[instance_reducible]
noncomputable def DistSl2Module.ofSurjective : DistSl2Module R Q :=
  DistSl2Module.ofLinearEquiv
    ((_root_.Submodule.quotEquivOfEq _ _ hker).trans (q.quotKerEquivOfSurjective hq)).symm

theorem DistSl2Module.ofSurjective_isHom :
    letI := DistSl2Module.ofSurjective hq S hker
    IsHom R q := by
  let _ : DistSl2Module R Q := DistSl2Module.ofSurjective hq S hker
  let e := ((_root_.Submodule.quotEquivOfEq _ _ hker).trans (q.quotKerEquivOfSurjective hq)).symm
  have h := (DistSl2Module.ofLinearEquiv_isHom e).symm.comp S.mkQ_isHom
  have hq' : e.symm.toLinearMap ∘ₗ S.toSubmodule.mkQ = q := LinearMap.ext fun _ => rfl
  exact ⟨fun μ => by simpa only [hq'] using h.map_weightProj μ,
    fun r => by simpa only [hq'] using h.map_E r,
    fun r => by simpa only [hq'] using h.map_F r⟩

end SurjectiveModule

/-- Functorial `DistSl2Module` on `Module.End.Layer N a b` for any `IsHom R N`. -/
@[instance_reducible]
def IsHom.distSl2ModuleLayer {N : Module.End R M} (hN : IsHom R N) (a b : ℕ) :
    DistSl2Module R (Module.End.Layer N a b) :=
  Submodule.instDistSl2ModuleQuotient
    ((Submodule.ker (hN.pow a) ⊔ Submodule.range (hN.pow (b + 1))).submoduleOf
      (Submodule.ker (hN.pow (a + 1)) ⊓ Submodule.range (hN.pow b)))

/-- Functorial `DistSl2Module` on `Module.End.BottomLayer N k` for any `IsHom R N`. -/
@[instance_reducible]
def IsHom.distSl2ModuleBottomLayer {N : Module.End R M} (hN : IsHom R N) (k : ℕ) :
    DistSl2Module R (Module.End.BottomLayer N k) :=
  Submodule.instDistSl2ModuleQuotient
    ((Submodule.ker hN ⊓ Submodule.range (hN.pow (k + 1))).submoduleOf
      (Submodule.ker hN ⊓ Submodule.range (hN.pow k)))

theorem IsHom.bottomLayer_unipNilp_eq_map {N : Module.End R M} (hN : IsHom R N) (k : ℕ) {B : ℕ}
    (hB : HasWeightBound R M B) :
    letI := hN.distSl2ModuleBottomLayer k
    unipNilp R (M := Module.End.BottomLayer N k) =
      Module.End.BottomLayer.map (hN.map_unipNilp hB hB).symm k :=
  Submodule.subquotient_unipNilp_eq
    (Submodule.ker hN ⊓ Submodule.range (hN.pow k))
    (Submodule.ker hN ⊓ Submodule.range (hN.pow (k + 1))) hB

end DistSl2
