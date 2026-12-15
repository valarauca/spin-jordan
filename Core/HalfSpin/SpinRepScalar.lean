/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.HalfSpin.GradingBridge
import ForMathlib.LinearAlgebra.End.DualLayer
import ForMathlib.LinearAlgebra.ExteriorAlgebra.PoincareDuality

/-!
# Polarization-General Chevalley Invariance and Scalar Spin Action

Thin `Core` client of `ForMathlib.LinearAlgebra.End.DualLayer`,
`ForMathlib.LinearAlgebra.ExteriorAlgebra.PoincareDuality`, and `Core.HalfSpin.GradingBridge`:
* `Core.HalfSpin.chevalleyForm_spinAction` and `Core.HalfSpin.chevalleyForm_spinRep`: adjointness
  and `spinGroup Q`-invariance of the parity-unified `⋀[R]^n P.W`-valued Chevalley form over any
  `[CommRing R]` (no `[Invertible 2]`), for BOTH even (`P.line = ⊥`) and odd (`P.line ≠ ⊥`)
  polarizations `P : TauCeti.SpinPolarizationData Q`, whenever `[Subsingleton ↥(⋀[R]^(n + 1) P.W)]`.
* `Core.HalfSpin.spinRep_eq_smul_exteriorAlgebra_map`: over any `[CommRing R] [Invertible (2 : R)]`,
  arbitrary (even or odd) polarization `P`, and `[Module.Free R P.W] [Module.Finite R P.W]` (no
  `[Field K]` or `[Module.Finite R V]`), any `u : spinGroup Q` stabilizing both `P.W` and `P.W'`
  acts on `ExteriorAlgebra R P.W` as `c • ExteriorAlgebra.map (spinVectorActionW P u hW)` with
  `c ^ 2 * LinearMap.det (spinVectorActionW P u hW) = 1`.
* `Core.HalfSpin.spinRep_eq_smul_exteriorAlgebra_map_of_isNilpotent`: under `[NoZeroDivisors R]`
  and `IsNilpotent (spinVectorActionW P u hW - 1)`, refines the scalar to `c = 1 ∨ c = -1` with
  `IsNilpotent (TauCeti.spinRep Q P u - 1) ↔ c = 1` (covering rank-`0` `P.W` and `Subsingleton R`
  boundaries consistently).
* `Core.HalfSpin.line_map_le_of_stabilizes` and `Core.HalfSpin.blockCount_of_stabilizes_both`:
  characteristic-free (`[Field K]`, no `[Invertible (2 : K)]`) automatic `P.line`-stabilization and
  unified even/odd polarization Jordan block-count decomposition
  `blockCount (g - 1) c = 2 * blockCount (g|_{P.W} - 1) c + blockCount (g|_{P.line} - 1) c`
  for any polar-preserving `g : Module.End K V` stabilizing `P.W` and `P.W'`.
-/

open LinearMap Module Module.End

namespace Core.HalfSpin

section ChevalleyInvariance

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} (P : TauCeti.SpinPolarizationData Q)

/-- Adjointness of `TauCeti.spinAction Q P` with respect to the parity-unified Chevalley form
`ExteriorAlgebra.chevalleyForm R P.W n` over any `[CommRing R]` (no `[Invertible 2]`) and any
polarization `P` (both even `P.line = ⊥` and odd `P.line ≠ ⊥`), assuming
`[Subsingleton ↥(⋀[R]^(n + 1) P.W)]`. -/
theorem chevalleyForm_spinAction (n : ℕ) [Subsingleton ↥(⋀[R]^(n + 1) P.W)]
    (a : CliffordAlgebra Q) (s t : ExteriorAlgebra R P.W) :
    ExteriorAlgebra.chevalleyForm R P.W n (TauCeti.spinAction Q P a s) t =
      ExteriorAlgebra.chevalleyForm R P.W n s
        (TauCeti.spinAction Q P (CliffordAlgebra.chevalleyAnti Q n a) t) := by
  have hv : ∀ (v : V) (x y : ExteriorAlgebra R P.W),
      ExteriorAlgebra.chevalleyForm R P.W n (TauCeti.spinAction Q P (CliffordAlgebra.ι Q v) x) y =
        (-1 : R) ^ n •
          ExteriorAlgebra.chevalleyForm R P.W n x
            (TauCeti.spinAction Q P (CliffordAlgebra.ι Q v) y) := fun v x y => by
    obtain ⟨⟨⟨w, w'⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
    rw [P.decompositionEquiv_apply, map_add, map_add, map_add, map_add]
    simp only [LinearMap.add_apply, map_add, smul_add, TauCeti.spinAction_ι_wedge,
      TauCeti.spinAction_ι_contract, TauCeti.spinAction_ι_lineOperator]
    rw [ExteriorAlgebra.chevalleyForm_ι_mul, ExteriorAlgebra.chevalleyForm_contractLeft,
      map_smul, LinearMap.smul_apply, ExteriorAlgebra.chevalleyForm_involute_left, map_smul,
      smul_comm]
  induction a using CliffordAlgebra.left_induction generalizing s t with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one, CliffordAlgebra.chevalleyAnti_one]
  | add x y hx hy =>
    simp [map_add, hx, hy]
  | ι_mul x v hx =>
    rw [map_mul, Module.End.mul_apply, hv v, hx, CliffordAlgebra.chevalleyAnti_mul,
      CliffordAlgebra.chevalleyAnti_ι, map_mul, map_smul, Module.End.mul_apply,
      LinearMap.smul_apply, map_smul, map_smul]

/-- `spinGroup Q`-invariance of `ExteriorAlgebra.chevalleyForm R P.W n` over any `[CommRing R]`
(no `[Invertible 2]`) and any even or odd polarization `P`, under
`[Subsingleton ↥(⋀[R]^(n + 1) P.W)]`. -/
theorem chevalleyForm_spinRep (n : ℕ) [Subsingleton ↥(⋀[R]^(n + 1) P.W)]
    (u : spinGroup Q) (s t : ExteriorAlgebra R P.W) :
    ExteriorAlgebra.chevalleyForm R P.W n (TauCeti.spinRep Q P u s) (TauCeti.spinRep Q P u t) =
      ExteriorAlgebra.chevalleyForm R P.W n s t := by
  rw [TauCeti.spinRep_apply, chevalleyForm_spinAction,
    ← Module.End.mul_apply, ← map_mul,
    CliffordAlgebra.chevalleyAnti_eq_star_of_involute_eq Q (spinGroup.involute_eq u.2),
    spinGroup.star_mul_self_of_mem u.2, map_one, Module.End.one_apply]

end ChevalleyInvariance

section ScalarAction

variable {R V : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} (P : TauCeti.SpinPolarizationData Q)
  [Module.Free R P.W] [Module.Finite R P.W]

/-- Over any `[CommRing R] [Invertible (2 : R)]`, arbitrary (even or odd) polarization `P`, and
finite free Lagrangian `P.W`, any `u : spinGroup Q` stabilizing both `P.W` and `P.W'` acts on
`ExteriorAlgebra R P.W` as `c • ExteriorAlgebra.map (spinVectorActionW P u hW)` with
`c ^ 2 * LinearMap.det (spinVectorActionW P u hW) = 1`. Holds uniformly at boundary cases
`Module.finrank R P.W = 0` (where both `c = 1` and `c = -1` occur) and `Subsingleton R`. -/
theorem spinRep_eq_smul_exteriorAlgebra_map (u : spinGroup Q)
    (hW : P.W.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W)
    (hW' : P.W'.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W') :
    ∃ c : R,
      TauCeti.spinRep Q P u =
        c • (ExteriorAlgebra.map (spinVectorActionW P u hW)).toLinearMap ∧
      c ^ 2 * LinearMap.det (spinVectorActionW P u hW) = 1 := by
  let g := CliffordAlgebra.spinVectorAction Q u
  let gW : Module.End R P.W := spinVectorActionW P u hW
  let gW' : Module.End R P.W' := g.toLinearMap.restrict fun y hy => hW' ⟨y, hy, rfl⟩
  let Φ : Module.End R (Module.Dual R P.W) :=
    P.pairingEquiv.toLinearMap ∘ₗ gW' ∘ₗ P.pairingEquiv.symm.toLinearMap
  have hpolar : ∀ a b : V, QuadraticMap.polar Q (g a) (g b) = QuadraticMap.polar Q a b := by
    intro a b
    simp [QuadraticMap.polar, ← map_add, g, CliffordAlgebra.spinVectorAction_map_app]
  have hcomp : gW.dualMap ∘ₗ Φ = LinearMap.id := LinearMap.ext fun φ => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, LinearMap.id_apply, Φ,
      LinearEquiv.coe_toLinearMap, P.pairingEquiv_apply]
    change QuadraticMap.polar Q (g (x : V)) (g (P.pairingEquiv.symm φ : V)) = φ x
    rw [hpolar, ← P.pairingEquiv_apply, P.pairingEquiv.apply_symm_apply]
  have hΦ_unit : IsUnit Φ := (LinearMap.isUnit_iff_isUnit_det Φ).mpr <|
    isUnit_iff_exists_inv.mpr ⟨LinearMap.det gW.dualMap, by
      rw [mul_comm, ← LinearMap.det_comp, hcomp, LinearMap.det_id]⟩
  let Φinv : Module.End R (Module.Dual R P.W) := ↑hΦ_unit.unit⁻¹
  have hvac_kill : ∀ φ : Module.Dual R P.W,
      CliffordAlgebra.contractLeft φ (TauCeti.spinRep Q P u 1) = 0 := fun φ => by
    let y : P.W' := P.pairingEquiv.symm (Φinv φ)
    have hgy : g (y : V) = (P.pairingEquiv.symm φ : V) := by
      have hΦy : Φ (Φinv φ) = φ := by
        rw [← Module.End.mul_apply, ← hΦ_unit.unit_spec,
          show (hΦ_unit.unit : Module.End R (Module.Dual R P.W)) * Φinv = 1 from
            hΦ_unit.unit.mul_inv, Module.End.one_apply]
      have hW'y : gW' y = P.pairingEquiv.symm φ := P.pairingEquiv.injective <| by
        simpa [Φ, y] using hΦy
      exact congrArg Subtype.val hW'y
    have hmul : (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q (y : V) =
        CliffordAlgebra.ι Q (P.pairingEquiv.symm φ : V) * (u : CliffordAlgebra Q) :=
      (spinGroup_mul_ι u (y : V)).trans (by rw [hgy])
    have hact := congrArg (fun a : CliffordAlgebra Q => TauCeti.spinAction Q P a 1) hmul
    simp only [map_mul, Module.End.mul_apply, TauCeti.spinAction_ι_contract,
      CliffordAlgebra.contractLeft_one, map_zero, P.pairingEquiv.apply_symm_apply,
      ← TauCeti.spinRep_apply] at hact
    exact hact.symm
  obtain ⟨c, hc⟩ := ExteriorAlgebra.mem_range_algebraMap_of_contractLeft_eq_zero hvac_kill
  have hact : TauCeti.spinRep Q P u = c • (ExteriorAlgebra.map gW).toLinearMap :=
    LinearMap.ext fun a => by
      have h := spinRep_mul_of_stabilizes P u hW a 1
      rw [mul_one, ← hc, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at h
      exact h
  refine ⟨c, hact, ?_⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have : StrongRankCondition R := commRing_strongRankCondition R
    let n : ℕ := Module.finrank R P.W
    have : Subsingleton ↥(⋀[R]^(n + 1) P.W) :=
      exteriorPower.subsingleton_of_finrank_lt (Nat.lt_succ_self n)
    let vol : ↥(⋀[R]^n P.W) ≃ₗ[R] R :=
      exteriorPower.topBasisEquiv (Module.finBasis R P.W) (Fintype.card_fin n)
    let ω : ↥(⋀[R]^n P.W) := vol.symm 1
    have hinv := chevalleyForm_spinRep P n u 1 ω.1
    have hω_act : TauCeti.spinRep Q P u ω.1 = (c * LinearMap.det gW) • ω.1 := by
      have htop : ExteriorAlgebra.map gW ω.1 = LinearMap.det gW • ω.1 := by
        rw [← exteriorPower.coe_map gW ω, exteriorPower.map_top_eq_det_smul gW]
        rfl
      rw [hact, LinearMap.smul_apply, AlgHom.toLinearMap_apply, htop, smul_smul]
    have h1_act : TauCeti.spinRep Q P u 1 = c • (1 : ExteriorAlgebra R P.W) := by
      rw [hact, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one]
    have hche1 : ExteriorAlgebra.chevalleyForm R P.W n 1 ω.1 = ω := by
      rw [ExteriorAlgebra.chevalleyForm_apply, CliffordAlgebra.chevalleyAnti_one, one_mul,
        GradedAlgebra.projSub_of_mem (fun k => ⋀[R]^k P.W) ω.2]
    simp only [h1_act, hω_act, map_smul, LinearMap.smul_apply, hche1, smul_smul] at hinv
    rw [mul_comm (c * LinearMap.det gW) c, ← mul_assoc, ← sq] at hinv
    have hv1 := congrArg vol hinv
    simpa [ω] using hv1

/-- Over any `[CommRing R] [NoZeroDivisors R] [Invertible (2 : R)]`, arbitrary (even or odd)
polarization `P`, and finite free Lagrangian `P.W`, any `u : spinGroup Q` stabilizing `P.W` and
`P.W'` with unipotent `spinVectorActionW P u hW` acts on `ExteriorAlgebra R P.W` as
`± ExteriorAlgebra.map (spinVectorActionW P u hW)`, and `TauCeti.spinRep Q P u` is unipotent
iff the scalar is `1`. -/
theorem spinRep_eq_smul_exteriorAlgebra_map_of_isNilpotent [NoZeroDivisors R] (u : spinGroup Q)
    (hW : P.W.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W)
    (hW' : P.W'.map (CliffordAlgebra.spinVectorAction Q u).toLinearMap ≤ P.W')
    (hunip : IsNilpotent (spinVectorActionW P u hW - 1)) :
    ∃ c : R,
      TauCeti.spinRep Q P u =
        c • (ExteriorAlgebra.map (spinVectorActionW P u hW)).toLinearMap ∧
      (c = 1 ∨ c = -1) ∧
      (IsNilpotent (TauCeti.spinRep Q P u - 1) ↔ c = 1) := by
  obtain ⟨c, hact, hdet⟩ := spinRep_eq_smul_exteriorAlgebra_map P u hW hW'
  have hdet1 : LinearMap.det (spinVectorActionW P u hW) = 1 :=
    sub_eq_zero.mp (Module.End.isNilpotent_det_sub_one_of_sub_one hunip).eq_zero
  rw [hdet1, mul_one] at hdet
  refine ⟨c, hact, sq_eq_one_iff.mp hdet, ?_⟩
  rw [hact, Module.End.isNilpotent_smul_sub_one_iff (ExteriorAlgebra.isNilpotent_map_sub_one hunip)
    (v := (1 : ExteriorAlgebra R P.W)) (by simp) (fun _ => ExteriorAlgebra.smul_one_eq_zero_iff.mp)]
  exact ⟨fun h => sub_eq_zero.mp h.eq_zero, fun h => h ▸ by rw [sub_self]; exact IsNilpotent.zero⟩

end ScalarAction

section DualBlockCount

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) [Module.Finite K P.W]
  (g : Module.End K V)
  (hpolar : ∀ a b, QuadraticMap.polar Q (g a) (g b) = QuadraticMap.polar Q a b)
  (hW : P.W.map g ≤ P.W) (hW' : P.W'.map g ≤ P.W')
include hpolar hW hW'

private theorem polar_pairing_inj :
    (P.pairingEquiv.toLinearMap.flip).Nondegenerate ∧
      Function.Injective (g.restrict fun _ hx => hW ⟨_, hx, rfl⟩) ∧
      Function.Injective (g.restrict fun _ hy => hW' ⟨_, hy, rfl⟩) := by
  have hB : (P.pairingEquiv.toLinearMap.flip).Nondegenerate :=
    ⟨fun w hw => (Module.evalEquiv K P.W).injective <| LinearMap.ext fun φ => by
      simpa using hw (P.pairingEquiv.symm φ),
     fun w' hw' => P.pairingEquiv.injective <| LinearMap.ext fun x => by simpa using hw' x⟩
  refine ⟨hB, fun x₁ x₂ h => sub_eq_zero.mp <| hB.1 (x₁ - x₂) fun y => ?_,
    fun y₁ y₂ h => sub_eq_zero.mp <| hB.2 (y₁ - y₂) fun x => ?_⟩
  · have h0 : g (x₁ - x₂ : V) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    simp only [LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, P.pairingEquiv_apply,
      Submodule.coe_sub]
    rw [← hpolar, h0, QuadraticMap.polar_zero_left]
  · have h0 : g (y₁ - y₂ : V) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    simp only [LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, P.pairingEquiv_apply,
      Submodule.coe_sub]
    rw [← hpolar, h0, QuadraticMap.polar_zero_right]

/-- Characteristic-free automatic `P.line`-stabilization: over any `[Field K]` (no
`[Invertible (2 : K)]`) and arbitrary (even or odd) polarization `P` with `[Module.Finite K P.W]`,
any polar-preserving `g : Module.End K V` stabilizing `P.W` and `P.W'` automatically stabilizes
`P.line`. -/
theorem line_map_le_of_stabilizes : P.line.map g ≤ P.line := by
  have : Module.Finite K P.W' := Module.Finite.equiv P.pairingEquiv.symm
  obtain ⟨hB, hW_inj, hW'_inj⟩ := polar_pairing_inj P g hpolar hW hW'
  let eW := LinearEquiv.ofInjectiveEndo _ hW_inj
  let eW' := LinearEquiv.ofInjectiveEndo _ hW'_inj
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨⟨⟨w, w'⟩, z'⟩, hdec⟩ := P.decompositionEquiv.surjective (g z)
  rw [P.decompositionEquiv_apply] at hdec
  have hw' : w' = 0 := hB.2 w' fun x => by
    obtain ⟨x₀, rfl⟩ := eW.surjective x
    have horth : QuadraticMap.polar Q (g (x₀ : V)) (g z) = 0 := by
      rw [hpolar, QuadraticMap.polar_comm, P.line_orthogonal_W ⟨z, hz⟩ x₀]
    simp only [LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, P.pairingEquiv_apply]
    change QuadraticMap.polar Q (g (x₀ : V)) (w' : V) = 0
    rw [← hdec, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
      P.polar_W_eq_zero ⟨g (x₀ : V), hW ⟨x₀, x₀.2, rfl⟩⟩ w,
      QuadraticMap.polar_comm Q _ (z' : V),
      P.line_orthogonal_W z' ⟨g (x₀ : V), hW ⟨x₀, x₀.2, rfl⟩⟩, zero_add, add_zero] at horth
    exact horth
  have hw : w = 0 := hB.1 w fun y => by
    obtain ⟨y₀, rfl⟩ := eW'.surjective y
    have horth : QuadraticMap.polar Q (g z) (g (y₀ : V)) = 0 := by
      rw [hpolar, P.line_orthogonal_W' ⟨z, hz⟩ y₀]
    simp only [LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, P.pairingEquiv_apply]
    change QuadraticMap.polar Q (w : V) (g (y₀ : V)) = 0
    rw [← hdec, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left,
      P.polar_W'_eq_zero w' ⟨g (y₀ : V), hW' ⟨y₀, y₀.2, rfl⟩⟩,
      P.line_orthogonal_W' z' ⟨g (y₀ : V), hW' ⟨y₀, y₀.2, rfl⟩⟩, add_zero, add_zero] at horth
    exact horth
  simp [← hdec, hw, hw']

/-- Characteristic-free polarization-general Jordan block-count decomposition: over any `[Field K]`
(no `[Invertible (2 : K)]`), arbitrary (even or odd) polarization `P` with `[Module.Finite K P.W]`
(no `[Module.Finite K V]`, no `P.line = ⊥`), and any polar-preserving `g : Module.End K V` (no
`V ≃ₗ[K] V`, no nilpotency) stabilizing both `P.W` and `P.W'`, the full-space block counts of
`g - 1` equal `2 * blockCount (g|_{P.W} - 1) c + blockCount (g|_{P.line} - 1) c`. -/
theorem blockCount_of_stabilizes_both (c : ℕ) :
    blockCount (g - 1) c =
      2 * blockCount (g.restrict (fun _ hx => hW ⟨_, hx, rfl⟩) - 1) c +
        blockCount (g.restrict (fun _ hz =>
          line_map_le_of_stabilizes P g hpolar hW hW' ⟨_, hz, rfl⟩) - 1) c := by
  have : Module.Finite K P.W' := Module.Finite.equiv P.pairingEquiv.symm
  have : Module.Finite K P.line :=
    Module.Finite.of_injective P.lineCoordinate P.lineCoordinate_injective
  obtain ⟨hB, hW_inj, hW'_inj⟩ := polar_pairing_inj P g hpolar hW hW'
  let eW := LinearEquiv.ofInjectiveEndo _ hW_inj
  let eW' := LinearEquiv.ofInjectiveEndo _ hW'_inj
  let gL := g.restrict fun _ hz => line_map_le_of_stabilizes P g hpolar hW hW' ⟨_, hz, rfl⟩
  have hinv : ∀ w w', P.pairingEquiv.toLinearMap.flip (eW w) (eW' w') =
      P.pairingEquiv.toLinearMap.flip w w' := fun w w' => by
    simp only [LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, P.pairingEquiv_apply]
    exact hpolar w w'
  have hbc_eq : blockCount (eW'.toLinearMap - 1) c = blockCount (eW.toLinearMap - 1) c := by
    cases c with
    | zero => simp [blockCount]
    | succ k =>
      simpa [blockCount] using
        (Module.End.finrank_bottomLayer_of_invariant_pairing hB eW eW' hinv k).symm
  have hdec : P.decompositionEquiv.toLinearMap ∘ₗ
        (((eW.toLinearMap - 1).prodMap (eW'.toLinearMap - 1)).prodMap (gL - 1)) =
      (g - 1) ∘ₗ P.decompositionEquiv.toLinearMap :=
    LinearMap.ext fun ⟨⟨w, w'⟩, z⟩ => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.prodMap_apply,
        LinearMap.sub_apply, Module.End.one_apply, P.decompositionEquiv_apply,
        Submodule.coe_sub, map_add]
      rfl
  rw [← blockCount_eq_of_equiv P.decompositionEquiv hdec c, blockCount_prodMap, blockCount_prodMap,
    hbc_eq, two_mul]
  rfl

end DualBlockCount

end Core.HalfSpin
