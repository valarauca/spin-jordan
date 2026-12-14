/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.End.JordanNormalForm
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality
import ForMathlib.RepresentationTheory.SL2.ExteriorPower

/-!
# Finite-Product `Dist(SL₂)`-Modules, Nilpotent Realization, and Exterior Parity

1. `DistSl2.Pi.instDistSl2Module`, `Pi.weightSpace_eq_bot_iff`, `Pi.hasWeightBound`,
   `Pi.hasWeightParity`, and `Pi.unipNilp_eq` over arbitrary `[Ring R]` and `[Finite ι]`.
2. `DistSl2.StandardModule.weightSpace_eq_bot_iff` over `[Ring R] [Nontrivial R]` and
   Jacobson–Morozov / `Dist(SL₂)` realization `DistSl2.exists_distSl2Module_of_pow_eq_zero` of any
   finite-dimensional nilpotent `D` with `D ^ (B + 1) = 0` and `IsUnit (B! : K)` over
   `[DivisionRing K]`.
3. Sharp Grassmannian weight bound `DistSl2.exteriorPower.hasWeightBound_standardModule`,
   ring-level single-block vanishing/parity
   `DistSl2.subsingleton_bottomLayer_exteriorPower_jordanBlock`, and general finite-dimensional
   nilpotent exterior vanishing/parity
   `DistSl2.subsingleton_bottomLayer_exteriorPower_of_pow_eq_zero`.
-/

open scoped DirectSum TensorProduct

namespace DistSl2

section PiDist

variable {R ι : Type*} {M : ι → Type*} [Ring R] [Finite ι]
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, DistSl2Module R (M i)]

/-- Finite-product `Dist(SL₂)`-module structure on `∀ i : ι, M i` over any `[Ring R]` and
`[Finite ι]`. -/
instance Pi.instDistSl2Module : DistSl2Module R (∀ i : ι, M i) where
  weightSpace μ := _root_.Submodule.pi Set.univ fun i => weightSpace R (M i) μ
  weightSpace_isInternal := by
    classical
    cases nonempty_fintype ι
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.mpr fun μ => _root_.Submodule.disjoint_def.mpr fun x hxμ hxs =>
      funext fun i => ?_, eq_top_iff.mpr fun x _ => ?_⟩
    · have hi := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
        (DistSl2Module.weightSpace_isInternal (R := R) (M := M i))
      have hmap : _root_.Submodule.map (LinearMap.proj (R := R) (φ := M) i)
          (⨆ ν : ℤ, ⨆ (_ : ν ≠ μ), _root_.Submodule.pi Set.univ fun j => weightSpace R (M j) ν) ≤
          ⨆ ν : ℤ, ⨆ (_ : ν ≠ μ), weightSpace R (M i) ν := by
        simp_rw [_root_.Submodule.map_iSup]
        exact iSup₂_le fun ν hν => le_iSup₂_of_le ν hν <| by
          rintro _ ⟨y, hy, rfl⟩
          exact hy i trivial
      exact _root_.Submodule.disjoint_def.mp (iSupIndep_def.mp hi.1 μ) (x i) (hxμ i trivial)
        (hmap ⟨x, hxs, rfl⟩)
    · let S : Finset ℤ := Finset.univ.biUnion fun i => (weightEquiv R (M i) (x i)).support
      have hx : x = ∑ μ ∈ S, (fun i => weightProj R μ (x i)) := funext fun i => by
        rw [Finset.sum_apply]
        conv_lhs => rw [← sum_support_weightProj (R := R) (x i)]
        refine Finset.sum_subset (Finset.subset_biUnion_of_mem
          (fun j => (weightEquiv R (M j) (x j)).support) (Finset.mem_univ i)) fun μ _ hμ => ?_
        exact congrArg Subtype.val
          ((DFinsupp.notMem_support_iff (f := weightEquiv R (M i) (x i))).mp hμ)
      exact hx ▸ _root_.Submodule.sum_mem _ fun μ _ =>
        _root_.Submodule.mem_iSup_of_mem μ fun i _ => weightProj_mem μ (x i)
  E r := LinearMap.piMap fun i => E R (M := M i) r
  F r := LinearMap.piMap fun i => F R (M := M i) r
  E_zero := LinearMap.ext fun _ => funext fun _ => E_zero_apply _
  F_zero := LinearMap.ext fun _ => funext fun _ => F_zero_apply _
  E_mul a b := LinearMap.ext fun x => funext fun i =>
    DFunLike.congr_fun (DistSl2Module.E_mul (R := R) (M := M i) a b) (x i)
  F_mul a b := LinearMap.ext fun x => funext fun i =>
    DFunLike.congr_fun (DistSl2Module.F_mul (R := R) (M := M i) a b) (x i)
  E_mapsTo r μ v hv i _ := DistSl2Module.E_mapsTo r μ (v i) (hv i trivial)
  F_mapsTo r μ v hv i _ := DistSl2Module.F_mapsTo r μ (v i) (hv i trivial)
  E_F_comm a b μ v hv := funext fun i => by
    rw [Finset.sum_apply]
    exact (DistSl2Module.E_F_comm a b μ (v i) (hv i trivial)).trans
      (Finset.sum_congr rfl fun _ _ => rfl)

theorem Pi.weightSpace_eq_bot_iff {μ : ℤ} :
    weightSpace R (∀ i, M i) μ = ⊥ ↔ ∀ i, weightSpace R (M i) μ = ⊥ := by
  classical
  have hpi : weightSpace R (∀ i, M i) μ =
      _root_.Submodule.pi Set.univ fun i => weightSpace R (M i) μ := rfl
  rw [hpi]
  refine ⟨fun h i => eq_bot_iff.mpr fun v hv => ?_, fun h =>
    eq_bot_iff.mpr fun x hx => funext fun i => (_root_.Submodule.mem_bot R).mp (h i ▸ hx i trivial)⟩
  have hmem : Pi.single i v ∈ _root_.Submodule.pi Set.univ fun j => weightSpace R (M j) μ := by
    intro j _
    rcases eq_or_ne j i with rfl | hji
    · simpa using hv
    · simp [Pi.single_eq_of_ne hji]
  have h0 : Pi.single i v = (0 : ∀ j, M j) := (_root_.Submodule.mem_bot R).mp (h ▸ hmem)
  simpa using congrFun h0 i

theorem Pi.hasWeightBound {B : ℕ} (hB : ∀ i, HasWeightBound R (M i) B) :
    HasWeightBound R (∀ i, M i) B :=
  fun μ hμ => Pi.weightSpace_eq_bot_iff.mpr fun i => hB i μ hμ

theorem Pi.hasWeightParity {c : ℤ} (hpar : ∀ i, HasWeightParity R (M i) c) :
    HasWeightParity R (∀ i, M i) c :=
  fun μ hμ => Pi.weightSpace_eq_bot_iff.mpr fun i => hpar i μ hμ

theorem Pi.unipNilp_eq {B : ℕ} (hB : ∀ i, HasWeightBound R (M i) B) :
    unipNilp R (M := ∀ i, M i) = LinearMap.piMap fun i => unipNilp R (M := M i) := by
  rw [(Pi.hasWeightBound hB).unipNilp_eq_sum]
  exact LinearMap.ext fun x => funext fun i => by
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.coe_piMap, Pi.map_apply,
      (hB i).unipNilp_eq_sum]
    rfl

end PiDist

section NilpotentRealization

/-- Exact weight-support characterization of `StandardModule R a` over any nontrivial ring `R`.
`[Nontrivial R]` is strictly required for the `→` direction. -/
theorem StandardModule.weightSpace_eq_bot_iff {R : Type*} [Ring R] [Nontrivial R]
    (a : ℕ) (μ : ℤ) :
    weightSpace R (StandardModule R a) μ = ⊥ ↔ (a : ℤ) < |μ| ∨ μ % 2 ≠ (a : ℤ) % 2 := by
  refine ⟨fun hbot => ?_, fun h => h.elim (StandardModule.hasWeightBound R a μ)
    (StandardModule.hasWeightParity R a μ)⟩
  by_contra h
  push Not at h
  have habs := abs_le.mp h.1
  let k : ℕ := ((a : ℤ) - μ).toNat / 2
  have hk1 : k ≤ a := by dsimp only [k]; omega
  have hk2 : (a : ℤ) - 2 * (k : ℤ) = μ := by dsimp only [k]; omega
  let kFin : Fin (a + 1) := ⟨k, Nat.lt_succ_of_le hk1⟩
  have hmem : StandardModule.single R a kFin (1 : R) ∈ weightSpace R (StandardModule R a) μ :=
    hk2 ▸ StandardModule.single_mem_weightSpace R a kFin (1 : R)
  have h0 : StandardModule.single R a kFin (1 : R) = 0 :=
    (_root_.Submodule.mem_bot R).mp (hbot ▸ hmem)
  have h1 := congrFun (congrArg (StandardModule.equiv R a) h0) kFin
  rw [StandardModule.equiv_single, Pi.single_eq_same, map_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Jacobson–Morozov / `Dist(SL₂)` realization of any finite-dimensional nilpotent endomorphism
`D : Module.End K V` with `D ^ (B + 1) = 0` over an arbitrary `[DivisionRing K]` in which `B!`
is a unit (characteristic `0` or prime characteristic `p > B`), with exact `B`-free weight-support
characterization. -/
theorem exists_distSl2Module_of_pow_eq_zero {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {D : Module.End K V} {B : ℕ}
    (hD : D ^ (B + 1) = 0) (hunit : IsUnit ((B.factorial : ℕ) : K)) :
    ∃ _ : DistSl2Module K V,
      unipNilp K (M := V) = D ∧
      HasWeightBound K V B ∧
      (∀ μ : ℤ, weightSpace K V μ = ⊥ ↔
        ∀ d : ℕ, 1 ≤ d → ¬ Subsingleton (Module.End.BottomLayer D (d - 1)) →
          ((d - 1 : ℕ) : ℤ) < |μ| ∨ μ % 2 ≠ ((d - 1 : ℕ) : ℤ) % 2) := by
  obtain ⟨m, d, hd, e₀, he₀⟩ := JordanBlock.exists_jordanDecomposition hD
  have hfac : ∀ i : Fin m, IsUnit (((d i - 1).factorial : ℕ) : K) := fun i =>
    GradedAlgebra.isUnit_natCast_of_dvd
      (Nat.factorial_dvd_factorial (by have := (hd i).2; omega)) hunit
  have hcong : ∀ {a b : ℕ} (h : a = b),
      (LinearEquiv.funCongrLeft K K (finCongr h.symm)).toLinearMap ∘ₗ JordanBlock.shift K a =
        JordanBlock.shift K b ∘ₗ (LinearEquiv.funCongrLeft K K (finCongr h.symm)).toLinearMap := by
    rintro a _ rfl
    rfl
  let ei (i : Fin m) : (Fin (d i) → K) ≃ₗ[K] StandardModule K (d i - 1) :=
    (LinearEquiv.funCongrLeft K K (finCongr (Nat.sub_add_cancel (hd i).1))).trans
      (StandardModule.jordanEquiv (hfac i))
  have hei (i : Fin m) :
      (ei i).toLinearMap ∘ₗ JordanBlock.shift K (d i) =
        unipNilp K (M := StandardModule K (d i - 1)) ∘ₗ (ei i).toLinearMap := by
    calc (ei i).toLinearMap ∘ₗ JordanBlock.shift K (d i)
        = (StandardModule.jordanEquiv (hfac i)).toLinearMap ∘ₗ
            ((LinearEquiv.funCongrLeft K K (finCongr (Nat.sub_add_cancel (hd i).1))).toLinearMap ∘ₗ
              JordanBlock.shift K (d i)) := rfl
      _ = ((StandardModule.jordanEquiv (hfac i)).toLinearMap ∘ₗ
            JordanBlock.shift K (d i - 1 + 1)) ∘ₗ
            (LinearEquiv.funCongrLeft K K
              (finCongr (Nat.sub_add_cancel (hd i).1))).toLinearMap := by
          rw [hcong (Nat.sub_add_cancel (hd i).1).symm, LinearMap.comp_assoc]
      _ = unipNilp K (M := StandardModule K (d i - 1)) ∘ₗ (ei i).toLinearMap := by
          rw [StandardModule.jordanEquiv_intertwine_shift (hfac i), LinearMap.comp_assoc]
          rfl
  let e : V ≃ₗ[K] ∀ i : Fin m, StandardModule K (d i - 1) :=
    e₀.trans (LinearEquiv.piCongrRight ei)
  have hBi : ∀ i : Fin m, HasWeightBound K (StandardModule K (d i - 1)) B := fun i μ hμ =>
    StandardModule.hasWeightBound K (d i - 1) μ
      (lt_of_le_of_lt (Nat.cast_le.mpr (by have := (hd i).2; omega)) hμ)
  have he : e.toLinearMap ∘ₗ D =
      unipNilp K (M := ∀ i : Fin m, StandardModule K (d i - 1)) ∘ₗ e.toLinearMap := by
    rw [Pi.unipNilp_eq hBi]
    refine LinearMap.ext fun v => funext fun i => ?_
    have h1 := congrFun (LinearMap.congr_fun he₀ v) i
    have h2 := LinearMap.congr_fun (hei i) (e₀ v i)
    simp only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.piCongrRight_apply, LinearMap.coe_piMap, Pi.map_apply] at h1 h2 ⊢
    rw [h1, h2]
  let _ : DistSl2Module K V := DistSl2Module.ofLinearEquiv e
  have hHom : IsHom K e.toLinearMap := DistSl2Module.ofLinearEquiv_isHom e
  have hws : ∀ μ : ℤ, weightSpace K V μ = ⊥ ↔
      ∀ i : Fin m, ((d i - 1 : ℕ) : ℤ) < |μ| ∨ μ % 2 ≠ ((d i - 1 : ℕ) : ℤ) % 2 := fun μ =>
    ⟨fun h i => (StandardModule.weightSpace_eq_bot_iff (R := K) (d i - 1) μ).mp
        (Pi.weightSpace_eq_bot_iff.mp (hHom.weightSpace_eq_bot_of_surjective e.surjective h) i),
      fun h => hHom.weightSpace_eq_bot_of_injective e.injective <|
        Pi.weightSpace_eq_bot_iff.mpr fun i =>
          (StandardModule.weightSpace_eq_bot_iff (R := K) (d i - 1) μ).mpr (h i)⟩
  have hBV : HasWeightBound K V B := fun μ hμ =>
    (hws μ).mpr fun i => Or.inl (lt_of_le_of_lt (Nat.cast_le.mpr (by have := (hd i).2; omega)) hμ)
  have hbot_iff : ∀ c : ℕ, 1 ≤ c →
      (¬ Subsingleton (Module.End.BottomLayer D (c - 1)) ↔ ∃ i : Fin m, d i = c) := fun c hc => by
    let eBot := (Module.End.BottomLayer.equiv e₀ he₀ (c - 1)).trans
      (Module.End.BottomLayer.piEquiv (fun i => JordanBlock.shift K (d i)) (c - 1))
    rw [eBot.toEquiv.subsingleton_congr]
    constructor
    · intro hns
      by_contra hall
      push Not at hall
      refine hns ⟨fun x y => funext fun i => ?_⟩
      have : Subsingleton (Module.End.BottomLayer (JordanBlock.shift K (d i)) (c - 1)) :=
        JordanBlock.subsingleton_bottomLayer K (d := d i) (k := c - 1)
          (Or.inr (by have := (hd i).1; have := hall i; omega))
      exact Subsingleton.elim _ _
    · rintro ⟨i, rfl⟩ hsub
      have : Subsingleton (Module.End.BottomLayer (JordanBlock.shift K (d i)) (d i - 1)) :=
        ⟨fun a b => by
          classical
          simpa using congrFun (hsub.elim (Pi.single i a) (Pi.single i b)) i⟩
      have : Subsingleton K := (JordanBlock.bottomLayerEquiv K (hd i).1).symm.injective.subsingleton
      exact false_of_nontrivial_of_subsingleton K
  refine ⟨inferInstance, LinearMap.ext fun v => e.injective ?_, hBV, fun μ => (hws μ).trans ?_⟩
  · have h1 := LinearMap.congr_fun (hHom.map_unipNilp hBV (Pi.hasWeightBound hBi)) v
    have h2 := LinearMap.congr_fun he v
    exact h1.trans h2.symm
  · exact ⟨fun h c hc hns => by
        obtain ⟨i, rfl⟩ := (hbot_iff c hc).mp hns
        exact h i,
      fun h i => h (d i) (hd i).1 ((hbot_iff (d i) (hd i).1).mpr ⟨i, rfl⟩)⟩

end NilpotentRealization

section ExteriorBoundAndParity

/-- Sharp Grassmannian weight bound `a * (b + 1 - a)` on `⋀[R]^a (StandardModule R b)` over any
`[CommRing R]`. Non-vacuous and sharp for `0 ≤ a ≤ b + 1` over `Nontrivial R`; for `a > b + 1`
(where `b + 1 - a = 0` by `ℕ` truncated subtraction) or `Subsingleton R`,
`⋀[R]^a (StandardModule R b)` is trivially `Subsingleton`. -/
theorem exteriorPower.hasWeightBound_standardModule (R : Type*) [CommRing R] (a b : ℕ) :
    HasWeightBound R ↥(⋀[R]^a (StandardModule R b)) (a * (b + 1 - a)) := by
  have hlow : ∀ (g : Fin a → Fin (b + 1)), Function.Injective g →
      a * (a - 1) ≤ 2 * ∑ i : Fin a, (g i).1 := fun g hg => by
    let s : Finset ℕ := Finset.univ.image (Fin.val ∘ g)
    have hs : s.card = a := by
      rw [Finset.card_image_of_injective _ (Fin.val_injective.comp hg), Finset.card_fin]
    let e : Fin a ↪o ℕ := s.orderEmbOfFin hs
    have hsum_eq : ∑ i : Fin a, (g i).1 = ∑ k : Fin a, e k := by
      calc ∑ i : Fin a, (g i).1
          = ∑ x ∈ s, x := (Finset.sum_image (f := id) (g := Fin.val ∘ g)
              fun _ _ _ _ h => hg (Fin.ext h)).symm
        _ = ∑ k : Fin a, e k := (Finset.sum_bij (fun (k : Fin a) _ => e k)
              (fun k _ => Finset.orderEmbOfFin_mem s hs k) (fun _ _ _ _ h => e.injective h)
              (fun x hx => by
                have hx' : x ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
                obtain ⟨k, rfl⟩ := hx'
                exact ⟨k, Finset.mem_univ k, rfl⟩)
              (fun _ _ => rfl)).symm
    have hle_k : ∀ k : Fin a, k.1 ≤ e k := fun ⟨n, hn⟩ => by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hlt : e ⟨n, by omega⟩ < e ⟨n + 1, hn⟩ := e.strictMono (Nat.lt_succ_self n)
        have hih : n ≤ e ⟨n, by omega⟩ := ih (by omega)
        dsimp only
        omega
    have hle : ∑ k : Fin a, k.1 ≤ ∑ k : Fin a, e k := Finset.sum_le_sum fun k _ => hle_k k
    rw [hsum_eq]
    have htri : 2 * ∑ k : Fin a, k.1 = a * (a - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun n => n) a, mul_comm, Finset.sum_range_id_mul_two]
    omega
  intro μ hμ
  have hproj : weightProj R (M := ↥(⋀[R]^a (StandardModule R b))) μ = 0 :=
    _root_.exteriorPower.linearMap_ext <| AlternatingMap.ext fun v => by
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
      have hv : v = fun i => ∑ k : Fin (b + 1),
          StandardModule.equiv R b (v i) k • StandardModule.single R b k 1 := funext fun i => by
        conv_lhs => rw [← StandardModule.sum_single R b (v i)]
        exact Finset.sum_congr rfl fun k _ => by rw [← map_smul, smul_eq_mul, mul_one]
      rw [hv, show _root_.exteriorPower.ιMulti R a
            (fun i => ∑ k : Fin (b + 1),
              StandardModule.equiv R b (v i) k • StandardModule.single R b k 1) =
          (_root_.exteriorPower.ιMulti R a).toMultilinearMap
            (fun i => ∑ k : Fin (b + 1),
              StandardModule.equiv R b (v i) k • StandardModule.single R b k 1) from rfl,
        MultilinearMap.map_sum_finset, Fintype.piFinset_univ, map_sum]
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hf : Function.Injective f
      · have hab : a ≤ b + 1 := by simpa using Fintype.card_le_of_injective f hf
        have h1 := hlow f hf
        have h2 := hlow (Fin.rev ∘ f) (Fin.rev_injective.comp hf)
        dsimp only [Function.comp_apply] at h2
        have hrev : ∑ i : Fin a, ((Fin.rev (f i)).1) + ∑ i : Fin a, (f i).1 = a * b := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin a, ((Fin.rev (f i)).1 + (f i).1)
              = ∑ _ : Fin a, b := Finset.sum_congr rfl fun i _ => by
                simp only [Fin.val_rev, Nat.succ_sub_succ]
                omega
            _ = a * b := by simp
        have hwt_abs : |∑ i : Fin a, ((b : ℤ) - 2 * ((f i).1 : ℤ))| ≤
            ((a * (b + 1 - a) : ℕ) : ℤ) := by
          have hsum_z : ∑ i : Fin a, ((b : ℤ) - 2 * ((f i).1 : ℤ)) =
              ((a * b : ℕ) : ℤ) - 2 * ((∑ i : Fin a, (f i).1 : ℕ) : ℤ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, Nat.cast_mul, Nat.cast_sum]
          have hident : a * (a - 1) + a * (b + 1 - a) = a * b := by
            rcases Nat.eq_zero_or_pos a with rfl | ha
            · simp
            · rw [← mul_add, show a - 1 + (b + 1 - a) = b by omega]
          have h1z : ((a * (a - 1) : ℕ) : ℤ) ≤ 2 * ((∑ i : Fin a, (f i).1 : ℕ) : ℤ) := by
            exact_mod_cast h1
          have h2z : 2 * ((∑ i : Fin a, (f i).1 : ℕ) : ℤ) + ((a * (a - 1) : ℕ) : ℤ) ≤
              2 * ((a * b : ℕ) : ℤ) := by
            exact_mod_cast (by omega : 2 * ∑ i : Fin a, (f i).1 + a * (a - 1) ≤ 2 * (a * b))
          have hiz : ((a * (a - 1) : ℕ) : ℤ) + ((a * (b + 1 - a) : ℕ) : ℤ) =
              ((a * b : ℕ) : ℤ) := by exact_mod_cast hident
          rw [hsum_z, abs_le]
          constructor <;> omega
        have hmem : (_root_.exteriorPower.ιMulti R a).toMultilinearMap
            (fun i => StandardModule.equiv R b (v i) (f i) • StandardModule.single R b (f i) 1) ∈
            weightSpace R ↥(⋀[R]^a (StandardModule R b))
              (∑ i : Fin a, ((b : ℤ) - 2 * ((f i).1 : ℤ))) := by
          change _root_.exteriorPower.ιMulti R a _ ∈ _
          rw [← _root_.exteriorPower.fromTensorPower_tprod]
          exact (exteriorPower.fromTensorPower_isHom a).mapsTo_weightSpace <|
            PiTensorProduct.tprod_mem_weightSpace (fun i => (b : ℤ) - 2 * ((f i).1 : ℤ)) _
              fun i => _root_.Submodule.smul_mem _ _
                (StandardModule.single_mem_weightSpace R b (f i) 1)
        exact weightProj_apply_of_ne (fun heq => by rw [heq] at hμ; omega) hmem
      · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
          by_contra h
          push Not at h
          exact hf fun i j hij => h i j hij
        rw [MultilinearMap.map_smul_univ,
          show (_root_.exteriorPower.ιMulti R a).toMultilinearMap
              (fun k => StandardModule.single R b (f k) 1) = 0 from
            (_root_.exteriorPower.ιMulti R a).map_eq_zero_of_eq _
              (congrArg (StandardModule.single R b · 1) hij) hne, smul_zero, map_zero]
  exact eq_bot_iff.mpr fun x hx =>
    (weightProj_apply_of_mem hx).symm.trans (LinearMap.congr_fun hproj x)

/-- Ring-level exterior-power `BottomLayer` vanishing and parity for a single Jordan block `J_d`
over any `[CommRing R]` under the sharp Grassmannian factorial-unit hypothesis
`IsUnit (((a * (d - a)).factorial : ℕ) : R)`. Non-vacuous for `0 ≤ a ≤ d` over `Nontrivial R`
(including `a = 0` and `a = d`, where `k = 0` is the unique non-vanishing layer); for `a > d`
(including `d = 0, a ≥ 1`) or `Subsingleton R`, `⋀[R]^a (Fin d → R)` is trivially `Subsingleton`
and all `BottomLayer`s vanish unconditionally. -/
theorem subsingleton_bottomLayer_exteriorPower_jordanBlock {R : Type*} [CommRing R]
    {d a k : ℕ} (hunit : IsUnit (((a * (d - a)).factorial : ℕ) : R))
    (hk : a * (d - a) < k ∨ k % 2 ≠ (a * (d - 1)) % 2) :
    Subsingleton
      (Module.End.BottomLayer (_root_.exteriorPower.map a (JordanBlock.unip R d) - 1) k) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have h0 : _root_.exteriorPower.map 0 (JordanBlock.unip R d) = 1 :=
      _root_.exteriorPower.linearMap_ext <| AlternatingMap.ext fun v => by
        simp only [LinearMap.compAlternatingMap_apply, _root_.exteriorPower.map_apply_ιMulti,
          Module.End.one_apply]
        exact congrArg (_root_.exteriorPower.ιMulti R 0) (Subsingleton.elim _ _)
    rw [h0, sub_self]
    exact Module.End.BottomLayer.subsingleton_zero (by omega)
  · rcases lt_trichotomy a d with had | rfl | hda
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      have hba : b ≤ a * (b + 1 - a) := by
        have h1 : 1 ≤ a := ha_pos
        have h2 : a ≤ b := by omega
        have h3 : (a - 1) * (b - a) ≥ 0 := Nat.zero_le _
        zify [h1, h2, show a ≤ b + 1 by omega] at h3 ⊢
        nlinarith
      have hb_unit : IsUnit ((b.factorial : ℕ) : R) :=
        GradedAlgebra.isUnit_natCast_of_dvd (Nat.factorial_dvd_factorial hba) hunit
      let e := _root_.exteriorPower.mapEquiv a (StandardModule.jordanEquiv hb_unit)
      have hconj : e.toLinearMap ∘ₗ (_root_.exteriorPower.map a (JordanBlock.unip R (b + 1)) - 1) =
          unipNilp R (M := ↥(⋀[R]^a (StandardModule R b))) ∘ₗ e.toLinearMap := by
        rw [exteriorPower.unipNilp_eq (StandardModule.hasWeightBound R b) a, LinearMap.comp_sub,
          LinearMap.sub_comp]
        simp only [Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]
        refine congrArg (· - e.toLinearMap) ?_
        rw [_root_.exteriorPower.mapEquiv_toLinearMap, ← _root_.exteriorPower.map_comp,
          StandardModule.jordanEquiv_intertwine_unip hb_unit, _root_.exteriorPower.map_comp]
        rfl
      refine (Module.End.BottomLayer.equiv e hconj k).toEquiv.subsingleton_congr.mpr <|
        subsingleton_bottomLayer_unipNilp_of_weightBound
          (exteriorPower.hasWeightBound_standardModule R a b) hunit
          (exteriorPower.hasWeightParity (StandardModule.hasWeightParity R b) a) ?_
      rcases hk with hgt | hmod
      · exact Or.inl hgt
      · refine Or.inr fun h => hmod ?_
        rw [Nat.succ_sub_one]
        exact_mod_cast h
    · have heven : (a * (a - 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_pred_self a)
      have htop : _root_.exteriorPower.map a (JordanBlock.unip R a) = 1 := by
        rcases subsingleton_or_nontrivial R with _ | _
        · have := Module.subsingleton R ↥(⋀[R]^a (Fin a → R))
          exact Subsingleton.elim _ _
        · have hfr : Module.finrank R (Fin a → R) = a := Module.finrank_fin_fun R
          have hdet := _root_.exteriorPower.map_top_eq_det_smul (JordanBlock.unip R a)
          rw [hfr, JordanBlock.det_unip, one_smul] at hdet
          exact hdet
      rw [htop, sub_self]
      exact Module.End.BottomLayer.subsingleton_zero
        (by rw [Nat.sub_self, mul_zero, heven] at hk; omega)
    · have : Subsingleton ↥(⋀[R]^a (Fin d → R)) :=
        _root_.exteriorPower.subsingleton_of_span_eq_top (Pi.basisFun R (Fin d))
          (Pi.basisFun R (Fin d)).span_eq (by simpa using hda)
      infer_instance

/-- Exterior-power `BottomLayer` vanishing and parity for any finite-dimensional nilpotent
endomorphism `D : Module.End K V` with `D ^ (B + 1) = 0`, uniform block-size parity `ε`, and
`IsUnit (((a * B).factorial : ℕ) : K)` (characteristic `0` or prime characteristic `p > a * B`).
Non-vacuous for `0 ≤ a ≤ Module.finrank K V` (including `a = 0`, where no `B!` unit is needed and
`k = 0` is the unique non-vanishing layer); for `a > Module.finrank K V`, `⋀[K]^a V` is trivially
`Subsingleton` and all `BottomLayer`s vanish unconditionally. -/
theorem subsingleton_bottomLayer_exteriorPower_of_pow_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {D : Module.End K V} {B ε a k : ℕ}
    (hD : D ^ (B + 1) = 0)
    (hunit : IsUnit (((a * B).factorial : ℕ) : K))
    (hpar : ∀ c, 1 ≤ c → ¬ Subsingleton (Module.End.BottomLayer D (c - 1)) → c % 2 = ε % 2)
    (hk : a * B < k ∨ k % 2 ≠ (a * (ε + 1)) % 2) :
    Subsingleton (Module.End.BottomLayer (_root_.exteriorPower.map a (1 + D) - 1) k) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have h0 : _root_.exteriorPower.map 0 (1 + D) = 1 :=
      _root_.exteriorPower.linearMap_ext <| AlternatingMap.ext fun v => by
        simp only [LinearMap.compAlternatingMap_apply, _root_.exteriorPower.map_apply_ιMulti,
          Module.End.one_apply]
        exact congrArg (_root_.exteriorPower.ιMulti K 0) (Subsingleton.elim _ _)
    rw [h0, sub_self]
    exact Module.End.BottomLayer.subsingleton_zero (by omega)
  · have hB_unit : IsUnit ((B.factorial : ℕ) : K) :=
      GradedAlgebra.isUnit_natCast_of_dvd
        (Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left B ha_pos)) hunit
    obtain ⟨hInst, hUnip, hWB, hSupp⟩ := exists_distSl2Module_of_pow_eq_zero hD hB_unit
    have hWP : HasWeightParity K V ((ε + 1 : ℕ) : ℤ) := fun μ hμ =>
      (hSupp μ).mpr fun c hc1 hns => Or.inr <| by
        have hc := hpar c hc1 hns
        omega
    rw [← hUnip, ← exteriorPower.unipNilp_eq hWB a]
    refine subsingleton_bottomLayer_unipNilp_of_weightBound
      (exteriorPower.hasWeightBound hWB a) hunit (exteriorPower.hasWeightParity hWP a) ?_
    rcases hk with hgt | hmod
    · exact Or.inl hgt
    · refine Or.inr fun h => hmod ?_
      exact_mod_cast h

end ExteriorBoundAndParity

end DistSl2
