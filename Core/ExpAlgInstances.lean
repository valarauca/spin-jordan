/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Core.GradedExpAlg
import ForMathlib.LinearAlgebra.ExteriorAlgebra.WedgeDuality
import ForMathlib.LinearAlgebra.TruncatedSymmetricAlgebra.Comul
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Graded Exponential Algebra Instances (`ExteriorAlgebra` and `TruncatedSymmetricAlgebra`)

Builds `Core.GradedExpAlg R` uniformly over arbitrary `[CommRing R]` via `Core.SignedPrimGenAlg R`
for both `ExteriorAlgebra` (`Core.exteriorExpAlg R`) and `TruncatedSymmetricAlgebra`
(`Core.truncSymExpAlg R n hn hchoose`), and establishes ring-level single-block radical splitting
`Core.hasSingleBlockSplitting_exteriorExpAlg` for all `p d : ℕ`.
-/

open LinearMap Module.End
open scoped DirectSum TensorProduct

namespace Core

universe u

/-- Functorial `ε`-signed primitively-generated graded algebra with `GradedProdSplitting`,
uniformly constructing `GradedExpAlg R` over arbitrary `[CommRing R]`. -/
structure SignedPrimGenAlg (R : Type u) [CommRing R] where
  alg : (V : Type u) → [AddCommGroup V] → [Module R V] → Type u
  [ring : ∀ (V : Type u) [AddCommGroup V] [Module R V], Ring (alg V)]
  [algebra : ∀ (V : Type u) [AddCommGroup V] [Module R V], Algebra R (alg V)]
  piece : ∀ (V : Type u) [AddCommGroup V] [Module R V], ℕ → Submodule R (alg V)
  [graded : ∀ (V : Type u) [AddCommGroup V] [Module R V], GradedAlgebra (piece V)]
  algMap : ∀ {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W],
    (V →ₗ[R] W) → (alg V →ₐ[R] alg W)
  algMap_id : ∀ {V : Type u} [AddCommGroup V] [Module R V],
    algMap (LinearMap.id : V →ₗ[R] V) = AlgHom.id R (alg V)
  algMap_comp : ∀ {U V W : Type u} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (g : V →ₗ[R] W) (f : U →ₗ[R] V),
    algMap (g ∘ₗ f) = (algMap g).comp (algMap f)
  preserves : ∀ {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W), GradedAlgebra.PreservesGrading (piece V) (piece W) (algMap f)
  comul : ∀ (V : Type u) [AddCommGroup V] [Module R V], alg V →ₗ[R] alg V ⊗[R] alg V
  eps : R
  hpg : ∀ (V : Type u) [AddCommGroup V] [Module R V],
    GradedAlgebra.IsSignedPrimitivelyGenerated (piece V) (comul V) eps
  prodSplit : ∀ (V W : Type u) [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W],
    GradedAlgebra.GradedProdSplitting (piece V) (piece W) (piece (V × W))
  prodSplit_inl : ∀ (V W : Type u) [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W],
    (prodSplit V W).inl = algMap (LinearMap.inl R V W)
  prodSplit_inr : ∀ (V W : Type u) [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W],
    (prodSplit V W).inr = algMap (LinearMap.inr R V W)
  prodSplit_diag : ∀ (V : Type u) [AddCommGroup V] [Module R V] (x : alg V),
    (prodSplit V V).equiv (algMap (LinearMap.prod LinearMap.id LinearMap.id) x) = comul V x
  zeroEquiv : ∀ (V : Type u) [AddCommGroup V] [Module R V], piece V 0 ≃ₗ[R] R
  zeroEquiv_one : ∀ (V : Type u) [AddCommGroup V] [Module R V],
    zeroEquiv V ⟨1, SetLike.one_mem_graded _⟩ = 1
  oneEquiv : ∀ (V : Type u) [AddCommGroup V] [Module R V], piece V 1 ≃ₗ[R] V
  algMap_coe_oneEquiv_symm : ∀ {V W : Type u} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (v : V),
    algMap f ((oneEquiv V).symm v : alg V) = ((oneEquiv W).symm (f v) : alg W)

attribute [local instance] SignedPrimGenAlg.ring SignedPrimGenAlg.algebra SignedPrimGenAlg.graded

/-- Build a `GradedExpAlg R` from any `SignedPrimGenAlg R`, proving `finite`, `map_zero_of_pos`,
`zeroEquiv_natural`, `oneEquiv_natural`, `prodEquiv_natural`, and `mul_comp_comul` once. -/
noncomputable def SignedPrimGenAlg.toGradedExpAlg {R : Type u} [CommRing R]
    (S : SignedPrimGenAlg R) : GradedExpAlg R where
  obj V _ _ n := S.piece V n
  finite V _ _ _ n := by
    induction n with
    | zero => exact Module.Finite.equiv (S.zeroEquiv V).symm
    | succ k ih =>
      have : Module.Finite R (S.piece V 1) := Module.Finite.equiv (S.oneEquiv V).symm
      exact Module.Finite.of_surjective (GradedAlgebra.mulDeg (S.piece V) k 1)
        (GradedAlgebra.mulDeg_surjective_of_eq_pow_one (S.piece V) (S.hpg V).gen k 1)
  map n f := GradedAlgebra.mapDeg (S.piece _) (S.piece _) (S.algMap f).toLinearMap (S.preserves f) n
  map_id n := GradedAlgebra.mapDeg_eq_id_of_algHom (S.piece _) (S.preserves _) S.algMap_id n
  map_comp n g f := LinearMap.ext fun x => Subtype.ext <| by
    change S.algMap (g ∘ₗ f) x.1 = S.algMap g (S.algMap f x.1)
    rw [S.algMap_comp]; rfl
  map_zero_of_pos {V W _ _ _ _ n} hn := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    refine LinearMap.ext fun x => Subtype.ext ?_
    exact GradedAlgebra.algHom_eq_zero_of_mem_succ (S.piece V) (S.hpg V).gen
      (S.algMap (0 : V →ₗ[R] W)) (fun a ha => by
        obtain ⟨v, hv⟩ := (S.oneEquiv V).symm.surjective ⟨a, ha⟩
        have ha' : a = ((S.oneEquiv V).symm v : S.alg V) := (congrArg Subtype.val hv).symm
        rw [ha', S.algMap_coe_oneEquiv_symm (0 : V →ₗ[R] W) v, LinearMap.zero_apply, map_zero,
          ZeroMemClass.coe_zero]) x.2
  zeroEquiv V _ _ := S.zeroEquiv V
  zeroEquiv_natural {V W _ _ _ _} f := LinearMap.ext fun x => by
    have h0 : x.1 ∈ (1 : Submodule R (S.alg V)) := by
      rw [← pow_zero (S.piece V 1), ← (S.hpg V).gen 0]; exact x.2
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp h0
    have hx : x = r • ⟨1, SetLike.one_mem_graded _⟩ :=
      Subtype.ext (by rw [SetLike.val_smul, ← Algebra.algebraMap_eq_smul_one, hr])
    have hfx : GradedAlgebra.mapDeg (S.piece V) (S.piece W) (S.algMap f).toLinearMap
        (S.preserves f) 0 x = r • ⟨1, SetLike.one_mem_graded _⟩ := by
      rw [hx, map_smul]; exact congrArg (r • ·) (Subtype.ext (map_one (S.algMap f)))
    rw [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hfx, hx, map_smul,
      map_smul, S.zeroEquiv_one, S.zeroEquiv_one]
  oneEquiv V _ _ := S.oneEquiv V
  oneEquiv_natural {V W _ _ _ _} f := LinearMap.ext fun x => by
    obtain ⟨v, rfl⟩ := (S.oneEquiv V).symm.surjective x
    rw [comp_apply, comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    exact (S.oneEquiv W).symm.injective <| by
      rw [LinearEquiv.symm_apply_apply]
      exact Subtype.ext (S.algMap_coe_oneEquiv_symm f v)
  prodEquiv V W _ _ _ _ n := (S.prodSplit V W).homogeneousEquiv n
  prodEquiv_natural f g n :=
    (S.prodSplit _ _).homogeneousEquiv_naturality (S.prodSplit _ _)
      (by rw [S.prodSplit_inl, S.prodSplit_inl, ← S.algMap_comp, ← S.algMap_comp, prodMap_comp_inl])
      (by rw [S.prodSplit_inr, S.prodSplit_inr, ← S.algMap_comp, ← S.algMap_comp, prodMap_comp_inr])
      n
  mul_comp_comul V _ _ n k := by
    have hmul : ∀ t : S.piece V k.1 ⊗[R] S.piece V (n - k.1),
        ((GradedAlgebra.mapDeg (S.piece (V × V)) (S.piece V)
            (S.algMap (id.coprod id)).toLinearMap (S.preserves _) n
          (((S.prodSplit V V).homogeneousEquiv n).symm
            (DirectSum.lof R (Fin (n + 1))
              (fun j => S.piece V j.1 ⊗[R] S.piece V (n - j.1)) k t)) :
          S.alg V)) = (GradedAlgebra.mulDeg (S.piece V) k.1 (n - k.1) t : S.alg V) := fun t =>
      TensorProduct.inductionOn t
        (fun a b => by
          change S.algMap (id.coprod id)
            (((S.prodSplit V V).homogeneousEquiv n).symm
              (DirectSum.lof R (Fin (n + 1)) _ k (a ⊗ₜ[R] b)) : S.alg (V × V)) =
            a.1 * b.1
          rw [GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
            GradedAlgebra.coe_gradedTensorEquiv_symm_lof_tmul, (S.prodSplit V V).symm_tmul,
            map_mul, S.prodSplit_inl, S.prodSplit_inr, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
            ← S.algMap_comp, ← S.algMap_comp, coprod_inl, coprod_inr, S.algMap_id, AlgHom.id_apply,
            AlgHom.id_apply])
        (fun _ _ h₁ h₂ => by simp only [map_add, Submodule.coe_add, h₁, h₂])
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply, id_apply]
    rw [hmul, ← DirectSum.apply_eq_component, GradedAlgebra.GradedProdSplitting.homogeneousEquiv,
      GradedAlgebra.gradedTensorEquiv_apply]
    have hkn : k.1 + (n - k.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.2)
    change (GradedAlgebra.mulDeg (S.piece V) k.1 (n - k.1)
      (GradedAlgebra.projTensor (S.piece V) (S.piece V) k.1 (n - k.1)
        ((S.prodSplit V V).equiv (S.algMap (prod id id) x.1))) : S.alg V) = n.choose k.1 • x.1
    rw [S.prodSplit_diag V x.1]
    let x' : S.piece V (k.1 + (n - k.1)) := ⟨x.1, hkn.symm ▸ x.2⟩
    have hv := congrArg Subtype.val
      (LinearMap.congr_fun ((S.hpg V).mulDeg_comp_comulProjOf k.1 (n - k.1)) x')
    simpa only [comp_apply, LinearMap.smul_apply, id_apply, AddSubmonoidClass.coe_nsmul,
      GradedAlgebra.comulProjOf_apply, hkn] using hv

/-- Exterior-power `SignedPrimGenAlg R` over arbitrary `[CommRing R]`. -/
noncomputable def exteriorSignedPrimGenAlg (R : Type u) [CommRing R] : SignedPrimGenAlg R where
  alg V _ _ := ExteriorAlgebra R V
  piece V _ _ n := ⋀[R]^n V
  algMap f := ExteriorAlgebra.map f
  algMap_id := ExteriorAlgebra.map_id
  algMap_comp g f := (ExteriorAlgebra.map_comp_map f g).symm
  preserves f _ _ hx := ExteriorAlgebra.map_mem_exteriorPower R f _ hx
  comul V _ _ := ExteriorAlgebra.comul R V
  eps := -1
  hpg V _ _ := ExteriorAlgebra.isSignedPrimitivelyGenerated R V
  prodSplit V W _ _ _ _ := ExteriorAlgebra.prodSplitting R V W
  prodSplit_inl _ _ _ _ _ _ := rfl
  prodSplit_inr _ _ _ _ _ _ := rfl
  prodSplit_diag _ _ _ _ := rfl
  zeroEquiv V _ _ := exteriorPower.zeroEquiv R V
  zeroEquiv_one V _ _ := (exteriorPower.zeroEquiv R V).symm.injective <| Subtype.ext <| by
    simp [exteriorPower.zeroEquiv_symm_apply]
  oneEquiv V _ _ := exteriorPower.oneEquiv R V
  algMap_coe_oneEquiv_symm f v := by simp [ExteriorAlgebra.coe_oneEquiv_symm]

/-- Exterior-power graded exponential algebra over an arbitrary `[CommRing R]`. -/
noncomputable abbrev exteriorExpAlg (R : Type u) [CommRing R] : GradedExpAlg R :=
  { (exteriorSignedPrimGenAlg R).toGradedExpAlg with
    obj := fun V _ _ n => ↥(⋀[R]^n V)
    addCommGroup := fun _ _ _ _ => inferInstance
    module := fun _ _ _ _ => inferInstance }

@[simp] theorem exteriorExpAlg_map {R : Type u} [CommRing R]
    {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (n : ℕ) (f : V →ₗ[R] W) :
    (exteriorExpAlg R).map n f = exteriorPower.map n f :=
  ExteriorAlgebra.mapDeg_eq_exteriorPower_map R f n

section TruncSym

variable (R : Type u) [CommRing R] (n : ℕ) (hn : 1 < n)
  (hchoose : ∀ k, 0 < k → k < n → (n.choose k : R) = 0)

/-- Truncated symmetric `SignedPrimGenAlg R` for any `1 < n` with vanishing middle binomials. -/
noncomputable def truncSymSignedPrimGenAlg : SignedPrimGenAlg R where
  alg V _ _ := TruncatedSymmetricAlgebra R n V
  piece V _ _ m := TruncatedSymmetricAlgebra.homogeneousSubmodule R n V m
  algMap f := TruncatedSymmetricAlgebra.map R n f
  algMap_id := TruncatedSymmetricAlgebra.map_id R n
  algMap_comp g f := TruncatedSymmetricAlgebra.map_comp R n g f
  preserves f := TruncatedSymmetricAlgebra.preservesGrading_map R n f
  comul V _ _ :=
    haveI : ((truncIdeal R n V).restrictScalars R).IsCoideal :=
      TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n V (by omega) hchoose
    Coalgebra.comul (R := R)
  eps := 1
  hpg V _ _ :=
    haveI : ((truncIdeal R n V).restrictScalars R).IsCoideal :=
      TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n V (by omega) hchoose
    (TruncatedSymmetricAlgebra.isPrimitivelyGenerated R n V).toSigned _
  prodSplit V W _ _ _ _ :=
    haveI : ((truncIdeal R n (V × W)).restrictScalars R).IsCoideal :=
      TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (V × W)
        (by omega) hchoose
    TruncatedSymmetricAlgebra.prodSplitting R n V W
  prodSplit_inl _ _ _ _ _ _ := rfl
  prodSplit_inr _ _ _ _ _ _ := rfl
  prodSplit_diag V _ _ x := by
    have (W : Type u) [AddCommGroup W] [Module R W] :
        ((truncIdeal R n W).restrictScalars R).IsCoideal :=
      TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n W (by omega) hchoose
    have h : ((TruncatedSymmetricAlgebra.prodEquiv R n V V).toAlgHom.comp
        (TruncatedSymmetricAlgebra.map R n (prod id id))) =
        TruncatedSymmetricAlgebra.comul R n V :=
      TruncatedSymmetricAlgebra.algHom_ext R n <| LinearMap.ext fun v => by
        change TruncatedSymmetricAlgebra.prodEquiv R n V V
            (TruncatedSymmetricAlgebra.map R n (prod id id)
              (TruncatedSymmetricAlgebra.ι R n V v)) =
          Coalgebra.comul (R := R) (TruncatedSymmetricAlgebra.ι R n V v)
        simp
    exact AlgHom.congr_fun h x
  zeroEquiv V _ _ := TruncatedSymmetricAlgebra.zeroEquiv R n V (by omega)
  zeroEquiv_one V _ _ := TruncatedSymmetricAlgebra.zeroEquiv_one R n V (by omega)
  oneEquiv V _ _ :=
    (TruncatedSymmetricAlgebra.lowDegEquiv R n V hn).symm.trans
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R V)
  algMap_coe_oneEquiv_symm {V W _ _ _ _} f v := by
    change TruncatedSymmetricAlgebra.map R n f
        (TruncatedSymmetricAlgebra.mk R n V
          ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R V).symm v :
            SymmetricAlgebra R V)) =
      TruncatedSymmetricAlgebra.mk R n W
        ((TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv R W).symm (f v) :
          SymmetricAlgebra R W)
    simp [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleOneEquiv_symm_apply]

/-- Truncated symmetric graded exponential algebra over any `[CommRing R]` and `1 < n` with
vanishing middle binomials. -/
noncomputable abbrev truncSymExpAlg : GradedExpAlg R :=
  { (truncSymSignedPrimGenAlg R n hn hchoose).toGradedExpAlg with
    obj := fun V _ _ k => ↥(TruncatedSymmetricAlgebra.homogeneousSubmodule R n V k)
    addCommGroup := fun _ _ _ _ => inferInstance
    module := fun _ _ _ _ => inferInstance }

@[simp] theorem truncSymExpAlg_map
    {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (k : ℕ) (f : V →ₗ[R] W) :
    (truncSymExpAlg R n hn hchoose).map k f = TruncatedSymmetricAlgebra.mapDeg R n f k := rfl

section TruncSymPi

variable {ι : Type*} [Fintype ι] {M : ι → Type u}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- Collapses the pure composition piece `Pi.single i₀ n` of `⨂ i, TruncSym^{d i}(M i)` to
`TruncSym^n(M i₀)` over any `[CommRing R]` and `1 < n`. -/
noncomputable def truncSymPurePiEquiv [DecidableEq ι] (i₀ : ι) :
    (⨂[R] i : ι, TruncatedSymmetricAlgebra.homogeneousSubmodule R n (M i)
      (Pi.single (M := fun _ => ℕ) i₀ n i)) ≃ₗ[R]
      TruncatedSymmetricAlgebra.homogeneousSubmodule R n (M i₀) n :=
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  (PiTensorProduct.equivAtOfEquivBase i₀ fun i hi =>
    (LinearEquiv.ofEq _ _ (by rw [Pi.single_eq_of_ne hi])).trans
      (TruncatedSymmetricAlgebra.zeroEquiv R n (M i) hpos)).trans
    (LinearEquiv.ofEq _ _ (by rw [Pi.single_eq_same]))

theorem truncSymPurePiEquiv_intertwine [DecidableEq ι] (f : ∀ i, Module.End R (M i)) (i₀ : ι) :
    (truncSymPurePiEquiv R n hn (M := M) i₀).toLinearMap ∘ₗ
        (PiTensorProduct.map (fun i =>
          TruncatedSymmetricAlgebra.mapDeg R n (f i) (Pi.single (M := fun _ => ℕ) i₀ n i)) - 1) =
      (TruncatedSymmetricAlgebra.mapDeg R n (f i₀) n - 1) ∘ₗ
        (truncSymPurePiEquiv R n hn (M := M) i₀).toLinearMap := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  refine intertwine_sub_one_iff.mpr ?_
  let e0 := fun i (hi : i ≠ i₀) =>
    (LinearEquiv.ofEq (TruncatedSymmetricAlgebra.homogeneousSubmodule R n (M i)
        (Pi.single (M := fun _ => ℕ) i₀ n i)) _ (by rw [Pi.single_eq_of_ne hi])).trans
      (TruncatedSymmetricAlgebra.zeroEquiv R n (M i) hpos)
  have hnat := PiTensorProduct.equivAtOfEquivBase_naturality (R := R) i₀ (e0 := e0) (e0' := e0)
    (f := fun i => TruncatedSymmetricAlgebra.mapDeg R n (f i) (Pi.single (M := fun _ => ℕ) i₀ n i))
    fun i hi => LinearMap.ext fun ⟨x, hx⟩ => by
      have h0 : Pi.single (M := fun _ => ℕ) i₀ n i = 0 := Pi.single_eq_of_ne hi _
      exact LinearMap.congr_fun
        (TruncatedSymmetricAlgebra.zeroEquiv_natural R n hpos (f i)) ⟨x, h0 ▸ hx⟩
  refine LinearMap.ext fun z => Subtype.ext ?_
  have hz := congrArg Subtype.val (LinearMap.congr_fun hnat z)
  exact hz

theorem truncSymPurePiEquiv_symm_eq_single [DecidableEq ι] (i₀ : ι)
    (y : TruncatedSymmetricAlgebra.homogeneousSubmodule R n (M i₀) n) :
    haveI := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (∀ i, M i)
      (by omega) hchoose
    TruncatedSymmetricAlgebra.piHomogeneousEquiv R n M n
        (TruncatedSymmetricAlgebra.mapDeg R n (LinearMap.single R M i₀) n y) =
      DirectSum.lof R _ _ ⟨Pi.single (M := fun _ => ℕ) i₀ n, by simp⟩
        ((truncSymPurePiEquiv R n hn (M := M) i₀).symm y) := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (∀ i, M i)
    (by omega) hchoose
  apply (TruncatedSymmetricAlgebra.piHomogeneousEquiv R n M n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  simp only [truncSymPurePiEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    PiTensorProduct.equivAtOfEquivBase_symm_apply,
    TruncatedSymmetricAlgebra.coe_piHomogeneousEquiv_symm_lof_tprod]
  rw [Finset.prod_eq_single i₀]
  · simp only [↓reduceDIte]
    rfl
  · intro i _ hi
    have h2 := congrArg (TruncatedSymmetricAlgebra.zeroEquiv R n (M i) hpos).symm
      (TruncatedSymmetricAlgebra.zeroEquiv_one R n (M i) hpos)
    rw [LinearEquiv.symm_apply_apply] at h2
    simp only [hi, ↓reduceDIte, LinearEquiv.ofEq_symm, ← h2]
    exact map_one _
  · exact fun hn' => absurd (Finset.mem_univ _) hn'

theorem truncSymPiHomogeneousEquiv_intertwine_sub_one (f : ∀ i, Module.End R (M i)) :
    haveI := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (∀ i, M i)
      (by omega) hchoose
    (TruncatedSymmetricAlgebra.piHomogeneousEquiv R n M n).toLinearMap ∘ₗ
        (TruncatedSymmetricAlgebra.mapDeg R n (LinearMap.piMap f) n - 1) =
      DirectSum.lmap (fun d : { d : ι → ℕ // ∑ i, d i = n } =>
          PiTensorProduct.map (fun i =>
            TruncatedSymmetricAlgebra.mapDeg R n (f i) (d.1 i)) - 1) ∘ₗ
        (TruncatedSymmetricAlgebra.piHomogeneousEquiv R n M n).toLinearMap := by
  classical
  have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (∀ i, M i)
    (by omega) hchoose
  rw [DirectSum.lmap_sub_one]
  refine LinearMap.ext fun y => ?_
  have hy := LinearMap.congr_fun
    (TruncatedSymmetricAlgebra.piHomogeneousEquiv_naturality R n M f n) y
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
    LinearEquiv.coe_toLinearMap] at hy ⊢
  rw [hy]

section TensorBasis

variable [DecidableEq ι] {V U : Type u} [AddCommGroup V] [Module R V]
  [AddCommGroup U] [Module R U] (b : Module.Basis ι R V)

/-- Basis-induced tensor-product coordinate equivalence `(V ⊗[R] U) ≃ₗ[R] (ι → U)`. -/
noncomputable def tensorBasisPiEquiv : (V ⊗[R] U) ≃ₗ[R] (ι → U) :=
  (TensorProduct.congr b.equivFun (LinearEquiv.refl R U)).trans <|
    (TensorProduct.comm R (ι → R) U).trans (TensorProduct.piScalarRight R R U ι)

/-- Basis-induced composition decomposition of `TruncSym^n(V ⊗ U)` for any finite basis
`b : Module.Basis ι R V` over `[CommRing R]`. -/
noncomputable def truncSymTensorBasisEquiv :
    haveI := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (ι → U)
      (by omega) hchoose
    TruncatedSymmetricAlgebra.homogeneousSubmodule R n (V ⊗[R] U) n ≃ₗ[R]
      ⨁ d : { d : ι → ℕ // ∑ i, d i = n },
        ⨂[R] i : ι, TruncatedSymmetricAlgebra.homogeneousSubmodule R n U (d.1 i) :=
  haveI := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (ι → U)
    (by omega) hchoose
  (TruncatedSymmetricAlgebra.mapDegEquiv n (tensorBasisPiEquiv R (U := U) b) n).trans
    (TruncatedSymmetricAlgebra.piHomogeneousEquiv R n (fun _ : ι => U) n)

theorem truncSymTensorBasisEquiv_intertwine (D : Module.End R U) :
    haveI := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (ι → U)
      (by omega) hchoose
    (truncSymTensorBasisEquiv R n hn hchoose (U := U) b).toLinearMap ∘ₗ
        (TruncatedSymmetricAlgebra.mapDeg R n (1 + D.lTensor V) n - 1) =
      DirectSum.lmap (fun d : { d : ι → ℕ // ∑ i, d i = n } =>
          PiTensorProduct.map (fun i =>
            TruncatedSymmetricAlgebra.mapDeg R n (1 + D) (d.1 i)) - 1) ∘ₗ
        (truncSymTensorBasisEquiv R n hn hchoose (U := U) b).toLinearMap := by
  have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (ι → U)
    (by omega) hchoose
  have heV : (tensorBasisPiEquiv R (U := U) b).toLinearMap ∘ₗ (1 + D.lTensor V) =
      LinearMap.piMap (fun _ : ι => 1 + D) ∘ₗ (tensorBasisPiEquiv R (U := U) b).toLinearMap :=
    TensorProduct.ext' fun _ _ => funext fun _ => by simp [tensorBasisPiEquiv]
  exact trans_intertwine
    (intertwine_sub_one_iff.mpr (TruncatedSymmetricAlgebra.mapDegEquiv_intertwine n n _ heV))
    (truncSymPiHomogeneousEquiv_intertwine_sub_one R n hn hchoose (fun _ : ι => 1 + D))

theorem truncSymTensorBasisEquiv_mk (i : ι)
    (y : TruncatedSymmetricAlgebra.homogeneousSubmodule R n U n) :
    haveI := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (ι → U)
      (by omega) hchoose
    truncSymTensorBasisEquiv R n hn hchoose (U := U) b
        (TruncatedSymmetricAlgebra.mapDeg R n (TensorProduct.mk R V U (b i)) n y) =
      DirectSum.lof R _ _ ⟨Pi.single (M := fun _ => ℕ) i n, by simp⟩
        ((truncSymPurePiEquiv R n hn (M := fun _ : ι => U) i).symm y) := by
  have := TruncatedSymmetricAlgebra.isCoideal_truncIdeal_of_choose_eq_zero R n (ι → U)
    (by omega) hchoose
  have hcomp : (tensorBasisPiEquiv R (U := U) b).toLinearMap ∘ₗ TensorProduct.mk R V U (b i) =
      LinearMap.single R (fun _ : ι => U) i :=
    LinearMap.ext fun _ => funext fun j => by
      by_cases h : i = j <;> simp [tensorBasisPiEquiv, h, eq_comm]
  change TruncatedSymmetricAlgebra.piHomogeneousEquiv R n (fun _ : ι => U) n
    (TruncatedSymmetricAlgebra.mapDeg R n (tensorBasisPiEquiv R (U := U) b).toLinearMap n
      (TruncatedSymmetricAlgebra.mapDeg R n (TensorProduct.mk R V U (b i)) n y)) = _
  rw [← LinearMap.comp_apply, ← TruncatedSymmetricAlgebra.mapDeg_comp, hcomp]
  exact truncSymPurePiEquiv_symm_eq_single R n hn hchoose (M := fun _ : ι => U) i y

end TensorBasis

end TruncSymPi

end TruncSym

section ExteriorSplitting

/-- Ring-level vanishing of `exteriorPower.map m T` on single-block radical maps in degrees
`m ≥ p` (`1 ≤ p`, `a ≤ p`, `b ≤ p`). -/
theorem exteriorPower_map_eq_zero_of_isInRad {R : Type u} [CommRing R] {p a b m : ℕ}
    (hp : 1 ≤ p) (ha : a ≤ p) (hb : b ≤ p) (hm : p ≤ m)
    {T : (Fin a → R) →ₗ[R] (Fin b → R)}
    (hT : IsInRad p (JordanBlock.shift R a) (JordanBlock.shift R b) T) :
    exteriorPower.map m T = 0 := by
  by_cases ham : a < m
  · have := exteriorPower.subsingleton_of_span_eq_top (Pi.basisFun R (Fin a))
      (Module.Basis.span_eq _) (by simpa using ham)
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  by_cases hbm : b < m
  · have := exteriorPower.subsingleton_of_span_eq_top (Pi.basisFun R (Fin b))
      (Module.Basis.span_eq _) (by simpa using hbm)
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  obtain rfl : p = a := by omega
  obtain rfl : p = b := by omega
  obtain rfl : p = m := by omega
  obtain ⟨T', _, hfac⟩ := rad_jordanBlock_factors hT.intertwine
    (hT.bottomLayer_eq_zero (p - 1) (by omega))
  have := exteriorPower.subsingleton_of_span_eq_top (m := p) (Pi.basisFun R (Fin (p - 1)))
    (Module.Basis.span_eq _) (by simp; omega)
  have hT' : exteriorPower.map p T' = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [hfac, ← exteriorExpAlg_map, (exteriorExpAlg R).map_comp, (exteriorExpAlg R).map_comp,
    exteriorExpAlg_map p T', hT', zero_comp, comp_zero]

/-- Unconditional ring-level all-degree single-block radical splitting for `exteriorExpAlg R`
over an arbitrary `[CommRing R]` and all `p d : ℕ`. -/
theorem hasSingleBlockSplitting_exteriorExpAlg {R : Type u} [CommRing R] (p d : ℕ) :
    HasSingleBlockSplitting (exteriorExpAlg R) p d := by
  intro a b ha1 hap _ hbp T hT m hpm _
  rw [exteriorExpAlg_map m T,
    exteriorPower_map_eq_zero_of_isInRad (le_trans ha1 hap) hap hbp hpm hT]
  exact VanishesBelow.zero _ _ _

end ExteriorSplitting

end Core
