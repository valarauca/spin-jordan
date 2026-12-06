module

public import JordanCore.Defs
public import JordanCore.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import JordanCore.KrullSchmidt
import JordanCore.MatrixRank
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi

set_option linter.style.header false

/-! # JordanCore.Layers
Bottom-layer functors, `LayerEquiv`, exact layer dictionary on `J_m`, base-change and Heller-shift
layer isomorphisms, triangular read-off, layer parity / `sdim` formulas, Lemma Z, `DeltaLayer`,
and `sdimSP` / `sdimSPPoly`. -/

namespace JordanCore

open Module Polynomial
open scoped TensorProduct

section PrivateHelpers
variable {K M N W : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup W] [Module K W]

private lemma intertwine_pow {f : Module.End K M} {g : Module.End K N}
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (f x) = g (φ x)) (k : ℕ) (x : M) : φ ((f ^ k) x) = (g ^ k) (φ x) := by
  induction k with | zero => rfl | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hφ, ih]

private lemma piMap_pow {ι : Type*} {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (f : ∀ i, Module.End K (Q i)) (n : ℕ) : LinearMap.piMap f ^ n = LinearMap.piMap fun i ↦ f i ^ n := by
  induction n with | zero => ext x i; simp | succ n ih => ext x i; simp [pow_succ', ih]

private lemma mem_ker_shift_pow_iff (m s : ℕ) (v : Fin m → K) :
    v ∈ LinearMap.ker (shift K m ^ s) ↔ ∀ j : Fin m, s ≤ j.1 → v j = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hv j hj ↦ ?_, fun hv ↦ funext fun i ↦ by rw [shift_pow_apply]; split_ifs with hlt <;> [exact hv ⟨i.1 + s, hlt⟩ (by dsimp; omega); rfl]⟩
  have h1 := congr_fun hv ⟨j.1 - s, by omega⟩; rw [shift_pow_apply] at h1
  simp only [show j.1 - s + s < m by omega, ↓reduceDIte, Pi.zero_apply] at h1
  rwa [show (⟨j.1 - s + s, by omega⟩ : Fin m) = j from Fin.ext (by dsimp; omega)] at h1

private lemma mem_range_shift_pow_iff (m k : ℕ) (v : Fin m → K) :
    v ∈ LinearMap.range (shift K m ^ k) ↔ ∀ j : Fin m, m - k ≤ j.1 → v j = 0 := by
  refine ⟨fun ⟨w, hw⟩ j hj ↦ by rw [← hw, shift_pow_apply]; simp [show ¬ j.1 + k < m by omega], fun hv ↦ ?_⟩
  refine ⟨fun i ↦ if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0, funext fun j ↦ ?_⟩
  rw [shift_pow_apply]; by_cases hlt : j.1 + k < m
  · simp [hlt, show k ≤ j.1 + k by omega]
  · simp [hlt, (hv j (by omega)).symm]

private lemma layerLen_eq_iff {m s c β : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c) (hβ1 : 1 ≤ β) (hβs : β < s) :
    min s (m - (c - 1) * s) - min s (m - c * s) = β ↔ m = s * (c - 1) + β ∨ m = s * (c + 1) - β := by
  have : (c - 1) * s + s = c * s := by rw [← add_one_mul, Nat.sub_add_cancel hc]
  have : c * s + s = (c + 1) * s := by ring
  have : (c - 1) * s = s * (c - 1) := mul_comm _ _
  have : (c + 1) * s = s * (c + 1) := mul_comm _ _
  omega

private noncomputable def jordanSliceEquiv (m d₁ d₂ : ℕ) (hd₁₂ : d₁ ≤ d₂) (hd₂m : d₂ ≤ m)
    (A : Submodule K (Fin m → K)) (B : Submodule K A)
    (hA : ∀ v, v ∈ A ↔ ∀ j : Fin m, d₂ ≤ j.1 → v j = 0) (hB : ∀ v : A, v ∈ B ↔ ∀ j : Fin m, d₁ ≤ j.1 → v.1 j = 0) :
    (A ⧸ B) ≃ₗ[K] (Fin (d₂ - d₁) → K) := by
  let proj : A →ₗ[K] (Fin (d₂ - d₁) → K) := { toFun := fun v i ↦ v.1 ⟨d₁ + i.1, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker proj = B := by
    ext v; rw [LinearMap.mem_ker, hB]; refine ⟨fun hv j hj ↦ ?_, fun hv ↦ funext fun i ↦ hv ⟨d₁ + i.1, by omega⟩ (by dsimp; omega)⟩
    by_cases hlt : j.1 < d₂
    · simpa [proj, show (⟨d₁ + (j.1 - d₁), by omega⟩ : Fin m) = j from Fin.ext (by dsimp; omega)] using congr_fun hv ⟨j.1 - d₁, by omega⟩
    · exact (hA v.1).mp v.2 j (by omega)
  have hsurj : Function.Surjective proj := fun w ↦ by
    let v : Fin m → K := fun j ↦ if h : d₁ ≤ j.1 ∧ j.1 < d₂ then w ⟨j.1 - d₁, by omega⟩ else 0
    refine ⟨⟨v, (hA v).mpr fun j hj ↦ by simp [v, show ¬ (d₁ ≤ j.1 ∧ j.1 < d₂) by omega]⟩, funext fun i ↦ ?_⟩
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, v, show d₁ ≤ d₁ + i.1 ∧ d₁ + i.1 < d₂ by omega, and_self, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective proj hsurj)

private lemma jordanSliceEquiv_map (m d₁ d₂ : ℕ) (hd₁₂ : d₁ ≤ d₂) (hd₂m : d₂ ≤ m)
    (A : Submodule K (Fin m → K)) (B : Submodule K A)
    (hA : ∀ v, v ∈ A ↔ ∀ j : Fin m, d₂ ≤ j.1 → v j = 0) (hB : ∀ v : A, v ∈ B ↔ ∀ j : Fin m, d₁ ≤ j.1 → v.1 j = 0)
    (f : Module.End K (A ⧸ B)) (hf : ∀ v : A, ∃ w : A, w.1 = jordanBlock K m v.1 ∧ f (Submodule.Quotient.mk v) = Submodule.Quotient.mk w) (z : A ⧸ B) :
    jordanSliceEquiv m d₁ d₂ hd₁₂ hd₂m A B hA hB (f z) = jordanBlock K (d₂ - d₁) (jordanSliceEquiv m d₁ d₂ hd₁₂ hd₂m A B hA hB z) := by
  rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩; obtain ⟨w, hw, hfw⟩ := hf v; rw [hfw]; funext i
  change w.1 ⟨d₁ + i.1, by omega⟩ = jordanBlock K (d₂ - d₁) (fun j ↦ v.1 ⟨d₁ + j.1, by omega⟩) i
  rw [hw]; simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift, LinearMap.pi_apply]; congr 1
  by_cases hi : i.1 + 1 < d₂ - d₁
  · simp only [hi, show d₁ + i.1 + 1 < m by omega, ↓reduceDIte, LinearMap.proj_apply]; congr 1
  · simp only [hi, ↓reduceDIte]; split_ifs with hlt <;> [exact (hA v.1).mp v.2 ⟨d₁ + i.1 + 1, hlt⟩ (by omega); rfl]

private def subquotEquiv (e : M ≃ₗ[K] N) (AM : Submodule K M) (BM : Submodule K AM) (AN : Submodule K N) (BN : Submodule K AN)
    (hfA : ∀ v, v ∈ AM → e v ∈ AN) (hfB : ∀ v : AM, v ∈ BM → (⟨e v.1, hfA v.1 v.2⟩ : AN) ∈ BN)
    (hgA : ∀ w, w ∈ AN → e.symm w ∈ AM) (hgB : ∀ w : AN, w ∈ BN → (⟨e.symm w.1, hgA w.1 w.2⟩ : AM) ∈ BM) : (AM ⧸ BM) ≃ₗ[K] (AN ⧸ BN) :=
  LinearEquiv.ofLinearMap (Submodule.mapQ BM BN (e.toLinearMap.restrict hfA) hfB) (Submodule.mapQ BN BM (e.symm.toLinearMap.restrict hgA) hgB)
    (by ext w; change Submodule.Quotient.mk (⟨e (e.symm w.1), _⟩ : _) = _; congr 1; exact Subtype.ext (e.apply_symm_apply w.1))
    (by ext v; change Submodule.Quotient.mk (⟨e.symm (e v.1), _⟩ : _) = _; congr 1; exact Subtype.ext (e.symm_apply_apply v.1))

private def subquotPiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (A₀ : Submodule K (∀ i, Q i)) (B₀ : Submodule K A₀) (A : ∀ i, Submodule K (Q i)) (B : ∀ i, Submodule K (A i))
    (hpA : ∀ i v, v ∈ A₀ → v i ∈ A i) (hpB : ∀ i (v : A₀), v ∈ B₀ → (⟨v.1 i, hpA i v.1 v.2⟩ : A i) ∈ B i)
    (hsA : ∀ i v, v ∈ A i → LinearMap.single K Q i v ∈ A₀) (hsB : ∀ i (v : A i), v ∈ B i → (⟨LinearMap.single K Q i v.1, hsA i v.1 v.2⟩ : A₀) ∈ B₀) :
    (A₀ ⧸ B₀) ≃ₗ[K] ∀ i, (A i ⧸ B i) :=
  let pF (i : ι) := Submodule.mapQ B₀ (B i) ((LinearMap.proj i).restrict (hpA i)) (hpB i)
  let sF (i : ι) := Submodule.mapQ (B i) B₀ ((LinearMap.single K Q i).restrict (hsA i)) (hsB i)
  LinearEquiv.ofLinearMap (LinearMap.pi pF) (∑ i, (sF i).comp (LinearMap.proj i))
    (LinearMap.ext fun f ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · rcases Submodule.Quotient.mk_surjective _ (f j) with ⟨v, hv⟩; rw [← hv]
        change Submodule.Quotient.mk (⟨Pi.single j v.1 j, _⟩ : A j) = _; congr 1; exact Subtype.ext (Pi.single_eq_same j v.1)
      · intro i _ hij; rcases Submodule.Quotient.mk_surjective _ (f i) with ⟨v, hv⟩; rw [← hv]
        change Submodule.Quotient.mk (⟨Pi.single i v.1 j, _⟩ : A j) = 0; rw [Submodule.Quotient.mk_eq_zero]
        exact (show (⟨Pi.single i v.1 j, _⟩ : A j) = 0 from Subtype.ext (Pi.single_eq_of_ne (Ne.symm hij) v.1)) ▸ Submodule.zero_mem _
      · intro h; exact absurd (Finset.mem_univ j) h)
    (LinearMap.ext fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.pi_apply, LinearMap.proj_apply]
      have ht : ∀ i, sF i (pF i (Submodule.Quotient.mk v)) = B₀.mkQ ⟨LinearMap.single K Q i (v.1 i), hsA i _ (hpA i _ v.2)⟩ := fun _ ↦ rfl
      rw [Finset.sum_congr rfl fun i _ ↦ ht i, ← map_sum, Submodule.mkQ_apply]; congr 1; apply Subtype.ext; ext j
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.single_apply]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne (Ne.symm hkj)]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp)

private lemma free_module_ker_eq_range [FiniteDimensional K M] {f : Module.End K M} {q : ℕ}
    (hq : (f - 1) ^ q = 0) (hfree : ∀ c, c ≠ q → blockCount f c = 0) :
    ∀ k ≤ q, LinearMap.range ((f - 1) ^ (q - k)) = LinearMap.ker ((f - 1) ^ k) := by
  have hr : ∀ k ≤ q, rankSeq f k = blockCount f q * (q - k) := fun k _ ↦ by
    rw [rankSeq_eq_sum_blockCount_of_pow_eq_zero hq k]; rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp
    · exact Finset.sum_eq_single q (fun c _ hcq ↦ by rw [hfree c hcq, zero_mul]) (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hq0, le_rfl⟩) h)
  have hdim : finrank K M = blockCount f q * q := by simpa [rankSeq_zero] using hr 0 (Nat.zero_le q)
  intro k hk
  refine Submodule.eq_of_le_of_finrank_eq
    (fun _ ⟨x, hx⟩ ↦ by rw [LinearMap.mem_ker, ← hx, ← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hk, hq, LinearMap.zero_apply]) ?_
  have hrn := LinearMap.finrank_range_add_finrank_ker ((f - 1) ^ k)
  change rankSeq f k + finrank K (LinearMap.ker ((f - 1) ^ k)) = finrank K M at hrn
  change rankSeq f (q - k) = finrank K (LinearMap.ker ((f - 1) ^ k))
  rw [hr k hk, hdim] at hrn; rw [hr (q - k) (Nat.sub_le q k), Nat.sub_sub_self hk]
  have : blockCount f q * q = blockCount f q * (q - k) + blockCount f q * k := by rw [← mul_add, Nat.sub_add_cancel hk]
  omega

private lemma dualMap_pow_apply (D : Module.End K M) (k : ℕ) (ψ : Module.Dual K M) (v : M) : ((D.dualMap ^ k) ψ) v = ψ ((D ^ k) v) := by
  induction k generalizing ψ v with | zero => simp | succ k ih => rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, LinearMap.dualMap_apply', LinearMap.comp_apply, ih]

end PrivateHelpers

public section

section BottomLayers
variable {K M N P : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

@[expose] def layerNum (D : Module.End K M) (c : ℕ) : Submodule K M := LinearMap.ker D ⊓ LinearMap.range (D ^ (c - 1))
@[expose] def layerDen (D : Module.End K M) (c : ℕ) : Submodule K (layerNum D c) := (LinearMap.ker D ⊓ LinearMap.range (D ^ c)).comap (layerNum D c).subtype
@[expose] abbrev BottomLayer (D : Module.End K M) (c : ℕ) : Type _ := layerNum D c ⧸ layerDen D c

theorem mapsTo_ker_inf_range_pow_hom {DM : Module.End K M} {DN : Module.End K N}
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (k : ℕ) :
    Submodule.map φ (LinearMap.ker DM ⊓ LinearMap.range (DM ^ k)) ≤ LinearMap.ker DN ⊓ LinearMap.range (DN ^ k) := by
  rintro _ ⟨v, ⟨hvker, ⟨w, rfl⟩⟩, rfl⟩
  exact ⟨by change DN (φ ((DM ^ k) w)) = 0; rw [← hφ, LinearMap.mem_ker.mp hvker, map_zero], ⟨φ w, (intertwine_pow φ hφ k w).symm⟩⟩

theorem mapsTo_ker_inf_range_pow {D x : Module.End K M} (hDx : Commute D x) (k : ℕ) :
    Submodule.map x (LinearMap.ker D ⊓ LinearMap.range (D ^ k)) ≤ LinearMap.ker D ⊓ LinearMap.range (D ^ k) :=
  mapsTo_ker_inf_range_pow_hom x (fun v ↦ by simpa [Module.End.mul_apply] using (LinearMap.congr_fun hDx.eq v).symm) k

def bottomLayerHom (DM : Module.End K M) (DN : Module.End K N) (φ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (c : ℕ) :
    BottomLayer DM c →ₗ[K] BottomLayer DN c :=
  Submodule.mapQ (layerDen DM c) (layerDen DN c)
    (φ.restrict (p := layerNum DM c) (q := layerNum DN c) fun v hv ↦ mapsTo_ker_inf_range_pow_hom φ hφ (c - 1) ⟨v, hv, rfl⟩)
    (fun v hv ↦ mapsTo_ker_inf_range_pow_hom φ hφ c ⟨v.1, hv, rfl⟩)

def bottomLayerMap (D x : Module.End K M) (hDx : Commute D x) (c : ℕ) : Module.End K (BottomLayer D c) :=
  bottomLayerHom D D x (fun v ↦ by simpa [Module.End.mul_apply] using (LinearMap.congr_fun hDx.eq v).symm) c

@[simp] theorem bottomLayerHom_mkQ (DM : Module.End K M) (DN : Module.End K N) (φ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (c : ℕ) (v : layerNum DM c) :
    bottomLayerHom DM DN φ hφ c (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨φ v.1, mapsTo_ker_inf_range_pow_hom φ hφ (c - 1) ⟨v.1, v.2, rfl⟩⟩ := rfl

@[simp] theorem bottomLayerMap_mkQ (D x : Module.End K M) (hDx : Commute D x) (c : ℕ) (v : layerNum D c) :
    bottomLayerMap D x hDx c (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨x v.1, mapsTo_ker_inf_range_pow hDx (c - 1) ⟨v.1, v.2, rfl⟩⟩ := rfl

theorem bottomLayerHom_comp {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    (ψ : N →ₗ[K] P) (hψ : ∀ y, ψ (DN y) = DP (ψ y)) (φ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (c : ℕ) :
    (bottomLayerHom DN DP ψ hψ c).comp (bottomLayerHom DM DN φ hφ c) = bottomLayerHom DM DP (ψ.comp φ) (fun x ↦ by simp [hφ, hψ]) c := by ext v; rfl

def bottomLayerEquiv (DM : Module.End K M) (DN : Module.End K N) (e : M ≃ₗ[K] N) (he : ∀ x, e (DM x) = DN (e x)) (c : ℕ) :
    BottomLayer DM c ≃ₗ[K] BottomLayer DN c :=
  have he' : ∀ y, e.symm (DN y) = DM (e.symm y) := fun y ↦ e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  subquotEquiv e (layerNum DM c) (layerDen DM c) (layerNum DN c) (layerDen DN c)
    (fun v hv ↦ mapsTo_ker_inf_range_pow_hom e.toLinearMap he (c - 1) ⟨v, hv, rfl⟩)
    (fun v hv ↦ mapsTo_ker_inf_range_pow_hom e.toLinearMap he c ⟨v.1, hv, rfl⟩)
    (fun w hw ↦ mapsTo_ker_inf_range_pow_hom e.symm.toLinearMap he' (c - 1) ⟨w, hw, rfl⟩)
    (fun w hw ↦ mapsTo_ker_inf_range_pow_hom e.symm.toLinearMap he' c ⟨w.1, hw, rfl⟩)

theorem bottomLayerEquiv_map {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN)
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) (c : ℕ) (z : BottomLayer DM c) :
    bottomLayerEquiv DM DN e heD c (bottomLayerMap DM xM hM c z) = bottomLayerMap DN xN hN c (bottomLayerEquiv DM DN e heD c z) := by
  rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
  change Submodule.Quotient.mk (⟨e (xM v.1), _⟩ : _) = Submodule.Quotient.mk (⟨xN (e v.1), _⟩ : _); congr 1; exact Subtype.ext (hex v.1)

theorem blockCount_bottomLayerMap_conj {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN)
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) (c d : ℕ) :
    blockCount (bottomLayerMap DM xM hM c) d = blockCount (bottomLayerMap DN xN hN c) d :=
  blockCount_conj _ _ (bottomLayerEquiv DM DN e heD c) (bottomLayerEquiv_map hM hN e heD hex c) d

theorem isUnipotent_bottomLayerMap {D x : Module.End K M} (hDx : Commute D x) (hx : IsUnipotent x) (c : ℕ) : IsUnipotent (bottomLayerMap D x hDx c) := by
  obtain ⟨k, hk⟩ := hx; refine ⟨k, LinearMap.ext fun z ↦ ?_⟩; rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
  have hpow : ∀ n, ((bottomLayerMap D x hDx c - 1) ^ n) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨((x - 1) ^ n) v.1, mapsTo_ker_inf_range_pow ((hDx.sub_right (Commute.one_right D)).pow_right n) (c - 1) ⟨v.1, v.2, rfl⟩⟩ := fun n ↦ by
    induction n with | zero => rfl | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]; change bottomLayerMap D x hDx c (Submodule.Quotient.mk _) - Submodule.Quotient.mk _ = _
      rw [bottomLayerMap_mkQ, ← Submodule.Quotient.mk_sub]; congr 1; apply Subtype.ext; rw [pow_succ', Module.End.mul_apply]; rfl
  rw [hpow k, hk, LinearMap.zero_apply]; exact Submodule.Quotient.mk_zero _

def LayerEquiv (DM xM : Module.End K M) (hM : Commute DM xM) (cM : ℕ) (DN xN : Module.End K N) (hN : Commute DN xN) (cN : ℕ) : Prop :=
  ∃ e : BottomLayer DM cM ≃ₗ[K] BottomLayer DN cN, ∀ z, e (bottomLayerMap DM xM hM cM z) = bottomLayerMap DN xN hN cN (e z)

section LayerEquivAPI
variable {DM xM : Module.End K M} {hM : Commute DM xM} {cM : ℕ} {DN xN : Module.End K N} {hN : Commute DN xN} {cN : ℕ} {DP xP : Module.End K P} {hP : Commute DP xP} {cP : ℕ}
theorem LayerEquiv.refl (D x : Module.End K M) (h : Commute D x) (c : ℕ) : LayerEquiv D x h c D x h c := ⟨LinearEquiv.refl K _, fun _ ↦ rfl⟩
theorem LayerEquiv.symm (h : LayerEquiv DM xM hM cM DN xN hN cN) : LayerEquiv DN xN hN cN DM xM hM cM :=
  let ⟨e, he⟩ := h; ⟨e.symm, fun z ↦ e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])⟩
theorem LayerEquiv.trans (h₁ : LayerEquiv DM xM hM cM DN xN hN cN) (h₂ : LayerEquiv DN xN hN cN DP xP hP cP) : LayerEquiv DM xM hM cM DP xP hP cP :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, fun z ↦ by simp [he₁, he₂]⟩
theorem LayerEquiv.ofEquiv (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) (c : ℕ) : LayerEquiv DM xM hM c DN xN hN c :=
  ⟨bottomLayerEquiv DM DN e heD c, bottomLayerEquiv_map hM hN e heD hex c⟩
theorem LayerEquiv.finrank_eq [FiniteDimensional K M] [FiniteDimensional K N] (h : LayerEquiv DM xM hM cM DN xN hN cN) :
    finrank K (BottomLayer DM cM) = finrank K (BottomLayer DN cN) := let ⟨e, _⟩ := h; e.finrank_eq
theorem LayerEquiv.blockCount_eq (h : LayerEquiv DM xM hM cM DN xN hN cN) (d : ℕ) :
    blockCount (bottomLayerMap DM xM hM cM) d = blockCount (bottomLayerMap DN xN hN cN) d := let ⟨e, he⟩ := h; blockCount_conj _ _ e he d
theorem LayerEquiv.sdim_eq [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ) (h : LayerEquiv DM xM hM cM DN xN hN cN) :
    sdim p (bottomLayerMap DM xM hM cM) = sdim p (bottomLayerMap DN xN hN cN) := let ⟨e, he⟩ := h; sdim_conj p _ _ e he
end LayerEquivAPI

def bottomLayer_topEquivRange {D : Module.End K M} {p : ℕ} (hD : D ^ p = 0) : BottomLayer D p ≃ₗ[K] LinearMap.range (D ^ (p - 1)) :=
  have hnum : layerNum D p = LinearMap.range (D ^ (p - 1)) := inf_eq_right.mpr fun _ ⟨w, hw⟩ ↦ by
    rw [LinearMap.mem_ker, ← hw]; rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using LinearMap.congr_fun (by simpa using hD : (1 : Module.End K M) = 0) (D w)
    · rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hp, hD, LinearMap.zero_apply]
  have hden : layerDen D p = ⊥ := by ext v; change v.1 ∈ LinearMap.ker D ⊓ LinearMap.range (D ^ p) ↔ v = 0; rw [hD, LinearMap.range_zero, inf_bot_eq, Submodule.mem_bot, ← Submodule.coe_eq_zero]
  (Submodule.quotEquivOfEqBot (layerDen D p) hden).trans (LinearEquiv.ofEq _ _ hnum)

theorem bottomLayer_topEquivRange_map {D x : Module.End K M} {p : ℕ} (hD : D ^ p = 0) (hDx : Commute D x) (z : BottomLayer D p) :
    bottomLayer_topEquivRange hD (bottomLayerMap D x hDx p z) =
      x.restrict (fun _ ⟨w, hw⟩ ↦ ⟨x w, by rw [← hw]; simpa [Module.End.mul_apply] using LinearMap.congr_fun (hDx.pow_left (p - 1)).eq w⟩)
        (bottomLayer_topEquivRange hD z) := by induction z using Submodule.Quotient.induction_on with | H _ => rfl

def bottomLayerZeroOneEquiv : BottomLayer (0 : Module.End K M) 1 ≃ₗ[K] M :=
  (bottomLayer_topEquivRange (pow_one (0 : Module.End K M))).trans
    ((LinearEquiv.ofEq _ _ (by change LinearMap.range (LinearMap.id : M →ₗ[K] M) = ⊤; exact LinearMap.range_id)).trans Submodule.topEquiv)

theorem bottomLayerZeroOneEquiv_map (f : Module.End K M) (hcomm : Commute (0 : Module.End K M) f) (z : BottomLayer (0 : Module.End K M) 1) :
    bottomLayerZeroOneEquiv (bottomLayerMap (0 : Module.End K M) f hcomm 1 z) = f (bottomLayerZeroOneEquiv z) := by
  induction z using Submodule.Quotient.induction_on with | H _ => rfl

theorem commute_prodMap {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN) :
    Commute (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN) :=
  LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext (by simpa [Module.End.mul_apply] using LinearMap.congr_fun hM.eq a)
    (by simpa [Module.End.mul_apply] using LinearMap.congr_fun hN.eq b)

def bottomLayerProdEquiv (DM : Module.End K M) (DN : Module.End K N) (c : ℕ) : BottomLayer (LinearMap.prodMap DM DN) c ≃ₗ[K] BottomLayer DM c × BottomLayer DN c :=
  let f1 := bottomLayerHom (LinearMap.prodMap DM DN) DM (LinearMap.fst K M N) (fun _ ↦ rfl) c
  let f2 := bottomLayerHom (LinearMap.prodMap DM DN) DN (LinearMap.snd K M N) (fun _ ↦ rfl) c
  let g1 := bottomLayerHom DM (LinearMap.prodMap DM DN) (LinearMap.inl K M N) (fun _ ↦ Prod.ext rfl (map_zero DN).symm) c
  let g2 := bottomLayerHom DN (LinearMap.prodMap DM DN) (LinearMap.inr K M N) (fun _ ↦ Prod.ext (map_zero DM).symm rfl) c
  LinearEquiv.ofLinearMap (f1.prod f2) (g1.coprod g2)
    (LinearMap.ext fun ⟨z1, z2⟩ ↦ by
      rcases Submodule.Quotient.mk_surjective _ z1 with ⟨v1, rfl⟩; rcases Submodule.Quotient.mk_surjective _ z2 with ⟨v2, rfl⟩
      refine Prod.ext (by change f1 (g1 _ + g2 _) = _; rw [map_add]; simp only [f1, g1, g2, bottomLayerHom_mkQ, ← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (add_zero v1.1))
        (by change f2 (g1 _ + g2 _) = _; rw [map_add]; simp only [f2, g1, g2, bottomLayerHom_mkQ, ← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (zero_add v2.1)))
    (LinearMap.ext fun z ↦ by
      rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
      change g1 (f1 _) + g2 (f2 _) = _; simp only [f1, f2, g1, g2, bottomLayerHom_mkQ, ← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (Prod.ext (add_zero v.1.1) (zero_add v.1.2)))

theorem bottomLayerProdEquiv_map {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN) (c : ℕ) (z : BottomLayer (LinearMap.prodMap DM DN) c) :
    bottomLayerProdEquiv DM DN c (bottomLayerMap (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN) (commute_prodMap hM hN) c z) =
      LinearMap.prodMap (bottomLayerMap DM xM hM c) (bottomLayerMap DN xN hN c) (bottomLayerProdEquiv DM DN c z) := by
  induction z using Submodule.Quotient.induction_on with | H _ => rfl

theorem commute_piMap {ι : Type*} {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] {D x : ∀ i, Module.End K (Q i)}
    (hDx : ∀ i, Commute (D i) (x i)) : Commute (LinearMap.piMap D) (LinearMap.piMap x) :=
  LinearMap.ext fun v ↦ funext fun i ↦ by simpa [Module.End.mul_apply] using LinearMap.congr_fun (hDx i).eq (v i)

def bottomLayerPiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (D : ∀ i, Module.End K (Q i)) (c : ℕ) : BottomLayer (LinearMap.piMap D) c ≃ₗ[K] ∀ i, BottomLayer (D i) c :=
  have hsI : ∀ i v, LinearMap.single K Q i (D i v) = LinearMap.piMap D (LinearMap.single K Q i v) := fun i v ↦ by
    ext j; by_cases h : j = i <;> [(subst h; simp); simp [Pi.single_eq_of_ne h]]
  subquotPiEquiv (layerNum (LinearMap.piMap D) c) (layerDen (LinearMap.piMap D) c) (fun i ↦ layerNum (D i) c) (fun i ↦ layerDen (D i) c)
    (fun i v hv ↦ mapsTo_ker_inf_range_pow_hom (LinearMap.proj i) (fun _ ↦ rfl) (c - 1) ⟨v, hv, rfl⟩)
    (fun i v hv ↦ mapsTo_ker_inf_range_pow_hom (LinearMap.proj i) (fun _ ↦ rfl) c ⟨v.1, hv, rfl⟩)
    (fun i v hv ↦ mapsTo_ker_inf_range_pow_hom (LinearMap.single K Q i) (hsI i) (c - 1) ⟨v, hv, rfl⟩)
    (fun i v hv ↦ mapsTo_ker_inf_range_pow_hom (LinearMap.single K Q i) (hsI i) c ⟨v.1, hv, rfl⟩)

theorem bottomLayerPiEquiv_map {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i)) (c : ℕ) (z : BottomLayer (LinearMap.piMap D) c) :
    bottomLayerPiEquiv D c (bottomLayerMap (LinearMap.piMap D) (LinearMap.piMap x) (commute_piMap hDx) c z) =
      LinearMap.piMap (fun i ↦ bottomLayerMap (D i) (x i) (hDx i) c) (bottomLayerPiEquiv D c z) := by
  induction z using Submodule.Quotient.induction_on with | H _ => ext i; rfl

theorem blockCount_bottomLayerMap_piMap {ι : Type*} [Fintype ι] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    [∀ i, FiniteDimensional K (Q i)] {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i)) (c d : ℕ) :
    blockCount (bottomLayerMap (LinearMap.piMap D) (LinearMap.piMap x) (commute_piMap hDx) c) d = ∑ i, blockCount (bottomLayerMap (D i) (x i) (hDx i) c) d := by
  classical; rw [blockCount_conj _ _ (bottomLayerPiEquiv D c) (bottomLayerPiEquiv_map hDx c) d, blockCount_piMap]

theorem blockCount_bottomLayerMap_of_retract [FiniteDimensional K M] [FiniteDimensional K N] {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (ι : M →ₗ[K] N) (π : N →ₗ[K] M) (hπι : π.comp ι = LinearMap.id)
    (hιD : ∀ v, ι (DM v) = DN (ι v)) (hπD : ∀ w, π (DN w) = DM (π w)) (hιx : ∀ v, ι (xM v) = xN (ι v)) (hπx : ∀ w, π (xN w) = xM (π w)) (c d : ℕ) :
    blockCount (bottomLayerMap DM xM hM c) d ≤ blockCount (bottomLayerMap DN xN hN c) d :=
  blockCount_le_of_retract (bottomLayerHom DM DN ι hιD c) (bottomLayerHom DN DM π hπD c)
    (fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩; simp only [bottomLayerHom_mkQ]; congr 1; exact Subtype.ext (LinearMap.congr_fun hπι v.1))
    (fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩; simp only [bottomLayerHom_mkQ, bottomLayerMap_mkQ]; congr 1; exact Subtype.ext (hιx v.1))
    (fun w ↦ by rcases Submodule.Quotient.mk_surjective _ w with ⟨v, rfl⟩; simp only [bottomLayerHom_mkQ, bottomLayerMap_mkQ]; congr 1; exact Subtype.ext (hπx v.1)) d

/-- **Benson Lemma 5.4.1**: `finrank K (BottomLayer (u - 1) c) = blockCount u c` for `c ≥ 1`. -/
theorem finrank_bottomLayer_eq_blockCount [FiniteDimensional K M] (u : Module.End K M) {c : ℕ} (hc : 1 ≤ c) :
    finrank K (BottomLayer (u - 1) c) = blockCount u c := by
  have hle : LinearMap.ker (u - 1) ⊓ LinearMap.range ((u - 1) ^ c) ≤ layerNum (u - 1) c :=
    inf_le_inf_left _ fun _ ⟨v, hv⟩ ↦ ⟨(u - 1) v, by rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hc, hv]⟩
  have hden : finrank K (layerDen (u - 1) c) = finrank K (LinearMap.ker (u - 1) ⊓ LinearMap.range ((u - 1) ^ c) : Submodule K M) := by
    have hmap : Submodule.map (layerNum (u - 1) c).subtype (layerDen (u - 1) c) = LinearMap.ker (u - 1) ⊓ LinearMap.range ((u - 1) ^ c) := by
      ext x; simp only [Submodule.mem_map, Submodule.coe_subtype, layerDen, Submodule.mem_comap]; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hle hx⟩, hx, rfl⟩⟩
    rw [← hmap]; exact (Submodule.equivMapOfInjective (layerNum (u - 1) c).subtype Subtype.val_injective _).finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank (layerDen (u - 1) c)
  have hnum := rankSeq_sub_succ_eq_finrank_ker_inf_range u (c - 1); rw [Nat.sub_add_cancel hc] at hnum
  have hden' := rankSeq_sub_succ_eq_finrank_ker_inf_range u c; have hconv := rankSeq_convex u hc
  change finrank K (BottomLayer (u - 1) c) + finrank K (layerDen (u - 1) c) = finrank K (layerNum (u - 1) c) at hquot
  rw [hden, ← hden', ← hnum] at hquot; rw [blockCount]; omega

end BottomLayers

section DictionaryBaseChangeHeller
variable {K : Type*} [Field K]

private lemma layer_shift_iff (m s k : ℕ) (v : Fin m → K) :
    v ∈ LinearMap.ker (shift K m ^ s) ⊓ LinearMap.range ((shift K m ^ s) ^ k) ↔ ∀ j : Fin m, min s (m - k * s) ≤ j.1 → v j = 0 := by
  rw [Submodule.mem_inf, mem_ker_shift_pow_iff, ← pow_mul, mul_comm s k, mem_range_shift_pow_iff]
  exact ⟨fun ⟨h1, h2⟩ j hj ↦ by rcases le_or_gt s (m - k * s) with _ | _ <;> [exact h1 j (by omega); exact h2 j (by omega)], fun h ↦ ⟨fun j hj ↦ h j (by omega), fun j hj ↦ h j (by omega)⟩⟩

noncomputable def bottomLayerJordanBlockEquiv (m s c : ℕ) : BottomLayer (shift K m ^ s) c ≃ₗ[K] (Fin (min s (m - (c - 1) * s) - min s (m - c * s)) → K) :=
  jordanSliceEquiv m (min s (m - c * s)) (min s (m - (c - 1) * s)) (by have : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1); omega) (by omega)
    (layerNum (shift K m ^ s) c) (layerDen (shift K m ^ s) c) (layer_shift_iff m s (c - 1)) (fun v ↦ layer_shift_iff m s c v.1)

theorem bottomLayerJordanBlockEquiv_map (m s c : ℕ) (hcomm : Commute (shift K m ^ s) (jordanBlock K m)) (z : BottomLayer (shift K m ^ s) c) :
    bottomLayerJordanBlockEquiv m s c (bottomLayerMap (shift K m ^ s) (jordanBlock K m) hcomm c z) =
      jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s)) (bottomLayerJordanBlockEquiv m s c z) :=
  jordanSliceEquiv_map m _ _ _ _ _ _ _ _ _ (fun v ↦ ⟨⟨jordanBlock K m v.1, mapsTo_ker_inf_range_pow hcomm (c - 1) ⟨v.1, v.2, rfl⟩⟩, rfl, rfl⟩) z

theorem blockCount_bottomLayerMap_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (i m c d : ℕ) (hcomm : Commute ((jordanBlock K m) ^ (p ^ i) - 1) (jordanBlock K m)) :
    blockCount (bottomLayerMap ((jordanBlock K m) ^ (p ^ i) - 1) (jordanBlock K m) hcomm c) d =
      blockCount (jordanBlock K (min (p ^ i) (m - (c - 1) * p ^ i) - min (p ^ i) (m - c * p ^ i))) d := by
  have hD : (jordanBlock K m) ^ (p ^ i) - 1 = shift K m ^ (p ^ i) := by have h := sub_one_pow_prime_pow p (jordanBlock K m) i; rw [jordanBlock_sub_one] at h; exact h.symm
  have hcomm' : Commute (shift K m ^ (p ^ i)) (jordanBlock K m) := by rwa [← hD]
  rw [blockCount_bottomLayerMap_conj hcomm hcomm' (LinearEquiv.refl K _) (fun v ↦ by simp [hD]) (fun _ ↦ rfl) c d,
    blockCount_conj _ _ (bottomLayerJordanBlockEquiv m (p ^ i) c) (bottomLayerJordanBlockEquiv_map m (p ^ i) c hcomm') d]

private lemma bottomLayerMap_baseChange_equiv {K₀ K M : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup M] [Module K₀ M] [FiniteDimensional K₀ M]
    {D x : Module.End K₀ M} (hDx : Commute D x) (hDxK : Commute (D.baseChange K) (x.baseChange K)) {c : ℕ} (hc1 : 1 ≤ c) :
    ∃ eB : (K ⊗[K₀] BottomLayer D c) ≃ₗ[K] BottomLayer (D.baseChange K) c,
      ∀ z, eB ((bottomLayerMap D x hDx c).baseChange K z) = bottomLayerMap (D.baseChange K) (x.baseChange K) hDxK c (eB z) := by
  have hmem : ∀ (k : ℕ) (a : K) {v : M}, v ∈ LinearMap.ker D ⊓ LinearMap.range (D ^ k) →
      (a ⊗ₜ[K₀] v : K ⊗[K₀] M) ∈ LinearMap.ker (D.baseChange K) ⊓ LinearMap.range ((D.baseChange K) ^ k) := fun k a v hv ↦
    ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hv.1, TensorProduct.tmul_zero],
     let ⟨u, hu⟩ := hv.2; ⟨a ⊗ₜ[K₀] u, by rw [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul, hu]⟩⟩
  let Φ : (K ⊗[K₀] BottomLayer D c) →ₗ[K] BottomLayer (D.baseChange K) c := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦ (layerDen D c).liftQ
        { toFun := fun w ↦ Submodule.Quotient.mk ⟨a ⊗ₜ[K₀] w.1, hmem (c - 1) a w.2⟩
          map_add' := fun u v ↦ by rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (TensorProduct.tmul_add a u.1 v.1)
          map_smul' := fun r w ↦ by rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (TensorProduct.tmul_smul r a w.1) }
        (fun w hw ↦ by rw [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]; exact hmem c a hw)
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨w, rfl⟩; change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _; rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext (TensorProduct.add_tmul a₁ a₂ w.1)
      map_smul' := fun r a ↦ LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨w, rfl⟩; change Submodule.Quotient.mk ⟨(r * a) ⊗ₜ[K₀] w.1, _⟩ = r • Submodule.Quotient.mk _; rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext (TensorProduct.smul_tmul' r a w.1) }
  let ι : BottomLayer D c →ₗ[K₀] (M ⧸ LinearMap.range (D ^ c)) := (layerDen D c).liftQ ((LinearMap.range (D ^ c)).mkQ.comp (layerNum D c).subtype) (fun v hv ↦ by simpa [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using hv.2)
  obtain ⟨ρ, hρ⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ((injective_iff_map_eq_zero ι).mpr fun z hz ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v.2.1, (Submodule.Quotient.mk_eq_zero _).mp hz⟩))
  let ψ : M →ₗ[K₀] BottomLayer D c := ρ.comp (LinearMap.range (D ^ c)).mkQ
  have hψD : ψ.comp (D ^ c) = 0 := LinearMap.ext fun u ↦ by simp only [ψ, LinearMap.comp_apply, LinearMap.zero_apply]; rw [show (LinearMap.range (D ^ c)).mkQ ((D ^ c) u) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩, map_zero]
  let Ψ : BottomLayer (D.baseChange K) c →ₗ[K] (K ⊗[K₀] BottomLayer D c) := (layerDen (D.baseChange K) c).liftQ ((ψ.baseChange K).comp (layerNum (D.baseChange K) c).subtype)
    (fun w ⟨_, u, hu⟩ ↦ by change ψ.baseChange K w.1 = 0; rw [← hu, ← LinearMap.baseChange_pow, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hψD, LinearMap.baseChange_zero, LinearMap.zero_apply])
  have hΦ_inj : Function.Injective Φ := Function.LeftInverse.injective (g := Ψ) fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a q => rcases Submodule.Quotient.mk_surjective _ q with ⟨w, rfl⟩; change (ψ.baseChange K) (a ⊗ₜ[K₀] w.1) = _; rw [LinearMap.baseChange_tmul]; congr 1; exact LinearMap.congr_fun hρ (Submodule.Quotient.mk w)
    | add u v hu hv => simp [map_add, hu, hv]
  have hfin_eq : finrank K (K ⊗[K₀] BottomLayer D c) = finrank K (BottomLayer (D.baseChange K) c) := by
    rw [Module.finrank_baseChange]; have h1 := finrank_bottomLayer_eq_blockCount (K := K₀) (u := 1 + D) hc1; have h2 := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + D.baseChange K) hc1
    rw [add_sub_cancel_left] at h1 h2; rw [h1, h2, ← LinearMap.baseChange_one, ← LinearMap.baseChange_add, blockCount_baseChange]
  refine ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΦ_inj⟩, fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with | tmul a q => rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩; rfl | add u v hu hv => simp [map_add, hu, hv]

theorem blockCount_bottomLayerMap_baseChange {K₀ K M : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup M] [Module K₀ M] [FiniteDimensional K₀ M]
    {D x : Module.End K₀ M} (hDx : Commute D x) (hDxK : Commute (D.baseChange K) (x.baseChange K)) {c : ℕ} (hc1 : 1 ≤ c) (d : ℕ) :
    blockCount (bottomLayerMap (D.baseChange K) (x.baseChange K) hDxK c) d = blockCount (bottomLayerMap D x hDx c) d := by
  obtain ⟨eB, heB⟩ := bottomLayerMap_baseChange_equiv hDx hDxK hc1; rw [← blockCount_conj _ _ eB heB d, blockCount_baseChange]

/-- **Canonical equivariant Heller-layer isomorphism** for `0 → X →[ι] F →[π] Y → 0` with `F` free over `K[t]/(t^p)`. -/
theorem bottomLayer_heller_equiv {X F Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup F] [Module K F] [FiniteDimensional K F] [AddCommGroup Y] [Module K Y]
    (p : ℕ) {uAX uPX : Module.End K X} {uAF uPF : Module.End K F} {uAY uPY : Module.End K Y}
    (hcommX : Commute (uPX - 1) uAX) (hcommF : Commute (uPF - 1) uAF) (hcommY : Commute (uPY - 1) uAY)
    (ι : X →ₗ[K] F) (π : F →ₗ[K] Y) (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π) (hexact : LinearMap.range ι = LinearMap.ker π)
    (hιA : ∀ x, ι (uAX x) = uAF (ι x)) (hπA : ∀ f, π (uAF f) = uAY (π f)) (hιP : ∀ x, ι (uPX x) = uPF (ι x)) (hπP : ∀ f, π (uPF f) = uPY (π f))
    (hDp : (uPF - 1) ^ p = 0) (hfree : ∀ c, c ≠ p → blockCount uPF c = 0) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p - 1) :
    ∃ e : BottomLayer (uPY - 1) c ≃ₗ[K] BottomLayer (uPX - 1) (p - c),
      ∀ z, e (bottomLayerMap (uPY - 1) uAY hcommY c z) = bottomLayerMap (uPX - 1) uAX hcommX (p - c) (e z) := by
  classical; set DX := uPX - 1; set DF := uPF - 1; set DY := uPY - 1
  have hιD := intertwine_pow ι (fun x ↦ by simp [DX, DF, map_sub, hιP]); have hπD := intertwine_pow π (fun f ↦ by simp [DF, DY, map_sub, hπP])
  have hkrF := free_module_ker_eq_range hDp hfree
  have hlift : ∀ y : layerNum DY c, ∃ f : F, (DY ^ (c - 1)) (π f) = y.1 := fun ⟨_, _, ⟨y₀, hy₀⟩⟩ ↦ let ⟨f, hf⟩ := hπ_surj y₀; ⟨f, hf ▸ hy₀⟩
  have hmem : ∀ f : F, (DY ^ (c - 1)) (π f) ∈ LinearMap.ker DY → ∃ x : layerNum DX (p - c), ι x.1 = (DF ^ (p - 1)) f := fun f hf ↦ by
    obtain ⟨x₀, hx₀⟩ : (DF ^ c) f ∈ LinearMap.range ι := by rw [hexact, LinearMap.mem_ker, hπD, show c = 1 + (c - 1) by omega, pow_add, pow_one, Module.End.mul_apply]; exact LinearMap.mem_ker.mp hf
    refine ⟨⟨(DX ^ (p - c - 1)) x₀, ?_, ⟨x₀, rfl⟩⟩, by rw [hιD, hx₀, ← Module.End.mul_apply, ← pow_add, show p - c - 1 + c = p - 1 by omega]⟩
    rw [LinearMap.mem_ker]; apply hι_inj; rw [map_zero, show DX ((DX ^ (p - c - 1)) x₀) = (DX ^ (1 + (p - c - 1))) x₀ by rw [pow_add, pow_one, Module.End.mul_apply],
      hιD, show 1 + (p - c - 1) = p - c by omega, hx₀, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hDp, LinearMap.zero_apply]
  have hzero : ∀ (f : F) (x : layerNum DX (p - c)), ι x.1 = (DF ^ (p - 1)) f → (DY ^ (c - 1)) (π f) ∈ LinearMap.range (DY ^ c) → x ∈ layerDen DX (p - c) := fun f x hx ⟨y', hy'⟩ ↦ by
    obtain ⟨f', rfl⟩ := hπ_surj y'
    obtain ⟨a, ha⟩ : (DF ^ (c - 1)) (f - DF f') ∈ LinearMap.range ι := by
      rw [hexact, LinearMap.mem_ker, hπD, map_sub, by simpa using hπD 1 f', map_sub, show (DY ^ (c - 1)) (DY (π f')) = (DY ^ c) (π f') by rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hc1], hy', sub_self]
    exact ⟨x.2.1, ⟨a, hι_inj (by rw [hx, hιD, ha, ← Module.End.mul_apply, ← pow_add, show p - c + (c - 1) = p - 1 by omega, map_sub, ← Module.End.mul_apply, ← pow_succ, show p - 1 + 1 = p by omega, hDp, LinearMap.zero_apply, sub_zero]) |>.symm⟩⟩
  let rawFun (y : layerNum DY c) : BottomLayer DX (p - c) := Submodule.Quotient.mk (Classical.choose (hmem _ ((Classical.choose_spec (hlift y)).symm ▸ y.2.1)))
  have hraw : ∀ y f x, (DY ^ (c - 1)) (π f) = y.1 → ι x.1 = (DF ^ (p - 1)) f → rawFun y = Submodule.Quotient.mk x := fun y f x hf hx ↦ by
    rw [Submodule.Quotient.eq]; exact hzero _ _ (by simp [map_sub, Classical.choose_spec (hmem _ _), hx]) (by rw [map_sub, map_sub, Classical.choose_spec (hlift y), hf, sub_self]; exact zero_mem _)
  let δ : BottomLayer DY c →ₗ[K] BottomLayer DX (p - c) := (layerDen DY c).liftQ
    { toFun := rawFun
      map_add' := fun y₁ y₂ ↦ by obtain ⟨f₁, hf₁⟩ := hlift y₁; obtain ⟨f₂, hf₂⟩ := hlift y₂; obtain ⟨x₁, hx₁⟩ := hmem f₁ (hf₁.symm ▸ y₁.2.1); obtain ⟨x₂, hx₂⟩ := hmem f₂ (hf₂.symm ▸ y₂.2.1); rw [hraw y₁ f₁ x₁ hf₁ hx₁, hraw y₂ f₂ x₂ hf₂ hx₂, ← Submodule.Quotient.mk_add]; exact hraw (y₁ + y₂) (f₁ + f₂) (x₁ + x₂) (by simp [map_add, hf₁, hf₂]) (by simp [map_add, hx₁, hx₂])
      map_smul' := fun r y ↦ by obtain ⟨f, hf⟩ := hlift y; obtain ⟨x, hx⟩ := hmem f (hf.symm ▸ y.2.1); rw [hraw y f x hf hx, RingHom.id_apply, ← Submodule.Quotient.mk_smul]; exact hraw (r • y) (r • f) (r • x) (by simp [map_smul, hf]) (by simp [map_smul, hx]) }
    (fun y hy ↦ by rw [LinearMap.mem_ker]; obtain ⟨f, hf⟩ := hlift y; obtain ⟨x, hx⟩ := hmem f (hf.symm ▸ y.2.1); change rawFun y = 0; rw [hraw y f x hf hx, Submodule.Quotient.mk_eq_zero]; exact hzero f x hx (hf.symm ▸ hy.2))
  have hδ_inj : Function.Injective δ := (injective_iff_map_eq_zero δ).mpr fun q hq ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q; obtain ⟨f, hf⟩ := hlift y; obtain ⟨x, hx⟩ := hmem f (hf.symm ▸ y.2.1)
    change rawFun y = 0 at hq; rw [hraw y f x hf hx, Submodule.Quotient.mk_eq_zero] at hq; obtain ⟨a, ha⟩ := hq.2
    have hkerF : (DF ^ (c - 1)) f - ι a ∈ LinearMap.ker (DF ^ (p - c)) := by rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add, show p - c + (c - 1) = p - 1 by omega, ← hιD, ha, hx, sub_self]
    rw [← hkrF (p - c) (by omega), Nat.sub_sub_self (by omega)] at hkerF; obtain ⟨g, hg⟩ := hkerF
    rw [Submodule.Quotient.mk_eq_zero]; refine ⟨y.2.1, ⟨π g, ?_⟩⟩
    rw [← hπD c g, hg, map_sub, show π (ι a) = 0 by rw [← LinearMap.mem_ker, ← hexact]; exact ⟨a, rfl⟩, sub_zero, hπD, hf]
  have hδ_surj : Function.Surjective δ := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; obtain ⟨x₀, hx₀⟩ := x.2.2
    have hιx : ι x.1 ∈ LinearMap.ker (DF ^ 1) := by rw [LinearMap.mem_ker, pow_one, ← by simpa using hιD 1 x.1, LinearMap.mem_ker.mp x.2.1, map_zero]
    rw [← hkrF 1 (by omega)] at hιx; obtain ⟨f, hf⟩ := hιx
    have hdiff : (DF ^ c) f - ι x₀ ∈ LinearMap.ker (DF ^ (p - c - 1)) := by rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add, show p - c - 1 + c = p - 1 by omega, ← hιD, hx₀, hf, sub_self]
    have hk_eq := hkrF (p - c - 1) (by omega); rw [show p - (p - c - 1) = c + 1 by omega] at hk_eq; rw [← hk_eq] at hdiff; obtain ⟨g, hg⟩ := hdiff; let f' := f - DF g
    have hf'_top : (DF ^ (p - 1)) f' = ι x.1 := by rw [map_sub, hf, ← Module.End.mul_apply, ← pow_succ, show p - 1 + 1 = p by omega, hDp, LinearMap.zero_apply, sub_zero]
    have hy_ker : (DY ^ (c - 1)) (π f') ∈ LinearMap.ker DY := by
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hc1, ← hπD c f', show (DF ^ c) f' = ι x₀ by rw [map_sub, ← Module.End.mul_apply, ← pow_succ, hg]; abel, ← hexact]; exact ⟨x₀, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨(DY ^ (c - 1)) (π f'), hy_ker, ⟨π f', rfl⟩⟩, hraw _ f' x rfl hf'_top.symm⟩
  refine ⟨LinearEquiv.ofBijective δ ⟨hδ_inj, hδ_surj⟩, fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z; obtain ⟨f, hf⟩ := hlift y; obtain ⟨x, hx⟩ := hmem f (hf.symm ▸ y.2.1)
  let y' : layerNum DY c := ⟨uAY y.1, mapsTo_ker_inf_range_pow hcommY (c - 1) ⟨y.1, y.2, rfl⟩⟩
  let x' : layerNum DX (p - c) := ⟨uAX x.1, mapsTo_ker_inf_range_pow hcommX (p - c - 1) ⟨x.1, x.2, rfl⟩⟩
  change rawFun y' = bottomLayerMap (uPX - 1) uAX hcommX (p - c) (rawFun y)
  rw [hraw y f x hf hx, hraw y' (uAF f) x' (by rw [hπA, show (DY ^ (c - 1)) (uAY (π f)) = uAY ((DY ^ (c - 1)) (π f)) from LinearMap.congr_fun (hcommY.pow_left (c - 1)).eq (π f), hf])
    (by change ι (uAX x.1) = _; rw [hιA, hx]; exact (LinearMap.congr_fun (hcommF.pow_left (p - 1)).eq f).symm)]; rfl

end DictionaryBaseChangeHeller

section CoreLayerTheorems
variable {K M N W : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup W] [Module K W]

theorem blockCount_bottomLayerMap_eq_sum (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {u : Module.End K M} (hu : IsUnipotent u) (i c β : ℕ) {B : ℕ} (hB : finrank K M ≤ B) :
    blockCount (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c) β =
      ∑ m ∈ Finset.Icc 1 B, blockCount u m * blockCount (jordanBlock K (min (p ^ i) (m - (c - 1) * p ^ i) - min (p ^ i) (m - c * p ^ i))) β := by
  classical; obtain ⟨k, d, e, hpos, he, hcard⟩ := exists_piMap_jordanBlock hu; let s := p ^ i
  have hD : ∀ x, e ((u ^ s - 1) x) = (LinearMap.piMap fun j ↦ jordanBlock K (d j) ^ s - 1) (e x) := fun x ↦ by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, intertwine_pow e.toLinearMap he s x, piMap_pow]; ext j; simp
  rw [blockCount_bottomLayerMap_conj (commute_pow_sub_one u s) (commute_piMap fun j ↦ commute_pow_sub_one (jordanBlock K (d j)) s) e hD he c β,
    blockCount_bottomLayerMap_piMap (fun j ↦ commute_pow_sub_one (jordanBlock K (d j)) s) c β]
  simp_rw [blockCount_bottomLayerMap_jordanBlock p i _ c β]
  have hdim_le : ∀ j : Fin k, d j ∈ Finset.Icc 1 B := fun j ↦ Finset.mem_Icc.mpr ⟨hpos j, by
    have hsum : ∑ l : Fin k, d l = finrank K M := by rw [e.finrank_eq, Module.finrank_pi_fintype]; simp
    have hle := Finset.single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := d) (fun j _ ↦ hdim_le j)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hcard m (Finset.mem_Icc.mp hm).1, Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const, smul_eq_mul]

/-- **Triangular Read-Off Formula** for `s = p^i`, `(u - 1)^(p*s) = 0`, `1 ≤ c ≤ p`, `1 ≤ β < s`. -/
theorem blockCount_bottomLayerMap_lt (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {i : ℕ} {u : Module.End K M} (hu : (u - 1) ^ (p * p ^ i) = 0) {c β : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) (hβ1 : 1 ≤ β) (hβs : β < p ^ i) :
    blockCount (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c) β =
      blockCount u (p ^ i * (c - 1) + β) + if c < p then blockCount u (p ^ i * (c + 1) - β) else 0 := by
  classical; let s := p ^ i; have hs : 1 ≤ s := pow_pos (Fact.out : p.Prime).pos i
  let B := max (finrank K M) (p * s + s); let m₁ := s * (c - 1) + β; let m₂ := s * (c + 1) - β
  rw [blockCount_bottomLayerMap_eq_sum p ⟨p * s, hu⟩ i c β (B := B) (le_max_left _ _)]
  have hm_ne : m₁ ≠ m₂ := by have : s * (c - 1) + 2 * s = s * (c + 1) := (by rw [← mul_add, show c - 1 + 2 = c + 1 by omega]); dsimp [m₁, m₂]; omega
  have hsub : ({m₁, m₂} : Finset ℕ) ⊆ Finset.Icc 1 B := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl
    · refine Finset.mem_Icc.mpr ⟨by dsimp [m₁]; omega, le_trans ?_ (le_max_right _ _)⟩; have : s * (c - 1) ≤ s * p := Nat.mul_le_mul_left s (by omega); dsimp [m₁]; nlinarith
    · refine Finset.mem_Icc.mpr ⟨by dsimp [m₂]; nlinarith, le_trans ?_ (le_max_right _ _)⟩; have : s * (c + 1) ≤ s * (p + 1) := Nat.mul_le_mul_left s (by omega); dsimp [m₂]; nlinarith
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hm_ne, (layerLen_eq_iff hs hc1 hβ1 hβs).mpr (Or.inl rfl), (layerLen_eq_iff hs hc1 hβ1 hβs).mpr (Or.inr rfl), blockCount_jordanBlock K (by omega : 0 < β) β]
    simp only [↓reduceIte, mul_one]; split_ifs with hlt <;> [rfl; rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hu (by have : c = p := (by omega); dsimp [m₂]; rw [this]; nlinarith)]]
  · intro m _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; set L := min s (m - (c - 1) * s) - min s (m - c * s)
    by_cases hL0 : L = 0 <;> [rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) β, mul_zero];
      rw [blockCount_jordanBlock K (by omega : 0 < L) β, if_neg (fun h ↦ (layerLen_eq_iff hs hc1 hβ1 hβs).mp h.symm |>.elim hnot.1 hnot.2), mul_zero]]

theorem sameModIp_of_bottomLayer_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N]
    {i : ℕ} (hi : 1 ≤ i) {u : Module.End K M} {v : Module.End K N} (hu : (u - 1) ^ (p * p ^ i) = 0) (hv : (v - 1) ^ (p * p ^ i) = 0)
    (hlayers : ∀ c, 1 ≤ c → c ≤ p → SameModIp p (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c)
      (bottomLayerMap (v ^ (p ^ i) - 1) v (commute_pow_sub_one v (p ^ i)) c)) : SameModIp p u v := by
  have hp : p.Prime := Fact.out; let s := p ^ i; have hs_dvd : p ∣ s := dvd_pow_self p (by omega); have hs_pos : 1 ≤ s := pow_pos hp.pos i
  have hdown : ∀ t < p, ∀ β, 1 ≤ β → β < s → ¬ p ∣ β → blockCount u (s * (p - 1 - t) + β) = blockCount v (s * (p - 1 - t) + β) := fun t ↦ by
    induction t with
    | zero => intro _ β hβ1 hβs hnd; have h1 := blockCount_bottomLayerMap_lt p hu hp.one_le le_rfl hβ1 hβs; have h2 := blockCount_bottomLayerMap_lt p hv hp.one_le le_rfl hβ1 hβs
              simp only [lt_self_iff_false, ↓reduceIte, add_zero] at h1 h2; simpa only [Nat.sub_zero] using h1.symm.trans ((hlayers p hp.one_le le_rfl β hnd).trans h2)
    | succ t ih => intro ht β hβ1 hβs hnd; let c := p - 1 - t
                   have h1 := blockCount_bottomLayerMap_lt p hu (by dsimp [c]; omega) (by dsimp [c]; omega) hβ1 hβs
                   have h2 := blockCount_bottomLayerMap_lt p hv (by dsimp [c]; omega) (by dsimp [c]; omega) hβ1 hβs; simp only [show c < p by dsimp [c]; omega, ↓reduceIte] at h1 h2
                   have hhi : blockCount u (s * (c + 1) - β) = blockCount v (s * (c + 1) - β) := by
                     have hih := ih (by omega) (s - β) (by omega) (by omega) fun h ↦ hnd (by simpa [Nat.sub_sub_self hβs.le] using Nat.dvd_sub hs_dvd h)
                     rwa [show s * (c + 1) - β = s * (p - 1 - t) + (s - β) by dsimp [c]; rw [mul_add]; omega]
                   rw [show c - 1 = p - 1 - (t + 1) by dsimp [c]; omega] at h1 h2
                   have heq := h1.symm.trans ((hlayers c (by dsimp [c]; omega) (by dsimp [c]; omega) β hnd).trans h2); rw [hhi] at heq; exact Nat.add_right_cancel heq
  intro m hnd; by_cases hgt : p * s < m
  · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hu hgt, blockCount_eq_zero_of_sub_one_pow_eq_zero hv hgt]
  · have hlt : m < p * s := lt_of_le_of_ne (not_lt.mp hgt) fun h ↦ hnd (h ▸ dvd_mul_right p s)
    have hm_eq : m = s * (m / s) + m % s := (Nat.div_add_mod m s).symm; have hβ_nd : ¬ p ∣ (m % s) := fun h ↦ hnd (hm_eq ▸ dvd_add (dvd_mul_of_dvd_left hs_dvd _) h)
    have hres := hdown (p - 1 - m / s) (by have := (Nat.div_lt_iff_lt_mul hs_pos).mpr hlt; omega) (m % s) (Nat.pos_of_ne_zero fun h ↦ hβ_nd (h ▸ dvd_zero p)) (Nat.mod_lt m hs_pos) hβ_nd
    rwa [show p - 1 - (p - 1 - m / s) = m / s by have := (Nat.div_lt_iff_lt_mul hs_pos).mpr hlt; omega, ← hm_eq] at hres

theorem layer_parity_criterion (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2) [FiniteDimensional K M]
    {i : ℕ} (hi : 1 ≤ i) {u : Module.End K M} (hu : (u - 1) ^ (p * p ^ i) = 0) (ε : ZMod 2) :
    HasParity p u ε ↔ ∀ c, 1 ≤ c → c ≤ p - 1 → HasParity p (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c) (ε + (c : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out; let s := p ^ i; have hs_zmod : (s : ZMod 2) = 1 := zmod2_cast_odd (hp.odd_of_ne_two hp_odd).pow
  have hs_dvd : p ∣ s := dvd_pow_self p (by omega); have hs_pos : 1 ≤ s := pow_pos hp.pos i
  have hz1 : ∀ c b : ZMod 2, c - 1 + b = ε → b = ε + c + 1 := by revert ε; decide
  have hz2 : ∀ c b : ZMod 2, c + 1 - b = ε → b = ε + c + 1 := by revert ε; decide
  have hz3 : ∀ a : ZMod 2, a + (ε + (a + 1) + 1) = ε := by revert ε; decide
  have hz4 : ∀ a b : ZMod 2, 1 - b = ε + a + 1 → a + b = ε := by revert ε; decide
  constructor
  · intro hpar c hc1 hcp β hnd hpos; have hβ1 : 1 ≤ β := Nat.pos_of_ne_zero fun h ↦ hnd (h ▸ dvd_zero p)
    have hβs : β < s := by
      by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact hnd hs_dvd
      · refine hpos ?_; rw [blockCount_bottomLayerMap_eq_sum p ⟨p * s, hu⟩ i c β le_rfl]
        refine Finset.sum_eq_zero fun m _ ↦ ?_; set L := min s (m - (c - 1) * s) - min s (m - c * s)
        by_cases hL0 : L = 0 <;> [rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) β, mul_zero];
          rw [blockCount_jordanBlock K (by omega : 0 < L) β, if_neg (by dsimp [L]; omega), mul_zero]]
    rw [blockCount_bottomLayerMap_lt p hu hc1 (by omega) hβ1 hβs, if_pos (by omega : c < p)] at hpos
    rcases (by omega : 0 < blockCount u (s * (c - 1) + β) ∨ 0 < blockCount u (s * (c + 1) - β)) with h1 | h2
    · have hm := hpar _ (fun h ↦ hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_left hs_dvd (c - 1))).mp h)) h1.ne'
      rw [Nat.cast_add, Nat.cast_mul, hs_zmod, one_mul, Nat.cast_sub hc1, Nat.cast_one] at hm; exact hz1 c β hm
    · have hle : β ≤ s * (c + 1) := by nlinarith
      have hm := hpar _ (fun h ↦ hnd (by simpa [Nat.sub_sub_self hle] using Nat.dvd_sub (dvd_mul_of_dvd_left hs_dvd (c + 1)) h)) h2.ne'
      rw [Nat.cast_sub hle, Nat.cast_mul, hs_zmod, one_mul, Nat.cast_add, Nat.cast_one] at hm; exact hz2 c β hm
  · intro hlayers m hnd hm_pos
    have hm_lt : m < p * s := by by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt <;> [exact hnd (dvd_mul_right p s); exact hm_pos (blockCount_eq_zero_of_sub_one_pow_eq_zero hu hgt)]
    let a := m / s; let b := m % s; have ha_lt : a < p := (Nat.div_lt_iff_lt_mul hs_pos).mpr hm_lt; have hb_lt : b < s := Nat.mod_lt m hs_pos
    have hm_eq : m = s * a + b := (Nat.div_add_mod m s).symm; have hb_nd : ¬ p ∣ b := fun h ↦ hnd (hm_eq ▸ dvd_add (dvd_mul_of_dvd_left hs_dvd a) h)
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h ↦ hb_nd (h ▸ dvd_zero p)
    by_cases ha_le : a ≤ p - 2
    · have hpos : blockCount (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) (a + 1)) b ≠ 0 := by
        rw [blockCount_bottomLayerMap_lt p hu (Nat.succ_pos a) (by omega) hb1 hb_lt, Nat.add_sub_cancel]; change blockCount u (s * a + b) + _ ≠ 0; rw [← hm_eq]; omega
      have hb_par := hlayers (a + 1) (Nat.succ_pos a) (by omega) b hb_nd hpos; rw [hm_eq, Nat.cast_add, Nat.cast_mul, hs_zmod, one_mul, hb_par, Nat.cast_add, Nat.cast_one]; exact hz3 a
    · have ha_eq : a = p - 1 := (by omega); have hp2 : 2 ≤ p := hp.two_le
      have hpos : blockCount (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) (p - 1)) (s - b) ≠ 0 := by
        rw [blockCount_bottomLayerMap_lt p hu (by omega) (by omega) (by omega) (by omega), if_pos (by omega : p - 1 < p)]
        have hidx : s * (p - 1 + 1) - (s - b) = m := by rw [Nat.sub_add_cancel hp.one_le, hm_eq, ha_eq]; have : s * (p - 1) + s = s * p := (by rw [← mul_add_one, Nat.sub_add_cancel hp.one_le]); omega
        change blockCount u _ + blockCount u (s * (p - 1 + 1) - (s - b)) ≠ 0; rw [hidx]; omega
      have hpar' := hlayers (p - 1) (by omega) le_rfl (s - b) (fun h ↦ hb_nd (by simpa [Nat.sub_sub_self hb_lt.le] using Nat.dvd_sub hs_dvd h)) hpos
      rw [Nat.cast_sub hb_lt.le, hs_zmod] at hpar'; rw [hm_eq, ha_eq, Nat.cast_add, Nat.cast_mul, hs_zmod, one_mul]; exact hz4 (p - 1 : ℕ) b hpar'

/-- **Layer `sdim` Formula (N3)**: `sdim p u = ∑_{c=1}^{p-1} (-1)^(c+1) * c * sdim p (F_c u)`. -/
theorem sdim_eq_sum_bottomLayer (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2) [FiniteDimensional K M]
    {i : ℕ} (hi : 1 ≤ i) {u : Module.End K M} (hu : (u - 1) ^ (p * p ^ i) = 0) :
    sdim p u = ∑ c ∈ Finset.Icc 1 (p - 1), ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) *
      sdim p (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c) := by
  have hp : p.Prime := Fact.out; let s := p ^ i; have hs_odd : Odd s := (hp.odd_of_ne_two hp_odd).pow
  have hs_pos : 1 ≤ s := pow_pos hp.pos i; have hs_zm : (s : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff s p).mpr (dvd_pow_self p (by omega))
  let B := max (finrank K M) (p * s); let w : ℕ → ZMod p := fun n ↦ (-1 : ZMod p) ^ (n + 1) * (n : ZMod p)
  have hJsum : ∀ L ≤ B, ∑ β ∈ Finset.Icc 1 B, (blockCount (jordanBlock K L) β : ZMod p) * w β = w L := fun L hLB ↦ by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [w, blockCount_of_subsingleton (jordanBlock K 0)]
    · rw [Finset.sum_eq_single L (fun β _ hne ↦ by rw [blockCount_jordanBlock K hL β, if_neg hne.symm]; simp) (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hL, hLB⟩) h), blockCount_jordanBlock K hL L]; simp
  have hsingle : ∀ m ≤ p * s, w m = ∑ c ∈ Finset.Icc 1 (p - 1), ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) * w (min s (m - (c - 1) * s) - min s (m - c * s)) := fun m hmle ↦ by
    let a := m / s; let b := m % s; have hm_eq : m = a * s + b := by rw [mul_comm a s]; exact (Nat.div_add_mod m s).symm
    have hb_lt : b < s := Nat.mod_lt m hs_pos
    have hL : ∀ c, 1 ≤ c → min s (m - (c - 1) * s) - min s (m - c * s) = if c = a + 1 then b else if c = a then s - b else 0 := fun c hc1 ↦ by
      have : (c - 1) * s + s = c * s := by rw [← add_one_mul, Nat.sub_add_cancel hc1]
      split_ifs with h1 h2
      · subst h1; have : (a + 1 - 1) * s = a * s := (by simp); have : (a + 1) * s = a * s + s := (by ring); omega
      · subst h2; omega
      · rcases lt_or_gt_of_ne h2 with hlt | hgt
        · have : (c + 1) * s ≤ a * s := Nat.mul_le_mul_right s hlt; have : (c + 1) * s = c * s + s := (by ring); omega
        · have : (a + 1) * s ≤ (c - 1) * s := Nat.mul_le_mul_right s (by omega); have : (a + 1) * s = a * s + s := (by ring); omega
    have hrew : ∀ c ∈ Finset.Icc 1 (p - 1), ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) * w (min s (m - (c - 1) * s) - min s (m - c * s)) =
        (if c = a + 1 then ((-1 : ZMod p) ^ (a + 2)) * ((a + 1 : ℕ) : ZMod p) * w b else 0) + (if c = a then ((-1 : ZMod p) ^ (a + 1)) * (a : ZMod p) * w (s - b) else 0) :=
      fun c hc ↦ by rw [hL c (Finset.mem_Icc.mp hc).1]; split_ifs <;> simp_all [w] <;> omega
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hwsb : w (s - b) = w b := by
      dsimp only [w]; rw [show (-1 : ZMod p) ^ (s - b + 1) = -((-1 : ZMod p) ^ (b + 1)) from mul_right_cancel₀ (pow_ne_zero _ (by simp) : (-1 : ZMod p) ^ (b + 1) ≠ 0)
        (by rw [← pow_add, show s - b + 1 + (b + 1) = s + 2 by omega, pow_add, hs_odd.neg_one_pow, neg_mul, ← pow_add, ← two_mul, pow_mul]; ring),
        Nat.cast_sub hb_lt.le, hs_zm, zero_sub, neg_mul_neg]
    rw [hwsb, show w m = (-1 : ZMod p) ^ a * w b by dsimp only [w]; rw [hm_eq, show a * s + b + 1 = s * a + (b + 1) by ring, pow_add, pow_mul, hs_odd.neg_one_pow, Nat.cast_add, Nat.cast_mul, hs_zm, mul_zero, zero_add]; ring]
    by_cases hb0 : b = 0
    · simp [w, hb0]
    · have ha_lt : a < p := by by_contra h; have := Nat.mul_le_mul_right s (not_lt.mp h); omega
      rw [show (if a + 1 ∈ Finset.Icc 1 (p - 1) then ((-1 : ZMod p) ^ (a + 2)) * ((a + 1 : ℕ) : ZMod p) * w b else 0) = ((-1 : ZMod p) ^ (a + 2)) * ((a + 1 : ℕ) : ZMod p) * w b by
            split_ifs with h <;> [rfl; (rw [show a + 1 = p by simp [Finset.mem_Icc] at h; omega, ZMod.natCast_self]; simp)],
          show (if a ∈ Finset.Icc 1 (p - 1) then ((-1 : ZMod p) ^ (a + 1)) * (a : ZMod p) * w b else 0) = ((-1 : ZMod p) ^ (a + 1)) * (a : ZMod p) * w b by
            split_ifs with h <;> [rfl; (rw [show a = 0 by simp [Finset.mem_Icc] at h; omega]; simp)],
          show a + 2 = a + 1 + 1 by omega, pow_succ, pow_succ]; push_cast; ring
  rw [sdim_eq_sum_of_le p ⟨p * s, hu⟩ (le_max_left _ _)]
  have hRHS : ∀ c, sdim p (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) c) =
      ∑ m ∈ Finset.Icc 1 B, (blockCount u m : ZMod p) * w (min s (m - (c - 1) * s) - min s (m - c * s)) := fun c ↦ by
    rw [sdim_eq_sum_of_le p (isUnipotent_bottomLayerMap (commute_pow_sub_one u s) ⟨p * s, hu⟩ c) (le_trans (le_trans (Submodule.finrank_quotient_le _) (Submodule.finrank_le _)) (le_max_left _ _))]
    simp_rw [blockCount_bottomLayerMap_eq_sum p ⟨p * s, hu⟩ i c _ (le_max_left _ _), Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; exact hJsum _ (le_trans (by have : s ≤ p * s := Nat.le_mul_of_pos_left s hp.pos; omega) (le_max_right _ _))
  rw [Finset.sum_congr rfl fun c _ ↦ by rw [hRHS c, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; by_cases hgt : p * s < m
  · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hu hgt]; simp
  · simp_rw [mul_left_comm _ (blockCount u m : ZMod p), ← Finset.mul_sum, ← hsingle m (not_lt.mp hgt)]

/-- **Square-Zero Layer Lemma**: read-off for `(u^(p^i) - 1)^2 = 0`. -/
theorem square_zero_layer_readoff (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] (i : ℕ) {u : Module.End K M} (hu2 : (u ^ (p ^ i) - 1) ^ 2 = 0) :
    let F₁ := bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) 1
    let F₂ := bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) 2
    (∀ m, 2 * p ^ i < m → blockCount u m = 0) ∧ (∀ k, 1 ≤ k → k ≤ p ^ i → blockCount u (p ^ i + k) = blockCount F₂ k) ∧
    (∀ k, 1 ≤ k → k < p ^ i → blockCount u k + blockCount F₂ (p ^ i - k) = blockCount F₁ k) ∧ (blockCount u (p ^ i) = blockCount F₁ (p ^ i)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le; let s := p ^ i; have hs : 1 ≤ s := pow_pos (Fact.out : p.Prime).pos i
  have hsub2 : (u - 1) ^ (2 * s) = 0 := by rw [mul_comm, pow_mul, sub_one_pow_prime_pow p u i]; exact hu2
  have hsubp : (u - 1) ^ (p * s) = 0 := by rw [show p * s = 2 * s + (p - 2) * s by rw [← add_mul, Nat.add_sub_of_le hp2], pow_add, hsub2, zero_mul]
  have htop : ∀ c m₀, m₀ ≤ 2 * s → 1 ≤ m₀ → (min s (m₀ - (c - 1) * s) - min s (m₀ - c * s) = s) →
      (∀ m, m ≤ 2 * s → m ≠ m₀ → min s (m - (c - 1) * s) - min s (m - c * s) < s) →
      blockCount (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) c) s = blockCount u m₀ := fun c m₀ hm₀ hm1 hEq hLt ↦ by
    rw [blockCount_bottomLayerMap_eq_sum p ⟨2 * s, hsub2⟩ i c s (B := max (finrank K M) (2 * s)) (le_max_left _ _), Finset.sum_eq_single m₀]
    · rw [hEq, blockCount_jordanBlock K hs s]; simp
    · intro m _ hne; by_cases hgt : 2 * s < m
      · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hsub2 hgt, zero_mul]
      · set L := min s (m - (c - 1) * s) - min s (m - c * s); have := hLt m (not_lt.mp hgt) hne
        by_cases hL0 : L = 0 <;> [rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) s, mul_zero];
          rw [blockCount_jordanBlock K (by omega : 0 < L) s, if_neg (by omega), mul_zero]]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hm1, le_trans hm₀ (le_max_right _ _)⟩) h
  have hF2 : ∀ k, 1 ≤ k → k ≤ s → blockCount (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) 2) k = blockCount u (s + k) := fun k hk1 hks ↦ by
    rcases lt_or_eq_of_le hks with hlt | rfl
    · rw [blockCount_bottomLayerMap_lt p hsubp (by decide) hp2 hk1 hlt, show 2 - 1 = 1 by rfl, mul_one]
      split_ifs with h2p <;> [rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hsub2 (by omega), add_zero]; exact add_zero _]
    · rw [← two_mul]; exact htop 2 (2 * s) le_rfl (by omega) (by rw [show (2 - 1) * s = s by omega]; omega) (fun m hm hne ↦ by rw [show (2 - 1) * s = s by omega]; omega)
  refine ⟨fun m hm ↦ blockCount_eq_zero_of_sub_one_pow_eq_zero hsub2 hm, fun k hk1 hks ↦ (hF2 k hk1 hks).symm, fun k hk1 hks ↦ ?_,
    (htop 1 s (by omega) hs (by simp) (fun m hm hne ↦ by rw [show (1 - 1) * s = 0 by omega, Nat.sub_zero, one_mul]; omega)).symm⟩
  rw [blockCount_bottomLayerMap_lt p hsubp le_rfl (by omega) hk1 hks, if_pos (by omega : 1 < p),
    hF2 (s - k) (by omega) (by omega), show s * (1 - 1) + k = k by simp, show s * (1 + 1) - k = s + (s - k) by omega]

end CoreLayerTheorems

section DeltaAdicLayers
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

@[expose] abbrev DeltaLayer (p : ℕ) (u : Module.End K M) (a : ℕ) : Type _ :=
  LinearMap.range ((u ^ p - 1) ^ a) ⧸ (LinearMap.range ((u ^ p - 1) ^ (a + 1))).comap (LinearMap.range ((u ^ p - 1) ^ a)).subtype

def deltaLayerMap (p : ℕ) (u : Module.End K M) (a : ℕ) : Module.End K (DeltaLayer p u a) :=
  have hmaps : ∀ k, Submodule.map u (LinearMap.range ((u ^ p - 1) ^ k)) ≤ LinearMap.range ((u ^ p - 1) ^ k) :=
    fun k _ ⟨_, ⟨w, rfl⟩, h⟩ ↦ ⟨u w, h ▸ by simpa [Module.End.mul_apply] using LinearMap.congr_fun ((commute_pow_sub_one u p).pow_left k).eq w⟩
  Submodule.mapQ _ _ (u.restrict fun v hv ↦ hmaps a ⟨v, hv, rfl⟩) (fun v hv ↦ hmaps (a + 1) ⟨v.1, hv, rfl⟩)

@[simp] theorem deltaLayerMap_mkQ (p : ℕ) (u : Module.End K M) (a : ℕ) (v : LinearMap.range ((u ^ p - 1) ^ a)) :
    deltaLayerMap p u a (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨u v.1, let ⟨w, hw⟩ := v.2; ⟨u w, hw ▸ by
        simpa [Module.End.mul_apply] using LinearMap.congr_fun ((commute_pow_sub_one u p).pow_left a).eq w⟩⟩ := rfl

/-- **Lemma R2.1 (`Δ`-adic Layer Criterion)**: `blockCount (gr^a u) s = blockCount u (p*a + s)` for `1 ≤ s ≤ p - 1`. -/
theorem deltaLayer_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] {u : Module.End K M} (hu : IsUnipotent u) (a : ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) :
    blockCount (deltaLayerMap p u a) s = blockCount u (p * a + s) := by
  classical
  have hsingle : ∀ m, blockCount (deltaLayerMap p (jordanBlock K m) a) s = blockCount (jordanBlock K (min p (m - p * a))) s := fun m ↦ by
    have hD : ∀ k, ((jordanBlock K m) ^ p - 1) ^ k = shift K m ^ (p * k) := fun k ↦ by have h1 := sub_one_pow_prime_pow p (jordanBlock K m) 1; rw [pow_one, jordanBlock_sub_one] at h1; rw [← h1, ← pow_mul]
    rw [show min p (m - p * a) = (m - p * a) - (m - p * (a + 1)) by have : p * (a + 1) = p * a + p := (by ring); omega]
    exact blockCount_conj _ _
      (jordanSliceEquiv m (m - p * (a + 1)) (m - p * a) (by have : p * a ≤ p * (a + 1) := Nat.mul_le_mul_left p (Nat.le_succ a); omega) (Nat.sub_le _ _) _ _ (fun v ↦ by rw [hD a, mem_range_shift_pow_iff]) (fun v ↦ by change v.1 ∈ LinearMap.range _ ↔ _; rw [hD (a + 1), mem_range_shift_pow_iff]))
      (jordanSliceEquiv_map m _ _ _ _ _ _ _ _ (deltaLayerMap p (jordanBlock K m) a) fun v ↦ ⟨⟨jordanBlock K m v.1, let ⟨w, hw⟩ := v.2; ⟨jordanBlock K m w, hw ▸ by simpa [Module.End.mul_apply] using LinearMap.congr_fun ((commute_pow_sub_one (jordanBlock K m) p).pow_left a).eq w⟩⟩, rfl, rfl⟩) s
  obtain ⟨k, d, e, hpos, he, _⟩ := exists_piMap_jordanBlock hu
  have heD := intertwine_pow e.toLinearMap fun x ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, intertwine_pow e.toLinearMap he p x]
  have heD' : ∀ n y, e.symm (((LinearMap.piMap (fun j ↦ jordanBlock K (d j)) ^ p - 1) ^ n) y) = ((u ^ p - 1) ^ n) (e.symm y) := fun n y ↦ e.injective (by rw [e.apply_symm_apply, heD, e.apply_symm_apply])
  let eC : DeltaLayer p u a ≃ₗ[K] DeltaLayer p (LinearMap.piMap fun j ↦ jordanBlock K (d j)) a := subquotEquiv e _ _ _ _
    (fun _ ⟨w, hw⟩ ↦ ⟨e w, (heD a w).symm.trans (congrArg e hw)⟩) (fun _ ⟨w, hw⟩ ↦ ⟨e w, by rw [← heD, hw]⟩)
    (fun _ ⟨w, hw⟩ ↦ ⟨e.symm w, (heD' a w).symm.trans (congrArg e.symm hw)⟩) (fun _ ⟨w, hw⟩ ↦ ⟨e.symm w, by rw [← heD', hw]⟩)
  have hpiD : ∀ n, (LinearMap.piMap (fun j ↦ jordanBlock K (d j)) ^ p - 1) ^ n = LinearMap.piMap fun j ↦ (jordanBlock K (d j) ^ p - 1) ^ n := fun n ↦ by
    rw [piMap_pow, show LinearMap.piMap (fun j ↦ jordanBlock K (d j) ^ p) - 1 = LinearMap.piMap fun j ↦ jordanBlock K (d j) ^ p - 1 by ext x j; simp, piMap_pow]
  let ePi : DeltaLayer p (LinearMap.piMap fun j ↦ jordanBlock K (d j)) a ≃ₗ[K] ∀ j, DeltaLayer p (jordanBlock K (d j)) a :=
    subquotPiEquiv _ _ _ _ (fun j _ ⟨w, hw⟩ ↦ ⟨w j, by rw [hpiD] at hw; exact congr_fun hw j⟩) (fun j _ ⟨w, hw⟩ ↦ ⟨w j, by rw [hpiD] at hw; exact congr_fun hw j⟩)
      (fun j _ ⟨w, hw⟩ ↦ ⟨LinearMap.single K _ j w, by rw [hpiD]; ext l; by_cases h : l = j <;> [subst h; skip] <;> simp [h, hw, Pi.single_eq_of_ne]⟩)
      (fun j _ ⟨w, hw⟩ ↦ ⟨LinearMap.single K _ j w, by rw [hpiD]; ext l; by_cases h : l = j <;> [subst h; skip] <;> simp [h, hw, Pi.single_eq_of_ne]⟩)
  rw [blockCount_conj _ _ eC (fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨w, rfl⟩; change Submodule.Quotient.mk (⟨e (u w.1), _⟩ : _) = _; congr 1; exact Subtype.ext (he w.1)) s,
    blockCount_conj _ _ ePi (fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; ext j; rfl) s, blockCount_piMap, blockCount_conj u _ e he (p * a + s), blockCount_piMap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hsingle (d j), blockCount_jordanBlock K (hpos j) (p * a + s)]; set L := min p (d j - p * a)
  by_cases hL0 : L = 0 <;> [rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) s, if_neg (by dsimp [L] at hL0; omega)];
    (rw [blockCount_jordanBlock K (by omega : 0 < L) s]; have hiff : s = L ↔ p * a + s = d j := (by dsimp [L]; omega); by_cases h : s = L <;> simp [h, hiff.mp, mt hiff.mpr])]

theorem inIp_iff_deltaLayer_free (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] {u : Module.End K M} (hu : IsUnipotent u) :
    InIp p u ↔ ∀ a s, 1 ≤ s → s ≤ p - 1 → blockCount (deltaLayerMap p u a) s = 0 := by
  have hp : p.Prime := Fact.out; refine ⟨fun hIp a s hs1 hsp ↦ ?_, fun hfree m hnd ↦ ?_⟩
  · rw [deltaLayer_blockCount p hu a hs1 hsp]; exact hIp _ fun h ↦ by have := Nat.le_of_dvd hs1 ((Nat.dvd_add_right (dvd_mul_right p a)).mp h); omega
  · have hm : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
    have hs1 : 1 ≤ m % p := Nat.pos_of_ne_zero fun h ↦ hnd (by rw [hm, h, add_zero]; exact dvd_mul_right p _)
    rw [hm, ← deltaLayer_blockCount p hu (m / p) hs1 (by have := Nat.mod_lt m hp.pos; omega)]; exact hfree (m / p) (m % p) hs1 (by have := Nat.mod_lt m hp.pos; omega)

end DeltaAdicLayers

section SdimSP
variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

@[expose] noncomputable def sdimSP [FiniteDimensional K M] (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) : ZMod p :=
  ∑ c ∈ Finset.Icc 1 (p - 1), ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p)) * sdim p (bottomLayerMap D x hDx c)

theorem commute_exteriorPower_map_diff {D x : Module.End K M} (hDx : Commute D x) (n : ℕ) : Commute (exteriorPower.map n (1 + D) - 1) (exteriorPower.map n x) :=
  (show Commute (exteriorPower.map n (1 + D)) (exteriorPower.map n x) by rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← exteriorPower.map_comp, ← exteriorPower.map_comp]; congr 1; exact ((Commute.one_left x).add_left hDx).eq).sub_left (Commute.one_left _)

@[expose] noncomputable def sdimSPPoly [FiniteDimensional K M] (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) : Polynomial (ZMod p) :=
  ∑ n ∈ Finset.range (finrank K M + 1), C (sdimSP p (exteriorPower.map n (1 + D) - 1) (exteriorPower.map n x) (commute_exteriorPower_map_diff hDx n)) * X ^ n

theorem coeff_sdimSPPoly_eq_sdimSP [FiniteDimensional K M] (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) (n : ℕ) :
    (sdimSPPoly p D x hDx).coeff n = sdimSP p (exteriorPower.map n (1 + D) - 1) (exteriorPower.map n x) (commute_exteriorPower_map_diff hDx n) := by
  simp only [sdimSPPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq]; split_ifs with hlt
  · rfl
  · haveI : Subsingleton (⋀[K]^n M) := Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt (by simp [Finset.mem_range] at hlt; omega)])
    symm; exact Finset.sum_eq_zero fun c _ ↦ by
      haveI : Subsingleton (BottomLayer (exteriorPower.map n (1 + D) - 1) c) := ⟨fun a b ↦ by rcases Submodule.Quotient.mk_surjective _ a with ⟨u, rfl⟩; rcases Submodule.Quotient.mk_surjective _ b with ⟨v, rfl⟩; congr 1; exact Subtype.ext (Subsingleton.elim u.1 v.1)⟩
      rw [sdim, Module.finrank_zero_of_subsingleton]; simp

theorem sdimSP_conj [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ) {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) :
    sdimSP p DM xM hM = sdimSP p DN xN hN :=
  Finset.sum_congr rfl fun c _ ↦ congrArg _ (sdim_conj p _ _ (bottomLayerEquiv DM DN e heD c) (bottomLayerEquiv_map hM hN e heD hex c))

theorem sdimSP_prodMap [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ) {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) :
    sdimSP p (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN) (commute_prodMap hM hN) = sdimSP p DM xM hM + sdimSP p DN xN hN := by
  rw [sdimSP, sdimSP, sdimSP, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ by rw [← mul_add, sdim_conj p _ _ (bottomLayerProdEquiv DM DN c) (bottomLayerProdEquiv_map hM hN c),
    sdim_prodMap p (isUnipotent_bottomLayerMap hM hxM c) (isUnipotent_bottomLayerMap hN hxN c)]

theorem sdimSP_piMap {ι : Type*} [Fintype ι] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    (p : ℕ) {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i)) (hx : ∀ i, IsUnipotent (x i)) :
    sdimSP p (LinearMap.piMap D) (LinearMap.piMap x) (commute_piMap hDx) = ∑ i : ι, sdimSP p (D i) (x i) (hDx i) := by
  classical; rw [sdimSP]
  have ht : ∀ c, sdim p (bottomLayerMap (LinearMap.piMap D) (LinearMap.piMap x) (commute_piMap hDx) c) = ∑ i : ι, sdim p (bottomLayerMap (D i) (x i) (hDx i) c) := fun c ↦ by
    rw [sdim_conj p _ _ (bottomLayerPiEquiv D c) (bottomLayerPiEquiv_map hDx c)]; exact sdim_piMap p _ fun i ↦ isUnipotent_bottomLayerMap (hDx i) (hx i) c
  simp_rw [ht, Finset.mul_sum]; rw [Finset.sum_comm]; rfl

theorem commute_dualMap {D x : Module.End K M} (hDx : Commute D x) : Commute D.dualMap x.dualMap := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Module.Dual.transpose_comp, ← Module.Dual.transpose_comp]; exact congrArg Module.Dual.transpose hDx.eq.symm

/-- Duality invariance of `sdimSP`: `sdimSP p D* x* = sdimSP p D x`. -/
theorem sdimSP_dualMap [FiniteDimensional K M] (p : ℕ) {D x : Module.End K M} (hDx : Commute D x) (hDx_dual : Commute D.dualMap x.dualMap) :
    sdimSP p D.dualMap x.dualMap hDx_dual = sdimSP p D x hDx := by
  classical; refine Finset.sum_congr rfl fun c hc ↦ congrArg _ ?_; have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  have hraw : ∀ (v : layerNum D c) (φ : layerNum D.dualMap c) u, (D ^ (c - 1)) u = v.1 → ∀ ψ, (D.dualMap ^ (c - 1)) ψ = φ.1 → ψ v.1 = φ.1 u :=
    fun _ _ _ hu _ hψ ↦ by rw [← hu, ← dualMap_pow_apply, hψ]
  let lv (v : layerNum D c) (φ : layerNum D.dualMap c) : K := (Classical.choose φ.2.2) v.1
  have hlv_psi : ∀ v φ ψ, (D.dualMap ^ (c - 1)) ψ = φ.1 → lv v φ = ψ v.1 := fun v φ ψ hψ ↦ let ⟨u, hu⟩ := v.2.2; (hraw v φ u hu _ (Classical.choose_spec φ.2.2)).trans (hraw v φ u hu ψ hψ).symm
  have hlv_u : ∀ v φ u, (D ^ (c - 1)) u = v.1 → lv v φ = φ.1 u := fun v φ u hu ↦ hraw v φ u hu _ (Classical.choose_spec φ.2.2)
  let pairMap : BottomLayer D c →ₗ[K] Module.Dual K (BottomLayer D.dualMap c) := (layerDen D c).liftQ
    { toFun := fun v ↦ (layerDen D.dualMap c).liftQ
        { toFun := lv v, map_add' := fun φ₁ φ₂ ↦ let ⟨u, hu⟩ := v.2.2; by rw [hlv_u v (φ₁ + φ₂) u hu, hlv_u v φ₁ u hu, hlv_u v φ₂ u hu]; rfl
          map_smul' := fun a φ ↦ let ⟨u, hu⟩ := v.2.2; by rw [hlv_u v (a • φ) u hu, hlv_u v φ u hu]; simp }
        (fun φ hφ ↦ by obtain ⟨u, hu⟩ := v.2.2; obtain ⟨η, hη⟩ := hφ.2; change lv v φ = 0; rw [hlv_u v φ u hu, ← hη, dualMap_pow_apply, ← Nat.sub_add_cancel hc1, pow_succ', Module.End.mul_apply, hu, LinearMap.mem_ker.mp v.2.1, map_zero])
      map_add' := fun _ _ ↦ LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨φ, rfl⟩; change lv _ φ = lv _ φ + lv _ φ; simp [lv, map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨φ, rfl⟩; change lv _ φ = _ * lv _ φ; simp [lv, map_smul] }
    (fun v hv ↦ LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨φ, rfl⟩; obtain ⟨w, hw⟩ := hv.2; obtain ⟨ψ, hψ⟩ := φ.2.2; change lv v φ = 0; rw [hlv_psi v φ ψ hψ, ← hw, ← dualMap_pow_apply, show D.dualMap ^ c = D.dualMap * D.dualMap ^ (c - 1) by rw [← pow_succ', Nat.sub_add_cancel hc1], Module.End.mul_apply, hψ, LinearMap.mem_ker.mp φ.2.1, LinearMap.zero_apply])
  have hinj : Function.Injective pairMap := (injective_iff_map_eq_zero pairMap).mpr fun z hz ↦ by
    rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩; rw [Submodule.Quotient.mk_eq_zero]; refine ⟨v.2.1, ?_⟩; by_contra hnot
    let q := (LinearMap.range (D ^ c)).mkQ; have hqv : q v.1 ≠ 0 := fun h0 ↦ hnot ((Submodule.Quotient.mk_eq_zero _).mp h0)
    obtain ⟨g, hg⟩ := (LinearMap.toSpanSingleton K _ (q v.1)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr fun a b hab ↦ by have h := sub_eq_zero.mpr hab; rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, ← sub_smul, smul_eq_zero] at h; exact sub_eq_zero.mp (h.resolve_right hqv))
    let ψ : Module.Dual K M := g.comp q
    have hψk : (D.dualMap ^ c) ψ = 0 := LinearMap.ext fun w ↦ by rw [dualMap_pow_apply, LinearMap.zero_apply]; change g (q ((D ^ c) w)) = 0; rw [show q ((D ^ c) w) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩, map_zero]
    let φ : layerNum D.dualMap c := ⟨(D.dualMap ^ (c - 1)) ψ, ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hc1, hψk], ⟨ψ, rfl⟩⟩⟩
    have h0 : lv v φ = 0 := by simpa [pairMap] using LinearMap.congr_fun hz (Submodule.Quotient.mk φ)
    rw [hlv_psi v φ ψ rfl] at h0; exact one_ne_zero (h0.symm.trans (by simpa [ψ] using LinearMap.congr_fun hg 1))
  have hfin : finrank K (BottomLayer D c) = finrank K (Module.Dual K (BottomLayer D.dualMap c)) := by
    rw [Subspace.dual_finrank_eq]; have h1 := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + D) hc1; have h2 := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + D.dualMap) hc1
    rw [add_sub_cancel_left] at h1 h2; rw [h1, h2, show 1 + D.dualMap = (1 + D).dualMap by ext ψ v; simp, blockCount_dualMap]
  let eDual := LinearEquiv.ofBijective pairMap ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  symm; rw [sdim_conj p _ _ eDual (fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩; refine LinearMap.ext fun w ↦ ?_; rcases Submodule.Quotient.mk_surjective _ w with ⟨φ, rfl⟩; obtain ⟨ψ, hψ⟩ := φ.2.2; change lv ⟨x v.1, _⟩ φ = lv v ⟨x.dualMap φ.1, _⟩; rw [hlv_psi _ φ ψ hψ, hlv_psi v _ (x.dualMap ψ) (by rw [← hψ, ← Module.End.mul_apply, ← Module.End.mul_apply, (hDx_dual.pow_left (c - 1)).eq])]; rfl), sdim_dualMap]

theorem sdimSP_baseChange {K₀ K M : Type*} [Field K₀] [Field K] [Algebra K₀ K] [AddCommGroup M] [Module K₀ M] [FiniteDimensional K₀ M]
    (p : ℕ) {D x : Module.End K₀ M} (hDx : Commute D x) (hDxK : Commute (D.baseChange K) (x.baseChange K)) :
    sdimSP p (D.baseChange K) (x.baseChange K) hDxK = sdimSP p D x hDx :=
  Finset.sum_congr rfl fun c hc ↦ congrArg _ (by
    obtain ⟨eB, heB⟩ := bottomLayerMap_baseChange_equiv hDx hDxK (Finset.mem_Icc.mp hc).1
    rw [← sdim_conj p _ _ eB heB, sdim, sdim, Module.finrank_baseChange]; exact Finset.sum_congr rfl fun d _ ↦ by rw [blockCount_baseChange])

end SdimSP

end

end JordanCore
