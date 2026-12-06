module

public import JordanCore.Defs
public import JordanCore.Exterior
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.Complex.Module
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.Layers
import JordanCore.Restriction
import JordanCore.TensorJordan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # OddPJordan.Research.GreenRingAndQ12
Real semisimplified Green ring `GrAlg K p N` (`Gr(𝒞̄) ⊗ ℝ` at level `N`), spectral decomposition
`n1_contra_prop62`, Q12 level-`N` equivalence `n1_contra_cor63`, and `§7.2` corollaries
`n1_contra_sec72_hereditary` and `n1_contra_sec72_mid_even`. Reuses
`JordanCore.TensorJordan.n1_tensor_jordanBlock_iff` directly. -/

namespace OddPJordan

open Module JordanCore
open scoped TensorProduct

section PrivateHelpers

variable {K : Type*} [Field K]

private lemma sub_one_pow_prime_pow_extMap {M : Type*} [AddCommGroup M] [Module K M]
    (p N : ℕ) [Fact p.Prime] [CharP K p] {f : Module.End K M} (hf : (f - 1) ^ (p ^ N) = 0) (r : ℕ) :
    (extMap r f - 1) ^ (p ^ N) = 0 := by
  have hf1 : f ^ (p ^ N) = 1 := sub_eq_zero.mp ((sub_one_pow_prime_pow p f N).symm.trans hf)
  rw [sub_one_pow_prime_pow p (extMap r f) N, extMap_pow, hf1, extMap_one, sub_self]

private lemma sub_one_pow_prime_pow_piMap {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] (p N : ℕ) [Fact p.Prime] [CharP K p]
    {f : ∀ i, Module.End K (P i)} (hf : ∀ i, (f i - 1) ^ (p ^ N) = 0) :
    (LinearMap.piMap f - 1) ^ (p ^ N) = 0 := by
  have h1 : ∀ i, f i ^ (p ^ N) = 1 := fun i ↦ sub_eq_zero.mp ((sub_one_pow_prime_pow p (f i) N).symm.trans (hf i))
  have hpow : ∀ k, LinearMap.piMap f ^ k = LinearMap.piMap fun i ↦ f i ^ k := fun k ↦ by
    induction k with
    | zero => ext x i; simp
    | succ k ih => rw [pow_succ', ih]; ext x i; simp [pow_succ']
  rw [sub_one_pow_prime_pow p (LinearMap.piMap f) N, hpow]; ext x i; simp [h1 i]

private lemma prop61_halfSpin_iff_sameModIp {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p] {u : Module.End K M}
    (hu : IsUnipotent u) (hnotIp : ¬ InIp p u) :
    (∀ c, blockCount (extEven u) c = blockCount (extOdd u) c) ↔ SameModIp p (extEven u) (extOdd u) := by
  refine ⟨fun h c _ ↦ h c, fun hsame ↦ prop61_res_injective_on_Ip p (isUnipotent_extEven hu) (isUnipotent_extOdd hu) hsame fun k ↦ ?_⟩
  rw [extEven_pow, extOdd_pow]
  have hp : p.Prime := Fact.out
  obtain ⟨d, hd_nd, hd_ne⟩ : ∃ d, ¬ p ∣ d ∧ blockCount u d ≠ 0 := by
    by_contra hall; apply hnotIp; intro c hc; by_contra hne; exact hall ⟨c, hc, hne⟩
  obtain ⟨R, _, _, _, g, e, hg, he⟩ := exists_prodMap_jordanBlock_of_blockCount_pos hu (Nat.pos_of_ne_zero hd_ne)
  have he_p : ∀ x, e ((u ^ p) x) = LinearMap.prodMap (jordanBlock K d ^ p) (g ^ p) (e x) := by
    have hpow : ∀ t x, e ((u ^ t) x) = LinearMap.prodMap (jordanBlock K d ^ t) (g ^ t) (e x) := fun t ↦ by
      induction t with
      | zero => intro _; rfl
      | succ t ih => intro x; rw [pow_succ', Module.End.mul_apply, he, ih]; ext <;> simp [pow_succ']
    exact hpow p
  have hr_pos : 0 < d % p := Nat.pos_of_ne_zero fun h0 ↦ hd_nd (Nat.dvd_of_mod_eq_zero h0)
  have hr_lt : d % p < p := Nat.mod_lt d hp.pos
  obtain ⟨b, hb_odd, hb_pos⟩ : ∃ b, Odd b ∧ 0 < blockCount (jordanBlock K d ^ p) b := by
    by_cases hq : Even (d / p)
    · refine ⟨d / p + 1, hq.add_one, ?_⟩
      rw [blockCount_jordanBlock_pow_prime p d (Nat.succ_pos _), if_pos rfl, if_neg (by omega), add_zero]; exact hr_pos
    · have hqo : Odd (d / p) := Nat.not_even_iff_odd.mp hq
      have hq1 : 1 ≤ d / p := by rcases hqo with ⟨t, ht⟩; omega
      refine ⟨d / p, hqo, ?_⟩
      rw [blockCount_jordanBlock_pow_prime p d hq1, if_neg (by omega), if_pos rfl, zero_add]; omega
  have hup_b : 0 < blockCount (u ^ p) b := by
    rw [blockCount_conj _ _ e he_p b, blockCount_prodMap]; omega
  obtain ⟨R', _, _, _, g', e', hg', he'⟩ := exists_prodMap_jordanBlock_of_blockCount_pos (isUnipotent_pow_prime p hu) hup_b
  let e'' := e'.trans (LinearEquiv.prodComm K (Fin b → K) R')
  have he'' : ∀ x, e'' ((u ^ p) x) = LinearMap.prodMap g' (jordanBlock K b) (e'' x) := fun x ↦ by
    simp only [e'', LinearEquiv.trans_apply, he']; rfl
  rw [blockCount_extEven_conj e'' he'' k, blockCount_extOdd_conj e'' he'' k]
  exact blockCount_extEven_prodMap_eq_extOdd_of_odd_finrank hg' (isUnipotent_jordanBlock K b) (by simpa using hb_odd) k

private theorem simultaneous_orth_diag {ι : Type*} :
    ∀ (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = n → ∀ (T : ι → E →ₗ[ℝ] E), (∀ i, (T i).IsSymmetric) → (∀ i j, T i ∘ₗ T j = T j ∘ₗ T i) →
      ∃ (b : OrthonormalBasis (Fin n) ℝ E) (lam : Fin n → ι → ℝ), ∀ (k : Fin n) (i : ι), T i (b k) = lam k i • b k := by
  intro n; induction n using Nat.strong_induction_on with | h n ih =>
    intro E _ _ _ hfin T hsym hcomm
    by_cases hall : ∀ i, ∃ c : ℝ, T i = c • LinearMap.id
    · choose c hc using hall
      exact ⟨(stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin]; exact hfin)),
        fun _ i ↦ c i, fun k i ↦ by rw [hc i]; simp⟩
    · obtain ⟨i₀, hi₀⟩ := Classical.not_forall.mp hall
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
        haveI : Subsingleton E := Module.finrank_zero_iff.mp (hfin.trans hn0)
        exact hi₀ ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
      let μ : ℝ := (hsym i₀).eigenvalues hfin ⟨0, hn_pos⟩
      have hμ_eig := (hsym i₀).hasEigenvalue_eigenvalues hfin ⟨0, hn_pos⟩
      let W : Submodule ℝ E := Module.End.eigenspace (T i₀) μ
      have hW_pos : 0 < finrank ℝ W := by
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ_eig)
        exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
      have hW_lt : finrank ℝ W < n := by
        by_contra hge
        have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le W; omega)
        exact hi₀ ⟨μ, LinearMap.ext fun x ↦ Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top)⟩
      have hW_inv : ∀ i, ∀ x ∈ W, T i x ∈ W := fun i x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have h := LinearMap.congr_fun (hcomm i₀ i) x; simp only [LinearMap.comp_apply] at h; rw [h, hx, map_smul]
      have hWp_inv : ∀ i, ∀ x ∈ Wᗮ, T i x ∈ Wᗮ := fun i x hx ↦
        Submodule.mem_orthogonal.mpr fun u hu ↦ by rw [← (hsym i) u x]; exact Submodule.mem_orthogonal.mp hx _ (hW_inv i u hu)
      have hsum_dim : finrank ℝ W + finrank ℝ Wᗮ = n := by rw [← hfin]; exact Submodule.finrank_add_finrank_orthogonal W
      obtain ⟨bW, lamW, hbW⟩ := ih (finrank ℝ W) hW_lt W rfl (fun i ↦ (T i).restrict (hW_inv i))
        (fun i x y ↦ hsym i x.1 y.1) (fun i j ↦ LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hcomm i j) x.1))
      obtain ⟨bWp, lamWp, hbWp⟩ := ih (finrank ℝ Wᗮ) (by omega) Wᗮ rfl (fun i ↦ (T i).restrict (hWp_inv i))
        (fun i x y ↦ hsym i x.1 y.1) (fun i j ↦ LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hcomm i j) x.1))
      let eIdx : Fin (finrank ℝ W) ⊕ Fin (finrank ℝ Wᗮ) ≃ Fin n := finSumFinEquiv.trans (finCongr hsum_dim)
      let vecs : Fin n → E := fun k ↦ Sum.elim (fun j ↦ (bW j).1) (fun j ↦ (bWp j).1) (eIdx.symm k)
      have horth : Orthonormal ℝ vecs := orthonormal_iff_ite.mpr fun a b ↦ by
        cases ha : eIdx.symm a with
        | inl ja => cases hb : eIdx.symm b with
          | inl jb =>
            have hEq : a = b ↔ ja = jb := ⟨fun h ↦ Sum.inl.inj (h ▸ ha.symm.trans hb), fun h ↦ eIdx.symm.injective (ha.trans (h ▸ hb.symm))⟩
            simpa [vecs, ha, hb, hEq] using orthonormal_iff_ite.mp bW.orthonormal ja jb
          | inr jb =>
            have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
            simp only [vecs, ha, hb, Sum.elim_inl, Sum.elim_inr, hne, ↓reduceIte]
            exact Submodule.inner_right_of_mem_orthogonal (bW ja).2 (bWp jb).2
        | inr ja => cases hb : eIdx.symm b with
          | inl jb =>
            have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
            simp only [vecs, ha, hb, Sum.elim_inl, Sum.elim_inr, hne, ↓reduceIte]
            exact Submodule.inner_left_of_mem_orthogonal (bW jb).2 (bWp ja).2
          | inr jb =>
            have hEq : a = b ↔ ja = jb := ⟨fun h ↦ Sum.inr.inj (h ▸ ha.symm.trans hb), fun h ↦ eIdx.symm.injective (ha.trans (h ▸ hb.symm))⟩
            simpa [vecs, ha, hb, hEq] using orthonormal_iff_ite.mp bWp.orthonormal ja jb
      let bAll : OrthonormalBasis (Fin n) ℝ E := OrthonormalBasis.mkOfOrthogonalEqBot horth (eq_bot_iff.mpr fun x hx ↦ by
        have hxW : x ∈ Wᗮ := Submodule.mem_orthogonal.mpr fun w hw ↦ by
          have hw_eq : w = ∑ j, bW.repr ⟨w, hw⟩ j • (bW j).1 := by simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩).symm
          rw [hw_eq, sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ by
            rw [real_inner_smul_left, Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨eIdx (Sum.inl j), by simp [vecs]⟩) hx, mul_zero]
        have hx_eq : x = ∑ j, bWp.repr ⟨x, hxW⟩ j • (bWp j).1 := by simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (bWp.sum_repr ⟨x, hxW⟩).symm
        rw [Submodule.mem_bot, hx_eq]; exact Finset.sum_eq_zero fun j _ ↦ by
          rw [bWp.repr_apply_apply]; change (@inner ℝ E _ (bWp j).1 x) • _ = 0
          rw [Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨eIdx (Sum.inr j), by simp [vecs]⟩) hx, zero_smul])
      refine ⟨bAll, fun k i ↦ Sum.elim (fun j ↦ lamW j i) (fun j ↦ lamWp j i) (eIdx.symm k), fun k i ↦ ?_⟩
      have hbAll : bAll k = vecs k := by simp [bAll]
      rw [hbAll]
      cases hk : eIdx.symm k with
      | inl j => simp only [vecs, hk, Sum.elim_inl]; exact congrArg Subtype.val (hbW j i)
      | inr j => simp only [vecs, hk, Sum.elim_inr]; exact congrArg Subtype.val (hbWp j i)

private lemma n1_extOdd_left_zero_of_prodMap {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B] {f : Module.End K A} {g : Module.End K B}
    (h0 : n1 (extOdd (LinearMap.prodMap f g)) = 0) : n1 (extOdd f) = 0 := by
  dsimp [n1] at h0 ⊢; rw [blockCount_extOdd_prodMap, extEven, blockCount_tensor_piMap_right] at h0
  have hle : blockCount (TensorProduct.map (extOdd f) (extMap 0 g)) 1 ≤
      ∑ r : {r : Fin (finrank K B + 1) // Even r.1}, blockCount (TensorProduct.map (extOdd f) (extMap r.1.1 g)) 1 :=
    Finset.single_le_sum (f := fun r : {r : Fin (finrank K B + 1) // Even r.1} ↦ blockCount (TensorProduct.map (extOdd f) (extMap r.1.1 g)) 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨⟨0, Nat.zero_lt_succ _⟩, Even.zero⟩)
  rw [extMap_zero, blockCount_tensor_id_right, exteriorPower.finrank_eq, Nat.choose_zero_right, one_mul] at hle; omega

private def swapPrefix (m : ℕ) : ∀ k ≤ m, Equiv.Perm (Fin (m + m))
  | 0, _ => 1
  | k + 1, hk => Equiv.swap (Fin.castAdd m ⟨k, hk⟩) (Fin.natAdd m ⟨k, hk⟩) * swapPrefix m k (by omega)

private lemma swapPrefix_sign (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ m), (Equiv.Perm.sign (swapPrefix m k hk) : ℤ) = (-1 : ℤ) ^ k
  | 0, _ => by simp [swapPrefix]
  | k + 1, hk => by
    rw [swapPrefix, map_mul, Units.val_mul, Equiv.Perm.sign_swap (fun h ↦ by have := congrArg Fin.val h; simp at this; omega),
      swapPrefix_sign m k (by omega)]; simp [pow_succ']

private lemma swapPrefix_apply (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ m) (j : Fin m),
    swapPrefix m k hk (Fin.castAdd m j) = (if j.1 < k then Fin.natAdd m j else Fin.castAdd m j) ∧
    swapPrefix m k hk (Fin.natAdd m j) = (if j.1 < k then Fin.castAdd m j else Fin.natAdd m j)
  | 0, _, j => by simp [swapPrefix]
  | k + 1, hk, j => by
    have ih := swapPrefix_apply m k (by omega) j
    simp only [swapPrefix, Equiv.Perm.mul_apply, ih.1, ih.2]
    by_cases h1 : j.1 < k
    · have h2 : j.1 < k + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact ⟨Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; simp at this; omega),
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)⟩
    · by_cases h2 : j.1 = k
      · have hj : (⟨k, hk⟩ : Fin m) = j := Fin.ext h2.symm
        simp only [h1, show j.1 < k + 1 by omega, ↓reduceIte, hj, Equiv.swap_apply_left, Equiv.swap_apply_right, and_self]
      · simp only [h1, show ¬ j.1 < k + 1 by omega, ↓reduceIte]
        exact ⟨Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
            (fun h ↦ by have := congrArg Fin.val h; simp at this; omega),
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
            (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)⟩

private lemma wedge_self_eq_zero_of_odd {M : Type*} [AddCommGroup M] [Module K M] {m : ℕ}
    (hm : Odd m) (h2 : (2 : K) ≠ 0) (x : ⋀[K]^m M) : exteriorPower.wedge K M m m x x = 0 := by
  have hcomm : ∀ a b : ⋀[K]^m M, exteriorPower.wedge K M m m b a = (-1 : K) ^ m • exteriorPower.wedge K M m m a b := by
    have heq : (exteriorPower.wedge K M m m).flip = (-1 : K) ^ m • exteriorPower.wedge K M m m := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      change exteriorPower.wedge K M m m (exteriorPower.ιMulti K m v) (exteriorPower.ιMulti K m u) =
        (-1 : K) ^ m • exteriorPower.wedge K M m m (exteriorPower.ιMulti K m u) (exteriorPower.ιMulti K m v)
      rw [exteriorPower.wedge_ιMulti, exteriorPower.wedge_ιMulti]
      have hcomp : Fin.append u v ∘ swapPrefix m m le_rfl = Fin.append v u := funext fun t ↦
        Fin.addCases (fun j ↦ by simp [(swapPrefix_apply m m le_rfl j).1, j.2, Fin.append_left, Fin.append_right])
          (fun j ↦ by simp [(swapPrefix_apply m m le_rfl j).2, j.2, Fin.append_left, Fin.append_right]) t
      have hperm := (exteriorPower.ιMulti K (m + m)).map_perm (Fin.append u v) (swapPrefix m m le_rfl)
      rw [hcomp, Units.smul_def, swapPrefix_sign, ← Int.cast_smul_eq_zsmul K] at hperm; simpa using hperm
    exact fun a b ↦ LinearMap.congr_fun (LinearMap.congr_fun heq a) b
  have hneg := hcomm x x; rw [hm.neg_one_pow, neg_one_smul] at hneg
  have h2x : (2 : K) • exteriorPower.wedge K M m m x x = 0 := by
    rw [show (2 : K) = 1 + 1 by ring, add_smul, one_smul]; conv_lhs => arg 2; rw [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2x).resolve_left h2

private theorem finrank_even_of_isPerfPair_alt :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ (B : V →ₗ[K] V →ₗ[K] K), B.IsPerfPair → (∀ v, B v v = 0) → Even n := by
  intro n; induction n using Nat.strong_induction_on with | h n ih =>
    intro V _ _ _ hfin B hperf halt
    have hskew : ∀ x y, B x y = -B y x := fun x y ↦ by
      have h0 := halt (x + y); simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    by_cases hn0 : n = 0; · subst hn0; exact ⟨0, rfl⟩
    obtain ⟨e, he_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < finrank K V)
    obtain ⟨f', hf'⟩ : ∃ f : V, B e f ≠ 0 := by
      by_contra hall; exact he_ne (hperf.bijective_left.1 ((LinearMap.ext fun f ↦ not_ne_iff.mp (Classical.not_exists.mp hall f)).trans (map_zero B).symm))
    let f : V := (B e f')⁻¹ • f'
    have hBef : B e f = 1 := by simp [f, inv_mul_cancel₀ hf']
    have hBfe : B f e = -1 := by rw [hskew f e, hBef]
    let W : Submodule K V := LinearMap.ker (B e) ⊓ LinearMap.ker (B f)
    have hdecomp : ∀ v : V, v - (B v f) • e + (B v e) • f ∈ W := fun v ↦
      ⟨by change B e _ = 0; simp [halt e, hBef, hskew e v],
       by change B f _ = 0; simp [halt f, hBfe, hskew f v]⟩
    let eSplit : V ≃ₗ[K] (K × K) × W :=
      { toFun := fun v ↦ ((B v f, -(B v e)), ⟨v - (B v f) • e + (B v e) • f, hdecomp v⟩)
        invFun := fun p ↦ p.1.1 • e + p.1.2 • f + p.2.1
        map_add' := fun _ _ ↦ Prod.ext (Prod.ext (by simp) (by simp; ring)) (Subtype.ext (by simp [add_smul]; abel))
        map_smul' := fun _ _ ↦ Prod.ext (Prod.ext (by simp) (by simp)) (Subtype.ext (by simp [smul_add, smul_sub, smul_smul]))
        left_inv := fun _ ↦ by dsimp; rw [neg_smul]; abel
        right_inv := fun ⟨⟨a, b⟩, ⟨w, hw⟩⟩ ↦ by
          have hwe : B w e = 0 := by rw [hskew w e, LinearMap.mem_ker.mp hw.1, neg_zero]
          have hwf : B w f = 0 := by rw [hskew w f, LinearMap.mem_ker.mp hw.2, neg_zero]
          have h1 : B (a • e + b • f + w) f = a := by simp [halt f, hBef, hwf]
          have h2 : -(B (a • e + b • f + w) e) = b := by simp [halt e, hBfe, hwe]
          refine Prod.ext (Prod.ext h1 h2) (Subtype.ext ?_); dsimp
          rw [h1, show B (a • e + b • f + w) e = -b by linear_combination -h2, neg_smul]; abel }
    have hfinW : finrank K W + 2 = n := by have h1 := eSplit.finrank_eq; rw [hfin, Module.finrank_prod, Module.finrank_prod, finrank_self] at h1; omega
    let BW : W →ₗ[K] W →ₗ[K] K := { toFun := fun x ↦ (B x.1).comp W.subtype, map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp, map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
    have hBW_inj : Function.Injective BW := (injective_iff_map_eq_zero BW).mpr fun ⟨w, hw⟩ h0 ↦ Subtype.ext <|
      hperf.bijective_left.1 ((LinearMap.ext fun v ↦ by
        have hv : v = (B v f) • e - (B v e) • f + (v - (B v f) • e + (B v e) • f) := by abel
        conv_lhs => rw [hv]
        simp [hskew w e, LinearMap.mem_ker.mp hw.1, hskew w f, LinearMap.mem_ker.mp hw.2, LinearMap.congr_fun h0 ⟨_, hdecomp v⟩]).trans (map_zero B).symm)
    have hBW_finj : Function.Injective BW.flip := (injective_iff_map_eq_zero BW.flip).mpr fun x hx ↦ hBW_inj <| LinearMap.ext fun y ↦ by
      change B x.1 y.1 = B (0 : W).1 y.1; rw [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, hskew x.1 y.1, show B y.1 x.1 = 0 from LinearMap.congr_fun hx y, neg_zero]
    have hBW_perf : BW.IsPerfPair :=
      ⟨⟨hBW_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hBW_inj⟩,
       ⟨hBW_finj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hBW_finj⟩⟩
    obtain ⟨k, hk⟩ := ih (finrank K W) (by omega) W rfl BW hBW_perf fun w ↦ halt w.1
    exact ⟨k + 1, by omega⟩

end PrivateHelpers

public section

/-! ### 1. Semisimplified Real Green Ring `GrAlg K p N` and Spectral Decomposition (Prop. 6.2) -/

section GreenRingAndQ12

@[expose] abbrev GrIdx (p N : ℕ) := {m : Fin (p ^ N + 1) // 1 ≤ m.1 ∧ ¬ p ∣ m.1}

@[expose] def grOne (p N : ℕ) [Fact p.Prime] : GrIdx p N :=
  ⟨⟨1, Nat.lt_succ_of_le (Nat.one_le_pow N p (Fact.out : p.Prime).pos)⟩, le_rfl, (Fact.out : p.Prime).not_dvd_one⟩

theorem card_grIdx (p N : ℕ) [Fact p.Prime] (hN : 1 ≤ N) :
    Fintype.card (GrIdx p N) = p ^ (N - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out; let q := p ^ (N - 1)
  have hpq : q * p = p ^ N := by dsimp [q]; rw [← pow_succ, Nat.sub_add_cancel hN]
  let e : (Fin q × Fin (p - 1)) ≃ GrIdx p N :=
    { toFun := fun x ↦ ⟨⟨x.1.1 * p + (x.2.1 + 1), by have := Nat.mul_le_mul_right p x.1.2; have := x.2.2; have := hp.two_le; nlinarith⟩,
        by dsimp; omega, fun hdvd ↦ by have := Nat.le_of_dvd (Nat.succ_pos _) ((Nat.dvd_add_right (dvd_mul_left p x.1.1)).mp hdvd); have := x.2.2; have := hp.two_le; omega⟩
      invFun := fun m ↦ (⟨m.1.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr (by
          have hne : m.1.1 ≠ p ^ N := fun h ↦ m.2.2 (h ▸ dvd_pow_self p (by omega)); have := m.1.2; omega)⟩,
        ⟨m.1.1 % p - 1, by have h0 : m.1.1 % p ≠ 0 := fun h ↦ m.2.2 (Nat.dvd_of_mod_eq_zero h); have := Nat.mod_lt m.1.1 hp.pos; omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        have hb : b.1 + 1 < p := by have := b.2; have := hp.two_le; omega
        exact Prod.ext (Fin.ext (by dsimp; rw [mul_comm a.1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hb, add_zero]))
          (Fin.ext (by dsimp; rw [mul_comm a.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.add_sub_cancel]))
      right_inv := fun m ↦ Subtype.ext (Fin.ext (by
        have h0 : m.1.1 % p ≠ 0 := fun h ↦ m.2.2 (Nat.dvd_of_mod_eq_zero h)
        dsimp; rw [Nat.sub_add_cancel (by omega : 1 ≤ m.1.1 % p), mul_comm, Nat.div_add_mod])) }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

@[expose] noncomputable def grStructConst (K : Type*) [Field K] (p N : ℕ) (m n k : GrIdx p N) : ℝ :=
  (blockCount (TensorProduct.map (jordanBlock K m.1.1) (jordanBlock K n.1.1)) k.1.1 : ℝ)

@[ext] structure GrAlg (K : Type*) [Field K] (p N : ℕ) where
  toFun : GrIdx p N → ℝ

namespace GrAlg

variable {K : Type*} [Field K] {p N : ℕ}

@[expose] instance : Zero (GrAlg K p N) := ⟨⟨0⟩⟩
@[expose] instance : Add (GrAlg K p N) := ⟨fun x y ↦ ⟨fun k ↦ x.toFun k + y.toFun k⟩⟩
@[expose] instance : Neg (GrAlg K p N) := ⟨fun x ↦ ⟨fun k ↦ -x.toFun k⟩⟩
@[expose] instance : Sub (GrAlg K p N) := ⟨fun x y ↦ ⟨fun k ↦ x.toFun k - y.toFun k⟩⟩
@[expose] instance : SMul ℝ (GrAlg K p N) := ⟨fun r x ↦ ⟨fun k ↦ r * x.toFun k⟩⟩

@[expose] instance : AddCommGroup (GrAlg K p N) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

@[expose] instance : Module ℝ (GrAlg K p N) where
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _

theorem toFun_sum {ι : Type*} (s : Finset ι) (f : ι → GrAlg K p N) (m : GrIdx p N) :
    (∑ i ∈ s, f i).toFun m = ∑ i ∈ s, (f i).toFun m := by
  classical; induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

@[expose] noncomputable def basisVec (m : GrIdx p N) : GrAlg K p N := ⟨Pi.single m 1⟩

theorem blockCount_tensor_expand_grIdx [Fact p.Prime] [CharP K p]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    {f : Module.End K M₁} {g : Module.End K M₂} (hf : (f - 1) ^ (p ^ N) = 0) (hg : IsUnipotent g) (k : GrIdx p N) :
    blockCount (TensorProduct.map f g) k.1.1 =
      ∑ r : GrIdx p N, blockCount f r.1.1 * blockCount (TensorProduct.map (jordanBlock K r.1.1) g) k.1.1 := by
  classical
  obtain ⟨t, a, e, ha, he, hcard⟩ := exists_piMap_jordanBlock_of_pow_eq_zero hf
  rw [blockCount_tensor_conj e he (LinearEquiv.refl K M₂) (fun _ ↦ rfl) k.1.1, blockCount_tensor_piMap_left]
  have hdrop : ∑ j : Fin t, blockCount (TensorProduct.map (jordanBlock K (a j)) g) k.1.1 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ ¬ p ∣ a j), blockCount (TensorProduct.map (jordanBlock K (a j)) g) k.1.1 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hnd : ¬ p ∣ a j; · simp [hnd]
    · simp only [hnd, ↓reduceIte]
      exact inIp_tensor_left p (isUnipotent_jordanBlock K (a j)) hg (fun c hc ↦ by rw [blockCount_jordanBlock K (ha j).1 c, if_neg fun h ↦ hc (h ▸ not_not.mp hnd)]) k.1.1 k.2.2
  rw [hdrop, ← Finset.sum_fiberwise_of_maps_to (g := fun j ↦
      if h : ¬ p ∣ a j then (⟨⟨a j, Nat.lt_succ_of_le (ha j).2⟩, (ha j).1, h⟩ : GrIdx p N) else grOne p N) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib : (Finset.univ.filter (fun j : Fin t ↦ ¬ p ∣ a j)).filter (fun j ↦
      (if h : ¬ p ∣ a j then (⟨⟨a j, Nat.lt_succ_of_le (ha j).2⟩, (ha j).1, h⟩ : GrIdx p N) else grOne p N) = r) =
      Finset.univ.filter (fun j : Fin t ↦ a j = r.1.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hnd, hEq⟩ ↦ congrArg (fun x : GrIdx p N ↦ x.1.1) (by rwa [dif_pos hnd] at hEq),
      fun hEq ↦ ⟨hEq ▸ r.2.2, by rw [dif_pos (hEq ▸ r.2.2)]; exact Subtype.ext (Fin.ext hEq)⟩⟩
  rw [hfib, Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const, smul_eq_mul, ← hcard r.1.1 r.2.1]

@[expose] noncomputable instance [Fact p.Prime] : One (GrAlg K p N) := ⟨basisVec (grOne p N)⟩

@[expose] noncomputable instance : Mul (GrAlg K p N) :=
  ⟨fun x y ↦ ⟨fun k ↦ ∑ m : GrIdx p N, ∑ n : GrIdx p N, x.toFun m * y.toFun n * grStructConst K p N m n k⟩⟩

theorem grStructConst_comm (m n k : GrIdx p N) : grStructConst K p N m n k = grStructConst K p N n m k := by
  rw [grStructConst, grStructConst, blockCount_tensor_comm]

theorem grStructConst_one_left [Fact p.Prime] (n k : GrIdx p N) :
    grStructConst K p N (grOne p N) n k = if n = k then 1 else 0 := by
  rw [grStructConst, grOne]; dsimp only
  rw [blockCount_tensor_jordanBlock_one_left, blockCount_jordanBlock K n.2.1 k.1.1]
  by_cases h : n = k <;> [(subst h; simp); simp [h, show k.1.1 ≠ n.1.1 from fun hEq ↦ h (Subtype.ext (Fin.ext hEq.symm))]]

theorem grStructConst_assoc [Fact p.Prime] [CharP K p] (m n l k : GrIdx p N) :
    ∑ r : GrIdx p N, grStructConst K p N m n r * grStructConst K p N r l k =
    ∑ r : GrIdx p N, grStructConst K p N m r k * grStructConst K p N n l r := by
  have hpow : ∀ a b : GrIdx p N, (TensorProduct.map (jordanBlock K a.1.1) (jordanBlock K b.1.1) - 1) ^ (p ^ N) = 0 := fun a b ↦ by
    rw [sub_one_pow_prime_pow p _ N, tensorMap_pow, jordanBlock_pow_prime_pow p (Nat.lt_succ_iff.mp a.1.2),
      jordanBlock_pow_prime_pow p (Nat.lt_succ_iff.mp b.1.2)]
    change TensorProduct.map LinearMap.id LinearMap.id - 1 = 0; rw [TensorProduct.map_id, Module.End.one_eq_id, sub_self]
  have hnat : ∑ r : GrIdx p N, blockCount (TensorProduct.map (jordanBlock K m.1.1) (jordanBlock K n.1.1)) r.1.1 *
        blockCount (TensorProduct.map (jordanBlock K r.1.1) (jordanBlock K l.1.1)) k.1.1 =
      ∑ r : GrIdx p N, blockCount (TensorProduct.map (jordanBlock K m.1.1) (jordanBlock K r.1.1)) k.1.1 *
        blockCount (TensorProduct.map (jordanBlock K n.1.1) (jordanBlock K l.1.1)) r.1.1 := by
    rw [← blockCount_tensor_expand_grIdx (hpow m n) (isUnipotent_jordanBlock K l.1.1) k,
      ← blockCount_tensor_assoc, blockCount_tensor_comm (jordanBlock K m.1.1),
      blockCount_tensor_expand_grIdx (hpow n l) (isUnipotent_jordanBlock K m.1.1) k]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [blockCount_tensor_comm (jordanBlock K r.1.1), mul_comm]
  simpa [grStructConst, Nat.cast_sum, Nat.cast_mul] using congrArg (fun z : ℕ ↦ (z : ℝ)) hnat

@[expose] noncomputable instance [Fact p.Prime] [CharP K p] : CommRing (GrAlg K p N) where
  mul_assoc a b c := by
    ext k
    have hlhs : ((a * b) * c).toFun k = ∑ m, ∑ n, ∑ l, a.toFun m * b.toFun n * c.toFun l *
        ∑ r, grStructConst K p N m n r * grStructConst K p N r l k := by
      change ∑ r, ∑ l, (∑ m, ∑ n, a.toFun m * b.toFun n * grStructConst K p N m n r) * c.toFun l * grStructConst K p N r l k = _
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ r, ∑ l, ∑ m, ∑ n, a.toFun m * b.toFun n * grStructConst K p N m n r * c.toFun l * grStructConst K p N r l k
          = ∑ r, ∑ m, ∑ l, ∑ n, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m, ∑ r, ∑ l, ∑ n, _ := Finset.sum_comm
        _ = ∑ m, ∑ r, ∑ n, ∑ l, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m, ∑ n, ∑ r, ∑ l, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m, ∑ n, ∑ l, ∑ r, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : (a * (b * c)).toFun k = ∑ m, ∑ n, ∑ l, a.toFun m * b.toFun n * c.toFun l *
        ∑ r, grStructConst K p N m r k * grStructConst K p N n l r := by
      change ∑ m, ∑ r, a.toFun m * (∑ n, ∑ l, b.toFun n * c.toFun l * grStructConst K p N n l r) * grStructConst K p N m r k = _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hrhs]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [grStructConst_assoc]
  one_mul a := by
    ext k; change ∑ m, ∑ n, Pi.single (M := fun _ : GrIdx p N ↦ ℝ) (grOne p N) (1 : ℝ) m * a.toFun n * grStructConst K p N m n k = a.toFun k
    rw [Finset.sum_eq_single (grOne p N) (fun _ _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne hm]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single k (fun _ _ hnk ↦ by simp [grStructConst_one_left, hnk]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [grStructConst_one_left]
  mul_one a := by
    ext k; change ∑ m, ∑ n, a.toFun m * Pi.single (M := fun _ : GrIdx p N ↦ ℝ) (grOne p N) (1 : ℝ) n * grStructConst K p N m n k = a.toFun k
    rw [Finset.sum_comm, Finset.sum_eq_single (grOne p N) (fun _ _ hn ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne hn]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single k (fun _ _ hmk ↦ by simp [grStructConst_comm, grStructConst_one_left, hmk]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [grStructConst_comm, grStructConst_one_left]
  left_distrib a b c := by ext k; change ∑ m, ∑ n, a.toFun m * (b.toFun n + c.toFun n) * grStructConst K p N m n k = _; simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  right_distrib a b c := by ext k; change ∑ m, ∑ n, (a.toFun m + b.toFun m) * c.toFun n * grStructConst K p N m n k = _; simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  zero_mul a := by ext k; change ∑ m : GrIdx p N, ∑ n : GrIdx p N, (0 : ℝ) * a.toFun n * grStructConst K p N m n k = 0; simp
  mul_zero a := by ext k; change ∑ m : GrIdx p N, ∑ n : GrIdx p N, a.toFun m * (0 : ℝ) * grStructConst K p N m n k = 0; simp
  mul_comm a b := by ext k; change ∑ m, ∑ n, a.toFun m * b.toFun n * grStructConst K p N m n k = _; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [grStructConst_comm]; ring

@[expose] noncomputable instance [Fact p.Prime] [CharP K p] : Algebra ℝ (GrAlg K p N) :=
  Algebra.ofModule
    (fun r x y ↦ by ext k; change ∑ m, ∑ n, (r * x.toFun m) * y.toFun n * grStructConst K p N m n k = _; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun r x y ↦ by ext k; change ∑ m, ∑ n, x.toFun m * (r * y.toFun n) * grStructConst K p N m n k = _; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

@[expose] def grTrace [Fact p.Prime] (x : GrAlg K p N) : ℝ := x.toFun (grOne p N)

theorem grTrace_basisVec_mul [Fact p.Prime] [CharP K p] (m n : GrIdx p N) :
    grTrace (basisVec (K := K) m * basisVec n) = if m = n then 1 else 0 := by
  change ∑ a : GrIdx p N, ∑ b : GrIdx p N, Pi.single (M := fun _ : GrIdx p N ↦ ℝ) m (1 : ℝ) a *
    Pi.single (M := fun _ : GrIdx p N ↦ ℝ) n (1 : ℝ) b * grStructConst K p N a b (grOne p N) = _
  rw [Finset.sum_eq_single m (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne ha]) (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single n (fun _ _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same, one_mul, grStructConst, grOne, n1_tensor_jordanBlock_iff p m.1.1 n.1.1]
  by_cases h : m = n <;> [(subst h; simp [m.2.2]); simp [h, show m.1.1 ≠ n.1.1 from fun hEq ↦ h (Subtype.ext (Fin.ext hEq))]]

theorem grTrace_mul_eq_dot [Fact p.Prime] [CharP K p] (x y : GrAlg K p N) :
    grTrace (x * y) = ∑ m : GrIdx p N, x.toFun m * y.toFun m := by
  change ∑ m : GrIdx p N, ∑ n : GrIdx p N, x.toFun m * y.toFun n * grStructConst K p N m n (grOne p N) = _
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m
    (fun n _ hnm ↦ by simp only [grStructConst, grOne, n1_tensor_jordanBlock_iff p m.1.1 n.1.1, show m.1.1 ≠ n.1.1 from fun h ↦ hnm (Subtype.ext (Fin.ext h.symm)), false_and, ↓reduceIte, Nat.cast_zero, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [grStructConst, grOne, n1_tensor_jordanBlock_iff p m.1.1 m.1.1, m.2.2]

theorem grTrace_mul_assoc_symm [Fact p.Prime] [CharP K p] (x y z : GrAlg K p N) :
    grTrace ((x * y) * z) = grTrace (y * (x * z)) := by
  rw [mul_assoc, mul_comm x (y * z), mul_assoc, mul_comm z x, mul_comm y (x * z)]

end GrAlg

/-- **Proposition 6.2 (Real fusion-ring spectral decomposition of `Gr(𝒞̄) ⊗ ℝ`)**. -/
theorem n1_contra_prop62 {K : Type*} [Field K] (p N : ℕ) [Fact p.Prime] [CharP K p] :
    let D := Fintype.card (GrIdx p N)
    ∃ (e : GrAlg K p N ≃ₐ[ℝ] (Fin D → ℝ)) (w : Fin D → ℝ),
      (∀ i, 0 < w i) ∧ (∀ x, GrAlg.grTrace x = ∑ i, w i * e x i) ∧
      (∀ x, x = 0 ↔ ∀ i, e x i = 0) ∧
      (∀ (φ : GrAlg K p N →ₐ[ℝ] ℂ), ∃ i, ∀ x, φ x = ((e x i : ℝ) : ℂ)) ∧
      (∀ (χ : GrIdx p N → ℂ), χ (grOne p N) = 1 →
        (∀ m n, χ m * χ n = ∑ k : GrIdx p N, ((grStructConst K p N m n k : ℝ) : ℂ) * χ k) →
        ∃ i, ∀ m : GrIdx p N, χ m = ((e (GrAlg.basisVec m) i : ℝ) : ℂ)) := by
  intro D; let E := EuclideanSpace ℝ (GrIdx p N)
  let toE : GrAlg K p N ≃ₗ[ℝ] E :=
    { toFun := fun x ↦ WithLp.toLp 2 x.toFun, invFun := fun v ↦ ⟨v.ofLp⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hinner : ∀ x y : GrAlg K p N, @inner ℝ E _ (toE x) (toE y) = GrAlg.grTrace (x * y) := fun x y ↦ by
    rw [GrAlg.grTrace_mul_eq_dot, EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let mulOp (x : GrAlg K p N) : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ toE (x * toE.symm v), map_add' := fun _ _ ↦ by simp [mul_add], map_smul' := fun _ _ ↦ by simp [Algebra.mul_smul_comm] }
  have hsym : ∀ x, (mulOp x).IsSymmetric := fun x u v ↦ by
    have h1 := hinner (x * toE.symm u) (toE.symm v); have h2 := hinner (toE.symm u) (x * toE.symm v)
    simp only [toE.apply_symm_apply] at h1 h2; change @inner ℝ E _ (toE (x * toE.symm u)) v = @inner ℝ E _ u (toE (x * toE.symm v))
    rw [h1, h2, GrAlg.grTrace_mul_assoc_symm]
  have hcomm : ∀ x y, mulOp x ∘ₗ mulOp y = mulOp y ∘ₗ mulOp x := fun x y ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, mulOp, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]; congr 1; rw [← mul_assoc, mul_comm x y, mul_assoc]
  obtain ⟨b, lam, hb⟩ := simultaneous_orth_diag D E (by simp [E, D]) (fun m : GrIdx p N ↦ mulOp (GrAlg.basisVec m)) (fun _ ↦ hsym _) (fun _ _ ↦ hcomm _ _)
  let χ : Fin D → GrAlg K p N → ℝ := fun k x ↦ ∑ m : GrIdx p N, x.toFun m * lam k m
  have hx_exp : ∀ x : GrAlg K p N, x = ∑ m, x.toFun m • GrAlg.basisVec m := fun x ↦ by
    ext m; rw [GrAlg.toFun_sum, Finset.sum_eq_single m (fun _ _ hnm ↦ by change x.toFun _ * Pi.single _ (1 : ℝ) _ = 0; simp [Pi.single_eq_of_ne hnm.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    change x.toFun m = x.toFun m * Pi.single (M := fun _ : GrIdx p N ↦ ℝ) m (1 : ℝ) m; simp
  have hmul_eig : ∀ k x, x * toE.symm (b k) = χ k x • toE.symm (b k) := fun k x ↦ by
    conv_lhs => rw [hx_exp x, Finset.sum_mul]
    simp_rw [smul_mul_assoc, fun m : GrIdx p N ↦ toE.injective (by simpa [mulOp, map_smul] using hb k m : toE (GrAlg.basisVec m * toE.symm (b k)) = toE (lam k m • toE.symm (b k))), smul_smul, ← Finset.sum_smul]; rfl
  have hb_ne : ∀ k, toE.symm (b k) ≠ 0 := fun k h0 ↦ by
    have hn := b.orthonormal.1 k; rw [show b k = 0 by rw [← toE.apply_symm_apply (b k), h0, map_zero], norm_zero] at hn; norm_num at hn
  have hχ1 : ∀ k, χ k 1 = 1 := fun k ↦ by
    have h1 := hmul_eig k 1; rw [one_mul] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← h1, sub_self])).resolve_right (hb_ne k))
  have hχmul : ∀ k x y, χ k (x * y) = χ k x * χ k y := fun k x y ↦ by
    have h1 := hmul_eig k (x * y)
    have h2 : (x * y) * toE.symm (b k) = (χ k x * χ k y) • toE.symm (b k) := by rw [mul_assoc, hmul_eig k y, Algebra.mul_smul_comm, hmul_eig k x, smul_smul, mul_comm]
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← h1, ← h2, sub_self])).resolve_right (hb_ne k))
  have hχadd : ∀ k x y, χ k (x + y) = χ k x + χ k y := fun k x y ↦ by simp only [χ, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by change (x.toFun _ + y.toFun _) * _ = _; ring
  have hχsmul : ∀ k r x, χ k (r • x) = r * χ k x := fun k r x ↦ by simp only [χ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by change (r * x.toFun _) * _ = _; ring
  let c : Fin D → ℝ := fun k ↦ @inner ℝ E _ (toE 1) (b k)
  have hone_exp : (1 : GrAlg K p N) = ∑ k, c k • toE.symm (b k) := toE.injective <| by
    rw [map_sum]; simp_rw [map_smul, toE.apply_symm_apply]; simpa [c, real_inner_comm] using (b.sum_repr' (toE 1)).symm
  let toAlg : GrAlg K p N →ₐ[ℝ] (Fin D → ℝ) :=
    { toFun := fun x k ↦ χ k x, map_one' := funext hχ1, map_mul' := fun x y ↦ funext fun k ↦ hχmul k x y
      map_zero' := funext fun _ ↦ by change ∑ _ : GrIdx p N, (0 : ℝ) * _ = 0; simp
      map_add' := fun x y ↦ funext fun k ↦ hχadd k x y
      commutes' := fun r ↦ funext fun k ↦ by rw [Algebra.algebraMap_eq_smul_one, hχsmul, hχ1, mul_one]; rfl }
  have hc_ne : ∀ k, c k ≠ 0 := fun k hc0 ↦ by
    have h1 := congrFun (congrArg toAlg hone_exp) k
    rw [map_one, map_sum] at h1; simp only [Pi.one_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h1
    have horth : ∀ j, j ≠ k → toAlg (toE.symm (b j)) k = 0 := fun j hjk ↦ by
      have hA := congrArg (fun z ↦ @inner ℝ E _ (toE z) (b k)) (hmul_eig k (toE.symm (b j)))
      rw [map_smul, real_inner_smul_left, toE.apply_symm_apply, orthonormal_iff_ite.mp b.orthonormal k k, if_pos rfl, mul_one] at hA
      have hB : @inner ℝ E _ (toE (toE.symm (b j) * toE.symm (b k))) (b k) = 0 := by
        rw [mul_comm, hmul_eig j (toE.symm (b k)), map_smul, real_inner_smul_left, toE.apply_symm_apply, orthonormal_iff_ite.mp b.orthonormal j k, if_neg hjk, mul_zero]
      exact hA.symm.trans hB
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [horth j hjk, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h), hc0, zero_mul] at h1; norm_num at h1
  have htrace : ∀ x, GrAlg.grTrace x = ∑ k, (c k ^ 2) * χ k x := fun x ↦ by
    have hx1 : toE x = ∑ k, (c k * χ k x) • b k := by
      conv_lhs => rw [← mul_one x, hone_exp, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.mul_smul_comm, hmul_eig k x, smul_smul, map_smul, toE.apply_symm_apply]
    rw [show GrAlg.grTrace x = @inner ℝ E _ (toE 1) (toE x) by rw [hinner, one_mul], hx1, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]; change c k * χ k x * c k = _; ring
  have hinj : Function.Injective toAlg := (injective_iff_map_eq_zero toAlg).mpr fun x hx ↦ by
    have hsq : GrAlg.grTrace (x * x) = 0 := by rw [htrace]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hχmul, congrFun hx k, zero_mul, mul_zero]
    rw [GrAlg.grTrace_mul_eq_dot] at hsq
    ext m; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hsq m (Finset.mem_univ m))
  haveI : FiniteDimensional ℝ (GrAlg K p N) := toE.symm.finiteDimensional
  let e : GrAlg K p N ≃ₐ[ℝ] (Fin D → ℝ) := AlgEquiv.ofBijective toAlg ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := toAlg.toLinearMap) (by rw [toE.finrank_eq, finrank_fin_fun]; simp [E, D])).mp hinj⟩
  have hAlgHom : ∀ φ : GrAlg K p N →ₐ[ℝ] ℂ, ∃ i, ∀ x, φ x = ((e x i : ℝ) : ℂ) := fun φ ↦ by
    let idem (k : Fin D) := e.symm (Pi.single k 1)
    have hsq : ∀ k, idem k * idem k = idem k := fun k ↦ e.injective (by rw [map_mul, e.apply_symm_apply]; ext j; by_cases h : j = k <;> simp [h])
    have hsum : ∑ k, idem k = 1 := e.injective (by
      rw [map_sum, map_one]; ext j; simp only [idem, e.apply_symm_apply, Finset.sum_apply, Pi.one_apply]
      rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [Pi.single_eq_of_ne hkj.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp)
    have h01 : ∀ k, φ (idem k) = 0 ∨ φ (idem k) = 1 := fun k ↦ by
      have h : φ (idem k) * (φ (idem k) - 1) = 0 := by linear_combination (show φ (idem k) * φ (idem k) = φ (idem k) by rw [← map_mul, hsq])
      exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp
    obtain ⟨i, hi⟩ : ∃ i, φ (idem i) = 1 := by
      by_contra hno; have h0 : φ (∑ k, idem k) = 0 := by rw [map_sum]; exact Finset.sum_eq_zero fun k _ ↦ (h01 k).resolve_right (Classical.not_exists.mp hno k)
      rw [hsum, map_one] at h0; exact one_ne_zero h0
    refine ⟨i, fun x ↦ ?_⟩
    have hx : x * idem i = (e x i) • idem i := e.injective (by rw [map_mul, map_smul, e.apply_symm_apply]; ext j; by_cases h : j = i <;> [(subst h; simp); simp [h]])
    simpa [map_mul, map_smul, hi, Algebra.smul_def] using congrArg φ hx
  refine ⟨e, fun k ↦ c k ^ 2, fun k ↦ sq_pos_of_ne_zero (hc_ne k), htrace,
    fun x ↦ ⟨fun hx ↦ by rw [hx, map_zero]; intro _; rfl, fun h ↦ e.injective (by rw [map_zero]; exact funext h)⟩, hAlgHom, fun χ hχ1 hχm ↦ ?_⟩
  let φ : GrAlg K p N →ₐ[ℝ] ℂ :=
    { toFun := fun x ↦ ∑ m, ((x.toFun m : ℝ) : ℂ) * χ m
      map_one' := by
        change ∑ m, ((Pi.single (M := fun _ : GrIdx p N ↦ ℝ) (grOne p N) (1 : ℝ) m : ℝ) : ℂ) * χ m = 1
        rw [Finset.sum_eq_single (grOne p N) (fun _ _ hm ↦ by simp [Pi.single_eq_of_ne hm]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hχ1]
      map_mul' := fun x y ↦ by
        change ∑ k, ((∑ m, ∑ n, x.toFun m * y.toFun n * grStructConst K p N m n k : ℝ) : ℂ) * χ k = _
        simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
          rw [show ∑ k, (x.toFun m : ℂ) * (y.toFun n : ℂ) * (grStructConst K p N m n k : ℂ) * χ k =
              (x.toFun m : ℂ) * (y.toFun n : ℂ) * ∑ k, (grStructConst K p N m n k : ℂ) * χ k by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← hχm m n]; ring
      map_zero' := by change ∑ _ : GrIdx p N, ((0 : ℝ) : ℂ) * _ = 0; simp
      map_add' := fun _ _ ↦ by change ∑ m, (((_ + _ : ℝ) : ℂ) * χ m) = _; simp_rw [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      commutes' := fun r ↦ by
        change ∑ m, ((r * Pi.single (M := fun _ : GrIdx p N ↦ ℝ) (grOne p N) (1 : ℝ) m : ℝ) : ℂ) * χ m = (r : ℂ)
        rw [Finset.sum_eq_single (grOne p N) (fun _ _ hm ↦ by simp [Pi.single_eq_of_ne hm]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hχ1] }
  obtain ⟨i, hi⟩ := hAlgHom φ
  exact ⟨i, fun m ↦ (show φ (GrAlg.basisVec m) = χ m by
    change ∑ n, ((Pi.single (M := fun _ : GrIdx p N ↦ ℝ) m (1 : ℝ) n : ℝ) : ℂ) * χ n = χ m
    rw [Finset.sum_eq_single m (fun _ _ hn ↦ by simp [Pi.single_eq_of_ne hn]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp).symm.trans (hi _)⟩

@[expose] noncomputable def grClass {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p N : ℕ) (u : Module.End K M) : GrAlg K p N :=
  ⟨fun m ↦ (blockCount u m.1.1 : ℝ)⟩

@[expose] noncomputable def grDelta (K : Type*) [Field K] (p N d : ℕ) : GrAlg K p N :=
  grClass p N (extEven (jordanBlock K d)) - grClass p N (extOdd (jordanBlock K d))

theorem grClass_conj {K M₁ M₂ : Type*} [Field K] [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂] (p N : ℕ) {f : Module.End K M₁} {g : Module.End K M₂}
    (e : M₁ ≃ₗ[K] M₂) (he : ∀ x, e (f x) = g (e x)) : grClass p N f = grClass p N g := by
  ext m; change (blockCount f m.1.1 : ℝ) = (blockCount g m.1.1 : ℝ); rw [blockCount_conj f g e he m.1.1]

theorem grClass_tensorMap {K M₁ M₂ : Type*} [Field K] [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂] (p N : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M₁} {g : Module.End K M₂} (hf : (f - 1) ^ (p ^ N) = 0) (hg : (g - 1) ^ (p ^ N) = 0) :
    grClass p N (TensorProduct.map f g) = grClass p N f * grClass p N g := by
  ext k
  have h1 := GrAlg.blockCount_tensor_expand_grIdx (K := K) (p := p) (N := N) hf ⟨p ^ N, hg⟩ k
  have h2 : ∀ r : GrIdx p N, blockCount (TensorProduct.map (jordanBlock K r.1.1) g) k.1.1 =
      ∑ s : GrIdx p N, blockCount g s.1.1 * blockCount (TensorProduct.map (jordanBlock K r.1.1) (jordanBlock K s.1.1)) k.1.1 := fun r ↦ by
    rw [blockCount_tensor_comm, GrAlg.blockCount_tensor_expand_grIdx (K := K) (p := p) (N := N) hg (isUnipotent_jordanBlock K r.1.1) k]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [blockCount_tensor_comm]
  change (blockCount (TensorProduct.map f g) k.1.1 : ℝ) = ∑ m, ∑ n, (blockCount f m.1.1 : ℝ) * (blockCount g n.1.1 : ℝ) * grStructConst K p N m n k
  rw [h1]; simp_rw [h2, Finset.mul_sum, Nat.cast_sum, Nat.cast_mul, grStructConst]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem grClass_extEven_sub_extOdd_prodMap {K M₁ M₂ : Type*} [Field K] [AddCommGroup M₁] [Module K M₁]
    [FiniteDimensional K M₁] [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂] (p N : ℕ) [Fact p.Prime] [CharP K p]
    {f : Module.End K M₁} {g : Module.End K M₂} (hf : (f - 1) ^ (p ^ N) = 0) (hg : (g - 1) ^ (p ^ N) = 0) :
    grClass p N (extEven (LinearMap.prodMap f g)) - grClass p N (extOdd (LinearMap.prodMap f g)) =
      (grClass p N (extEven f) - grClass p N (extOdd f)) * (grClass p N (extEven g) - grClass p N (extOdd g)) := by
  have hevf := sub_one_pow_prime_pow_piMap p N fun r : {r : Fin (finrank K M₁ + 1) // Even r.1} ↦ sub_one_pow_prime_pow_extMap p N hf r.1.1
  have hoddf := sub_one_pow_prime_pow_piMap p N fun r : {r : Fin (finrank K M₁ + 1) // Odd r.1} ↦ sub_one_pow_prime_pow_extMap p N hf r.1.1
  have hevg := sub_one_pow_prime_pow_piMap p N fun r : {r : Fin (finrank K M₂ + 1) // Even r.1} ↦ sub_one_pow_prime_pow_extMap p N hg r.1.1
  have hoddg := sub_one_pow_prime_pow_piMap p N fun r : {r : Fin (finrank K M₂ + 1) // Odd r.1} ↦ sub_one_pow_prime_pow_extMap p N hg r.1.1
  have hE : grClass p N (extEven (LinearMap.prodMap f g)) = grClass p N (extEven f) * grClass p N (extEven g) + grClass p N (extOdd f) * grClass p N (extOdd g) := by
    rw [← grClass_tensorMap p N hevf hevg, ← grClass_tensorMap p N hoddf hoddg]
    ext k; change (blockCount (extEven (LinearMap.prodMap f g)) k.1.1 : ℝ) = _; rw [blockCount_extEven_prodMap, Nat.cast_add]; rfl
  have hO : grClass p N (extOdd (LinearMap.prodMap f g)) = grClass p N (extEven f) * grClass p N (extOdd g) + grClass p N (extOdd f) * grClass p N (extEven g) := by
    rw [← grClass_tensorMap p N hevf hoddg, ← grClass_tensorMap p N hoddf hevg]
    ext k; change (blockCount (extOdd (LinearMap.prodMap f g)) k.1.1 : ℝ) = _; rw [blockCount_extOdd_prodMap, Nat.cast_add]; rfl
  rw [hE, hO]; ring

theorem grClass_extEven_sub_extOdd_piMap {K : Type*} [Field K] (p N : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ {k : ℕ} (d : Fin k → ℕ), (∀ i, d i ≤ p ^ N) →
      let u : Module.End K (∀ i : Fin k, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
      grClass p N (extEven u) - grClass p N (extOdd u) = ∏ i : Fin k, grDelta K p N (d i) := by
  intro k; induction k with
  | zero =>
    intro d _ u; rw [Fin.prod_univ_zero]; ext m
    have hfin0 : finrank K (∀ i : Fin 0, Fin (d i) → K) = 0 := Module.finrank_zero_of_subsingleton
    have hE : blockCount (extEven u) m.1.1 = if m = grOne p N then 1 else 0 := by
      rw [extEven, blockCount_piMap]
      let r0 : {r : Fin (finrank K (∀ i : Fin 0, Fin (d i) → K) + 1) // Even r.1} := ⟨⟨0, Nat.zero_lt_succ _⟩, Even.zero⟩
      rw [Finset.sum_eq_single r0 (fun r _ hr ↦ absurd (Subtype.ext (Fin.ext (by have := r.1.2; omega))) hr) (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [blockCount_extMap_zero]; by_cases h : m = grOne p N <;> [(subst h; simp [grOne]); simp [h, show m.1.1 ≠ 1 from fun h1 ↦ h (Subtype.ext (Fin.ext h1))]]
    have hO : blockCount (extOdd u) m.1.1 = 0 := by
      rw [extOdd, blockCount_piMap]; exact Finset.sum_eq_zero fun r _ ↦ by have := r.1.2; rcases r.2 with ⟨t, ht⟩; omega
    change (blockCount (extEven u) m.1.1 : ℝ) - (blockCount (extOdd u) m.1.1 : ℝ) = Pi.single (grOne p N) (1 : ℝ) m
    rw [hE, hO]; by_cases h : m = grOne p N <;> simp [h]
  | succ k ih =>
    intro d hd u
    let u0 := jordanBlock K (d 0); let uR : Module.End K (∀ i : Fin k, Fin (d i.succ) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i.succ)
    let e : (∀ i : Fin (k + 1), Fin (d i) → K) ≃ₗ[K] (Fin (d 0) → K) × (∀ i : Fin k, Fin (d i.succ) → K) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ), invFun := fun p ↦ Fin.cases p.1 p.2
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext (Fin.cases rfl fun _ ↦ rfl), right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    have he : ∀ v, e (u v) = LinearMap.prodMap u0 uR (e v) := fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
    have hE : grClass p N (extEven u) = grClass p N (extEven (LinearMap.prodMap u0 uR)) := by
      ext m; change (blockCount (extEven u) m.1.1 : ℝ) = _; rw [blockCount_extEven_conj e he m.1.1]
    have hO : grClass p N (extOdd u) = grClass p N (extOdd (LinearMap.prodMap u0 uR)) := by
      ext m; change (blockCount (extOdd u) m.1.1 : ℝ) = _; rw [blockCount_extOdd_conj e he m.1.1]
    have hu0 : (u0 - 1) ^ (p ^ N) = 0 := by rw [jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le K (hd 0)
    have huR : (uR - 1) ^ (p ^ N) = 0 := sub_one_pow_prime_pow_piMap p N fun i ↦ by rw [jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le K (hd i.succ)
    rw [hE, hO, grClass_extEven_sub_extOdd_prodMap p N hu0 huR, Fin.prod_univ_succ, ← ih (fun i ↦ d i.succ) (fun i ↦ hd i.succ)]; rfl

/-- **Corollary 6.3 (Q12 level-`N` equivalence)**. -/
theorem n1_contra_cor63 {K : Type*} [Field K] (p N : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (hN : 1 ≤ N) :
    (∏ d ∈ (Finset.Icc 1 (p ^ N)).filter Even, grDelta K p N d) ≠ 0 ↔
      ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i, 1 ≤ d i) → (∀ i, d i ≤ p ^ N) → (∀ i, Even (d i)) → 2 ≤ ∑ i : Fin k, d i →
        let u : Module.End K (∀ i : Fin k, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
        ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
          ∀ x, e (extEven u x) = extOdd u (e x) := by
  classical; have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hpN3 : 3 ≤ p ^ N := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hnd2 : ¬ p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
  obtain ⟨e, _, _, _, he0, _, _⟩ := n1_contra_prop62 (K := K) p N
  constructor
  · intro hprod k d hd1 hdle hdeven _ u
    obtain ⟨i, hi⟩ : ∃ i, e (∏ m ∈ (Finset.Icc 1 (p ^ N)).filter Even, grDelta K p N m) i ≠ 0 := by
      by_contra hall; exact hprod ((he0 _).mpr fun i ↦ not_ne_iff.mp (Classical.not_exists.mp hall i))
    rw [map_prod, Finset.prod_apply] at hi
    rintro ⟨eqv, heqv⟩
    have hdiff0 : grClass p N (extEven u) - grClass p N (extOdd u) = 0 := sub_eq_zero.mpr (grClass_conj p N eqv heqv)
    rw [grClass_extEven_sub_extOdd_piMap p N d hdle] at hdiff0
    have hval0 : e (∏ j : Fin k, grDelta K p N (d j)) i = 0 := by rw [hdiff0, map_zero]; rfl
    rw [map_prod, Finset.prod_apply] at hval0
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hval0
    exact hi (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1 j, hdle j⟩, hdeven j⟩) hj0)
  · intro hsep hprod0
    let S : Finset ℕ := (Finset.Icc 1 (p ^ N)).filter Even
    let eqS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let d : Fin S.card → ℕ := fun i ↦ (eqS i).1
    have hd1 : ∀ i, 1 ≤ d i := fun i ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (eqS i).2).1).1
    have hdle : ∀ i, d i ≤ p ^ N := fun i ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (eqS i).2).1).2
    have hdeven : ∀ i, Even (d i) := fun i ↦ (Finset.mem_filter.mp (eqS i).2).2
    let i2 : Fin S.card := eqS.symm ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨1, rfl⟩⟩⟩
    have hsum2 : 2 ≤ ∑ i : Fin S.card, d i :=
      le_trans (by simp [d, i2]) (Finset.single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i2))
    let u : Module.End K (∀ i : Fin S.card, Fin (d i) → K) := LinearMap.piMap fun i ↦ jordanBlock K (d i)
    have hu_pow : (u - 1) ^ (p ^ N) = 0 := sub_one_pow_prime_pow_piMap p N fun i ↦ by rw [jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le K (hdle i)
    have hnotIp : ¬ InIp p u := fun hin ↦ by
      have h0 := hin 2 hnd2; rw [blockCount_piMap] at h0
      have hle := Finset.single_le_sum (f := fun i : Fin S.card ↦ blockCount (jordanBlock K (d i)) 2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i2)
      simp [d, i2, blockCount_jordanBlock K (by omega : 0 < 2) 2] at hle; omega
    have hgr_eq : grClass p N (extEven u) = grClass p N (extOdd u) := sub_eq_zero.mp <| by
      rw [grClass_extEven_sub_extOdd_piMap (K := K) p N d hdle, Equiv.prod_comp eqS (fun x : S ↦ grDelta K p N x.1), Finset.prod_coe_sort S, hprod0]
    have hsame : SameModIp p (extEven u) (extOdd u) := fun c hc ↦ by
      by_cases hcle : c ≤ p ^ N
      · exact Nat.cast_injective (congrArg (fun x : GrAlg K p N ↦ x.toFun ⟨⟨c, Nat.lt_succ_of_le hcle⟩, Nat.pos_of_ne_zero (fun h0 ↦ hc (h0 ▸ dvd_zero p)), hc⟩) hgr_eq)
      · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero (sub_one_pow_prime_pow_piMap p N fun r ↦ sub_one_pow_prime_pow_extMap p N hu_pow r.1.1) (by omega),
          blockCount_eq_zero_of_sub_one_pow_eq_zero (sub_one_pow_prime_pow_piMap p N fun r ↦ sub_one_pow_prime_pow_extMap p N hu_pow r.1.1) (by omega)]
    exact hsep S.card d hd1 hdle hdeven hsum2
      (exists_linearEquiv_of_blockCount_eq (isUnipotent_extEven ⟨p ^ N, hu_pow⟩) (isUnipotent_extOdd ⟨p ^ N, hu_pow⟩)
        ((prop61_halfSpin_iff_sameModIp p ⟨p ^ N, hu_pow⟩ hnotIp).mpr hsame))

end GreenRingAndQ12

/-! ### 2. `§7.2` Corollaries: Hereditary `n_1(Λ^odd) = 0` and Middle-Degree Parity -/

section Sec72Corollaries

variable {K : Type*} [Field K]

/-- **Corollary 1 of §7.2 (`(S)` is hereditary)**:
if `n_1(Λ^odd(L₁ ⊕ L₂)) = 0`, then `n_1(Λ^odd L₁) = 0` and `n_1(Λ^odd L₂) = 0`. -/
theorem n1_contra_sec72_hereditary {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂] {u₁ : Module.End K M₁} {u₂ : Module.End K M₂}
    (_hu₁ : IsUnipotent u₁) (_hu₂ : IsUnipotent u₂) (h0 : n1 (extOdd (LinearMap.prodMap u₁ u₂)) = 0) :
    n1 (extOdd u₁) = 0 ∧ n1 (extOdd u₂) = 0 :=
  ⟨n1_extOdd_left_zero_of_prodMap h0, n1_extOdd_left_zero_of_prodMap (by
    rw [n1, blockCount_extOdd_conj (f := LinearMap.prodMap u₂ u₁) (g := LinearMap.prodMap u₁ u₂) (LinearEquiv.prodComm K M₂ M₁) (fun _ ↦ rfl) 1]; exact h0)⟩

/-- **Corollary 2 of §7.2 (Middle-degree `n_1` parity for `dim L ≡ 2 mod 4`)**:
for an odd prime `p`, field `K` of characteristic `p`, and unipotent `u : End K M` with
`finrank K M = 2 * m` and `Odd m`, `n_1(Λ^m(u))` is even. -/
theorem n1_contra_sec72_mid_even {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) {u : Module.End K M} (hu : IsUnipotent u)
    {m : ℕ} (hdim : finrank K M = 2 * m) (hm : Odd m) : Even (n1 (extMap m u)) := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : K) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0))
    obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hsum : m + m = finrank K M := by omega
  let f : Module.End K (⋀[K]^m M) := extMap m u; let D : Module.End K (⋀[K]^m M) := f - 1
  let vol := (Module.finBasis K M).exteriorPowerTopEquiv
  let B₀ : (⋀[K]^m M) →ₗ[K] (⋀[K]^m M) →ₗ[K] K := exteriorPower.wedgePairing vol hsum
  have hB₀ : B₀.IsPerfPair := inferInstance
  have hinv : ∀ x y, B₀ (f x) (f y) = B₀ x y := fun x y ↦ by
    change (hsum ▸ vol.toLinearMap) (exteriorPower.wedge K M m m (extMap m u x) (extMap m u y)) = _
    rw [← extMap_wedge]
    exact (fun {n} (h : m + m = n) (vol' : (⋀[K]^n M) ≃ₗ[K] K) (h1 : extMap n u = 1) (z : ⋀[K]^(m + m) M) ↦ by
      subst h; change vol' (extMap (m + m) u z) = vol' z; rw [h1, Module.End.one_apply]) hsum vol (extMap_finrank_eq_one hu) _
  have halt₀ : ∀ x, B₀ x x = 0 := fun x ↦ by
    change (hsum ▸ vol.toLinearMap) (exteriorPower.wedge K M m m x x) = 0
    rw [wedge_self_eq_zero_of_odd hm h2ne x, map_zero]
  have hskew₀ : ∀ x y, B₀ x y = -B₀ y x := fun x y ↦ by
    have h0 := halt₀ (x + y); simp only [map_add, LinearMap.add_apply, halt₀, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have horth_D : ∀ x z, x ∈ LinearMap.ker D → B₀ x (D z) = 0 := fun x z hx ↦ by
    have hfx : f x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    change B₀ x (f z - z) = 0; rw [map_sub, ← hinv x z, hfx, sub_self]
  let B : BottomLayer D 1 →ₗ[K] BottomLayer D 1 →ₗ[K] K := (layerDen D 1).liftQ
    { toFun := fun x ↦ (layerDen D 1).liftQ ((B₀ x.1).comp (layerNum D 1).subtype)
        (fun y hy ↦ by obtain ⟨z, hz⟩ := hy.2; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← hz, pow_one]; exact horth_D x.1 z x.2.1)
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩; exact LinearMap.add_apply _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩; exact LinearMap.smul_apply _ _ _ }
    (fun x hx ↦ LinearMap.ext fun q ↦ by
      rcases Submodule.Quotient.mk_surjective _ q with ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hx.2; change B₀ x.1 y.1 = 0; rw [hskew₀, ← hz, pow_one, horth_D y.1 z y.2.1, neg_zero])
  have hB_inj : Function.Injective B := (injective_iff_map_eq_zero B).mpr fun q hq ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]; refine ⟨x.2.1, ?_⟩; rw [pow_one]
    let eB := LinearEquiv.ofBijective B₀ hB₀.bijective_left
    have hmap_eq : Submodule.map eB.toLinearMap (LinearMap.range D) = (LinearMap.ker D).dualAnnihilator :=
      Submodule.eq_of_le_of_finrank_eq
        (fun _ ⟨_, ⟨z, rfl⟩, h⟩ ↦ h ▸ Submodule.mem_dualAnnihilator.mpr fun y hy ↦ by change B₀ (D z) y = 0; rw [hskew₀, horth_D y z hy, neg_zero])
        (by rw [LinearEquiv.finrank_map_eq]
            have h1 := LinearMap.finrank_range_add_finrank_ker D
            have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker D); omega)
    have hx_ann : eB x.1 ∈ (LinearMap.ker D).dualAnnihilator := Submodule.mem_dualAnnihilator.mpr fun y hy ↦ by
      have := LinearMap.congr_fun hq (Submodule.Quotient.mk ⟨y, ⟨hy, ⟨y, rfl⟩⟩⟩); simpa [B, eB] using this
    rw [← hmap_eq, Submodule.mem_map] at hx_ann; obtain ⟨w, hw, hweq⟩ := hx_ann; exact (eB.injective hweq) ▸ hw
  have halt : ∀ q, B q q = 0 := fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩; exact halt₀ x.1
  have hB_finj : Function.Injective B.flip := (injective_iff_map_eq_zero B.flip).mpr fun q hq ↦ hB_inj <| LinearMap.ext fun r ↦ by
    have hqr : B r q = 0 := LinearMap.congr_fun hq r
    have hsk : B q r = -B r q := by have h0 := halt (q + r); simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h0; exact eq_neg_of_add_eq_zero_right h0
    rw [hsk, hqr, neg_zero]; rfl
  have hB_perf : B.IsPerfPair :=
    ⟨⟨hB_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hB_inj⟩,
     ⟨hB_finj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hB_finj⟩⟩
  exact finrank_even_of_isPerfPair_alt (n1 f) (BottomLayer D 1) (finrank_bottomLayer_eq_blockCount f le_rfl) B hB_perf halt

end Sec72Corollaries

end

end OddPJordan
