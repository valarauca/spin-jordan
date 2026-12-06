module

public import JordanCore.Defs
public import JordanCore.Layers
public import JordanCore.TensorJordan
public import Mathlib.LinearAlgebra.Trace
import JordanCore.Basic
import JordanCore.Exterior
import JordanCore.KrullSchmidt
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi

set_option linter.style.header false

/-! # OddPJordan.Engine.VerP
Trace-negligible ideal `IsNegligible`, canonical `P`-splitting (`PSplitSpace`, `exists_pSplit_equiv`,
`pSplit_jordanBlock_equiv`), bottom-layer monoidality (`blockCount_bottomLayerMap_tensor`),
unconditional Property `(A)`, `sdim_tensorMap`, `green_recurrence_mod_Ip`, `bottomLayer_chain_ambiguity`,
`H0Layer`, `sdimSP_outerTensor`, and `sdimSPPoly_prodMap`. -/

namespace OddPJordan

open Module JordanCore Polynomial
open scoped TensorProduct

section PrivateHelpers
variable {K M N P Z : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] [AddCommGroup Z] [Module K Z]
private lemma one_add_pow_prime_eq_one (p : ℕ) [Fact p.Prime] [CharP K p] {D : Module.End K M} (hD : D ^ p = 0) : (1 + D) ^ p = 1 :=
  sub_eq_zero.mp ((by simpa [pow_one] using (sub_one_pow_prime_pow (K := K) p (1 + D) 1).symm).trans hD)
private lemma sub_one_pow_prime_pow_of_le (p : ℕ) [Fact p.Prime] [CharP K p] (f : Module.End K M) {a b : ℕ} (hab : a ≤ b) (hf : f ^ (p ^ a) = 1) : (f - 1) ^ (p ^ b) = 0 := by
  rw [sub_one_pow_prime_pow p f b]; obtain ⟨m, hm⟩ := pow_dvd_pow p hab; rw [hm, pow_mul, hf, one_pow, sub_self]
private lemma pow_prime_pow_sub_one_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} {f : Module.End K M} (hf : (f - 1) ^ (p ^ (n + 1)) = 0) : (f ^ (p ^ n) - 1) ^ p = 0 := by
  rw [← sub_one_pow_prime_pow p f n, ← pow_mul, mul_comm, ← pow_succ']; exact hf
private lemma tensorMap_sub_one_pow_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) {f : Module.End K M} {g : Module.End K N}
    (hf : (f - 1) ^ (p ^ k) = 0) (hg : (g - 1) ^ (p ^ k) = 0) : (TensorProduct.map f g - 1) ^ (p ^ k) = 0 := by
  rw [sub_one_pow_prime_pow p _ k, tensorMap_pow, sub_eq_zero.mp ((sub_one_pow_prime_pow p f k).symm.trans hf), sub_eq_zero.mp ((sub_one_pow_prime_pow p g k).symm.trans hg),
    show TensorProduct.map (1 : Module.End K M) (1 : Module.End K N) = 1 from TensorProduct.ext' fun _ _ ↦ by simp, sub_self]
private lemma tensorMap_pow_sub_one_eq_tensorDiff (s : ℕ) (u : Module.End K M) (v : Module.End K N) : TensorProduct.map u v ^ s - 1 = tensorDiff (u ^ s - 1) (v ^ s - 1) := by simp only [tensorDiff, tensorMap_pow, add_sub_cancel]
private lemma bottomLayerHom_add {DM : Module.End K M} {DN : Module.End K N} (f₁ f₂ : M →ₗ[K] N) (h₁ : ∀ x, f₁ (DM x) = DN (f₁ x)) (h₂ : ∀ x, f₂ (DM x) = DN (f₂ x)) (c : ℕ) :
    bottomLayerHom DM DN (f₁ + f₂) (fun x ↦ by simp [h₁ x, h₂ x]) c = bottomLayerHom DM DN f₁ h₁ c + bottomLayerHom DM DN f₂ h₂ c :=
  LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩; rw [LinearMap.add_apply, bottomLayerHom_mkQ, bottomLayerHom_mkQ, bottomLayerHom_mkQ, ← Submodule.Quotient.mk_add]; rfl
private lemma blockCount_bottomLayerMap_prodMap [FiniteDimensional K M] [FiniteDimensional K N] {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN) (c d : ℕ) :
    blockCount (bottomLayerMap (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN) (commute_prodMap hM hN) c) d = blockCount (bottomLayerMap DM xM hM c) d + blockCount (bottomLayerMap DN xN hN c) d := by
  rw [blockCount_conj _ _ (bottomLayerProdEquiv DM DN c) (bottomLayerProdEquiv_map hM hN c) d, blockCount_prodMap]
private lemma bottomLayerMap_congr_diff [FiniteDimensional K M] {D₁ D₂ x : Module.End K M} (h : D₁ = D₂) (h₁ : Commute D₁ x) (h₂ : Commute D₂ x) (c d : ℕ) :
    blockCount (bottomLayerMap D₁ x h₁ c) d = blockCount (bottomLayerMap D₂ x h₂ c) d := by subst h; rfl
private lemma commute_conj {D x : Module.End K M} {DN : Module.End K N} (hDx : Commute D x) (φ : M ≃ₗ[K] N) (hφ : ∀ v, φ (D v) = DN (φ v)) : Commute DN (φ.conj x) :=
  LinearMap.ext fun z ↦ by
    have h1 := LinearMap.congr_fun hDx.eq (φ.symm z); have hs : φ.symm (DN z) = D (φ.symm z) := φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
    simp only [Module.End.mul_apply, LinearEquiv.conj_apply] at h1 ⊢; rw [hs, ← h1, hφ]
private lemma prodMap_pow_eq (f : Module.End K M) (g : Module.End K N) (k : ℕ) : LinearMap.prodMap f g ^ k = LinearMap.prodMap (f ^ k) (g ^ k) := by
  induction k with | zero => ext ⟨_, _⟩ <;> simp | succ k ih => rw [pow_succ', pow_succ', pow_succ', ih]; ext ⟨_, _⟩ <;> rfl
private lemma lTensor_pow (V : Type*) [AddCommGroup V] [Module K V] (D : Module.End K M) (k : ℕ) : LinearMap.lTensor V D ^ k = LinearMap.lTensor V (D ^ k) := by
  induction k with | zero => exact TensorProduct.ext' fun _ _ ↦ by simp | succ k ih => exact TensorProduct.ext' fun _ _ ↦ by simp [pow_succ, Module.End.mul_apply, ih]
private lemma piMap_pow_apply {ι : Type*} {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] (f : ∀ i, Module.End K (Q i)) (k : ℕ) (v : ∀ i, Q i) (i : ι) :
    (LinearMap.piMap f ^ k) v i = (f i ^ k) (v i) := by
  induction k generalizing v with | zero => rfl | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]; rfl
private lemma tensor_map_eq {A B C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (f g : (A ⊗[K] B) →ₗ[K] C) (h : ∀ a b, f (a ⊗ₜ[K] b) = g (a ⊗ₜ[K] b)) (z) : f z = g z := LinearMap.congr_fun (TensorProduct.ext' h) z
private lemma tensor4_eq {A B C D W : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D] [AddCommGroup W] [Module K W]
    (f g : ((A ⊗[K] B) ⊗[K] (C ⊗[K] D)) →ₗ[K] W) (h : ∀ a b c d, f ((a ⊗ₜ[K] b) ⊗ₜ[K] (c ⊗ₜ[K] d)) = g ((a ⊗ₜ[K] b) ⊗ₜ[K] (c ⊗ₜ[K] d))) (z) : f z = g z :=
  tensor_map_eq f g (fun u v ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul a b => induction v using TensorProduct.inductionOn with | tmul c d => exact h a b c d | add _ _ hx hy => simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]) z
private def blEquiv {DM : Module.End K M} {DN : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ x, e (DM x) = DN (e x)) (c : ℕ) : BottomLayer DM c ≃ₗ[K] BottomLayer DN c :=
  LinearEquiv.ofLinearMap (bottomLayerHom DM DN e.toLinearMap he c) (bottomLayerHom DN DM e.symm.toLinearMap (fun y ↦ e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])) c)
    (LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; simp only [LinearMap.comp_apply, LinearMap.id_apply, bottomLayerHom_mkQ]; congr 1; exact Subtype.ext (e.apply_symm_apply v.1))
    (LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; simp only [LinearMap.comp_apply, LinearMap.id_apply, bottomLayerHom_mkQ]; congr 1; exact Subtype.ext (e.symm_apply_apply v.1))
private lemma bottomLayer_pi_eq_zero_iff {ι : Type*} [Fintype ι] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] (D : ∀ i, Module.End K (Q i)) (c : ℕ) (q : BottomLayer (LinearMap.piMap D) c) :
    q = 0 ↔ ∀ j, bottomLayerHom (LinearMap.piMap D) (D j) (LinearMap.proj j) (fun _ ↦ rfl) c q = 0 := by
  rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; simp only [bottomLayerHom_mkQ, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨_, w, hw⟩ j ↦ ⟨congr_fun (LinearMap.mem_ker.mp v.2.1) j, w j, by change (D j ^ c) (w j) = v.1 j; rw [← piMap_pow_apply]; exact congr_fun hw j⟩,
    fun h ↦ ⟨v.2.1, fun j ↦ Classical.choose (h j).2, funext fun j ↦ by rw [piMap_pow_apply]; exact Classical.choose_spec (h j).2⟩⟩
private lemma piBlockHom_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {a : ι → ℕ} {b : κ → ℕ} (f : (∀ i, Fin (a i) → K) →ₗ[K] (∀ j, Fin (b j) → K)) (j : κ) (i : ι) (x : Fin (a i) → K) :
    piBlockHom f j i x = f (Pi.single i x) j := by
  rw [piBlockHom_sum f (Pi.single i x) j, Finset.sum_eq_single i (fun l _ hli ↦ by simp [Pi.single_eq_of_ne hli]) (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
private lemma mem_ker_shift_pow_iff (m s : ℕ) (v : Fin m → K) : v ∈ LinearMap.ker (shift K m ^ s) ↔ ∀ j : Fin m, s ≤ j.1 → v j = 0 := by
  rw [LinearMap.mem_ker]; refine ⟨fun hv j hj ↦ ?_, fun hv ↦ funext fun i ↦ by rw [shift_pow_apply]; split_ifs with hlt <;> [exact hv ⟨i.1 + s, hlt⟩ (by dsimp; omega); rfl]⟩
  have h1 := congr_fun hv ⟨j.1 - s, by omega⟩; rw [shift_pow_apply, dif_pos (by omega)] at h1; rwa [show (⟨j.1 - s + s, by omega⟩ : Fin m) = j from Fin.ext (by dsimp; omega)] at h1
private lemma mem_range_shift_pow_iff (m k : ℕ) (v : Fin m → K) : v ∈ LinearMap.range (shift K m ^ k) ↔ ∀ j : Fin m, m - k ≤ j.1 → v j = 0 :=
  ⟨fun ⟨_, hw⟩ j hj ↦ by rw [← hw, shift_pow_apply]; simp [show ¬ j.1 + k < m by omega], fun hv ↦
    ⟨fun i ↦ if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0, funext fun j ↦ by rw [shift_pow_apply]; by_cases hlt : j.1 + k < m <;> simp [hlt, show k ≤ j.1 + k by omega] <;> exact (hv j (by omega)).symm⟩⟩
private lemma jordanBlock_layer_len (s k r c : ℕ) (hrs : r ≤ s) (hc : 1 ≤ c) :
    min s (k * s + r - (c - 1) * s) - min s (k * s + r - c * s) = if c = k + 1 then r else if c = k then s - r else 0 := by
  have hcs : (c - 1) * s + s = c * s := by rw [← add_one_mul, Nat.sub_add_cancel hc]
  have hmul : ∀ n, (n + 1) * s = n * s + s := fun n ↦ by ring
  split_ifs with h1 h2
  · subst h1; have := hmul k; rw [Nat.add_sub_cancel]; omega
  · subst h2; omega
  · rcases lt_or_gt_of_ne h2 with hlt | hgt <;> [have := Nat.mul_le_mul_right s hlt; have := Nat.mul_le_mul_right s (show k + 1 ≤ c - 1 by omega)] <;> [have := hmul c; have := hmul k] <;> omega
private lemma sameModIp_tensor_left (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N] [FiniteDimensional K P]
    {f₁ : Module.End K M} {f₂ : Module.End K N} {g : Module.End K P} (hf₁ : IsUnipotent f₁) (hf₂ : IsUnipotent f₂) (hg : IsUnipotent g) (h : SameModIp p f₁ f₂) :
    SameModIp p (TensorProduct.map f₁ g) (TensorProduct.map f₂ g) := by
  classical
  have hexp : ∀ {V : Type _} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {f : Module.End K V}, IsUnipotent f → ∀ B, finrank K V ≤ B → ∀ c,
      blockCount (TensorProduct.map f g) c = ∑ m ∈ Finset.Icc 1 B, blockCount f m * blockCount (TensorProduct.map (jordanBlock K m) g) c := fun {V} _ _ _ {f} hf B hB c ↦ by
    obtain ⟨k, a, e, ha, he, hcard⟩ := exists_piMap_jordanBlock hf
    rw [blockCount_tensor_conj e he (LinearEquiv.refl K _) (fun _ ↦ rfl) c, blockCount_tensor_piMap_left, ← Finset.sum_fiberwise_of_maps_to (g := a) fun i _ ↦ Finset.mem_Icc.mpr ⟨ha i, by
      have hsum : ∑ l : Fin k, a l = finrank K V := by rw [e.finrank_eq, Module.finrank_pi_fintype]; simp
      have := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega⟩]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [hcard m (Finset.mem_Icc.mp hm).1, Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const, smul_eq_mul]
  let B := max (finrank K M) (finrank K N); intro c hc; rw [hexp hf₁ B (le_max_left _ _) c, hexp hf₂ B (le_max_right _ _) c]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; by_cases hd : p ∣ m
  · rw [inIp_tensor_left p (isUnipotent_jordanBlock K m) hg (fun d hnd ↦ by rw [blockCount_jordanBlock K (Finset.mem_Icc.mp hm).1 d, if_neg fun heq ↦ hnd (heq ▸ hd)]) c hc, mul_zero, mul_zero]
  · rw [h m hd]
private noncomputable def partialTrace {ι : Type*} [Fintype ι] (b : Basis ι K Z) (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) : N →ₗ[K] M :=
  ∑ i : ι, ((TensorProduct.rid K M).toLinearMap.comp (LinearMap.lTensor M (b.coord i))).comp (g.comp ((TensorProduct.mk K N Z).flip (b i)))
private lemma partialTrace_lTensor_comm {ι : Type*} [Fintype ι] (b : Basis ι K Z) (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) (a : Module.End K Z) :
    partialTrace b ((LinearMap.lTensor M a).comp g) = partialTrace b (g.comp (LinearMap.lTensor N a)) := by
  have hcoord : ∀ (i : ι) (x : M ⊗[K] Z), (TensorProduct.rid K M) ((LinearMap.lTensor M (b.coord i)) ((LinearMap.lTensor M a) x)) = ∑ j : ι, (b.coord i (a (b j))) • (TensorProduct.rid K M) ((LinearMap.lTensor M (b.coord j)) x) := fun i x ↦
    tensor_map_eq (((TensorProduct.rid K M).toLinearMap.comp (LinearMap.lTensor M (b.coord i))).comp (LinearMap.lTensor M a)) (∑ j : ι, (b.coord i (a (b j))) • ((TensorProduct.rid K M).toLinearMap.comp (LinearMap.lTensor M (b.coord j))))
      (fun m z ↦ by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
        conv_lhs => rw [← b.sum_repr z]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_smul, mul_smul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_comm]; rfl) x
  ext n; simp only [partialTrace, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul]
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← b.sum_repr (a (b j))]
  simp [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul]
private lemma partialTrace_rTensor_left {ι : Type*} [Fintype ι] (b : Basis ι K Z) (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) (u : Module.End K M) :
    partialTrace b ((LinearMap.rTensor Z u).comp g) = u.comp (partialTrace b g) :=
  LinearMap.ext fun n ↦ by simp only [partialTrace, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ tensor_map_eq (((TensorProduct.rid K M).toLinearMap.comp (LinearMap.lTensor M (b.coord i))).comp (LinearMap.rTensor Z u)) (u.comp ((TensorProduct.rid K M).toLinearMap.comp (LinearMap.lTensor M (b.coord i)))) (fun _ _ ↦ by simp) (g (n ⊗ₜ[K] b i))
private lemma trace_eq_trace_partialTrace [FiniteDimensional K M] [FiniteDimensional K Z] {ι : Type*} [Fintype ι] (bZ : Basis ι K Z) (g : (N ⊗[K] Z) →ₗ[K] (M ⊗[K] Z)) (f : M →ₗ[K] N) :
    LinearMap.trace K (M ⊗[K] Z) (g.comp (LinearMap.rTensor Z f)) = LinearMap.trace K M ((partialTrace bZ g).comp f) := by
  classical; let bM := Module.finBasis K M; let bMZ := bM.tensorProduct bZ
  rw [LinearMap.trace_eq_matrix_trace K bMZ, LinearMap.trace_eq_matrix_trace K bM]; simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, bMZ, LinearMap.comp_apply]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [partialTrace, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [show (LinearMap.rTensor Z f) ((bM.tensorProduct bZ) (i, j)) = f (bM i) ⊗ₜ[K] bZ j by simp [Basis.tensorProduct_apply]]
  induction g (f (bM i) ⊗ₜ[K] bZ j) using TensorProduct.inductionOn with | tmul _ _ => simp [Basis.tensorProduct_repr_tmul_apply] | add _ _ hx hy => simp [map_add, hx, hy]
private lemma shift_pow_top {a : ℕ} (ha : 1 ≤ a) (j : Fin a) : (shift K a ^ (a - 1 - j.1)) (Pi.single (⟨a - 1, by omega⟩ : Fin a) (1 : K)) = Pi.single j 1 := by
  funext i; rw [shift_pow_apply]; by_cases hlt : i.1 + (a - 1 - j.1) < a
  · simp only [hlt, ↓reduceDIte]; by_cases hij : i = j
    · subst hij; rw [show (⟨i.1 + (a - 1 - i.1), hlt⟩ : Fin a) = ⟨a - 1, by omega⟩ from Fin.ext (by dsimp; omega), Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))), Pi.single_eq_of_ne hij]
  · simp only [hlt, ↓reduceDIte]; rw [Pi.single_eq_of_ne (fun h ↦ by subst h; omega)]
private lemma shift_intertwine_pow {a b : ℕ} {f : (Fin a → K) →ₗ[K] (Fin b → K)} (hf : ∀ x, f (shift K a x) = shift K b (f x)) (k : ℕ) (x : Fin a → K) : f ((shift K a ^ k) x) = (shift K b ^ k) (f x) := by
  induction k with | zero => rfl | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hf, ih]
private lemma trace_fin_fun {m : ℕ} (u : Module.End K (Fin m → K)) : LinearMap.trace K (Fin m → K) u = ∑ i : Fin m, u (Pi.single i 1) i := by
  have hu : u = ∑ i : Fin m, (LinearMap.proj (R := K) (φ := fun _ : Fin m ↦ K) i).smulRight (u (Pi.single i 1)) := LinearMap.ext fun v ↦ by
    conv_lhs => rw [show v = ∑ i : Fin m, v i • Pi.single i (1 : K) from funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, LinearMap.sum_apply]
  conv_lhs => rw [hu]
  simp [map_sum, LinearMap.trace_smulRight]
private lemma trace_pi_comp {kM kN : ℕ} {a : Fin kM → ℕ} {b : Fin kN → ℕ}
    (f : (∀ i, Fin (a i) → K) →ₗ[K] (∀ j, Fin (b j) → K)) (g : (∀ j, Fin (b j) → K) →ₗ[K] (∀ i, Fin (a i) → K)) :
    LinearMap.trace K (∀ i, Fin (a i) → K) (g.comp f) = ∑ i : Fin kM, ∑ j : Fin kN, LinearMap.trace K (Fin (a i) → K) ((piBlockHom g i j).comp (piBlockHom f j i)) := by
  let u := g.comp f
  have hu : u = ∑ i : Fin kM, ∑ r : Fin (a i), ((LinearMap.proj (R := K) (φ := fun _ : Fin (a i) ↦ K) r).comp (LinearMap.proj (R := K) (φ := fun l : Fin kM ↦ Fin (a l) → K) i)).smulRight (u (Pi.single i (Pi.single r 1))) :=
    LinearMap.ext fun v ↦ by
      conv_lhs => rw [show v = ∑ i : Fin kM, ∑ r : Fin (a i), v i r • Pi.single i (Pi.single r (1 : K)) from funext fun l t ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single l (fun i _ hil ↦ Finset.sum_eq_zero fun _ _ ↦ by rw [Pi.single_eq_of_ne (Ne.symm hil), Pi.zero_apply, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single t (fun r _ hrt ↦ by rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hrt), mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, Pi.single_eq_same, mul_one]]
      simp [map_sum, map_smul, LinearMap.sum_apply]
  conv_lhs => change LinearMap.trace K _ u; rw [hu]
  simp only [map_sum, LinearMap.trace_smulRight, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [trace_fin_fun]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show u (Pi.single i (Pi.single r 1)) i = ∑ j : Fin kN, piBlockHom g i j (piBlockHom f j i (Pi.single r 1)) from by
    change g (f (Pi.single i (Pi.single r 1))) i = _; rw [piBlockHom_sum g _ i]; exact Finset.sum_congr rfl fun j _ ↦ congrArg (piBlockHom g i j) (piBlockHom_apply f j i _).symm, Finset.sum_apply]; rfl
private lemma shift_block_trace_eq {a : ℕ} (ha : 1 ≤ a) (u : Module.End K (Fin a → K)) (hu : ∀ x, u (shift K a x) = shift K a (u x)) :
    LinearMap.trace K (Fin a → K) u = (a : K) * u (Pi.single ⟨a - 1, by omega⟩ 1) ⟨a - 1, by omega⟩ := by
  rw [trace_fin_fun, Finset.sum_congr rfl fun j _ ↦ by rw [← shift_pow_top ha j, shift_intertwine_pow hu, shift_pow_apply, dif_pos (by omega)]; exact congrArg (u (Pi.single ⟨a - 1, by omega⟩ 1)) (Fin.ext (by dsimp; omega)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
private lemma shift_block_trace_zero_of_top_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {f : (Fin a → K) →ₗ[K] (Fin b → K)} {g : (Fin b → K) →ₗ[K] (Fin a → K)}
    (hf : ∀ x, f (shift K a x) = shift K b (f x)) (hg : ∀ y, g (shift K b y) = shift K a (g y)) (htop : f (Pi.single ⟨a - 1, by omega⟩ 1) ⟨b - 1, by omega⟩ = 0) :
    LinearMap.trace K (Fin a → K) (g.comp f) = 0 := by
  rw [shift_block_trace_eq ha (g.comp f) (fun x ↦ by simp [hf, hg]), LinearMap.comp_apply,
    show f (Pi.single ⟨a - 1, by omega⟩ 1) = shift K b (fun i ↦ if h : 0 < i.1 then f (Pi.single ⟨a - 1, by omega⟩ 1) ⟨i.1 - 1, by omega⟩ else 0) from funext fun i ↦ by
      rw [shift_apply_val]; by_cases hi : i.1 + 1 < b
      · simp only [hi, ↓reduceDIte, show 0 < i.1 + 1 by omega]; congr 1
      · simp only [hi, ↓reduceDIte]; rw [show i = ⟨b - 1, by omega⟩ from Fin.ext (by dsimp; omega), htop],
    hg, shift_apply_val, dif_neg (by omega), mul_zero]
private lemma shift_block_trace_zero_of_ne {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) {f : (Fin a → K) →ₗ[K] (Fin b → K)} {g : (Fin b → K) →ₗ[K] (Fin a → K)}
    (hf : ∀ x, f (shift K a x) = shift K b (f x)) (hg : ∀ y, g (shift K b y) = shift K a (g y)) : LinearMap.trace K (Fin a → K) (g.comp f) = 0 := by
  have hlt_c : ∀ {a' b' : ℕ} (ha' : 1 ≤ a') (hb' : 1 ≤ b'), a' < b' → ∀ {f' : (Fin a' → K) →ₗ[K] (Fin b' → K)} {g' : (Fin b' → K) →ₗ[K] (Fin a' → K)},
      (∀ x, f' (shift K a' x) = shift K b' (f' x)) → (∀ y, g' (shift K b' y) = shift K a' (g' y)) → LinearMap.trace K (Fin a' → K) (g'.comp f') = 0 := fun ha' hb' hlt hf' hg' ↦
    shift_block_trace_zero_of_top_zero ha' hb' hf' hg' <| by
      have hv0 : (shift K _ ^ _) (f' (Pi.single ⟨_ - 1, by omega⟩ 1)) = 0 := by rw [← shift_intertwine_pow hf', shift_pow_self, LinearMap.zero_apply, map_zero]
      have h0 := congr_fun hv0 ⟨_ - 1 - _, by omega⟩; rw [shift_pow_apply, dif_pos (by omega)] at h0; rwa [show (⟨_ - 1 - _ + _, by omega⟩ : Fin _) = ⟨_ - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h0
  rcases lt_or_gt_of_ne hab with hlt | hgt; · exact hlt_c ha hb hlt hf hg
  · rw [LinearMap.trace_comp_comm']; exact hlt_c hb ha hgt hg hf
private lemma single_zero_mem_layerNum_shift {a : ℕ} (ha : 1 ≤ a) : Pi.single (⟨0, ha⟩ : Fin a) (1 : K) ∈ layerNum (shift K a) a :=
  ⟨LinearMap.mem_ker.mpr (funext fun i ↦ by rw [shift_apply_val]; split_ifs with hlt; · exact Pi.single_eq_of_ne (M := fun _ : Fin a ↦ K) (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) 1; · rfl),
   ⟨Pi.single ⟨a - 1, by omega⟩ 1, shift_pow_top ha ⟨0, ha⟩⟩⟩
private lemma shift_block_bottomLayerHom_zero_iff {a b : ℕ} (ha : 1 ≤ a) (hab : a = b) (f : (Fin a → K) →ₗ[K] (Fin b → K)) (hf : ∀ x, f (shift K a x) = shift K b (f x)) :
    bottomLayerHom (shift K a) (shift K b) f hf a = 0 ↔ f (Pi.single ⟨a - 1, by omega⟩ 1) ⟨b - 1, by omega⟩ = 0 := by
  subst hab
  have hden : layerDen (shift K a) a = ⊥ := Submodule.eq_bot_iff.mpr fun ⟨v, _⟩ hm ↦ Subtype.ext <| by change v ∈ LinearMap.ker (shift K a) ⊓ LinearMap.range (shift K a ^ a) at hm; rwa [shift_pow_self, LinearMap.range_zero, inf_bot_eq, Submodule.mem_bot] at hm
  have hfe0 : f (Pi.single ⟨0, ha⟩ 1) = (f (Pi.single ⟨a - 1, by omega⟩ 1) ⟨a - 1, by omega⟩) • Pi.single ⟨0, ha⟩ 1 := by
    rw [← shift_pow_top ha ⟨0, ha⟩, shift_intertwine_pow hf]; funext i; rw [shift_pow_apply]; by_cases hi : i = ⟨0, ha⟩
    · subst hi; rw [dif_pos (by omega), Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; exact congrArg (f _) (Fin.ext (by dsimp; omega))
    · have : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h); simp [show ¬ i.1 + (a - 1) < a by omega, Pi.single_eq_of_ne hi]
  refine ⟨fun h0 ↦ ?_, fun hc0 ↦ LinearMap.ext fun q ↦ ?_⟩
  · have hv := LinearMap.congr_fun h0 (Submodule.Quotient.mk ⟨Pi.single ⟨0, ha⟩ 1, single_zero_mem_layerNum_shift ha⟩)
    rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, hden, Submodule.mem_bot] at hv; simpa [hfe0] using congr_fun (congrArg Subtype.val hv) ⟨0, ha⟩
  · rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨v, hv⟩, rfl⟩
    rw [bottomLayerHom_mkQ, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, hden, Submodule.mem_bot]; refine Subtype.ext ?_; change f v = 0
    rw [show v = v ⟨0, ha⟩ • Pi.single ⟨0, ha⟩ 1 from funext fun i ↦ by
      by_cases hi : i = ⟨0, ha⟩; · subst hi; simp
      · have : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
        have hker := congr_fun (LinearMap.mem_ker.mp hv.1) ⟨i.1 - 1, by omega⟩; rw [shift_apply_val, dif_pos (by omega)] at hker
        rw [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]; rwa [show (⟨i.1 - 1 + 1, by omega⟩ : Fin a) = i from Fin.ext (by dsimp; omega)] at hker, map_smul, hfe0, hc0, zero_smul, smul_zero]
private lemma subsingleton_bottomLayer_of_blockCount_zero [FiniteDimensional K M] {D : Module.End K M} {c : ℕ} (h0 : 1 ≤ c → blockCount (1 + D) c = 0) : Subsingleton (BottomLayer D c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨fun x y ↦ by rcases Submodule.Quotient.mk_surjective _ x with ⟨u, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨v, rfl⟩; rw [Submodule.Quotient.eq]; exact (u - v).2⟩
  · refine Module.finrank_zero_iff.mp ?_; have h1 := finrank_bottomLayer_eq_blockCount (1 + D) hc; rwa [add_sub_cancel_left, h0 hc] at h1
private lemma subsingleton_bottomLayer_lTensor_shift (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] {m c : ℕ} (hm : 1 ≤ m) (hcm : c ≠ m) :
    Subsingleton (BottomLayer (LinearMap.lTensor V (shift K m)) c) :=
  subsingleton_bottomLayer_of_blockCount_zero fun _ ↦ by
    rw [show 1 + LinearMap.lTensor V (shift K m) = TensorProduct.map (1 : Module.End K V) (jordanBlock K m) from TensorProduct.ext' fun _ _ ↦ by simp [jordanBlock, TensorProduct.tmul_add],
      blockCount_tensor_id_left, blockCount_jordanBlock K hm c, if_neg hcm, mul_zero]
private noncomputable def bottomLayerTensorShiftEquiv (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] {m : ℕ} (hm : 1 ≤ m) :
    V ≃ₗ[K] BottomLayer (LinearMap.lTensor V (shift K m)) m := by
  let D := LinearMap.lTensor V (shift K m)
  have hmem : ∀ v : V, v ⊗ₜ[K] Pi.single (⟨0, hm⟩ : Fin m) (1 : K) ∈ layerNum D m := fun v ↦
    let h0m := single_zero_mem_layerNum_shift (K := K) hm; ⟨by change D _ = 0; simp [D, LinearMap.mem_ker.mp h0m.1], let ⟨w, hw⟩ := h0m.2; ⟨v ⊗ₜ[K] w, by rw [lTensor_pow, LinearMap.lTensor_tmul, hw]⟩⟩
  let toFun : V →ₗ[K] BottomLayer D m := { toFun := fun v ↦ Submodule.Quotient.mk ⟨v ⊗ₜ[K] Pi.single ⟨0, hm⟩ 1, hmem v⟩, map_add' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_add]; exact congrArg _ (Subtype.ext (TensorProduct.add_tmul _ _ _).symm)
    map_smul' := fun r v ↦ by rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; exact congrArg _ (Subtype.ext (TensorProduct.smul_tmul' r v _)) }
  have hden : layerDen D m = ⊥ := Submodule.eq_bot_iff.mpr fun ⟨x, _⟩ hmx ↦ Subtype.ext <| by change x ∈ LinearMap.ker D ⊓ LinearMap.range (D ^ m) at hmx; rwa [lTensor_pow, shift_pow_self, LinearMap.lTensor_zero, LinearMap.range_zero, inf_bot_eq, Submodule.mem_bot] at hmx
  have hinj : Function.Injective toFun := fun v₁ v₂ hv ↦ sub_eq_zero.mp <| by
    have h0 : toFun (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    rw [show toFun (v₁ - v₂) = Submodule.Quotient.mk _ from rfl, Submodule.Quotient.mk_eq_zero, hden, Submodule.mem_bot] at h0
    simpa using congrArg ((TensorProduct.rid K V).toLinearMap.comp (LinearMap.lTensor V (LinearMap.proj ⟨0, hm⟩))) (congrArg Subtype.val h0)
  have hfin : finrank K (BottomLayer D m) = finrank K V := by
    have h1 := finrank_bottomLayer_eq_blockCount (1 + D) hm; rw [add_sub_cancel_left] at h1
    rw [h1, show 1 + D = TensorProduct.map (1 : Module.End K V) (jordanBlock K m) from TensorProduct.ext' fun _ _ ↦ by simp [D, jordanBlock, TensorProduct.tmul_add], blockCount_tensor_id_left, blockCount_jordanBlock K hm m, if_pos rfl, mul_one]
  exact LinearEquiv.ofBijective toFun ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).mp hinj⟩
private lemma bottomLayerTensorShiftEquiv_naturality (V W : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {m : ℕ} (hm : 1 ≤ m) (f : V →ₗ[K] W) (v : V) :
    bottomLayerHom (LinearMap.lTensor V (shift K m)) (LinearMap.lTensor W (shift K m)) (LinearMap.rTensor (Fin m → K) f)
      (tensor_map_eq ((LinearMap.rTensor _ f).comp (LinearMap.lTensor _ _)) ((LinearMap.lTensor _ _).comp (LinearMap.rTensor _ f)) fun _ _ ↦ by simp) m (bottomLayerTensorShiftEquiv (K := K) V hm v) = bottomLayerTensorShiftEquiv (K := K) W hm (f v) := by
  change Submodule.Quotient.mk ⟨LinearMap.rTensor (Fin m → K) f (v ⊗ₜ[K] Pi.single ⟨0, hm⟩ 1), _⟩ = Submodule.Quotient.mk ⟨f v ⊗ₜ[K] Pi.single ⟨0, hm⟩ 1, _⟩; exact congrArg _ (Subtype.ext (by simp))
private noncomputable def pSplitLayerProj (p : ℕ) (V : Fin p → Type _) [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] [∀ c, FiniteDimensional K (V c)] (c : Fin p) :
    BottomLayer (LinearMap.piMap fun d : Fin p ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1))) (c.1 + 1) ≃ₗ[K] V c := by
  let D : ∀ d : Fin p, Module.End K (V d ⊗[K] (Fin (d.1 + 1) → K)) := fun d ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1))
  have hsI : ∀ v, LinearMap.single K (fun d : Fin p ↦ V d ⊗[K] (Fin (d.1 + 1) → K)) c (D c v) = LinearMap.piMap D (LinearMap.single K _ c v) := fun v ↦ funext fun j ↦ by by_cases h : j = c <;> [(subst h; simp); simp [Pi.single_eq_of_ne h]]
  refine (LinearEquiv.ofLinearMap (bottomLayerHom (LinearMap.piMap D) (D c) (LinearMap.proj c) (fun _ ↦ rfl) (c.1 + 1)) (bottomLayerHom (D c) (LinearMap.piMap D) (LinearMap.single K _ c) hsI (c.1 + 1))
    (LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; simp only [LinearMap.comp_apply, LinearMap.id_apply, bottomLayerHom_mkQ]; congr 1; exact Subtype.ext (Pi.single_eq_same c v.1))
    (LinearMap.ext fun q ↦ sub_eq_zero.mp <| (bottomLayer_pi_eq_zero_iff D (c.1 + 1) _).mpr fun j ↦ by
      by_cases h : j = c
      · subst h; rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩; simp only [map_sub, LinearMap.comp_apply, LinearMap.id_apply, bottomLayerHom_mkQ, sub_eq_zero]; congr 1; exact Subtype.ext (Pi.single_eq_same j (v.1 j))
      · haveI := subsingleton_bottomLayer_lTensor_shift (K := K) (V j) (Nat.succ_pos j.1) fun heq ↦ h (Fin.ext (by omega)); exact Subsingleton.elim _ _)).trans (bottomLayerTensorShiftEquiv (K := K) (V c) (Nat.succ_pos c.1)).symm
private lemma pSplitLayerProj_naturality (p : ℕ) (V W : Fin p → Type _) [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] [∀ c, FiniteDimensional K (V c)]
    [∀ c, AddCommGroup (W c)] [∀ c, Module K (W c)] [∀ c, FiniteDimensional K (W c)] (f : ∀ d : Fin p, V d →ₗ[K] W d) (c : Fin p)
    (hf : ∀ x, LinearMap.piMap (fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (f d)) (LinearMap.piMap (fun d : Fin p ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1))) x) =
      LinearMap.piMap (fun d : Fin p ↦ LinearMap.lTensor (W d) (shift K (d.1 + 1))) (LinearMap.piMap (fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (f d)) x))
    (z : BottomLayer (LinearMap.piMap fun d : Fin p ↦ LinearMap.lTensor (V d) (shift K (d.1 + 1))) (c.1 + 1)) :
    pSplitLayerProj (K := K) p W c (bottomLayerHom _ _ (LinearMap.piMap fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (f d)) hf (c.1 + 1) z) = f c (pSplitLayerProj (K := K) p V c z) := by
  apply (bottomLayerTensorShiftEquiv (K := K) (W c) (Nat.succ_pos c.1)).injective
  refine (show _ = bottomLayerHom _ _ (LinearMap.rTensor (Fin (c.1 + 1) → K) (f c)) _ (c.1 + 1) (bottomLayerTensorShiftEquiv (K := K) (V c) (Nat.succ_pos c.1) (pSplitLayerProj (K := K) p V c z)) by
    simp only [pSplitLayerProj, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.ofLinearMap_apply]; rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; simp only [bottomLayerHom_mkQ]; rfl).trans
    (bottomLayerTensorShiftEquiv_naturality (K := K) (V c) (W c) (Nat.succ_pos c.1) (f c) _)
private lemma blockCount_bottomLayerMap_lTensor_rTensor {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (xV : Module.End K V) {DW : Module.End K W} (hDW : IsUnipotent (1 + DW)) {c : ℕ} (hc : 1 ≤ c) (d : ℕ) :
    blockCount (bottomLayerMap (LinearMap.lTensor V DW) (LinearMap.rTensor W xV) (TensorProduct.ext' fun _ _ ↦ by simp) c) d = blockCount (1 + DW) c * blockCount xV d := by
  classical; obtain ⟨k, m, eW, hm_pos, heW, hm_card⟩ := exists_piMap_jordanBlock hDW
  have heW_D : ∀ w, eW (DW w) = LinearMap.piMap (fun i ↦ shift K (m i)) (eW w) := fun w ↦ by
    have h1 := heW w; simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at h1
    rw [show LinearMap.piMap (fun i ↦ jordanBlock K (m i)) (eW w) = eW w + LinearMap.piMap (fun i ↦ shift K (m i)) (eW w) from funext fun i ↦ by simp [jordanBlock]] at h1; exact add_left_cancel h1
  let e := (TensorProduct.congr (LinearEquiv.refl K V) eW).trans (TensorProduct.piRight K K V fun i ↦ Fin (m i) → K)
  rw [blockCount_bottomLayerMap_conj (TensorProduct.ext' fun _ _ ↦ by simp) (commute_piMap fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp) e
      (tensor_map_eq (e.toLinearMap.comp _) (_.comp e.toLinearMap) fun _ _ ↦ funext fun _ ↦ by simp [e, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, heW_D]; rfl)
      (tensor_map_eq (e.toLinearMap.comp _) (_.comp e.toLinearMap) fun _ _ ↦ funext fun _ ↦ by simp [e, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]; rfl) c d,
    blockCount_bottomLayerMap_piMap (fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp) c d]
  have hterm : ∀ i : Fin k, blockCount (bottomLayerMap (LinearMap.lTensor V (shift K (m i))) (LinearMap.rTensor (Fin (m i) → K) xV) (TensorProduct.ext' fun _ _ ↦ by simp) c) d = if m i = c then blockCount xV d else 0 := fun i ↦ by
    by_cases hmc : m i = c
    · subst hmc; rw [if_pos rfl]; exact (blockCount_conj xV _ (bottomLayerTensorShiftEquiv (K := K) V (hm_pos i)) (fun v ↦ (bottomLayerTensorShiftEquiv_naturality (K := K) V V (hm_pos i) xV v).symm) d).symm
    · rw [if_neg hmc]; haveI := subsingleton_bottomLayer_lTensor_shift (K := K) V (hm_pos i) (Ne.symm hmc); exact blockCount_of_subsingleton _ d
  simp_rw [hterm]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hm_card c hc]
private lemma hasParity_tensor_jordanBlock_cp (p : ℕ) [Fact p.Prime] [CharP K p] {a b : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p) (hb1 : 1 ≤ b) (hbp : b ≤ p) :
    HasParity p (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) ((a + b - 1 : ℕ) : ZMod 2) := by
  intro c hc_ndvd hne
  by_cases hap_eq : a = p; · subst hap_eq; rw [blockCount_tensor_comm] at hne; exact absurd (inIp_tensor_jordanBlock_prime p (isUnipotent_jordanBlock K b) c hc_ndvd) hne
  by_cases hbp_eq : b = p; · subst hbp_eq; exact absurd (inIp_tensor_jordanBlock_prime p (isUnipotent_jordanBlock K a) c hc_ndvd) hne
  have hpow := tensorMap_sub_one_pow_prime (K := K) p (jordanBlock_sub_one_pow_eq_zero K hap) (jordanBlock_sub_one_pow_eq_zero K hbp)
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 ↦ hc_ndvd (h0 ▸ dvd_zero p)
  have hcp : c < p := by by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt; · exact hc_ndvd dvd_rfl; · exact hne (blockCount_eq_zero_of_sub_one_pow_eq_zero hpow hgt)
  rw [verP_clebsch_gordan p ha1 (by omega) hb1 (by omega) hc1 hcp] at hne
  have hpar : (a + b + c) % 2 = 1 := by by_contra h; exact hne (by simp [h])
  have hmod : ∀ n : ℕ, (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    push_cast; simp
  rw [hmod c, hmod (a + b - 1), show c % 2 = (a + b - 1) % 2 by omega]
private lemma sdim_tensor_jordanBlock_cp (p : ℕ) [Fact p.Prime] [CharP K p] {a b : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p) (hb1 : 1 ≤ b) (hbp : b ≤ p) :
    sdim p (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) = sdim p (jordanBlock K a) * sdim p (jordanBlock K b) := by
  rw [sdim_of_hasParity p (isUnipotent_tensorMap (isUnipotent_jordanBlock K a) (isUnipotent_jordanBlock K b)) (hasParity_tensor_jordanBlock_cp p ha1 hap hb1 hbp),
    sdim_jordanBlock p ha1, sdim_jordanBlock p hb1, Module.finrank_tensorProduct, finrank_fin_fun, finrank_fin_fun, Nat.cast_mul]
  have hsign : (if ((a + b - 1 : ℕ) : ZMod 2) = 0 then (-1 : ZMod p) else 1) = (-1 : ZMod p) ^ (a + 1) * (-1 : ZMod p) ^ (b + 1) := by
    rw [← pow_add]; by_cases h : Even (a + b - 1)
    · rw [if_pos (zmod2_cast_even h)]; obtain ⟨t, ht⟩ := h; rw [show a + 1 + (b + 1) = 2 * (t + 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    · have hodd := Nat.not_even_iff_odd.mp h; rw [if_neg (by rw [zmod2_cast_odd hodd]; decide)]; obtain ⟨t, ht⟩ := hodd; rw [show a + 1 + (b + 1) = 2 * (t + 2) by omega, pow_mul, neg_one_sq, one_pow]
  rw [hsign]; ring
private lemma bottomLayerMap_sub_one_pow_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] (i c : ℕ) (u : Module.End K M) :
    (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c - 1) ^ (p ^ i) = 0 := by
  let s := p ^ i
  have hpow : ∀ k (x : layerNum (u ^ s - 1) c), (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) c ^ k) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(u ^ k) x.1, mapsTo_ker_inf_range_pow_hom (u ^ k) (fun y ↦ (LinearMap.congr_fun ((commute_pow_sub_one u s).pow_right k).eq y).symm) (c - 1) (Submodule.mem_map_of_mem x.2)⟩ := fun k ↦ by
    induction k with | zero => intro _; rfl | succ k ih => intro x; rw [pow_succ', Module.End.mul_apply, ih, bottomLayerMap_mkQ]; exact congrArg _ (Subtype.ext (by change u ((u ^ k) x.1) = (u ^ (k + 1)) x.1; rw [pow_succ', Module.End.mul_apply]))
  rw [sub_one_pow_prime_pow p _ i]; refine sub_eq_zero.mpr (LinearMap.ext fun q ↦ ?_)
  rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩; rw [hpow s x, Module.End.one_apply]; exact congrArg _ (Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp x.2.1)))
private lemma sdimSP_tensor_of_formula [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ) [Fact p.Prime] [CharP K p]
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hM : Commute DM xM) (hN : Commute DN xN) (hxM : IsUnipotent xM) (hxN : IsUnipotent xN)
    (hbl : ∀ c, 1 ≤ c → c ≤ p - 1 → ∀ d, blockCount (bottomLayerMap (tensorDiff DM DN) (TensorProduct.map xM xN) (commute_tensorDiff_tensorMap hM hN) c) d =
      ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1), blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c * blockCount (TensorProduct.map (bottomLayerMap DM xM hM a) (bottomLayerMap DN xN hN b)) d)
    (hmul : ∀ a ∈ Finset.Icc 1 (p - 1), ∀ b ∈ Finset.Icc 1 (p - 1), sdim p (TensorProduct.map (bottomLayerMap DM xM hM a) (bottomLayerMap DN xN hN b)) = sdim p (bottomLayerMap DM xM hM a) * sdim p (bottomLayerMap DN xN hN b)) :
    sdimSP p (tensorDiff DM DN) (TensorProduct.map xM xN) (commute_tensorDiff_tensorMap hM hN) = sdimSP p DM xM hM * sdimSP p DN xN hN := by
  let B := max (finrank K (M ⊗[K] N)) (finrank K M * finrank K N); let w : ℕ → ZMod p := fun c ↦ (-1 : ZMod p) ^ (c + 1) * (c : ZMod p)
  have hB_t : ∀ c, finrank K (BottomLayer (tensorDiff DM DN) c) ≤ B := fun _ ↦ le_trans ((Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)) (le_max_left _ _)
  have hB_ab : ∀ a b, finrank K (BottomLayer DM a ⊗[K] BottomLayer DN b) ≤ B := fun _ _ ↦ by rw [Module.finrank_tensorProduct]; exact le_trans (Nat.mul_le_mul ((Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)) ((Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _))) (le_max_right _ _)
  rw [sdimSP, Finset.sum_congr rfl fun c hc ↦ by
    rw [sdim_eq_sum_of_le p (isUnipotent_bottomLayerMap (commute_tensorDiff_tensorMap hM hN) (isUnipotent_tensorMap hxM hxN) c) (hB_t c), Finset.mul_sum,
      Finset.sum_congr rfl fun d _ ↦ by rw [hbl c (Finset.mem_Icc.mp hc).1 (Finset.mem_Icc.mp hc).2 d]; push_cast; simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [← hmul a ha b hb, sdim_eq_sum_of_le p (isUnipotent_tensorMap (isUnipotent_bottomLayerMap hM hxM a) (isUnipotent_bottomLayerMap hN hxN b)) (hB_ab a b), Finset.mul_sum], Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [sdimSP, sdimSP, Finset.sum_mul]; refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hpow := tensorMap_sub_one_pow_prime (K := K) p (jordanBlock_sub_one_pow_eq_zero K (by have := (Finset.mem_Icc.mp ha).2; omega : a ≤ p)) (jordanBlock_sub_one_pow_eq_zero K (by have := (Finset.mem_Icc.mp hb).2; omega : b ≤ p))
  have hsab : ∑ c ∈ Finset.Icc 1 (p - 1), w c * (blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c : ZMod p) = w a * w b := by
    rw [← sdim_jordanBlock (K := K) p (Finset.mem_Icc.mp ha).1, ← sdim_jordanBlock (K := K) p (Finset.mem_Icc.mp hb).1,
      ← sdim_tensor_jordanBlock_cp (K := K) p (Finset.mem_Icc.mp ha).1 (by have := (Finset.mem_Icc.mp ha).2; omega) (Finset.mem_Icc.mp hb).1 (by have := (Finset.mem_Icc.mp hb).2; omega),
      sdim_eq_sum_of_le p ⟨p, hpow⟩ (le_max_left _ p), Finset.sum_congr rfl fun _ _ ↦ mul_comm (w _) _]
    exact (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_trans (Nat.sub_le p 1) (le_max_right _ _))) fun c hc hnot ↦ by
      rw [Finset.mem_Icc] at hc hnot; by_cases hcp : c = p <;> [(subst hcp; simp [w]); (rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hpow (by omega), Nat.cast_zero, zero_mul])]).symm
  rw [← Finset.sum_mul, hsab]; ring
private lemma blockCount_jordanBlock_mul_add_one_pow (p : ℕ) [Fact p.Prime] [CharP K p] {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (c : ℕ) :
    let q := p ^ i; blockCount (jordanBlock K (k * q + 1) ^ q) c = blockCount (LinearMap.prodMap (jordanBlock K (k + 1)) (LinearMap.piMap fun _ : Fin (q - 1) ↦ jordanBlock K k)) c := by
  have hp : p.Prime := Fact.out; dsimp only; set q := p ^ i; have hq2 : 2 ≤ q := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hi)
  have hr : ∀ j, rankSeq (jordanBlock K (k * q + 1) ^ q) j = (k * q + 1) - q * j := fun j ↦ by rw [rankSeq, ← sub_one_pow_prime_pow p _ i, ← pow_mul]; exact rankSeq_jordanBlock K _ (q * j)
  rw [blockCount_prodMap, blockCount_piMap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, blockCount_jordanBlock K (by omega : 0 < k + 1) c, blockCount_jordanBlock K hk c]
  rcases Nat.eq_zero_or_pos c with rfl | hc; · simp
  simp only [blockCount, hr]; have hmul : ∀ n, q * (n + 1) = q * n + q := fun n ↦ by ring
  rcases lt_trichotomy c k with hlt | rfl | hgt
  · have : q * (c + 1) ≤ k * q := by rw [mul_comm]; exact Nat.mul_le_mul_right q hlt
    have := hmul (c - 1); rw [Nat.sub_add_cancel hc] at this; have := hmul c; simp [show c ≠ k + 1 by omega, show c ≠ k by omega]; omega
  · have := hmul (k - 1); rw [Nat.sub_add_cancel hk] at this; have := hmul k; simp [show k ≠ k + 1 by omega, mul_comm q k]; rw [Nat.sub_eq_zero_of_le (by nlinarith)]; omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
    · have := hmul k; simp [show k + 1 ≠ k by omega, Nat.add_sub_cancel, mul_comm q k]; rw [Nat.sub_eq_zero_of_le (by nlinarith), Nat.sub_eq_zero_of_le (by nlinarith)]; omega
    · have hA : k * q + 1 ≤ q * (c - 1) := by have := Nat.mul_le_mul_right q (show k + 1 ≤ c - 1 by omega); nlinarith
      simp [show c ≠ k + 1 by omega, show c ≠ k by omega, Nat.sub_eq_zero_of_le hA, Nat.sub_eq_zero_of_le (le_trans hA (Nat.mul_le_mul_left q (Nat.sub_le c 1))), Nat.sub_eq_zero_of_le (le_trans hA (Nat.mul_le_mul_left q (by omega)))]
private lemma green_recurrence_b1_top (p : ℕ) [Fact p.Prime] [CharP K p] {i a : ℕ} (hi : 1 ≤ i) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 2) (d : ℕ) :
    let q := p ^ i; let u := TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K (a * q + 1))
    blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) p) d = if a = p - 2 then blockCount (jordanBlock K 1) d else 0 := by
  have hp : p.Prime := Fact.out; dsimp only; set q := p ^ i; let u := TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K (a * q + 1))
  have hD_pow : ∀ n ≤ p * q, (jordanBlock K n ^ q - 1) ^ p = 0 := fun n hn ↦ by rw [← sub_one_pow_prime_pow p (jordanBlock K n) i, ← pow_mul, jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le K (by nlinarith)
  have hfin : finrank K (BottomLayer (u ^ q - 1) p) = if a = p - 2 then 1 else 0 := by
    rw [finrank_bottomLayer_eq_blockCount (u ^ q) hp.one_le, show u ^ q = TensorProduct.map (jordanBlock K (q + 1) ^ q) (jordanBlock K (a * q + 1) ^ q) from tensorMap_pow _ _ q,
      blockCount_tensor_congr ⟨p, hD_pow (q + 1) (by nlinarith [hp.two_le, pow_pos hp.pos i])⟩ (isUnipotent_prodMap (isUnipotent_jordanBlock K 2) (isUnipotent_piMap fun _ ↦ isUnipotent_jordanBlock K 1))
        ⟨p, hD_pow (a * q + 1) (by have := Nat.mul_le_mul_right q (show a + 1 ≤ p by omega); nlinarith)⟩ (isUnipotent_prodMap (isUnipotent_jordanBlock K (a + 1)) (isUnipotent_piMap fun _ ↦ isUnipotent_jordanBlock K a))
        (fun c ↦ by simpa [one_mul] using blockCount_jordanBlock_mul_add_one_pow (K := K) p hi le_rfl c) (fun c ↦ blockCount_jordanBlock_mul_add_one_pow (K := K) p hi ha1 c) p,
      blockCount_tensor_prodMap_left, blockCount_tensor_prodMap_right, blockCount_tensor_prodMap_right, blockCount_tensor_piMap_left, blockCount_tensor_piMap_left]
    simp_rw [blockCount_tensor_piMap_right, blockCount_tensor_jordanBlock_one_left, blockCount_tensor_jordanBlock_two_le_prime p (by omega : 1 ≤ a + 1) (by omega) p,
      blockCount_tensor_jordanBlock_two_le_prime p ha1 (by omega) p, blockCount_jordanBlock K (by omega : 0 < a + 1) p, blockCount_jordanBlock K ha1 p]
    simp [show a ≠ p by omega, show a + 1 ≠ p by omega, show p ≠ a + 1 by omega, show p ≠ a by omega, show p ≠ a + 1 - 1 by omega, show p ≠ a - 1 by omega, show p = a + 1 + 1 ↔ a = p - 2 by omega]
  by_cases ha_top : a = p - 2
  · rw [if_pos ha_top] at hfin ⊢; rw [eq_one_of_isUnipotent_of_finrank_le_one (isUnipotent_bottomLayerMap (commute_pow_sub_one u q) (isUnipotent_tensorMap (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _)) p) hfin.le, blockCount_one, hfin, blockCount_jordanBlock K one_pos]
  · rw [if_neg ha_top] at hfin ⊢; haveI : Subsingleton (BottomLayer (u ^ q - 1) p) := Module.finrank_zero_iff.mp hfin; exact blockCount_of_subsingleton _ d

end PrivateHelpers

public section

variable {K M N P Z : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] [AddCommGroup Z] [Module K Z]

/-! ### 1. Trace-Negligible Ideal `IsNegligible` -/

@[expose] def IsNegligible (DM : Module.End K M) (DN : Module.End K N) (f : M →ₗ[K] N) : Prop :=
  (∀ x, f (DM x) = DN (f x)) ∧ ∀ g : N →ₗ[K] M, (∀ y, g (DN y) = DM (g y)) → LinearMap.trace K M (g.comp f) = 0
theorem isNegligible_zero (DM : Module.End K M) (DN : Module.End K N) : IsNegligible DM DN (0 : M →ₗ[K] N) := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩
theorem isNegligible_add {DM : Module.End K M} {DN : Module.End K N} {f₁ f₂ : M →ₗ[K] N} (h₁ : IsNegligible DM DN f₁) (h₂ : IsNegligible DM DN f₂) : IsNegligible DM DN (f₁ + f₂) :=
  ⟨fun x ↦ by simp [h₁.1 x, h₂.1 x], fun g hg ↦ by rw [LinearMap.comp_add, map_add, h₁.2 g hg, h₂.2 g hg, add_zero]⟩
theorem isNegligible_neg {DM : Module.End K M} {DN : Module.End K N} {f : M →ₗ[K] N} (h : IsNegligible DM DN f) : IsNegligible DM DN (-f) :=
  ⟨fun x ↦ by simp [h.1 x], fun g hg ↦ by rw [LinearMap.comp_neg, map_neg, h.2 g hg, neg_zero]⟩
theorem isNegligible_sub {DM : Module.End K M} {DN : Module.End K N} {f₁ f₂ : M →ₗ[K] N} (h₁ : IsNegligible DM DN f₁) (h₂ : IsNegligible DM DN f₂) : IsNegligible DM DN (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact isNegligible_add h₁ (isNegligible_neg h₂)
theorem isNegligible_smul {DM : Module.End K M} {DN : Module.End K N} {f : M →ₗ[K] N} (c : K) (h : IsNegligible DM DN f) : IsNegligible DM DN (c • f) :=
  ⟨fun x ↦ by simp [h.1 x], fun g hg ↦ by rw [LinearMap.comp_smul, map_smul, h.2 g hg, smul_zero]⟩
theorem isNegligible_comp_left {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P} {f : M →ₗ[K] N} {h : N →ₗ[K] P} (hf : IsNegligible DM DN f) (hh : ∀ y, h (DN y) = DP (h y)) : IsNegligible DM DP (h.comp f) :=
  ⟨fun x ↦ by simp [hf.1 x, hh], fun g hg ↦ by rw [← LinearMap.comp_assoc]; exact hf.2 (g.comp h) fun y ↦ by simp [hh y, hg]⟩
theorem isNegligible_comp_right [FiniteDimensional K M] [FiniteDimensional K N] {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P} {f : N →ₗ[K] P} {h : M →ₗ[K] N} (hf : IsNegligible DN DP f) (hh : ∀ x, h (DM x) = DN (h x)) : IsNegligible DM DP (f.comp h) :=
  ⟨fun x ↦ by simp [hh x, hf.1], fun g hg ↦ by rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]; exact hf.2 (h.comp g) fun y ↦ by simp [hg y, hh]⟩
theorem isNegligible_conj [FiniteDimensional K M] [FiniteDimensional K N] {DM : Module.End K M} {DN : Module.End K N} (e : M ≃ₗ[K] N) (he : ∀ x, e (DM x) = DN (e x)) {f : Module.End K M} (hf : IsNegligible DM DM f) : IsNegligible DN DN (e.conj f) :=
  isNegligible_comp_right (isNegligible_comp_left hf he) fun y ↦ e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
theorem isNegligible_tensor_right (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K Z]
    {DM : Module.End K M} {DN : Module.End K N} {DZ : Module.End K Z} (hDZ : DZ ^ p = 0) {f : M →ₗ[K] N} (hf : IsNegligible DM DN f) :
    IsNegligible (tensorDiff DM DZ) (tensorDiff DN DZ) (LinearMap.rTensor Z f) := by
  have hp : p.Prime := Fact.out; have h1Z := one_add_pow_prime_eq_one p hDZ
  have hinv_r : (1 + DZ) * (1 + DZ) ^ (p - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hp.one_le, h1Z]
  have hinv_l : (1 + DZ) ^ (p - 1) * (1 + DZ) = 1 := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le, h1Z]
  refine ⟨tensor_map_eq ((LinearMap.rTensor Z f).comp (tensorDiff DM DZ)) ((tensorDiff DN DZ).comp (LinearMap.rTensor Z f)) fun m _ ↦ by simp [tensorDiff, hf.1 m], fun g hg ↦ ?_⟩
  let bZ := Module.finBasis K Z; rw [trace_eq_trace_partialTrace bZ g f]; apply hf.2 (partialTrace bZ g); intro n
  have hg1 : g.comp (TensorProduct.map (1 + DN) (1 + DZ)) = (TensorProduct.map (1 + DM) (1 + DZ)).comp g := by
    ext y z; have hx := hg (y ⊗ₜ[K] z); simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub] at hx; exact sub_left_inj.mp hx
  have h1 : g.comp (LinearMap.rTensor Z (1 + DN)) = ((LinearMap.rTensor Z (1 + DM)).comp ((LinearMap.lTensor M (1 + DZ)).comp g)).comp (LinearMap.lTensor N ((1 + DZ) ^ (p - 1))) := by
    rw [← LinearMap.comp_assoc, show (LinearMap.rTensor Z (1 + DM)).comp (LinearMap.lTensor M (1 + DZ)) = TensorProduct.map (1 + DM) (1 + DZ) from TensorProduct.ext' fun _ _ ↦ by simp, ← hg1]
    exact TensorProduct.ext' fun _ z ↦ by simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]; rw [show (1 + DZ) (((1 + DZ) ^ (p - 1)) z) = z by rw [← Module.End.mul_apply, hinv_r]; rfl]
  have hcomm_y : (partialTrace bZ g).comp (1 + DN) = (1 + DM).comp (partialTrace bZ g) := by
    rw [show (partialTrace bZ g).comp (1 + DN) = partialTrace bZ (g.comp (LinearMap.rTensor Z (1 + DN))) from LinearMap.ext fun _ ↦ by simp [partialTrace], h1, LinearMap.comp_assoc, partialTrace_rTensor_left, LinearMap.comp_assoc, partialTrace_lTensor_comm]
    congr 2; exact TensorProduct.ext' fun _ z ↦ by simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul]; rw [show ((1 + DZ) ^ (p - 1)) ((1 + DZ) z) = z by rw [← Module.End.mul_apply, hinv_l]; rfl]
  have hyn := LinearMap.congr_fun hcomm_y n; simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.one_apply, map_add] at hyn; exact add_left_cancel hyn
theorem isNegligible_tensor_left (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K Z]
    {DM : Module.End K M} {DN : Module.End K N} {DZ : Module.End K Z} (hDZ : DZ ^ p = 0) {f : M →ₗ[K] N} (hf : IsNegligible DM DN f) :
    IsNegligible (tensorDiff DZ DM) (tensorDiff DZ DN) (LinearMap.lTensor Z f) := by
  rw [show LinearMap.lTensor Z f = ((TensorProduct.comm K Z N).symm.toLinearMap.comp (LinearMap.rTensor Z f)).comp (TensorProduct.comm K Z M).toLinearMap from TensorProduct.ext' fun _ _ ↦ by simp]
  exact isNegligible_comp_right (isNegligible_comp_left (isNegligible_tensor_right p hDZ hf) (tensor_map_eq ((TensorProduct.comm K Z N).symm.toLinearMap.comp _) (_.comp (TensorProduct.comm K Z N).symm.toLinearMap) fun _ _ ↦ by simp [tensorDiff]))
    (tensor_map_eq ((TensorProduct.comm K Z M).toLinearMap.comp _) (_.comp (TensorProduct.comm K Z M).toLinearMap) fun _ _ ↦ by simp [tensorDiff])
theorem isNegligible_iff_bottomLayerHom_zero (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) {f : M →ₗ[K] N} (hf : ∀ x, f (DM x) = DN (f x)) :
    IsNegligible DM DN f ↔ ∀ c, 1 ≤ c → c ≤ p - 1 → bottomLayerHom DM DN f hf c = 0 := by
  classical; obtain ⟨kM, a, eM, ha, heM⟩ := exists_piMap_shift_of_pow_eq_zero hDM; obtain ⟨kN, b, eN, hb, heN⟩ := exists_piMap_shift_of_pow_eq_zero hDN
  let DM' := LinearMap.piMap fun i ↦ shift K (a i); let DN' := LinearMap.piMap fun j ↦ shift K (b j)
  have heM_s : ∀ x, eM.symm (DM' x) = DM (eM.symm x) := fun x ↦ eM.injective (by rw [eM.apply_symm_apply, heM, eM.apply_symm_apply])
  have heN_s : ∀ y, eN.symm (DN' y) = DN (eN.symm y) := fun y ↦ eN.injective (by rw [eN.apply_symm_apply, heN, eN.apply_symm_apply])
  let f' : (∀ i, Fin (a i) → K) →ₗ[K] (∀ j, Fin (b j) → K) := (eN.toLinearMap.comp f).comp eM.symm.toLinearMap
  have hf' : ∀ x, f' (DM' x) = DN' (f' x) := fun x ↦ by simp [f', heM_s, hf, heN]
  suffices hmain : IsNegligible DM' DN' f' ↔ ∀ c, 1 ≤ c → c ≤ p - 1 → bottomLayerHom DM' DN' f' hf' c = 0 by
    have hbl_iff : ∀ c, bottomLayerHom DM DN f hf c = 0 ↔ bottomLayerHom DM' DN' f' hf' c = 0 := fun c ↦ by
      rw [show bottomLayerHom DM' DN' f' hf' c = ((blEquiv eN heN c).toLinearMap.comp (bottomLayerHom DM DN f hf c)).comp (blEquiv eM heM c).symm.toLinearMap from
        LinearMap.ext fun q ↦ by rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, blEquiv, LinearEquiv.ofLinearMap_apply, LinearEquiv.ofLinearMap_symm_apply, bottomLayerHom_mkQ]; rfl]
      exact ⟨fun h0 ↦ by rw [h0]; simp, fun h0 ↦ LinearMap.ext fun v ↦ (blEquiv eN heN c).injective (by simpa using LinearMap.congr_fun h0 (blEquiv eM heM c v))⟩
    exact (⟨fun h ↦ isNegligible_comp_right (isNegligible_comp_left h heN) heM_s, fun h ↦ (show f = (eN.symm.toLinearMap.comp f').comp eM.toLinearMap by ext x; simp [f']) ▸ isNegligible_comp_right (isNegligible_comp_left h heN_s) heM⟩ : IsNegligible DM DN f ↔ IsNegligible DM' DN' f').trans (hmain.trans (forall_congr' fun c ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ (hbl_iff c).symm))
  have hneg_blk : IsNegligible DM' DN' f' ↔ ∀ (j : Fin kN) (i : Fin kM) (_ : a i = b j), a i ≤ p - 1 → piBlockHom f' j i (Pi.single ⟨a i - 1, by have := (ha i).1; omega⟩ 1) ⟨b j - 1, by have := (hb j).1; omega⟩ = 0 := by
    refine ⟨fun hneg j i hab hale ↦ ?_, fun htop ↦ ⟨hf', fun g hg ↦ ?_⟩⟩
    · let eji := LinearEquiv.funCongrLeft K K (finCongr hab)
      have heji_sh : ∀ y, eji (shift K (b j) y) = shift K (a i) (eji y) := (by rintro m _ rfl _; rfl : ∀ {m n : ℕ} (h : m = n) (y : Fin n → K), LinearEquiv.funCongrLeft K K (finCongr h) (shift K n y) = shift K m (LinearEquiv.funCongrLeft K K (finCongr h) y)) hab
      let g : (∀ l, Fin (b l) → K) →ₗ[K] (∀ l, Fin (a l) → K) := (LinearMap.single K (fun l ↦ Fin (a l) → K) i).comp (eji.toLinearMap.comp (LinearMap.proj j))
      have htr := hneg.2 g fun y ↦ funext fun l ↦ by by_cases hl : l = i <;> [(subst hl; simp [g, DM', DN', heji_sh]); simp [g, DM', Pi.single_eq_of_ne hl]]
      have hblk_g : ∀ l r, piBlockHom g l r = if h : l = i ∧ r = j then h.1 ▸ h.2 ▸ eji.toLinearMap else 0 := fun l r ↦ by
        ext v t; rw [piBlockHom_apply]; by_cases h : l = i ∧ r = j
        · rcases h with ⟨rfl, rfl⟩; simp [g]
        · simp only [h, ↓reduceDIte, LinearMap.zero_apply, Pi.zero_apply, g, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
          by_cases hli : l = i <;> [(subst hli; simp [Pi.single_eq_of_ne (show j ≠ r from fun h' ↦ h ⟨rfl, h'.symm⟩)]); simp [Pi.single_eq_of_ne hli]]
      rw [trace_pi_comp, Finset.sum_eq_single i (fun l _ hli ↦ Finset.sum_eq_zero fun r _ ↦ by simp [hblk_g l r, hli]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single j (fun r _ hrj ↦ by simp [hblk_g i r, hrj]) (fun h ↦ absurd (Finset.mem_univ _) h)] at htr; simp only [hblk_g, and_self, ↓reduceDIte] at htr
      rw [shift_block_trace_eq (ha i).1 _ (fun x ↦ by simp [piBlockHom_intertwine hf' j i, heji_sh])] at htr
      have ha_ne : (a i : K) ≠ 0 := fun h0 ↦ by have := Nat.le_of_dvd (ha i).1 ((CharP.cast_eq_zero_iff K p (a i)).mp h0); omega
      exact ((by rintro m _ _ _ rfl _; rfl : ∀ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m = n) (y : Fin n → K), LinearEquiv.funCongrLeft K K (finCongr h) y ⟨m - 1, by omega⟩ = y ⟨n - 1, by omega⟩) (ha i).1 (hb j).1 hab _).symm.trans ((mul_eq_zero.mp htr).resolve_left ha_ne)
    · rw [trace_pi_comp]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hab : a i = b j
      · by_cases hap : a i = p
        · rw [shift_block_trace_eq (ha i).1 _ (fun x ↦ by simp [piBlockHom_intertwine hf' j i, piBlockHom_intertwine hg i j]), hap, CharP.cast_eq_zero K p, zero_mul]
        · exact shift_block_trace_zero_of_top_zero (ha i).1 (hb j).1 (piBlockHom_intertwine hf' j i) (piBlockHom_intertwine hg i j) (htop j i hab (by have := (ha i).2; omega))
      · exact shift_block_trace_zero_of_ne (ha i).1 (hb j).1 hab (piBlockHom_intertwine hf' j i) (piBlockHom_intertwine hg i j)
  rw [hneg_blk]; refine ⟨fun htop c hc1 hcp ↦ LinearMap.ext fun q ↦ (bottomLayer_pi_eq_zero_iff _ c _).mpr fun j ↦ ?_, fun hbl j i hab hale ↦ ?_⟩
  · rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
    rw [show bottomLayerHom DN' (shift K (b j)) (LinearMap.proj j) (fun _ ↦ rfl) c (bottomLayerHom DM' DN' f' hf' c (Submodule.Quotient.mk v)) =
        ∑ i : Fin kM, bottomLayerHom (shift K (a i)) (shift K (b j)) (piBlockHom f' j i) (piBlockHom_intertwine hf' j i) c (Submodule.Quotient.mk ⟨v.1 i, mapsTo_ker_inf_range_pow_hom (LinearMap.proj i) (fun _ ↦ rfl) (c - 1) ⟨v.1, v.2, rfl⟩⟩) from by
      simp only [bottomLayerHom_mkQ]
      have ht : ∀ i : Fin kM, (Submodule.Quotient.mk ⟨piBlockHom f' j i (v.1 i), mapsTo_ker_inf_range_pow_hom (piBlockHom f' j i) (piBlockHom_intertwine hf' j i) (c - 1) ⟨v.1 i, mapsTo_ker_inf_range_pow_hom (LinearMap.proj i) (fun _ ↦ rfl) (c - 1) ⟨v.1, v.2, rfl⟩, rfl⟩⟩ : BottomLayer (shift K (b j)) c) = (layerDen (shift K (b j)) c).mkQ ⟨piBlockHom f' j i (v.1 i), _⟩ := fun _ ↦ rfl
      rw [Finset.sum_congr rfl fun i _ ↦ ht i, ← map_sum, Submodule.mkQ_apply]; congr 1; apply Subtype.ext; simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.proj_apply]; exact piBlockHom_sum f' v.1 j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; by_cases hca : c = a i
    · by_cases hcb : c = b j
      · rw [hca, (shift_block_bottomLayerHom_zero_iff (ha i).1 (hca.symm.trans hcb) _ _).mpr (htop j i (hca.symm.trans hcb) (by omega)), LinearMap.zero_apply]
      · haveI := subsingleton_bottomLayer_of_blockCount_zero (K := K) (D := shift K (b j)) (c := c) (fun _ ↦ by rw [show 1 + shift K (b j) = jordanBlock K (b j) from rfl, blockCount_jordanBlock K (hb j).1 c, if_neg hcb]); exact Subsingleton.elim _ _
    · haveI := subsingleton_bottomLayer_of_blockCount_zero (K := K) (D := shift K (a i)) (c := c) (fun _ ↦ by rw [show 1 + shift K (a i) = jordanBlock K (a i) from rfl, blockCount_jordanBlock K (ha i).1 c, if_neg hca]); rw [Subsingleton.elim (Submodule.Quotient.mk _) 0, map_zero]
  · rw [← shift_block_bottomLayerHom_zero_iff (ha i).1 hab (piBlockHom f' j i) (piBlockHom_intertwine hf' j i)]
    have hsi : ∀ x, LinearMap.single K (fun l ↦ Fin (a l) → K) i (shift K (a i) x) = DM' (LinearMap.single K (fun l ↦ Fin (a l) → K) i x) := fun x ↦ funext fun l ↦ by by_cases hl : l = i <;> [(subst hl; simp [DM']); simp [DM', Pi.single_eq_of_ne hl]]
    have hcomp := bottomLayerHom_comp (LinearMap.proj j) (fun _ ↦ rfl) (f'.comp (LinearMap.single K (fun l ↦ Fin (a l) → K) i)) (fun x ↦ by simp [hsi, hf']) (a i)
    rw [← bottomLayerHom_comp f' hf' (LinearMap.single K (fun l ↦ Fin (a l) → K) i) hsi (a i), hbl (a i) (ha i).1 hale, LinearMap.zero_comp, LinearMap.comp_zero] at hcomp
    have hpb : piBlockHom f' j i = (LinearMap.proj j).comp (f'.comp (LinearMap.single K (fun l ↦ Fin (a l) → K) i)) := LinearMap.ext fun x ↦ piBlockHom_apply f' j i x
    rw [show bottomLayerHom (shift K (a i)) (shift K (b j)) (piBlockHom f' j i) (piBlockHom_intertwine hf' j i) (a i) = bottomLayerHom (shift K (a i)) (shift K (b j)) ((LinearMap.proj j).comp (f'.comp (LinearMap.single K (fun l ↦ Fin (a l) → K) i))) _ (a i) from (fun {g₁ g₂} (h : g₁ = g₂) h₁ h₂ ↦ by subst h; rfl) hpb _ _]; exact hcomp.symm

/-! ### 2. Canonical `P`-Splitting and `Ver_p` Monoidality -/

@[expose] abbrev PSplitSpace (p : ℕ) {M : Type*} [AddCommGroup M] [Module K M] (D : Module.End K M) : Type _ :=
  ∀ c : Fin p, BottomLayer D (c.1 + 1) ⊗[K] (Fin (c.1 + 1) → K)
def pSplitDiff (p : ℕ) (D : Module.End K M) : Module.End K (PSplitSpace p D) :=
  LinearMap.piMap fun c : Fin p ↦ LinearMap.lTensor (BottomLayer D (c.1 + 1)) (shift K (c.1 + 1))
def pSplitOp (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) : Module.End K (PSplitSpace p D) :=
  LinearMap.piMap fun c : Fin p ↦ LinearMap.rTensor (Fin (c.1 + 1) → K) (bottomLayerMap D x hDx (c.1 + 1))
theorem pSplitDiff_pow_prime (p : ℕ) (D : Module.End K M) : pSplitDiff p D ^ p = 0 :=
  LinearMap.ext fun v ↦ funext fun c ↦ by rw [pSplitDiff, piMap_pow_apply, lTensor_pow, shift_pow_eq_zero_of_le K (by have := c.2; omega), LinearMap.lTensor_zero]; rfl
theorem commute_pSplitDiff_pSplitOp (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) : Commute (pSplitDiff p D) (pSplitOp p D x hDx) :=
  LinearMap.ext fun v ↦ funext fun c ↦ tensor_map_eq ((LinearMap.lTensor _ _).comp (LinearMap.rTensor _ _)) ((LinearMap.rTensor _ _).comp (LinearMap.lTensor _ _)) (fun _ _ ↦ by simp) (v c)
theorem exists_pSplit_equiv (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] {D : Module.End K M} (hD : D ^ p = 0) :
    ∃ (φ : M ≃ₗ[K] PSplitSpace p D) (hφ : ∀ v, φ (D v) = pSplitDiff p D (φ v)),
      ∀ (x : Module.End K M) (hDx : Commute D x) (c : ℕ), 1 ≤ c → c ≤ p →
        bottomLayerHom (pSplitDiff p D) (pSplitDiff p D) (φ.conj x - pSplitOp p D x hDx)
          (fun w ↦ by
            have hφ_s : ∀ z, φ.symm (pSplitDiff p D z) = D (φ.symm z) := fun z ↦ φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
            simp [LinearEquiv.conj_apply, hφ_s, (LinearMap.congr_fun hDx.eq _).symm, hφ, (LinearMap.congr_fun (commute_pSplitDiff_pSplitOp p D x hDx).eq w).symm]) c = 0 := by
  classical; obtain ⟨k, a, eJ, ha, heJ⟩ := exists_piMap_shift_of_pow_eq_zero hD
  let I : Fin p → Type := fun c ↦ {i : Fin k // a i = c.1 + 1}
  let eRegroup : (∀ i : Fin k, Fin (a i) → K) ≃ₗ[K] (∀ c : Fin p, I c → (Fin (c.1 + 1) → K)) :=
    { toFun := fun v c j ↦ LinearEquiv.funCongrLeft K K (finCongr j.2.symm) (v j.1)
      invFun := fun w i ↦ let c : Fin p := ⟨a i - 1, by have := (ha i).1; have := (ha i).2; omega⟩
        LinearEquiv.funCongrLeft K K (finCongr (by dsimp [c]; have := (ha i).1; omega : a i = c.1 + 1)) (w c ⟨i, by dsimp [c]; have := (ha i).1; omega⟩)
      map_add' := fun _ _ ↦ by funext _ _; simp [map_add]
      map_smul' := fun _ _ ↦ by funext _ _; simp [map_smul]
      left_inv := fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [finCongr_apply]
      right_inv := fun w ↦ funext fun c ↦ funext fun ⟨i, hi⟩ ↦ funext fun r ↦
        (by intro c' heq h2; subst heq; exact congrArg (w c' ⟨i, hi⟩) (Fin.ext (by simp)) :
          ∀ {c' : Fin p} (_ : c' = c) (h2 : a i = c'.1 + 1), w c' ⟨i, h2⟩ (finCongr h2 (finCongr hi.symm r)) = w c ⟨i, hi⟩ r) (Fin.ext (by dsimp; omega)) _ }
  let eTensor := LinearEquiv.piCongrRight fun c : Fin p ↦ (TensorProduct.piScalarRight K K (Fin (c.1 + 1) → K) (I c)).symm.trans (TensorProduct.comm K _ _)
  let e0 := eJ.trans (eRegroup.trans eTensor)
  let D0 : Module.End K (∀ c : Fin p, (I c → K) ⊗[K] (Fin (c.1 + 1) → K)) := LinearMap.piMap fun c : Fin p ↦ LinearMap.lTensor (I c → K) (shift K (c.1 + 1))
  have heRegroup_D : ∀ v, eRegroup (LinearMap.piMap (fun i ↦ shift K (a i)) v) = LinearMap.piMap (fun c : Fin p ↦ LinearMap.piMap fun _ : I c ↦ shift K (c.1 + 1)) (eRegroup v) :=
    fun v ↦ funext fun c ↦ funext fun ⟨i, hi⟩ ↦ (by rintro m _ rfl _; rfl : ∀ {m n : ℕ} (h : m = n) (u : Fin n → K), LinearEquiv.funCongrLeft K K (finCongr h) (shift K n u) = shift K m (LinearEquiv.funCongrLeft K K (finCongr h) u)) hi.symm (v i)
  have heTensor_D : ∀ v, eTensor (LinearMap.piMap (fun c : Fin p ↦ LinearMap.piMap fun _ : I c ↦ shift K (c.1 + 1)) v) = D0 (eTensor v) := fun v ↦ funext fun c ↦ by
    let eR := (TensorProduct.comm K (I c → K) (Fin (c.1 + 1) → K)).trans (TensorProduct.piScalarRight K K (Fin (c.1 + 1) → K) (I c)); apply eR.injective
    have hc := tensor_map_eq (eR.toLinearMap.comp (LinearMap.lTensor (I c → K) (shift K (c.1 + 1)))) ((LinearMap.piMap fun _ : I c ↦ shift K (c.1 + 1)).comp eR.toLinearMap) (fun _ _ ↦ funext fun _ ↦ by simp [eR, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_smul]) (eTensor v c)
    change eR (eTensor _ c) = eR (LinearMap.lTensor _ _ (eTensor v c)); have hinv : ∀ u, eR (eTensor u c) = u c := fun u ↦ by simp [eR, eTensor]
    rw [show eR (LinearMap.lTensor _ _ (eTensor v c)) = LinearMap.piMap (fun _ : I c ↦ shift K (c.1 + 1)) (eR (eTensor v c)) from hc, hinv, hinv]; rfl
  have he0_D : ∀ v, e0 (D v) = D0 (e0 v) := fun v ↦ by simp only [e0, LinearEquiv.trans_apply, heJ, heRegroup_D, heTensor_D]
  let η : ∀ c : Fin p, (I c → K) ≃ₗ[K] BottomLayer D (c.1 + 1) := fun c ↦ ((blEquiv e0 he0_D (c.1 + 1)).trans (pSplitLayerProj (K := K) p (fun d ↦ I d → K) c)).symm
  let eAdj : (∀ c : Fin p, (I c → K) ⊗[K] (Fin (c.1 + 1) → K)) ≃ₗ[K] PSplitSpace p D := LinearEquiv.piCongrRight fun c ↦ TensorProduct.congr (η c) (LinearEquiv.refl K (Fin (c.1 + 1) → K))
  let φ := e0.trans eAdj
  have heAdj_eq : eAdj.toLinearMap = LinearMap.piMap (fun c : Fin p ↦ LinearMap.rTensor (Fin (c.1 + 1) → K) (η c).toLinearMap) := LinearMap.ext fun w ↦ funext fun c ↦ tensor_map_eq (TensorProduct.congr (η c) (LinearEquiv.refl K _)).toLinearMap (LinearMap.rTensor _ (η c).toLinearMap) (fun _ _ ↦ by simp) (w c)
  have heAdj_D : ∀ w, eAdj (D0 w) = pSplitDiff p D (eAdj w) := fun w ↦ funext fun c ↦ tensor_map_eq ((TensorProduct.congr (η c) (LinearEquiv.refl K _)).toLinearMap.comp (LinearMap.lTensor _ _)) ((LinearMap.lTensor _ _).comp (TensorProduct.congr (η c) (LinearEquiv.refl K _)).toLinearMap) (fun _ _ ↦ by simp) (w c)
  have hφ : ∀ v, φ (D v) = pSplitDiff p D (φ v) := fun v ↦ by simp only [φ, LinearEquiv.trans_apply, he0_D, heAdj_D]
  refine ⟨φ, hφ, fun x hDx c hc1 hcp ↦ ?_⟩; let cf : Fin p := ⟨c - 1, by omega⟩; rw [show c = cf.1 + 1 by dsimp [cf]; omega]
  have hconj_D : ∀ w, (φ.conj x) (pSplitDiff p D w) = pSplitDiff p D ((φ.conj x) w) := fun w ↦ (LinearMap.congr_fun (commute_conj hDx φ hφ).eq w).symm
  have hsplit_D : ∀ w, pSplitOp p D x hDx (pSplitDiff p D w) = pSplitDiff p D (pSplitOp p D x hDx w) := fun w ↦ (LinearMap.congr_fun (commute_pSplitDiff_pSplitOp p D x hDx).eq w).symm
  have hsub := bottomLayerHom_add (φ.conj x - pSplitOp p D x hDx) (pSplitOp p D x hDx) (fun w ↦ by simp [hconj_D w, hsplit_D w]) hsplit_D (cf.1 + 1)
  simp only [sub_add_cancel] at hsub; rw [eq_sub_of_add_eq hsub.symm, sub_eq_zero]
  let eCanon := pSplitLayerProj (K := K) p (fun d ↦ BottomLayer D (d.1 + 1)) cf
  have hcan_φ : ∀ v : BottomLayer D (cf.1 + 1), eCanon (blEquiv φ hφ (cf.1 + 1) v) = v := fun v ↦ by
    rw [show blEquiv φ hφ (cf.1 + 1) v = bottomLayerHom D0 (pSplitDiff p D) (LinearMap.piMap fun d : Fin p ↦ LinearMap.rTensor (Fin (d.1 + 1) → K) (η d).toLinearMap) (fun w ↦ by rw [← heAdj_eq]; exact heAdj_D w) (cf.1 + 1) (blEquiv e0 he0_D (cf.1 + 1) v) from by
      rcases Submodule.Quotient.mk_surjective _ v with ⟨u, rfl⟩; simp only [blEquiv, LinearEquiv.ofLinearMap_apply, bottomLayerHom_mkQ]; exact congrArg _ (Subtype.ext (LinearMap.congr_fun heAdj_eq (e0 u.1))), pSplitLayerProj_naturality]; simp [η]
  refine LinearMap.ext fun z ↦ eCanon.injective ?_; obtain ⟨u, rfl⟩ := (blEquiv φ hφ (cf.1 + 1)).surjective z
  rw [show bottomLayerHom (pSplitDiff p D) (pSplitDiff p D) (φ.conj x) hconj_D (cf.1 + 1) (blEquiv φ hφ (cf.1 + 1) u) = blEquiv φ hφ (cf.1 + 1) (bottomLayerMap D x hDx (cf.1 + 1) u) from by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨w, rfl⟩; simp only [blEquiv, LinearEquiv.ofLinearMap_apply, bottomLayerHom_mkQ, bottomLayerMap_mkQ]; exact congrArg _ (Subtype.ext (by simp [LinearEquiv.conj_apply])),
    hcan_φ, pSplitLayerProj_naturality (K := K) p (fun d ↦ BottomLayer D (d.1 + 1)) (fun d ↦ BottomLayer D (d.1 + 1)) (fun d ↦ bottomLayerMap D x hDx (d.1 + 1)) cf hsplit_D, hcan_φ]
theorem pSplit_jordanBlock_equiv (p : ℕ) [Fact p.Prime] [CharP K p] {i k r : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrs : r ≤ p ^ i) :
    let s := p ^ i; let m := k * s + r
    ∃ eAll : PSplitSpace p (jordanBlock K m ^ s - 1) ≃ₗ[K] (((Fin (s - r) → K) ⊗[K] (Fin k → K)) × ((Fin r → K) ⊗[K] (Fin (k + 1) → K))),
      (∀ v, eAll (pSplitDiff p (jordanBlock K m ^ s - 1) v) = LinearMap.prodMap (LinearMap.lTensor (Fin (s - r) → K) (shift K k)) (LinearMap.lTensor (Fin r → K) (shift K (k + 1))) (eAll v)) ∧
      (∀ v, eAll (pSplitOp p (jordanBlock K m ^ s - 1) (jordanBlock K m) (commute_pow_sub_one (jordanBlock K m) s) v) = LinearMap.prodMap (LinearMap.rTensor (Fin k → K) (jordanBlock K (s - r))) (LinearMap.rTensor (Fin (k + 1) → K) (jordanBlock K r)) (eAll v)) := by
  dsimp only; set s := p ^ i; set m := k * s + r; let target : Fin p → ℕ := fun c ↦ if c.1 + 1 = k + 1 then r else if c.1 + 1 = k then s - r else 0
  have hlayer_len : ∀ c : Fin p, min s (m - c.1 * s) - min s (m - (c.1 + 1) * s) = target c := fun c ↦ by simpa [m] using jordanBlock_layer_len s k r (c.1 + 1) hrs (Nat.succ_pos c.1)
  have hD_eq : jordanBlock K m ^ s - 1 = shift K m ^ s := (by simpa [jordanBlock_sub_one] using sub_one_pow_prime_pow p (jordanBlock K m) i).symm
  have hfun_sh : ∀ {a b : ℕ} (h : a = b) (v : Fin a → K), LinearEquiv.funCongrLeft K K (finCongr h.symm) (shift K a v) = shift K b (LinearEquiv.funCongrLeft K K (finCongr h.symm) v) := fun {a _} h v ↦ by subst h; rfl
  have hfun_jb : ∀ {a b : ℕ} (h : a = b) (v : Fin a → K), LinearEquiv.funCongrLeft K K (finCongr h.symm) (jordanBlock K a v) = jordanBlock K b (LinearEquiv.funCongrLeft K K (finCongr h.symm) v) := fun {a _} h v ↦ by subst h; rfl
  have hcomm_s : Commute (shift K m ^ s) (jordanBlock K m) := hD_eq ▸ commute_pow_sub_one (jordanBlock K m) s
  let eLayer : ∀ c : Fin p, BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1) ≃ₗ[K] (Fin (target c) → K) := fun c ↦
    ((bottomLayerEquiv _ _ (LinearEquiv.refl K _) (fun v ↦ by rw [hD_eq]; rfl) (c.1 + 1)).trans (bottomLayerJordanBlockEquiv (K := K) m s (c.1 + 1))).trans (LinearEquiv.funCongrLeft K K (finCongr (by simpa using (hlayer_len c).symm)))
  have heLayer : ∀ c w, eLayer c (bottomLayerMap (jordanBlock K m ^ s - 1) (jordanBlock K m) (commute_pow_sub_one _ s) (c.1 + 1) w) = jordanBlock K (target c) (eLayer c w) := fun c w ↦ by
    dsimp only [eLayer, LinearEquiv.trans_apply]; rw [bottomLayerEquiv_map (commute_pow_sub_one (jordanBlock K m) s) hcomm_s (LinearEquiv.refl K _) (fun v ↦ by rw [hD_eq]; rfl) (fun _ ↦ rfl), bottomLayerJordanBlockEquiv_map]; exact hfun_jb (by simpa using hlayer_len c) _
  let cK : Fin p := ⟨k - 1, by omega⟩; let cK1 : Fin p := ⟨k, by omega⟩
  have hcK : cK.1 + 1 = k := by dsimp [cK]; omega
  have hcK1 : cK1.1 + 1 = k + 1 := rfl
  have hcK_ne : cK ≠ cK1 := fun h ↦ by have := congrArg Fin.val h; dsimp [cK, cK1] at this; omega
  have htK : target cK = s - r := by simp [target, hcK, show k ≠ k + 1 by omega]
  have htK1 : target cK1 = r := by simp [target, hcK1]
  let eK := TensorProduct.congr ((eLayer cK).trans (LinearEquiv.funCongrLeft K K (finCongr htK.symm))) (LinearEquiv.funCongrLeft K K (finCongr hcK.symm))
  let eK1 := TensorProduct.congr ((eLayer cK1).trans (LinearEquiv.funCongrLeft K K (finCongr htK1.symm))) (LinearEquiv.funCongrLeft K K (finCongr hcK1.symm))
  let eAll : PSplitSpace p (jordanBlock K m ^ s - 1) ≃ₗ[K] (((Fin (s - r) → K) ⊗[K] (Fin k → K)) × ((Fin r → K) ⊗[K] (Fin (k + 1) → K))) :=
    { toFun := fun v ↦ (eK (v cK), eK1 (v cK1)), invFun := fun xy c ↦ if h1 : c = cK then h1 ▸ eK.symm xy.1 else if h2 : c = cK1 then h2 ▸ eK1.symm xy.2 else 0
      map_add' := fun _ _ ↦ by ext <;> simp [map_add]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul]
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp [hcK_ne.symm]
      left_inv := fun v ↦ funext fun c ↦ by
        by_cases h1 : c = cK; · subst h1; simp
        · by_cases h2 : c = cK1; · subst h2; simp [h1]
          · simp only [h1, h2, ↓reduceDIte]
            have h0 : target c = 0 := by simp [target, show c.1 + 1 ≠ k from fun h ↦ h1 (Fin.ext (by dsimp [cK]; omega)), show c.1 + 1 ≠ k + 1 from fun h ↦ h2 (Fin.ext (by dsimp [cK1]; omega))]
            haveI : Subsingleton (BottomLayer (jordanBlock K m ^ s - 1) (c.1 + 1)) := Module.finrank_zero_iff.mp (by rw [(eLayer c).finrank_eq, finrank_fin_fun, h0]); exact Subsingleton.elim _ _ }
  refine ⟨eAll, fun v ↦ Prod.ext (tensor_map_eq (eK.toLinearMap.comp (LinearMap.lTensor _ _)) ((LinearMap.lTensor _ _).comp eK.toLinearMap) (fun _ _ ↦ by simp [eK, hfun_sh hcK]) (v cK)) (tensor_map_eq (eK1.toLinearMap.comp (LinearMap.lTensor _ _)) ((LinearMap.lTensor _ _).comp eK1.toLinearMap) (fun _ _ ↦ by simp [eK1, hfun_sh hcK1]) (v cK1)),
    fun v ↦ Prod.ext (tensor_map_eq (eK.toLinearMap.comp (LinearMap.rTensor _ _)) ((LinearMap.rTensor _ _).comp eK.toLinearMap) (fun u _ ↦ by simp [eK, heLayer cK u, hfun_jb htK]) (v cK)) (tensor_map_eq (eK1.toLinearMap.comp (LinearMap.rTensor _ _)) ((LinearMap.rTensor _ _).comp eK1.toLinearMap) (fun u _ ↦ by simp [eK1, heLayer cK1 u, hfun_jb htK1]) (v cK1))⟩
theorem blockCount_bottomLayerMap_tensor (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) (hM : Commute DM xM) (hN : Commute DN xN) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p - 1) (d : ℕ) :
    blockCount (bottomLayerMap (tensorDiff DM DN) (TensorProduct.map xM xN) (commute_tensorDiff_tensorMap hM hN) c) d =
      ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1), blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K b)) c *
        blockCount (TensorProduct.map (bottomLayerMap DM xM hM a) (bottomLayerMap DN xN hN b)) d := by
  have hp : p.Prime := Fact.out; obtain ⟨φM, hφM, hMsplit⟩ := exists_pSplit_equiv p hDM; obtain ⟨φN, hφN, hNsplit⟩ := exists_pSplit_equiv p hDN
  let DM0 := pSplitDiff p DM; let DN0 := pSplitDiff p DN; let xM' := φM.conj xM; let xN' := φN.conj xN; let xM0 := pSplitOp p DM xM hM; let xN0 := pSplitOp p DN xN hN
  have hDM0 := pSplitDiff_pow_prime p DM; have hDN0 := pSplitDiff_pow_prime p DN; have hM' := commute_conj hM φM hφM; have hN' := commute_conj hN φN hφN
  have hM0 := commute_pSplitDiff_pSplitOp p DM xM hM; have hN0 := commute_pSplitDiff_pSplitOp p DN xN hN
  rw [blockCount_bottomLayerMap_conj (commute_tensorDiff_tensorMap hM hN) (commute_tensorDiff_tensorMap hM' hN') (TensorProduct.congr φM φN)
    (tensor_map_eq ((TensorProduct.congr φM φN).toLinearMap.comp _) (_.comp (TensorProduct.congr φM φN).toLinearMap) fun _ _ ↦ by simp [tensorDiff, hφM, hφN])
    (tensor_map_eq ((TensorProduct.congr φM φN).toLinearMap.comp _) (_.comp (TensorProduct.congr φM φN).toLinearMap) fun _ _ ↦ by simp [xM', xN', LinearEquiv.conj_apply]) c d]
  have hdiff_neg : IsNegligible (tensorDiff DM0 DN0) (tensorDiff DM0 DN0) (TensorProduct.map xM' xN' - TensorProduct.map xM0 xN0) := by
    have hMneg := (isNegligible_iff_bottomLayerHom_zero p hDM0 hDM0 (fun w ↦ by simp [(LinearMap.congr_fun hM'.eq w).symm, (LinearMap.congr_fun hM0.eq w).symm])).mpr fun r hr1 hrp ↦ hMsplit xM hM r hr1 (by omega)
    have hNneg := (isNegligible_iff_bottomLayerHom_zero p hDN0 hDN0 (fun w ↦ by simp [(LinearMap.congr_fun hN'.eq w).symm, (LinearMap.congr_fun hN0.eq w).symm])).mpr fun r hr1 hrp ↦ hNsplit xN hN r hr1 (by omega)
    rw [show TensorProduct.map xM' xN' - TensorProduct.map xM0 xN0 = (LinearMap.rTensor _ (xM' - xM0)).comp (LinearMap.lTensor _ xN') + (LinearMap.rTensor _ xM0).comp (LinearMap.lTensor _ (xN' - xN0)) from
      TensorProduct.ext' fun _ _ ↦ by simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub]; abel]
    exact isNegligible_add
      (isNegligible_comp_right (isNegligible_tensor_right p hDN0 hMneg) fun z ↦ by rw [show LinearMap.lTensor (PSplitSpace p DM) xN' = TensorProduct.map 1 xN' from TensorProduct.ext' fun _ _ ↦ by simp]; exact (LinearMap.congr_fun (commute_tensorDiff_tensorMap (Commute.one_right DM0) hN').eq z).symm)
      (isNegligible_comp_left (isNegligible_tensor_left p hDM0 hNneg) fun z ↦ by rw [show LinearMap.rTensor (PSplitSpace p DN) xM0 = TensorProduct.map xM0 1 from TensorProduct.ext' fun _ _ ↦ by simp]; exact (LinearMap.congr_fun (commute_tensorDiff_tensorMap hM0 (Commute.one_right DN0)).eq z).symm)
  have hbl_eq : bottomLayerMap (tensorDiff DM0 DN0) (TensorProduct.map xM' xN') (commute_tensorDiff_tensorMap hM' hN') c =
      bottomLayerMap (tensorDiff DM0 DN0) (TensorProduct.map xM0 xN0) (commute_tensorDiff_tensorMap hM0 hN0) c := by
    have hadd := bottomLayerHom_add (TensorProduct.map xM' xN' - TensorProduct.map xM0 xN0) (TensorProduct.map xM0 xN0) hdiff_neg.1 (fun w ↦ (LinearMap.congr_fun (commute_tensorDiff_tensorMap hM0 hN0).eq w).symm) c
    rw [(isNegligible_iff_bottomLayerHom_zero p (tensorDiff_pow_prime p hDM0 hDN0) (tensorDiff_pow_prime p hDM0 hDN0) hdiff_neg.1).mp hdiff_neg c hc1 hcp, zero_add] at hadd; simpa only [sub_add_cancel] using hadd
  rw [hbl_eq]
  let P_a (a : Fin p) := BottomLayer DM (a.1 + 1) ⊗[K] (Fin (a.1 + 1) → K); let Q_b (b : Fin p) := BottomLayer DN (b.1 + 1) ⊗[K] (Fin (b.1 + 1) → K)
  let e1 := TensorProduct.piRight K K (PSplitSpace p DM) Q_b
  have he1 : ∀ u v b, e1 (u ⊗ₜ[K] v) b = u ⊗ₜ[K] v b := fun _ _ _ ↦ by simp [e1, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  have hcomm1 : ∀ b : Fin p, Commute (tensorDiff DM0 (LinearMap.lTensor (BottomLayer DN (b.1 + 1)) (shift K (b.1 + 1)))) (TensorProduct.map xM0 (LinearMap.rTensor (Fin (b.1 + 1) → K) (bottomLayerMap DN xN hN (b.1 + 1)))) := fun _ ↦ commute_tensorDiff_tensorMap hM0 (TensorProduct.ext' fun _ _ ↦ by simp)
  rw [blockCount_bottomLayerMap_conj (commute_tensorDiff_tensorMap hM0 hN0) (commute_piMap hcomm1) e1
      (tensor_map_eq (e1.toLinearMap.comp _) (_.comp e1.toLinearMap) fun _ _ ↦ funext fun _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, Pi.sub_apply, TensorProduct.map_tmul, LinearMap.add_apply, he1, Pi.add_apply, DN0, pSplitDiff, LinearMap.piMap_apply]; rfl)
      (tensor_map_eq (e1.toLinearMap.comp _) (_.comp e1.toLinearMap) fun _ _ ↦ funext fun _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, he1, xN0, pSplitOp, LinearMap.piMap_apply]; rfl) c d,
    blockCount_bottomLayerMap_piMap hcomm1 c d]
  have hblk_b : ∀ b : Fin p, blockCount (bottomLayerMap _ _ (hcomm1 b) c) d = ∑ a : Fin p,
      blockCount (TensorProduct.map (jordanBlock K (a.1 + 1)) (jordanBlock K (b.1 + 1))) c * blockCount (TensorProduct.map (bottomLayerMap DM xM hM (a.1 + 1)) (bottomLayerMap DN xN hN (b.1 + 1))) d := fun b ↦ by
    let e2 := (TensorProduct.comm K (PSplitSpace p DM) (Q_b b)).trans ((TensorProduct.piRight K K (Q_b b) P_a).trans (LinearEquiv.piCongrRight fun a ↦ TensorProduct.comm K (Q_b b) (P_a a)))
    have he2 : ∀ u v a, e2 (u ⊗ₜ[K] v) a = u a ⊗ₜ[K] v := fun _ _ _ ↦ by simp [e2, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    have hcomm2 : ∀ a : Fin p, Commute (tensorDiff (LinearMap.lTensor (BottomLayer DM (a.1 + 1)) (shift K (a.1 + 1))) (LinearMap.lTensor (BottomLayer DN (b.1 + 1)) (shift K (b.1 + 1))))
        (TensorProduct.map (LinearMap.rTensor (Fin (a.1 + 1) → K) (bottomLayerMap DM xM hM (a.1 + 1))) (LinearMap.rTensor (Fin (b.1 + 1) → K) (bottomLayerMap DN xN hN (b.1 + 1)))) := fun _ ↦ commute_tensorDiff_tensorMap (TensorProduct.ext' fun _ _ ↦ by simp) (TensorProduct.ext' fun _ _ ↦ by simp)
    rw [blockCount_bottomLayerMap_conj (hcomm1 b) (commute_piMap hcomm2) e2
        (tensor_map_eq (e2.toLinearMap.comp _) (_.comp e2.toLinearMap) fun _ _ ↦ funext fun _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorDiff, LinearMap.sub_apply, Module.End.one_apply, map_sub, Pi.sub_apply, TensorProduct.map_tmul, LinearMap.add_apply, he2, Pi.add_apply, DM0, pSplitDiff, LinearMap.piMap_apply]; rfl)
        (tensor_map_eq (e2.toLinearMap.comp _) (_.comp e2.toLinearMap) fun _ _ ↦ funext fun _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, he2, xM0, pSplitOp, LinearMap.piMap_apply]; rfl) c d,
      blockCount_bottomLayerMap_piMap hcomm2 c d]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; let eC := TensorProduct.tensorTensorTensorComm K (BottomLayer DM (a.1 + 1)) (Fin (a.1 + 1) → K) (BottomLayer DN (b.1 + 1)) (Fin (b.1 + 1) → K)
    rw [blockCount_bottomLayerMap_conj (hcomm2 a) (TensorProduct.ext' fun _ _ ↦ by simp) eC
        (tensor4_eq (eC.toLinearMap.comp _) ((LinearMap.lTensor _ _).comp eC.toLinearMap) fun _ _ _ _ ↦ by simp [eC, tensorDiff, TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub])
        (tensor4_eq (eC.toLinearMap.comp _) ((LinearMap.rTensor _ _).comp eC.toLinearMap) fun _ _ _ _ ↦ by simp [eC, TensorProduct.tensorTensorTensorComm_tmul]) c d,
      blockCount_bottomLayerMap_lTensor_rTensor _ ⟨p, by simpa using tensorDiff_pow_prime p (shift_pow_eq_zero_of_le K (by omega : a.1 + 1 ≤ p)) (shift_pow_eq_zero_of_le K (by omega : b.1 + 1 ≤ p))⟩ hc1 d, one_add_tensorDiff]; rfl
  simp_rw [hblk_b]; rw [Finset.sum_comm]
  have hsum_fin : ∀ (g : ℕ → ℕ), (∑ a : Fin p, g (a.1 + 1)) = (∑ a ∈ Finset.Icc 1 (p - 1), g a) + g p := fun g ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1)) p, show p = (p - 1) + 1 by omega, Finset.sum_range_succ, Nat.sub_add_cancel hp.one_le]
    congr 1; exact Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩) (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)
  have hzpR : ∀ a, blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K p)) c = 0 := fun a ↦ inIp_tensor_jordanBlock_prime p (isUnipotent_jordanBlock K a) c fun h ↦ by have := Nat.le_of_dvd hc1 h; omega
  rw [hsum_fin (fun a ↦ ∑ b : Fin p, blockCount (TensorProduct.map (jordanBlock K a) (jordanBlock K (b.1 + 1))) c * blockCount (TensorProduct.map (bottomLayerMap DM xM hM a) (bottomLayerMap DN xN hN (b.1 + 1))) d),
    Finset.sum_eq_zero fun b _ ↦ by rw [blockCount_tensor_comm, hzpR, zero_mul], add_zero]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hsum_fin, hzpR a, zero_mul, add_zero]

/-! ### 3. Unconditional Property `(A)` and `sdim` Multiplicativity -/

theorem hasParity_tensor_unconditional (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2) [FiniteDimensional K M] [FiniteDimensional K N]
    {u : Module.End K M} {v : Module.End K N} (hu : IsUnipotent u) (hv : IsUnipotent v) {ε₁ ε₂ : ZMod 2} (hpu : HasParity p u ε₁) (hpv : HasParity p v ε₂) :
    HasParity p (TensorProduct.map u v) (ε₁ + ε₂ + 1) := by
  have hp : p.Prime := Fact.out; obtain ⟨k₁, hk₁⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p).mp hu; obtain ⟨k₂, hk₂⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p).mp hv
  have hmain : ∀ (n : ℕ) {A B : Type _} [AddCommGroup A] [Module K A] [FiniteDimensional K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B]
      {f : Module.End K A} {g : Module.End K B}, (f - 1) ^ (p ^ n) = 0 → (g - 1) ^ (p ^ n) = 0 → ∀ {δ₁ δ₂ : ZMod 2}, HasParity p f δ₁ → HasParity p g δ₂ → HasParity p (TensorProduct.map f g) (δ₁ + δ₂ + 1) := by
    intro n; induction n with
    | zero =>
      intro A B _ _ _ _ _ _ f g hf hg δ₁ δ₂ hpf hpg c _ hne; rw [pow_zero, pow_one] at hf hg
      rw [sub_eq_zero.mp hf, sub_eq_zero.mp hg, show TensorProduct.map (1 : Module.End K A) (1 : Module.End K B) = 1 from TensorProduct.ext' fun _ _ ↦ by simp, blockCount_one] at hne
      have hc1 : c = 1 := by by_contra h; exact hne (by simp [h])
      have hpos : 0 < finrank K A * finrank K B := by simp only [hc1, ↓reduceIte, Module.finrank_tensorProduct] at hne; omega
      rw [hc1, ← hpf 1 hp.not_dvd_one (by rw [sub_eq_zero.mp hf, blockCount_one]; simp; nlinarith), ← hpg 1 hp.not_dvd_one (by rw [sub_eq_zero.mp hg, blockCount_one]; simp; nlinarith), Nat.cast_one]; decide
    | succ n ih =>
      intro A B _ _ _ _ _ _ f g hf hg δ₁ δ₂ hpf hpg; rcases Nat.eq_zero_or_pos n with rfl | hn1
      · rw [pow_one] at hf hg; obtain ⟨kA, a, eA, ha, heA, ha_c⟩ := exists_piMap_jordanBlock_of_pow_eq_zero hf; obtain ⟨kB, b, eB, hb, heB, hb_c⟩ := exists_piMap_jordanBlock_of_pow_eq_zero hg
        intro c hc_ndvd hne; rw [blockCount_tensor_conj eA heA eB heB c, blockCount_tensor_piMap_left] at hne; simp_rw [blockCount_tensor_piMap_right] at hne
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne; obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        rw [hasParity_tensor_jordanBlock_cp (K := K) p (ha i).1 (ha i).2 (hb j).1 (hb j).2 c hc_ndvd hj, Nat.cast_sub (by have := (ha i).1; omega), Nat.cast_add, Nat.cast_one,
          hpf (a i) (fun h ↦ hj (by rw [show a i = p by have := Nat.le_of_dvd (ha i).1 h; have := (ha i).2; omega, blockCount_tensor_comm]; exact inIp_tensor_jordanBlock_prime p (isUnipotent_jordanBlock K (b j)) c hc_ndvd)) (by rw [ha_c (a i) (ha i).1]; exact (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).ne'),
          hpg (b j) (fun h ↦ hj (by rw [show b j = p by have := Nat.le_of_dvd (hb j).1 h; have := (hb j).2; omega]; exact inIp_tensor_jordanBlock_prime p (isUnipotent_jordanBlock K (a i)) c hc_ndvd)) (by rw [hb_c (b j) (hb j).1]; exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).ne')]; revert δ₁ δ₂; decide
      · rw [layer_parity_criterion p hp_odd hn1 (by rw [← pow_succ']; exact tensorMap_sub_one_pow_prime_pow p (n + 1) hf hg)]; intro c hc1 hcp d hd_ndvd hne
        rw [bottomLayerMap_congr_diff (tensorMap_pow_sub_one_eq_tensorDiff (p ^ n) f g) _ (commute_tensorDiff_tensorMap (commute_pow_sub_one f _) (commute_pow_sub_one g _)) c d,
          blockCount_bottomLayerMap_tensor p (pow_prime_pow_sub_one_pow_prime p hf) (pow_prime_pow_sub_one_pow_prime p hg) (commute_pow_sub_one f _) (commute_pow_sub_one g _) hc1 hcp d] at hne
        obtain ⟨a, ha, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne; obtain ⟨b, hb, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_ne
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
        have hpc := hasParity_tensor_jordanBlock_cp (K := K) p ha'.1 (by omega) hb'.1 (by omega) c (fun h ↦ by have := Nat.le_of_dvd hc1 h; omega) (left_ne_zero_of_mul hab_ne)
        have hpd := ih (bottomLayerMap_sub_one_pow_prime_pow p n a f) (bottomLayerMap_sub_one_pow_prime_pow p n b g) ((layer_parity_criterion p hp_odd hn1 (by rwa [← pow_succ']) δ₁).mp hpf a ha'.1 ha'.2) ((layer_parity_criterion p hp_odd hn1 (by rwa [← pow_succ']) δ₂).mp hpg b hb'.1 hb'.2) d hd_ndvd (right_ne_zero_of_mul hab_ne)
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hpc; rw [hpd, hpc]; revert δ₁ δ₂ (a : ZMod 2) (b : ZMod 2); decide
  exact hmain (max k₁ k₂) (sub_one_pow_prime_pow_of_le p u (le_max_left _ _) hk₁) (sub_one_pow_prime_pow_of_le p v (le_max_right _ _) hk₂) hpu hpv
theorem sdim_tensorMap (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2) [FiniteDimensional K M] [FiniteDimensional K N]
    {u : Module.End K M} {v : Module.End K N} (hu : IsUnipotent u) (hv : IsUnipotent v) : sdim p (TensorProduct.map u v) = sdim p u * sdim p v := by
  obtain ⟨k₁, hk₁⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p).mp hu; obtain ⟨k₂, hk₂⟩ := (isUnipotent_iff_exists_pow_prime_pow_eq_one p).mp hv
  have hmain : ∀ (n : ℕ) {A B : Type _} [AddCommGroup A] [Module K A] [FiniteDimensional K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B]
      {f : Module.End K A} {g : Module.End K B}, (f - 1) ^ (p ^ n) = 0 → (g - 1) ^ (p ^ n) = 0 → sdim p (TensorProduct.map f g) = sdim p f * sdim p g := by
    intro n; induction n with
    | zero =>
      intro A B _ _ _ _ _ _ f g hf hg; rw [pow_zero, pow_one] at hf hg
      rw [sub_eq_zero.mp hf, sub_eq_zero.mp hg, show TensorProduct.map (1 : Module.End K A) (1 : Module.End K B) = 1 from TensorProduct.ext' fun _ _ ↦ by simp, sdim_one, sdim_one, sdim_one, Module.finrank_tensorProduct, Nat.cast_mul]
    | succ n ih =>
      intro A B _ _ _ _ _ _ f g hf hg; rcases Nat.eq_zero_or_pos n with rfl | hn1
      · rw [pow_one] at hf hg; obtain ⟨kA, a, eA, ha, heA, _⟩ := exists_piMap_jordanBlock_of_pow_eq_zero hf; obtain ⟨kB, b, eB, hb, heB, _⟩ := exists_piMap_jordanBlock_of_pow_eq_zero hg
        have hsm : SameModIp p (TensorProduct.map f g) (LinearMap.piMap fun ij : Fin kA × Fin kB ↦ TensorProduct.map (jordanBlock K (a ij.1)) (jordanBlock K (b ij.2))) := fun c _ ↦ by
          rw [blockCount_tensor_conj eA heA eB heB c, blockCount_tensor_piMap_left, blockCount_piMap, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ blockCount_tensor_piMap_right _ _ c
        rw [sdim_eq_of_sameModIp p (isUnipotent_tensorMap ⟨p, hf⟩ ⟨p, hg⟩) (isUnipotent_piMap fun ij ↦ isUnipotent_tensorMap (isUnipotent_jordanBlock K (a ij.1)) (isUnipotent_jordanBlock K (b ij.2))) hsm,
          sdim_piMap p _ fun ij ↦ isUnipotent_tensorMap (isUnipotent_jordanBlock K (a ij.1)) (isUnipotent_jordanBlock K (b ij.2)), Fintype.sum_prod_type]
        simp_rw [fun i j ↦ sdim_tensor_jordanBlock_cp (K := K) p (ha i).1 (ha i).2 (hb j).1 (hb j).2]
        rw [← Finset.sum_mul_sum, ← sdim_piMap p _ fun i ↦ isUnipotent_jordanBlock K (a i), ← sdim_piMap p _ fun j ↦ isUnipotent_jordanBlock K (b j), ← sdim_conj p f _ eA heA, ← sdim_conj p g _ eB heB]
      · rw [sdim_eq_sum_bottomLayer p hp_odd hn1 (by rw [← pow_succ']; exact tensorMap_sub_one_pow_prime_pow p (n + 1) hf hg),
          sdim_eq_sum_bottomLayer p hp_odd hn1 (by rwa [← pow_succ']), sdim_eq_sum_bottomLayer p hp_odd hn1 (by rwa [← pow_succ'])]
        refine (sdimSP_conj p (commute_pow_sub_one (TensorProduct.map f g) (p ^ n)) (commute_tensorDiff_tensorMap (commute_pow_sub_one f (p ^ n)) (commute_pow_sub_one g (p ^ n))) (LinearEquiv.refl K _) (fun z ↦ by rw [tensorMap_pow_sub_one_eq_tensorDiff]; rfl) (fun _ ↦ rfl)).trans ?_
        exact sdimSP_tensor_of_formula p (commute_pow_sub_one f _) (commute_pow_sub_one g _) ⟨p ^ (n + 1), hf⟩ ⟨p ^ (n + 1), hg⟩
          (fun c hc1 hcp d ↦ blockCount_bottomLayerMap_tensor p (pow_prime_pow_sub_one_pow_prime p hf) (pow_prime_pow_sub_one_pow_prime p hg) (commute_pow_sub_one f _) (commute_pow_sub_one g _) hc1 hcp d)
          fun a _ b _ ↦ ih (bottomLayerMap_sub_one_pow_prime_pow p n a f) (bottomLayerMap_sub_one_pow_prime_pow p n b g)
  exact hmain (max k₁ k₂) (sub_one_pow_prime_pow_of_le p u (le_max_left _ _) hk₁) (sub_one_pow_prime_pow_of_le p v (le_max_right _ _) hk₂)

/-! ### 4. Green's Recurrence, Chain Ambiguity, and `H^0` Dictionary -/

theorem green_recurrence_mod_Ip (p : ℕ) [Fact p.Prime] [CharP K p] {i a b : ℕ} (hi : 1 ≤ i) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 2) (hb1 : 1 ≤ b) (hb2 : b < p ^ i) :
    SameModIp p (TensorProduct.map (jordanBlock K (p ^ i + 1)) (jordanBlock K (a * p ^ i + b)))
      (LinearMap.prodMap (TensorProduct.map (jordanBlock K (p ^ i - 1)) (jordanBlock K (a * p ^ i + b)))
        (LinearMap.prodMap (jordanBlock K ((a + 1) * p ^ i + b)) (jordanBlock K ((a - 1) * p ^ i + b)))) := by
  have hp : p.Prime := Fact.out; set q := p ^ i; have hq3 : 3 ≤ q := le_trans (by omega : 3 ≤ p) (by simpa using Nat.pow_le_pow_right hp.pos hi)
  have hb1_case : SameModIp p (TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K (a * q + 1)))
      (LinearMap.prodMap (jordanBlock K ((a + 1) * q - 1)) (LinearMap.prodMap (jordanBlock K ((a + 1) * q + 1)) (jordanBlock K ((a - 1) * q + 1)))) := by
    let u := TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K (a * q + 1))
    let v₁ := jordanBlock K ((a + 1) * q - 1); let v₂ := jordanBlock K ((a + 1) * q + 1); let v₃ := jordanBlock K ((a - 1) * q + 1); let v := LinearMap.prodMap v₁ (LinearMap.prodMap v₂ v₃)
    have hD_pow : ∀ n ≤ p * q, (jordanBlock K n ^ q - 1) ^ p = 0 := fun n hn ↦ by rw [← sub_one_pow_prime_pow p (jordanBlock K n) i, ← pow_mul, jordanBlock_sub_one]; exact shift_pow_eq_zero_of_le K (by nlinarith)
    have hq1_p := hD_pow (q + 1) (by nlinarith [hp.two_le]); have hm1_p := hD_pow (a * q + 1) (by have := Nat.mul_le_mul_right q (show a + 1 ≤ p by omega); nlinarith)
    have hu_pow : (u - 1) ^ (p * q) = 0 := by rw [mul_comm, pow_mul, sub_one_pow_prime_pow p u i, tensorMap_pow_sub_one_eq_tensorDiff]; exact tensorDiff_pow_prime p hq1_p hm1_p
    have hv_pow : (v - 1) ^ (p * q) = 0 := by
      have hsub : ∀ {A B : Type _} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] {f : Module.End K A} {g : Module.End K B}, (f - 1) ^ (p * q) = 0 → (g - 1) ^ (p * q) = 0 → (LinearMap.prodMap f g - 1) ^ (p * q) = 0 :=
        fun hf hg ↦ by rw [show LinearMap.prodMap _ _ - 1 = LinearMap.prodMap (_ - 1) (_ - 1) by ext ⟨_, _⟩ <;> rfl, prodMap_pow_eq, hf, hg]; ext ⟨_, _⟩ <;> rfl
      have haq : (a - 1) * q + q = a * q := by rw [← add_one_mul, Nat.sub_add_cancel ha1]
      exact hsub (jordanBlock_sub_one_pow_eq_zero K (by have := Nat.mul_le_mul_right q (show a + 1 ≤ p by omega); omega)) (hsub (jordanBlock_sub_one_pow_eq_zero K (by have := Nat.mul_le_mul_right q (show a + 2 ≤ p by omega); nlinarith)) (jordanBlock_sub_one_pow_eq_zero K (by have := Nat.mul_le_mul_right q (show a ≤ p by omega); omega)))
    apply sameModIp_of_bottomLayer_sameModIp p hi hu_pow hv_pow; intro c hc1 hcp d hd
    have hv_q : v ^ q - 1 = LinearMap.prodMap (v₁ ^ q - 1) (LinearMap.prodMap (v₂ ^ q - 1) (v₃ ^ q - 1)) := by ext ⟨_, _, _⟩ <;> simp [v, prodMap_pow_eq]
    rw [bottomLayerMap_congr_diff hv_q _ (hv_q ▸ commute_pow_sub_one v q) c d, blockCount_bottomLayerMap_prodMap (commute_pow_sub_one v₁ q) (commute_prodMap (commute_pow_sub_one v₂ q) (commute_pow_sub_one v₃ q)) c d,
      blockCount_bottomLayerMap_prodMap (commute_pow_sub_one v₂ q) (commute_pow_sub_one v₃ q) c d, add_assoc, blockCount_bottomLayerMap_jordanBlock p i _ c d (commute_pow_sub_one _ q),
      blockCount_bottomLayerMap_jordanBlock p i _ c d (commute_pow_sub_one _ q), blockCount_bottomLayerMap_jordanBlock p i _ c d (commute_pow_sub_one _ q),
      show (a + 1) * q - 1 = a * q + (q - 1) by rw [add_mul, one_mul]; omega, jordanBlock_layer_len q a (q - 1) c (by omega) hc1, jordanBlock_layer_len q (a + 1) 1 c (by omega) hc1, jordanBlock_layer_len q (a - 1) 1 c (by omega) hc1]
    have hbc0 : blockCount (jordanBlock K 0) d = 0 := blockCount_of_subsingleton _ d
    by_cases hcp_eq : c = p
    · subst hcp_eq; rw [green_recurrence_b1_top p hi ha1 ha2 d]
      simp only [show p ≠ a + 1 by omega, show p ≠ a by omega, show p ≠ a - 1 + 1 by omega, show p ≠ a - 1 by omega, show p = a + 1 + 1 ↔ a = p - 2 by omega, ↓reduceIte, hbc0, zero_add, add_zero]; by_cases h : a = p - 2 <;> simp [h, hbc0]
    · rw [bottomLayerMap_congr_diff (tensorMap_pow_sub_one_eq_tensorDiff q _ _) _ (commute_tensorDiff_tensorMap (commute_pow_sub_one _ q) (commute_pow_sub_one _ q)) c d,
        blockCount_bottomLayerMap_tensor p hq1_p hm1_p (commute_pow_sub_one _ q) (commute_pow_sub_one _ q) hc1 (by omega) d]
      have hblk_rs : ∀ r ∈ Finset.Icc 1 (p - 1), ∀ s ∈ Finset.Icc 1 (p - 1),
          blockCount (TensorProduct.map (bottomLayerMap (jordanBlock K (q + 1) ^ q - 1) (jordanBlock K (q + 1)) (commute_pow_sub_one _ q) r) (bottomLayerMap (jordanBlock K (a * q + 1) ^ q - 1) (jordanBlock K (a * q + 1)) (commute_pow_sub_one _ q) s)) d =
          blockCount (TensorProduct.map (jordanBlock K (if r = 1 then q - 1 else if r = 2 then 1 else 0)) (jordanBlock K (if s = a + 1 then 1 else if s = a then q - 1 else 0))) d := fun r hr s hs ↦
        blockCount_tensor_congr ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i r _⟩ (isUnipotent_jordanBlock K _) ⟨q, bottomLayerMap_sub_one_pow_prime_pow p i s _⟩ (isUnipotent_jordanBlock K _)
          (fun t ↦ by rw [blockCount_bottomLayerMap_jordanBlock p i (q + 1) r t (commute_pow_sub_one _ q), show q + 1 = 1 * q + 1 by ring, jordanBlock_layer_len q 1 1 r (by omega) (Finset.mem_Icc.mp hr).1]; congr 2; split_ifs <;> omega)
          (fun t ↦ by rw [blockCount_bottomLayerMap_jordanBlock p i (a * q + 1) s t (commute_pow_sub_one _ q), jordanBlock_layer_len q a 1 s (by omega) (Finset.mem_Icc.mp hs).1]) d
      have hpair : ∀ {x y : ℕ} (_ : x ∈ Finset.Icc 1 (p - 1)) (_ : y ∈ Finset.Icc 1 (p - 1)) (_ : x ≠ y) (g : ℕ → ℕ), (∀ z ∈ Finset.Icc 1 (p - 1), z ≠ x → z ≠ y → g z = 0) → ∑ z ∈ Finset.Icc 1 (p - 1), g z = g x + g y := fun hx hy hxy g hz ↦ by
        rw [← Finset.sum_subset (s₁ := {x, y}) (fun w hw ↦ by rcases Finset.mem_insert.mp hw with rfl | hw; exact hx; exact Finset.mem_singleton.mp hw ▸ hy) (fun w hw hnot ↦ hz w hw (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))), Finset.sum_pair hxy]
      have hm1 : 1 ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩; have hm2 : 2 ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hma : a ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨ha1, by omega⟩; have hma1 : a + 1 ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hpair hm1 hm2 (by decide) _ fun r hr h1 h2 ↦ Finset.sum_eq_zero fun s hs ↦ by rw [hblk_rs r hr s hs, if_neg h1, if_neg h2, blockCount_of_subsingleton _ d, mul_zero],
        hpair hma hma1 (by omega) _ fun s hs h1 h2 ↦ by rw [hblk_rs 1 hm1 s hs, if_neg h2, if_neg h1, blockCount_of_subsingleton _ d, mul_zero],
        hpair hma hma1 (by omega) _ fun s hs h1 h2 ↦ by rw [hblk_rs 2 hm2 s hs, if_neg h2, if_neg h1, blockCount_of_subsingleton _ d, mul_zero],
        hblk_rs 1 hm1 a hma, hblk_rs 1 hm1 (a + 1) hma1, hblk_rs 2 hm2 a hma, hblk_rs 2 hm2 (a + 1) hma1]
      simp only [show a ≠ a + 1 by omega, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [show blockCount (TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K (q - 1))) d = blockCount (jordanBlock K 1) d from by
        rw [blockCount_tensor_jordanBlock_sub_one p hi (by omega : 1 ≤ q - 1) (by omega), blockCount_jordanBlock K one_pos d, if_neg (fun h ↦ hd (h ▸ dvd_pow_self p (by omega))), add_zero]; simp [show q - 1 < q by omega, show q - (q - 1) = 1 by omega]]
      simp only [blockCount_tensor_jordanBlock_one_left, blockCount_tensor_jordanBlock_one_right]
      rw [blockCount_jordanBlock K ha1 c, blockCount_jordanBlock K (by omega : 0 < a + 1) c, blockCount_tensor_jordanBlock_two_le_prime p ha1 (by omega) c, blockCount_tensor_jordanBlock_two_le_prime p (by omega : 1 ≤ a + 1) (by omega) c]
      simp only [show a ≠ p by omega, show a + 1 ≠ p by omega, show 2 ≤ a + 1 by omega, Nat.add_sub_cancel, show q - (q - 1) = 1 by omega, true_and, ↓reduceIte]; split_ifs <;> simp_all <;> omega
  have h1 := sameModIp_tensor_left p (isUnipotent_tensorMap (isUnipotent_jordanBlock K (q + 1)) (isUnipotent_jordanBlock K (a * q + 1))) (isUnipotent_prodMap (isUnipotent_jordanBlock K ((a + 1) * q - 1)) (isUnipotent_prodMap (isUnipotent_jordanBlock K ((a + 1) * q + 1)) (isUnipotent_jordanBlock K ((a - 1) * q + 1)))) (isUnipotent_jordanBlock K b) hb1_case
  have hab_m := sameModIp_tensor_jordanBlock_mul_add_one (K := K) p hi ha1 hb1 hb2
  have hq_m : SameModIp p (TensorProduct.map (jordanBlock K (a * q + 1)) (jordanBlock K (q - 1))) (jordanBlock K ((a + 1) * q - 1)) := by simpa [show a * q + (q - 1) = (a + 1) * q - 1 by rw [add_mul, one_mul]; omega] using sameModIp_tensor_jordanBlock_mul_add_one (K := K) p hi ha1 (by omega : 1 ≤ q - 1) (by omega : q - 1 < q)
  intro c hc
  rw [show blockCount (TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K (a * q + b))) c = blockCount (TensorProduct.map (TensorProduct.map (jordanBlock K (q + 1)) (jordanBlock K (a * q + 1))) (jordanBlock K b)) c from by
      rw [← blockCount_tensor_assoc, blockCount_tensor_comm (jordanBlock K (q + 1)), blockCount_tensor_comm (jordanBlock K (q + 1))]
      exact (sameModIp_tensor_left p (isUnipotent_tensorMap (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _)) (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _) hab_m c hc).symm,
    h1 c hc, blockCount_tensor_prodMap_left, blockCount_tensor_prodMap_left, blockCount_prodMap, blockCount_prodMap,
    show blockCount (TensorProduct.map (jordanBlock K ((a + 1) * q - 1)) (jordanBlock K b)) c = blockCount (TensorProduct.map (jordanBlock K (q - 1)) (jordanBlock K (a * q + b))) c from by
      rw [← sameModIp_tensor_left p (isUnipotent_tensorMap (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _)) (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K b) hq_m c hc, ← blockCount_tensor_assoc, blockCount_tensor_comm (jordanBlock K (a * q + 1)), blockCount_tensor_assoc, blockCount_tensor_comm (jordanBlock K (q - 1)), blockCount_tensor_comm (jordanBlock K (q - 1))]
      exact sameModIp_tensor_left p (isUnipotent_tensorMap (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K _)) (isUnipotent_jordanBlock K _) (isUnipotent_jordanBlock K (q - 1)) hab_m c hc,
    sameModIp_tensor_jordanBlock_mul_add_one (K := K) p hi (by omega : 1 ≤ a + 1) hb1 hb2 c hc,
    show blockCount (TensorProduct.map (jordanBlock K ((a - 1) * q + 1)) (jordanBlock K b)) c = blockCount (jordanBlock K ((a - 1) * q + b)) c from by
      by_cases ha1' : a = 1 <;> [(subst ha1'; simp [blockCount_tensor_jordanBlock_one_left]); exact sameModIp_tensor_jordanBlock_mul_add_one (K := K) p hi (by omega) hb1 hb2 c hc]]
def chainSize (s b k : ℕ) : ℕ := k * s + if Even k then b else s - b
theorem bottomLayer_chain_ambiguity (p : ℕ) [Fact p.Prime] [CharP K p] {i b : ℕ} (hi : 1 ≤ i) (hb1 : 1 ≤ b) (hbs : b < p ^ i) (hb_ndvd : ¬ p ∣ b) :
    let s := p ^ i
    let uEven : Module.End K (∀ k : {k : Fin p // Even k.1}, Fin (chainSize s b k.1.1) → K) := LinearMap.piMap fun k ↦ jordanBlock K (chainSize s b k.1.1)
    let uOdd : Module.End K (∀ k : {k : Fin p // ¬ Even k.1}, Fin (chainSize s b k.1.1) → K) := LinearMap.piMap fun k ↦ jordanBlock K (chainSize s b k.1.1)
    (∀ c, 1 ≤ c → c ≤ p - 1 → ∀ d, blockCount (bottomLayerMap (uEven ^ s - 1) uEven (commute_pow_sub_one uEven s) c) d =
      blockCount (bottomLayerMap (uOdd ^ s - 1) uOdd (commute_pow_sub_one uOdd s) c) d) ∧ ¬ SameModIp p uEven uOdd := by
  have hp : p.Prime := Fact.out; dsimp only; set s := p ^ i
  let uEven : Module.End K (∀ k : {k : Fin p // Even k.1}, Fin (chainSize s b k.1.1) → K) := LinearMap.piMap fun k ↦ jordanBlock K (chainSize s b k.1.1)
  let uOdd : Module.End K (∀ k : {k : Fin p // ¬ Even k.1}, Fin (chainSize s b k.1.1) → K) := LinearMap.piMap fun k ↦ jordanBlock K (chainSize s b k.1.1)
  have hpi_pow : ∀ {α : Type} [Fintype α] (sz : α → ℕ), (LinearMap.piMap fun k : α ↦ jordanBlock K (sz k)) ^ s - 1 = LinearMap.piMap fun k : α ↦ jordanBlock K (sz k) ^ s - 1 := fun sz ↦ LinearMap.ext fun v ↦ funext fun k ↦ by simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, piMap_pow_apply]; rfl
  have hlen : ∀ (k c : ℕ), 1 ≤ c → min s (chainSize s b k - (c - 1) * s) - min s (chainSize s b k - c * s) = if c = k + 1 then (if Even k then b else s - b) else if c = k then (if Even k then s - b else b) else 0 := fun k c hc1 ↦ by dsimp only [chainSize]; rw [jordanBlock_layer_len s k _ c (by split_ifs <;> omega) hc1]; split_ifs <;> omega
  refine ⟨fun c hc1 hcp d ↦ ?_, fun hsame ↦ ?_⟩
  · rw [bottomLayerMap_congr_diff (hpi_pow _) _ (commute_piMap fun k ↦ commute_pow_sub_one (jordanBlock K (chainSize s b k.1.1)) s) c d,
      bottomLayerMap_congr_diff (hpi_pow _) _ (commute_piMap fun k ↦ commute_pow_sub_one (jordanBlock K (chainSize s b k.1.1)) s) c d, blockCount_bottomLayerMap_piMap, blockCount_bottomLayerMap_piMap]
    simp_rw [blockCount_bottomLayerMap_jordanBlock p i _ c d (commute_pow_sub_one _ s), hlen _ c hc1]
    have hbc0 : blockCount (jordanBlock K 0) d = 0 := blockCount_of_subsingleton _ d
    by_cases hce : Even c
    · have hco : ¬ Even (c - 1) := by rw [Nat.even_iff] at hce ⊢; omega
      rw [Finset.sum_eq_single (⟨⟨c, by omega⟩, hce⟩ : {k : Fin p // Even k.1}) (fun x _ hne ↦ by simp [show c ≠ x.1.1 from fun h ↦ hne (Subtype.ext (Fin.ext h.symm)), show c ≠ x.1.1 + 1 from fun h ↦ by have := x.2; rw [Nat.even_iff] at hce this; omega, hbc0]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (⟨⟨c - 1, by omega⟩, hco⟩ : {k : Fin p // ¬ Even k.1}) (fun x _ hne ↦ by simp [show c ≠ x.1.1 from fun h ↦ x.2 (h ▸ hce), show c ≠ x.1.1 + 1 from fun h ↦ hne (Subtype.ext (Fin.ext (by dsimp; omega))), hbc0]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hce, hco, Nat.sub_add_cancel hc1]
    · have hcev : Even (c - 1) := by rw [Nat.even_iff] at hce ⊢; omega
      rw [Finset.sum_eq_single (⟨⟨c - 1, by omega⟩, hcev⟩ : {k : Fin p // Even k.1}) (fun x _ hne ↦ by simp [show c ≠ x.1.1 from fun h ↦ hce (h ▸ x.2), show c ≠ x.1.1 + 1 from fun h ↦ hne (Subtype.ext (Fin.ext (by dsimp; omega))), hbc0]) (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (⟨⟨c, by omega⟩, hce⟩ : {k : Fin p // ¬ Even k.1}) (fun x _ hne ↦ by simp [show c ≠ x.1.1 from fun h ↦ hne (Subtype.ext (Fin.ext h.symm)), show c ≠ x.1.1 + 1 from fun h ↦ by have := x.2; rw [Nat.even_iff] at hce this; omega, hbc0]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hce, hcev, Nat.sub_add_cancel hc1]
  · have hEq := hsame b hb_ndvd; rw [blockCount_piMap, blockCount_piMap] at hEq
    have hLHS : 1 ≤ ∑ k : {k : Fin p // Even k.1}, blockCount (jordanBlock K (chainSize s b k.1.1)) b := by simpa [chainSize, blockCount_jordanBlock K hb1 b] using Finset.single_le_sum (f := fun k : {k : Fin p // Even k.1} ↦ blockCount (jordanBlock K (chainSize s b k.1.1)) b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨⟨0, hp.pos⟩, Even.zero⟩)
    have hRHS : ∑ k : {k : Fin p // ¬ Even k.1}, blockCount (jordanBlock K (chainSize s b k.1.1)) b = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have hk1 : 1 ≤ k.1.1 := Nat.pos_of_ne_zero fun h0 ↦ k.2 (by rw [h0]; exact Even.zero)
      have hgt : b < chainSize s b k.1.1 := by dsimp [chainSize]; have := Nat.le_mul_of_pos_left s hk1; split_ifs <;> omega
      rw [blockCount_jordanBlock K (by omega) b, if_neg (by omega)]
    omega
@[expose] abbrev H0Layer (p : ℕ) (D : Module.End K M) : Type _ :=
  ↥(LinearMap.ker D) ⧸ ((LinearMap.range (D ^ (p - 1))).comap (LinearMap.ker D).subtype)
def h0LayerMap (p : ℕ) (D x : Module.End K M) (hDx : Commute D x) : Module.End K (H0Layer p D) :=
  Submodule.mapQ ((LinearMap.range (D ^ (p - 1))).comap (LinearMap.ker D).subtype) ((LinearMap.range (D ^ (p - 1))).comap (LinearMap.ker D).subtype)
    (LinearMap.restrict x fun v hv ↦ by rw [LinearMap.mem_ker] at hv ⊢; rw [show D (x v) = x (D v) from LinearMap.congr_fun hDx.eq v, hv, map_zero])
    fun _ ⟨w, hw⟩ ↦ ⟨x w, by change (D ^ (p - 1)) (x w) = x _; rw [LinearMap.congr_fun (hDx.pow_left (p - 1)).eq w, hw]⟩
theorem blockCount_h0LayerMap_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] {i a b : ℕ} (hb : b < p ^ i) (hm_le : a * p ^ i + b ≤ p * p ^ i) (d : ℕ) :
    let s := p ^ i; let m := a * s + b
    blockCount (h0LayerMap p (jordanBlock K m ^ s - 1) (jordanBlock K m) (commute_pow_sub_one _ s)) d =
      if a = 0 then blockCount (jordanBlock K b) d else if a ≤ p - 2 then blockCount (jordanBlock K s) d else if a = p - 1 then blockCount (jordanBlock K (s - b)) d else 0 := by
  have hp : p.Prime := Fact.out; dsimp only; set s := p ^ i; set m := a * s + b; have hs_pos : 1 ≤ s := pow_pos hp.pos i
  let D := jordanBlock K m ^ s - 1
  have hD_eq : D = shift K m ^ s := (by simpa [jordanBlock_sub_one] using sub_one_pow_prime_pow p (jordanBlock K m) i).symm
  have hDpm1 : D ^ (p - 1) = shift K m ^ ((p - 1) * s) := by rw [hD_eq, ← pow_mul, mul_comm]
  have hps : (p - 1) * s + s = p * s := by rw [← add_one_mul, Nat.sub_add_cancel hp.one_le]
  let r0 := m - (p - 1) * s; let r1 := min s m; let L := r1 - r0; have hr0_le_r1 : r0 ≤ r1 := by dsimp [r0, r1]; omega
  let proj : ↥(LinearMap.ker D) →ₗ[K] (Fin L → K) := { toFun := fun v j ↦ v.1 ⟨r0 + j.1, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker proj = (LinearMap.range (D ^ (p - 1))).comap (LinearMap.ker D).subtype := by
    ext ⟨v, hv⟩; simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, hDpm1, mem_range_shift_pow_iff] at hv ⊢
    have hv_ker := (mem_ker_shift_pow_iff m s v).mp (by simpa [hD_eq] using hv)
    refine ⟨fun h0 j hj ↦ if hjs : s ≤ j.1 then hv_ker j hjs else by simpa [proj, show (⟨r0 + (j.1 - r0), by omega⟩ : Fin m) = j from Fin.ext (by dsimp; omega)] using congr_fun h0 ⟨j.1 - r0, by dsimp [L, r1, r0]; omega⟩, fun hr ↦ funext fun j ↦ hr ⟨r0 + j.1, by omega⟩ (by dsimp [r0]; omega)⟩
  have hsurj : Function.Surjective proj := fun w ↦
    ⟨⟨fun j ↦ if h : r0 ≤ j.1 ∧ j.1 < r1 then w ⟨j.1 - r0, by omega⟩ else 0, by rw [hD_eq, mem_ker_shift_pow_iff]; intro j hj; simp [show ¬ (r0 ≤ j.1 ∧ j.1 < r1) by dsimp [r1]; omega]⟩,
      funext fun j ↦ by simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, show r0 ≤ r0 + j.1 ∧ r0 + j.1 < r1 by omega, and_self, ↓reduceDIte]; exact congrArg w (Fin.ext (by dsimp; omega))⟩
  let e : H0Layer p D ≃ₗ[K] (Fin L → K) := (Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)
  have he_map : ∀ q, e (h0LayerMap p D (jordanBlock K m) (commute_pow_sub_one _ s) q) = jordanBlock K L (e q) := fun q ↦ by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨v, hv⟩, rfl⟩; funext j; have hv_ker := (mem_ker_shift_pow_iff m s v).mp (by simpa [hD_eq] using hv)
    change jordanBlock K m v ⟨r0 + j.1, by omega⟩ = jordanBlock K L (fun t : Fin L ↦ v ⟨r0 + t.1, by omega⟩) j
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_apply_val]; congr 1
    by_cases hjL : j.1 + 1 < L
    · simp only [hjL, show r0 + j.1 + 1 < m by omega, ↓reduceDIte]; exact congrArg v (Fin.ext (by dsimp; omega))
    · simp only [hjL, ↓reduceDIte]; split_ifs with hjm <;> [exact hv_ker ⟨r0 + j.1 + 1, hjm⟩ (by dsimp [r1, L] at hjL ⊢; omega); rfl]
  rw [blockCount_conj _ _ e he_map d]; have h1s : s ≤ (p - 1) * s := Nat.le_mul_of_pos_left s (by have := hp.two_le; omega)
  split_ifs with h0 h2 h3
  · rw [show L = b by dsimp [L, r1, r0, m]; rw [h0, zero_mul, zero_add]; omega]
  · have := Nat.mul_le_mul_right s (show a + 1 ≤ p - 1 by omega); have := Nat.le_mul_of_pos_left s (show 1 ≤ a by omega); rw [show L = s by dsimp [L, r1, r0, m]; nlinarith]
  · rw [show L = s - b by dsimp [L, r1, r0, m]; rw [h3]; omega]
  · have ha_eq : a = p := by have : a ≤ p := Nat.le_of_mul_le_mul_right (by omega : a * s ≤ p * s) hs_pos; omega
    rw [show L = 0 by dsimp [L, r1, r0, m]; rw [ha_eq] at hm_le ⊢; omega, blockCount_of_subsingleton (jordanBlock K 0) d]

/-! ### 5. `sdimSP` Multiplicativity, Outer Tensor, and `sdimSPPoly` Product Formula -/

theorem sdimSP_tensor [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) (hM : Commute DM xM) (hN : Commute DN xN) (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) :
    sdimSP p (tensorDiff DM DN) (TensorProduct.map xM xN) (commute_tensorDiff_tensorMap hM hN) = sdimSP p DM xM hM * sdimSP p DN xN hN :=
  sdimSP_tensor_of_formula p hM hN hxM hxN (fun c hc1 hcp d ↦ blockCount_bottomLayerMap_tensor p hDM hDN hM hN hc1 hcp d)
    fun a _ b _ ↦ sdim_tensorMap p (by rcases hp_odd with ⟨t, ht⟩; omega) (isUnipotent_bottomLayerMap hM hxM a) (isUnipotent_bottomLayerMap hN hxN b)
theorem sdimSP_outerTensor [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {x : Module.End K M} (hx : IsUnipotent x) {D : Module.End K N} (hD : D ^ p = 0) :
    sdimSP p (LinearMap.lTensor M D) (LinearMap.rTensor N x) (by rw [Commute, SemiconjBy]; exact TensorProduct.ext' fun _ _ ↦ by simp) = sdim p x * sdim p (1 + D) := by
  have hp : p.Prime := Fact.out
  have htd : tensorDiff (0 : Module.End K M) D = LinearMap.lTensor M D := TensorProduct.ext' fun _ _ ↦ by simp [tensorDiff, TensorProduct.tmul_add]
  rw [← sdimSP_conj p (commute_tensorDiff_tensorMap (Commute.zero_left x) (Commute.one_right D)) (by rw [Commute, SemiconjBy]; exact TensorProduct.ext' fun _ _ ↦ by simp) (LinearEquiv.refl K _) (fun v ↦ by rw [htd]; rfl) (fun _ ↦ rfl),
    sdimSP_tensor p hp_odd (zero_pow hp.ne_zero) hD (Commute.zero_left x) (Commute.one_right D) hx isUnipotent_one]
  have hA : sdimSP p (0 : Module.End K M) x (Commute.zero_left x) = sdim p x := by
    rw [sdimSP, Finset.sum_eq_single 1
      (fun c hc hc1 ↦ by haveI := subsingleton_bottomLayer_of_blockCount_zero (K := K) (D := (0 : Module.End K M)) (c := c) (fun _ ↦ by rw [add_zero, blockCount_one, if_neg hc1]); rw [sdim, Module.finrank_zero_of_subsingleton]; simp)
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by have := hp.two_le; omega⟩) h)]
    simp only [show (-1 : ZMod p) ^ (1 + 1) * (1 : ZMod p) = 1 by simp [pow_succ], one_mul]; exact sdim_conj p _ _ bottomLayerZeroOneEquiv (bottomLayerZeroOneEquiv_map x (Commute.zero_left x))
  have hB : sdimSP p D (1 : Module.End K N) (Commute.one_right D) = sdim p (1 + D) := by
    rw [sdimSP, Finset.sum_congr rfl fun c hc ↦ by
      have hid : bottomLayerMap D (1 : Module.End K N) (Commute.one_right D) c = 1 := LinearMap.ext fun z ↦ by rcases Submodule.Quotient.mk_surjective _ z with ⟨_, rfl⟩; exact bottomLayerMap_mkQ D 1 (Commute.one_right D) c _
      have hbl := finrank_bottomLayer_eq_blockCount (K := K) (u := 1 + D) (Finset.mem_Icc.mp hc).1; rw [add_sub_cancel_left] at hbl; rw [hid, sdim_one, hbl]; exact mul_comm _ _,
      sdim_eq_sum_of_le p ⟨p, by simpa using hD⟩ (le_max_left (finrank K N) p)]
    exact (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_trans (Nat.sub_le p 1) (le_max_right _ _))) fun c hc hnot ↦ by
      rw [Finset.mem_Icc] at hc hnot; by_cases hcp : c = p; · subst hcp; simp
      · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero (by simpa using hD) (by omega), Nat.cast_zero, zero_mul]).symm
  rw [hA, hB]
theorem sdimSPPoly_prodMap [FiniteDimensional K M] [FiniteDimensional K N] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} {DN xN : Module.End K N} (hDM : DM ^ p = 0) (hDN : DN ^ p = 0) (hM : Commute DM xM) (hN : Commute DN xN) (hxM : IsUnipotent xM) (hxN : IsUnipotent xN) :
    sdimSPPoly p (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN) (commute_prodMap hM hN) = sdimSPPoly p DM xM hM * sdimSPPoly p DN xN hN := by
  have hext_p : ∀ {V : Type _} [AddCommGroup V] [Module K V] {D : Module.End K V}, D ^ p = 0 → ∀ n, (exteriorPower.map n (1 + D) - 1) ^ p = 0 := fun hD n ↦ by
    rw [show (exteriorPower.map n (1 + D) - 1) ^ p = exteriorPower.map n (1 + D) ^ p - 1 by simpa [pow_one] using sub_one_pow_prime_pow p (exteriorPower.map n (1 + D)) 1,
      show exteriorPower.map n (1 + D) ^ p = exteriorPower.map n ((1 + D) ^ p) from extMap_pow n (1 + D) p, one_add_pow_prime_eq_one p hD, show exteriorPower.map n (1 : Module.End K _) = 1 from extMap_one n, sub_self]
  ext n; rw [coeff_sdimSPPoly_eq_sdimSP, Polynomial.coeff_mul]
  let Q := fun i : Fin (n + 1) ↦ (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(n - i.1) N)
  let DQ : ∀ i, Module.End K (Q i) := fun i ↦ tensorDiff (exteriorPower.map i.1 (1 + DM) - 1) (exteriorPower.map (n - i.1) (1 + DN) - 1)
  let xQ : ∀ i, Module.End K (Q i) := fun i ↦ TensorProduct.map (extMap i.1 xM) (extMap (n - i.1) xN)
  have hQ_comm : ∀ i, Commute (DQ i) (xQ i) := fun i ↦ commute_tensorDiff_tensorMap (commute_exteriorPower_map_diff hM i.1) (commute_exteriorPower_map_diff hN (n - i.1))
  have hprod_diff : ∀ z, extProdEquiv K M N n (LinearMap.piMap DQ z) = (exteriorPower.map n (1 + LinearMap.prodMap DM DN) - 1) (extProdEquiv K M N n z) := fun z ↦ by
    rw [show 1 + LinearMap.prodMap DM DN = LinearMap.prodMap (1 + DM) (1 + DN) by ext ⟨_, _⟩ <;> rfl,
      show LinearMap.piMap DQ z = LinearMap.piMap (fun i : Fin (n + 1) ↦ TensorProduct.map (extMap i.1 (1 + DM)) (extMap (n - i.1) (1 + DN))) z - z from funext fun i ↦ by simp [DQ, tensorDiff, extMap], map_sub, extProdEquiv_naturality]; rfl
  rw [sdimSP_conj p (commute_exteriorPower_map_diff (commute_prodMap hM hN) n) (commute_piMap hQ_comm) (extProdEquiv K M N n).symm
      (fun z ↦ (extProdEquiv K M N n).injective (by rw [LinearEquiv.apply_symm_apply, hprod_diff, LinearEquiv.apply_symm_apply]))
      (fun z ↦ (extProdEquiv K M N n).injective (by rw [LinearEquiv.apply_symm_apply, extProdEquiv_naturality, LinearEquiv.apply_symm_apply]; rfl)),
    sdimSP_piMap (Q := Q) p hQ_comm fun i ↦ isUnipotent_tensorMap (isUnipotent_extMap hxM i.1) (isUnipotent_extMap hxN (n - i.1))]
  simp_rw [fun i : Fin (n + 1) ↦ (sdimSP_tensor p hp_odd (hext_p hDM i.1) (hext_p hDN (n - i.1)) (commute_exteriorPower_map_diff hM i.1) (commute_exteriorPower_map_diff hN (n - i.1)) (isUnipotent_extMap hxM i.1) (isUnipotent_extMap hxN (n - i.1))).trans (by rw [coeff_sdimSPPoly_eq_sdimSP, coeff_sdimSPPoly_eq_sdimSP])]
  exact Finset.sum_bij (fun (i : Fin (n + 1)) _ ↦ (i.1, n - i.1)) (fun i _ ↦ Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)))
    (fun _ _ _ _ h ↦ Fin.ext (congrArg Prod.fst h)) (fun ab hab ↦ ⟨⟨ab.1, Nat.lt_succ_of_le (by have := Finset.mem_antidiagonal.mp hab; omega)⟩, Finset.mem_univ _, Prod.ext rfl (by have := Finset.mem_antidiagonal.mp hab; dsimp; omega)⟩) (fun _ _ ↦ rfl)

end

end OddPJordan
