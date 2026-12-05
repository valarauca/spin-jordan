module

public import OddPJordan.VerlindeObstruction
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Wilson

set_option linter.style.header false

/-!
# Two-Layer Symmetry Behind Odd-`p` Parity & Universal `N = 1` Height Barriers

Formalizes the proved, self-contained theorems from
`results/half-spin-oddp-two-layer-symmetry.md` (synthesizing `COD-338`, `COD-340`, `COD-342`,
`COD-343`) documenting the structural "two-layer weirdness" behind Ammon's odd-`p` parity problem:

* **Layer 1 (quotient shadow, after modding out `I_p`)**: over `F̄_p`, every 1D formal-group
  Hopf algebra `H_F = K[x]/(x^(p^N))` of ANY height `h ∈ {1, …, ∞}` has the exact same
  semisimplification `Rep_K(H_F)̄ ≃ sVec ⊠ Ver_p^+ ⊠ 𝒟^(⊠(N-1))`, with `Ver_p^+` and every higher
  factor `𝒟` purely even under the parity automorphism `θ(u_d) = (-1)^(d - 1) u_d`. Thus no
  invariant factoring solely through `Rep_K(H_F)̄` or the Green ring `A(H_F)` can separate `C_{p^N}`
  from the failing foils `H_{F_h}` (`h ≥ 2`).
* **Layer 2 (missing pre-image, before modding out `I_p`)**: height-1 / Cartier-dual étale
  Frobenius bijectivity (`C_{p^N}` vs. local duals for `h ≥ 2`, where `F_{G_∞} = 0` identically),
  which acts before semisimplification and supplies non-split cyclic `tenOp` and gap-free Witt
  carries `W_k`.

## Formalized Results

1. **Layer 1: CEO Eq. (5.4), `K_p` Evenness, & `sVec` Factorization on `A(C_{p^N})/I_p`**
   (`sameModIp_tensor_jordanBlock_mul_add_one`, `sameModIp_tensor_jordanBlock_mul_sub_one`,
   `odd_of_isKpGenerator`, `ceo_eq54_step_factorization`, `sVec_verPPlus_factorization_level1`,
   `twoLayer_sVec_greenRing_factorization`): proves directly from
   `sameModIp_of_bottomLayer_sameModIp` that every `J_d` (`1 ≤ d < p^N`, `p ∤ d`) factors mod
   `I_p` into `J_{p-1}^ε` (`sVec`), an odd `J_{r_0}` (`Ver_p^+`), and odd higher-level
   `K_p`-generators `J_{x_k}` (`x_k ∈ {1, 2m p^k ± 1}`).
2. **Layer 2: Legendre `p`-adic Valuation & Height-`∞` Frobenius Collapse**
   (`padicValNat_prime_mul_factorial_div_pow`, `dividedPower_basis_pow_prime_eq_zero`): proves
   `v_p((p n)! / (n!)^p) = s_p(n) ≥ 1` for `n ≥ 1`, so `(e_n)^p = 0` identically in the truncated
   divided-power dual algebra `Γ_K(y)/(y^[p^N])` (`F_{G_∞} = 0`).
3. **Universal `N = 1` Foil on `T^p(J_p)` (`h = 1` vs. `h = ∞`)**
   (`truncSymDeriv`, `blockCount_pos_of_witness`, `mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow`,
   `truncSym_prime_lie_has_even_block`, `barrier_N1_truncSym_prime_height1_vs_lie`): for every odd
   prime `p` and char-`p` field `K`, height 1 (`C_p`) satisfies `T^p(J_p) ≡ J_1 (mod I_p)` (parity
   holds), whereas the primitive Lie derivation `D` satisfies `D^(p-1)(x_0^(p-1) x_1) = -x_1^p` in
   `S^p(J_p)` and forces `blockCount (1 + D_{T^p}) (p - 1) ≥ 1` (even block, violating parity).
4. **Formal-Group Height `h ≥ 2` Hopf Collapse at `N = 1`**
   (`pow_mul_pow_eq_zero_of_add_ge`, `formalGroup_height_ge_two_eval_eq_add`,
   `barrier_N1_height_ge_two_collapse`): any bivariate formal-group law agreeing with `x + y` below
   degree `p^2` (`v_1 = 0`, height `h ≥ 2`) collapses to `x ⊗ 1 + 1 ⊗ x` on
   `K[x]/(x^p) ⊗ K[x]/(x^p)` and therefore inherits the `T^p(J_p)` parity failure.
5. **Graded `q`-Binomial Trace Collapse for the Lie Operator `e_1` on `Λ^*(J_d)`**
   (`qInt_eq_zero_of_dvd`, `gradedTraceLambdaPoly_eq_prod`,
   `gradedTraceLambdaPoly_mul_prime_of_pow_eq_one`,
   `gradedTraceLambdaPoly_mul_prime_of_pow_eq_neg_one`): proves that for any `2p`-th root of unity
   `s` (`s^2 ≠ 1`), the offset-weighted graded trace kills `I_p`, factors as
   `∏_{j=0}^{d-1} (1 + s^(2j - (d - 1)) t)`, and collapses on `d = p k` to `(1 + t^p)^k`
   (`s^p = +1`) or `(1 + (-1)^(k+1) t^p)^k` (`s^p = -1`).

## Explicit Do-Not-Attempt Boundaries (Open / External)

Per `results/half-spin-oddp-two-layer-symmetry.md` §4 and §5.5, this module intentionally does NOT
attempt:
* Unweighted `μ_{2p}`-collapse of `P^Lie_(φ, J_d)(t)` across all Benson species `φ` for general `d`
  (empirically 0 escapes through `p = 3, d ≤ 17` and `p = 5, d ≤ 15`, currently **open**).
* Exact full multiplicity `T^p(J_p)|_(α_p) ≅ (p - 1) J_(p - 1) ⊕ free` beyond `blockCount ≥ 1`
  (verified at `p = 3, 5, 7`; `blockCount ≥ 1` already suffices for universal parity failure).
* External tensor-category classification theorems (`Rep_K(H_F)̄ ≃ Ver_p ⊠ 𝒟^(⊠(N-1))`,
  Coulembier–Etingof–Ostrik `arXiv:2301.09804v3` Cor. 5.12; Frobenius bijectivity classification,
  Etingof–Ostrik `arXiv:1912.12947v2` Cor. 8.12). Section 1 captures the exact Green-ring shadow
  needed in `OddPJordan` from first principles.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier Polynomial
open scoped TensorProduct

/-! ### 1. Layer 1: CEO Eq. (5.4), `K_p` Evenness, and `sVec` Factorization on `A(C_{p^N})/I_p` -/

section Layer1KpAndSVec

variable {K : Type*} [Field K]

/-- Coordinate equivalence `M ⊗ W ≃ₗ[K] (Fin (finrank K W) → M)` induced by `Module.finBasis`. -/
private noncomputable def tensorRightPiEquiv {M W : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    (M ⊗[K] W) ≃ₗ[K] (Fin (finrank K W) → M) :=
  let b := Module.finBasis K W
  let toF : (M ⊗[K] W) →ₗ[K] (Fin (finrank K W) → M) :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun w j ↦ b.repr w j • m
            map_add' := fun w₁ w₂ ↦ by funext j; simp [add_smul]
            map_smul' := fun c w ↦ by funext j; simp [mul_smul] }
        map_add' := fun m₁ m₂ ↦ by apply LinearMap.ext; intro w; funext j; simp [smul_add]
        map_smul' := fun c m ↦ by
          apply LinearMap.ext; intro w; funext j
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            RingHom.id_apply]
          exact smul_comm _ _ _ }
  let invF : (Fin (finrank K W) → M) →ₗ[K] (M ⊗[K] W) :=
    { toFun := fun f ↦ ∑ j : Fin (finrank K W), f j ⊗ₜ[K] b j
      map_add' := fun f g ↦ by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, ← TensorProduct.smul_tmul', ← Finset.smul_sum, RingHom.id_apply] }
  LinearEquiv.ofLinearMap toF invF
    (by
      apply LinearMap.ext; intro f; funext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invF, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, Finset.sum_apply, toF, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        b.repr_self, Finsupp.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h)
    (by
      apply TensorProduct.ext'; intro m w
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, invF, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
        b.sum_repr])

private lemma tensorRightPiEquiv_tmul {M W : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (m : M) (w : W)
    (j : Fin (finrank K W)) :
    tensorRightPiEquiv (K := K) (m ⊗ₜ[K] w) j = (Module.finBasis K W).repr w j • m := rfl

private lemma tensorRightPiEquiv_rTensor {M W : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (D : Module.End K M) (z : M ⊗[K] W) :
    tensorRightPiEquiv (K := K) (LinearMap.rTensor W D z) =
      LinearMap.piMap (fun _ : Fin (finrank K W) ↦ D) (tensorRightPiEquiv (K := K) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul m w =>
    funext j
    simp [tensorRightPiEquiv_tmul, LinearMap.rTensor_tmul, LinearMap.piMap, map_smul]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- Exactness of `· ⊗ W` on `BottomLayer` for EVERY `c : ℕ` (including `c = p`). -/
private noncomputable def bottomLayerRTensorEquiv {M W : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (D : Module.End K M) (c : ℕ) :
    BottomLayer (LinearMap.rTensor W D) c ≃ₗ[K] BottomLayer D c ⊗[K] W :=
  (bottomLayerEquiv (LinearMap.rTensor W D) (LinearMap.piMap fun _ : Fin (finrank K W) ↦ D)
      (tensorRightPiEquiv (K := K)) (tensorRightPiEquiv_rTensor D) c).trans
    ((bottomLayerPiEquiv (fun _ : Fin (finrank K W) ↦ D) c).trans
      (tensorRightPiEquiv (K := K)).symm)

private lemma tmul_mem_layerNum_rTensor {M W : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] {D : Module.End K M} {c : ℕ} {u : M}
    (hu : u ∈ layerNum D c) (w : W) :
    u ⊗ₜ[K] w ∈ layerNum (LinearMap.rTensor W D) c := by
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.rTensor_tmul,
      LinearMap.mem_ker.mp hu.1, TensorProduct.zero_tmul]
  · obtain ⟨t, ht⟩ := hu.2
    refine ⟨t ⊗ₜ[K] w, ?_⟩
    have hrp : ∀ (k : ℕ) (m : M),
        (LinearMap.rTensor W D ^ k) (m ⊗ₜ[K] w) = ((D ^ k) m) ⊗ₜ[K] w := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro m
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihk,
          LinearMap.rTensor_tmul]
    rw [hrp, ht]

private lemma bottomLayerRTensorEquiv_map {M W : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {D x : Module.End K M} (hDx : Commute D x) (y : Module.End K W) (c : ℕ)
    (z : BottomLayer (LinearMap.rTensor W D) c) :
    bottomLayerRTensorEquiv D c
      (bottomLayerMap (LinearMap.rTensor W D) (TensorProduct.map x y)
        (by
          rw [Commute, SemiconjBy]; apply TensorProduct.ext'; intro m w
          simp only [Module.End.mul_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
          congr 1; exact LinearMap.congr_fun hDx.eq m) c z) =
    TensorProduct.map (bottomLayerMap D x hDx c) y (bottomLayerRTensorEquiv D c z) := by
  let b := Module.finBasis K W
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
  let fv := tensorRightPiEquiv (K := K) v
  have hfv_mem : ∀ j : Fin (finrank K W), fv j ∈ layerNum D c := fun j ↦ by
    have hpi : fv ∈ layerNum (LinearMap.piMap fun _ : Fin (finrank K W) ↦ D) c :=
      mapsTo_ker_inf_range_pow_hom (tensorRightPiEquiv (K := K)).toLinearMap
        (tensorRightPiEquiv_rTensor D) (c - 1) ⟨v, hv, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have h0 := congrFun (LinearMap.mem_ker.mp hpi.1) j
      simpa [LinearMap.piMap] using h0
    · obtain ⟨u, hu⟩ := hpi.2
      refine ⟨u j, ?_⟩
      have hpow : ∀ (t : ℕ) (g : Fin (finrank K W) → M),
          ((LinearMap.piMap fun _ : Fin (finrank K W) ↦ D) ^ t) g j = (D ^ t) (g j) := fun t ↦ by
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro g; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          change D (((LinearMap.piMap fun _ ↦ D) ^ t) g j) = D ((D ^ t) (g j))
          rw [iht]
      have hj := congrFun hu j
      rw [hpow] at hj; exact hj
  have hv_sum : v = ∑ j : Fin (finrank K W), fv j ⊗ₜ[K] b j :=
    (LinearEquiv.symm_apply_apply (tensorRightPiEquiv (K := K)) v).symm
  have hmap_tmul : ∀ (u : layerNum D c) (w : W),
      bottomLayerRTensorEquiv D c
        (Submodule.Quotient.mk ⟨u.1 ⊗ₜ[K] w, tmul_mem_layerNum_rTensor u.2 w⟩) =
        (Submodule.Quotient.mk u : BottomLayer D c) ⊗ₜ[K] w := fun u w ↦ by
    apply (tensorRightPiEquiv (K := K)).injective
    rw [bottomLayerRTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    funext j
    rw [bottomLayerEquiv_mkQ, tensorRightPiEquiv_tmul]
    change (Submodule.Quotient.mk ⟨b.repr w j • u.1, _⟩ : BottomLayer D c) =
      b.repr w j • Submodule.Quotient.mk u
    rfl
  have hmk_v : (Submodule.Quotient.mk ⟨v, hv⟩ : BottomLayer (LinearMap.rTensor W D) c) =
      ∑ j : Fin (finrank K W),
        Submodule.Quotient.mk ⟨fv j ⊗ₜ[K] b j, tmul_mem_layerNum_rTensor (hfv_mem j) (b j)⟩ := by
    let Q := Submodule.mkQ (layerDen (LinearMap.rTensor W D) c)
    change Q ⟨v, hv⟩ = ∑ j, Q ⟨fv j ⊗ₜ[K] b j, tmul_mem_layerNum_rTensor (hfv_mem j) (b j)⟩
    rw [← map_sum]
    congr 1; apply Subtype.ext
    simpa [AddSubmonoidClass.coe_finsetSum] using hv_sum
  rw [hmk_v, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bottomLayerMap_mkQ, hmap_tmul ⟨fv j, hfv_mem j⟩ (b j)]
  conv_rhs => rw [TensorProduct.map_tmul, bottomLayerMap_mkQ]
  have hxj : x (fv j) ∈ layerNum D c :=
    mapsTo_ker_inf_range_pow_hom x (fun m ↦ (LinearMap.congr_fun hDx.eq m).symm) (c - 1)
      ⟨fv j, hfv_mem j, rfl⟩
  have hcomm : Commute (LinearMap.rTensor W D) (TensorProduct.map x y) := by
    apply TensorProduct.ext'; intro m w
    simp only [Module.End.mul_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
    congr 1; exact LinearMap.congr_fun hDx.eq m
  have heq_sub : (⟨(TensorProduct.map x y) (fv j ⊗ₜ[K] b j),
      mapsTo_ker_inf_range_pow hcomm (c - 1)
        ⟨fv j ⊗ₜ[K] b j, tmul_mem_layerNum_rTensor (hfv_mem j) (b j), rfl⟩⟩ :
      layerNum (LinearMap.rTensor W D) c) =
      ⟨x (fv j) ⊗ₜ[K] y (b j), tmul_mem_layerNum_rTensor hxj (y (b j))⟩ :=
    Subtype.ext (TensorProduct.map_tmul x y (fv j) (b j))
  exact (congrArg (bottomLayerRTensorEquiv D c) (congrArg Submodule.Quotient.mk heq_sub)).trans
    (hmap_tmul ⟨x (fv j), hxj⟩ (y (b j)))

/-- Layer-tensor block-count identity for `J_m ⊗ J_r` (`r ≤ p^i`) at EVERY layer `1 ≤ c ≤ p`
(including `c = p`): `F_c(J_m ⊗ J_r) ≅ J_{L(m, c)} ⊗ J_r`. -/
private lemma blockCount_bottomLayerMap_tensor_jordanBlock_le (p : ℕ) [Fact p.Prime] [CharP K p]
    {i m r : ℕ} (hr : r ≤ p ^ i) (c d : ℕ) :
    blockCount (bottomLayerMap
        (TensorProduct.map (jordanBlock K m) (jordanBlock K r) ^ (p ^ i) - 1)
        (TensorProduct.map (jordanBlock K m) (jordanBlock K r))
        (commute_pow_sub_one _ (p ^ i)) c) d =
      blockCount (TensorProduct.map
        (jordanBlock K (min (p ^ i) (m - (c - 1) * p ^ i) - min (p ^ i) (m - c * p ^ i)))
        (jordanBlock K r)) d := by
  set s := p ^ i
  let u := TensorProduct.map (jordanBlock K m) (jordanBlock K r)
  have hr_pow : jordanBlock K r ^ s = 1 := jordanBlock_pow_prime_pow p hr
  have hD_eq : u ^ s - 1 = LinearMap.rTensor (Fin r → K) (jordanBlock K m ^ s - 1) := by
    apply TensorProduct.ext'; intro a b
    simp only [u, tensorMap_pow, hr_pow, LinearMap.sub_apply, TensorProduct.map_tmul,
      Module.End.one_apply, LinearMap.rTensor_tmul, TensorProduct.sub_tmul]
  have hcongr : ∀ {D₁ D₂ : Module.End K ((Fin m → K) ⊗[K] (Fin r → K))} (hD : D₁ = D₂)
      (h₁ : Commute D₁ u) (h₂ : Commute D₂ u),
      blockCount (bottomLayerMap D₁ u h₁ c) d = blockCount (bottomLayerMap D₂ u h₂ c) d := by
    rintro D₁ _ rfl _ _; rfl
  have hcomm_r : Commute (LinearMap.rTensor (Fin r → K) (jordanBlock K m ^ s - 1)) u := by
    rw [← hD_eq]; exact commute_pow_sub_one u s
  rw [hcongr hD_eq _ hcomm_r,
    blockCount_conj' _ _ (bottomLayerRTensorEquiv (jordanBlock K m ^ s - 1) c)
      (bottomLayerRTensorEquiv_map (commute_pow_sub_one (jordanBlock K m) s) (jordanBlock K r) c) d]
  have hbl_unip : IsUnipotent (bottomLayerMap (jordanBlock K m ^ s - 1) (jordanBlock K m)
      (commute_pow_sub_one (jordanBlock K m) s) c) :=
    isUnipotent_bottomLayerMap (commute_pow_sub_one (jordanBlock K m) s)
      (isUnipotent_jordanBlock K m) c
  have hbc : ∀ β, blockCount (bottomLayerMap (jordanBlock K m ^ s - 1) (jordanBlock K m)
        (commute_pow_sub_one (jordanBlock K m) s) c) β =
      blockCount (jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s))) β := fun β ↦
    blockCount_bottomLayerMap_jordanBlock p i m c β (commute_pow_sub_one (jordanBlock K m) s)
  obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq hbl_unip
    (isUnipotent_jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s))) hbc
  exact blockCount_conj' _ _ (TensorProduct.congr e (LinearEquiv.refl K (Fin r → K)))
    (fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a b => simp [TensorProduct.congr_tmul, TensorProduct.map_tmul, he]
      | add x y hx hy => simp [map_add, hx, hy]) d

/-- **CEO Eq. (5.4), `+` branch** (`results/half-spin-oddp-two-layer-symmetry.md` Prop. 1.1 &
Target 3): for every prime `p`, `i ≥ 1`, `1 ≤ a ≤ p - 1`, and `1 ≤ r < p^i`,
`J_{a p^i + 1} ⊗ J_r ≡ J_{a p^i + r} (mod I_p)`. -/
theorem sameModIp_tensor_jordanBlock_mul_add_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a r : ℕ} (hi : 1 ≤ i) (ha1 : 1 ≤ a) (hap : a ≤ p - 1) (hr1 : 1 ≤ r) (hr : r < p ^ i) :
    SameModIp p
      (TensorProduct.map (jordanBlock K (a * p ^ i + 1)) (jordanBlock K r))
      (jordanBlock K (a * p ^ i + r)) := by
  have hp : p.Prime := Fact.out
  set s := p ^ i with hs_def
  have hs_pos : 1 ≤ s := pow_pos hp.pos i
  have hs_dvd : p ∣ s := dvd_pow_self p (by omega)
  have hm1_le : a * s + 1 ≤ p * s := by
    have : (a + 1) * s ≤ p * s := Nat.mul_le_mul_right s (by omega)
    rw [add_mul, one_mul] at this; omega
  have hmr_le : a * s + r ≤ p * s := by
    have : (a + 1) * s ≤ p * s := Nat.mul_le_mul_right s (by omega)
    rw [add_mul, one_mul] at this; omega
  have hr_le : r ≤ p * s := le_trans hr.le (Nat.le_mul_of_pos_left s hp.pos)
  have hu : (TensorProduct.map (jordanBlock K (a * s + 1)) (jordanBlock K r) - 1) ^ (p * s) =
      0 := by
    have hps : p * s = p ^ (i + 1) := by rw [pow_succ']
    have h1 : jordanBlock K (a * s + 1) ^ (p ^ (i + 1)) = 1 :=
      jordanBlock_pow_prime_pow p (by rw [← hps]; exact hm1_le)
    have h2 : jordanBlock K r ^ (p ^ (i + 1)) = 1 :=
      jordanBlock_pow_prime_pow p (by rw [← hps]; exact hr_le)
    rw [hps, sub_one_pow_prime_pow p _ (i + 1), tensorMap_pow, h1, h2]
    have h11 : TensorProduct.map (1 : Module.End K (Fin (a * s + 1) → K))
        (1 : Module.End K (Fin r → K)) = 1 := by
      apply TensorProduct.ext'; intro x y; simp
    rw [h11, sub_self]
  have hv : (jordanBlock K (a * s + r) - 1) ^ (p * s) = 0 :=
    jordanBlock_sub_one_pow_eq_zero hmr_le
  refine sameModIp_of_bottomLayer_sameModIp p hi hu hv fun c hc1 hcp d hd ↦ ?_
  rw [blockCount_bottomLayerMap_tensor_jordanBlock_le p hr.le c d,
    blockCount_bottomLayerMap_jordanBlock p i (a * s + r) c d
      (commute_pow_sub_one (jordanBlock K (a * s + r)) s)]
  by_cases hca : c = a
  · subst c
    have hL1 : min s (a * s + 1 - (a - 1) * s) - min s (a * s + 1 - a * s) = s - 1 := by
      have h1 : a * s + 1 - (a - 1) * s = s + 1 := by
        have : (a - 1) * s + s = a * s := by
          calc (a - 1) * s + s = (a - 1 + 1) * s := by ring
            _ = a * s := by rw [Nat.sub_add_cancel ha1]
        omega
      rw [h1, Nat.add_sub_cancel_left]; omega
    have hLr : min s (a * s + r - (a - 1) * s) - min s (a * s + r - a * s) = s - r := by
      have h1 : a * s + r - (a - 1) * s = s + r := by
        have : (a - 1) * s + s = a * s := by
          calc (a - 1) * s + s = (a - 1 + 1) * s := by ring
            _ = a * s := by rw [Nat.sub_add_cancel ha1]
        omega
      rw [h1, Nat.add_sub_cancel_left]; omega
    rw [hL1, hLr, blockCount_tensor_jordanBlock_sub_one p hi hr1 hr.le d,
      blockCount_jordanBlock K (by omega : 0 < s - r) d]
    have hdp : d ≠ p ^ i := fun h ↦ by subst h; exact hd hs_dvd
    have hrp : r < p ^ i := by rwa [← hs_def]
    dsimp only [s]
    simp [hrp, hdp]
  · by_cases hca1 : c = a + 1
    · subst hca1
      have hL1 : min s (a * s + 1 - (a + 1 - 1) * s) - min s (a * s + 1 - (a + 1) * s) = 1 := by
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
        have h2 : a * s + 1 - (a + 1) * s = 0 := by rw [add_mul, one_mul]; omega
        rw [h2]; omega
      have hLr : min s (a * s + r - (a + 1 - 1) * s) - min s (a * s + r - (a + 1) * s) = r := by
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
        have h2 : a * s + r - (a + 1) * s = 0 := by rw [add_mul, one_mul]; omega
        rw [h2]; omega
      rw [hL1, hLr, blockCount_tensor_jordanBlock_one_left]
    · have hL1 : min s (a * s + 1 - (c - 1) * s) - min s (a * s + 1 - c * s) = 0 := by
        rcases lt_or_gt_of_ne hca with hlt | hgt
        · have h1 : c * s ≤ a * s := Nat.mul_le_mul_right s hlt.le
          have h2 : (c - 1) * s + s = c * s := by
            calc (c - 1) * s + s = (c - 1 + 1) * s := by ring
              _ = c * s := by rw [Nat.sub_add_cancel hc1]
          have h3 : s ≤ a * s + 1 - c * s := by
            have : (c + 1) * s ≤ a * s := Nat.mul_le_mul_right s (by omega)
            rw [add_mul, one_mul] at this; omega
          omega
        · have hge : a + 2 ≤ c := by omega
          have h1 : (a + 1) * s ≤ (c - 1) * s := Nat.mul_le_mul_right s (by omega)
          rw [add_mul, one_mul] at h1
          have h2 : a * s + 1 - (c - 1) * s = 0 := by omega
          rw [h2]; simp
      have hLr : min s (a * s + r - (c - 1) * s) - min s (a * s + r - c * s) = 0 := by
        rcases lt_or_gt_of_ne hca with hlt | hgt
        · have h3 : s ≤ a * s + r - c * s := by
            have : (c + 1) * s ≤ a * s := Nat.mul_le_mul_right s (by omega)
            rw [add_mul, one_mul] at this; omega
          have h2 : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1)
          omega
        · have h1 : (a + 1) * s ≤ (c - 1) * s := Nat.mul_le_mul_right s (by omega)
          rw [add_mul, one_mul] at h1
          have h2 : a * s + r - (c - 1) * s = 0 := by omega
          rw [h2]; simp
      rw [hL1, hLr, blockCount_of_subsingleton _ d, blockCount_of_subsingleton _ d]

/-- **CEO Eq. (5.4), `-` branch** (`results/half-spin-oddp-two-layer-symmetry.md` Prop. 1.1 &
Target 3): for every prime `p`, `i ≥ 1`, `1 ≤ a ≤ p`, and `1 ≤ r < p^i`,
`J_{a p^i - 1} ⊗ J_r ≡ J_{a p^i - r} (mod I_p)`. -/
theorem sameModIp_tensor_jordanBlock_mul_sub_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {i a r : ℕ} (hi : 1 ≤ i) (ha1 : 1 ≤ a) (hap : a ≤ p) (hr1 : 1 ≤ r) (hr : r < p ^ i) :
    SameModIp p
      (TensorProduct.map (jordanBlock K (a * p ^ i - 1)) (jordanBlock K r))
      (jordanBlock K (a * p ^ i - r)) := by
  have hp : p.Prime := Fact.out
  set s := p ^ i with hs_def
  have hs_pos : 1 ≤ s := pow_pos hp.pos i
  have hs_dvd : p ∣ s := dvd_pow_self p (by omega)
  have hm1_le : a * s - 1 ≤ p * s := by
    have : a * s ≤ p * s := Nat.mul_le_mul_right s hap
    omega
  have hmr_le : a * s - r ≤ p * s := by
    have : a * s ≤ p * s := Nat.mul_le_mul_right s hap
    omega
  have hr_le : r ≤ p * s := le_trans hr.le (Nat.le_mul_of_pos_left s hp.pos)
  have hu : (TensorProduct.map (jordanBlock K (a * s - 1)) (jordanBlock K r) - 1) ^ (p * s) =
      0 := by
    have hps : p * s = p ^ (i + 1) := by rw [pow_succ']
    have h1 : jordanBlock K (a * s - 1) ^ (p ^ (i + 1)) = 1 :=
      jordanBlock_pow_prime_pow p (by rw [← hps]; exact hm1_le)
    have h2 : jordanBlock K r ^ (p ^ (i + 1)) = 1 :=
      jordanBlock_pow_prime_pow p (by rw [← hps]; exact hr_le)
    rw [hps, sub_one_pow_prime_pow p _ (i + 1), tensorMap_pow, h1, h2]
    have h11 : TensorProduct.map (1 : Module.End K (Fin (a * s - 1) → K))
        (1 : Module.End K (Fin r → K)) = 1 := by
      apply TensorProduct.ext'; intro x y; simp
    rw [h11, sub_self]
  have hv : (jordanBlock K (a * s - r) - 1) ^ (p * s) = 0 :=
    jordanBlock_sub_one_pow_eq_zero hmr_le
  refine sameModIp_of_bottomLayer_sameModIp p hi hu hv fun c hc1 hcp d hd ↦ ?_
  rw [blockCount_bottomLayerMap_tensor_jordanBlock_le p hr.le c d,
    blockCount_bottomLayerMap_jordanBlock p i (a * s - r) c d
      (commute_pow_sub_one (jordanBlock K (a * s - r)) s)]
  by_cases hca : c = a
  · subst c
    have h1 : a * s - 1 - (a - 1) * s = s - 1 := by
      have : (a - 1) * s + s = a * s := by
        calc (a - 1) * s + s = (a - 1 + 1) * s := by ring
          _ = a * s := by rw [Nat.sub_add_cancel ha1]
      omega
    have h2 : a * s - r - (a - 1) * s = s - r := by
      have : (a - 1) * s + s = a * s := by
        calc (a - 1) * s + s = (a - 1 + 1) * s := by ring
          _ = a * s := by rw [Nat.sub_add_cancel ha1]
      omega
    have hL1 : min s (a * s - 1 - (a - 1) * s) - min s (a * s - 1 - a * s) = s - 1 := by
      rw [h1, show a * s - 1 - a * s = 0 by omega]; omega
    have hLr : min s (a * s - r - (a - 1) * s) - min s (a * s - r - a * s) = s - r := by
      rw [h2, show a * s - r - a * s = 0 by omega]; omega
    rw [hL1, hLr, blockCount_tensor_jordanBlock_sub_one p hi hr1 hr.le d,
      blockCount_jordanBlock K (by omega : 0 < s - r) d]
    have hdp : d ≠ p ^ i := fun h ↦ by subst h; exact hd hs_dvd
    have hrp : r < p ^ i := by rwa [← hs_def]
    dsimp only [s]
    simp [hrp, hdp]
  · by_cases hca1 : c + 1 = a
    · have ha_eq : a = c + 1 := hca1.symm
      subst ha_eq
      have h1 : (c + 1) * s - 1 - (c - 1) * s = 2 * s - 1 := by
        have : (c - 1) * s + s = c * s := by
          calc (c - 1) * s + s = (c - 1 + 1) * s := by ring
            _ = c * s := by rw [Nat.sub_add_cancel hc1]
        rw [add_mul, one_mul]; omega
      have h2 : (c + 1) * s - 1 - c * s = s - 1 := by rw [add_mul, one_mul]; omega
      have h3 : (c + 1) * s - r - (c - 1) * s = 2 * s - r := by
        have : (c - 1) * s + s = c * s := by
          calc (c - 1) * s + s = (c - 1 + 1) * s := by ring
            _ = c * s := by rw [Nat.sub_add_cancel hc1]
        rw [add_mul, one_mul]; omega
      have h4 : (c + 1) * s - r - c * s = s - r := by rw [add_mul, one_mul]; omega
      have hL1 : min s ((c + 1) * s - 1 - (c - 1) * s) - min s ((c + 1) * s - 1 - c * s) = 1 := by
        rw [h1, h2]; omega
      have hLr : min s ((c + 1) * s - r - (c - 1) * s) - min s ((c + 1) * s - r - c * s) = r := by
        rw [h3, h4]; omega
      rw [hL1, hLr, blockCount_tensor_jordanBlock_one_left]
    · have hL1 : min s (a * s - 1 - (c - 1) * s) - min s (a * s - 1 - c * s) = 0 := by
        rcases lt_or_gt_of_ne hca with hlt | hgt
        · have hge : c + 2 ≤ a := by omega
          have h1 : (c + 2) * s ≤ a * s := Nat.mul_le_mul_right s hge
          have h2 : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1)
          rw [add_mul] at h1; omega
        · have h1 : a * s ≤ (c - 1) * s := Nat.mul_le_mul_right s (by omega)
          have h2 : a * s - 1 - (c - 1) * s = 0 := by omega
          rw [h2]; simp
      have hLr : min s (a * s - r - (c - 1) * s) - min s (a * s - r - c * s) = 0 := by
        rcases lt_or_gt_of_ne hca with hlt | hgt
        · have hge : c + 2 ≤ a := by omega
          have h1 : (c + 2) * s ≤ a * s := Nat.mul_le_mul_right s hge
          have h2 : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1)
          rw [add_mul] at h1; omega
        · have h1 : a * s ≤ (c - 1) * s := Nat.mul_le_mul_right s (by omega)
          have h2 : a * s - r - (c - 1) * s = 0 := by omega
          rw [h2]; simp
      rw [hL1, hLr, blockCount_of_subsingleton _ d, blockCount_of_subsingleton _ d]

/-- CEO's level-`i` `K_p` simple basis `{1} ∪ {2 m p^i - 1, 2 m p^i + 1 | 1 ≤ m, 2 m < p}`
(`results/half-spin-oddp-two-layer-symmetry.md` Prop. 1.1). -/
def IsKpGenerator (p i x : ℕ) : Prop :=
  x = 1 ∨ ∃ m : ℕ, 1 ≤ m ∧ 2 * m < p ∧ (x = 2 * m * p ^ i - 1 ∨ x = 2 * m * p ^ i + 1)

/-- Every `K_p`-generator has **odd** dimension (hence lies in the `+1`-eigenspace of the
super-parity automorphism `θ(u_d) = (-1)^(d - 1) u_d`). -/
theorem odd_of_isKpGenerator {p i x : ℕ} (hp_odd : Odd p) (hx : IsKpGenerator p i x) :
    Odd x := by
  rcases hx with rfl | ⟨m, hm1, _, rfl | rfl⟩
  · exact ⟨0, rfl⟩
  · have hp_pos : 1 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; omega
    have hpos : 1 ≤ m * p ^ i := Nat.mul_pos hm1 (pow_pos hp_pos i)
    refine ⟨m * p ^ i - 1, ?_⟩
    have : 2 * m * p ^ i = 2 * (m * p ^ i) := by ring
    omega
  · exact ⟨m * p ^ i, by ring⟩

/-- **One-step CEO Eq. (5.4) level factorization**: for every odd prime `p`, `i ≥ 1`, and
`1 ≤ d < p^(i + 1)` with `p ∤ d`, there exist a `K_p`-generator `x` (necessarily odd) and a
lower-level block `1 ≤ r < p^i` (`p ∤ r`) of the **same parity** `(d : ZMod 2) = (r : ZMod 2)`
such that `J_d ≡ J_x ⊗ J_r (mod I_p)`. -/
theorem ceo_eq54_step_factorization (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {i d : ℕ} (hi : 1 ≤ i) (hd1 : 1 ≤ d) (hdlt : d < p ^ (i + 1)) (hndvd : ¬ p ∣ d) :
    ∃ x r : ℕ,
      IsKpGenerator p i x ∧ 1 ≤ r ∧ r < p ^ i ∧ ¬ p ∣ r ∧
      (d : ZMod 2) = (r : ZMod 2) ∧
      SameModIp p (jordanBlock K d) (TensorProduct.map (jordanBlock K x) (jordanBlock K r)) := by
  have hp : p.Prime := Fact.out
  have _ := hd1
  set s := p ^ i with hs_def
  have hs_pos : 1 ≤ s := pow_pos hp.pos i
  have hs_dvd : p ∣ s := dvd_pow_self p (by omega)
  let a := d / s
  let b := d % s
  have hdb : d = a * s + b := by rw [mul_comm]; exact (Nat.div_add_mod d s).symm
  have ha_lt : a < p := by
    rw [Nat.div_lt_iff_lt_mul hs_pos]
    simpa [pow_succ'] using hdlt
  have hb_lt : b < s := Nat.mod_lt d hs_pos
  have hb_ndvd : ¬ p ∣ b := fun hb ↦
    hndvd (by rw [hdb]; exact dvd_add (dvd_mul_of_dvd_right hs_dvd a) hb)
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ hb_ndvd (by rw [h0]; exact dvd_zero p)
  have h2z : (2 : ZMod 2) = 0 := by decide
  by_cases ha_ev : Even a
  · obtain ⟨m, hm⟩ := ha_ev
    have ha_eq : a = 2 * m := by omega
    by_cases hm0 : m = 0
    · refine ⟨1, b, Or.inl rfl, hb1, hb_lt, hb_ndvd, ?_, ?_⟩
      · have : d = b := by rw [hdb, ha_eq, hm0]; simp
        rw [this]
      · have hdb' : d = b := by rw [hdb, ha_eq, hm0]; simp
        rw [hdb']
        intro c _
        rw [blockCount_tensor_jordanBlock_one_left]
    · have hm1 : 1 ≤ m := by omega
      have h2mp : 2 * m < p := by omega
      refine ⟨2 * m * s + 1, b, Or.inr ⟨m, hm1, h2mp, Or.inr rfl⟩, hb1, hb_lt, hb_ndvd, ?_, ?_⟩
      · rw [hdb, ha_eq]
        push_cast
        simp [h2z]
      · rw [hdb, ha_eq]
        intro c hc
        exact (sameModIp_tensor_jordanBlock_mul_add_one p hi (by omega : 1 ≤ 2 * m)
          (by omega : 2 * m ≤ p - 1) hb1 hb_lt c hc).symm
  · have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha_ev
    obtain ⟨m, hm⟩ := ha_odd
    have hp_odd_m : 2 * (m + 1) < p := by
      obtain ⟨t, ht⟩ := hp_odd; omega
    set r := s - b
    have hr1 : 1 ≤ r := by omega
    have hr_lt : r < s := by omega
    have hr_ndvd : ¬ p ∣ r := fun hr ↦ by
      have : p ∣ s - r := Nat.dvd_sub hs_dvd hr
      rw [Nat.sub_sub_self hb_lt.le] at this
      exact hb_ndvd this
    have hdm : d = 2 * (m + 1) * s - r := by
      have h1 : (2 * m + 1) * s + b = (2 * (m + 1)) * s - (s - b) := by
        have : (2 * (m + 1)) * s = (2 * m + 1) * s + s := by ring
        omega
      rw [hdb, hm]; exact h1
    refine ⟨2 * (m + 1) * s - 1, r, Or.inr ⟨m + 1, by omega, hp_odd_m, Or.inl rfl⟩,
      hr1, hr_lt, hr_ndvd, ?_, ?_⟩
    · have hle : r ≤ 2 * (m + 1) * s := by
        have : 1 * s ≤ 2 * (m + 1) * s := Nat.mul_le_mul_right s (by omega)
        omega
      rw [hdm, Nat.cast_sub hle]
      push_cast
      have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
      simp [h2z, hneg]
    · rw [hdm]
      intro c hc
      exact (sameModIp_tensor_jordanBlock_mul_sub_one p hi (by omega : 1 ≤ 2 * (m + 1))
        (by omega : 2 * (m + 1) ≤ p) hr1 hr_lt c hc).symm

/-- **Level-1 `sVec ⊠ Ver_p^+` factorization**: for every odd prime `p`,
1. `J_{p-1} ⊗ J_{p-1} ≡ J_1 (mod I_p)` (`L_{p-1}^2 = L_1`, generating `sVec`), and
2. every `1 ≤ r < p` factors mod `I_p` as `J_{p-1}^ε ⊗ J_{r_0}` with `1 ≤ r_0 ≤ p - 2`,
   `Odd r_0` (`L_{r_0} ∈ Ver_p^+`), and `ε = (r - 1) mod 2`. -/
theorem sVec_verPPlus_factorization_level1 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    SameModIp p
      (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - 1))) (jordanBlock K 1) ∧
    ∀ r : ℕ, 1 ≤ r → r < p →
      ∃ (ε : Bool) (r0 : ℕ),
        1 ≤ r0 ∧ r0 ≤ p - 2 ∧ Odd r0 ∧
        (if ε then (1 : ZMod 2) else 0) = ((r - 1 : ℕ) : ZMod 2) ∧
        SameModIp p (jordanBlock K r)
          (TensorProduct.map (jordanBlock K (if ε then p - 1 else 1))
            (jordanBlock K r0)) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hsq : SameModIp p
      (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - 1))) (jordanBlock K 1) := by
    intro d hd
    have h1 := blockCount_tensor_jordanBlock_sub_one (K := K) p (i := 1) (b := p - 1)
      le_rfl (by omega) (by rw [pow_one]; omega) d
    rw [pow_one] at h1
    have hsub : p - (p - 1) = 1 := by omega
    rw [hsub] at h1
    have hdp : d ≠ p := fun h ↦ by subst h; exact hd dvd_rfl
    rw [h1, blockCount_jordanBlock K (by decide : 0 < 1) d]
    simp [hdp, show p - 1 < p by omega]
  refine ⟨hsq, fun r hr1 hrp ↦ ?_⟩
  by_cases hrodd : Odd r
  · refine ⟨false, r, hr1, ?_, hrodd, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hp_odd; obtain ⟨u, hu⟩ := hrodd; omega
    · obtain ⟨u, hu⟩ := hrodd
      have hsub : r - 1 = 2 * u := by omega
      rw [hsub]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    · intro d _
      change blockCount (jordanBlock K r) d =
        blockCount (TensorProduct.map (jordanBlock K 1) (jordanBlock K r)) d
      rw [blockCount_tensor_jordanBlock_one_left]
  · have hrev : Even r := Nat.not_odd_iff_even.mp hrodd
    obtain ⟨u, hu⟩ := hrev
    obtain ⟨t, ht⟩ := hp_odd
    have hr0_odd : Odd (p - r) := ⟨t - u, by omega⟩
    refine ⟨true, p - r, by omega, by omega, hr0_odd, ?_, ?_⟩
    · have hsub : r - 1 = 2 * (u - 1) + 1 := by omega
      rw [hsub]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    · intro d hd
      change blockCount (jordanBlock K r) d =
        blockCount (TensorProduct.map (jordanBlock K (p - 1)) (jordanBlock K (p - r))) d
      have h1 := blockCount_tensor_jordanBlock_sub_one (K := K) p (i := 1) (b := p - r)
        le_rfl (by omega) (by rw [pow_one]; omega) d
      rw [pow_one] at h1
      have hsub : p - (p - r) = r := by omega
      have hdp : d ≠ p := fun h ↦ by subst h; exact hd dvd_rfl
      rw [h1, hsub, blockCount_jordanBlock K hr1 d]
      simp [hdp, show p - r < p by omega]

/-- Bundled finite-dimensional `K`-vector space for constructing iterated tensor products. -/
structure FDVec (K : Type u) [Field K] where
  carrier : Type u
  addCommGroup : AddCommGroup carrier
  module : Module K carrier
  fd : FiniteDimensional K carrier

/-- Iterated tensor product bundle `⨂_{k : Fin m} (Fin (x k) → K)`. -/
noncomputable def tensorChainVec (K : Type u) [Field K] : {m : ℕ} → (Fin m → ℕ) → FDVec K
  | 0, _ => ⟨Fin 1 → K, inferInstance, inferInstance, inferInstance⟩
  | m + 1, x =>
      let prev := tensorChainVec K (Fin.init x)
      letI := prev.addCommGroup
      letI := prev.module
      letI := prev.fd
      ⟨(Fin (x (Fin.last m)) → K) ⊗[K] prev.carrier,
        inferInstance, inferInstance, inferInstance⟩

/-- Iterated tensor product space `⨂_{k : Fin m} (Fin (x k) → K)` (empty product is `Fin 1 → K`). -/
abbrev tensorChainSpace (K : Type u) [Field K] {m : ℕ} (x : Fin m → ℕ) : Type u :=
  (tensorChainVec K x).carrier

noncomputable instance instAddCommGroupTensorChainSpace {K : Type u} [Field K] {m : ℕ}
    (x : Fin m → ℕ) : AddCommGroup (tensorChainSpace K x) :=
  (tensorChainVec K x).addCommGroup

noncomputable instance instModuleTensorChainSpace {K : Type u} [Field K] {m : ℕ}
    (x : Fin m → ℕ) : Module K (tensorChainSpace K x) :=
  (tensorChainVec K x).module

noncomputable instance instFiniteDimensionalTensorChainSpace {K : Type u} [Field K] {m : ℕ}
    (x : Fin m → ℕ) : FiniteDimensional K (tensorChainSpace K x) :=
  (tensorChainVec K x).fd

/-- Iterated tensor product of Jordan blocks `⨂_{k : Fin m} J_{x k}` on `tensorChainSpace K x`. -/
noncomputable def tensorChainOp (K : Type u) [Field K] :
    ∀ {m : ℕ} (x : Fin m → ℕ), Module.End K (tensorChainSpace K x)
  | 0, _ => jordanBlock K 1
  | m + 1, x => TensorProduct.map (jordanBlock K (x (Fin.last m))) (tensorChainOp K (Fin.init x))

private lemma isUnipotent_tensorChainOp {K : Type u} [Field K] :
    ∀ {m : ℕ} (x : Fin m → ℕ), IsUnipotent (tensorChainOp K x)
  | 0, _ => isUnipotent_jordanBlock K 1
  | _ + 1, x =>
      IsUnipotent.tensorMap (isUnipotent_jordanBlock K (x (Fin.last _)))
        (isUnipotent_tensorChainOp (Fin.init x))

/-- **Multi-level Green-ring `sVec ⊠ Ver_p^+ ⊠ 𝒟^(⊠(N-1))` factorization**
(`results/half-spin-oddp-two-layer-symmetry.md` Prop. 1.1 & Target 3): for every odd prime `p`,
every level `N ≥ 1`, and every `1 ≤ d < p^N` with `p ∤ d`, `J_d` factors mod `I_p` as a tensor
product of:
* the `sVec` reflection `J_{p-1}^ε` with `ε = (d - 1) mod 2`,
* an odd-dimensional `Ver_p^+` simple `J_{r_0}` (`1 ≤ r_0 ≤ p - 2`, `Odd r_0`), and
* odd-dimensional higher-level `K_p` generators `J_{x_k}` (`IsKpGenerator p (k + 1) (x k)`).
In particular, every factor outside `sVec` has odd dimension and lies in the `+1`-eigenspace of
the parity automorphism `θ(u_d) = (-1)^(d - 1) u_d`. -/
theorem twoLayer_sVec_greenRing_factorization (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    ∀ (N : ℕ), 1 ≤ N → ∀ d : ℕ, 1 ≤ d → d < p ^ N → ¬ p ∣ d →
      ∃ (ε : Bool) (r0 : ℕ) (x : Fin (N - 1) → ℕ),
        1 ≤ r0 ∧ r0 ≤ p - 2 ∧ Odd r0 ∧
        (∀ k : Fin (N - 1), IsKpGenerator p (k.1 + 1) (x k) ∧ Odd (x k)) ∧
        (if ε then (1 : ZMod 2) else 0) = ((d - 1 : ℕ) : ZMod 2) ∧
        SameModIp p (jordanBlock K d)
          (TensorProduct.map (jordanBlock K (if ε then p - 1 else 1))
            (TensorProduct.map (jordanBlock K r0) (tensorChainOp K x))) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ n ih =>
    intro _ d hd1 hdlt hndvd
    by_cases hn0 : n = 0
    · subst hn0
      rw [pow_one] at hdlt
      obtain ⟨ε, r0, hr01, hr0p, hr0odd, hε, hsame⟩ :=
        (sVec_verPPlus_factorization_level1 (K := K) p hp_odd).2 d hd1 hdlt
      refine ⟨ε, r0, Fin.elim0, hr01, hr0p, hr0odd, fun k ↦ Fin.elim0 k, hε, ?_⟩
      intro c hc
      rw [hsame c hc]
      refine sameModIp_tensor_right p
        (isUnipotent_jordanBlock K (if ε then p - 1 else 1))
        (isUnipotent_jordanBlock K r0)
        (IsUnipotent.tensorMap (isUnipotent_jordanBlock K r0) (isUnipotent_jordanBlock K 1))
        (fun e _ ↦ by
          change blockCount (jordanBlock K r0) e =
            blockCount (TensorProduct.map (jordanBlock K r0) (jordanBlock K 1)) e
          rw [blockCount_tensor_jordanBlock_one_right]) c hc
    · have hn1 : 1 ≤ n := by omega
      obtain ⟨xtop, r, hxtop, hr1, hrlt, hrndvd, hdr_par, hstep⟩ :=
        ceo_eq54_step_factorization (K := K) p hp_odd hn1 hd1 hdlt hndvd
      obtain ⟨ε, r0, xlo, hr01, hr0p, hr0odd, hxlo, hεr, hlo⟩ := ih hn1 r hr1 hrlt hrndvd
      have hxtop_odd : Odd xtop := odd_of_isKpGenerator hp_odd hxtop
      let m := n - 1
      have hnm : m + 1 = n := Nat.sub_add_cancel hn1
      let x' : Fin (m + 1) → ℕ := Fin.snoc (fun j : Fin m ↦ xlo j) xtop
      let x : Fin n → ℕ := x' ∘ finCongr hnm.symm
      have hx_prop : ∀ k : Fin n, IsKpGenerator p (k.1 + 1) (x k) ∧ Odd (x k) := by
        intro k
        have hlt : k.1 < m + 1 := by omega
        by_cases hkm : k.1 < m
        · have hxk : x k = xlo ⟨k.1, hkm⟩ := by
            dsimp [x, x', finCongr]
            have hcast : Fin.cast hnm.symm k = Fin.castSucc (⟨k.1, hkm⟩ : Fin m) := Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]
          rw [hxk]; exact hxlo ⟨k.1, hkm⟩
        · have hkeq : k.1 = m := by omega
          have hxk : x k = xtop := by
            dsimp [x, x', finCongr]
            have hlast : Fin.cast hnm.symm k = Fin.last m := Fin.ext hkeq
            rw [hlast, Fin.snoc_last]
          rw [hxk, hkeq, hnm]
          exact ⟨hxtop, hxtop_odd⟩
      have hεd : (if ε then (1 : ZMod 2) else 0) = ((d - 1 : ℕ) : ZMod 2) := by
        rw [hεr, Nat.cast_sub hr1, Nat.cast_sub hd1, hdr_par]
      refine ⟨ε, r0, x, hr01, hr0p, hr0odd, hx_prop, hεd, ?_⟩
      intro c hc
      rw [hstep c hc]
      let fε : Module.End K (Fin (if ε then p - 1 else 1) → K) :=
        jordanBlock K (if ε then p - 1 else 1)
      have h1 : SameModIp p
          (TensorProduct.map (jordanBlock K xtop) (jordanBlock K r))
          (TensorProduct.map (jordanBlock K xtop)
            (TensorProduct.map fε
              (TensorProduct.map (jordanBlock K r0) (tensorChainOp K xlo)))) :=
        sameModIp_tensor_right p (isUnipotent_jordanBlock K xtop) (isUnipotent_jordanBlock K r)
          (IsUnipotent.tensorMap (isUnipotent_jordanBlock K _)
            (IsUnipotent.tensorMap (isUnipotent_jordanBlock K r0)
              (isUnipotent_tensorChainOp xlo)))
          hlo
      rw [h1 c hc]
      have hreassoc : blockCount
          (TensorProduct.map (jordanBlock K xtop)
            (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0) (tensorChainOp K xlo)))) c =
          blockCount
            (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0)
              (TensorProduct.map (jordanBlock K xtop) (tensorChainOp K xlo)))) c := by
        let V1 := Fin xtop → K
        let V2 := Fin (if ε then p - 1 else 1) → K
        let V3 := Fin r0 → K
        let V4 := tensorChainSpace K xlo
        let eSw1 : (V1 ⊗[K] (V2 ⊗[K] (V3 ⊗[K] V4))) ≃ₗ[K] (V2 ⊗[K] (V1 ⊗[K] (V3 ⊗[K] V4))) :=
          (TensorProduct.assoc K V1 V2 (V3 ⊗[K] V4)).symm.trans
            ((TensorProduct.congr (TensorProduct.comm K V1 V2)
                (LinearEquiv.refl K (V3 ⊗[K] V4))).trans
              (TensorProduct.assoc K V2 V1 (V3 ⊗[K] V4)))
        let eSw2 : (V1 ⊗[K] (V3 ⊗[K] V4)) ≃ₗ[K] (V3 ⊗[K] (V1 ⊗[K] V4)) :=
          (TensorProduct.assoc K V1 V3 V4).symm.trans
            ((TensorProduct.congr (TensorProduct.comm K V1 V3) (LinearEquiv.refl K V4)).trans
              (TensorProduct.assoc K V3 V1 V4))
        let eAll := eSw1.trans (TensorProduct.congr (LinearEquiv.refl K V2) eSw2)
        exact blockCount_conj' _ _ eAll (fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul a bc =>
            induction bc using TensorProduct.inductionOn with
            | tmul b cd =>
              induction cd using TensorProduct.inductionOn with
              | tmul c0 d0 => simp [eAll, eSw1, eSw2, TensorProduct.map_tmul]
              | add u v hu hv =>
                rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add,
                  map_add, hu, hv]
            | add u v hu hv =>
              rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hu, hv]
          | add u v hu hv => simp [map_add, hu, hv]) c
      have hchain_eq : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (y : Fin k₁ → ℕ),
          blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0)
            (tensorChainOp K y))) c =
          blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0)
            (tensorChainOp K (y ∘ finCongr hk.symm)))) c := by
        rintro k₁ _ rfl y; rfl
      have hx'_op : blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0)
            (TensorProduct.map (jordanBlock K xtop) (tensorChainOp K xlo)))) c =
          blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0)
            (tensorChainOp K x'))) c := by
        have hlast : x' (Fin.last m) = xtop := Fin.snoc_last _ _
        have hinit : Fin.init x' = xlo := Fin.init_snoc _ _
        change blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0)
            (TensorProduct.map (jordanBlock K xtop) (tensorChainOp K xlo)))) c =
          blockCount (TensorProduct.map fε (TensorProduct.map (jordanBlock K r0)
            (TensorProduct.map (jordanBlock K (x' (Fin.last m)))
              (tensorChainOp K (Fin.init x'))))) c
        rw [hlast, hinit]
      have hfinal := hchain_eq hnm x'
      rw [hreassoc, hx'_op, hfinal]

end Layer1KpAndSVec

/-! ### 2. Layer 2: Legendre `p`-adic Valuation & Height-`∞` Frobenius Collapse (`F_{G_∞} = 0`) -/

section Layer2HeightInftyLegendre

/-- For all `k, n : ℕ`, `(n !)^k ∣ (k * n)!`. -/
theorem pow_factorial_dvd_mul_factorial (k n : ℕ) :
    n.factorial ^ k ∣ (k * n).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    have h1 := Nat.factorial_mul_factorial_dvd_factorial_add (k * n) n
    exact dvd_trans (Nat.mul_dvd_mul_right ih n.factorial) h1

/-- **Legendre `p`-adic valuation identity** (`results/half-spin-oddp-two-layer-symmetry.md`
Prop. 2.1(3)): for every prime `p` and `n : ℕ`,
`v_p((p * n)! / (n !)^p) = s_p(n)` (sum of base-`p` digits of `n`). In particular, for every
`n ≥ 1`, `1 ≤ v_p((p * n)! / (n !)^p)` and `p ∣ (p * n)! / (n !)^p`. -/
theorem padicValNat_prime_mul_factorial_div_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicValNat p ((p * n).factorial / n.factorial ^ p) = (Nat.digits p n).sum ∧
    (1 ≤ n → 1 ≤ padicValNat p ((p * n).factorial / n.factorial ^ p) ∧
      p ∣ (p * n).factorial / n.factorial ^ p) := by
  have hp : p.Prime := Fact.out
  have hdvd : n.factorial ^ p ∣ (p * n).factorial := pow_factorial_dvd_mul_factorial p n
  have hq_ne : (p * n).factorial / n.factorial ^ p ≠ 0 := by
    have hpos : 0 < n.factorial ^ p := pow_pos (Nat.factorial_pos n) p
    have hle : n.factorial ^ p ≤ (p * n).factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    exact Nat.ne_of_gt (Nat.div_pos hle hpos)
  have hmul_val : padicValNat p ((p * n).factorial / n.factorial ^ p) +
      padicValNat p (n.factorial ^ p) = padicValNat p (p * n).factorial := by
    rw [← padicValNat.mul hq_ne (pow_ne_zero p (Nat.factorial_ne_zero n)),
      Nat.div_mul_cancel hdvd]
  have hpow_val : padicValNat p (n.factorial ^ p) = p * padicValNat p n.factorial :=
    padicValNat.pow n.factorial p
  have hfac_mul : padicValNat p (p * n).factorial = padicValNat p n.factorial + n :=
    padicValNat_factorial_mul n
  have hleg : (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum :=
    sub_one_mul_padicValNat_factorial n
  have hdig_le : (Nat.digits p n).sum ≤ n :=
    Nat.digit_sum_le p n
  have hval_eq : padicValNat p ((p * n).factorial / n.factorial ^ p) = (Nat.digits p n).sum := by
    have hp1 : 1 ≤ p := hp.one_le
    have hmul_sub : p * padicValNat p n.factorial =
        padicValNat p n.factorial + (p - 1) * padicValNat p n.factorial := by
      calc p * padicValNat p n.factorial
          = (1 + (p - 1)) * padicValNat p n.factorial := by rw [Nat.add_sub_of_le hp1]
        _ = padicValNat p n.factorial + (p - 1) * padicValNat p n.factorial := by ring
    omega
  refine ⟨hval_eq, fun hn1 ↦ ?_⟩
  have hsum_pos : 1 ≤ (Nat.digits p n).sum := by
    have hne : Nat.digits p n ≠ [] := by
      rw [Nat.digits_ne_nil_iff_ne_zero]; omega
    have hlast_ne : (Nat.digits p n).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero p (by omega)
    have hmem : (Nat.digits p n).getLast hne ∈ Nat.digits p n := List.getLast_mem hne
    have hle : (Nat.digits p n).getLast hne ≤ (Nat.digits p n).sum := List.le_sum_of_mem hmem
    omega
  refine ⟨by omega, ?_⟩
  have hpow1 : p ^ 1 ∣ (p * n).factorial / n.factorial ^ p :=
    (padicValNat_dvd_iff_le hq_ne).mpr (by omega)
  rwa [pow_one] at hpow1

/-- Truncated divided-power dual algebra `Γ_K(y) / (y^[q])` represented on `Fin q → K` with
product `(a * b)_k = ∑_{i=0}^k C(k, i) a_i b_{k - i}` (`e_i * e_j = C(i + j, i) e_{i + j}`). -/
@[ext]
structure DividedPowerTrunc (K : Type u) (q : ℕ) where
  coeff : Fin q → K

namespace DividedPowerTrunc

variable {K : Type u} [Field K] {q : ℕ}

instance : Zero (DividedPowerTrunc K q) := ⟨⟨0⟩⟩
instance : Add (DividedPowerTrunc K q) := ⟨fun a b ↦ ⟨a.coeff + b.coeff⟩⟩
instance : Neg (DividedPowerTrunc K q) := ⟨fun a ↦ ⟨-a.coeff⟩⟩
instance : Sub (DividedPowerTrunc K q) := ⟨fun a b ↦ ⟨a.coeff - b.coeff⟩⟩
instance : SMul K (DividedPowerTrunc K q) := ⟨fun c a ↦ ⟨c • a.coeff⟩⟩

instance : One (DividedPowerTrunc K q) :=
  ⟨⟨fun k ↦ if k.1 = 0 then 1 else 0⟩⟩

instance : Mul (DividedPowerTrunc K q) :=
  ⟨fun a b ↦ ⟨fun k ↦ ∑ i : Fin (k.1 + 1),
    (Nat.choose k.1 i.1 : K) * a.coeff ⟨i.1, by omega⟩ * b.coeff ⟨k.1 - i.1, by omega⟩⟩⟩

lemma mul_comm' (a b : DividedPowerTrunc K q) : a * b = b * a := by
  ext k
  change ∑ i : Fin (k.1 + 1),
      (Nat.choose k.1 i.1 : K) * a.coeff ⟨i.1, by omega⟩ * b.coeff ⟨k.1 - i.1, by omega⟩ =
    ∑ i : Fin (k.1 + 1),
      (Nat.choose k.1 i.1 : K) * b.coeff ⟨i.1, by omega⟩ * a.coeff ⟨k.1 - i.1, by omega⟩
  let eRev : Fin (k.1 + 1) ≃ Fin (k.1 + 1) :=
    { toFun := fun i ↦ ⟨k.1 - i.1, by omega⟩
      invFun := fun i ↦ ⟨k.1 - i.1, by omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
  refine Fintype.sum_equiv eRev _ _ fun i ↦ ?_
  have hch : Nat.choose k.1 (k.1 - i.1) = Nat.choose k.1 i.1 :=
    Nat.choose_symm (Nat.lt_succ_iff.mp i.2)
  have hsub : k.1 - (k.1 - i.1) = i.1 := Nat.sub_sub_self (Nat.lt_succ_iff.mp i.2)
  dsimp [eRev]
  rw [hch]
  have hfin : (⟨k.1 - (k.1 - i.1), by omega⟩ : Fin q) = ⟨i.1, by omega⟩ := Fin.ext hsub
  rw [hfin]; ring

lemma mul_assoc' (a b c : DividedPowerTrunc K q) : a * b * c = a * (b * c) := by
  ext k
  change ∑ m : Fin (k.1 + 1), (Nat.choose k.1 m.1 : K) *
      (∑ i : Fin (m.1 + 1), (Nat.choose m.1 i.1 : K) * a.coeff ⟨i.1, by omega⟩ *
        b.coeff ⟨m.1 - i.1, by omega⟩) * c.coeff ⟨k.1 - m.1, by omega⟩ =
    ∑ i : Fin (k.1 + 1), (Nat.choose k.1 i.1 : K) * a.coeff ⟨i.1, by omega⟩ *
      (∑ j : Fin (k.1 - i.1 + 1), (Nat.choose (k.1 - i.1) j.1 : K) *
        b.coeff ⟨j.1, by omega⟩ * c.coeff ⟨k.1 - i.1 - j.1, by omega⟩)
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  let S₁ := Σ m : Fin (k.1 + 1), Fin (m.1 + 1)
  let S₂ := Σ i : Fin (k.1 + 1), Fin (k.1 - i.1 + 1)
  let eSig : S₁ ≃ S₂ :=
    { toFun := fun ⟨m, i⟩ ↦
        ⟨⟨i.1, by have := m.2; have := i.2; omega⟩,
          ⟨m.1 - i.1, by dsimp; have := m.2; have := i.2; omega⟩⟩
      invFun := fun ⟨i, j⟩ ↦
        ⟨⟨i.1 + j.1, by have := i.2; have := j.2; omega⟩,
          ⟨i.1, by dsimp; have := i.2; have := j.2; omega⟩⟩
      left_inv := fun ⟨m, i⟩ ↦ Sigma.ext (Fin.ext (by dsimp; have := i.2; omega))
        ((Fin.heq_ext_iff (by dsimp; have := i.2; omega)).mpr (by dsimp))
      right_inv := fun ⟨i, j⟩ ↦ Sigma.ext (Fin.ext rfl)
        ((Fin.heq_ext_iff rfl).mpr (by dsimp; omega)) }
  let f₁ : S₁ → K := fun p ↦
    (Nat.choose k.1 p.1.1 : K) *
      ((Nat.choose p.1.1 p.2.1 : K) *
        a.coeff ⟨p.2.1, by have := p.1.2; have := p.2.2; have := k.2; omega⟩ *
        b.coeff ⟨p.1.1 - p.2.1, by have := p.1.2; have := k.2; omega⟩) *
      c.coeff ⟨k.1 - p.1.1, by have := k.2; omega⟩
  let f₂ : S₂ → K := fun p ↦
    (Nat.choose k.1 p.1.1 : K) * a.coeff ⟨p.1.1, by have := p.1.2; have := k.2; omega⟩ *
      ((Nat.choose (k.1 - p.1.1) p.2.1 : K) *
        b.coeff ⟨p.2.1, by have := p.2.2; have := k.2; omega⟩ *
        c.coeff ⟨k.1 - p.1.1 - p.2.1, by have := k.2; omega⟩)
  change (∑ m : Fin (k.1 + 1), ∑ i : Fin (m.1 + 1), f₁ ⟨m, i⟩) =
    ∑ i : Fin (k.1 + 1), ∑ j : Fin (k.1 - i.1 + 1), f₂ ⟨i, j⟩
  rw [← Fintype.sum_sigma, ← Fintype.sum_sigma]
  refine Fintype.sum_equiv eSig f₁ f₂ fun ⟨m, i⟩ ↦ ?_
  dsimp [f₁, f₂, eSig]
  have hch : Nat.choose k.1 m.1 * Nat.choose m.1 i.1 =
      Nat.choose k.1 i.1 * Nat.choose (k.1 - i.1) (m.1 - i.1) :=
    Nat.choose_mul (Nat.lt_succ_iff.mp i.2)
  have hchK : (Nat.choose k.1 m.1 : K) * (Nat.choose m.1 i.1 : K) =
      (Nat.choose k.1 i.1 : K) * (Nat.choose (k.1 - i.1) (m.1 - i.1) : K) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact congrArg (Nat.cast (R := K)) hch
  have hfin : (⟨k.1 - i.1 - (m.1 - i.1), by have := k.2; omega⟩ : Fin q) =
      ⟨k.1 - m.1, by have := k.2; omega⟩ :=
    Fin.ext (by dsimp; have := m.2; have := i.2; omega)
  rw [hfin]
  calc (Nat.choose k.1 m.1 : K) *
        ((Nat.choose m.1 i.1 : K) * a.coeff ⟨i.1, by omega⟩ * b.coeff ⟨m.1 - i.1, by omega⟩) *
        c.coeff ⟨k.1 - m.1, by omega⟩
      = ((Nat.choose k.1 m.1 : K) * (Nat.choose m.1 i.1 : K)) *
          a.coeff ⟨i.1, by omega⟩ * b.coeff ⟨m.1 - i.1, by omega⟩ *
          c.coeff ⟨k.1 - m.1, by omega⟩ := by ring
    _ = ((Nat.choose k.1 i.1 : K) * (Nat.choose (k.1 - i.1) (m.1 - i.1) : K)) *
          a.coeff ⟨i.1, by omega⟩ * b.coeff ⟨m.1 - i.1, by omega⟩ *
          c.coeff ⟨k.1 - m.1, by omega⟩ := by rw [hchK]
    _ = (Nat.choose k.1 i.1 : K) * a.coeff ⟨i.1, by omega⟩ *
          ((Nat.choose (k.1 - i.1) (m.1 - i.1) : K) * b.coeff ⟨m.1 - i.1, by omega⟩ *
            c.coeff ⟨k.1 - m.1, by omega⟩) := by ring

instance : CommRing (DividedPowerTrunc K q) where
  add_assoc a b c := by ext k; exact add_assoc _ _ _
  zero_add a := by ext k; exact zero_add _
  add_zero a := by ext k; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext k; exact neg_add_cancel _
  add_comm a b := by ext k; exact add_comm _ _
  sub_eq_add_neg a b := by ext k; exact sub_eq_add_neg _ _
  left_distrib a b c := by
    ext k
    change ∑ i : Fin (k.1 + 1), (Nat.choose k.1 i.1 : K) * a.coeff ⟨i.1, by omega⟩ *
        (b.coeff ⟨k.1 - i.1, by omega⟩ + c.coeff ⟨k.1 - i.1, by omega⟩) = _
    simp_rw [mul_add, Finset.sum_add_distrib]; rfl
  right_distrib a b c := by
    ext k
    change ∑ i : Fin (k.1 + 1), (Nat.choose k.1 i.1 : K) *
        (a.coeff ⟨i.1, by omega⟩ + b.coeff ⟨i.1, by omega⟩) * c.coeff ⟨k.1 - i.1, by omega⟩ = _
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]; rfl
  zero_mul a := by
    ext k
    change ∑ i : Fin (k.1 + 1), (Nat.choose k.1 i.1 : K) * (0 : K) * _ = 0
    simp
  mul_zero a := by
    ext k
    change ∑ i : Fin (k.1 + 1), (Nat.choose k.1 i.1 : K) * _ * (0 : K) = 0
    simp
  mul_assoc := mul_assoc'
  one_mul a := by
    ext k
    change ∑ i : Fin (k.1 + 1), (Nat.choose k.1 i.1 : K) *
      (if i.1 = 0 then (1 : K) else 0) * a.coeff ⟨k.1 - i.1, by omega⟩ = a.coeff k
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ k.1⟩ : Fin (k.1 + 1))]
    · simp
    · intro i _ hi; have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := by
    rw [mul_comm']
    ext k
    change ∑ i : Fin (k.1 + 1), (Nat.choose k.1 i.1 : K) *
      (if i.1 = 0 then (1 : K) else 0) * a.coeff ⟨k.1 - i.1, by omega⟩ = a.coeff k
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ k.1⟩ : Fin (k.1 + 1))]
    · simp
    · intro i _ hi; have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_comm := mul_comm'

/-- Standard divided-power basis element `e_i` of `Γ_K(y) / (y^[q])`. -/
def dpBasis (K : Type u) [Field K] (q : ℕ) (i : Fin q) : DividedPowerTrunc K q :=
  ⟨fun k ↦ if k = i then 1 else 0⟩

lemma dpBasis_mul (i j : Fin q) :
    dpBasis K q i * dpBasis K q j =
      if h : i.1 + j.1 < q then
        ((Nat.choose (i.1 + j.1) i.1 : ℕ) : K) • dpBasis K q ⟨i.1 + j.1, h⟩
      else 0 := by
  ext k
  change ∑ t : Fin (k.1 + 1), (Nat.choose k.1 t.1 : K) *
      (if (⟨t.1, by omega⟩ : Fin q) = i then 1 else 0) *
      (if (⟨k.1 - t.1, by omega⟩ : Fin q) = j then 1 else 0) = _
  split_ifs with hlt
  · by_cases hki : k.1 = i.1 + j.1
    · rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin (k.1 + 1))]
      · have hk_eq : k = ⟨i.1 + j.1, hlt⟩ := Fin.ext hki
        have hsub : (⟨k.1 - i.1, by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
        have hi_eq : (⟨i.1, by omega⟩ : Fin q) = i := Fin.ext rfl
        rw [hi_eq, hsub]
        simp only [↓reduceIte, mul_one, hk_eq]
        change (Nat.choose (i.1 + j.1) i.1 : K) =
          (Nat.choose (i.1 + j.1) i.1 : K) * (if (⟨i.1 + j.1, hlt⟩ : Fin q) = ⟨i.1 + j.1, hlt⟩
            then 1 else 0)
        simp
      · intro t _ hti
        have hne : (⟨t.1, by omega⟩ : Fin q) ≠ i := fun h ↦
          hti (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hk_ne : k ≠ ⟨i.1 + j.1, hlt⟩ := fun h ↦ hki (congrArg Fin.val h)
      have h0 : (∑ t : Fin (k.1 + 1), (Nat.choose k.1 t.1 : K) *
          (if (⟨t.1, by omega⟩ : Fin q) = i then 1 else 0) *
          (if (⟨k.1 - t.1, by omega⟩ : Fin q) = j then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        by_cases ht : (⟨t.1, by omega⟩ : Fin q) = i
        · have ht_val : t.1 = i.1 := by simpa using congrArg Fin.val ht
          have hne : (⟨k.1 - t.1, by omega⟩ : Fin q) ≠ j := fun h ↦ by
            have hv : k.1 - t.1 = j.1 := by simpa using congrArg Fin.val h
            have htk : t.1 ≤ k.1 := Nat.lt_succ_iff.mp t.2
            omega
          simp [hne]
        · simp [ht]
      rw [h0]
      change (0 : K) = (Nat.choose (i.1 + j.1) i.1 : K) * (if k = ⟨i.1 + j.1, hlt⟩ then 1 else 0)
      simp [hk_ne]
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases ht : (⟨t.1, by omega⟩ : Fin q) = i
    · have ht_val : t.1 = i.1 := by simpa using congrArg Fin.val ht
      have hne : (⟨k.1 - t.1, by omega⟩ : Fin q) ≠ j := fun h ↦ by
        have hv : k.1 - t.1 = j.1 := by simpa using congrArg Fin.val h
        have htk : t.1 ≤ k.1 := Nat.lt_succ_iff.mp t.2
        have hkq : k.1 < q := k.2
        omega
      simp [hne]
    · simp [ht]

lemma dpBasis_pow (i : Fin q) (k : ℕ) :
    dpBasis K q i ^ k =
      if h : k * i.1 < q then
        (((k * i.1).factorial / i.1.factorial ^ k : ℕ) : K) • dpBasis K q ⟨k * i.1, h⟩
      else 0 := by
  induction k with
  | zero =>
    have h0q : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
    rw [pow_zero]
    simp only [zero_mul, h0q, ↓reduceDIte, Nat.factorial_zero, pow_zero, Nat.div_one, Nat.cast_one]
    ext t
    change (if t.1 = 0 then (1 : K) else 0) = 1 * (if t = ⟨0, h0q⟩ then (1 : K) else 0)
    by_cases ht : t.1 = 0
    · have : t = ⟨0, h0q⟩ := Fin.ext ht
      simp [this]
    · have : t ≠ ⟨0, h0q⟩ := fun h ↦ ht (congrArg Fin.val h)
      simp [ht, this]
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases hk : k * i.1 < q
    · simp only [hk, ↓reduceDIte]
      have hsmul_mul : ∀ (c : K) (a b : DividedPowerTrunc K q),
          (c • a) * b = c • (a * b) := fun c a b ↦ by
        ext t
        change ∑ r : Fin (t.1 + 1), (Nat.choose t.1 r.1 : K) *
            (c * a.coeff ⟨r.1, by omega⟩) * b.coeff ⟨t.1 - r.1, by omega⟩ =
          c * ∑ r : Fin (t.1 + 1), (Nat.choose t.1 r.1 : K) *
            a.coeff ⟨r.1, by omega⟩ * b.coeff ⟨t.1 - r.1, by omega⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsmul_mul, dpBasis_mul]
      have hmul_eq : k * i.1 + i.1 = (k + 1) * i.1 := by ring
      by_cases hk1 : (k + 1) * i.1 < q
      · have hlt : k * i.1 + i.1 < q := by omega
        simp only [hlt, hk1, ↓reduceDIte]
        have hfin : (⟨k * i.1 + i.1, hlt⟩ : Fin q) = ⟨(k + 1) * i.1, hk1⟩ := Fin.ext hmul_eq
        rw [hfin]
        have hsmul_smul : ∀ (c₁ c₂ : K) (a : DividedPowerTrunc K q),
            c₁ • (c₂ • a) = (c₁ * c₂) • a := fun c₁ c₂ a ↦ by
          ext t; exact (mul_smul c₁ c₂ (a.coeff t)).symm
        rw [hsmul_smul]
        congr 1
        have hnat : ((k * i.1).factorial / i.1.factorial ^ k) *
            Nat.choose (k * i.1 + i.1) (k * i.1) =
            ((k + 1) * i.1).factorial / i.1.factorial ^ (k + 1) := by
          have hd1 := pow_factorial_dvd_mul_factorial k i.1
          have hd2 := pow_factorial_dvd_mul_factorial (k + 1) i.1
          have hpos : 0 < i.1.factorial ^ (k + 1) := pow_pos (Nat.factorial_pos _) _
          have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (k * i.1) i.1)
          rw [Nat.add_sub_cancel_left] at hch
          apply Nat.eq_of_mul_eq_mul_right hpos
          rw [Nat.div_mul_cancel hd2]
          calc ((k * i.1).factorial / i.1.factorial ^ k) *
                Nat.choose (k * i.1 + i.1) (k * i.1) * i.1.factorial ^ (k + 1)
              = (((k * i.1).factorial / i.1.factorial ^ k) * i.1.factorial ^ k) *
                  (Nat.choose (k * i.1 + i.1) (k * i.1) * i.1.factorial) := by
                rw [pow_succ]; ring
            _ = (k * i.1).factorial * (Nat.choose (k * i.1 + i.1) (k * i.1) * i.1.factorial) := by
                rw [Nat.div_mul_cancel hd1]
            _ = Nat.choose (k * i.1 + i.1) (k * i.1) * (k * i.1).factorial * i.1.factorial := by
                ring
            _ = (k * i.1 + i.1).factorial := hch
            _ = ((k + 1) * i.1).factorial := by rw [hmul_eq]
        rw [← Nat.cast_mul]
        exact congrArg (Nat.cast (R := K)) hnat
      · have hnot : ¬ k * i.1 + i.1 < q := by omega
        simp only [hnot, hk1, ↓reduceDIte]
        ext t; change _ * (0 : K) = 0; simp
    · have hk1 : ¬ (k + 1) * i.1 < q := by
        have : k * i.1 ≤ (k + 1) * i.1 := Nat.mul_le_mul_right i.1 (Nat.le_succ k)
        omega
      simp only [hk, hk1, ↓reduceDIte, zero_mul]

/-- **Height-`∞` Frobenius collapse (`F_{G_∞} = 0`)**
(`results/half-spin-oddp-two-layer-symmetry.md` Prop. 2.1(3)): in the truncated divided-power dual
algebra `Γ_K(y) / (y^[q])` over any char-`p` field `K`, every positive-degree generator satisfies
`e_n ^ p = 0`. -/
theorem dividedPower_basis_pow_prime_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    {q : ℕ} (i : Fin q) (hi : 1 ≤ i.1) :
    dpBasis K q i ^ p = 0 := by
  rw [dpBasis_pow]
  split_ifs with hlt
  · have hdvd : p ∣ (p * i.1).factorial / i.1.factorial ^ p :=
      ((padicValNat_prime_mul_factorial_div_pow p i.1).2 hi).2
    have hzero : (((p * i.1).factorial / i.1.factorial ^ p : ℕ) : K) = 0 :=
      (CharP.cast_eq_zero_iff K p _).mpr hdvd
    rw [hzero]
    ext t; change (0 : K) * _ = 0; simp
  · rfl

end DividedPowerTrunc

end Layer2HeightInftyLegendre

/-! ### 3. Universal `N = 1` Foil on `T^p(J_p)`: Lie Derivation Parity Failure (Target 1) -/

section UniversalN1TruncSymLieFoil

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Coordinate-free Lie derivation `symDeriv D` on `SymmetricAlgebra K M` induced by
`D : Module.End K M` via `TrivSqZeroExt`. -/
noncomputable def symDeriv (D : Module.End K M) :
    Derivation K (SymmetricAlgebra K M) (SymmetricAlgebra K M) :=
  let A := SymmetricAlgebra K M
  let liftF : A →ₐ[K] TrivSqZeroExt A A :=
    SymmetricAlgebra.lift (R := K)
      (((TrivSqZeroExt.inlAlgHom K A A).toLinearMap.comp (SymmetricAlgebra.ι K M)) +
        (((TrivSqZeroExt.inrHom A A).restrictScalars K).comp ((SymmetricAlgebra.ι K M).comp D)))
  have hfst : ∀ x : A, TrivSqZeroExt.fst (liftF x) = x := by
    have hcomp : (TrivSqZeroExt.fstHom K A A).comp liftF = AlgHom.id K A := by
      apply SymmetricAlgebra.algHom_ext; apply LinearMap.ext; intro v
      simp [liftF]; rfl
    intro x; exact AlgHom.congr_fun hcomp x
  { toLinearMap := ((TrivSqZeroExt.sndHom A A).restrictScalars K).comp liftF.toLinearMap
    map_one_eq_zero' := by simp
    leibniz' := fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
        map_mul, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, hfst, smul_eq_mul,
        op_smul_eq_mul, mul_comm] }

@[simp]
lemma symDeriv_ι (D : Module.End K M) (v : M) :
    symDeriv D (SymmetricAlgebra.ι K M v) = SymmetricAlgebra.ι K M (D v) := by
  simp [symDeriv]

private lemma trivSqZeroExt_add_pow {A : Type*} [CommRing A] (a b : A) (n : ℕ) :
    (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : TrivSqZeroExt A A) ^ n =
      TrivSqZeroExt.inl (a ^ n) + TrivSqZeroExt.inr (n • (a ^ (n - 1) * b)) := by
  induction n with
  | zero => simp [TrivSqZeroExt.inl_one]
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp [pow_succ]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, Nat.add_sub_cancel, smul_eq_mul, op_smul_eq_mul]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- Coordinate-free Lie derivation `truncAlgDeriv p D` on `TruncAlg K p M` induced by
`D : Module.End K M` over any field `K` of characteristic `p`. -/
noncomputable def truncAlgDeriv (p : ℕ) [Fact p.Prime] [CharP K p] (D : Module.End K M) :
    Derivation K (TruncAlg K p M) (TruncAlg K p M) :=
  let A := TruncAlg K p M
  let f : M →ₗ[K] TrivSqZeroExt A A :=
    ((TrivSqZeroExt.inlAlgHom K A A).toLinearMap.comp (TruncAlg.ι K p M)) +
      (((TrivSqZeroExt.inrHom A A).restrictScalars K).comp ((TruncAlg.ι K p M).comp D))
  have hf : ∀ v : M, f v ^ p = 0 := fun v ↦ by
    change (TrivSqZeroExt.inl (TruncAlg.ι K p M v) +
      TrivSqZeroExt.inr (TruncAlg.ι K p M (D v))) ^ p = 0
    rw [trivSqZeroExt_add_pow, TruncAlg.ι_pow_p,
      show p • (TruncAlg.ι K p M v ^ (p - 1) * TruncAlg.ι K p M (D v)) = 0 by
        rw [nsmul_eq_mul, ← map_natCast (algebraMap K (TruncAlg K p M)),
          CharP.cast_eq_zero K p, map_zero, zero_mul]]
    simp
  let liftF : A →ₐ[K] TrivSqZeroExt A A := TruncAlg.lift f hf
  have hfst : ∀ x : A, TrivSqZeroExt.fst (liftF x) = x := by
    have hcomp : (TrivSqZeroExt.fstHom K A A).comp liftF = AlgHom.id K A := by
      apply TruncAlg.algHom_ext; intro v
      simp [liftF, f]; rfl
    intro x; exact AlgHom.congr_fun hcomp x
  { toLinearMap := ((TrivSqZeroExt.sndHom A A).restrictScalars K).comp liftF.toLinearMap
    map_one_eq_zero' := by simp
    leibniz' := fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
        map_mul, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, hfst, smul_eq_mul,
        op_smul_eq_mul, mul_comm] }

@[simp]
lemma truncAlgDeriv_ι (p : ℕ) [Fact p.Prime] [CharP K p] (D : Module.End K M) (v : M) :
    truncAlgDeriv p D (TruncAlg.ι K p M v) = TruncAlg.ι K p M (D v) := by
  simp [truncAlgDeriv]

lemma truncAlgDeriv_mkₐ (p : ℕ) [Fact p.Prime] [CharP K p] (D : Module.End K M)
    (x : SymmetricAlgebra K M) :
    truncAlgDeriv p D (TruncAlg.mkₐ K p M x) = TruncAlg.mkₐ K p M (symDeriv D x) := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | ι v =>
    change truncAlgDeriv p D (TruncAlg.ι K p M v) =
      TruncAlg.mkₐ K p M (symDeriv D (SymmetricAlgebra.ι K M v))
    rw [truncAlgDeriv_ι, symDeriv_ι]; rfl
  | mul a b ha hb =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

lemma truncAlgDeriv_mem_truncSym (p : ℕ) [Fact p.Prime] [CharP K p] (D : Module.End K M)
    {a : ℕ} {x : TruncAlg K p M} (hx : x ∈ TruncSym K p M a) :
    truncAlgDeriv p D x ∈ TruncSym K p M a := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Submodule.zero_mem _
  | add _ _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | mem_mul _ hm _ _ hy ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, truncAlgDeriv_ι]
    refine Submodule.add_mem _ ?_ ?_
    · rw [Nat.succ_eq_add_one, add_comm]
      exact TruncSym.mul_mem (TruncSym.ι_mem v) ih
    · rw [Nat.succ_eq_add_one, add_comm, mul_comm]
      exact TruncSym.mul_mem (TruncSym.ι_mem (D v)) hy

/-- Degree-`a` Lie derivation `truncSymDeriv p a D : Module.End K (TruncSym K p M a)`. -/
noncomputable def truncSymDeriv (p a : ℕ) [Fact p.Prime] [CharP K p] (D : Module.End K M) :
    Module.End K (TruncSym K p M a) where
  toFun x := ⟨truncAlgDeriv p D x.1, truncAlgDeriv_mem_truncSym p D x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext ((truncAlgDeriv p D).toLinearMap.map_smul c x.1)

/-- Iterated Leibniz formula for any derivation `δ` on a commutative `R`-algebra `A`. -/
lemma derivation_pow_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) :
    ∀ (n : ℕ) (u v : A),
      (δ.toLinearMap ^ n) (u * v) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n - k)) v) := by
  intro n
  induction n with
  | zero => intro u v; simp
  | succ n ih =>
    intro u v
    rw [pow_succ', Module.End.mul_apply, ih u v, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        δ.toLinearMap ((Nat.choose n k) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n - k)) v)) =
          (Nat.choose n k) • ((δ.toLinearMap ^ (k + 1)) u * (δ.toLinearMap ^ (n - k)) v) +
          (Nat.choose n k) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n - k + 1)) v) := by
      intro k _
      rw [map_nsmul]
      change (Nat.choose n k) • δ ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n - k)) v) = _
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add, add_comm]
      congr 2
      · rw [pow_succ', Module.End.mul_apply, mul_comm]; rfl
      · rw [pow_succ', Module.End.mul_apply]; rfl
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hshift : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k) • ((δ.toLinearMap ^ (k + 1)) u * (δ.toLinearMap ^ (n - k)) v) =
        ∑ k ∈ Finset.range (n + 2),
          (if 0 < k then Nat.choose n (k - 1) else 0) •
            ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n + 1 - k)) v) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [lt_irrefl, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    have hkeep : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k) • ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n - k + 1)) v) =
        ∑ k ∈ Finset.range (n + 2),
          (if k ≤ n then Nat.choose n k else 0) •
            ((δ.toLinearMap ^ k) u * (δ.toLinearMap ^ (n + 1 - k)) v) := by
      symm
      rw [Finset.sum_range_succ]
      have hnot : ¬ n + 1 ≤ n := by omega
      simp only [hnot, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [hkn, ↓reduceIte]
      rw [show n + 1 - k = n - k + 1 by omega]
    rw [hshift, hkeep, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← add_smul]
    congr 1
    have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hkn : k' + 1 ≤ n
      · simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, hkn]
        rw [Nat.choose_succ_succ]
      · have hk'n : k' = n := by omega
        subst hk'n
        simp [Nat.choose_self]

private lemma prime_not_dvd_factorial {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m < p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero => intro hd; exact hp.not_dvd_one hd
  | succ m ihm =>
    intro hd
    rw [Nat.factorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm h1
    · exact ihm (by omega) h2

private lemma prime_dvd_choose_self {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ Nat.choose p k := by
  have hmul := Nat.choose_mul_factorial_mul_factorial hkp.le
  have hdvd : p ∣ Nat.choose p k * k.factorial * (p - k).factorial := by
    rw [hmul]; exact Nat.dvd_factorial hp.pos le_rfl
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h11 | h12
    · exact h11
    · exact absurd h12 (prime_not_dvd_factorial hp hkp)
  · exact absurd h2 (prime_not_dvd_factorial hp (by omega))

private lemma monoid_pow_eq_pow_pred_mul {α : Type*} [Monoid α] (f : α) {n : ℕ} (hn : 1 ≤ n) :
    f ^ n = f ^ (n - 1) * f := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]

/-- In characteristic `p`, if `D ^ p = 0` then `(truncAlgDeriv p D) ^ p = 0` (so `truncSymDeriv`
is a genuine `K[D]/(D^p)`-module action). -/
theorem truncAlgDeriv_pow_prime_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    {D : Module.End K M} (hD : D ^ p = 0) :
    (truncAlgDeriv p D).toLinearMap ^ p = 0 := by
  have hp : p.Prime := Fact.out
  have hmul : ∀ u v : TruncAlg K p M,
      ((truncAlgDeriv p D).toLinearMap ^ p) (u * v) =
        ((truncAlgDeriv p D).toLinearMap ^ p) u * v +
          u * ((truncAlgDeriv p D).toLinearMap ^ p) v := fun u v ↦ by
    rw [derivation_pow_mul (truncAlgDeriv p D) p u v, Finset.sum_range_succ]
    have hrange : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    have hsum0 : ∑ k ∈ Finset.range p,
        (Nat.choose p k) • (((truncAlgDeriv p D).toLinearMap ^ k) u *
          ((truncAlgDeriv p D).toLinearMap ^ (p - k)) v) =
        u * ((truncAlgDeriv p D).toLinearMap ^ p) v := by
      have hmid : ∑ k ∈ Finset.range (p - 1),
          (Nat.choose p (k + 1)) • (((truncAlgDeriv p D).toLinearMap ^ (k + 1)) u *
            ((truncAlgDeriv p D).toLinearMap ^ (p - (k + 1))) v) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkp : k + 1 < p := by have := Finset.mem_range.mp hk; omega
        have hdvd : p ∣ Nat.choose p (k + 1) := prime_dvd_choose_self hp (by omega) hkp
        rw [nsmul_eq_mul, ← map_natCast (algebraMap K (TruncAlg K p M)),
          (CharP.cast_eq_zero_iff K p _).mpr hdvd, map_zero, zero_mul]
      conv_lhs => arg 1; rw [hrange]
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_smul, pow_zero, Module.End.one_apply, Nat.sub_zero]
      rw [hmid, zero_add]
    rw [hsum0]
    simp [Nat.choose_self, add_comm]
  have hι : ∀ (k : ℕ) (v : M),
      ((truncAlgDeriv p D).toLinearMap ^ k) (TruncAlg.ι K p M v) =
        TruncAlg.ι K p M ((D ^ k) v) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      exact truncAlgDeriv_ι p D ((D ^ k) v)
  apply LinearMap.ext; intro z
  induction z using TruncAlg.induction with
  | algebraMap r =>
    rw [monoid_pow_eq_pow_pred_mul _ hp.one_le, Module.End.mul_apply]
    change ((truncAlgDeriv p D).toLinearMap ^ (p - 1))
      (truncAlgDeriv p D (algebraMap K (TruncAlg K p M) r)) = 0
    rw [Derivation.map_algebraMap, map_zero]
  | ι v => rw [hι p v, hD, LinearMap.zero_apply, map_zero]; rfl
  | mul a b ha hb => rw [hmul, ha, hb]; simp
  | add a b ha hb => rw [map_add, ha, hb]; simp

theorem truncSymDeriv_pow_prime_eq_zero (p a : ℕ) [Fact p.Prime] [CharP K p]
    {D : Module.End K M} (hD : D ^ p = 0) :
    truncSymDeriv p a D ^ p = 0 := by
  have hpow : ∀ (k : ℕ) (x : TruncSym K p M a),
      ((truncSymDeriv p a D ^ k) x : TruncAlg K p M) =
        ((truncAlgDeriv p D).toLinearMap ^ k) x.1 := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change truncAlgDeriv p D ((truncSymDeriv p a D ^ k) x).1 = _
      rw [ih]; rfl
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [hpow p x, truncAlgDeriv_pow_prime_eq_zero p hD]; rfl

/-- **General bottom-layer witness lemma** (`results/half-spin-oddp-two-layer-symmetry.md`
Target 1(c)): for any finite-dimensional `V`, any `N : Module.End K V`, any `k ≥ 1`, and any
`v : V` satisfying `(N ^ k) v = 0` and `(N ^ (k - 1)) v ∉ LinearMap.range (N ^ k)`, we have
`1 ≤ blockCount (1 + N) k`. -/
theorem blockCount_pos_of_witness {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {N : Module.End K V} {k : ℕ} (hk : 1 ≤ k) {v : V}
    (hkill : (N ^ k) v = 0) (hnot : (N ^ (k - 1)) v ∉ LinearMap.range (N ^ k)) :
    1 ≤ blockCount (1 + N) k := by
  have hmem : (N ^ (k - 1)) v ∈ layerNum N k := by
    refine ⟨?_, ⟨v, rfl⟩⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hk, hkill]
  have hne : (Submodule.Quotient.mk ⟨(N ^ (k - 1)) v, hmem⟩ : BottomLayer N k) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    exact hnot h0.2
  have hnt : Nontrivial (BottomLayer N k) := ⟨⟨_, 0, hne⟩⟩
  have hpos : 0 < finrank K (BottomLayer N k) := Module.finrank_pos
  have hbl := finrank_bottomLayer_eq_blockCount (1 + N) hk
  rw [add_sub_cancel_left] at hbl
  omega

/-- Forward Jordan shift `e_i ↦ e_{i + 1}` (`e_{p - 1} ↦ 0`) on `Fin p → K`. -/
def shiftUp (K : Type*) [Field K] (p : ℕ) : Module.End K (Fin p → K) where
  toFun v i := if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0
  map_add' _ _ := by funext i; dsimp; split_ifs <;> simp
  map_smul' _ _ := by funext i; dsimp; split_ifs <;> simp

lemma shiftUp_single (p : ℕ) (i : Fin p) :
    shiftUp K p (Pi.single (M := fun _ : Fin p ↦ K) i 1) =
      if h : i.1 + 1 < p then Pi.single (M := fun _ : Fin p ↦ K) ⟨i.1 + 1, h⟩ 1 else 0 := by
  funext j
  dsimp [shiftUp]
  split_ifs with hj1 hi1
  · by_cases hEq : j.1 - 1 = i.1
    · have hj_eq : j = ⟨i.1 + 1, hi1⟩ := Fin.ext (by dsimp; omega)
      simp [hj_eq]
    · have hj_ne : j ≠ ⟨i.1 + 1, hi1⟩ := fun h ↦
        hEq (by have := congrArg Fin.val h; dsimp at this; omega)
      have h1 : (⟨j.1 - 1, by omega⟩ : Fin p) ≠ i := fun h ↦
        hEq (by simpa using congrArg Fin.val h)
      simp [hj_ne, h1]
  · have h1 : (⟨j.1 - 1, by omega⟩ : Fin p) ≠ i := fun h ↦ by
      have hv : j.1 - 1 = i.1 := by simpa using congrArg Fin.val h
      have hj2 := j.2
      omega
    simp [h1]
  · rename_i hi1'
    have hj_ne : j ≠ ⟨i.1 + 1, hi1'⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hj_ne]
  · rfl

/-- Polynomial shift derivation `δ(X_i) = X_{i+1}` (`δ(X_{p-1}) = 0`) on
`MvPolynomial (Fin p) R`. -/
noncomputable def shiftUpDeriv (R : Type*) [CommRing R] (p : ℕ) :
    Derivation R (MvPolynomial (Fin p) R) (MvPolynomial (Fin p) R) :=
  MvPolynomial.mkDerivation R (fun i : Fin p ↦
    if h : i.1 + 1 < p then MvPolynomial.X ⟨i.1 + 1, h⟩ else 0)

private lemma shiftUpDeriv_pow_X_zero {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (k : ℕ) :
    ((shiftUpDeriv R p).toLinearMap ^ k) (MvPolynomial.X ⟨0, hp⟩) =
      if h : k < p then MvPolynomial.X ⟨k, h⟩ else 0 := by
  induction k with
  | zero => simp [hp]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    split_ifs with h1 h2
    · change shiftUpDeriv R p (MvPolynomial.X ⟨k, h1⟩) = MvPolynomial.X ⟨k + 1, h2⟩
      simp [shiftUpDeriv, h2]
    · change shiftUpDeriv R p (MvPolynomial.X ⟨k, h1⟩) = 0
      simp [shiftUpDeriv, h2]
    · omega
    · simp

/-- `m`-fold multinomial Leibniz expansion for `(δ ^ n) (x ^ m)` on any commutative `R`-algebra. -/
private lemma derivation_pow_self_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) :
    ∀ (m n : ℕ) (x : A),
      (δ.toLinearMap ^ n) (x ^ m) =
        ∑ a ∈ (Fintype.piFinset (fun _ : Fin m ↦ Finset.range (n + 1))).filter
            (fun a ↦ ∑ t : Fin m, a t = n),
          (n.factorial / ∏ t : Fin m, (a t).factorial) •
            ∏ t : Fin m, (δ.toLinearMap ^ (a t)) x := by
  intro m
  induction m with
  | zero =>
    intro n x
    cases n with
    | zero =>
      have huniq : (Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range 1)).filter
          (fun a ↦ ∑ t : Fin 0, a t = 0) = {Fin.elim0} := by
        ext a; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro _; funext t; exact Fin.elim0 t
        · rintro rfl; exact ⟨fun t ↦ Fin.elim0 t, rfl⟩
      rw [huniq]; simp
    | succ n =>
      have hemp : (Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range (n + 2))).filter
          (fun a ↦ ∑ t : Fin 0, a t = n + 1) = ∅ := by
        ext a; simp
      rw [hemp, Finset.sum_empty, pow_zero, pow_succ, Module.End.mul_apply]
      change (δ.toLinearMap ^ n) (δ 1) = 0
      rw [Derivation.map_one_eq_zero, map_zero]
  | succ m ih =>
    intro n x
    rw [pow_succ', derivation_pow_mul δ n x (x ^ m)]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose n k) • ((δ.toLinearMap ^ k) x * (δ.toLinearMap ^ (n - k)) (x ^ m)) =
        ∑ b ∈ (Fintype.piFinset (fun _ : Fin m ↦ Finset.range (n - k + 1))).filter
            (fun b ↦ ∑ t : Fin m, b t = n - k),
          (n.factorial / (k.factorial * ∏ t : Fin m, (b t).factorial)) •
            ((δ.toLinearMap ^ k) x * ∏ t : Fin m, (δ.toLinearMap ^ (b t)) x) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ih (n - k) x, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbsum : ∑ t : Fin m, b t = n - k := (Finset.mem_filter.mp hb).2
      rw [mul_smul_comm, smul_smul]
      congr 1
      have hdvd_b : (∏ t : Fin m, (b t).factorial) ∣ (n - k).factorial := by
        have hgen : ∀ (l : ℕ) (f : Fin l → ℕ),
            (∏ t : Fin l, (f t).factorial) ∣ (∑ t : Fin l, f t).factorial := fun l ↦ by
          induction l with
          | zero => intro _; simp
          | succ l ihl =>
            intro f
            rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
            exact dvd_trans (Nat.mul_dvd_mul_left _ (ihl _))
              (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
        rw [← hbsum]; exact hgen m b
      have hpos : 0 < k.factorial * ∏ t : Fin m, (b t).factorial :=
        Nat.mul_pos (Nat.factorial_pos k) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
      have hch := Nat.choose_mul_factorial_mul_factorial hkn
      have hdvd_all : (k.factorial * ∏ t : Fin m, (b t).factorial) ∣ n.factorial := by
        rw [← hch]
        exact dvd_trans (Nat.mul_dvd_mul_left k.factorial hdvd_b)
          (by rw [mul_assoc]; exact dvd_mul_left _ _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [Nat.div_mul_cancel hdvd_all]
      calc Nat.choose n k * ((n - k).factorial / ∏ t : Fin m, (b t).factorial) *
            (k.factorial * ∏ t : Fin m, (b t).factorial)
          = Nat.choose n k * k.factorial *
              (((n - k).factorial / ∏ t : Fin m, (b t).factorial) *
                ∏ t : Fin m, (b t).factorial) := by ring
        _ = Nat.choose n k * k.factorial * (n - k).factorial := by
              rw [Nat.div_mul_cancel hdvd_b]
        _ = n.factorial := hch
    rw [Finset.sum_congr rfl hsplit]
    let S := (Fintype.piFinset (fun _ : Fin (m + 1) ↦ Finset.range (n + 1))).filter
      (fun a ↦ ∑ t : Fin (m + 1), a t = n)
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (n + 1)) (g := fun a ↦ a 0)
      (fun a ha ↦ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) 0)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.sum_bij (fun b _ ↦ Fin.cons k b) ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_filter]
      have hbsum : ∑ t : Fin m, b t = n - k := (Finset.mem_filter.mp hb).2
      refine ⟨⟨Fintype.mem_piFinset.mpr fun t ↦ Fin.cases hk (fun j ↦ by
        have hj := Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hb).1) j)
        simpa using Finset.mem_range.mpr (show b j < n + 1 by omega)) t, ?_⟩, rfl⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      omega
    · intro b₁ _ b₂ _ hEq
      funext j
      have := congrFun hEq j.succ
      simpa using this
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_filter] at ha
      refine ⟨Fin.tail a, ?_, ?_⟩
      · rw [Finset.mem_filter]
        have hsum := ha.1.2
        rw [Fin.sum_univ_succ, ha.2] at hsum
        refine ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_, ?_⟩
        · have hjle : a j.succ ≤ ∑ t : Fin m, a t.succ :=
            Finset.single_le_sum (f := fun t : Fin m ↦ a t.succ)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          dsimp [Fin.tail]; omega
        · dsimp [Fin.tail]; omega
      · funext t; refine Fin.cases ?_ (fun _ ↦ rfl) t
        simp [ha.2]
    · intro b _
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp

/-- **Exact derivation identity in `S^p(J_p)`** (`results/half-spin-oddp-two-layer-symmetry.md`
Theorem 3.1(2) Step 2): for every prime `p` and char-`p` field `K`,
`δ^(p - 1)(X_0^(p - 1) * X_1) = -X_1 ^ p` in `MvPolynomial (Fin p) K`. -/
theorem mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow (p : ℕ) [Fact p.Prime] [CharP K p] :
    ((shiftUpDeriv K p).toLinearMap ^ (p - 1))
      (MvPolynomial.X ⟨0, (Fact.out : p.Prime).pos⟩ ^ (p - 1) *
        MvPolynomial.X ⟨1, (Fact.out : p.Prime).one_lt⟩) =
      -MvPolynomial.X ⟨1, (Fact.out : p.Prime).one_lt⟩ ^ p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hp_gt1 : 1 < p := hp.one_lt
  have hZ_lhs : ((shiftUpDeriv ℤ p).toLinearMap ^ p)
      (MvPolynomial.X ⟨0, hp_pos⟩ ^ p) =
      p • ((shiftUpDeriv ℤ p).toLinearMap ^ (p - 1))
        (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩) := by
    rw [monoid_pow_eq_pow_pred_mul _ hp.one_le, Module.End.mul_apply]
    change ((shiftUpDeriv ℤ p).toLinearMap ^ (p - 1))
      (shiftUpDeriv ℤ p (MvPolynomial.X ⟨0, hp_pos⟩ ^ p)) = _
    rw [Derivation.leibniz_pow, smul_eq_mul, map_nsmul]
    congr 2
    simp [shiftUpDeriv, hp_gt1]
  have hZ_rhs := derivation_pow_self_pow (shiftUpDeriv ℤ p) p p (MvPolynomial.X ⟨0, hp_pos⟩)
  let Slt := (Fintype.piFinset (fun _ : Fin p ↦ Finset.range p)).filter
    (fun a ↦ ∑ t : Fin p, a t = p)
  have hZ_filter : ∑ a ∈ (Fintype.piFinset (fun _ : Fin p ↦ Finset.range (p + 1))).filter
        (fun a ↦ ∑ t : Fin p, a t = p),
      (p.factorial / ∏ t : Fin p, (a t).factorial) •
        ∏ t : Fin p, ((shiftUpDeriv ℤ p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩) =
      p • ∑ a ∈ Slt, ((p - 1).factorial / ∏ t : Fin p, (a t).factorial) •
        ∏ t : Fin p, ((shiftUpDeriv ℤ p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩) := by
    have hsub : Slt ⊆ (Fintype.piFinset (fun _ : Fin p ↦ Finset.range (p + 1))).filter
        (fun a ↦ ∑ t : Fin p, a t = p) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr ?_, ha.2⟩
      have := Finset.mem_range.mp ((Fintype.mem_piFinset.mp ha.1) t)
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [smul_smul]
      congr 1
      have hlt_a : ∀ t : Fin p, a t < p := fun t ↦
        Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) t)
      have hndvd_fac : ∀ m : ℕ, m < p → ¬ p ∣ m.factorial := fun m ↦ by
        induction m with
        | zero => intro _ hd; exact hp.not_dvd_one hd
        | succ m ihm =>
          intro hlt hd
          rw [Nat.factorial_succ] at hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hlt h1
          · exact ihm (by omega) h2
      have hcop : Nat.Coprime p (∏ t : Fin p, (a t).factorial) := by
        refine Nat.Coprime.prod_right fun t _ ↦ ?_
        exact hp.coprime_iff_not_dvd.mpr (hndvd_fac (a t) (hlt_a t))
      have hdvd_p : (∏ t : Fin p, (a t).factorial) ∣ p.factorial := by
        have hgen : ∀ (l : ℕ) (f : Fin l → ℕ),
            (∏ t : Fin l, (f t).factorial) ∣ (∑ t : Fin l, f t).factorial := fun l ↦ by
          induction l with
          | zero => intro _; simp
          | succ l ihl =>
            intro f
            rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
            exact dvd_trans (Nat.mul_dvd_mul_left _ (ihl _))
              (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
        have h1 := hgen p a
        rwa [(Finset.mem_filter.mp ha).2] at h1
      have hdvd_pm1 : (∏ t : Fin p, (a t).factorial) ∣ (p - 1).factorial := by
        have hp_fac : p.factorial = p * (p - 1).factorial :=
          (Nat.mul_factorial_pred hp.ne_zero).symm
        rw [hp_fac] at hdvd_p
        exact hcop.symm.dvd_of_dvd_mul_left hdvd_p
      have hpos : 0 < ∏ t : Fin p, (a t).factorial :=
        Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [Nat.div_mul_cancel hdvd_p, mul_assoc, Nat.div_mul_cancel hdvd_pm1]
      exact (Nat.mul_factorial_pred hp.ne_zero).symm
    · intro a ha hnot
      have hex : ∃ t : Fin p, p ≤ a t := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr (hall t),
            (Finset.mem_filter.mp ha).2⟩)
      obtain ⟨t, ht⟩ := hex
      have hzero : ((shiftUpDeriv ℤ p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩) = 0 := by
        rw [shiftUpDeriv_pow_X_zero hp_pos]; simp [show ¬ a t < p by omega]
      have hprod0 : (∏ s : Fin p,
          ((shiftUpDeriv ℤ p).toLinearMap ^ (a s)) (MvPolynomial.X ⟨0, hp_pos⟩)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) hzero
      rw [hprod0, smul_zero]
  have hZ_eq : ((shiftUpDeriv ℤ p).toLinearMap ^ (p - 1))
      (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩) =
      ∑ a ∈ Slt, ((p - 1).factorial / ∏ t : Fin p, (a t).factorial) •
        ∏ t : Fin p, ((shiftUpDeriv ℤ p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩) := by
    have hmul : p • ((shiftUpDeriv ℤ p).toLinearMap ^ (p - 1))
        (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩) =
      p • ∑ a ∈ Slt, ((p - 1).factorial / ∏ t : Fin p, (a t).factorial) •
        ∏ t : Fin p, ((shiftUpDeriv ℤ p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩) := by
      rw [← hZ_lhs, hZ_rhs, hZ_filter]
    ext d
    have hd := congrArg (fun f : MvPolynomial (Fin p) ℤ ↦ f.coeff d) hmul
    rw [nsmul_eq_mul, nsmul_eq_mul, ← map_natCast (MvPolynomial.C : ℤ →+* _),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hd
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hd
  have hmap_deriv : ∀ (k : ℕ) (f : MvPolynomial (Fin p) ℤ),
      MvPolynomial.map (Int.castRingHom K) (((shiftUpDeriv ℤ p).toLinearMap ^ k) f) =
        ((shiftUpDeriv K p).toLinearMap ^ k) (MvPolynomial.map (Int.castRingHom K) f) := fun k ↦ by
    have hstep1 : ∀ g : MvPolynomial (Fin p) ℤ,
        MvPolynomial.map (Int.castRingHom K) (shiftUpDeriv ℤ p g) =
          shiftUpDeriv K p (MvPolynomial.map (Int.castRingHom K) g) := fun g ↦ by
      induction g using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
          Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.map_X, ha]
        congr 2
        simp only [shiftUpDeriv, MvPolynomial.mkDerivation_X]
        split_ifs <;> simp
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro f; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact (hstep1 _).trans (congrArg (shiftUpDeriv K p) (ih f))
  have hK_eq : ((shiftUpDeriv K p).toLinearMap ^ (p - 1))
      (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩) =
      ∑ a ∈ Slt, (((p - 1).factorial / ∏ t : Fin p, (a t).factorial : ℕ) : K) •
        ∏ t : Fin p, ((shiftUpDeriv K p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩) := by
    have h := congrArg (MvPolynomial.map (Int.castRingHom K)) hZ_eq
    rw [hmap_deriv] at h
    simp only [map_mul, map_pow, MvPolynomial.map_X, map_sum, map_nsmul, map_prod] at h
    rw [h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul K]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [hmap_deriv, MvPolynomial.map_X]
  rw [hK_eq]
  have : NeZero p := ⟨hp.ne_zero⟩
  let eZ : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  let Sfin : Finset (ZMod p → Fin p) :=
    Finset.univ.filter fun a ↦ ∑ t : ZMod p, (a t).1 = p
  let term : (ZMod p → Fin p) → MvPolynomial (Fin p) K := fun a ↦
    (((p - 1).factorial / ∏ t : ZMod p, (a t).1.factorial : ℕ) : K) •
      ∏ t : ZMod p, MvPolynomial.X (a t)
  have hsum_ZMod : ∑ a ∈ Slt, (((p - 1).factorial / ∏ t : Fin p, (a t).factorial : ℕ) : K) •
        ∏ t : Fin p, ((shiftUpDeriv K p).toLinearMap ^ (a t)) (MvPolynomial.X ⟨0, hp_pos⟩) =
      ∑ a ∈ Sfin, term a := by
    refine Finset.sum_bij (fun a ha ↦ fun z ↦ ⟨a (eZ.symm z),
        Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) (eZ.symm z))⟩)
      ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (Fintype.sum_equiv eZ.symm _ _ fun _ ↦ rfl).trans (Finset.mem_filter.mp ha).2
    · intro a₁ ha₁ a₂ ha₂ hEq
      funext t
      have := congrArg Fin.val (congrFun hEq (eZ t))
      simpa using this
    · intro b hb
      refine ⟨fun t ↦ (b (eZ t)).1, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr (b (eZ t)).2, ?_⟩
        exact (Fintype.sum_equiv eZ _ _ fun _ ↦ rfl).trans (Finset.mem_filter.mp hb).2
      · funext z; exact Fin.ext (by simp)
    · intro a ha
      dsimp only [term]
      have hprod1 : ∏ t : Fin p, (a t).factorial = ∏ z : ZMod p, (a (eZ.symm z)).factorial :=
        (Fintype.prod_equiv eZ.symm _ _ fun _ ↦ rfl).symm
      rw [hprod1]
      congr 1
      have hprod2 : ∏ t : Fin p, ((shiftUpDeriv K p).toLinearMap ^ (a t))
            (MvPolynomial.X ⟨0, hp_pos⟩) =
          ∏ t : Fin p, MvPolynomial.X ⟨a t,
            Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) t)⟩ := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hlt := Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1) t)
        rw [shiftUpDeriv_pow_X_zero hp_pos]
        simp only [hlt, ↓reduceDIte]
      rw [hprod2]
      exact (Fintype.prod_equiv eZ.symm _ _ fun _ ↦ rfl).symm
  rw [hsum_ZMod]
  let a1 : ZMod p → Fin p := fun _ ↦ ⟨1, hp_gt1⟩
  have ha1_mem : a1 ∈ Sfin := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [a1, ZMod.card]⟩
  rw [← Finset.add_sum_erase Sfin term ha1_mem]
  have ha1_term : term a1 = -MvPolynomial.X ⟨1, hp_gt1⟩ ^ p := by
    simp only [term, a1, Nat.factorial_one, Finset.prod_const_one, Nat.div_one,
      Finset.prod_const, Finset.card_univ, ZMod.card]
    have hwil : ((p - 1).factorial : K) = -1 := by
      have hZ : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
      have hcast := congrArg (ZMod.castHom dvd_rfl K) hZ
      rw [map_natCast, map_neg, map_one] at hcast
      exact hcast
    rw [hwil, neg_one_smul]
  have hrest_zero : ∑ a ∈ Sfin.erase a1, term a = 0 := by
    let rot : ZMod p → (ZMod p → Fin p) → (ZMod p → Fin p) := fun k a t ↦ a (t + k)
    have hrot_mem : ∀ k (a : ZMod p → Fin p), a ∈ Sfin.erase a1 → rot k a ∈ Sfin.erase a1 := by
      intro k a ha
      rw [Finset.mem_erase, Finset.mem_filter] at ha ⊢
      refine ⟨fun hEq ↦ ha.1 ?_, Finset.mem_univ _, ?_⟩
      · funext t
        have := congrFun hEq (t - k)
        simpa [rot, a1] using this
      · exact (Fintype.sum_equiv (Equiv.addRight k) (fun t ↦ (rot k a t).1) (fun t ↦ (a t).1)
          fun _ ↦ rfl).trans ha.2.2
    have hrot_term : ∀ k (a : ZMod p → Fin p), term (rot k a) = term a := fun k a ↦ by
      dsimp only [term, rot]
      congr 1
      · congr 2
        exact Fintype.prod_equiv (Equiv.addRight k)
          (fun t ↦ (a (t + k)).1.factorial) (fun t ↦ (a t).1.factorial) fun _ ↦ rfl
      · exact Fintype.prod_equiv (Equiv.addRight k)
          (fun t ↦ MvPolynomial.X (a (t + k))) (fun t ↦ MvPolynomial.X (a t)) fun _ ↦ rfl
    have hrot_free : ∀ a ∈ Sfin.erase a1, ∀ k : ZMod p, rot k a = a → k = 0 := by
      intro a ha k hk
      by_contra hk0
      have hconst : ∀ t : ZMod p, a t = a 0 := by
        have hstep : ∀ m : ℕ, a ((m : ZMod p) * k) = a 0 := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Nat.cast_succ, add_mul, one_mul]
            have := congrFun hk ((m : ZMod p) * k)
            simpa [rot, ihm] using this
        intro t
        have hunit : (t * k⁻¹) * k = t := by rw [mul_assoc, inv_mul_cancel₀ hk0, mul_one]
        have hcast : ((t * k⁻¹).val : ZMod p) = t * k⁻¹ := ZMod.natCast_zmod_val _
        have := hstep (t * k⁻¹).val
        rwa [hcast, hunit] at this
      have hsum := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
      have hsum' : ∑ t : ZMod p, (a t).1 = p * (a 0).1 := by
        have : ∀ t : ZMod p, (a t).1 = (a 0).1 := fun t ↦ congrArg Fin.val (hconst t)
        simp [this, ZMod.card]
      rw [hsum'] at hsum
      have ha0_eq : (a 0).1 = 1 := by nlinarith [hp.pos]
      apply (Finset.mem_erase.mp ha).1
      funext t; exact Fin.ext (by rw [congrArg Fin.val (hconst t), ha0_eq])
    let orbit : (ZMod p → Fin p) → Finset (ZMod p → Fin p) := fun a ↦
      Finset.univ.image fun k : ZMod p ↦ rot k a
    have horb_sum : ∀ a ∈ Sfin.erase a1, ∑ b ∈ orbit a, term b = 0 := fun a ha ↦ by
      have hinj : Function.Injective (fun k : ZMod p ↦ rot k a) := fun k₁ k₂ hEq ↦ by
        have hdiff : rot (k₁ - k₂) a = a := by
          funext t
          have h1 := congrFun hEq (t - k₂)
          dsimp [rot] at h1 ⊢
          rw [show t + (k₁ - k₂) = t - k₂ + k₁ by ring, h1, sub_add_cancel]
        exact sub_eq_zero.mp (hrot_free a ha (k₁ - k₂) hdiff)
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h)]
      simp only [hrot_term, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        CharP.cast_eq_zero, zero_mul]
    have hpart : ∀ s : Finset (ZMod p → Fin p),
        (∀ a ∈ s, a ∈ Sfin.erase a1) →
        (∀ a ∈ s, ∀ k : ZMod p, rot k a ∈ s) →
        ∑ a ∈ s, term a = 0 := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        intro hsub hclosed
        by_cases hs : s = ∅
        · rw [hs, Finset.sum_empty]
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
          have horb_sub : orbit a ⊆ s := by
            intro b hb
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
            exact hclosed a ha k
          rw [← Finset.sum_sdiff horb_sub, horb_sum a (hsub a ha), add_zero]
          have hssub : s \ orbit a ⊂ s :=
            Finset.sdiff_ssubset horb_sub ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by
              funext t; simp [rot]⟩⟩
          refine ih (s \ orbit a) hssub (fun b hb ↦ hsub b (Finset.mem_sdiff.mp hb).1) ?_
          intro b hb k
          rw [Finset.mem_sdiff] at hb ⊢
          refine ⟨hclosed b hb.1 k, fun hmem ↦ hb.2 ?_⟩
          obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hmem
          refine Finset.mem_image.mpr ⟨k' - k, Finset.mem_univ _, ?_⟩
          funext t
          have h1 := congrFun hk' (t - k)
          dsimp [rot] at h1 ⊢
          rw [show t + (k' - k) = t - k + k' by ring, h1, sub_add_cancel]
    exact hpart (Sfin.erase a1) (fun _ h ↦ h) (fun a ha k ↦ hrot_mem k a ha)
  rw [ha1_term, hrest_zero, add_zero]

private lemma weight_one_eq_degree {p : ℕ} (s : Fin p →₀ ℕ) :
    Finsupp.weight (1 : Fin p → ℕ) s = Finsupp.degree s := by
  simp [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum]; rfl

private lemma shiftUpDeriv_isHomogeneous {p d : ℕ} {g : MvPolynomial (Fin p) K}
    (hg : g.IsHomogeneous d) : (shiftUpDeriv K p g).IsHomogeneous d := by
  rw [g.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hsd : Finsupp.degree s = d := by
    rw [← weight_one_eq_degree]; exact hg (MvPolynomial.mem_support_iff.mp hs)
  rw [shiftUpDeriv, MvPolynomial.mkDerivation_monomial, MvPolynomial.smul_eq_C_mul]
  have hsum_hom : (∑ i ∈ s.support,
      (MvPolynomial.monomial (s - Finsupp.single i 1) ((s i : ℕ) : K)) •
        if h : i.1 + 1 < p then (MvPolynomial.X (R := K) (⟨i.1 + 1, h⟩ : Fin p))
        else (0 : MvPolynomial (Fin p) K)).IsHomogeneous d := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
    split_ifs with hlt
    · have hsi : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle_s : Finsupp.single i 1 ≤ s := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa using hsi
        · simp [hj]
      have hmon_eq : (MvPolynomial.monomial (s - Finsupp.single i 1) ((s i : ℕ) : K)) •
          (MvPolynomial.X (R := K) (⟨i.1 + 1, hlt⟩ : Fin p)) =
          MvPolynomial.monomial ((s - Finsupp.single i 1) + Finsupp.single ⟨i.1 + 1, hlt⟩ 1)
            ((s i : ℕ) : K) := by
        rw [smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmon_eq]
      intro m hm
      rw [MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with hEq
      · have hdeg_sub : Finsupp.degree (s - Finsupp.single i 1) + 1 = Finsupp.degree s := by
          have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle_s)
          simpa [map_add, Finsupp.degree_single] using this
        rw [← hEq, weight_one_eq_degree, map_add, Finsupp.degree_single, hdeg_sub, hsd]
      · exact absurd rfl hm
    · simp [MvPolynomial.isHomogeneous_zero]
  rw [Finsupp.sum]
  simpa using (MvPolynomial.isHomogeneous_C (Fin p) (g.coeff s)).mul hsum_hom

private lemma shiftUpDeriv_eq_zero_of_isHomogeneous_mem_ideal_pow_prime (p : ℕ) [Fact p.Prime]
    [CharP K p] {f : MvPolynomial (Fin p) K} (hf_hom : f.IsHomogeneous p)
    (hf_in : f ∈ Ideal.span (Set.range fun i : Fin p ↦
      (MvPolynomial.X i : MvPolynomial (Fin p) K) ^ p)) :
    shiftUpDeriv K p f = 0 := by
  rw [Ideal.mem_span_range_iff_exists_fun] at hf_in
  obtain ⟨g, hg⟩ := hf_in
  have hsub0_of : ∀ (m : Fin p →₀ ℕ) (i : Fin p),
      Finsupp.degree m = p → Finsupp.single i p ≤ m → m - Finsupp.single i p = 0 := by
    intro m i hm hle
    have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    simp only [map_add, Finsupp.degree_single, hm] at hdeg
    have hdeg0 : ∑ t ∈ (m - Finsupp.single i p).support, (m - Finsupp.single i p) t = 0 := by
      change Finsupp.degree (m - Finsupp.single i p) = 0; omega
    ext j
    by_cases hj : j ∈ (m - Finsupp.single i p).support
    · exfalso
      have := Finset.single_le_sum (f := fun t ↦ (m - Finsupp.single i p) t)
        (fun _ _ ↦ Nat.zero_le _) hj
      have hpos : 0 < (m - Finsupp.single i p) j :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      omega
    · exact Finsupp.notMem_support_iff.mp hj
  have hf_lin : f = ∑ i : Fin p, MvPolynomial.C ((g i).coeff 0) * MvPolynomial.X i ^ p := by
    ext m
    rw [← hg, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    by_cases hm : Finsupp.degree m = p
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_mul_monomial', MvPolynomial.coeff_monomial]
      split_ifs with hle hEq hEq2
      · have hsub0 := hsub0_of m i hm hle
        rw [hsub0, mul_one]
      · exfalso
        have hsub0 := hsub0_of m i hm hle
        have hm_eq : Finsupp.single i p = m := by
          have := tsub_add_cancel_of_le hle; rwa [hsub0, zero_add] at this
        exact hEq hm_eq
      · exfalso; subst hEq2; exact hle le_rfl
      · rw [mul_zero]
    · have h0_lhs : f.coeff m = 0 := by
        by_contra hc; exact hm (by rw [← weight_one_eq_degree]; exact hf_hom hc)
      rw [← hg, MvPolynomial.coeff_sum] at h0_lhs
      rw [h0_lhs]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hEq
      · exfalso; rw [← hEq, Finsupp.degree_single] at hm; exact hm rfl
      · rw [mul_zero]
  rw [hf_lin, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hp0 : (p : MvPolynomial (Fin p) K) = 0 := by
    rw [← map_natCast (algebraMap K (MvPolynomial (Fin p) K)), CharP.cast_eq_zero K p, map_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.derivation_C, mul_zero,
    add_zero, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hp0, zero_mul, mul_zero]

private lemma equivMvPolynomial_symDeriv_shiftUp (p : ℕ)
    (f : SymmetricAlgebra K (Fin p → K)) :
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin p)) (symDeriv (shiftUp K p) f) =
      shiftUpDeriv K p (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin p)) f) := by
  let b := Pi.basisFun K (Fin p)
  let ePoly := SymmetricAlgebra.equivMvPolynomial b
  change ePoly (symDeriv (shiftUp K p) f) = shiftUpDeriv K p (ePoly f)
  induction f using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [Derivation.map_algebraMap, map_zero, AlgEquiv.commutes, Derivation.map_algebraMap]
  | ι v =>
    have hv : v = ∑ i : Fin p, v i • b i := (b.sum_repr v).symm
    rw [hv, symDeriv_ι]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v i • ePoly (SymmetricAlgebra.ι K (Fin p → K) (shiftUp K p (b i))) =
      (shiftUpDeriv K p).toLinearMap (v i • ePoly (SymmetricAlgebra.ι K (Fin p → K) (b i)))
    rw [map_smul]
    congr 1
    change ePoly (SymmetricAlgebra.ι K (Fin p → K) (shiftUp K p (b i))) =
      shiftUpDeriv K p (ePoly (SymmetricAlgebra.ι K (Fin p → K) (b i)))
    have hb_i : b i = Pi.single (M := fun _ : Fin p ↦ K) i 1 := by
      funext j; simp [b, Pi.basisFun_apply]
    rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, shiftUpDeriv, MvPolynomial.mkDerivation_X,
      hb_i, shiftUp_single]
    split_ifs with hlt
    · have hb_i1 : Pi.single (M := fun _ : Fin p ↦ K) ⟨i.1 + 1, hlt⟩ (1 : K) = b ⟨i.1 + 1, hlt⟩ :=
        by funext j; simp [b, Pi.basisFun_apply]
      rw [hb_i1, SymmetricAlgebra.equivMvPolynomial_ι_apply]
    · simp
  | mul a₁ a₂ h₁ h₂ =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, h₁, h₂]
  | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

private noncomputable def truncSymWeightSubmodule (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (w : ℕ) : Submodule K (TruncSym K p (Fin p → K) p) :=
  Submodule.span K {u : TruncSym K p (Fin p → K) p |
    ∃ α : MonIdxTrunc (Fin p) p p, (∑ i : Fin p, i.1 * (α.1 i).1) = w ∧
      u = (truncSymCoordEquiv p p (Pi.basisFun K (Fin p))).symm (Pi.single α 1)}

private lemma truncSymDeriv_shiftUp_mem_weight (p : ℕ) [Fact p.Prime] [CharP K p] {w : ℕ}
    {u : TruncSym K p (Fin p → K) p} (hu : u ∈ truncSymWeightSubmodule K p w) :
    truncSymDeriv p p (shiftUp K p) u ∈ truncSymWeightSubmodule K p (w + 1) := by
  let b := Pi.basisFun K (Fin p)
  let ePoly := SymmetricAlgebra.equivMvPolynomial b
  let wtFun : (Fin p →₀ ℕ) → ℕ := fun m ↦ ∑ i : Fin p, i.1 * m i
  let wtPoly : ℕ → Submodule K (MvPolynomial (Fin p) K) := fun t ↦
    Submodule.span K {f | ∃ m : Fin p →₀ ℕ, wtFun m = t ∧ f = MvPolynomial.monomial m 1}
  have hwt_deriv : ∀ {t : ℕ} {f : MvPolynomial (Fin p) K},
      f ∈ wtPoly t → shiftUpDeriv K p f ∈ wtPoly (t + 1) := by
    intro t f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      rw [shiftUpDeriv, MvPolynomial.mkDerivation_monomial, one_smul]
      change (∑ i ∈ m.support, _) ∈ wtPoly (t + 1)
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      dsimp only
      split_ifs with hlt
      · have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hEq1 : (MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℕ) : K)) •
            (MvPolynomial.X (R := K) (⟨i.1 + 1, hlt⟩ : Fin p)) =
            (m i : K) • MvPolynomial.monomial
              ((m - Finsupp.single i 1) + Finsupp.single ⟨i.1 + 1, hlt⟩ 1) (1 : K) := by
          rw [smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hEq1]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
        dsimp [wtFun] at hm ⊢
        have hle_m : Finsupp.single i 1 ≤ m := fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa using hmi
          · simp [hj]
        let i1 : Fin p := ⟨i.1 + 1, hlt⟩
        let m' : Fin p →₀ ℕ := m - Finsupp.single i 1
        let m'' : Fin p →₀ ℕ := m' + Finsupp.single i1 1
        have hwt_add : ∑ j : Fin p, j.1 * m'' j =
            (∑ j : Fin p, j.1 * m' j) + (i.1 + 1) := by
          simp_rw [m'', Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single i1]
          · simp [i1]
          · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hwt_sub : (∑ j : Fin p, j.1 * m' j) + i.1 =
            ∑ j : Fin p, j.1 * m j := by
          have hsum := congrArg (fun f : Fin p →₀ ℕ ↦ ∑ j : Fin p, j.1 * f j)
            (tsub_add_cancel_of_le hle_m)
          simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib] at hsum
          have hsingle : ∑ j : Fin p, j.1 * (Finsupp.single i 1) j = i.1 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsingle] at hsum
          exact hsum
        change ∑ j : Fin p, j.1 * m'' j = t + 1
        omega
      · rw [smul_zero]; exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | smul c x _ ih =>
      change (shiftUpDeriv K p).toLinearMap (c • x) ∈ wtPoly (t + 1)
      rw [map_smul]; exact Submodule.smul_mem _ _ ih
  have hwt_coeff : ∀ {t : ℕ} {f : MvPolynomial (Fin p) K}, f ∈ wtPoly t →
      ∀ m : Fin p →₀ ℕ, f.coeff m ≠ 0 → wtFun m = t := by
    intro t f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m₀, hm₀, rfl⟩ := hx
      intro m hm
      rw [MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with hEq
      · rwa [← hEq]
      · exact absurd rfl hm
    | zero => intro m hm; simp at hm
    | add x₁ x₂ _ _ ih1 ih2 =>
      intro m hm
      change x₁.coeff m + x₂.coeff m ≠ 0 at hm
      by_cases h1 : x₁.coeff m = 0
      · rw [h1, zero_add] at hm; exact ih2 m hm
      · exact ih1 m h1
    | smul c x _ ih =>
      intro m hm
      rw [MvPolynomial.coeff_smul] at hm
      exact ih m (fun h0 ↦ hm (by rw [h0, smul_zero]))
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    let fP : MvPolynomial (Fin p) K := MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) 1
    have hfP_wt : fP ∈ wtPoly w := Submodule.subset_span ⟨_, by dsimp [wtFun]; simpa using hα, rfl⟩
    have hfP_hom : fP.IsHomogeneous p := by
      intro d hd
      rw [MvPolynomial.coeff_monomial] at hd
      split_ifs at hd with hEq
      · rw [← hEq, weight_one_eq_degree]
        change ∑ i ∈ _, _ = p
        rw [Finset.sum_subset (Finset.subset_univ _)]
        · simpa using α.2
        · intro i _ hi; exact Finsupp.notMem_support_iff.mp hi
      · exact absurd rfl hd
    have hmon_prod : ∀ m : Fin p →₀ ℕ,
        MvPolynomial.monomial m (1 : K) = ∏ i : Fin p, MvPolynomial.X i ^ (m i) := fun m ↦ by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    have hlift_val : ((truncSymCoordEquiv p p b).symm (Pi.single α 1) : TruncAlg K p (Fin p → K)) =
        TruncAlg.mkₐ K p (Fin p → K) (ePoly.symm fP) := by
      rw [truncSymCoordEquiv_symm_single]
      have hfP_p : fP = ∏ i : Fin p, MvPolynomial.X i ^ (α.1 i).1 := by
        simpa [fP] using hmon_prod (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1)
      rw [hfP_p, map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, map_pow, SymmetricAlgebra.equivMvPolynomial_symm_X]; rfl
    have hderiv_val : (truncSymDeriv p p (shiftUp K p)
          ((truncSymCoordEquiv p p b).symm (Pi.single α 1)) : TruncAlg K p (Fin p → K)) =
        TruncAlg.mkₐ K p (Fin p → K) (ePoly.symm (shiftUpDeriv K p fP)) := by
      change truncAlgDeriv p (shiftUp K p) ((truncSymCoordEquiv p p b).symm (Pi.single α 1)).1 = _
      rw [hlift_val, truncAlgDeriv_mkₐ]
      congr 1; apply ePoly.injective
      rw [equivMvPolynomial_symDeriv_shiftUp, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    have hderiv_wt : shiftUpDeriv K p fP ∈ wtPoly (w + 1) := hwt_deriv hfP_wt
    have hstep_hom : (shiftUpDeriv K p fP).IsHomogeneous p := shiftUpDeriv_isHomogeneous hfP_hom
    have hexp : shiftUpDeriv K p fP = ∑ m ∈ (shiftUpDeriv K p fP).support,
        ((shiftUpDeriv K p fP).coeff m) • MvPolynomial.monomial m 1 := by
      conv_lhs => rw [(shiftUpDeriv K p fP).as_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hterm_mk : ∀ m ∈ (shiftUpDeriv K p fP).support,
        ∃ u_m : TruncSym K p (Fin p → K) p,
          u_m.1 = TruncAlg.mkₐ K p (Fin p → K) (ePoly.symm (MvPolynomial.monomial m 1)) ∧
          u_m ∈ truncSymWeightSubmodule K p (w + 1) := by
      intro m hm
      have hm_wt : wtFun m = w + 1 := hwt_coeff hderiv_wt m (MvPolynomial.mem_support_iff.mp hm)
      have hm_deg : ∑ i : Fin p, m i = p := by
        have h1 := hstep_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [weight_one_eq_degree] at h1
        change ∑ i ∈ m.support, m i = p at h1
        exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
          Finsupp.notMem_support_iff.mp hi).symm.trans h1
      by_cases hlt_all : ∀ i : Fin p, m i < p
      · let β : MonIdxTrunc (Fin p) p p := ⟨fun i ↦ ⟨m i, hlt_all i⟩, hm_deg⟩
        refine ⟨(truncSymCoordEquiv p p b).symm (Pi.single β 1), ?_,
          Submodule.subset_span ⟨β, hm_wt, rfl⟩⟩
        rw [truncSymCoordEquiv_symm_single, hmon_prod m, map_prod, map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_pow, map_pow, SymmetricAlgebra.equivMvPolynomial_symm_X]; rfl
      · push Not at hlt_all
        obtain ⟨i₀, hi₀⟩ := hlt_all
        refine ⟨0, ?_, Submodule.zero_mem _⟩
        rw [hmon_prod m, map_prod, map_prod]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [map_pow, map_pow, SymmetricAlgebra.equivMvPolynomial_symm_X]
        change TruncAlg.ι K p (Fin p → K) (b i₀) ^ (m i₀) = 0
        rw [show m i₀ = p + (m i₀ - p) by omega, pow_add, TruncAlg.ι_pow_p, zero_mul]
    choose u_m hu_val hu_wt using hterm_mk
    have hu_eq : truncSymDeriv p p (shiftUp K p)
        ((truncSymCoordEquiv p p b).symm (Pi.single α 1)) =
        ∑ m ∈ (shiftUpDeriv K p fP).support.attach,
          ((shiftUpDeriv K p fP).coeff m.1) • u_m m.1 m.2 := by
      apply Subtype.ext
      rw [hderiv_val]
      conv_lhs => rw [hexp]
      rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach (shiftUpDeriv K p fP).support]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, map_smul, SetLike.val_smul, hu_val m.1 m.2]
    rw [hu_eq]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hu_wt m.1 m.2)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- **Target 1 (`results/half-spin-oddp-two-layer-symmetry.md` Theorem 3.1(2))**:
for EVERY odd prime `p` and EVERY field `K` of characteristic `p`, on `T^p(J_p)` equipped with the
primitive Lie derivation `D = truncSymDeriv p p (shift K p)`, we have:
1. `1 ≤ blockCount (1 + D) (p - 1)` (an even-sized Jordan block `J_{p - 1}` occurs), and
2. `¬ HasParity p (1 + D) ((p * (p - 1) + 1 : ℕ) : ZMod 2)` (odd-`p` parity fails already at
   level `N = 1`). -/
theorem truncSym_prime_lie_has_even_block (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1) ∧
    ¬ HasParity p (1 + truncSymDeriv p p (shift K p)) ((p * (p - 1) + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hp_gt1 : 1 < p := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  let b := Pi.basisFun K (Fin p)
  let ePoly : SymmetricAlgebra K (Fin p → K) ≃ₐ[K] MvPolynomial (Fin p) K :=
    SymmetricAlgebra.equivMvPolynomial b
  have hePoly_pow : ∀ (k : ℕ) (f : SymmetricAlgebra K (Fin p → K)),
      ePoly (((symDeriv (shiftUp K p)).toLinearMap ^ k) f) =
        ((shiftUpDeriv K p).toLinearMap ^ k) (ePoly f) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro f; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact (equivMvPolynomial_symDeriv_shiftUp p _).trans (congrArg (shiftUpDeriv K p) (ih f))
  let v1S : SymmetricAlgebra K (Fin p → K) :=
    SymmetricAlgebra.ι K (Fin p → K) (b ⟨0, hp_pos⟩) ^ (p - 1) *
      SymmetricAlgebra.ι K (Fin p → K) (b ⟨1, hp_gt1⟩)
  have hv1S_poly : ePoly v1S =
      MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩ := by
    simp [v1S, ePoly, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  let v1 : TruncSym K p (Fin p → K) p :=
    ⟨TruncAlg.mkₐ K p (Fin p → K) v1S, by
      have h1 : TruncAlg.mkₐ K p (Fin p → K) v1S =
          TruncAlg.ι K p (Fin p → K) (b ⟨0, hp_pos⟩) ^ (p - 1) *
            TruncAlg.ι K p (Fin p → K) (b ⟨1, hp_gt1⟩) := by
        simp [v1S, TruncAlg.ι]
      rw [h1]
      have hpow_mem : ∀ m (u : Fin p → K),
          TruncAlg.ι K p (Fin p → K) u ^ m ∈ TruncSym K p (Fin p → K) m := fun m u ↦ by
        induction m with
        | zero => rw [pow_zero]; exact TruncSym.one_mem
        | succ m ihm => rw [pow_succ]; exact TruncSym.mul_mem ihm (TruncSym.ι_mem u)
      have hmem := TruncSym.mul_mem (hpow_mem (p - 1) (b ⟨0, hp_pos⟩))
        (TruncSym.ι_mem (b ⟨1, hp_gt1⟩))
      rwa [Nat.sub_add_cancel hp.one_le] at hmem⟩
  have hmk_pow : ∀ (k : ℕ),
      ((truncSymDeriv p p (shiftUp K p) ^ k) v1 : TruncAlg K p (Fin p → K)) =
        TruncAlg.mkₐ K p (Fin p → K) (((symDeriv (shiftUp K p)).toLinearMap ^ k) v1S) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change truncAlgDeriv p (shiftUp K p) ((truncSymDeriv p p (shiftUp K p) ^ k) v1).1 = _
      rw [ih, truncAlgDeriv_mkₐ]; rfl
  have hkill_S : ((symDeriv (shiftUp K p)).toLinearMap ^ (p - 1)) v1S =
      -(SymmetricAlgebra.ι K (Fin p → K) (b ⟨1, hp_gt1⟩) ^ p) := by
    apply ePoly.injective
    rw [hePoly_pow, hv1S_poly, mvPoly_shiftUpDeriv_pow_sub_one_eq_neg_X1_pow p, map_neg, map_pow,
      SymmetricAlgebra.equivMvPolynomial_ι_apply]
  have hkill_T : (truncSymDeriv p p (shiftUp K p) ^ (p - 1)) v1 = 0 := by
    apply Subtype.ext
    rw [hmk_pow (p - 1), hkill_S, map_neg, map_pow]
    change -(TruncAlg.ι K p (Fin p → K) (b ⟨1, hp_gt1⟩) ^ p) = 0
    rw [TruncAlg.ι_pow_p, neg_zero]
  let yS : SymmetricAlgebra K (Fin p → K) :=
    ((symDeriv (shiftUp K p)).toLinearMap ^ (p - 2)) v1S
  have hyS_deriv : symDeriv (shiftUp K p) yS =
      -(SymmetricAlgebra.ι K (Fin p → K) (b ⟨1, hp_gt1⟩) ^ p) := by
    have h1 : p - 1 = (p - 2) + 1 := by omega
    rw [← hkill_S, h1, pow_succ', Module.End.mul_apply]; rfl
  have hyT_ne : (truncSymDeriv p p (shiftUp K p) ^ (p - 2)) v1 ≠ 0 := by
    intro h0
    have hmk0 : TruncAlg.mkₐ K p (Fin p → K) yS = 0 := by
      have := congrArg Subtype.val h0
      rwa [hmk_pow (p - 2)] at this
    have hker : yS ∈ truncAlgIdeal K p (Fin p → K) := by
      have hq : Ideal.Quotient.mk (truncAlgIdeal K p (Fin p → K)) yS = 0 :=
        congrArg TruncAlg.val hmk0
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq
    have hyS_hom : (ePoly yS).IsHomogeneous p := by
      have hdeg_hom : ∀ k : ℕ,
          (((shiftUpDeriv K p).toLinearMap ^ k)
            (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩)).IsHomogeneous
            p := fun k ↦ by
        induction k with
        | zero =>
          have h1 : (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) :
              MvPolynomial (Fin p) K).IsHomogeneous (p - 1) := by
            have := (MvPolynomial.isHomogeneous_X K (⟨0, hp_pos⟩ : Fin p)).pow (p - 1)
            rwa [one_mul] at this
          have hmul := h1.mul (MvPolynomial.isHomogeneous_X K (⟨1, hp_gt1⟩ : Fin p))
          rwa [Nat.sub_add_cancel hp.one_le] at hmul
        | succ k ihk =>
          rw [pow_succ', Module.End.mul_apply]
          exact shiftUpDeriv_isHomogeneous ihk
      rw [show ePoly yS = ((shiftUpDeriv K p).toLinearMap ^ (p - 2))
        (MvPolynomial.X ⟨0, hp_pos⟩ ^ (p - 1) * MvPolynomial.X ⟨1, hp_gt1⟩) by
          rw [← hv1S_poly, ← hePoly_pow]]
      exact hdeg_hom (p - 2)
    have hideal_span : Ideal.map ePoly.toRingHom (truncAlgIdeal K p (Fin p → K)) ≤
        Ideal.span (Set.range fun i : Fin p ↦ (MvPolynomial.X i : MvPolynomial (Fin p) K) ^ p) := by
      rw [Ideal.map_le_iff_le_comap, truncAlgIdeal, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      change ePoly (SymmetricAlgebra.ι K (Fin p → K) v ^ p) ∈ _
      rw [map_pow]
      have hv : v = ∑ i : Fin p, v i • b i := (b.sum_repr v).symm
      rw [hv, map_sum, map_sum, sum_pow_prime_of_charP (K := K) p]
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, map_smul, smul_pow, SymmetricAlgebra.equivMvPolynomial_ι_apply,
        MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hd_zero : shiftUpDeriv K p (ePoly yS) = 0 :=
      shiftUpDeriv_eq_zero_of_isHomogeneous_mem_ideal_pow_prime p hyS_hom
        (hideal_span (Ideal.mem_map_of_mem _ hker))
    have hcontra : (-MvPolynomial.X ⟨1, hp_gt1⟩ ^ p : MvPolynomial (Fin p) K) = 0 := by
      rw [← hd_zero, ← equivMvPolynomial_symDeriv_shiftUp, hyS_deriv, map_neg, map_pow,
        SymmetricAlgebra.equivMvPolynomial_ι_apply]
    have hcoeff := congrArg (fun f : MvPolynomial (Fin p) K ↦
      f.coeff (Finsupp.single ⟨1, hp_gt1⟩ p)) hcontra
    change -((MvPolynomial.X ⟨1, hp_gt1⟩ ^ p : MvPolynomial (Fin p) K).coeff
      (Finsupp.single ⟨1, hp_gt1⟩ p)) = 0 at hcoeff
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ↓reduceIte,
      neg_eq_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hwtT_deriv_pow : ∀ (k w : ℕ) {u : TruncSym K p (Fin p → K) p},
      u ∈ truncSymWeightSubmodule K p w →
      (truncSymDeriv p p (shiftUp K p) ^ k) u ∈ truncSymWeightSubmodule K p (w + k) := fun k ↦ by
    induction k with
    | zero => intro w u hu; simpa using hu
    | succ k ihk =>
      intro w u hu
      rw [pow_succ', Module.End.mul_apply, show w + (k + 1) = (w + k) + 1 by omega]
      exact truncSymDeriv_shiftUp_mem_weight p (ihk w hu)
  have hwtT_coord : ∀ {w : ℕ} {u : TruncSym K p (Fin p → K) p},
      u ∈ truncSymWeightSubmodule K p w →
      ∀ α : MonIdxTrunc (Fin p) p p, truncSymCoordEquiv p p b u α ≠ 0 →
        (∑ i : Fin p, i.1 * (α.1 i).1) = w := by
    intro w u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α₀, hα₀, rfl⟩ := hx
      intro α hα
      rw [LinearEquiv.apply_symm_apply] at hα
      by_cases hEq : α = α₀
      · rwa [hEq]
      · simp [Pi.single_eq_of_ne hEq] at hα
    | zero => intro α hα; simp at hα
    | add x₁ x₂ _ _ ih1 ih2 =>
      intro α hα
      rw [map_add, Pi.add_apply] at hα
      by_cases h1 : truncSymCoordEquiv p p b x₁ α = 0
      · rw [h1, zero_add] at hα; exact ih2 α hα
      · exact ih1 α h1
    | smul c x _ ih =>
      intro α hα
      rw [map_smul, Pi.smul_apply] at hα
      exact ih α (fun h0 ↦ hα (by rw [h0, smul_zero]))
  have hv1_wt1 : v1 ∈ truncSymWeightSubmodule K p 1 := by
    let i0 : Fin p := ⟨0, hp_pos⟩
    let i1 : Fin p := ⟨1, hp_gt1⟩
    have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    let α1 : MonIdxTrunc (Fin p) p p :=
      ⟨fun i ↦ if i.1 = 0 then ⟨p - 1, by omega⟩ else if i.1 = 1 then ⟨1, hp_gt1⟩ else ⟨0, hp_pos⟩,
        by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
              (if i.1 = 0 then (⟨p - 1, by omega⟩ : Fin p)
               else if i.1 = 1 then ⟨1, hp_gt1⟩ else ⟨0, hp_pos⟩).1 = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have h1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have h0 : i.1 ≠ 0 := fun h ↦
              (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
            simp [h0, h1]
          rw [hrest]; dsimp [i0, i1]; omega⟩
    have hv1_eq : v1 = (truncSymCoordEquiv p p b).symm (Pi.single α1 1) := by
      apply Subtype.ext
      rw [truncSymCoordEquiv_symm_single]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1,
          TruncAlg.ι K p (Fin p → K) (b i) ^ (α1.1 i).1 = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have h1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h0 : i.1 ≠ 0 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        simp [α1, h0, h1]
      rw [hrest, mul_one]
      simp [v1, v1S, α1, i0, i1, TruncAlg.ι]
    rw [hv1_eq]
    refine Submodule.subset_span ⟨α1, ?_, rfl⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
        i.1 * (α1.1 i).1 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have h0 : i.1 ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      simp [α1, h0, h1]
    rw [hrest]; simp [α1, i0, i1]
  have hyT_wt : (truncSymDeriv p p (shiftUp K p) ^ (p - 2)) v1 ∈
      truncSymWeightSubmodule K p (p - 1) := by
    have h := hwtT_deriv_pow (p - 2) 1 hv1_wt1
    rwa [show 1 + (p - 2) = p - 1 by omega] at h
  have hnot_range : (truncSymDeriv p p (shiftUp K p) ^ (p - 2)) v1 ∉
      LinearMap.range (truncSymDeriv p p (shiftUp K p) ^ (p - 1)) := by
    rintro ⟨z, hz⟩
    have hex_α : ∃ α : MonIdxTrunc (Fin p) p p,
        truncSymCoordEquiv p p b ((truncSymDeriv p p (shiftUp K p) ^ (p - 2)) v1) α ≠ 0 := by
      by_contra hall; push Not at hall
      exact hyT_ne ((truncSymCoordEquiv p p b).injective (by
        rw [map_zero]; funext α; exact hall α))
    obtain ⟨α, hα_ne⟩ := hex_α
    have hα_wt : (∑ i : Fin p, i.1 * (α.1 i).1) = p - 1 := hwtT_coord hyT_wt α hα_ne
    have hz_exp : z = ∑ β : MonIdxTrunc (Fin p) p p,
        (truncSymCoordEquiv p p b z β) • (truncSymCoordEquiv p p b).symm (Pi.single β 1) := by
      apply (truncSymCoordEquiv p p b).injective
      rw [map_sum]
      funext γ
      rw [Finset.sum_apply, Finset.sum_eq_single γ]
      · simp
      · intro β _ hβγ; simp [Pi.single_eq_of_ne (Ne.symm hβγ)]
      · intro h; exact absurd (Finset.mem_univ γ) h
    rw [hz_exp, map_sum] at hz
    have hzero_α : truncSymCoordEquiv p p b
        ((truncSymDeriv p p (shiftUp K p) ^ (p - 2)) v1) α = 0 := by
      rw [← hz, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      have hβ_wt_pos : 1 ≤ ∑ i : Fin p, i.1 * (β.1 i).1 := by
        by_contra h0
        have hsum0 : ∑ i : Fin p, i.1 * (β.1 i).1 = 0 := by omega
        have hall0 : ∀ i : Fin p, i.1 ≠ 0 → (β.1 i).1 = 0 := fun i hi ↦ by
          have := Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
          exact (Nat.mul_eq_zero.mp this).resolve_left hi
        have htot := β.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p))] at htot
        have hr0 : ∑ i ∈ Finset.univ.erase ⟨0, hp_pos⟩, (β.1 i).1 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ hall0 i fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        rw [hr0, add_zero] at htot
        have hlt := (β.1 ⟨0, hp_pos⟩).2
        omega
      have hβ_in : (truncSymCoordEquiv p p b).symm (Pi.single β 1) ∈
          truncSymWeightSubmodule K p (∑ i : Fin p, i.1 * (β.1 i).1) :=
        Submodule.subset_span ⟨β, rfl, rfl⟩
      have hβ_pow : (truncSymDeriv p p (shiftUp K p) ^ (p - 1))
          ((truncSymCoordEquiv p p b).symm (Pi.single β 1)) ∈
          truncSymWeightSubmodule K p ((∑ i : Fin p, i.1 * (β.1 i).1) + (p - 1)) :=
        hwtT_deriv_pow (p - 1) _ hβ_in
      by_cases hc : truncSymCoordEquiv p p b
          ((truncSymDeriv p p (shiftUp K p) ^ (p - 1))
            ((truncSymCoordEquiv p p b).symm (Pi.single β 1))) α = 0
      · rw [hc, mul_zero]
      · exfalso
        have hEq := hwtT_coord hβ_pow α hc
        omega
    exact hα_ne hzero_α
  have hbc_up : 1 ≤ blockCount (1 + truncSymDeriv p p (shiftUp K p)) (p - 1) :=
    blockCount_pos_of_witness (by omega : 1 ≤ p - 1) hkill_T
      (by rwa [show p - 1 - 1 = p - 2 by omega])
  let revE : Fin p ≃ Fin p :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  let eRev : (Fin p → K) ≃ₗ[K] (Fin p → K) :=
    LinearEquiv.funCongrLeft K K revE
  have heRev_shift : ∀ v : Fin p → K, eRev (shift K p v) = shiftUp K p (eRev v) := fun v ↦ by
    funext i
    dsimp [eRev, revE, shift, shiftUp]
    split_ifs with h1 h2
    · rw [LinearMap.proj_apply]
      congr 1; apply Fin.ext; dsimp [Fin.rev]; omega
    · exfalso; omega
    · exfalso; omega
    · rfl
  have heRev_deriv : ∀ x : TruncSym K p (Fin p → K) p,
      truncSymMapLinearEquiv p p eRev ((1 + truncSymDeriv p p (shift K p)) x) =
        (1 + truncSymDeriv p p (shiftUp K p)) (truncSymMapLinearEquiv p p eRev x) := fun x ↦ by
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add]
    congr 1
    apply Subtype.ext
    change TruncAlg.map (p := p) eRev.toLinearMap (truncAlgDeriv p (shift K p) x.1) =
      truncAlgDeriv p (shiftUp K p) (TruncAlg.map (p := p) eRev.toLinearMap x.1)
    induction x.1 using TruncAlg.induction with
    | algebraMap r =>
      rw [Derivation.map_algebraMap, map_zero, AlgHom.commutes, Derivation.map_algebraMap]
    | ι v =>
      rw [truncAlgDeriv_ι, TruncAlg.map_ι, TruncAlg.map_ι, truncAlgDeriv_ι]
      exact congrArg (TruncAlg.ι K p (Fin p → K)) (heRev_shift v)
    | mul a₁ a₂ h₁ h₂ =>
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, h₁, h₂]
    | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  have hbc : 1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1) := by
    rwa [blockCount_conj' _ _ (truncSymMapLinearEquiv p p eRev) heRev_deriv (p - 1)]
  refine ⟨hbc, fun hP ↦ ?_⟩
  have hndvd : ¬ p ∣ (p - 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpar := hP (p - 1) hndvd (by omega)
  obtain ⟨t, ht⟩ := hp_odd
  have hpm1_ev : ((p - 1 : ℕ) : ZMod 2) = 0 := by
    have : p - 1 = 2 * t := by omega
    rw [this]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hrhs : ((p * (p - 1) + 1 : ℕ) : ZMod 2) = 1 := by
    rw [Nat.cast_add, Nat.cast_mul, hpm1_ev, mul_zero, zero_add, Nat.cast_one]
  rw [hpm1_ev, hrhs] at hpar
  exact zero_ne_one hpar

/-- **Universal `N = 1` Height-1 vs. Height-`∞` Separation on `T^p(J_p)`**
(`results/half-spin-oddp-two-layer-symmetry.md` Theorem 3.1):
for every odd prime `p` and every char-`p` field `K`:
1. Under height-1 `C_p` (`truncSymMap p p (jordanBlock K p)`), `T^p(J_p) ≡ J_1 (mod I_p)`, so
   odd-`p` parity holds (`HasParity p (truncSymMap p p (jordanBlock K p)) 1`).
2. Under the height-`∞` Lie derivation (`1 + truncSymDeriv p p (shift K p)`),
   `blockCount ≥ 1` at even size `p - 1` and odd-`p` parity fails. -/
theorem barrier_N1_truncSym_prime_height1_vs_lie (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) :
    HasParity p (truncSymMap p p (jordanBlock K p)) ((p * (p - 1) + 1 : ℕ) : ZMod 2) ∧
    (1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1) ∧
      ¬ HasParity p (1 + truncSymDeriv p p (shift K p)) ((p * (p - 1) + 1 : ℕ) : ZMod 2)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, ht⟩ := hp_odd
  have hpm1_ev : ((p - 1 : ℕ) : ZMod 2) = 0 := by
    have : p - 1 = 2 * t := by omega
    rw [this]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hrhs : ((p * (p - 1) + 1 : ℕ) : ZMod 2) = 1 := by
    rw [Nat.cast_add, Nat.cast_mul, hpm1_ev, mul_zero, zero_add, Nat.cast_one]
  refine ⟨?_, truncSym_prime_lie_has_even_block p ⟨t, ht⟩⟩
  rw [hrhs]
  intro c hc hne
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 ↦ hc (by rw [h0]; exact dvd_zero p)
  have hcp : c < p := by
    by_contra hge
    have hgt : p < c := by
      have hne_p : c ≠ p := fun h ↦ hc (by rw [h])
      omega
    have hpow_p : (truncSymMap p p (jordanBlock K p) - 1) ^ p = 0 := by
      have h1 : (truncSymMap p p (jordanBlock K p)) ^ p = 1 := by
        have hjp : jordanBlock K p ^ p = 1 := by
          simpa using jordanBlock_pow_prime_pow (K := K) p (e := 1) (by rw [pow_one])
        rw [truncSymMap_pow, hjp, truncSymMap_one]
      have h2 := sub_one_pow_prime_pow p (truncSymMap p p (jordanBlock K p)) 1
      rw [pow_one] at h2
      rw [h2, h1, sub_self]
    exact hne (blockCount_eq_zero_of_sub_one_pow_eq_zero hpow_p hgt)
  have hbc := blockCount_truncSym_prime_jordanBlock_le_prime (K := K) p ⟨t, ht⟩ hp.one_le
    le_rfl hc1 hcp
  rw [show p + 1 - p = 1 by omega] at hbc
  rw [hbc] at hne
  have hc_eq1 : c = 1 := by by_contra h; simp [h] at hne
  rw [hc_eq1, Nat.cast_one]

end UniversalN1TruncSymLieFoil

/-! ### 4. Formal-Group Height `h ≥ 2` Hopf Collapse at `N = 1` (Target 2) -/

section FormalGroupHeightGeTwoCollapse

/-- For commuting elements `x, y` with `x ^ p = 0` and `y ^ p = 0`, every monomial `x ^ i * y ^ j`
of total degree `i + j ≥ 2p - 1` (in particular `i + j ≥ p^2` for `p ≥ 2`) vanishes. -/
theorem pow_mul_pow_eq_zero_of_add_ge {R : Type*} [Ring R] {p i j : ℕ} {x y : R}
    (hx : x ^ p = 0) (hy : y ^ p = 0) (hdeg : 2 * p - 1 ≤ i + j) :
    x ^ i * y ^ j = 0 := by
  by_cases hi : p ≤ i
  · rw [show i = p + (i - p) by omega, pow_add, hx, zero_mul, zero_mul]
  · have hj : p ≤ j := by omega
    rw [show j = p + (j - p) by omega, pow_add, hy, zero_mul, mul_zero]

/-- **Formal-group height `h ≥ 2` collapse at `N = 1`**
(`results/half-spin-oddp-two-layer-symmetry.md` Target 2 & Theorem 3.1(2) Step 1):
for every `p ≥ 2`, any bivariate polynomial `F : MvPolynomial (Fin 2) K` agreeing with `X 0 + X 1`
below total degree `p^2` (e.g. any `p`-typical formal group law with `v_1 = 0`, truncated at any
degree) evaluates at any pair `(x, y)` with `x ^ p = 0, y ^ p = 0` in any commutative `K`-algebra
`R` (in particular `(X ⊗ 1, 1 ⊗ X)` in `(K[X]/(X^p)) ⊗ (K[X]/(X^p))`) identically to `x + y`. -/
theorem formalGroup_height_ge_two_eval_eq_add {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {p : ℕ} (hp2 : 2 ≤ p) (F : MvPolynomial (Fin 2) K)
    (hF : ∀ m ∈ (F - (MvPolynomial.X 0 + MvPolynomial.X 1)).support, p ^ 2 ≤ m 0 + m 1)
    {x y : R} (hx : x ^ p = 0) (hy : y ^ p = 0) :
    MvPolynomial.aeval ![x, y] F = x + y := by
  set G : MvPolynomial (Fin 2) K := F - (MvPolynomial.X 0 + MvPolynomial.X 1)
  have hF_eq : F = MvPolynomial.X 0 + MvPolynomial.X 1 + G := by simp [G]
  have hG0 : MvPolynomial.aeval ![x, y] G = 0 := by
    rw [G.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [MvPolynomial.aeval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hdeg : 2 * p - 1 ≤ m 0 + m 1 := by
      have h1 := hF m hm
      have h2 : 2 * p ≤ p ^ 2 := by nlinarith
      omega
    rw [pow_mul_pow_eq_zero_of_add_ge hx hy hdeg, mul_zero]
  rw [hF_eq, map_add, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hG0, add_zero]
  simp

/-- Packaged `N = 1` height `h ≥ 2` Hopf collapse + `T^p(J_p)` parity failure barrier for every
odd prime `p ≥ 3`. -/
theorem barrier_N1_height_ge_two_collapse {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (F : MvPolynomial (Fin 2) K)
    (hF : ∀ m ∈ (F - (MvPolynomial.X 0 + MvPolynomial.X 1)).support, p ^ 2 ≤ m 0 + m 1) :
    (∀ {R : Type*} [CommRing R] [Algebra K R] {x y : R},
      x ^ p = 0 → y ^ p = 0 → MvPolynomial.aeval ![x, y] F = x + y) ∧
    (1 ≤ blockCount (1 + truncSymDeriv p p (shift K p)) (p - 1) ∧
      ¬ HasParity p (1 + truncSymDeriv p p (shift K p)) ((p * (p - 1) + 1 : ℕ) : ZMod 2)) :=
  ⟨fun hx hy ↦ formalGroup_height_ge_two_eval_eq_add (Fact.out : p.Prime).two_le F hF hx hy,
    truncSym_prime_lie_has_even_block p hp_odd⟩

end FormalGroupHeightGeTwoCollapse

/-! ### 5. Graded `q`-Binomial Trace Collapse for the Lie Operator `e_1` on `Λ^*(J_d)` (Target 4) -/

section GradedQBinomialTraceCollapse

variable {L : Type*} [Field L]

/-- Quantum integer `[c]_s = ∑_{t=0}^{c-1} s^(2t - (c - 1))` for `s : L`. -/
def qInt (s : L) (c : ℕ) : L :=
  ∑ t ∈ Finset.range c, s ^ (2 * (t : ℤ) - ((c : ℤ) - 1))

/-- **Annihilation of `I_p`**: for any `s ≠ 0` with `s^(2p) = 1` and `s^2 ≠ 1`, `[c]_s = 0`
whenever `p ∣ c`. -/
theorem qInt_eq_zero_of_dvd {p c : ℕ} {s : L} (hs : s ≠ 0) (hs2p : s ^ (2 * p) = 1)
    (hs2 : s ^ 2 ≠ 1) (hdvd : p ∣ c) :
    qInt s c = 0 := by
  have hmul_all : ∀ m : ℕ, (s - s⁻¹) * qInt s m = s ^ (m : ℤ) - s ^ (-(m : ℤ)) := fun m ↦ by
    dsimp [qInt]
    rw [Finset.mul_sum]
    have htele : ∀ n : ℕ,
        ∑ t ∈ Finset.range n,
          (s ^ (2 * ((t + 1 : ℕ) : ℤ) - (n : ℤ)) - s ^ (2 * (t : ℤ) - (n : ℤ))) =
          s ^ (n : ℤ) - s ^ (-(n : ℤ)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hshift : ∑ t ∈ Finset.range n,
            (s ^ (2 * ((t + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) -
              s ^ (2 * (t : ℤ) - ((n + 1 : ℕ) : ℤ))) =
            s⁻¹ * ∑ t ∈ Finset.range n,
              (s ^ (2 * ((t + 1 : ℕ) : ℤ) - (n : ℤ)) - s ^ (2 * (t : ℤ) - (n : ℤ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [mul_sub, ← zpow_neg_one s, ← zpow_add₀ hs, ← zpow_add₀ hs]
          congr 2 <;> push_cast <;> ring
        rw [hshift, ih, mul_sub, ← zpow_neg_one s, ← zpow_add₀ hs, ← zpow_add₀ hs]
        have h1 : (-1 : ℤ) + (n : ℤ) = 2 * (n : ℤ) - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        have h2 : 2 * ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by
          push_cast; ring
        have h3 : (-1 : ℤ) + -(n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, h2, h3]; ring
    have hterm : ∀ t ∈ Finset.range m,
        (s - s⁻¹) * s ^ (2 * (t : ℤ) - ((m : ℤ) - 1)) =
          s ^ (2 * ((t + 1 : ℕ) : ℤ) - (m : ℤ)) - s ^ (2 * (t : ℤ) - (m : ℤ)) := by
      intro t _
      rw [sub_mul]
      have h1 : s * s ^ (2 * (t : ℤ) - ((m : ℤ) - 1)) =
          s ^ (2 * ((t + 1 : ℕ) : ℤ) - (m : ℤ)) := by
        rw [← zpow_one_add₀ hs]; congr 1; push_cast; ring
      have h2 : s⁻¹ * s ^ (2 * (t : ℤ) - ((m : ℤ) - 1)) =
          s ^ (2 * (t : ℤ) - (m : ℤ)) := by
        rw [← zpow_neg_one s, ← zpow_add₀ hs]; congr 1; ring
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    exact htele m
  have hmul := hmul_all c
  have hdiff_ne : s - s⁻¹ ≠ 0 := by
    intro h0
    have h1 : s = s⁻¹ := sub_eq_zero.mp h0
    have h2 : s ^ 2 = 1 := by rw [sq]; conv_rhs => rw [← mul_inv_cancel₀ hs]; rw [← h1]
    exact hs2 h2
  obtain ⟨k, rfl⟩ := hdvd
  have hsc : s ^ (2 * (p * k)) = 1 := by
    rw [show 2 * (p * k) = (2 * p) * k by ring, pow_mul, hs2p, one_pow]
  have hrhs : s ^ ((p * k : ℕ) : ℤ) - s ^ (-((p * k : ℕ) : ℤ)) = 0 := by
    rw [sub_eq_zero]
    apply mul_left_cancel₀ (zpow_ne_zero ((p * k : ℕ) : ℤ) hs)
    rw [← zpow_add₀ hs, ← zpow_add₀ hs, add_neg_cancel, zpow_zero,
      show ((p * k : ℕ) : ℤ) + ((p * k : ℕ) : ℤ) = ((2 * (p * k) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, hsc]
  rw [hrhs] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hdiff_ne

/-- Offset-weighted graded trace generating polynomial
`∑_{a=0}^d (∑_{|S| = a} ∏_{j ∈ S} s^(2j - (d - 1))) X^a` of `Λ^*(J_d)`. -/
noncomputable def gradedTraceLambdaPoly (s : L) (d : ℕ) : L[X] :=
  ∑ a ∈ Finset.range (d + 1),
    C (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard a,
      ∏ j ∈ S, s ^ (2 * (j.1 : ℤ) - ((d : ℤ) - 1))) * X ^ a

/-- Elementary symmetric factorization
`gradedTraceLambdaPoly s d = ∏_{j=0}^{d-1} (1 + s^(2j-(d-1)) X)`. -/
theorem gradedTraceLambdaPoly_eq_prod (s : L) (d : ℕ) :
    gradedTraceLambdaPoly s d =
      ∏ j : Fin d, (1 + C (s ^ (2 * (j.1 : ℤ) - ((d : ℤ) - 1))) * X) := by
  let f : Fin d → L := fun j ↦ s ^ (2 * (j.1 : ℤ) - ((d : ℤ) - 1))
  have hprod : ∏ j : Fin d, (1 + C (f j) * X) =
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, (∏ j ∈ S, C (f j) * X) := by
    rw [Finset.prod_one_add]
  rw [hprod]
  have hcard : ∀ S ∈ (Finset.univ : Finset (Fin d)).powerset, S.card ∈ Finset.range (d + 1) := by
    intro S _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)
  rw [← Finset.sum_fiberwise_of_maps_to hcard]
  dsimp [gradedTraceLambdaPoly]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfib : (Finset.univ : Finset (Fin d)).powerset.filter (fun S ↦ S.card = a) =
      (Finset.univ : Finset (Fin d)).powersetCard a := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfib, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = a := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hScard, map_prod]

/-- Helper: for any odd prime `p`, any primitive `p`-th root of unity `ζ` (`ζ ^ p = 1`, `ζ ≠ 1`),
and any `u : L`, `∏_{r=0}^{p-1} (1 + C (u * ζ^r) * X) = 1 + C (u^p) * X^p`. -/
private lemma prod_one_add_root_pow (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) {ζ : L}
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) (u : L) :
    ∏ r : Fin p, (1 + C (u * ζ ^ r.1) * X) = 1 + C (u ^ p) * X ^ p := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hu : u = 0
  · subst hu
    simp [zero_pow hp.ne_zero]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hp.ne_zero] at hζp; exact zero_ne_one hζp
  have hprim : ∀ m : ℕ, 1 ≤ m → m < p → ζ ^ m ≠ 1 := fun m hm1 hmp hm_eq ↦ by
    have hcop : Nat.Coprime m p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm1 hmp)).symm
    have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p := by
      have h := Nat.gcd_eq_gcd_ab m p
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h
    have hζ_one : ζ = 1 := by
      calc ζ = ζ ^ (1 : ℤ) := (zpow_one ζ).symm
        _ = ζ ^ ((m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p) := by rw [← hbez]
        _ = (ζ ^ (m : ℤ)) ^ Nat.gcdA m p * (ζ ^ (p : ℤ)) ^ Nat.gcdB m p := by
              rw [zpow_add₀ hζ_ne, zpow_mul, zpow_mul]
        _ = (ζ ^ m) ^ Nat.gcdA m p * (ζ ^ p) ^ Nat.gcdB m p := by
              rw [zpow_natCast, zpow_natCast]
        _ = 1 := by rw [hm_eq, hζp, one_zpow, one_zpow, mul_one]
    exact hζ1 hζ_one
  have hinj_ζ : Function.Injective (fun r : Fin p ↦ ζ ^ r.1) := fun r₁ r₂ hEq ↦ by
    dsimp only at hEq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hd : ζ ^ (r₂.1 - r₁.1) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero r₁.1 hζ_ne)
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hEq]
      exact hprim (r₂.1 - r₁.1) (by omega) (by omega) hd
    · have hd : ζ ^ (r₁.1 - r₂.1) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero r₂.1 hζ_ne)
        rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, ← hEq]
      exact hprim (r₁.1 - r₂.1) (by omega) (by omega) hd
  let P : L[X] := 1 + C (u ^ p) * X ^ p
  let Q : L[X] := ∏ r : Fin p, (1 + C (u * ζ ^ r.1) * X)
  let h : L[X] := P - Q
  suffices hh : h = 0 by exact (sub_eq_zero.mp hh).symm
  by_contra hne
  have hP_deg : P.natDegree ≤ p := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_C_mul_X_pow_le (u ^ p) p
  have hQ_deg : Q.natDegree ≤ p := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ r : Fin p, (1 + C (u * ζ ^ r.1) * X).natDegree
        ≤ ∑ _r : Fin p, 1 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
      _ = p := by simp
  have hh_deg : h.natDegree ≤ p :=
    le_trans (Polynomial.natDegree_sub_le P Q) (max_le hP_deg hQ_deg)
  let α : Fin p → L := fun r ↦ -(u * ζ ^ r.1)⁻¹
  have hα_inj : Function.Injective α := fun r₁ r₂ hEq ↦ by
    have h1 : (u * ζ ^ r₁.1)⁻¹ = (u * ζ ^ r₂.1)⁻¹ := neg_inj.mp hEq
    have h2 : u * ζ ^ r₁.1 = u * ζ ^ r₂.1 := inv_inj.mp h1
    exact hinj_ζ (mul_left_cancel₀ hu h2)
  have h0_not : (0 : L) ∉ Finset.univ.image α := by
    intro hmem
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
    have hnz : -(u * ζ ^ r.1)⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hu (pow_ne_zero r.1 hζ_ne)))
    exact hnz hr
  let S : Finset L := insert 0 (Finset.univ.image α)
  have hS_card : S.card = p + 1 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hα_inj,
      Finset.card_univ, Fintype.card_fin]
  have hS_sub : S ⊆ h.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    rcases Finset.mem_insert.mp hx with rfl | hx_im
    · simp only [h, P, Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_prod, zero_pow hp.ne_zero, mul_zero, add_zero, Finset.prod_const_one,
        sub_self]
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx_im
      have hP_eval : P.eval (α r) = 0 := by
        simp only [P, α, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hp_odd.neg_pow, inv_pow, mul_pow, ← pow_mul, mul_comm r.1 p, pow_mul, hζp, one_pow,
          mul_one, mul_neg, mul_inv_cancel₀ (pow_ne_zero p hu), add_neg_cancel]
      have hQ_eval : Q.eval (α r) = 0 := by
        simp only [Q, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        simp only [α, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [mul_neg, mul_inv_cancel₀ (mul_ne_zero hu (pow_ne_zero r.1 hζ_ne)), add_neg_cancel]
      rw [Polynomial.eval_sub, hP_eval, hQ_eval, sub_self]
  have hle : p + 1 ≤ h.natDegree := by
    calc p + 1 = S.card := hS_card.symm
      _ ≤ h.roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ h.roots.card := Multiset.toFinset_card_le _
      _ ≤ h.natDegree := Polynomial.card_roots' h
  omega

/-- Common `p * k` factorization step for `gradedTraceLambdaPoly s (p * k)` when `s ^ (2 * p) = 1`
and `s ^ 2 ≠ 1`: every block of `p` consecutive weights collapses to `1 + C (u ^ p) * X ^ p`
with `u = s ^ (1 - (p * k : ℤ))`. -/
private lemma gradedTraceLambdaPoly_mul_prime_aux (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) (k : ℕ)
    {s : L} (hs_ne : s ≠ 0) (hs2p : s ^ (2 * p) = 1) (hs2 : s ^ 2 ≠ 1) :
    gradedTraceLambdaPoly s (p * k) =
      (1 + C ((s ^ (p : ℕ)) ^ (1 - ((p * k : ℕ) : ℤ))) * X ^ p) ^ k := by
  have hp : p.Prime := Fact.out
  rw [gradedTraceLambdaPoly_eq_prod]
  let e : Fin k × Fin p ≃ Fin (p * k) :=
    { toFun := fun qr ↦ ⟨qr.1.1 * p + qr.2.1, by nlinarith [qr.1.2, qr.2.2]⟩
      invFun := fun j ↦
        (⟨j.1 / p, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩, ⟨j.1 % p, Nat.mod_lt _ hp.pos⟩)
      left_inv := fun ⟨⟨q, hq⟩, ⟨r, hr⟩⟩ ↦ by
        apply Prod.ext <;> apply Fin.ext <;> dsimp
        · rw [mul_comm q p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr, add_zero]
        · rw [mul_comm q p, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      right_inv := fun ⟨j, hj⟩ ↦ Fin.ext (by
        dsimp; rw [mul_comm, Nat.div_add_mod]) }
  rw [← Fintype.prod_equiv e (fun qr ↦ 1 + C (s ^ (2 * ((e qr).1 : ℤ) -
      (((p * k : ℕ) : ℤ) - 1))) * X) _ (fun _ ↦ rfl), Fintype.prod_prod_type]
  let u : L := s ^ (1 - ((p * k : ℕ) : ℤ))
  have hinner : ∀ q : Fin k,
      ∏ r : Fin p, (1 + C (s ^ (2 * ((e (q, r)).1 : ℤ) - (((p * k : ℕ) : ℤ) - 1))) * X) =
        1 + C (u ^ p) * X ^ p := fun q ↦ by
    have hζp : (s ^ 2) ^ p = 1 := by rw [← pow_mul]; exact hs2p
    rw [← prod_one_add_root_pow p hp_odd hζp hs2 u]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    congr 2
    have hexp : 2 * ((e (q, r)).1 : ℤ) - (((p * k : ℕ) : ℤ) - 1) =
        ((2 * p : ℕ) : ℤ) * (q.1 : ℤ) + (1 - ((p * k : ℕ) : ℤ)) + ((2 * r.1 : ℕ) : ℤ) := by
      dsimp [e]; ring
    rw [hexp, zpow_add₀ hs_ne, zpow_add₀ hs_ne, zpow_mul]
    simp only [zpow_natCast, hs2p, one_pow, one_mul, pow_mul, u]
  simp_rw [hinner]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hup : u ^ p = (s ^ p) ^ (1 - ((p * k : ℕ) : ℤ)) := by
    dsimp [u]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [hup]

/-- **Target 4a (`results/half-spin-oddp-two-layer-symmetry.md` §3.3 & §5 Target 4, `s ^ p = +1`)**:
for every odd prime `p`, every `k : ℕ`, and every `s : L` with `s ^ p = 1` and `s ^ 2 ≠ 1`,
the graded trace polynomial of `Λ^*(J_{p k})` collapses identically to `(1 + X ^ p) ^ k`. -/
theorem gradedTraceLambdaPoly_mul_prime_of_pow_eq_one (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (k : ℕ) {s : L} (hsp : s ^ p = 1) (hs2 : s ^ 2 ≠ 1) :
    gradedTraceLambdaPoly s (p * k) = (1 + X ^ p) ^ k := by
  have hp : p.Prime := Fact.out
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hp.ne_zero] at hsp; exact zero_ne_one hsp
  have hs2p : s ^ (2 * p) = 1 := by rw [mul_comm, pow_mul, hsp, one_pow]
  rw [gradedTraceLambdaPoly_mul_prime_aux p hp_odd k hs_ne hs2p hs2, hsp, one_zpow,
    map_one, one_mul]

/-- **Target 4b (`results/half-spin-oddp-two-layer-symmetry.md` §3.3 & §5 Target 4, `s ^ p = -1`)**:
for every odd prime `p`, every `k : ℕ`, and every `s : L` with `s ^ p = -1` and `s ^ 2 ≠ 1`,
the graded trace polynomial of `Λ^*(J_{p k})` collapses identically to
`(1 + C ((-1) ^ (k + 1)) * X ^ p) ^ k`. -/
theorem gradedTraceLambdaPoly_mul_prime_of_pow_eq_neg_one (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (k : ℕ) {s : L} (hsp : s ^ p = -1) (hs2 : s ^ 2 ≠ 1) :
    gradedTraceLambdaPoly s (p * k) = (1 + C ((-1 : L) ^ (k + 1)) * X ^ p) ^ k := by
  have hp : p.Prime := Fact.out
  have hneg1_ne : (-1 : L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hp.ne_zero] at hsp; exact hneg1_ne hsp.symm
  have hs2p : s ^ (2 * p) = 1 := by rw [mul_comm, pow_mul, hsp]; norm_num
  rw [gradedTraceLambdaPoly_mul_prime_aux p hp_odd k hs_ne hs2p hs2, hsp]
  obtain ⟨t, ht⟩ := hp_odd
  have hexp : (1 : ℤ) - ((p * k : ℕ) : ℤ) =
      ((k + 1 : ℕ) : ℤ) + (2 : ℤ) * (-(((t + 1) * k : ℕ) : ℤ)) := by
    rw [ht]; push_cast; ring
  rw [hexp, zpow_add₀ hneg1_ne, zpow_natCast, zpow_mul,
    show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]

end GradedQBinomialTraceCollapse

end OddPJordan

