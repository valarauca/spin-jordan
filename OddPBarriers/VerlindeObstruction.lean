module

public import JordanCore.Defs
public import JordanCore.Exterior
public import JordanCore.Layers
public import JordanCore.PolySym
public import OddPJordan.GeneralP.SymPKoszul
public import Mathlib.Algebra.Polynomial.Basic
import JordanCore.Basic
import JordanCore.KrullSchmidt
import JordanCore.TensorJordan
import OddPJordan.Engine.TruncSym
import OddPJordan.Engine.VerPMonoidal
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.AlgebraMap
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegrallyClosed.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Verlinde-Shaped Proof Obstructions Separating Characteristic `3` from Odd Primes `p ≥ 5`

Formalizes the structural `Ver_p` obstructions separating `p = 3` (`Ver_3 ≃ sVec_K`) from every
odd prime `p ≥ 5` on top of `JordanCore.{TensorJordan, Exterior, Layers, PolySym}`,
`OddPJordan.Engine.{VerPMonoidal, TruncSym}`, and `OddPJordan.GeneralP.SymPKoszul`:

1. **Chebyshev / Fusion-Ring Obstruction**: `verChebyshev`, no integer/rational roots for `p ≥ 5`,
   `barrier_verP_no_int_fusion_hom`, `barrier_verP_no_rat_fusion_hom`,
   `barrier_verP_no_sVec_fusion_hom`, and the sharp `p = 3` contrast
   `ver3_sVec_fusion_invariant_exists`.
2. **Non-Pointedness & Non-Multiplicativity of Non-Free Layer Dimension (`p ≥ 5`)**:
   `barrier_verP_nonpointed_intermediate`, `barrier_verP_nonFreeLayerDim_not_mult`, and the
   `p = 3` contrast `ver3_nonFreeLayerDim_J2_mul` (reusing `JordanCore.verP_clebsch_gordan`).
3. **Failure of `(TS)` Single-Layer Concentration (`2 ≤ c ≤ p - 2`, `p ≥ 5`)**:
   `barrier_verP_TS_multiLayer_intermediate` and `barrier_verP_TS_multiLayer_J2_exact`.
4. **`T^p ≃ SymPModFrob` Bridge & Failure of `(TT)` Closure Even at `c = p - 1` (`p ≥ 5`)**:
   `truncSymPrimeEquivSymPModFrob`, `blockCount_truncSym_prime_jordanBlock_le_prime`,
   `barrier_verP_TT_degree_p_wrong_layer`, and `barrier_verP_TT_top_degree_exceeds_exterior`.
-/

namespace OddPBarriers

open Module Polynomial JordanCore OddPJordan
open scoped TensorProduct

section PrivateHelpers

variable {K : Type*} [Field K]

private lemma prodMap_sub_one_pow_eq_zero {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (n : ℕ) {u : Module.End K M} {v : Module.End K N}
    (hu : (u - 1) ^ n = 0) (hv : (v - 1) ^ n = 0) : (LinearMap.prodMap u v - 1) ^ n = 0 := by
  have hpow : ∀ k, LinearMap.prodMap (u - 1) (v - 1) ^ k =
      LinearMap.prodMap ((u - 1) ^ k) ((v - 1) ^ k) := fun k ↦ by
    induction k with | zero => ext <;> simp | succ k ih => rw [pow_succ', ih]; ext <;> simp [pow_succ']
  rw [show LinearMap.prodMap u v - 1 = LinearMap.prodMap (u - 1) (v - 1) by ext <;> simp, hpow, hu, hv]; ext <;> simp

private noncomputable def twoTensorEquivProd (c : ℕ) :
    ((Fin 2 → K) ⊗[K] (Fin c → K)) ≃ₗ[K] ((Fin c → K) × (Fin c → K)) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ K (fun (u : Fin 2 → K) (v : Fin c → K) ↦ (u 0 • v, u 1 • v))
      (fun _ _ _ ↦ by ext i <;> simp <;> ring) (fun _ _ _ ↦ by ext i <;> simp <;> ring)
      (fun _ _ _ ↦ by ext i <;> simp <;> ring) (fun _ _ _ ↦ by ext i <;> simp <;> ring)))
    { toFun := fun q ↦ Pi.single 0 (1 : K) ⊗ₜ[K] q.1 + Pi.single 1 (1 : K) ⊗ₜ[K] q.2
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, TensorProduct.tmul_smul] }
    (LinearMap.ext fun ⟨_, _⟩ ↦ by ext i <;> simp)
    (TensorProduct.ext' fun u v ↦ by
      conv_rhs => rw [show u = u 0 • Pi.single 0 (1 : K) + u 1 • Pi.single 1 (1 : K) by funext i; fin_cases i <;> simp]
      simp [TensorProduct.add_tmul, TensorProduct.smul_tmul'])

private lemma blockCount_extMap_two_twoTensor (c d : ℕ) :
    blockCount (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K c))) d =
      2 * blockCount (extMap 2 (jordanBlock K c)) d +
      blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) d := by
  have he : ∀ z, twoTensorEquivProd (K := K) c ((1 + LinearMap.lTensor (Fin 2 → K) (shift K c)) z) =
      LinearMap.prodMap (jordanBlock K c) (jordanBlock K c) (twoTensorEquivProd c z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => ext i <;> simp [twoTensorEquivProd, jordanBlock, smul_add]
    | add _ _ hx hy => simp [map_add, hx, hy]
  rw [blockCount_extMap_conj (twoTensorEquivProd (K := K) c) he 2 d, blockCount_extMap_prodMap, Fin.sum_univ_three]
  have h11 : blockCount (TensorProduct.map (extMap 1 (jordanBlock K c)) (extMap 1 (jordanBlock K c))) d =
      blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) d :=
    blockCount_tensor_congr (isUnipotent_extMap (isUnipotent_jordanBlock K c) 1) (isUnipotent_jordanBlock K c)
      (isUnipotent_extMap (isUnipotent_jordanBlock K c) 1) (isUnipotent_jordanBlock K c)
      (blockCount_extMap_one _) (blockCount_extMap_one _) d
  have h02 : blockCount (TensorProduct.map (extMap 0 (jordanBlock K c)) (extMap 2 (jordanBlock K c))) d =
      blockCount (extMap 2 (jordanBlock K c)) d := by
    rw [blockCount_tensor_congr (isUnipotent_extMap (isUnipotent_jordanBlock K c) 0) (isUnipotent_jordanBlock K 1)
      (isUnipotent_extMap (isUnipotent_jordanBlock K c) 2) (isUnipotent_extMap (isUnipotent_jordanBlock K c) 2)
      (fun e ↦ by rw [blockCount_extMap_zero, blockCount_jordanBlock K one_pos e]) (fun _ ↦ rfl) d,
      blockCount_tensor_jordanBlock_one_left]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, blockCount_tensor_comm _ (extMap 0 _), h02, h11]; omega

private noncomputable def mvPolyToTruncAlg (p w : ℕ) :
    MvPolynomial (Fin w) K →ₐ[K] TruncAlg K p (Fin w → K) :=
  MvPolynomial.aeval fun i : Fin w ↦ TruncAlg.ι K p (Fin w → K) (Pi.single i 1)

private lemma mvPolyToTruncAlg_polyAct (p w : ℕ) (u : Module.End K (Fin w → K)) (f : MvPolynomial (Fin w) K) :
    mvPolyToTruncAlg (K := K) p w (polyAct K u f) = TruncAlg.map (p := p) u (mvPolyToTruncAlg p w f) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, mvPolyToTruncAlg, polyAct, polyHom, MvPolynomial.aeval_X, map_sum, map_smul, TruncAlg.map_ι]
    simp_rw [← map_smul]; rw [← map_sum]; congr 1; funext j; simp [Finset.sum_apply, Pi.single_apply]) f

private lemma mvPolyToTruncAlg_mem_truncSym (p w d : ℕ) (g : PolyDeg K (Fin w) d) :
    mvPolyToTruncAlg (K := K) p w g.1 ∈ TruncSym K p (Fin w → K) d := by
  rw [g.1.as_sum, map_sum]; refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hdeg : ∑ i : Fin w, m i = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using g.2 (MvPolynomial.mem_support_iff.mp hm)
  rw [show MvPolynomial.monomial m (g.1.coeff m) = g.1.coeff m • MvPolynomial.monomial m 1 by simp [MvPolynomial.smul_monomial],
    map_smul, MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  refine Submodule.smul_mem _ _ ?_
  have hprod := TruncSym.prod_mem (K := K) (p := p) Finset.univ (fun i : Fin w ↦ TruncAlg.ι K p (Fin w → K) (Pi.single i 1) ^ m i)
    (fun i ↦ m i) fun i _ ↦ by simpa using TruncSym.pow_mem (TruncSym.ι_mem (p := p) (Pi.single i (1 : K))) (m i)
  rw [hdeg] at hprod; simpa [mvPolyToTruncAlg] using hprod

private lemma mvPolyToTruncAlg_comp_truncAlgEquiv (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (f : MvPolynomial (Fin w) K) :
    truncAlgEquivTruncPoly (K := K) p (Pi.basisFun K (Fin w)) (mvPolyToTruncAlg p w f) = truncMk K (Fin w) p f :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, mvPolyToTruncAlg, MvPolynomial.aeval_X]
    change TruncAlg.lift _ _ (TruncAlg.ι K p (Fin w → K) (Pi.basisFun K (Fin w) i)) = _
    rw [TruncAlg.lift_ι, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Basis.repr_self, Finsupp.single_eq_of_ne hji])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [Basis.repr_self]) f

private lemma finrank_bottomLayer_truncSym_one_tensor (p : ℕ) [Fact p.Prime] [CharP K p] (c b k : ℕ) :
    finrank K (BottomLayer (truncSymMap (K := K) p b (1 + LinearMap.lTensor (Fin 1 → K) (shift K c)) - 1) k) =
      finrank K (BottomLayer (truncSymMap (K := K) p b (jordanBlock K c) - 1) k) := by
  let e1 : ((Fin 1 → K) ⊗[K] (Fin c → K)) ≃ₗ[K] (Fin c → K) :=
    (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) K K) (LinearEquiv.refl K _)).trans (TensorProduct.lid K _)
  have he1 : ∀ z, e1 ((1 + LinearMap.lTensor (Fin 1 → K) (shift K c)) z) = jordanBlock K c (e1 z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with | tmul _ _ => simp [e1, jordanBlock, map_smul] | add _ _ hx hy => simp [map_add, hx, hy]
  exact (bottomLayerEquiv _ _ (truncSymMapLinearEquiv p b e1) (fun z ↦ Subtype.ext <| by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, Submodule.coe_sub, truncSymMapLinearEquiv_coe, truncSymMap_coe]
    congr 1; rw [← AlgHom.comp_apply, ← TruncAlg.map_comp, ← AlgHom.comp_apply, ← TruncAlg.map_comp]; congr 2; exact LinearMap.ext he1) k).finrank_eq

end PrivateHelpers

public section

/-! ### 1. Chebyshev Polynomials and No `ℤ`/`ℚ`/`sVec` Fusion Invariant (`p ≥ 5`) -/

section VerChebyshevAndFusionObstruction

/-- Monic Chebyshev polynomials of the second kind in `ℤ[X]`:
`P_0 = 1`, `P_1 = X`, `P_{n + 2} = X * P_{n + 1} - P_n`. -/
@[expose] noncomputable def verChebyshev : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * verChebyshev (n + 1) - verChebyshev n

/-- Contrast: in `ZMod p`, `x = -2` is always a root of `verChebyshev (p - 1)`. -/
theorem verChebyshev_eval_neg_two_zmod (p : ℕ) (hp : 1 ≤ p) :
    Polynomial.aeval (-2 : ZMod p) (verChebyshev (p - 1)) = 0 := by
  have hneg2 : ∀ k, (verChebyshev k).eval (-2) = (-1 : ℤ) ^ k * (k + 1 : ℤ) ∧
      (verChebyshev (k + 1)).eval (-2) = (-1 : ℤ) ^ (k + 1) * (k + 2 : ℤ) := fun k ↦ by
    induction k with
    | zero => simp [verChebyshev]
    | succ k ih => exact ⟨ih.2, by simp only [verChebyshev, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih.1, ih.2]; push_cast; ring⟩
  have hcast : Polynomial.aeval (-2 : ZMod p) (verChebyshev (p - 1)) = (((verChebyshev (p - 1)).eval (-2) : ℤ) : ZMod p) := by
    rw [show (-2 : ZMod p) = algebraMap ℤ (ZMod p) (-2) by simp, Polynomial.aeval_algebraMap_apply, eq_intCast]; congr 1
  rw [hcast, (hneg2 (p - 1)).1]; push_cast
  rw [show ((p - 1 : ℕ) : ZMod p) + 1 = 0 by rw [Nat.cast_sub hp, ZMod.natCast_self]; ring, mul_zero]

/-- Contrast at `p = 3`: `verChebyshev (3 - 1) = X^2 - 1` has roots `±1`. -/
theorem verChebyshev_two_eval_pm_one :
    (verChebyshev (3 - 1)).eval 1 = 0 ∧ (verChebyshev (3 - 1)).eval (-1) = 0 := by
  constructor <;> simp [verChebyshev]

/-- **Chebyshev Integer-Root Obstruction**: for every prime `p ≥ 5` and `n : ℤ`,
`(verChebyshev (p - 1)).eval n ≠ 0`. -/
theorem verChebyshev_eval_int_ne_zero_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℤ) :
    (verChebyshev (p - 1)).eval n ≠ 0 := by
  have hneg : ∀ (k : ℕ) (x : ℤ), (verChebyshev k).eval (-x) = (-1 : ℤ) ^ k * (verChebyshev k).eval x := fun k x ↦ by
    have h : ∀ j, (verChebyshev j).eval (-x) = (-1 : ℤ) ^ j * (verChebyshev j).eval x ∧
        (verChebyshev (j + 1)).eval (-x) = (-1 : ℤ) ^ (j + 1) * (verChebyshev (j + 1)).eval x := fun j ↦ by
      induction j with | zero => simp [verChebyshev] | succ j ih => exact ⟨ih.2, by simp only [verChebyshev, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ih.1, ih.2]; ring⟩
    exact (h k).1
  have hge2 : ∀ {x : ℤ}, 2 ≤ x → ∀ k : ℕ, (k + 1 : ℤ) ≤ (verChebyshev k).eval x := fun {x} hx k ↦ by
    have h : ∀ j : ℕ, (j + 1 : ℤ) ≤ (verChebyshev j).eval x ∧ (verChebyshev j).eval x + 1 ≤ (verChebyshev (j + 1)).eval x := fun j ↦ by
      induction j with
      | zero => simp [verChebyshev]; omega
      | succ j ih => exact ⟨by push_cast; linarith, by simp only [verChebyshev, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]; nlinarith⟩
    exact (h k).1
  have hone : ∀ k, (verChebyshev k).eval 1 = match k % 6 with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | _ => 0 := fun k ↦ by
    have h : ∀ j, ((verChebyshev j).eval 1 = match j % 6 with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | _ => 0) ∧
        ((verChebyshev (j + 1)).eval 1 = match (j + 1) % 6 with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | _ => 0) := fun j ↦ by
      induction j with
      | zero => simp [verChebyshev]
      | succ j ih =>
        refine ⟨ih.2, ?_⟩; simp only [verChebyshev, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, one_mul, ih.1, ih.2]
        have hmod : j % 6 < 6 := Nat.mod_lt j (by decide)
        rw [show (j + 1) % 6 = (j % 6 + 1) % 6 by omega, show (j + 2) % 6 = (j % 6 + 2) % 6 by omega]
        generalize j % 6 = r at hmod; interval_cases r <;> rfl
    exact (h k).1
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h3ndvd : ¬ 3 ∣ p := fun h3 ↦ by rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3 with rfl; omega
  by_cases hn2 : 2 ≤ n
  · have := hge2 hn2 (p - 1); omega
  · by_cases hnm2 : n ≤ -2
    · rw [show n = -(-n) by ring, hneg]; have := hge2 (by omega : 2 ≤ -n) (p - 1)
      intro h0; rcases mul_eq_zero.mp h0 with hpow | hev
      · exact pow_ne_zero (p - 1) (by decide : (-1 : ℤ) ≠ 0) hpow
      · omega
    · have hzero : ∀ m, (verChebyshev (2 * m)).eval 0 = (-1 : ℤ) ^ m := fun m ↦ by
        induction m with | zero => simp [verChebyshev] | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by omega, verChebyshev]; simp [ih]; ring
      have hmod : (p - 1) % 6 ≠ 2 ∧ (p - 1) % 6 ≠ 5 := by omega
      have hlt : (p - 1) % 6 < 6 := Nat.mod_lt (p - 1) (by decide)
      rcases (by omega : n = -1 ∨ n = 0 ∨ n = 1) with rfl | rfl | rfl
      · rw [show (-1 : ℤ) = -(1 : ℤ) by rfl, hneg, hone]; intro h0
        rcases mul_eq_zero.mp h0 with hpow | hev
        · exact pow_ne_zero (p - 1) (by decide : (-1 : ℤ) ≠ 0) hpow
        · generalize (p - 1) % 6 = r at hmod hlt hev; interval_cases r <;> simp at hmod hev
      · obtain ⟨m, hm⟩ := hp_odd; rw [show p - 1 = 2 * m by omega, hzero]; exact pow_ne_zero m (by decide : (-1 : ℤ) ≠ 0)
      · rw [hone]; generalize (p - 1) % 6 = r at hmod hlt; interval_cases r <;> simp at hmod ⊢

/-- **Chebyshev Rational-Root Obstruction**: for every prime `p ≥ 5` and `q : ℚ`,
`Polynomial.aeval q (verChebyshev (p - 1)) ≠ 0`. -/
theorem verChebyshev_eval_rat_ne_zero_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (q : ℚ) :
    Polynomial.aeval q (verChebyshev (p - 1)) ≠ 0 := by
  have hmonic : ∀ k, ((verChebyshev k).natDegree = k ∧ (verChebyshev k).Monic) ∧
      ((verChebyshev (k + 1)).natDegree = k + 1 ∧ (verChebyshev (k + 1)).Monic) := fun k ↦ by
    induction k with
    | zero => exact ⟨⟨Polynomial.natDegree_one, Polynomial.monic_one⟩, ⟨Polynomial.natDegree_X, Polynomial.monic_X⟩⟩
    | succ k ih =>
      have hm1 : (Polynomial.X * verChebyshev (k + 1)).Monic := Polynomial.monic_X.mul ih.2.2
      have hd1 : (Polynomial.X * verChebyshev (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.monic_X.natDegree_mul ih.2.2, Polynomial.natDegree_X, ih.2.1]; omega
      have hlt : (verChebyshev k).degree < (Polynomial.X * verChebyshev (k + 1)).degree := by
        rw [Polynomial.degree_eq_natDegree ih.1.2.ne_zero, Polynomial.degree_eq_natDegree hm1.ne_zero, ih.1.1, hd1]
        exact_mod_cast (by omega : k < k + 2)
      exact ⟨ih.2, by rw [verChebyshev, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [ih.1.1, hd1]; omega), hd1],
        hm1.sub_of_left hlt⟩
  intro hq
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (⟨verChebyshev (p - 1), (hmonic (p - 1)).1.2, hq⟩ : IsIntegral ℤ q)
  rw [← hn] at hq
  have hcast : Polynomial.aeval (algebraMap ℤ ℚ n) (verChebyshev (p - 1)) = (((verChebyshev (p - 1)).eval n : ℤ) : ℚ) := by
    rw [Polynomial.aeval_algebraMap_apply, eq_intCast]; congr 1
  rw [hcast, Int.cast_eq_zero] at hq
  exact verChebyshev_eval_int_ne_zero_of_prime_ge_five hp hp5 n hq

/-- The Grothendieck ring `K_0(sVec) = ℤ[ℤ/2]` of finite-dimensional super vector spaces. -/
@[ext] structure SVecK0 where even : ℤ; odd : ℤ deriving DecidableEq

namespace SVecK0
instance : Zero SVecK0 := ⟨⟨0, 0⟩⟩
instance : One SVecK0 := ⟨⟨1, 0⟩⟩
instance : Add SVecK0 := ⟨fun x y ↦ ⟨x.even + y.even, x.odd + y.odd⟩⟩
instance : Neg SVecK0 := ⟨fun x ↦ ⟨-x.even, -x.odd⟩⟩
instance : Sub SVecK0 := ⟨fun x y ↦ ⟨x.even - y.even, x.odd - y.odd⟩⟩
instance : Mul SVecK0 := ⟨fun x y ↦ ⟨x.even * y.even + x.odd * y.odd, x.even * y.odd + x.odd * y.even⟩⟩
instance : CommRing SVecK0 where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec
  mul_assoc _ _ _ := by ext <;> dsimp [HMul.hMul, Mul.mul] <;> ring
  one_mul _ := by ext <;> dsimp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one] <;> ring
  mul_one _ := by ext <;> dsimp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one] <;> ring
  mul_comm _ _ := by ext <;> dsimp [HMul.hMul, Mul.mul] <;> ring
  left_distrib _ _ _ := by ext <;> dsimp [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add] <;> ring
  right_distrib _ _ _ := by ext <;> dsimp [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add] <;> ring
  zero_mul _ := by ext <;> dsimp [HMul.hMul, Mul.mul, OfNat.ofNat, Zero.zero] <;> ring
  mul_zero _ := by ext <;> dsimp [HMul.hMul, Mul.mul, OfNat.ofNat, Zero.zero] <;> ring
/-- Total dimension ring homomorphism `K_0(sVec) →+* ℤ`, `(a, b) ↦ a + b`. -/
@[expose] def dimHom : SVecK0 →+* ℤ :=
  { toFun := fun x ↦ x.even + x.odd, map_one' := rfl, map_zero' := rfl
    map_mul' := fun _ _ ↦ by dsimp [HMul.hMul, Mul.mul]; ring
    map_add' := fun _ _ ↦ by dsimp [HAdd.hAdd, Add.add]; ring }
/-- Superdimension ring homomorphism `K_0(sVec) →+* ℤ`, `(a, b) ↦ a - b`. -/
@[expose] def sdimHom : SVecK0 →+* ℤ :=
  { toFun := fun x ↦ x.even - x.odd, map_one' := rfl, map_zero' := rfl
    map_mul' := fun _ _ ↦ by dsimp [HMul.hMul, Mul.mul]; ring
    map_add' := fun _ _ ↦ by dsimp [HAdd.hAdd, Add.add]; ring }
end SVecK0

universe u

/-- A `Ver_p` fusion-ring invariant valued in a commutative ring `R`. -/
structure IsVerPFusionInvariant (K : Type u) [Field K] (p : ℕ) (R : Type*) [CommRing R]
    (χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V], Module.End K V → R) : Prop where
  conj : ∀ {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W] {u : Module.End K V} {v : Module.End K W}
      (_ : (u - 1) ^ p = 0) (_ : (v - 1) ^ p = 0) (e : V ≃ₗ[K] W), (∀ x, e (u x) = v (e x)) → χ V u = χ W v
  one : χ (Fin 1 → K) (jordanBlock K 1) = 1
  vanish_Jp : χ (Fin p → K) (jordanBlock K p) = 0
  add : ∀ {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W] {u : Module.End K V} {v : Module.End K W},
      (u - 1) ^ p = 0 → (v - 1) ^ p = 0 → χ (V × W) (LinearMap.prodMap u v) = χ V u + χ W v
  mul : ∀ {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W] {u : Module.End K V} {v : Module.End K W},
      (u - 1) ^ p = 0 → (v - 1) ^ p = 0 → χ (V ⊗[K] W) (TensorProduct.map u v) = χ V u * χ W v

/-- Every `Ver_p` fusion-ring invariant satisfies `χ(J_c) = P_{c - 1}(χ(J_2))` for `1 ≤ c ≤ p`. -/
theorem isVerPFusionInvariant_jordanBlock_eq_chebyshev {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {R : Type*} [CommRing R]
    {χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V], Module.End K V → R}
    (hχ : IsVerPFusionInvariant K p R χ) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) :
    χ (Fin c → K) (jordanBlock K c) = Polynomial.aeval (χ (Fin 2 → K) (jordanBlock K 2)) (verChebyshev (c - 1)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpair : ∀ k, k + 1 ≤ p →
      χ (Fin (k + 1) → K) (jordanBlock K (k + 1)) = Polynomial.aeval (χ (Fin 2 → K) (jordanBlock K 2)) (verChebyshev k) ∧
      (k + 2 ≤ p → χ (Fin (k + 2) → K) (jordanBlock K (k + 2)) = Polynomial.aeval (χ (Fin 2 → K) (jordanBlock K 2)) (verChebyshev (k + 1))) := fun k ↦ by
    induction k with
    | zero => intro _; exact ⟨by simpa [verChebyshev] using hχ.one, fun _ ↦ by simp [verChebyshev]⟩
    | succ k ih =>
      intro hk1; have hprev := ih (by omega); refine ⟨hprev.2 hk1, fun hk2 ↦ ?_⟩
      have hpt := tensorMap_sub_one_pow_prime p (jordanBlock_sub_one_pow_eq_zero K hp2) (jordanBlock_sub_one_pow_eq_zero K (by omega : k + 2 ≤ p))
      have hpp := prodMap_sub_one_pow_eq_zero p (jordanBlock_sub_one_pow_eq_zero K (by omega : k + 3 ≤ p)) (jordanBlock_sub_one_pow_eq_zero K (by omega : k + 1 ≤ p))
      obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq ⟨p, hpt⟩ ⟨p, hpp⟩ fun d ↦ by
        rw [blockCount_tensor_jordanBlock_two_le_prime p (by omega : 1 ≤ k + 2) (by omega) d, blockCount_prodMap,
          blockCount_jordanBlock K (by omega : 0 < k + 3) d, blockCount_jordanBlock K (by omega : 0 < k + 1) d]
        simp [show k + 2 ≠ p by omega]
      have hEq := hχ.conj hpt hpp e he
      rw [hχ.mul (jordanBlock_sub_one_pow_eq_zero K hp2) (jordanBlock_sub_one_pow_eq_zero K (by omega)),
        hχ.add (jordanBlock_sub_one_pow_eq_zero K (by omega)) (jordanBlock_sub_one_pow_eq_zero K (by omega))] at hEq
      simp only [verChebyshev, map_sub, map_mul, Polynomial.aeval_X]; rw [← hprev.1, ← hprev.2 hk1]
      exact eq_sub_of_add_eq hEq.symm
  simpa [Nat.sub_add_cancel hc1] using (hpair (c - 1) (by omega)).1

/-- Every `Ver_p` fusion-ring invariant forces `χ(J_2)` to be a root of `verChebyshev (p - 1)`. -/
theorem isVerPFusionInvariant_chebyshev_eq_zero {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {R : Type*} [CommRing R] {χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V], Module.End K V → R}
    (hχ : IsVerPFusionInvariant K p R χ) :
    Polynomial.aeval (χ (Fin 2 → K) (jordanBlock K 2)) (verChebyshev (p - 1)) = 0 := by
  rw [← isVerPFusionInvariant_jordanBlock_eq_chebyshev p hχ (Fact.out : p.Prime).one_le le_rfl]; exact hχ.vanish_Jp

/-- **Barrier**: for every prime `p ≥ 5`, no `ℤ`-valued `Ver_p` fusion-ring invariant exists. -/
theorem barrier_verP_no_int_fusion_hom {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    ¬ ∃ χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V], Module.End K V → ℤ,
      IsVerPFusionInvariant K p ℤ χ := fun ⟨_, hχ⟩ ↦
  verChebyshev_eval_int_ne_zero_of_prime_ge_five Fact.out hp5 _
    (by simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using isVerPFusionInvariant_chebyshev_eq_zero p hχ)

/-- **Barrier**: for every prime `p ≥ 5`, no `ℚ`-valued `Ver_p` fusion-ring invariant exists. -/
theorem barrier_verP_no_rat_fusion_hom {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    ¬ ∃ χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V], Module.End K V → ℚ,
      IsVerPFusionInvariant K p ℚ χ := fun ⟨_, hχ⟩ ↦
  verChebyshev_eval_rat_ne_zero_of_prime_ge_five Fact.out hp5 _ (isVerPFusionInvariant_chebyshev_eq_zero p hχ)

/-- **Barrier**: for every prime `p ≥ 5`, no `K_0(sVec)`-valued `Ver_p` fusion-ring invariant exists. -/
theorem barrier_verP_no_sVec_fusion_hom {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    ¬ ∃ χ : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V], Module.End K V → SVecK0,
      IsVerPFusionInvariant K p SVecK0 χ := fun ⟨χ, hχ⟩ ↦
  barrier_verP_no_int_fusion_hom (K := K) p hp5 ⟨fun V _ _ _ u ↦ SVecK0.dimHom (χ V u),
    { conj := fun hu hv e he ↦ congrArg SVecK0.dimHom (hχ.conj hu hv e he)
      one := by rw [hχ.one, map_one]; vanish_Jp := by rw [hχ.vanish_Jp, map_zero]
      add := fun hu hv ↦ by rw [hχ.add hu hv, map_add]; mul := fun hu hv ↦ by rw [hχ.mul hu hv, map_mul] }⟩

/-- **Sharp `p = 3` contrast**: `u ↦ (dim F_1(u - 1), dim F_2(u - 1))` IS an `SVecK0`-valued
`Ver_3` fusion-ring invariant via `OddPJordan.ver3TensorEquiv₁` and `ver3TensorEquiv₂`. -/
theorem ver3_sVec_fusion_invariant_exists (K : Type u) [Field K] [CharP K 3] :
    IsVerPFusionInvariant K 3 SVecK0
      (fun _V _ _ _ u ↦ ⟨(finrank K (BottomLayer (u - 1) 1) : ℤ), (finrank K (BottomLayer (u - 1) 2) : ℤ)⟩) where
  conj _ _ e he := by
    have hsub : ∀ x, e ((_ - 1) x) = (_ - 1) (e x) := fun x ↦ by simp [he]
    ext <;> exact congrArg Nat.cast (bottomLayerEquiv _ _ e hsub _).finrank_eq
  one := by ext <;> simp [finrank_bottomLayer_eq_blockCount, blockCount_jordanBlock K one_pos, OfNat.ofNat, One.one]
  vanish_Jp := by ext <;> simp [finrank_bottomLayer_eq_blockCount, blockCount_jordanBlock K (by decide : 0 < 3), OfNat.ofNat, Zero.zero]
  add _ _ := by ext <;> simp [finrank_bottomLayer_eq_blockCount, blockCount_prodMap, HAdd.hAdd, Add.add]
  mul hu hv := by
    have htd : TensorProduct.map _ _ - 1 = tensorDiff (_ - 1) (_ - 1) := by
      have h1 := one_add_tensorDiff (_ - 1) (_ - 1); simp only [add_sub_cancel] at h1; rw [← h1, add_sub_cancel_left]
    rw [htd]; ext
    · rw [← (ver3TensorEquiv₁ hu hv).finrank_eq, Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct]; push_cast; rfl
    · rw [← (ver3TensorEquiv₂ hu hv).finrank_eq, Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct]; push_cast; rfl

end VerChebyshevAndFusionObstruction

/-! ### 2. Non-Pointedness & Non-Multiplicativity of Non-Free Layer Dimension (`p ≥ 5`) -/

section VerPNonPointedness

variable {K : Type*} [Field K]

/-- Total non-free `P`-layer dimension `∑_{c = 1}^{p - 1} dim F_c(u - 1)`. -/
@[expose] noncomputable def nonFreeLayerDim (K : Type*) [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (p : ℕ) (u : Module.End K V) : ℕ :=
  ∑ c ∈ Finset.Icc 1 (p - 1), finrank K (BottomLayer (u - 1) c)

/-- **Non-Pointedness Barrier**: for every odd prime `p ≥ 5` and intermediate `2 ≤ c ≤ p - 2`,
`J_c ⊗ J_c` has both `F_1` and `F_3` 1-dimensional (reusing `JordanCore.verP_clebsch_gordan`). -/
theorem barrier_verP_nonpointed_intermediate (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p)
    {c : ℕ} (hc2 : 2 ≤ c) (hcp2 : c ≤ p - 2) :
    blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) 1 = 1 ∧
    blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) 3 = 1 ∧
    finrank K (BottomLayer (TensorProduct.map (jordanBlock K c) (jordanBlock K c) - 1) 1) = 1 ∧
    finrank K (BottomLayer (TensorProduct.map (jordanBlock K c) (jordanBlock K c) - 1) 3) = 1 := by
  have h1 : blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) 1 = 1 := by
    rw [verP_clebsch_gordan p (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)]
    simp [show c + 1 ≤ c + 1 ∧ c + 1 ≤ 2 * p - 1 - c ∧ 1 + 1 ≤ c + c ∧ (c + c + 1) % 2 = 1 by omega]
  have h3 : blockCount (TensorProduct.map (jordanBlock K c) (jordanBlock K c)) 3 = 1 := by
    rw [verP_clebsch_gordan p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [show c + 1 ≤ c + 3 ∧ c + 3 ≤ 2 * p - 1 - c ∧ 3 + 1 ≤ c + c ∧ (c + c + 3) % 2 = 1 by omega]
  exact ⟨h1, h3, by rwa [finrank_bottomLayer_eq_blockCount _ le_rfl],
    by rwa [finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 3)]⟩

/-- **Non-Multiplicativity Barrier (`p ≥ 5`)**: `nonFreeLayerDim K p (J_2 ⊗ J_2) = 2 ≠ 1 * 1`. -/
theorem barrier_verP_nonFreeLayerDim_not_mult (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    nonFreeLayerDim K p (jordanBlock K 2) = 1 ∧
    nonFreeLayerDim K p (TensorProduct.map (jordanBlock K 2) (jordanBlock K 2)) = 2 ∧
    nonFreeLayerDim K p (TensorProduct.map (jordanBlock K 2) (jordanBlock K 2)) ≠
      nonFreeLayerDim K p (jordanBlock K 2) * nonFreeLayerDim K p (jordanBlock K 2) := by
  have hJ2 : nonFreeLayerDim K p (jordanBlock K 2) = 1 := by
    rw [nonFreeLayerDim, Finset.sum_eq_single 2
      (fun c hc hc2 ↦ by rw [finrank_bottomLayer_eq_blockCount _ (Finset.mem_Icc.mp hc).1, blockCount_jordanBlock K (by decide : 0 < 2) c]; simp [hc2])
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h),
      finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 2), blockCount_jordanBlock K (by decide : 0 < 2) 2]; simp
  have hJ22 : nonFreeLayerDim K p (TensorProduct.map (jordanBlock K 2) (jordanBlock K 2)) = 2 := by
    rw [nonFreeLayerDim, show Finset.Icc 1 (p - 1) = insert 1 (insert 3 ((Finset.Icc 1 (p - 1)).filter fun c ↦ c ≠ 1 ∧ c ≠ 3)) by
        ext c; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_filter]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_eq_zero fun c hc ↦ by
        rw [Finset.mem_filter] at hc
        rw [finrank_bottomLayer_eq_blockCount _ (Finset.mem_Icc.mp hc.1).1, blockCount_tensor_jordanBlock_two_le_prime p (by decide) (by omega) c]
        simp [show (2 : ℕ) ≠ p by omega, hc.2.1, hc.2.2],
      add_zero]
    have h13 := barrier_verP_nonpointed_intermediate (K := K) p hp5 le_rfl (by omega : 2 ≤ p - 2)
    rw [h13.2.2.1, h13.2.2.2]
  exact ⟨hJ2, hJ22, by rw [hJ2, hJ22]; decide⟩

/-- Sharp `p = 3` contrast: `nonFreeLayerDim K 3 (J_2 ⊗ J_2) = 1 = 1 * 1`. -/
theorem ver3_nonFreeLayerDim_J2_mul [CharP K 3] :
    nonFreeLayerDim K 3 (jordanBlock K 2) = 1 ∧
    nonFreeLayerDim K 3 (TensorProduct.map (jordanBlock K 2) (jordanBlock K 2)) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  constructor <;>
    simp [nonFreeLayerDim, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), finrank_bottomLayer_eq_blockCount,
      blockCount_jordanBlock K (by decide : 0 < 2), blockCount_tensor_jordanBlock_two_le_prime 3 (by decide) (by decide)]

end VerPNonPointedness

/-! ### 3. Failure of `(TS)` Single-Layer Concentration for `2 ≤ c ≤ p - 2` (`p ≥ 5`) -/

section TSFailureIntermediate

variable {K : Type*} [Field K]

/-- **Barrier (`(TS)` multi-layer mixing)**: for every odd prime `p ≥ 5` and `2 ≤ c ≤ p - 2`,
`⋀^2(K^2 ⊠ J_c^P)` has both `F_1 ≠ 0` and `F_3 ≠ 0`. -/
theorem barrier_verP_TS_multiLayer_intermediate (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p)
    {c : ℕ} (hc2 : 2 ≤ c) (hcp2 : c ≤ p - 2) :
    1 ≤ finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K c)) - 1) 1) ∧
    1 ≤ finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K c)) - 1) 3) := by
  have h13 := barrier_verP_nonpointed_intermediate (K := K) p hp5 hc2 hcp2
  rw [finrank_bottomLayer_eq_blockCount _ le_rfl, finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 3),
    blockCount_extMap_two_twoTensor c 1, blockCount_extMap_two_twoTensor c 3, h13.1, h13.2.1]; omega

/-- **Exact `c = 2` `(TS)` Multi-Layer Witness (`p ≥ 5`)**: `⋀^2(K^2 ⊠ J_2^P)` has
`dim F_1 = 3` and `dim F_3 = 1`. -/
theorem barrier_verP_TS_multiLayer_J2_exact (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K 2)) - 1) 1) = 3 ∧
    finrank K (BottomLayer (extMap 2 (1 + LinearMap.lTensor (Fin 2 → K) (shift K 2)) - 1) 3) = 1 := by
  have h13 := barrier_verP_nonpointed_intermediate (K := K) p hp5 le_rfl (by omega : 2 ≤ p - 2)
  have hbc : ∀ d, blockCount (extMap 2 (jordanBlock K 2)) d = if d = 1 then 1 else 0 := fun d ↦ by
    simpa [finrank_fin_fun] using blockCount_extMap_finrank (isUnipotent_jordanBlock K 2) d
  rw [finrank_bottomLayer_eq_blockCount _ le_rfl, finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 3),
    blockCount_extMap_two_twoTensor 2 1, blockCount_extMap_two_twoTensor 2 3, hbc 1, hbc 3, h13.1, h13.2.1]; simp

end TSFailureIntermediate

/-! ### 4. `T^p ≃ SymPModFrob` Bridge & Failure of `(TT)` Even at `c = p - 1` (`p ≥ 5`) -/

section TTFailureAtPSubOne

variable {K : Type*} [Field K]

/-- Canonical equivariant isomorphism `SymPModFrob K w p ≃ₗ[K] TruncSym K p (Fin w → K) p`. -/
noncomputable def truncSymPrimeEquivSymPModFrob (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) :
    SymPModFrob K w p ≃ₗ[K] TruncSym K p (Fin w → K) p := by
  let b := Pi.basisFun K (Fin w)
  let base : PolyDeg K (Fin w) p →ₗ[K] TruncSym K p (Fin w → K) p :=
    { toFun := fun g ↦ ⟨mvPolyToTruncAlg p w g.1, mvPolyToTruncAlg_mem_truncSym p w p g⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _); map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let f : SymPModFrob K w p →ₗ[K] TruncSym K p (Fin w → K) p :=
    Submodule.liftQ (frobSub K w p) base <| by
      rw [frobSub, purePSubmodule, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]; apply Subtype.ext
      change mvPolyToTruncAlg p w (MvPolynomial.X i ^ p) = 0
      rw [map_pow, mvPolyToTruncAlg, MvPolynomial.aeval_X, TruncAlg.ι_pow_p]
  refine LinearEquiv.ofBijective f ⟨?_, fun y ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
    rcases Submodule.Quotient.mk_surjective _ z with ⟨g, rfl⟩; rw [Submodule.Quotient.mk_eq_zero]
    have hmk0 : truncMk K (Fin w) p g.1 = 0 := by
      rw [← mvPolyToTruncAlg_comp_truncAlgEquiv p w g.1, congrArg Subtype.val (LinearMap.mem_ker.mp hz), map_zero]
    have hcoeff0 : ∀ α : Fin w → Fin p, g.1.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) = 0 := fun α ↦ by
      simpa [truncPolyEquivFun_truncMk] using congrFun (congrArg (truncPolyEquivFun K (Fin w) p) hmk0) α
    have hg_eq : g = ∑ i : Fin w, g.1.coeff (Finsupp.single i p) •
        (⟨MvPolynomial.X i ^ p, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (by simpa using (MvPolynomial.isHomogeneous_X K i).pow p)⟩ : PolyDeg K (Fin w) p) := by
      apply Subtype.ext; apply MvPolynomial.ext; intro m; rw [Submodule.coe_sum, MvPolynomial.coeff_sum]
      by_cases hm : m ∈ g.1.support
      · have hdeg : ∑ i : Fin w, m i = p := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using g.2 (MvPolynomial.mem_support_iff.mp hm)
        by_cases hlt : ∀ i : Fin w, m i < p
        · exact absurd (hcoeff0 fun i ↦ ⟨m i, hlt i⟩) (by
            have : Finsupp.equivFunOnFinite.symm (fun i ↦ m i) = m := by ext i; rfl
            rwa [this, ← MvPolynomial.mem_support_iff])
        · push_neg at hlt; obtain ⟨i₀, hi₀⟩ := hlt
          have hmi0 : m i₀ = p := le_antisymm (hdeg ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)) hi₀
          have hms : m = Finsupp.single i₀ p := by
            ext i; by_cases hi : i = i₀
            · subst hi; simp [hmi0]
            · simp only [Finsupp.single_eq_of_ne hi]
              have hle : m i + m i₀ ≤ ∑ j : Fin w, m j := by rw [← Finset.sum_pair hi]; exact Finset.sum_le_sum_of_subset (fun _ _ ↦ Finset.mem_univ _)
              omega
          subst hms; rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
            have hne : Finsupp.single i p ≠ Finsupp.single i₀ p := fun h ↦ by
              have := congrArg (fun d : Fin w →₀ ℕ ↦ d i) h; simp [hi, (Fact.out : p.Prime).ne_zero] at this
            simp [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, hne]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
          simp [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial]
      · have h0 := MvPolynomial.notMem_support_iff.mp hm; rw [h0]; symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [SetLike.val_smul, MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hEq <;> [subst hEq; skip] <;> simp [h0]
    rw [hg_eq]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · let cFun := truncSymCoordEquiv (K := K) p p b y
    let fPoly : MvPolynomial (Fin w) K := ∑ α : MonIdxTrunc (Fin w) p p,
      cFun α • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1) 1
    have hf_hom : fPoly ∈ MvPolynomial.homogeneousSubmodule (Fin w) K p := Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ <| MvPolynomial.isHomogeneous_monomial (1 : K) <| by
        rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]; exact α.2
    refine ⟨Submodule.Quotient.mk ⟨fPoly, hf_hom⟩, (truncSymCoordEquiv (K := K) p p b).injective <| funext fun α ↦ ?_⟩
    change truncPolyEquivFun K (Fin w) p ((truncAlgEquivTruncPoly p b) (mvPolyToTruncAlg p w fPoly)) α.1 = cFun α
    rw [mvPolyToTruncAlg_comp_truncAlgEquiv, truncPolyEquivFun_truncMk, MvPolynomial.coeff_sum, Finset.sum_eq_single α
      (fun β _ hβα ↦ by
        have hne : Finsupp.equivFunOnFinite.symm (fun i ↦ (β.1 i).1) ≠ Finsupp.equivFunOnFinite.symm (fun i ↦ (α.1 i).1) := fun h ↦
          hβα (Subtype.ext <| funext fun i ↦ Fin.ext (by simpa using congrArg (fun d : Fin w →₀ ℕ ↦ d i) h))
        simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hne]) (fun h ↦ absurd (Finset.mem_univ α) h)]
    simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]

theorem truncSymPrimeEquivSymPModFrob_map (p : ℕ) [Fact p.Prime] [CharP K p] (w : ℕ) (z : SymPModFrob K w p) :
    truncSymPrimeEquivSymPModFrob (K := K) p w (symPModFrobAct p w z) =
      truncSymMap p p (jordanBlock K w) (truncSymPrimeEquivSymPModFrob p w z) := by
  rcases Submodule.Quotient.mk_surjective _ z with ⟨g, rfl⟩
  exact Subtype.ext (mvPolyToTruncAlg_polyAct p w (jordanBlock K w) g.1)

/-- **General-`p` Degree-`p` Truncated Symmetric Power Jordan Type**:
`blockCount (truncSymMap p p (jordanBlock K w)) c = [c = p + 1 - w]` for `1 ≤ w ≤ p`, `1 ≤ c < p`. -/
theorem blockCount_truncSym_prime_jordanBlock_le_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hw1 : 1 ≤ w) (hwp : w ≤ p) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    blockCount (truncSymMap p p (jordanBlock K w)) c = if c = p + 1 - w then 1 else 0 := by
  rw [← blockCount_conj _ _ (truncSymPrimeEquivSymPModFrob (K := K) p w)
    (truncSymPrimeEquivSymPModFrob_map p w) c]
  exact symP_mod_frob_jordanBlock_le_prime p hp_odd hw1 hwp hc1 hcp

/-- **Barrier (`(TT)` degree-`p` wrong layer)**: for every odd prime `p ≥ 5`,
`T^p(J_1 ⊠ J_{p - 1}^P)` has `dim F_2 = 1` and `dim F_{p - 1} = 0`. -/
theorem barrier_verP_TT_degree_p_wrong_layer (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    finrank K (BottomLayer (truncSymMap (K := K) p p (1 + LinearMap.lTensor (Fin 1 → K) (shift K (p - 1))) - 1) 2) = 1 ∧
    finrank K (BottomLayer (truncSymMap (K := K) p p (1 + LinearMap.lTensor (Fin 1 → K) (shift K (p - 1))) - 1) (p - 1)) = 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [finrank_bottomLayer_truncSym_one_tensor, finrank_bottomLayer_truncSym_one_tensor,
    finrank_bottomLayer_eq_blockCount _ (by decide : 1 ≤ 2), finrank_bottomLayer_eq_blockCount _ (by omega : 1 ≤ p - 1),
    blockCount_truncSym_prime_jordanBlock_le_prime p hp_odd (by omega) (by omega) (by decide) (by omega),
    blockCount_truncSym_prime_jordanBlock_le_prime p hp_odd (by omega) (by omega) (by omega) (by omega)]
  simp [show p + 1 - (p - 1) = 2 by omega, show p - 1 ≠ 2 by omega]

/-- **Barrier (`(TT)` top degree exceeds exterior range)**: for every odd prime `p ≥ 5`,
`p + 1 < (p - 1)^2`, `dim F_1(T^{(p - 1)^2}(J_1 ⊠ J_{p - 1}^P)) = 1`, yet every `(b₁, b₂)`
with `b₁ + p * b₂ = (p - 1)^2` has `⋀^{b₁}(J_1) ⊗ ⋀^{b₂}(J_1) = 0`. -/
theorem barrier_verP_TT_top_degree_exceeds_exterior (p : ℕ) [Fact p.Prime] [CharP K p] (hp5 : 5 ≤ p) :
    p + 1 < (p - 1) ^ 2 ∧
    finrank K (BottomLayer (truncSymMap (K := K) p ((p - 1) ^ 2)
      (1 + LinearMap.lTensor (Fin 1 → K) (shift K (p - 1))) - 1) 1) = 1 ∧
    ∀ b₁ b₂ : ℕ, b₁ + p * b₂ = (p - 1) ^ 2 →
      finrank K ((⋀[K]^b₁ (Fin 1 → K)) ⊗[K] (⋀[K]^b₂ (Fin 1 → K))) = 0 := by
  have hdeg_gt : p + 1 < (p - 1) ^ 2 := by have := Nat.mul_le_mul_right (p - 1) (by omega : 4 ≤ p - 1); rw [sq]; omega
  have hdim1 : finrank K (TruncSym K p (Fin (p - 1) → K) ((p - 1) ^ 2)) = 1 := by
    rw [finrank_truncSym_eq p ((p - 1) ^ 2) (Pi.basisFun K (Fin (p - 1)))]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ ⟨p - 1, by omega⟩, by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]⟩,
      fun α ↦ Subtype.ext <| funext fun i ↦ Fin.ext ?_⟩
    have hle : ∀ j : Fin (p - 1), (α.1 j).1 ≤ p - 1 := fun j ↦ by have := (α.1 j).2; omega
    have hsum : ∑ j : Fin (p - 1), (α.1 j).1 = ∑ _j : Fin (p - 1), (p - 1) := by
      rw [α.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
    by_contra hne
    have := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩; omega
  have hF1 : finrank K (BottomLayer (truncSymMap (K := K) p ((p - 1) ^ 2)
      (1 + LinearMap.lTensor (Fin 1 → K) (shift K (p - 1))) - 1) 1) = 1 := by
    rw [finrank_bottomLayer_truncSym_one_tensor, finrank_bottomLayer_eq_blockCount _ le_rfl,
      eq_one_of_isUnipotent_of_finrank_le_one (isUnipotent_truncSymMap p (isUnipotent_jordanBlock K (p - 1)) _)
        (le_of_eq hdim1), blockCount_one, hdim1]; simp
  refine ⟨hdeg_gt, hF1, fun b₁ b₂ hb ↦ ?_⟩
  rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq, finrank_fin_fun]
  rcases (by by_contra h; push_neg at h; nlinarith : 1 < b₁ ∨ 1 < b₂) with h1 | h2 <;>
    simp [Nat.choose_eq_zero_of_lt (by assumption)]

end TTFailureAtPSubOne

end

end OddPBarriers
