module

public import OddPJordan.K2
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Pi

set_option linter.style.header false

/-!
# Base-change invariance, Schanuel/Heller shift, and permutation exterior powers

Reusable algebraic machinery supporting Kouwenhoven's `(K1)`, Theorem 1, and the Ten–Heller lemma
(COD-338 / COD-343):

1. **Base-change invariance (`blockCount_extMap_jordanBlock_eq_zmod`)**: for every prime `p` and
   every field `K` of characteristic `p`, `blockCount (extMap r (jordanBlock K d)) c` equals
   `blockCount (extMap r (jordanBlock (ZMod p) d)) c` (`results/half-spin-oddp-k1-proof.md` §3.1,
   `919926f`, refereed in `results/half-spin-oddp-k1-check.md` §3.1, `a60ee1e`).
2. **Schanuel / Heller shift (`heller_shift_blockCount`)**: for any short exact sequence
   `0 → A → F → B → 0` intertwining unipotent operators with `(f_F - 1)^q = 0` and `F` free
   (`∀ c ≠ q, blockCount f_F c = 0`), `blockCount f_A j = blockCount f_B (q - j)` for every
   `1 ≤ j < q`, proved purely via rank-nullity.
3. **Hopf shear (`blockCount_tensor_cycOp_free`)**: for any operator `g` with `g^q = 1`,
   `cycOp K q ⊗ g` is conjugate to `cycOp K q ⊗ 1`, hence free (`J_q ⊗ M ≅ (dim M) · J_q`).
4. **Cyclic group model `cycOp K q` and augmentation ideal `augIdeal K q`**: explicit
   isomorphisms `cycOp K (p^k) ≅ J_{p^k}` and `augIdealOp K (p^k) ≅ J_{p^k - 1}` in
   characteristic `p`, together with the `K`-algebra identity `∑_{j < q} u^j = (u - 1)^(q - 1)`.
5. **Signed permutation exterior powers (`blockCount_extMap_permOp_free`,
   `blockCount_extMap_permOp_prime`)**: orbit decomposition of `Λ^r(K[X])` for a free `C_{p^e}`-
   or `C_p`-action on `X`. Consequences:
   - `Λ^r(J_{p^k})` is free whenever `p ∤ r` (`blockCount_extMap_jordanBlock_prime_pow_free`).
   - **Heller-shift lemma** (`heller_shift_extMap_jordanBlock_sub_one`,
     `papers/oddp-parity-note/oddp-parity-note.md` §4, `a392de0`): for `q = p^k`, `k ≥ 1`,
     `p ∤ r`, and `1 ≤ j < q`,
     `blockCount (Λ^r J_{q-1}) j = blockCount (Λ^(r-1) J_{q-1}) (q - j)`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct BigOperators

/-! ### 1. Base-change invariance of `rankSeq` and `blockCount` -/

section BaseChange

/-- Extension of scalars distributes over binary products: `(K ⊗ P) × (K ⊗ Q) ≃ₗ[K] K ⊗ (P × Q)`. -/
private noncomputable def prodBaseChangeEquiv (K₀ K P Q : Type*) [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup P] [Module K₀ P] [AddCommGroup Q] [Module K₀ Q] :
    ((K ⊗[K₀] P) × (K ⊗[K₀] Q)) ≃ₗ[K] (K ⊗[K₀] (P × Q)) :=
  LinearEquiv.ofLinearMap
    (((LinearMap.inl K₀ P Q).baseChange K).coprod ((LinearMap.inr K₀ P Q).baseChange K))
    (((LinearMap.fst K₀ P Q).baseChange K).prod ((LinearMap.snd K₀ P Q).baseChange K))
    (by
      refine LinearMap.ext fun z ↦ ?_
      refine TensorProduct.inductionOn z (fun c pq ↦ ?_) (fun u v hu hv ↦ ?_)
      · rcases pq with ⟨p, q⟩
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.prod_apply,
          LinearMap.coprod_apply, Function.prod_apply, LinearMap.baseChange_tmul,
          LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply]
        rw [← TensorProduct.tmul_add]
        simp
      · rw [map_add, map_add, hu, hv])
    (by
      refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
      have hx : ∀ z : K ⊗[K₀] P,
          (((LinearMap.fst K₀ P Q).baseChange K).prod ((LinearMap.snd K₀ P Q).baseChange K))
            (((LinearMap.inl K₀ P Q).baseChange K) z) = (z, 0) := fun z ↦
        TensorProduct.inductionOn z (fun c p ↦ by simp) (fun u v hu hv ↦ by
          simp [map_add, hu, hv])
      have hy : ∀ z : K ⊗[K₀] Q,
          (((LinearMap.fst K₀ P Q).baseChange K).prod ((LinearMap.snd K₀ P Q).baseChange K))
            (((LinearMap.inr K₀ P Q).baseChange K) z) = (0, z) := fun z ↦
        TensorProduct.inductionOn z (fun c q ↦ by simp) (fun u v hu hv ↦ by
          simp [map_add, hu, hv])
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coprod_apply, map_add,
        hx x, hy y, Prod.mk_add_mk, add_zero, zero_add])

/-- Extension of scalars along a field homomorphism preserves the rank of a linear map. -/
theorem finrank_range_baseChange {K₀ K M₀ N₀ : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup M₀] [Module K₀ M₀] [FiniteDimensional K₀ M₀]
    [AddCommGroup N₀] [Module K₀ N₀] [FiniteDimensional K₀ N₀]
    (g : M₀ →ₗ[K₀] N₀) :
    finrank K (LinearMap.range (g.baseChange K)) = finrank K₀ (LinearMap.range g) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range g)
  let eM : (C × LinearMap.ker g) ≃ₗ[K₀] M₀ :=
    Submodule.prodEquivOfIsCompl C (LinearMap.ker g) hC.symm
  let eN : (LinearMap.range g × D) ≃ₗ[K₀] N₀ :=
    Submodule.prodEquivOfIsCompl (LinearMap.range g) D hD
  have hC_inj : Function.Injective (g.comp C.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, hc⟩ hgc
    have hmem : c ∈ LinearMap.ker g ⊓ C := ⟨hgc, hc⟩
    rw [hC.disjoint.eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hC_surj : Function.Surjective (g.rangeRestrict.comp C.subtype) := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    have hmem : x ∈ LinearMap.ker g ⊔ C := by rw [hC.codisjoint.eq_top]; trivial
    obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hmem
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    simp [LinearMap.mem_ker.mp hk]
  let isoC : C ≃ₗ[K₀] LinearMap.range g :=
    LinearEquiv.ofBijective (g.rangeRestrict.comp C.subtype)
      ⟨fun a b h ↦ hC_inj (congrArg Subtype.val h), hC_surj⟩
  have hconj : ∀ x : C × LinearMap.ker g,
      eN.symm (g (eM x)) = (isoC x.1, 0) := by
    rintro ⟨⟨c, hc⟩, ⟨k, hk⟩⟩
    apply eN.injective
    rw [eN.apply_symm_apply]
    change g (c + k) = g c + 0
    rw [map_add, LinearMap.mem_ker.mp hk, add_zero]
  let eM_K : ((K ⊗[K₀] C) × (K ⊗[K₀] LinearMap.ker g)) ≃ₗ[K] (K ⊗[K₀] M₀) :=
    (prodBaseChangeEquiv K₀ K C (LinearMap.ker g)).trans (eM.baseChange K₀ K _ _)
  let eN_K : ((K ⊗[K₀] LinearMap.range g) × (K ⊗[K₀] D)) ≃ₗ[K] (K ⊗[K₀] N₀) :=
    (prodBaseChangeEquiv K₀ K (LinearMap.range g) D).trans (eN.baseChange K₀ K _ _)
  let model : ((K ⊗[K₀] C) × (K ⊗[K₀] LinearMap.ker g)) →ₗ[K]
      ((K ⊗[K₀] LinearMap.range g) × (K ⊗[K₀] D)) :=
    LinearMap.prodMap (isoC.baseChange K₀ K _ _).toLinearMap 0
  have hconj_K : eN_K.toLinearMap.comp model = (g.baseChange K).comp eM_K.toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    rcases p with ⟨x, y⟩
    have hx : eN_K (model (x, 0)) = (g.baseChange K) (eM_K (x, 0)) := by
      refine TensorProduct.inductionOn x (fun a c ↦ ?_) (fun u v hu hv ↦ ?_)
      · change eN_K (a ⊗ₜ[K₀] isoC c, 0) = (g.baseChange K) (eM_K (a ⊗ₜ[K₀] c, 0))
        have hL : eN_K (a ⊗ₜ[K₀] isoC c, 0) = a ⊗ₜ[K₀] eN (isoC c, 0) := by
          simp [eN_K, prodBaseChangeEquiv]
        have hR : eM_K (a ⊗ₜ[K₀] c, 0) = a ⊗ₜ[K₀] eM (c, 0) := by
          simp [eM_K, prodBaseChangeEquiv]
        rw [hL, hR, LinearMap.baseChange_tmul]
        congr 1
        have := congrArg eN (hconj (c, 0))
        simpa using this.symm
      · have h1 : (u + v, (0 : K ⊗[K₀] LinearMap.ker g)) = (u, 0) + (v, 0) := by simp
        rw [h1, map_add, map_add, map_add, map_add, hu, hv]
    have hy : eN_K (model (0, y)) = (g.baseChange K) (eM_K (0, y)) := by
      refine TensorProduct.inductionOn y (fun a k ↦ ?_) (fun u v hu hv ↦ ?_)
      · have hL : model (0, a ⊗ₜ[K₀] k) = 0 := by simp [model]
        have hR : eM_K (0, a ⊗ₜ[K₀] k) = a ⊗ₜ[K₀] eM (0, k) := by
          simp [eM_K, prodBaseChangeEquiv]
        rw [hL, map_zero, hR, LinearMap.baseChange_tmul]
        have hg0 : g (eM (0, k)) = 0 := by
          change g (0 + k.1) = 0
          rw [zero_add, LinearMap.mem_ker.mp k.2]
        rw [hg0, TensorProduct.tmul_zero]
      · have h1 : ((0 : K ⊗[K₀] C), u + v) = (0, u) + (0, v) := by simp
        rw [h1, map_add, map_add, map_add, map_add, hu, hv]
    have hsplit : (x, y) = (x, 0) + (0, y) := by simp
    change eN_K (model (x, y)) = (g.baseChange K) (eM_K (x, y))
    rw [hsplit, map_add, map_add, map_add, map_add, hx, hy]
  have hrange_eq : finrank K (LinearMap.range (g.baseChange K)) =
      finrank K (LinearMap.range model) := by
    have hcomp : g.baseChange K =
        eN_K.toLinearMap.comp (model.comp eM_K.symm.toLinearMap) := by
      rw [← LinearMap.comp_assoc, hconj_K, LinearMap.comp_assoc]
      simp
    rw [hcomp, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr eM_K.symm.surjective, Submodule.map_top]
    exact eN_K.finrank_map_eq _
  have hmodel_range : finrank K (LinearMap.range model) =
      finrank K (K ⊗[K₀] LinearMap.range g) := by
    let eR : (K ⊗[K₀] LinearMap.range g) ≃ₗ[K] LinearMap.range model :=
      LinearEquiv.ofBijective
        ((LinearMap.inl K (K ⊗[K₀] LinearMap.range g) (K ⊗[K₀] D)).codRestrict
          (LinearMap.range model) (fun z ↦ ⟨((isoC.baseChange K₀ K _ _).symm z, 0), by
            refine Prod.ext ?_ (by simp [model])
            exact (isoC.baseChange K₀ K _ _).apply_symm_apply z⟩))
        ⟨fun a b h ↦ by
            have := congrArg (fun p : LinearMap.range model ↦ p.1.1) h
            exact this,
          by
            rintro ⟨_, ⟨⟨x, y⟩, rfl⟩⟩
            refine ⟨(isoC.baseChange K₀ K _ _) x, Subtype.ext ?_⟩
            change ((isoC.baseChange K₀ K _ _) x, (0 : K ⊗[K₀] D)) =
              ((isoC.baseChange K₀ K _ _) x, 0)
            rfl⟩
    exact eR.symm.finrank_eq
  rw [hrange_eq, hmodel_range, Module.finrank_tensorProduct, Module.finrank_self, one_mul]

/-- Mapping a matrix along a field homomorphism `φ : K₀ →+* K` preserves `rankSeq`. -/
theorem rankSeq_mapMatrix {K₀ K ι : Type*} [Field K₀] [Field K] [Fintype ι] [DecidableEq ι]
    (φ : K₀ →+* K) (A : Matrix ι ι K₀) (j : ℕ) :
    rankSeq (φ.mapMatrix A).toLin' j = rankSeq A.toLin' j := by
  let _ : Algebra K₀ K := φ.toAlgebra
  have hpow' : ((φ.mapMatrix A).toLin' - 1) ^ j = (φ.mapMatrix ((A - 1) ^ j)).toLin' := by
    change (Matrix.toLinAlgEquiv' (φ.mapMatrix A) - 1) ^ j =
      Matrix.toLinAlgEquiv' (φ.mapMatrix ((A - 1) ^ j))
    rw [map_pow, map_sub, map_one, ← map_one Matrix.toLinAlgEquiv', ← map_sub, ← map_pow]
  have hpow0 : (A.toLin' - 1) ^ j = ((A - 1) ^ j).toLin' := by
    change (Matrix.toLinAlgEquiv' A - 1) ^ j = Matrix.toLinAlgEquiv' ((A - 1) ^ j)
    rw [← map_one Matrix.toLinAlgEquiv', ← map_sub, ← map_pow]
  rw [rankSeq, rankSeq, hpow', hpow0]
  set B : Matrix ι ι K₀ := (A - 1) ^ j
  let toF : (K ⊗[K₀] (ι → K₀)) →ₗ[K] (ι → K) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c ↦
          { toFun := fun v i ↦ c * φ (v i)
            map_add' := fun u w ↦ by funext i; simp [mul_add]
            map_smul' := fun r v ↦ by
              funext i
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
                Algebra.smul_def, RingHom.algebraMap_toAlgebra]
              ring }
        map_add' := fun c₁ c₂ ↦ by ext v i; simp [add_mul]
        map_smul' := fun r c ↦ by ext v i; simp [mul_assoc] }
  let invF : (ι → K) →ₗ[K] (K ⊗[K₀] (ι → K₀)) :=
    (Pi.basisFun K ι).constr K fun i ↦ (1 : K) ⊗ₜ[K₀] Pi.single i (1 : K₀)
  let e : (K ⊗[K₀] (ι → K₀)) ≃ₗ[K] (ι → K) :=
    LinearEquiv.ofLinearMap toF invF
      (by
        apply (Pi.basisFun K ι).ext
        intro i
        funext k
        change toF (invF (Pi.basisFun K ι i)) k = Pi.basisFun K ι i k
        have hinv : invF (Pi.basisFun K ι i) = (1 : K) ⊗ₜ[K₀] Pi.single i (1 : K₀) :=
          Basis.constr_basis (Pi.basisFun K ι) K _ i
        rw [hinv]
        simp [toF, Pi.single_apply, apply_ite φ])
      (by
        refine LinearMap.ext fun z ↦ ?_
        refine TensorProduct.inductionOn z (fun c v ↦ ?_) (fun u w hu hw ↦ ?_)
        · simp only [LinearMap.comp_apply, LinearMap.id_apply]
          have h1 : toF (c ⊗ₜ[K₀] v) = ∑ i : ι, (c * φ (v i)) • Pi.single i (1 : K) := by
            funext k; simp [toF, Finset.sum_apply, Pi.single_apply]
          rw [h1, map_sum]
          have hv : v = ∑ i : ι, v i • Pi.single i (1 : K₀) := by
            funext k; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hv]
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]
          have hinv : invF (Pi.single i (1 : K)) = (1 : K) ⊗ₜ[K₀] Pi.single i (1 : K₀) := by
            rw [← Pi.basisFun_apply K ι i]
            exact Basis.constr_basis (Pi.basisFun K ι) K _ i
          rw [hinv, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
            Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm (φ (v i)) c]
        · rw [map_add, map_add, hu, hw])
  have he_apply : ∀ (a : K) (w : ι → K₀) (t : ι), e (a ⊗ₜ[K₀] w) t = a * φ (w t) :=
    fun a w t ↦ rfl
  have hconj : e.toLinearMap.comp (B.toLin'.baseChange K) =
      (φ.mapMatrix B).toLin'.comp e.toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    refine TensorProduct.inductionOn z (fun c v ↦ ?_) (fun u w hu hw ↦ ?_)
    · funext i
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.baseChange_tmul, he_apply]
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [he_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      ring
    · rw [map_add, map_add, hu, hw]
  have hr : finrank K (LinearMap.range (φ.mapMatrix B).toLin') =
      finrank K (LinearMap.range (B.toLin'.baseChange K)) :=
    finrank_range_eq_of_conj (B.toLin'.baseChange K) (φ.mapMatrix B).toLin' e hconj
  rw [hr, finrank_range_baseChange]

/-- **Base-change invariance of `Λ^r(J_d)`** (`results/half-spin-oddp-k1-proof.md` §3.1, `919926f`,
refereed in `results/half-spin-oddp-k1-check.md` §3.1, `a60ee1e`): for every prime `p`, every field
`K` of characteristic `p`, and all `d, r, c : ℕ`, the Jordan block multiplicity of `J_c` in
`Λ^r(J_d)` over `K` equals its multiplicity over `ZMod p`. -/
theorem blockCount_extMap_jordanBlock_eq_zmod {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (d r c : ℕ) :
    blockCount (extMap r (jordanBlock K d)) c =
      blockCount (extMap r (jordanBlock (ZMod p) d)) c := by
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  let A₀ : Matrix (Fin d) (Fin d) (ZMod p) :=
    LinearMap.toMatrix' (jordanBlock (ZMod p) d)
  have hA₀ : A₀.toLin' = jordanBlock (ZMod p) d := by
    simp [A₀]
  have hAK : (φ.mapMatrix A₀).toLin' = jordanBlock K d := by
    apply (Pi.basisFun K (Fin d)).ext
    intro j
    funext i
    simp only [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      RingHom.mapMatrix_apply, Matrix.map_apply, A₀, LinearMap.toMatrix'_apply, jordanBlock,
      LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift, LinearMap.pi_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one]
      split_ifs with h
      · simp [Pi.single_apply, apply_ite φ]
      · simp [Pi.single_apply, apply_ite φ]
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  let b₀ := (Pi.basisFun (ZMod p) (Fin d)).exteriorPower r
  let bK := (Pi.basisFun K (Fin d)).exteriorPower r
  let M₀ := LinearMap.toMatrix b₀ b₀ (extMap r (jordanBlock (ZMod p) d))
  let MK := LinearMap.toMatrix bK bK (extMap r (jordanBlock K d))
  have hM : φ.mapMatrix M₀ = MK := by
    change φ.mapMatrix (LinearMap.toMatrix b₀ b₀ (exteriorPower.map r (jordanBlock (ZMod p) d))) =
      LinearMap.toMatrix bK bK (exteriorPower.map r (jordanBlock K d))
    rw [← hA₀, ← hAK]
    exact RingHom.map_toMatrix_exteriorPower φ r A₀
  have hconj₀ : ∀ j, rankSeq (extMap r (jordanBlock (ZMod p) d)) j = rankSeq M₀.toLin' j := by
    intro j
    have h1 : ∀ z, b₀.equivFun (extMap r (jordanBlock (ZMod p) d) z) = M₀.toLin' (b₀.equivFun z) :=
      fun z ↦ by
        have := LinearMap.toMatrix_mulVec_repr b₀ b₀ (extMap r (jordanBlock (ZMod p) d)) z
        simpa [M₀, Matrix.toLin'_apply] using this.symm
    have hsub : ∀ w, b₀.equivFun ((extMap r (jordanBlock (ZMod p) d) - 1) w) =
        (M₀.toLin' - 1) (b₀.equivFun w) := fun w ↦ by
      simp [LinearMap.sub_apply, map_sub, h1]
    have hpow : b₀.equivFun.toLinearMap.comp ((extMap r (jordanBlock (ZMod p) d) - 1) ^ j) =
        ((M₀.toLin' - 1) ^ j).comp b₀.equivFun.toLinearMap := by
      refine LinearMap.ext fun z ↦ ?_
      induction j generalizing z with
      | zero => simp
      | succ j ih =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pow_succ',
          Module.End.mul_apply] at ih ⊢
        rw [hsub, ih]
    exact (finrank_range_eq_of_conj _ _ b₀.equivFun hpow).symm
  have hconjK : ∀ j, rankSeq (extMap r (jordanBlock K d)) j = rankSeq MK.toLin' j := by
    intro j
    have h1 : ∀ z, bK.equivFun (extMap r (jordanBlock K d) z) = MK.toLin' (bK.equivFun z) :=
      fun z ↦ by
        have := LinearMap.toMatrix_mulVec_repr bK bK (extMap r (jordanBlock K d)) z
        simpa [MK, Matrix.toLin'_apply] using this.symm
    have hsub : ∀ w, bK.equivFun ((extMap r (jordanBlock K d) - 1) w) =
        (MK.toLin' - 1) (bK.equivFun w) := fun w ↦ by
      simp [LinearMap.sub_apply, map_sub, h1]
    have hpow : bK.equivFun.toLinearMap.comp ((extMap r (jordanBlock K d) - 1) ^ j) =
        ((MK.toLin' - 1) ^ j).comp bK.equivFun.toLinearMap := by
      refine LinearMap.ext fun z ↦ ?_
      induction j generalizing z with
      | zero => simp
      | succ j ih =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pow_succ',
          Module.End.mul_apply] at ih ⊢
        rw [hsub, ih]
    exact (finrank_range_eq_of_conj _ _ bK.equivFun hpow).symm
  have hr : ∀ j, rankSeq (extMap r (jordanBlock K d)) j =
      rankSeq (extMap r (jordanBlock (ZMod p) d)) j := fun j ↦ by
    rw [hconjK, hconj₀, ← hM, rankSeq_mapMatrix]
  simp [blockCount, hr]

end BaseChange

/-! ### 2. Schanuel / Heller shift via pure rank-nullity -/

section HellerShift

variable {K A F B M : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup F] [Module K F]
  [AddCommGroup B] [Module K B] [AddCommGroup M] [Module K M]

/-- Telescoping formula for `rankSeq` in terms of `blockCount` when `(f - 1) ^ q = 0`:
for all `k ≤ q`, `rankSeq f k = ∑ c ∈ Finset.Icc (k + 1) q, (c - k) * blockCount f c`. -/
theorem rankSeq_eq_sum_blockCount_of_pow_eq_zero [FiniteDimensional K M]
    {f : Module.End K M} {q : ℕ} (hq : (f - 1) ^ q = 0) :
    ∀ k, k ≤ q → rankSeq f k = ∑ c ∈ Finset.Icc (k + 1) q, (c - k) * blockCount f c := by
  have hrq : ∀ j, q ≤ j → rankSeq f j = 0 := fun j hj ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [rankSeq, pow_add, hq, zero_mul, LinearMap.range_zero, finrank_bot]
  have hdiff : ∀ j, j ≤ q →
      rankSeq f j - rankSeq f (j + 1) = ∑ c ∈ Finset.Icc (j + 1) q, blockCount f c := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero =>
      have hjq : j = q := by omega
      rw [hjq, hrq q le_rfl, hrq (q + 1) (by omega), Nat.sub_self,
        Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    | succ d ih =>
      have hj1 : j + 1 ≤ q := by omega
      have hrec := ih (j + 1) hj1 (by omega)
      rw [show j + 1 + 1 = j + 2 from rfl] at hrec
      have hIcc : Finset.Icc (j + 1) q = insert (j + 1) (Finset.Icc (j + 2) q) := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : j + 1 ∉ Finset.Icc (j + 2) q := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ← hrec]
      have hbc : blockCount f (j + 1) =
          (rankSeq f j - rankSeq f (j + 1)) - (rankSeq f (j + 1) - rankSeq f (j + 2)) := by
        simp [blockCount]
      have hconv := rankSeq_convex f (d := j + 1) (by omega)
      rw [Nat.add_sub_cancel, show j + 1 + 1 = j + 2 from rfl] at hconv
      rw [hbc]
      omega
  intro k hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have hkq : k = q := by omega
    rw [hkq, hrq q le_rfl, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ d ih =>
    have hk1 : k + 1 ≤ q := by omega
    have hrec := ih (k + 1) hk1 (by omega)
    have hanti := rankSeq_succ_le f k
    have hstep := hdiff k hk
    have hsum : ∑ c ∈ Finset.Icc (k + 1) q, (c - k) * blockCount f c =
        ∑ c ∈ Finset.Icc (k + 1) q, blockCount f c +
          ∑ c ∈ Finset.Icc (k + 2) q, (c - (k + 1)) * blockCount f c := by
      have hIcc : Finset.Icc (k + 1) q = insert (k + 1) (Finset.Icc (k + 2) q) := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc (k + 2) q := by simp
      rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Nat.add_sub_cancel_left,
        one_mul, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      simp only [Finset.mem_Icc] at hc
      have h1 : c - k = 1 + (c - (k + 1)) := by omega
      rw [h1, add_mul, one_mul]
    rw [hsum, ← hstep, ← hrec]
    omega

/-- On a free `K[t]/(t^q)`-module (`(fF - 1)^q = 0` and `∀ c ≠ q, blockCount fF c = 0`),
for every `k ≤ q`, `rankSeq fF k = (q - k) * blockCount fF q`,
`finrank K (ker (fF - 1)^k) = k * blockCount fF q`, and
`range ((fF - 1)^(q - k)) = ker ((fF - 1)^k)`. -/
theorem free_module_rank_ker_range [FiniteDimensional K F] {fF : Module.End K F} {q : ℕ}
    (hq : (fF - 1) ^ q = 0) (hfree : ∀ c, c ≠ q → blockCount fF c = 0) :
    (∀ k, k ≤ q → rankSeq fF k = (q - k) * blockCount fF q) ∧
    (∀ k, k ≤ q → finrank K (LinearMap.ker ((fF - 1) ^ k)) = k * blockCount fF q) ∧
    (∀ k, k ≤ q → LinearMap.range ((fF - 1) ^ (q - k)) = LinearMap.ker ((fF - 1) ^ k)) := by
  have hrank : ∀ k, k ≤ q → rankSeq fF k = (q - k) * blockCount fF q := by
    intro k hk
    rw [rankSeq_eq_sum_blockCount_of_pow_eq_zero hq k hk]
    by_cases hkq : k = q
    · subst hkq
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.sub_self, zero_mul]
    · rw [Finset.sum_eq_single q]
      · intro c _ hcq; rw [hfree c hcq, mul_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  have hdim : finrank K F = q * blockCount fF q := by
    have h0 := hrank 0 (Nat.zero_le q)
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top,
      Nat.sub_zero] at h0
    exact h0
  have hker : ∀ k, k ≤ q → finrank K (LinearMap.ker ((fF - 1) ^ k)) = k * blockCount fF q := by
    intro k hk
    have hrn := LinearMap.finrank_range_add_finrank_ker ((fF - 1) ^ k)
    change rankSeq fF k + finrank K (LinearMap.ker ((fF - 1) ^ k)) = finrank K F at hrn
    rw [hrank k hk, hdim] at hrn
    have hq_split : q * blockCount fF q = (q - k) * blockCount fF q + k * blockCount fF q := by
      rw [← add_mul, Nat.sub_add_cancel hk]
    omega
  have hkr : ∀ k, k ≤ q →
      LinearMap.range ((fF - 1) ^ (q - k)) = LinearMap.ker ((fF - 1) ^ k) := by
    intro k hk
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hk, hq,
        LinearMap.zero_apply]
    · change rankSeq fF (q - k) = finrank K (LinearMap.ker ((fF - 1) ^ k))
      rw [hrank (q - k) (Nat.sub_le q k), hker k hk, Nat.sub_sub_self hk]
  exact ⟨hrank, hker, hkr⟩

/-- **Schanuel / Heller shift for short exact sequences**: if `0 → A →[ι] F →[π] B → 0` is exact
and intertwines `fA, fF, fB`, where `(fF - 1)^q = 0` and `F` is free
(`∀ c ≠ q, blockCount fF c = 0`), then for every `1 ≤ j < q`,
`blockCount fA j = blockCount fB (q - j)` and `blockCount fB j = blockCount fA (q - j)`. -/
theorem heller_shift_blockCount [FiniteDimensional K A] [FiniteDimensional K F]
    [FiniteDimensional K B] {fA : Module.End K A} {fF : Module.End K F}
    {fB : Module.End K B} {q : ℕ} (ι : A →ₗ[K] F) (π : F →ₗ[K] B)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hexact : LinearMap.range ι = LinearMap.ker π)
    (hι_map : ∀ a, ι (fA a) = fF (ι a)) (hπ_map : ∀ x, π (fF x) = fB (π x))
    (hq : (fF - 1) ^ q = 0) (hfree : ∀ c, c ≠ q → blockCount fF c = 0) :
    (∀ j, 1 ≤ j → j < q → blockCount fA j = blockCount fB (q - j)) ∧
    (∀ j, 1 ≤ j → j < q → blockCount fB j = blockCount fA (q - j)) := by
  have hι_pow : ∀ (k : ℕ) a, ι (((fA - 1) ^ k) a) = ((fF - 1) ^ k) (ι a) := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      simp [LinearMap.sub_apply, map_sub, hι_map]
  have hπ_pow : ∀ (k : ℕ) x, π (((fF - 1) ^ k) x) = ((fB - 1) ^ k) (π x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      simp [LinearMap.sub_apply, map_sub, hπ_map]
  obtain ⟨hrF, hkerF, hkrF⟩ := free_module_rank_ker_range hq hfree
  set m := blockCount fF q
  have hdim_ses : finrank K A + finrank K B = q * m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, ← hexact,
      LinearMap.finrank_range_of_inj hι_inj] at hrn
    have h0 := hrF 0 (Nat.zero_le q)
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top,
      Nat.sub_zero] at h0
    omega
  -- Core rank identity: for every `0 ≤ k ≤ q`,
  -- `rankSeq fB k + finrank K A = (q - k) * m + rankSeq fA (q - k)`.
  have hrank_id : ∀ k, k ≤ q →
      rankSeq fB k + finrank K A = (q - k) * m + rankSeq fA (q - k) := by
    intro k hk
    let P : Submodule K F := (LinearMap.ker ((fB - 1) ^ k)).comap π
    have hdimP1 : finrank K P = finrank K (LinearMap.ker ((fB - 1) ^ k)) + finrank K A := by
      let πP : P →ₗ[K] LinearMap.ker ((fB - 1) ^ k) :=
        LinearMap.codRestrict _ (π.comp P.subtype) (fun x ↦ x.2)
      have hsurjP : Function.Surjective πP := by
        rintro ⟨b, hb⟩
        obtain ⟨x, rfl⟩ := hπ_surj b
        exact ⟨⟨x, hb⟩, rfl⟩
      have hkerP : finrank K (LinearMap.ker πP) = finrank K A := by
        let e : A ≃ₗ[K] LinearMap.ker πP :=
          LinearEquiv.ofBijective
            (LinearMap.codRestrict _
              (LinearMap.codRestrict _ ι (fun a ↦ by
                change π (ι a) ∈ LinearMap.ker ((fB - 1) ^ k)
                have h0 : π (ι a) = 0 := by
                  rw [← LinearMap.mem_ker, ← hexact]; exact ⟨a, rfl⟩
                rw [h0]; exact Submodule.zero_mem _))
              (fun a ↦ Subtype.ext (by
                change π (ι a) = 0
                rw [← LinearMap.mem_ker, ← hexact]; exact ⟨a, rfl⟩)))
            ⟨fun a₁ a₂ h ↦ hι_inj (congrArg (fun z ↦ z.1.1) h), by
              rintro ⟨⟨x, _⟩, hx⟩
              have hx0 : π x = 0 := congrArg Subtype.val hx
              have hx_mem : x ∈ LinearMap.range ι := by rw [hexact]; exact hx0
              obtain ⟨a, rfl⟩ := hx_mem
              exact ⟨a, rfl⟩⟩
        exact e.symm.finrank_eq
      have hrn := LinearMap.finrank_range_add_finrank_ker πP
      rw [LinearMap.range_eq_top.mpr hsurjP, finrank_top, hkerP] at hrn
      omega
    let g : P →ₗ[K] F := ((fF - 1) ^ k).comp P.subtype
    have hker_g : finrank K (LinearMap.ker g) = k * m := by
      let e : LinearMap.ker ((fF - 1) ^ k) ≃ₗ[K] LinearMap.ker g :=
        LinearEquiv.ofBijective
          (LinearMap.codRestrict _
            (LinearMap.codRestrict _ (LinearMap.ker ((fF - 1) ^ k)).subtype (fun x ↦ by
              change ((fB - 1) ^ k) (π x.1) = 0
              rw [← hπ_pow k, LinearMap.mem_ker.mp x.2, map_zero]))
            (fun x ↦ LinearMap.mem_ker.mp x.2))
          ⟨fun a b h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h), by
            rintro ⟨⟨x, _⟩, hx⟩
            exact ⟨⟨x, hx⟩, rfl⟩⟩
      rw [← e.finrank_eq, hkerF k hk]
    have hrange_g : LinearMap.range g =
        Submodule.map ι (LinearMap.ker ((fA - 1) ^ (q - k))) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        have hy_kerπ : ((fF - 1) ^ k) x ∈ LinearMap.ker π := by
          change π (((fF - 1) ^ k) x) = 0
          rw [hπ_pow k]
          exact hx
        rw [← hexact] at hy_kerπ
        obtain ⟨a, ha⟩ := hy_kerπ
        refine ⟨a, ?_, ha⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        apply hι_inj
        rw [hι_pow (q - k), ha, map_zero]
        have hy_ran : ((fF - 1) ^ k) x ∈ LinearMap.range ((fF - 1) ^ k) := ⟨x, rfl⟩
        have hkr' := hkrF (q - k) (Nat.sub_le q k)
        rw [Nat.sub_sub_self hk] at hkr'
        rw [hkr'] at hy_ran
        exact hy_ran
      · rintro ⟨a, ha, rfl⟩
        have hia_ker : ι a ∈ LinearMap.ker ((fF - 1) ^ (q - k)) := by
          rw [LinearMap.mem_ker, ← hι_pow (q - k), LinearMap.mem_ker.mp ha, map_zero]
        have hkr' := hkrF (q - k) (Nat.sub_le q k)
        rw [Nat.sub_sub_self hk] at hkr'
        rw [← hkr'] at hia_ker
        obtain ⟨x, hx⟩ := hia_ker
        have hxP : x ∈ P := by
          change ((fB - 1) ^ k) (π x) = 0
          rw [← hπ_pow k, hx, ← LinearMap.mem_ker, ← hexact]
          exact ⟨a, rfl⟩
        exact ⟨⟨x, hxP⟩, hx⟩
    have hdim_range_g : finrank K (LinearMap.range g) =
        finrank K (LinearMap.ker ((fA - 1) ^ (q - k))) := by
      rw [hrange_g]
      exact (Submodule.equivMapOfInjective ι hι_inj _).symm.finrank_eq
    have hrn_g := LinearMap.finrank_range_add_finrank_ker g
    rw [hdim_range_g, hker_g, hdimP1] at hrn_g
    have hrnA := LinearMap.finrank_range_add_finrank_ker ((fA - 1) ^ (q - k))
    have hrnB := LinearMap.finrank_range_add_finrank_ker ((fB - 1) ^ k)
    change rankSeq fA (q - k) + finrank K (LinearMap.ker ((fA - 1) ^ (q - k))) = finrank K A at hrnA
    change rankSeq fB k + finrank K (LinearMap.ker ((fB - 1) ^ k)) = finrank K B at hrnB
    have hq_split : q * m = (q - k) * m + k * m := by rw [← add_mul, Nat.sub_add_cancel hk]
    omega
  have hmain : ∀ j, 1 ≤ j → j < q → blockCount fB j = blockCount fA (q - j) := by
    intro j hj1 hjq
    have h1 := hrank_id (j - 1) (by omega)
    have h2 := hrank_id j (by omega)
    have h3 := hrank_id (j + 1) (by omega)
    have he1 : q - (j - 1) = q - j + 1 := by omega
    have he3 : q - (j + 1) = q - j - 1 := by omega
    rw [he1] at h1
    rw [he3] at h3
    have ha1 := rankSeq_antitone fB (by omega : j - 1 ≤ j)
    have ha2 := rankSeq_succ_le fB j
    have ha3 := rankSeq_antitone fA (by omega : q - j - 1 ≤ q - j)
    have ha4 := rankSeq_succ_le fA (q - j)
    have hm1 : (q - j + 1) * m = (q - j) * m + m := by
      rw [add_mul, one_mul]
    have hm3 : (q - j) * m = (q - j - 1) * m + m := by
      have : q - j = (q - j - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [add_mul, one_mul]
    rw [hm1] at h1
    rw [hm3] at h2
    simp only [blockCount]
    omega
  refine ⟨fun j hj1 hjq ↦ ?_, hmain⟩
  have h := hmain (q - j) (by omega) (by omega)
  rw [Nat.sub_sub_self (by omega)] at h
  exact h.symm

end HellerShift

/-! ### 3. Cyclic group model `cycOp`, augmentation ideal, Hopf shear, and permutations -/

section CyclicAndPerm

/-- Prime powers are nonzero. -/
instance instNeZeroPrimePow (p : ℕ) [Fact p.Prime] (k : ℕ) : NeZero (p ^ k) :=
  ⟨(pow_pos (Fact.out : p.Prime).pos k).ne'⟩

variable (K : Type*) [Field K]

/-- The cyclic shift operator on `K[C_q] = (ZMod q → K)` sending `e_g ↦ e_{g + 1}`,
i.e. `(cycOp K q v) g = v (g - 1)`. -/
def cycOp (q : ℕ) : Module.End K (ZMod q → K) where
  toFun v g := v (g - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {K}

@[simp]
theorem cycOp_apply (q : ℕ) (v : ZMod q → K) (g : ZMod q) :
    cycOp K q v g = v (g - 1) := rfl

theorem cycOp_single (q : ℕ) [NeZero q] (g : ZMod q) (c : K) :
    cycOp K q (Pi.single g c) = Pi.single (g + 1) c := by
  funext x
  simp only [cycOp_apply, Pi.single_apply]
  by_cases h : x - 1 = g
  · have hx : x = g + 1 := eq_add_of_sub_eq h
    simp [hx]
  · have hx : x ≠ g + 1 := fun hx ↦ h (by rw [hx, add_sub_cancel_right])
    simp [h, hx]

theorem cycOp_pow_apply (q n : ℕ) (v : ZMod q → K) (g : ZMod q) :
    (cycOp K q ^ n) v g = v (g - (n : ZMod q)) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, cycOp_apply, Nat.cast_succ, sub_sub]

theorem cycOp_pow_single (q : ℕ) [NeZero q] (n : ℕ) (g : ZMod q) (c : K) :
    (cycOp K q ^ n) (Pi.single g c) = Pi.single (g + (n : ZMod q)) c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, cycOp_single, Nat.cast_succ, add_assoc]

theorem cycOp_pow_eq_one (q : ℕ) [NeZero q] : cycOp K q ^ q = 1 := by
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  rw [cycOp_pow_apply, ZMod.natCast_self, sub_zero, Module.End.one_apply]

/-- In a `K`-algebra of characteristic `p`, for `q = p ^ k` (`k : ℕ`),
`∑ j : Fin q, u ^ j.1 = (u - 1) ^ (q - 1)`. -/
theorem sum_pow_eq_sub_one_pow_pred {R : Type*} [Ring R] [Algebra K R]
    (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (u : R) :
    ∑ j : Fin (p ^ k), u ^ j.1 = (u - 1) ^ (p ^ k - 1) := by
  have hp : p.Prime := Fact.out
  have hq : 1 ≤ p ^ k := pow_pos hp.pos k
  have hpoly : (∑ j ∈ Finset.range (p ^ k), (Polynomial.X : Polynomial K) ^ j) =
      (Polynomial.X - 1) ^ (p ^ k - 1) := by
    have hmul : (∑ j ∈ Finset.range (p ^ k), (Polynomial.X : Polynomial K) ^ j) *
        (Polynomial.X - 1) = (Polynomial.X - 1) ^ (p ^ k - 1) * (Polynomial.X - 1) := by
      rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hq, sub_pow_char_pow_of_commute p k
        (Commute.one_right Polynomial.X), one_pow]
    have hne : (Polynomial.X - 1 : Polynomial K) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    exact mul_right_cancel₀ hne hmul
  have heval := congrArg (Polynomial.aeval u) hpoly
  simp only [map_sum, map_pow, map_sub, map_one, Polynomial.aeval_X] at heval
  rw [← heval, Fin.sum_univ_eq_sum_range (fun j ↦ u ^ j) (p ^ k)]

/-- **Hopf shear isomorphism**: for any unipotent operator `g` on `M` with `g ^ q = 1`,
`TensorProduct.map (cycOp K q) g` is conjugate to `TensorProduct.map (cycOp K q) 1`. -/
noncomputable def cycOpTensorShear {M : Type*} [AddCommGroup M] [Module K M]
    (q : ℕ) [NeZero q] (g : Module.End K M) (hg : g ^ q = 1) :
    ((ZMod q → K) ⊗[K] M) ≃ₗ[K] ((ZMod q → K) ⊗[K] M) :=
  let toB : (ZMod q → K) →ₗ[K] M →ₗ[K] ((ZMod q → K) ⊗[K] M) :=
    (Pi.basisFun K (ZMod q)).constr K fun a ↦
      LinearMap.comp (TensorProduct.mk K (ZMod q → K) M (Pi.single a 1)) (g ^ (q - a.val))
  let invB : (ZMod q → K) →ₗ[K] M →ₗ[K] ((ZMod q → K) ⊗[K] M) :=
    (Pi.basisFun K (ZMod q)).constr K fun a ↦
      LinearMap.comp (TensorProduct.mk K (ZMod q → K) M (Pi.single a 1)) (g ^ a.val)
  have hgi : ∀ a : ZMod q, (g ^ a.val) * (g ^ (q - a.val)) = 1 := fun a ↦ by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt a.val_lt), hg]
  have hig : ∀ a : ZMod q, (g ^ (q - a.val)) * (g ^ a.val) = 1 := fun a ↦ by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt a.val_lt), hg]
  LinearEquiv.ofLinearMap (TensorProduct.lift toB) (TensorProduct.lift invB)
    (by
      apply TensorProduct.ext'
      intro v m
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      have hv : v = ∑ a : ZMod q, v a • Pi.single a (1 : K) := by
        funext x; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [TensorProduct.sum_tmul, map_sum, map_sum]
      conv_rhs => rw [hv]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← TensorProduct.smul_tmul', map_smul, map_smul]
      congr 1
      have h1 : TensorProduct.lift invB (Pi.single a (1 : K) ⊗ₜ[K] m) =
          Pi.single a (1 : K) ⊗ₜ[K] (g ^ a.val) m := by
        simp [invB]
      have h2 : TensorProduct.lift toB (Pi.single a (1 : K) ⊗ₜ[K] (g ^ a.val) m) =
          Pi.single a (1 : K) ⊗ₜ[K] (g ^ (q - a.val)) ((g ^ a.val) m) := by
        simp [toB]
      rw [h1, h2, ← Module.End.mul_apply, hig a, Module.End.one_apply])
    (by
      apply TensorProduct.ext'
      intro v m
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      have hv : v = ∑ a : ZMod q, v a • Pi.single a (1 : K) := by
        funext x; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [TensorProduct.sum_tmul, map_sum, map_sum]
      conv_rhs => rw [hv]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← TensorProduct.smul_tmul', map_smul, map_smul]
      congr 1
      have h1 : TensorProduct.lift toB (Pi.single a (1 : K) ⊗ₜ[K] m) =
          Pi.single a (1 : K) ⊗ₜ[K] (g ^ (q - a.val)) m := by
        simp [toB]
      have h2 : TensorProduct.lift invB (Pi.single a (1 : K) ⊗ₜ[K] (g ^ (q - a.val)) m) =
          Pi.single a (1 : K) ⊗ₜ[K] (g ^ a.val) ((g ^ (q - a.val)) m) := by
        simp [invB]
      rw [h1, h2, ← Module.End.mul_apply, hgi a, Module.End.one_apply])

theorem cycOpTensorShear_map {M : Type*} [AddCommGroup M] [Module K M]
    (q : ℕ) [NeZero q] (g : Module.End K M) (hg : g ^ q = 1) (z : (ZMod q → K) ⊗[K] M) :
    cycOpTensorShear q g hg (TensorProduct.map (cycOp K q) g z) =
      TensorProduct.map (cycOp K q) 1 (cycOpTensorShear q g hg z) := by
  have hlin : (cycOpTensorShear q g hg).toLinearMap.comp (TensorProduct.map (cycOp K q) g) =
      (TensorProduct.map (cycOp K q) 1).comp (cycOpTensorShear q g hg).toLinearMap := by
    apply TensorProduct.ext'
    intro v m
    have hv : v = ∑ a : ZMod q, v a • Pi.single a (1 : K) := by
      funext x; simp [Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, TensorProduct.sum_tmul, map_sum, map_sum,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [LinearEquiv.coe_coe, TensorProduct.map_tmul, cycOp_single]
    have hto : ∀ (b : ZMod q) (w : M),
        cycOpTensorShear q g hg (Pi.single b (1 : K) ⊗ₜ[K] w) =
          Pi.single b (1 : K) ⊗ₜ[K] (g ^ (q - b.val)) w := fun b w ↦ by
      simp [cycOpTensorShear]
    rw [hto (a + 1) (g m), hto a m, TensorProduct.map_tmul, cycOp_single, Module.End.one_apply]
    congr 1
    rw [← Module.End.mul_apply, ← pow_succ]
    have hq_pos : 0 < q := NeZero.pos q
    have ha_lt : a.val < q := a.val_lt
    by_cases hwrap : a.val + 1 = q
    · have ha1 : (a + 1).val = 0 := by
        have h1 : (a + 1 : ZMod q) = ((a.val + 1 : ℕ) : ZMod q) := by simp
        rw [h1, hwrap, ZMod.natCast_self, ZMod.val_zero]
      rw [ha1, Nat.sub_zero, pow_succ, hg, one_mul]
      have : q - a.val = 1 := by omega
      rw [this, pow_one]
    · have ha1 : (a + 1).val = a.val + 1 := by
        have h1 : (a + 1 : ZMod q) = ((a.val + 1 : ℕ) : ZMod q) := by simp
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [ha1]
      have : q - (a.val + 1) + 1 = q - a.val := by omega
      rw [this]
  exact LinearMap.congr_fun hlin z

/-- `cycOp K (p^k)` is conjugate to `jordanBlock K (p^k)` in characteristic `p`, via the explicit
basis `e_j ↦ (cycOp - 1)^(q - 1 - j) (e_0)`. -/
noncomputable def cycOpEquiv (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    (Fin (p ^ k) → K) ≃ₗ[K] (ZMod (p ^ k) → K) := by
  classical
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let N := cycOp K q - 1
  have hNq : N ^ q = 0 := by
    rw [show N = cycOp K q - 1 from rfl, sub_one_pow_prime_pow p (cycOp K q) k,
      cycOp_pow_eq_one q, sub_self]
  let f : (Fin q → K) →ₗ[K] (ZMod q → K) :=
    (Pi.basisFun K (Fin q)).constr K fun j ↦ (N ^ (q - 1 - j.1)) (Pi.single 0 1)
  have hNtop : (N ^ (q - 1)) (Pi.single (0 : ZMod q) (1 : K)) = fun _ ↦ 1 := by
    rw [show N = cycOp K q - 1 from rfl, ← sum_pow_eq_sub_one_pow_pred (K := K) p k (cycOp K q)]
    funext g
    simp only [LinearMap.coe_sum, Finset.sum_apply, cycOp_pow_single, zero_add]
    rw [Finset.sum_eq_single ⟨g.val, g.val_lt⟩]
    · simp
    · intro j _ hj
      have hne : g ≠ (j.1 : ZMod q) := by
        intro h
        apply hj
        apply Fin.ext
        have := congrArg ZMod.val h
        simpa [ZMod.val_natCast_of_lt j.2] using this.symm
      exact Pi.single_eq_of_ne hne 1
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hvne
    have hex : ∃ j : Fin q, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hvne (funext hall)
    let S : Finset (Fin q) := Finset.univ.filter fun j ↦ v j ≠ 0
    have hSne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ := S.max' hSne
    have hj₀_mem : v j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hgt : ∀ j : Fin q, j₀ < j → v j = 0 := fun j hj ↦ by
      by_contra hne
      have := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      exact not_lt_of_ge this hj
    have hv_sum : f v = ∑ j : Fin q, v j • (N ^ (q - 1 - j.1)) (Pi.single 0 1) := by
      have hv' : v = ∑ j : Fin q, v j • Pi.single j (1 : K) := by
        funext x; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv']
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      congr 1
      simp [f]
    have hkill := congrArg (N ^ j₀.1) hv
    rw [map_zero, hv_sum, map_sum] at hkill
    rw [Finset.sum_eq_single j₀] at hkill
    · rw [map_smul, ← Module.End.mul_apply, ← pow_add,
        show j₀.1 + (q - 1 - j₀.1) = q - 1 by omega, hNtop] at hkill
      have h0 := congrFun hkill 0
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h0
      exact hj₀_mem h0
    · intro j _ hjne
      by_cases hlt : j < j₀
      · rw [map_smul, ← Module.End.mul_apply, ← pow_add]
        have hge : q ≤ j₀.1 + (q - 1 - j.1) := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
        rw [ht, pow_add, hNq, zero_mul, LinearMap.zero_apply, smul_zero]
      · have hgt' : j₀ < j := lt_of_le_of_ne (not_lt.mp hlt) hjne.symm
        rw [hgt j hgt', zero_smul, map_zero]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hfin : finrank K (Fin q → K) = finrank K (ZMod q → K) := by
    rw [finrank_fin_fun, Module.finrank_fintype_fun_eq_card, ZMod.card q]
  exact LinearEquiv.ofBijective f
    ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hf_inj⟩

theorem cycOpEquiv_apply_single (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (j : Fin (p ^ k)) :
    cycOpEquiv K p k (Pi.single j 1) =
      ((cycOp K (p ^ k) - 1) ^ (p ^ k - 1 - j.1)) (Pi.single 0 1) := by
  change ((Pi.basisFun K (Fin (p ^ k))).constr K
      fun i ↦ ((cycOp K (p ^ k) - 1) ^ (p ^ k - 1 - i.1)) (Pi.single 0 1)) (Pi.single j 1) = _
  simp

theorem cycOpEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (v : Fin (p ^ k) → K) :
    cycOpEquiv K p k (jordanBlock K (p ^ k) v) = cycOp K (p ^ k) (cycOpEquiv K p k v) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hlin : (cycOpEquiv K p k).toLinearMap.comp (jordanBlock K q) =
      (cycOp K q).comp (cycOpEquiv K p k).toLinearMap := by
    apply (Pi.basisFun K (Fin q)).ext
    intro j
    have hjlt : j.1 < q := j.2
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.basisFun_apply]
    have hjb : jordanBlock K q (Pi.single j (1 : K)) =
        Pi.single j 1 + if h : 0 < j.1 then Pi.single ⟨j.1 - 1, by omega⟩ 1 else 0 := by
      funext i
      simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
        LinearMap.pi_apply]
      congr 1
      split_ifs with h1 h2 h2
      · simp only [LinearMap.proj_apply, Pi.single_apply]
        have heq : (⟨i.1 + 1, h1⟩ : Fin q) = j ↔ i = ⟨j.1 - 1, by omega⟩ := by
          constructor <;> intro h <;> apply Fin.ext <;>
            have := congrArg Fin.val h <;> dsimp at * <;> omega
        simp only [heq]
      · have hne : (⟨i.1 + 1, h1⟩ : Fin q) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne]
      · have hne : i ≠ ⟨j.1 - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne]
      · rfl
    rw [hjb, map_add, cycOpEquiv_apply_single]
    have hsplit : cycOp K q (((cycOp K q - 1) ^ (q - 1 - j.1)) (Pi.single 0 1)) =
        ((cycOp K q - 1) ^ (q - 1 - j.1)) (Pi.single 0 1) +
        (cycOp K q - 1) (((cycOp K q - 1) ^ (q - 1 - j.1)) (Pi.single 0 1)) := by
      simp [LinearMap.sub_apply]
    rw [hsplit]
    congr 1
    rw [← Module.End.mul_apply, ← pow_succ']
    by_cases hj : 0 < j.1
    · simp only [hj, ↓reduceDIte]
      change cycOpEquiv K p k (Pi.single ⟨j.1 - 1, by omega⟩ 1) = _
      rw [cycOpEquiv_apply_single]
      congr 2; dsimp [q]; omega
    · simp only [hj, ↓reduceDIte, map_zero]
      have h0 : j.1 = 0 := by omega
      have hq : 1 ≤ q := pow_pos hp.pos k
      rw [h0, Nat.sub_zero, Nat.sub_add_cancel hq, sub_one_pow_prime_pow p (cycOp K q) k,
        cycOp_pow_eq_one q, sub_self, LinearMap.zero_apply]
  exact LinearMap.congr_fun hlin v

theorem blockCount_cycOp (p : ℕ) [Fact p.Prime] [CharP K p] (k c : ℕ) :
    blockCount (cycOp K (p ^ k)) c = if c = p ^ k then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have h1 := blockCount_conj' (jordanBlock K (p ^ k)) (cycOp K (p ^ k))
    (cycOpEquiv K p k) (cycOpEquiv_map p k) c
  rw [← h1, blockCount_jordanBlock (K := K) (pow_pos hp.pos k)]

theorem blockCount_tensor_cycOp_free {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    (g : Module.End K M) (hg : g ^ (p ^ k) = 1) (c : ℕ) :
    blockCount (TensorProduct.map (cycOp K (p ^ k)) g) c =
      if c = p ^ k then finrank K M else 0 := by
  have h1 := blockCount_conj' _ _ (cycOpTensorShear (p ^ k) g hg)
    (cycOpTensorShear_map (p ^ k) g hg) c
  rw [h1, blockCount_tensor_id_right, blockCount_cycOp p k c]
  split_ifs <;> ring

/-- The augmentation functional `ε(v) = ∑ g, v g` on `K[C_q] = (ZMod q → K)`. -/
def augForm (K : Type*) [Field K] (q : ℕ) [NeZero q] : (ZMod q → K) →ₗ[K] K where
  toFun v := ∑ g : ZMod q, v g
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c v := by simp [Finset.mul_sum]

/-- The augmentation ideal `I = ker ε ⊆ K[C_q]`. -/
def augIdeal (K : Type*) [Field K] (q : ℕ) [NeZero q] : Submodule K (ZMod q → K) :=
  LinearMap.ker (augForm K q)

theorem cycOp_mem_augIdeal (q : ℕ) [NeZero q] {v : ZMod q → K} (hv : v ∈ augIdeal K q) :
    cycOp K q v ∈ augIdeal K q := by
  rw [augIdeal, LinearMap.mem_ker] at hv ⊢
  change ∑ g : ZMod q, v (g - 1) = 0
  rw [← hv]
  exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod q)) (fun g ↦ v (g - 1)) v fun _ ↦ rfl

theorem cycOp_sub_one_mem_augIdeal (q : ℕ) [NeZero q] (v : ZMod q → K) :
    (cycOp K q - 1) v ∈ augIdeal K q := by
  rw [augIdeal, LinearMap.mem_ker]
  change ∑ g : ZMod q, (v (g - 1) - v g) = 0
  rw [Finset.sum_sub_distrib,
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod q)) (fun g ↦ v (g - 1)) v (fun _ ↦ rfl),
    sub_self]

/-- The restricted action of `cycOp K q` on the augmentation ideal `augIdeal K q`. -/
def augIdealOp (K : Type*) [Field K] (q : ℕ) [NeZero q] : Module.End K (augIdeal K q) :=
  LinearMap.restrict (cycOp K q) fun _ hv ↦ cycOp_mem_augIdeal q hv

/-- Coordinate embedding `(Fin (q - 1) → K) →ₗ[K] (Fin q → K)` padding the last slot by `0`. -/
def augIdealEmb (K : Type*) [Field K] (q : ℕ) :
    (Fin (q - 1) → K) →ₗ[K] (Fin q → K) :=
  LinearMap.pi fun i ↦ if h : i.1 < q - 1 then LinearMap.proj ⟨i.1, h⟩ else 0

/-- Explicit isomorphism `J_{q - 1} ≃ augIdeal K q` for `q = p ^ k` in characteristic `p`. -/
noncomputable def augIdealEquiv (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    (Fin (p ^ k - 1) → K) ≃ₗ[K] augIdeal K (p ^ k) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  have hemb_inj : Function.Injective (augIdealEmb K q) := by
    intro v w h
    funext i
    have hi := congrFun h ⟨i.1, by omega⟩
    simpa [augIdealEmb, i.2] using hi
  have hmem : ∀ v, cycOpEquiv K p k (augIdealEmb K q v) ∈ augIdeal K q := by
    intro v
    have hv : v = ∑ i : Fin (q - 1), v i • Pi.single i (1 : K) := by
      funext x; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hemb_s : augIdealEmb K q (Pi.single i (1 : K)) = Pi.single ⟨i.1, by omega⟩ (1 : K) := by
      funext j
      simp only [augIdealEmb, LinearMap.pi_apply]
      split_ifs with hj
      · simp only [LinearMap.proj_apply, Pi.single_apply]
        have heq : (⟨j.1, hj⟩ : Fin (q - 1)) = i ↔ j = ⟨i.1, by omega⟩ := by
          constructor <;> intro h <;> apply Fin.ext <;>
            have := congrArg Fin.val h <;> dsimp at * <;> omega
        simp only [heq]
      · have hne : j ≠ ⟨i.1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [Pi.single_eq_of_ne hne]
    rw [hemb_s, cycOpEquiv_apply_single]
    have hpos : 1 ≤ q - 1 - i.1 := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpos
    rw [ht, add_comm, pow_succ', Module.End.mul_apply]
    exact cycOp_sub_one_mem_augIdeal q _
  let f : (Fin (q - 1) → K) →ₗ[K] augIdeal K q :=
    LinearMap.codRestrict (augIdeal K q) ((cycOpEquiv K p k).toLinearMap.comp (augIdealEmb K q))
      hmem
  have hf_inj : Function.Injective f := fun v w h ↦
    hemb_inj ((cycOpEquiv K p k).injective (by simpa [f] using congrArg Subtype.val h))
  have haug_surj : Function.Surjective (augForm K q) := fun c ↦
    ⟨Pi.single 0 c, by simp [augForm]⟩
  have hfin : finrank K (Fin (q - 1) → K) = finrank K (augIdeal K q) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (augForm K q)
    rw [LinearMap.range_eq_top.mpr haug_surj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, ZMod.card q] at hrn
    rw [finrank_fin_fun]
    change q - 1 = finrank K (LinearMap.ker (augForm K q))
    omega
  exact LinearEquiv.ofBijective f
    ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hf_inj⟩

theorem augIdealEquiv_val (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    (v : Fin (p ^ k - 1) → K) :
    (augIdealEquiv K p k v).1 = cycOpEquiv K p k (augIdealEmb K (p ^ k) v) := rfl

theorem augIdealEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (v : Fin (p ^ k - 1) → K) :
    augIdealEquiv K p k (jordanBlock K (p ^ k - 1) v) =
      augIdealOp K (p ^ k) (augIdealEquiv K p k v) := by
  apply Subtype.ext
  change (augIdealEquiv K p k (jordanBlock K (p ^ k - 1) v)).1 =
    cycOp K (p ^ k) (augIdealEquiv K p k v).1
  rw [augIdealEquiv_val, augIdealEquiv_val, ← cycOpEquiv_map p k]
  congr 1
  funext i
  simp only [augIdealEmb, jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
    shift, LinearMap.pi_apply]
  by_cases h1 : i.1 < p ^ k - 1
  · by_cases h2 : i.1 + 1 < p ^ k - 1
    · have h3 : i.1 + 1 < p ^ k := by omega
      simp [h1, h2, h3]
    · by_cases h3 : i.1 + 1 < p ^ k
      · simp [h1, h2, h3]
      · exfalso; omega
  · have h3 : ¬ i.1 + 1 < p ^ k := by omega
    simp [h1, h3]

theorem blockCount_augIdealOp (p : ℕ) [Fact p.Prime] [CharP K p] (k r c : ℕ) :
    blockCount (extMap r (augIdealOp K (p ^ k))) c =
      blockCount (extMap r (jordanBlock K (p ^ k - 1))) c :=
  (blockCount_extMap_conj (augIdealEquiv K p k) (augIdealEquiv_map p k) r c).symm

/-- Permutation operator `permOp K σ : End K (X → K)` sending `e_x ↦ e_{σ x}`. -/
def permOp (K : Type*) [Field K] {X : Type*} (σ : Equiv.Perm X) : Module.End K (X → K) where
  toFun v x := v (σ.symm x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem permOp_apply {X : Type*} (σ : Equiv.Perm X) (v : X → K) (x : X) :
    permOp K σ v x = v (σ.symm x) := rfl

theorem permOp_single {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (x : X) (c : K) :
    permOp K σ (Pi.single x c) = Pi.single (σ x) c := by
  funext y
  simp only [permOp_apply, Pi.single_apply]
  by_cases h : σ.symm y = x
  · have hy : y = σ x := by rw [← h, Equiv.apply_symm_apply]
    simp [hy]
  · have hy : y ≠ σ x := fun hy ↦ h (by rw [hy, Equiv.symm_apply_apply])
    simp [h, hy]

theorem permOp_pow {X : Type*} (σ : Equiv.Perm X) (n : ℕ) :
    permOp K σ ^ n = permOp K (σ ^ n) := by
  induction n with
  | zero =>
    refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
    simp [Equiv.Perm.one_def]
  | succ n ih =>
    rw [pow_succ', pow_succ', ih]
    refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
    simp [Module.End.mul_apply, Equiv.Perm.mul_def]

/-- Induced permutation of `r`-element subsets `Set.powersetCard X r` from `σ : Equiv.Perm X`. -/
def mapSubsetEquiv {X : Type*} [DecidableEq X] (r : ℕ) (σ : Equiv.Perm X) :
    Equiv.Perm (Set.powersetCard X r) where
  toFun s := ⟨s.1.map σ.toEmbedding, by simp⟩
  invFun s := ⟨s.1.map σ.symm.toEmbedding, by simp⟩
  left_inv s := by
    ext x
    simp
  right_inv s := by
    ext x
    simp

theorem mapSubsetEquiv_pow {X : Type*} [DecidableEq X] (r : ℕ) (σ : Equiv.Perm X) (n : ℕ)
    (s : Set.powersetCard X r) :
    (mapSubsetEquiv r σ ^ n) s = mapSubsetEquiv r (σ ^ n) s := by
  induction n with
  | zero =>
    ext x
    simp [mapSubsetEquiv, Equiv.Perm.one_def]
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih]
    ext x
    simp only [mapSubsetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply,
      Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨(σ ^ n) y, ⟨y, hy, rfl⟩, rfl⟩

/-- `extMap r (permOp K σ)` acts on the exterior-power basis by signed permutation
of `r`-subsets. -/
theorem extMap_permOp_basis {X : Type*} [Finite X] [LinearOrder X] (r : ℕ) (σ : Equiv.Perm X)
    (s : Set.powersetCard X r) :
    ∃ π : Equiv.Perm (Fin r),
      (∀ i, σ (Set.powersetCard.ofFinEmbEquiv.symm s i) =
        Set.powersetCard.ofFinEmbEquiv.symm (mapSubsetEquiv r σ s) (π i)) ∧
      extMap r (permOp K σ) ((Pi.basisFun K X).exteriorPower r s) =
        (Equiv.Perm.sign π : K) • ((Pi.basisFun K X).exteriorPower r (mapSubsetEquiv r σ s)) := by
  let _ : Fintype X := Fintype.ofFinite X
  let t := mapSubsetEquiv r σ s
  let fs : Fin r ↪o X := Set.powersetCard.ofFinEmbEquiv.symm s
  let ft : Fin r ↪o X := Set.powersetCard.ofFinEmbEquiv.symm t
  have hmem : ∀ i : Fin r, σ (fs i) ∈ (t : Finset X) := fun i ↦ by
    have h1 : fs i ∈ (s : Finset X) := by
      have hfn := congrArg (fun f : Fin r ↪o X ↦ f i)
        (Set.powersetCard.ofFinEmbEquiv_symm_apply s)
      rw [show fs i = s.1.orderEmbOfFin s.2 i from hfn]
      exact Finset.orderEmbOfFin_mem s.1 s.2 i
    exact Finset.mem_map.mpr ⟨fs i, h1, rfl⟩
  let fπ : Fin r → Fin r := fun i ↦ (t.1.orderIsoOfFin t.2).symm ⟨σ (fs i), hmem i⟩
  have hfπ_inj : Function.Injective fπ := fun i j h ↦ by
    have h1 := congrArg (fun k ↦ (t.1.orderIsoOfFin t.2 k).1) h
    simp only [fπ, OrderIso.apply_symm_apply] at h1
    exact fs.injective (σ.injective h1)
  let π : Equiv.Perm (Fin r) := Equiv.ofBijective fπ (Finite.injective_iff_bijective.mp hfπ_inj)
  have hπ_eq : ∀ i, σ (fs i) = ft (π i) := fun i ↦ by
    have h1 : ft (π i) = (t.1.orderIsoOfFin t.2 (π i) : X) := by
      have hfn := congrArg (fun f : Fin r ↪o X ↦ f (π i))
        (Set.powersetCard.ofFinEmbEquiv_symm_apply t)
      rw [show ft (π i) = t.1.orderEmbOfFin t.2 (π i) from hfn]
      exact (Finset.coe_orderIsoOfFin_apply t.1 t.2 (π i)).symm
    rw [h1]
    change σ (fs i) =
      (t.1.orderIsoOfFin t.2 ((t.1.orderIsoOfFin t.2).symm ⟨σ (fs i), hmem i⟩) : X)
    rw [OrderIso.apply_symm_apply]
  refine ⟨π, hπ_eq, ?_⟩
  rw [extMap, exteriorPower.basis_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family]
  have hfun : (permOp K σ ∘ ⇑(Pi.basisFun K X)) ∘ ⇑fs =
      (⇑(Pi.basisFun K X) ∘ ⇑ft) ∘ ⇑π := by
    funext i
    simp only [Function.comp_apply, Pi.basisFun_apply, permOp_single, hπ_eq i]
  rw [hfun, (exteriorPower.ιMulti K r).map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K]

/-- General orbit block decomposition for a monomial permutation endomorphism `M` on `I → K`
of prime-power order `s = p ^ e`: every orbit of size `s` contributes one `J_s` block, and every
fixed point `i` with scalar `1` contributes one `J_1` block. -/
theorem blockCount_monomial_perm {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ)
    (τ : Equiv.Perm I) (hτ : τ ^ (p ^ e) = 1)
    (M : Module.End K (I → K)) (hM_pow : M ^ (p ^ e) = 1)
    (cval : I → K) (hcval : ∀ i, cval i ≠ 0)
    (hM_single : ∀ i, M (Pi.single i 1) = cval i • Pi.single (τ i) 1)
    (hfix : ∀ i, τ i = i → cval i = 1)
    (horbit : ∀ i, (∀ t : Fin (p ^ e), 0 < t.1 → (τ ^ t.1) i ≠ i) ∨ τ i = i) (d : ℕ) :
    let s := p ^ e
    let fixed := (Finset.univ.filter fun i : I ↦ τ i = i).card
    (d ≠ 1 → d ≠ s → blockCount M d = 0) ∧
    (1 < s → blockCount M 1 = fixed) := by
  have hp : p.Prime := Fact.out
  let s := p ^ e
  have hs_pos : 0 < s := pow_pos hp.pos e
  by_cases he : e = 0
  · subst he
    have hs1 : s = 1 := by simp [s]
    have hM1 : M = 1 := by simpa [pow_zero, pow_one] using hM_pow
    refine ⟨fun hd1 _ ↦ ?_, fun hlt ↦ by omega⟩
    rw [hM1, blockCount_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hd1)]
  have hs_gt1 : 1 < s := by
    have h1 : 2 ^ 1 ≤ p ^ e :=
      (Nat.pow_le_pow_left hp.two_le 1).trans (Nat.pow_le_pow_right hp.pos (by omega))
    change 1 < p ^ e
    omega
  let rel : Setoid I :=
    { r := fun i j ↦ ∃ k : ℕ, (τ ^ k) i = j
      iseqv :=
        { refl := fun i ↦ ⟨0, by simp⟩
          symm := fun {i j} ⟨k, hk⟩ ↦ by
            refine ⟨s - k % s, ?_⟩
            have hpow_mod : τ ^ k = τ ^ (k % s) := by
              conv_lhs => rw [← Nat.div_add_mod k s]
              rw [pow_add, pow_mul, hτ, one_pow, one_mul]
            rw [← hk, hpow_mod, ← Equiv.Perm.mul_apply, ← pow_add,
              Nat.sub_add_cancel (le_of_lt (Nat.mod_lt k hs_pos)), hτ]
            rfl
          trans := fun {i j l} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦
            ⟨k₂ + k₁, by rw [pow_add, Equiv.Perm.mul_apply, h₁, h₂]⟩ } }
  let _ : DecidableRel rel.r := fun _ _ ↦ Classical.propDecidable _
  let Orb := Quotient rel
  let _ : Fintype Orb := Quotient.fintype rel
  let _ : DecidableEq Orb := Classical.decEq _
  let Fiber (o : Orb) := {i : I // Quotient.mk rel i = o}
  let eSplit : (I → K) ≃ₗ[K] (∀ o : Orb, Fiber o → K) :=
    { toFun := fun v o i ↦ v i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f i ↦ f (Quotient.mk rel i) ⟨i, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        funext o ⟨i, hi⟩
        subst hi; rfl }
  have hrel_step : ∀ i, Quotient.mk rel (τ i) = Quotient.mk rel i := fun i ↦
    (@Quotient.sound I rel i (τ i) ⟨1, by simp⟩).symm
  let Mo (o : Orb) : Module.End K (Fiber o → K) :=
    { toFun := fun f i ↦ M (fun x ↦ if h : Quotient.mk rel x = o then f ⟨x, h⟩ else 0) i.1
      map_add' := fun f g ↦ by
        funext i
        have h : (fun x ↦ if h : Quotient.mk rel x = o then (f + g) ⟨x, h⟩ else 0) =
            (fun x ↦ if h : Quotient.mk rel x = o then f ⟨x, h⟩ else 0) +
            (fun x ↦ if h : Quotient.mk rel x = o then g ⟨x, h⟩ else 0) := by
          funext x
          by_cases hx : Quotient.mk rel x = o
          · simp [hx]
          · simp [hx]
        rw [h, map_add, Pi.add_apply]; rfl
      map_smul' := fun c f ↦ by
        funext i
        have h : (fun x ↦ if h : Quotient.mk rel x = o then (c • f) ⟨x, h⟩ else 0) =
            c • (fun x ↦ if h : Quotient.mk rel x = o then f ⟨x, h⟩ else 0) := by
          funext x
          by_cases hx : Quotient.mk rel x = o
          · simp [hx]
          · simp [hx]
        rw [h, map_smul, Pi.smul_apply]; rfl }
  have hM_coord : ∀ (v : I → K) (j : I),
      M v j = ∑ i : I, v i * (if τ i = j then cval i else 0) := by
    intro v j
    have hv : v = ∑ i : I, v i • Pi.single i (1 : K) := by
      funext x; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hM_single i, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Pi.single_apply]
    by_cases hτij : τ i = j
    · simp [hτij]
    · have hne : j ≠ τ i := Ne.symm hτij
      simp [hτij, hne]
  have hSplit_map : ∀ v, eSplit (M v) = LinearMap.piMap Mo (eSplit v) := by
    intro v
    funext o ⟨j, hj⟩
    change M v j = Mo o (fun i ↦ v i.1) ⟨j, hj⟩
    change M v j = M (fun x ↦ if h : Quotient.mk rel x = o then v x else 0) j
    rw [hM_coord, hM_coord]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hτij : τ i = j
    · have hi : Quotient.mk rel i = o := by rw [← hrel_step i, hτij, hj]
      simp [hτij, hi]
    · simp [hτij]
  have hMo_pow : ∀ o, Mo o ^ s = 1 := fun o ↦ by
    refine LinearMap.ext fun f ↦ funext fun j ↦ ?_
    have hpow_split : ∀ (n : ℕ) (v : I → K),
        eSplit ((M ^ n) v) = LinearMap.piMap (fun o ↦ Mo o ^ n) (eSplit v) := by
      intro n
      induction n with
      | zero => intro v; funext o' i; rfl
      | succ n ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, hSplit_map, ih]
        funext o' i
        change Mo o' ((Mo o' ^ n) (eSplit v o')) i = ((Mo o' ^ (n + 1)) (eSplit v o')) i
        rw [pow_succ', Module.End.mul_apply]
    let v : I → K := fun x ↦ if h : Quotient.mk rel x = o then f ⟨x, h⟩ else 0
    have hv : eSplit v o = f := by
      funext ⟨x, hx⟩; simp [eSplit, v, hx]
    have h1 := congrFun (congrFun (hpow_split s v) o) j
    change eSplit ((M ^ s) v) o j = ((Mo o ^ s) (eSplit v o)) j at h1
    rw [hM_pow, Module.End.one_apply, hv] at h1
    exact h1.symm
  have hMo_single : ∀ (o : Orb) (i : Fiber o),
      Mo o (Pi.single i 1) = cval i.1 • Pi.single ⟨τ i.1, by rw [hrel_step, i.2]⟩ 1 := by
    intro o ⟨i, hi⟩
    funext ⟨j, hj⟩
    simp only [Mo, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [hM_coord]
    rw [Finset.sum_eq_single i]
    · simp only [hi, ↓reduceDIte, Pi.single_eq_same, one_mul, Pi.single_apply]
      have heq : τ i = j ↔ (⟨j, hj⟩ : Fiber o) = ⟨τ i, by rw [hrel_step, hi]⟩ := by
        constructor <;> intro h
        · exact Subtype.ext h.symm
        · exact (congrArg Subtype.val h).symm
      simp only [heq]
      split_ifs <;> simp
    · intro x _ hxi
      by_cases hx : Quotient.mk rel x = o
      · have hne : (⟨x, hx⟩ : Fiber o) ≠ ⟨i, hi⟩ := fun h ↦ hxi (congrArg Subtype.val h)
        simp [hx, Pi.single_eq_of_ne hne]
      · simp [hx]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hrel_pow : ∀ (n : ℕ) (i : I), Quotient.mk rel ((τ ^ n) i) = Quotient.mk rel i := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hrel_step, ih]
  have hMo_block : ∀ o : Orb,
      ((∃ i : Fiber o, τ i.1 = i.1) ∧ ∀ c, blockCount (Mo o) c = if c = 1 then 1 else 0) ∨
      ((∀ i : Fiber o, τ i.1 ≠ i.1) ∧ ∀ c, blockCount (Mo o) c = if c = s then 1 else 0) := by
    intro o
    obtain ⟨i₀, hi₀⟩ := Quotient.exists_rep o
    rcases horbit i₀ with hfree_o | hfix_o
    · right
      have hnofix : ∀ i : Fiber o, τ i.1 ≠ i.1 := by
        rintro ⟨j, hj⟩ hfj
        obtain ⟨k, rfl⟩ := Quotient.exact (hi₀.trans hj.symm)
        have hτi₀ : τ i₀ = i₀ := by
          have := congrArg (τ ^ k).symm hfj
          have hcomm : (τ ^ k) (τ i₀) = τ ((τ ^ k) i₀) := by
            rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
          rw [← hcomm, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
          exact this
        exact hfree_o ⟨1, hs_gt1⟩ one_pos (by simpa using hτi₀)
      refine ⟨hnofix, fun c ↦ ?_⟩
      let orbPt : ZMod s → Fiber o := fun a ↦ ⟨(τ ^ a.val) i₀, by rw [hrel_pow, hi₀]⟩
      have horbPt_inj : Function.Injective orbPt := by
        intro a b hab
        have hval : (τ ^ a.val) i₀ = (τ ^ b.val) i₀ := congrArg Subtype.val hab
        by_contra hne
        have hval_ne : a.val ≠ b.val := fun h ↦ hne (by
          rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h])
        have ha_lt : a.val < p ^ e := a.val_lt
        have hb_lt : b.val < p ^ e := b.val_lt
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hsub : (τ ^ (b.val - a.val)) i₀ = i₀ := by
            have := congrArg (τ ^ a.val).symm hval
            rw [Equiv.symm_apply_apply] at this
            have hdecomp : b.val = a.val + (b.val - a.val) := by omega
            rw [hdecomp, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at this
            exact this.symm
          exact hfree_o ⟨b.val - a.val, by omega⟩ (by dsimp; omega) hsub
        · have hsub : (τ ^ (a.val - b.val)) i₀ = i₀ := by
            have := congrArg (τ ^ b.val).symm hval
            rw [Equiv.symm_apply_apply] at this
            have hdecomp : a.val = b.val + (a.val - b.val) := by omega
            rw [hdecomp, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at this
            exact this
          exact hfree_o ⟨a.val - b.val, by omega⟩ (by dsimp; omega) hsub
      have horbPt_surj : Function.Surjective orbPt := by
        rintro ⟨j, hj⟩
        obtain ⟨k, rfl⟩ := Quotient.exact (hi₀.trans hj.symm)
        refine ⟨(k : ZMod s), Subtype.ext ?_⟩
        change (τ ^ (k : ZMod s).val) i₀ = (τ ^ k) i₀
        rw [ZMod.val_natCast]
        conv_rhs => rw [← Nat.div_add_mod k s]
        rw [pow_add, pow_mul, hτ, one_pow, one_mul]
      let orbEquiv : ZMod s ≃ Fiber o := Equiv.ofBijective orbPt ⟨horbPt_inj, horbPt_surj⟩
      let v₀ : Fiber o → K := Pi.single ⟨i₀, hi₀⟩ 1
      have hpow_form : ∀ n : ℕ, ∃ α : K, α ≠ 0 ∧
          (Mo o ^ n) v₀ = α • Pi.single ⟨(τ ^ n) i₀, by rw [hrel_pow, hi₀]⟩ 1 := by
        intro n
        induction n with
        | zero => exact ⟨1, one_ne_zero, by simp [v₀]⟩
        | succ n ih =>
          obtain ⟨α, hα, hEq⟩ := ih
          refine ⟨α * cval ((τ ^ n) i₀), mul_ne_zero hα (hcval _), ?_⟩
          rw [pow_succ', Module.End.mul_apply, hEq, map_smul, hMo_single, smul_smul]
          have hidx : (⟨τ ((τ ^ n) i₀), by rw [hrel_step, hrel_pow, hi₀]⟩ : Fiber o) =
              ⟨(τ ^ (n + 1)) i₀, by rw [hrel_pow, hi₀]⟩ :=
            Subtype.ext (by dsimp only; rw [pow_succ', Equiv.Perm.mul_apply])
          rw [hidx]
      let e_o_lin : (ZMod s → K) →ₗ[K] (Fiber o → K) :=
        (Pi.basisFun K (ZMod s)).constr K fun a ↦ (Mo o ^ a.val) v₀
      have he_o_inj : Function.Injective e_o_lin := by
        rw [injective_iff_map_eq_zero]
        intro w hw
        funext a
        have hw_sum : e_o_lin w = ∑ b : ZMod s, w b • (Mo o ^ b.val) v₀ := by
          have hw' : w = ∑ b : ZMod s, w b • Pi.single b (1 : K) := by
            funext x; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hw']
          rw [map_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_smul]; congr 1; simp [e_o_lin]
        have hcoord := congrFun hw (orbPt a)
        rw [hw_sum, Finset.sum_apply, Pi.zero_apply] at hcoord
        obtain ⟨α, hα, hEq⟩ := hpow_form a.val
        rw [Finset.sum_eq_single a] at hcoord
        · rw [Pi.smul_apply, hEq, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul,
            mul_one] at hcoord
          exact (mul_eq_zero.mp hcoord).resolve_right hα
        · intro b _ hba
          obtain ⟨β, _, hEqb⟩ := hpow_form b.val
          have hne : orbPt a ≠ orbPt b := fun h ↦ hba (horbPt_inj h).symm
          rw [Pi.smul_apply, hEqb, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hfin_o : finrank K (ZMod s → K) = finrank K (Fiber o → K) := by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
        exact Fintype.card_congr orbEquiv
      let e_o : (ZMod s → K) ≃ₗ[K] (Fiber o → K) :=
        LinearEquiv.ofBijective e_o_lin
          ⟨he_o_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_o).mp he_o_inj⟩
      have he_o_map : ∀ w, e_o (cycOp K s w) = Mo o (e_o w) := by
        have hlin : e_o.toLinearMap.comp (cycOp K s) = (Mo o).comp e_o.toLinearMap := by
          apply (Pi.basisFun K (ZMod s)).ext
          intro a
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.basisFun_apply, cycOp_single]
          have hto : ∀ b : ZMod s, e_o (Pi.single b (1 : K)) = (Mo o ^ b.val) v₀ := fun b ↦ by
            change e_o_lin (Pi.single b 1) = _; simp [e_o_lin]
          rw [hto (a + 1), hto a, ← Module.End.mul_apply, ← pow_succ']
          have ha_lt : a.val < s := a.val_lt
          by_cases hwrap : a.val + 1 = s
          · have ha1 : (a + 1).val = 0 := by
              have h1 : (a + 1 : ZMod s) = ((a.val + 1 : ℕ) : ZMod s) := by simp
              rw [h1, hwrap, ZMod.natCast_self, ZMod.val_zero]
            rw [ha1, pow_zero, hwrap, hMo_pow o]
          · have ha1 : (a + 1).val = a.val + 1 := by
              have h1 : (a + 1 : ZMod s) = ((a.val + 1 : ℕ) : ZMod s) := by simp
              rw [h1, ZMod.val_natCast_of_lt (by omega)]
            rw [ha1]
        exact LinearMap.congr_fun hlin
      rw [← blockCount_conj' (cycOp K s) (Mo o) e_o he_o_map c, blockCount_cycOp p e c]
    · left
      refine ⟨⟨⟨i₀, hi₀⟩, hfix_o⟩, fun c ↦ ?_⟩
      have huniq : ∀ j : Fiber o, j = ⟨i₀, hi₀⟩ := by
        rintro ⟨j, hj⟩
        obtain ⟨k, rfl⟩ := Quotient.exact (hi₀.trans hj.symm)
        apply Subtype.ext
        dsimp only
        clear hj
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix_o]
      have hcard1 : Fintype.card (Fiber o) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨i₀, hi₀⟩, huniq⟩
      have hMo1 : Mo o = 1 := by
        apply (Pi.basisFun K (Fiber o)).ext
        intro j
        rw [huniq j, Pi.basisFun_apply, hMo_single, Module.End.one_apply, hfix i₀ hfix_o,
          one_smul]
        have hidx : (⟨τ i₀, by rw [hrel_step, hi₀]⟩ : Fiber o) = ⟨i₀, hi₀⟩ := Subtype.ext hfix_o
        rw [hidx]
      rw [hMo1, blockCount_one, Module.finrank_fintype_fun_eq_card, hcard1]
  have hbc : ∀ c, blockCount M c = ∑ o : Orb, blockCount (Mo o) c := fun c ↦ by
    rw [blockCount_conj' M (LinearMap.piMap Mo) eSplit hSplit_map c, blockCount_piMap]
  refine ⟨fun hd1 hds ↦ ?_, fun _ ↦ ?_⟩
  · rw [hbc d]
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    rcases hMo_block o with ⟨_, h1⟩ | ⟨_, hs⟩
    · rw [h1 d, ite_eq_right_iff.mpr (fun h ↦ absurd h hd1)]
    · rw [hs d, ite_eq_right_iff.mpr (fun h ↦ absurd h hds)]
  · rw [hbc 1]
    let FixOrb := Finset.univ.filter fun o : Orb ↦ ∃ i : Fiber o, τ i.1 = i.1
    have hsum1 : ∑ o : Orb, blockCount (Mo o) 1 = FixOrb.card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rcases hMo_block o with ⟨hex, h1⟩ | ⟨hnofix, hs⟩
      · simp only [h1 1, ↓reduceIte, hex]
      · have hnot : ¬ ∃ i : Fiber o, τ i.1 = i.1 := by
          rintro ⟨i, hi⟩; exact hnofix i hi
        have h1ne : (1 : ℕ) ≠ s := by omega
        simp only [hs 1, h1ne, hnot, ↓reduceIte]
    rw [hsum1]
    symm
    refine Finset.card_bij (fun i _ ↦ Quotient.mk rel i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨i, rfl⟩, hi⟩⟩
    · intro i₁ hi₁ i₂ hi₂ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      obtain ⟨k, hk⟩ := Quotient.exact hq
      have hiter : ∀ n : ℕ, (τ ^ n) i₁ = i₁ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hi₁]
      exact (hiter k).symm.trans hk
    · intro o ho
      simp only [FixOrb, Finset.mem_filter, Finset.mem_univ, true_and] at ho
      obtain ⟨⟨i, hi⟩, hfi⟩ := ho
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩, hi⟩

/-- If `σ` acts freely of order `s = p ^ e` on a finite set `X` and `p ∤ r`,
then `extMap r (permOp K σ)` is free (`∀ d ≠ s, blockCount = 0`). -/
theorem blockCount_extMap_permOp_free {X : Type*} [Finite X]
    (p : ℕ) [Fact p.Prime] [CharP K p] (e r : ℕ)
    (σ : Equiv.Perm X) (hσ : σ ^ (p ^ e) = 1)
    (hfree : ∀ t : Fin (p ^ e), 0 < t.1 → ∀ x : X, (σ ^ t.1) x ≠ x)
    (hr : ¬ p ∣ r) (d : ℕ) (hd : d ≠ p ^ e) :
    blockCount (extMap r (permOp K σ)) d = 0 := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  have hp : p.Prime := Fact.out
  let s := p ^ e
  have hs_pos : 0 < s := pow_pos hp.pos e
  by_cases he : e = 0
  · subst he
    have hσ1 : σ = 1 := by simpa using hσ
    have hperm1 : permOp K σ = 1 := by
      refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
      simp [hσ1, Equiv.Perm.one_def]
    have hext1 : extMap r (permOp K σ) = 1 := by
      rw [hperm1, extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
    rw [hext1, blockCount_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (by simpa using hd))]
  have hs_gt1 : 1 < s := by
    have : 2 ^ 1 ≤ p ^ e :=
      (Nat.pow_le_pow_left hp.two_le 1).trans (Nat.pow_le_pow_right hp.pos (by omega))
    change 1 < p ^ e
    omega
  let b := (Pi.basisFun K X).exteriorPower r
  let I := Set.powersetCard X r
  let τ : Equiv.Perm I := mapSubsetEquiv r σ
  have hτ : τ ^ s = 1 := by
    ext u x
    rw [mapSubsetEquiv_pow, hσ]
    simp [mapSubsetEquiv, Equiv.Perm.one_def]
  let M : Module.End K (I → K) :=
    b.equivFun.toLinearMap.comp ((extMap r (permOp K σ)).comp b.equivFun.symm.toLinearMap)
  have hconj : ∀ z, b.equivFun (extMap r (permOp K σ) z) = M (b.equivFun z) := fun z ↦ by
    simp [M]
  have hM_pow : M ^ s = 1 := by
    have h1 : ∀ n, M ^ n = b.equivFun.toLinearMap.comp
        ((extMap r (permOp K σ) ^ n).comp b.equivFun.symm.toLinearMap) := by
      intro n
      induction n with
      | zero =>
        refine LinearMap.ext fun f ↦ ?_
        simp only [pow_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.End.one_apply,
          LinearEquiv.apply_symm_apply]
      | succ n ih =>
        rw [pow_succ', pow_succ', ih]
        refine LinearMap.ext fun f ↦ ?_
        simp [M, Module.End.mul_apply]
    rw [h1 s, extMap_pow, permOp_pow, hσ]
    have hperm1 : permOp K (1 : Equiv.Perm X) = 1 := by
      refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
      simp [Equiv.Perm.one_def]
    rw [hperm1, extMap, Module.End.one_eq_id, exteriorPower.map_id]
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
      Module.End.one_apply, LinearEquiv.apply_symm_apply]
  have hstep : ∀ u : I, ∃ c : K, c ≠ 0 ∧ M (Pi.single u 1) = c • Pi.single (τ u) 1 := by
    intro u
    obtain ⟨π, _, hπ⟩ := extMap_permOp_basis (K := K) r σ u
    refine ⟨(Equiv.Perm.sign π : K), ?_, ?_⟩
    · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> simp
    · change b.equivFun (extMap r (permOp K σ) (b.equivFun.symm (Pi.single u 1))) = _
      have hb : b.equivFun.symm (Pi.single u (1 : K)) = b u := by
        apply b.equivFun.injective; rw [b.equivFun.apply_symm_apply]; funext v
        simp [Basis.equivFun_self, Pi.single_apply, eq_comm]
      rw [hb, show extMap r (permOp K σ) (b u) = (Equiv.Perm.sign π : K) • b (τ u) from hπ,
        map_smul]
      congr 1
      funext v
      simp [Basis.equivFun_self, Pi.single_apply, eq_comm]
  choose cval hcval hM_single using hstep
  have hno_subfix : ∀ (u : I) (t : Fin s), 0 < t.1 → (τ ^ t.1) u ≠ u := by
    intro u t ht hfix
    have hstab : ∀ k : ℕ, (τ ^ (k * t.1)) u = u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hfix, ih]
    have hg_lt : Nat.gcd t.1 s < s := by
      have h1 : Nat.gcd t.1 s ≤ t.1 := Nat.gcd_le_left s ht
      omega
    have hg_dvd : Nat.gcd t.1 s ∣ s := Nat.gcd_dvd_right t.1 s
    have hpe_dvd : Nat.gcd t.1 s ∣ p ^ (e - 1) := by
      obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
      have hj_lt : j < e := by
        by_contra hge
        have hje : j = e := by omega
        subst hje; omega
      rw [hgj]
      exact Nat.pow_dvd_pow p (by omega)
    have hbez : ∃ a : ℕ, (a * t.1) % s = Nat.gcd t.1 s := by
      have hg := Nat.gcd_eq_gcd_ab t.1 s
      let g := Nat.gcd t.1 s
      let a_int : ℤ := Nat.gcdA t.1 s
      have hs_int : (s : ℤ) > 0 := by exact_mod_cast hs_pos
      let a : ℕ := (a_int % (s : ℤ)).toNat
      refine ⟨a, ?_⟩
      have ha_cast : (a : ℤ) = a_int % (s : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg a_int hs_int.ne')
      have hmod : ((a * t.1 : ℕ) : ℤ) % (s : ℤ) = (g : ℤ) := by
        have h1 : ((a * t.1 : ℕ) : ℤ) % (s : ℤ) =
            ((a_int % (s : ℤ)) * (t.1 : ℤ)) % (s : ℤ) := by
          rw [Nat.cast_mul, ha_cast]
        rw [h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have h2 : a_int * (t.1 : ℤ) = (g : ℤ) - (s : ℤ) * Nat.gcdB t.1 s := by
          have : (g : ℤ) = (t.1 : ℤ) * a_int + (s : ℤ) * Nat.gcdB t.1 s := hg
          linarith
        rw [h2, sub_eq_add_neg,
          show -(↑s * Nat.gcdB t.1 s) = (s : ℤ) * (-Nat.gcdB t.1 s) by ring,
          Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Nat.cast_nonneg g) (by exact_mod_cast hg_lt)]
      exact_mod_cast hmod
    obtain ⟨a, ha⟩ := hbez
    have hfix_g : (τ ^ Nat.gcd t.1 s) u = u := by
      have h1 := hstab a
      have hpow_mod : τ ^ (a * t.1) = τ ^ ((a * t.1) % s) := by
        conv_lhs => rw [← Nat.div_add_mod (a * t.1) s]
        rw [pow_add, pow_mul, hτ, one_pow, one_mul]
      rw [hpow_mod, ha] at h1
      exact h1
    obtain ⟨c, hc⟩ := hpe_dvd
    have hfix_p : (τ ^ (p ^ (e - 1))) u = u := by
      rw [hc, pow_mul]
      clear hc ha hstab hfix
      induction c with
      | zero => simp
      | succ c ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix_g]
    let ρ : Equiv.Perm X := σ ^ (p ^ (e - 1))
    have hρ_p : ρ ^ p = 1 := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e), hσ]
    have hρ_free : ∀ k : Fin p, 0 < k.1 → ∀ x : X, (ρ ^ k.1) x ≠ x := by
      intro k hk x
      rw [← pow_mul]
      have hlt : p ^ (e - 1) * k.1 < s := by
        have h1 : p ^ (e - 1) * k.1 < p ^ (e - 1) * p :=
          Nat.mul_lt_mul_of_pos_left k.2 (pow_pos hp.pos (e - 1))
        rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)] at h1
      have hpos : 0 < p ^ (e - 1) * k.1 := Nat.mul_pos (pow_pos hp.pos (e - 1)) hk
      exact hfree ⟨p ^ (e - 1) * k.1, hlt⟩ hpos x
    have hρ_u : ∀ x, x ∈ (u : Finset X) → ρ x ∈ (u : Finset X) := by
      intro x hx
      have hmap : (u : Finset X).map ρ.toEmbedding = (u : Finset X) := by
        have := congrArg Subtype.val hfix_p
        rw [mapSubsetEquiv_pow] at this
        exact this
      rw [← hmap]
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    let relX : Setoid {x : X // x ∈ (u : Finset X)} :=
      { r := fun x y ↦ ∃ k : ℕ, (ρ ^ k) x.1 = y.1
        iseqv :=
          { refl := fun x ↦ ⟨0, by simp⟩
            symm := fun {x y} ⟨k, hk⟩ ↦ ⟨p - k % p, by
              have hmod : ρ ^ k = ρ ^ (k % p) := by
                conv_lhs => rw [← Nat.div_add_mod k p]
                rw [pow_add, pow_mul, hρ_p, one_pow, one_mul]
              rw [← hk, hmod, ← Equiv.Perm.mul_apply, ← pow_add,
                Nat.sub_add_cancel (le_of_lt (Nat.mod_lt k hp.pos)), hρ_p]; rfl⟩
            trans := fun {x y z} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦
              ⟨k₂ + k₁, by rw [pow_add, Equiv.Perm.mul_apply, h₁, h₂]⟩ } }
    let _ : DecidableRel relX.r := fun _ _ ↦ Classical.propDecidable _
    let OX := Quotient relX
    let _ : Fintype OX := Quotient.fintype relX
    have hcard_u : Fintype.card {x : X // x ∈ (u : Finset X)} = Fintype.card OX * p := by
      have hsum : Fintype.card {x : X // x ∈ (u : Finset X)} =
          ∑ o : OX,
            Fintype.card {x : {x : X // x ∈ (u : Finset X)} // Quotient.mk relX x = o} :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk relX))).symm.trans
          (Fintype.card_sigma)
      rw [hsum]
      have hfib : ∀ o : OX,
          Fintype.card {x : {x : X // x ∈ (u : Finset X)} // Quotient.mk relX x = o} = p := by
        intro o
        obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep o
        have hmem_pow : ∀ k : ℕ, (ρ ^ k) x₀.1 ∈ (u : Finset X) := by
          intro k
          induction k with
          | zero => simp [x₀.2]
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hρ_u _ ih
        let g : Fin p → {x : {x : X // x ∈ (u : Finset X)} // Quotient.mk relX x = o} :=
          fun k ↦ ⟨⟨(ρ ^ k.1) x₀.1, hmem_pow k.1⟩, by
            rw [← hx₀]
            exact (@Quotient.sound _ relX x₀ ⟨(ρ ^ k.1) x₀.1, hmem_pow k.1⟩ ⟨k.1, rfl⟩).symm⟩
        have hgbij : Function.Bijective g := by
          refine ⟨fun a b hab ↦ ?_, ?_⟩
          · have hv : (ρ ^ a.1) x₀.1 = (ρ ^ b.1) x₀.1 := congrArg (fun z ↦ z.1.1) hab
            by_contra hne
            have hvne : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
            rcases lt_or_gt_of_ne hvne with hlt | hgt
            · have hsub : (ρ ^ (b.1 - a.1)) x₀.1 = x₀.1 := by
                have := congrArg (ρ ^ a.1).symm hv
                rw [Equiv.symm_apply_apply] at this
                have hd : b.1 = a.1 + (b.1 - a.1) := by omega
                rw [hd, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at this
                exact this.symm
              exact hρ_free ⟨b.1 - a.1, by omega⟩ (by dsimp; omega) x₀.1 hsub
            · have hsub : (ρ ^ (a.1 - b.1)) x₀.1 = x₀.1 := by
                have := congrArg (ρ ^ b.1).symm hv
                rw [Equiv.symm_apply_apply] at this
                have hd : a.1 = b.1 + (a.1 - b.1) := by omega
                rw [hd, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at this
                exact this
              exact hρ_free ⟨a.1 - b.1, by omega⟩ (by dsimp; omega) x₀.1 hsub
          · rintro ⟨⟨y, hy⟩, hyo⟩
            obtain ⟨k, hk⟩ := Quotient.exact (hx₀.trans hyo.symm)
            dsimp only at hk
            refine ⟨⟨k % p, Nat.mod_lt k hp.pos⟩, Subtype.ext (Subtype.ext ?_)⟩
            change (ρ ^ (k % p)) x₀.1 = y
            rw [← hk]
            conv_rhs => rw [← Nat.div_add_mod k p]
            rw [pow_add, pow_mul, hρ_p, one_pow, one_mul]
        rw [← Fintype.card_fin p]
        exact (Fintype.card_congr (Equiv.ofBijective g hgbij)).symm
      simp [hfib]
    have hr_div : p ∣ r := by
      rw [← u.2, ← Fintype.card_coe, hcard_u]
      exact dvd_mul_left p _
    exact hr hr_div
  have hmain := blockCount_monomial_perm p e τ hτ M hM_pow cval hcval hM_single
    (fun i hi ↦ absurd hi (by simpa using hno_subfix i ⟨1, hs_gt1⟩ one_pos))
    (fun i ↦ Or.inl (hno_subfix i)) d
  rw [blockCount_conj' _ M b.equivFun hconj d]
  by_cases hd1 : d = 1
  · subst hd1
    have hfixed : (Finset.univ.filter fun i : I ↦ τ i = i).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact by simpa using hno_subfix i ⟨1, hs_gt1⟩ one_pos
    rw [hmain.2 hs_gt1, hfixed]
  · exact hmain.1 hd1 hd

/-- For an odd prime `p`, if `σ` acts freely of order `p` on `X = Fin m' × ZMod p` by
`(i, a) ↦ (i, a + 1)`, then `Λ^r(K[X])` has `(if p ∣ r then C(m', r / p) else 0)` trivial blocks
`J_1`, only `J_1` and `J_p` blocks, and no blocks of any other size
(`results/half-spin-oddp-k1-proof.md` §§3.1–3.2, `919926f`). -/
theorem blockCount_extMap_permOp_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (m' r : ℕ) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let σ : Equiv.Perm (Fin m' × ZMod p) :=
      { toFun := fun x ↦ (x.1, x.2 + 1)
        invFun := fun x ↦ (x.1, x.2 - 1)
        left_inv := fun ⟨i, a⟩ ↦ by simp
        right_inv := fun ⟨i, a⟩ ↦ by simp }
    (∀ d, d ≠ 1 → d ≠ p → blockCount (extMap r (permOp K σ)) d = 0) ∧
    blockCount (extMap r (permOp K σ)) 1 = if p ∣ r then Nat.choose m' (r / p) else 0 := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let X := Fin m' × ZMod p
  let _ : LinearOrder X := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let σ : Equiv.Perm X :=
    { toFun := fun x ↦ (x.1, x.2 + 1)
      invFun := fun x ↦ (x.1, x.2 - 1)
      left_inv := fun ⟨i, a⟩ ↦ by simp
      right_inv := fun ⟨i, a⟩ ↦ by simp }
  have hσ_pow : ∀ (n : ℕ) (x : X), (σ ^ n) x = (x.1, x.2 + (n : ZMod p)) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [σ, Nat.cast_succ, add_assoc]
  have hσp : σ ^ p = 1 := by
    ext ⟨i, a⟩ <;> simp [hσ_pow]
  let b := (Pi.basisFun K X).exteriorPower r
  let I := Set.powersetCard X r
  let τ : Equiv.Perm I := mapSubsetEquiv r σ
  have hτp : τ ^ (p ^ 1) = 1 := by
    rw [pow_one]
    ext u x
    rw [mapSubsetEquiv_pow, hσp]
    simp [mapSubsetEquiv, Equiv.Perm.one_def]
  let M : Module.End K (I → K) :=
    b.equivFun.toLinearMap.comp ((extMap r (permOp K σ)).comp b.equivFun.symm.toLinearMap)
  have hconj : ∀ z, b.equivFun (extMap r (permOp K σ) z) = M (b.equivFun z) := fun z ↦ by
    simp [M]
  have hM_pow : M ^ (p ^ 1) = 1 := by
    rw [pow_one]
    have h1 : ∀ n, M ^ n = b.equivFun.toLinearMap.comp
        ((extMap r (permOp K σ) ^ n).comp b.equivFun.symm.toLinearMap) := by
      intro n
      induction n with
      | zero =>
        refine LinearMap.ext fun f ↦ ?_
        simp only [pow_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.End.one_apply,
          LinearEquiv.apply_symm_apply]
      | succ n ih =>
        rw [pow_succ', pow_succ', ih]
        refine LinearMap.ext fun f ↦ ?_
        simp [M, Module.End.mul_apply]
    rw [h1 p, extMap_pow, permOp_pow, hσp]
    have hperm1 : permOp K (1 : Equiv.Perm X) = 1 := by
      refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
      simp [Equiv.Perm.one_def]
    rw [hperm1, extMap, Module.End.one_eq_id, exteriorPower.map_id]
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
      Module.End.one_apply, LinearEquiv.apply_symm_apply]
  have hstep : ∀ u : I, ∃ (π : Equiv.Perm (Fin r)),
      (∀ i, σ (Set.powersetCard.ofFinEmbEquiv.symm u i) =
        Set.powersetCard.ofFinEmbEquiv.symm (τ u) (π i)) ∧
      M (Pi.single u 1) = (Equiv.Perm.sign π : K) • Pi.single (τ u) 1 := by
    intro u
    obtain ⟨π, hπ_eq, hπ⟩ := extMap_permOp_basis (K := K) r σ u
    refine ⟨π, hπ_eq, ?_⟩
    change b.equivFun (extMap r (permOp K σ) (b.equivFun.symm (Pi.single u 1))) = _
    have hb : b.equivFun.symm (Pi.single u (1 : K)) = b u := by
      apply b.equivFun.injective; rw [b.equivFun.apply_symm_apply]; funext v
      simp [Basis.equivFun_self, Pi.single_apply, eq_comm]
    rw [hb, show extMap r (permOp K σ) (b u) = (Equiv.Perm.sign π : K) • b (τ u) from hπ, map_smul]
    congr 1; funext v; simp [Basis.equivFun_self, Pi.single_apply, eq_comm]
  choose πs hπs_eq hM_single using hstep
  let cval : I → K := fun u ↦ (Equiv.Perm.sign (πs u) : K)
  have hcval : ∀ u, cval u ≠ 0 := fun u ↦ by
    dsimp only [cval]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (πs u)) with h | h <;> rw [h] <;> simp
  have hfix : ∀ u, τ u = u → cval u = 1 := by
    intro u hu
    have hπp : πs u ^ p = 1 := by
      refine Equiv.ext fun i ↦ ?_
      apply (Set.powersetCard.ofFinEmbEquiv.symm u).injective
      have hiter : ∀ (n : ℕ) (j : Fin r), (σ ^ n) (Set.powersetCard.ofFinEmbEquiv.symm u j) =
          Set.powersetCard.ofFinEmbEquiv.symm u ((πs u ^ n) j) := by
        intro n
        induction n with
        | zero => intro j; simp
        | succ n ih =>
          intro j
          rw [pow_succ', Equiv.Perm.mul_apply, ih, hπs_eq u, hu, ← Equiv.Perm.mul_apply,
            ← pow_succ']
      rw [← hiter p i, hσp]
      simp
    have hsign_pow : (Equiv.Perm.sign (πs u)) ^ p = 1 := by
      rw [← map_pow, hπp, map_one]
    have hsign1 : Equiv.Perm.sign (πs u) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (πs u)) with h | h
      · exact h
      · rw [h, hp_odd.neg_one_pow] at hsign_pow
        exact absurd (congrArg Units.val hsign_pow) (by decide)
    simp [cval, hsign1]
  have horbit : ∀ u : I, (∀ t : Fin (p ^ 1), 0 < t.1 → (τ ^ t.1) u ≠ u) ∨ τ u = u := by
    intro u
    by_cases h : τ u = u
    · exact Or.inr h
    · left
      intro t ht hfix_t
      have hcop : Nat.Coprime t.1 p :=
        ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt ht (by simpa using t.2))).symm
      have hbez : ∃ a : ℕ, (a * t.1) % p = 1 := by
        have hg := Nat.gcd_eq_gcd_ab t.1 p
        rw [hcop.gcd_eq_one, Nat.cast_one] at hg
        let a_int : ℤ := Nat.gcdA t.1 p
        have hp_int : (p : ℤ) > 0 := by exact_mod_cast hp.pos
        let a : ℕ := (a_int % (p : ℤ)).toNat
        refine ⟨a, ?_⟩
        have ha_cast : (a : ℤ) = a_int % (p : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg a_int hp_int.ne')
        have hmod : ((a * t.1 : ℕ) : ℤ) % (p : ℤ) = 1 := by
          rw [Nat.cast_mul, ha_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
          have h2 : a_int * (t.1 : ℤ) = 1 - (p : ℤ) * Nat.gcdB t.1 p := by linarith
          rw [h2, sub_eq_add_neg,
            show -(↑p * Nat.gcdB t.1 p) = (p : ℤ) * (-Nat.gcdB t.1 p) by ring,
            Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp.one_lt)]
        exact_mod_cast hmod
      obtain ⟨a, ha⟩ := hbez
      have hstab : ∀ k : ℕ, (τ ^ (k * t.1)) u = u := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hfix_t, ih]
      have h1 := hstab a
      have hmod : τ ^ (a * t.1) = τ ^ ((a * t.1) % p) := by
        conv_lhs => rw [← Nat.div_add_mod (a * t.1) p]
        rw [pow_add, pow_mul, show τ ^ p = 1 from by simpa using hτp, one_pow, one_mul]
      rw [hmod, ha, pow_one] at h1
      exact h h1
  have hmain := fun d ↦ blockCount_monomial_perm p 1 τ hτp M hM_pow cval hcval hM_single hfix
    horbit d
  have hcard_fixed : (Finset.univ.filter fun u : I ↦ τ u = u).card =
      if p ∣ r then Nat.choose m' (r / p) else 0 := by
    have hfix_iff : ∀ u : I,
        τ u = u ↔ ∀ i a b, (i, a) ∈ (u : Finset X) → (i, b) ∈ (u : Finset X) := by
      intro u
      constructor
      · intro hu i a b ha
        have hiter : ∀ n : ℕ, (i, a + (n : ZMod p)) ∈ (u : Finset X) := by
          intro n
          have hmap : (u : Finset X).map (σ ^ n).toEmbedding = (u : Finset X) := by
            have := congrArg Subtype.val (show (τ ^ n) u = u by
              induction n with
              | zero => simp
              | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hu])
            rw [mapSubsetEquiv_pow] at this; exact this
          rw [← hmap]
          exact Finset.mem_map.mpr ⟨(i, a), ha, hσ_pow n (i, a)⟩
        have h := hiter (b - a).val
        simpa [ZMod.natCast_zmod_val] using h
      · intro hall
        apply Subtype.ext
        ext ⟨i, a⟩
        simp only [τ, mapSubsetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨⟨j, b⟩, hjb, hEq⟩
          have hj : j = i := congrArg Prod.fst hEq
          subst hj
          exact hall j b a hjb
        · intro hia
          exact ⟨(i, a - 1), hall i a (a - 1) hia, by simp [σ]⟩
    have hu_prod : ∀ u : I, τ u = u →
        (u : Finset (Fin m' × ZMod p)) =
          u.1.image Prod.fst ×ˢ (Finset.univ : Finset (ZMod p)) := by
      intro u hu
      have hall := (hfix_iff u).mp hu
      ext ⟨i, a⟩
      rw [Finset.mem_product, Finset.mem_image]
      simp only [Finset.mem_univ, and_true]
      constructor
      · intro hia; exact ⟨(i, a), hia, rfl⟩
      · rintro ⟨⟨j, b⟩, hjb, hji⟩; dsimp at hji; subst hji; exact hall j b a hjb
    by_cases hpr : p ∣ r
    · simp only [hpr, ↓reduceIte]
      obtain ⟨k, hk⟩ := hpr
      have hdiv : r / p = k := by rw [hk, Nat.mul_div_cancel_left k hp.pos]
      rw [hdiv]
      conv_rhs =>
        rw [← Fintype.card_fin m', ← Finset.card_univ,
          ← Finset.card_powersetCard k (Finset.univ : Finset (Fin m'))]
      symm
      refine Finset.card_bij
        (fun A hA ↦ ⟨A ×ˢ (Finset.univ : Finset (ZMod p)), by
          change (A ×ˢ (Finset.univ : Finset (ZMod p))).card = r
          rw [Finset.card_product, (Finset.mem_powersetCard.mp hA).2, Finset.card_univ,
            ZMod.card p, hk, mul_comm]⟩)
        ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hfix_iff _).mpr ?_⟩
        intro i a b ha
        rw [Finset.mem_product] at ha ⊢
        exact ⟨ha.1, Finset.mem_univ b⟩
      · intro A₁ _ A₂ _ hEq
        ext i
        have hiff : (i, (0 : ZMod p)) ∈ A₁ ×ˢ (Finset.univ : Finset (ZMod p)) ↔
            (i, (0 : ZMod p)) ∈ A₂ ×ˢ (Finset.univ : Finset (ZMod p)) :=
          iff_of_eq (congrArg (fun u : I ↦ (i, (0 : ZMod p)) ∈ (u : Finset (Fin m' × ZMod p))) hEq)
        rw [Finset.mem_product, Finset.mem_product] at hiff
        simpa using hiff
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        let A : Finset (Fin m') := u.1.image Prod.fst
        have hu_eq : (u : Finset (Fin m' × ZMod p)) = A ×ˢ (Finset.univ : Finset (ZMod p)) :=
          hu_prod u hu
        have hAcard : A.card = k := by
          have hc : u.1.card = r := u.2
          rw [hu_eq, Finset.card_product, Finset.card_univ, ZMod.card p, hk] at hc
          exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
        exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩,
          Subtype.ext hu_eq.symm⟩
    · simp only [hpr, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hu
      let A : Finset (Fin m') := u.1.image Prod.fst
      have hu_eq : (u : Finset (Fin m' × ZMod p)) = A ×ˢ (Finset.univ : Finset (ZMod p)) :=
        hu_prod u hu
      have hc : u.1.card = r := u.2
      rw [hu_eq, Finset.card_product, Finset.card_univ, ZMod.card p] at hc
      exact hpr ⟨A.card, by linarith⟩
  refine ⟨fun d hd1 hdp ↦ ?_, ?_⟩
  · rw [blockCount_conj' _ M b.equivFun hconj d]
    exact (hmain d).1 hd1 (by simpa using hdp)
  · rw [blockCount_conj' _ M b.equivFun hconj 1, (hmain 1).2 (by simpa using hp.one_lt),
      hcard_fixed]

/-- `Λ^r(J_{p^k})` is free over `C_{p^k}` whenever `p ∤ r`
(`papers/oddp-parity-note/oddp-parity-note.md` §4, `a392de0`). -/
theorem blockCount_extMap_jordanBlock_prime_pow_free (p : ℕ) [Fact p.Prime] [CharP K p]
    (k r d : ℕ) (hr : ¬ p ∣ r) (hd : d ≠ p ^ k) :
    blockCount (extMap r (jordanBlock K (p ^ k))) d = 0 := by
  let σ : Equiv.Perm (ZMod (p ^ k)) := Equiv.addRight (1 : ZMod (p ^ k))
  have hcyc : cycOp K (p ^ k) = permOp K σ := by
    refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
    simp [cycOp, permOp, σ, sub_eq_add_neg]
  have hσ_pow : ∀ (n : ℕ) (x : ZMod (p ^ k)), (σ ^ n) x = x + (n : ZMod (p ^ k)) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [σ, Nat.cast_succ, add_assoc]
  have hσ_ord : σ ^ (p ^ k) = 1 := by
    ext x; simp [hσ_pow]
  have hσ_free : ∀ t : Fin (p ^ k), 0 < t.1 → ∀ x : ZMod (p ^ k), (σ ^ t.1) x ≠ x := by
    intro t ht x h
    rw [hσ_pow] at h
    have h0 : (t.1 : ZMod (p ^ k)) = 0 := by simpa using congrArg (· - x) h
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt t.2, ZMod.val_zero] at hv
    omega
  rw [blockCount_extMap_conj (cycOpEquiv K p k) (cycOpEquiv_map p k) r d, hcyc]
  exact blockCount_extMap_permOp_free p k r σ hσ_ord hσ_free hr d hd

/-- **Heller-shift lemma for `Λ^r(J_{q - 1})`** (`papers/oddp-parity-note/oddp-parity-note.md` §4,
`a392de0`, refereed in `results/half-spin-oddp-kouwenhoven-check.md` §2, `5e9c737` and
`results/half-spin-oddp-k1-check.md` §4, `a60ee1e`):
for every prime `p`, field `K` of char `p`, `k : ℕ`, `q = p ^ k`, `p ∤ r`, and `1 ≤ j < q`,
`blockCount (Λ^r J_{q-1}) j = blockCount (Λ^(r-1) J_{q-1}) (q - j)`. -/
theorem heller_shift_extMap_jordanBlock_sub_one (p : ℕ) [Fact p.Prime] [CharP K p]
    (k r : ℕ) (hr : ¬ p ∣ r) {j : ℕ} (hj1 : 1 ≤ j) (hjq : j < p ^ k) :
    blockCount (extMap r (jordanBlock K (p ^ k - 1))) j =
      blockCount (extMap (r - 1) (jordanBlock K (p ^ k - 1))) (p ^ k - j) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  have hr1 : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst hr0; exact hr (dvd_zero p)
  -- Split `Fin q → K ≃ₗ[K] (Fin (q - 1) → K) × K` via coordinates `0..q-2` and `q - 1`.
  let splitE : (Fin q → K) ≃ₗ[K] (Fin (q - 1) → K) × K :=
    { toFun := fun v ↦ (fun i ↦ v ⟨i.1, by omega⟩, v ⟨q - 1, by omega⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p i ↦ if h : i.1 < q - 1 then p.1 ⟨i.1, h⟩ else p.2
      left_inv := fun v ↦ by
        funext i
        dsimp only
        split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun i ↦ by simp [i.2]) ?_
        simp }
  let ι₀ : (Fin (q - 1) → K) →ₗ[K] (Fin q → K) :=
    splitE.symm.toLinearMap.comp (LinearMap.inl K (Fin (q - 1) → K) K)
  have hι₀_map : ∀ w, ι₀ (jordanBlock K (q - 1) w) = jordanBlock K q (ι₀ w) := by
    intro w
    funext i
    simp only [ι₀, LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_coe, splitE,
      LinearEquiv.coe_symm_mk, jordanBlock, LinearMap.add_apply, Module.End.one_apply,
      Pi.add_apply, shift, LinearMap.pi_apply]
    by_cases h1 : i.1 < q - 1
    · by_cases h2 : i.1 + 1 < q - 1
      · have h3 : i.1 + 1 < q := by omega
        simp [h1, h2, h3]
      · by_cases h3 : i.1 + 1 < q
        · simp [h1, h2, h3]
        · exfalso; omega
    · have h3 : ¬ i.1 + 1 < q := by omega
      simp [h1, h3]
  let ι : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^r (Fin q → K)) :=
    exteriorPower.map r ι₀
  have hι_map : ∀ a,
      ι (extMap r (jordanBlock K (q - 1)) a) = extMap r (jordanBlock K q) (ι a) := by
    intro a
    have hlin :
        ι.comp (extMap r (jordanBlock K (q - 1))) = (extMap r (jordanBlock K q)).comp ι := by
      change (exteriorPower.map r ι₀).comp (exteriorPower.map r (jordanBlock K (q - 1))) =
        (exteriorPower.map r (jordanBlock K q)).comp (exteriorPower.map r ι₀)
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1; exact LinearMap.ext hι₀_map
    exact LinearMap.congr_fun hlin a
  -- Vector-space decomposition of `Λ^r(Fin q → K)` via `extProdEquiv`.
  let extProd := (extMapEquiv r splitE).trans (extProdEquiv K (Fin (q - 1) → K) K r).symm
  let eK1 : (⋀[K]^1 K) ≃ₗ[K] K := extOneEquiv K K
  -- Define `π : Λ^r(Fin q → K) →ₗ[K] Λ^(r - 1)(Fin (q - 1) → K)` by projecting to coord `r - 1`.
  let idx1 : Fin (r + 1) := ⟨r - 1, by omega⟩
  have hidx1_sub : r - idx1.1 = 1 := by dsimp [idx1]; omega
  let proj1 : ((⋀[K]^idx1.1 (Fin (q - 1) → K)) ⊗[K] (⋀[K]^(r - idx1.1) K)) →ₗ[K]
      (⋀[K]^(r - 1) (Fin (q - 1) → K)) :=
    (TensorProduct.rid K (⋀[K]^(r - 1) (Fin (q - 1) → K))).toLinearMap.comp
      (TensorProduct.map LinearMap.id
        (eK1.toLinearMap.comp
          (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n K) hidx1_sub)).toLinearMap))
  let π : (⋀[K]^r (Fin q → K)) →ₗ[K] (⋀[K]^(r - 1) (Fin (q - 1) → K)) :=
    proj1.comp ((LinearMap.proj idx1).comp extProd.toLinearMap)
  -- `ι` is injective because `ι₀` has a left inverse.
  have hι_inj : Function.Injective ι := by
    let ρ₀ : (Fin q → K) →ₗ[K] (Fin (q - 1) → K) :=
      (LinearMap.fst K (Fin (q - 1) → K) K).comp splitE.toLinearMap
    have hcomp : exteriorPower.map r ρ₀ ∘ₗ ι = LinearMap.id := by
      change (exteriorPower.map r ρ₀).comp (exteriorPower.map r ι₀) = LinearMap.id
      rw [← exteriorPower.map_comp]
      have : ρ₀.comp ι₀ = LinearMap.id := by
        refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
        simp [ρ₀, ι₀, splitE, i.2]
      rw [this, exteriorPower.map_id]
    exact Function.LeftInverse.injective (g := exteriorPower.map r ρ₀) fun x ↦
      LinearMap.congr_fun hcomp x
  -- Compute `extProd` on `ι a` and on `x ∧ e_{q-1}`.
  let eq_last : Fin q → K := splitE.symm (0, 1)
  have hcast_ι_prod : ∀ {a c : ℕ} (hac : a = c) (u : Fin a → ((Fin (q - 1) → K) × K)),
      LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d ((Fin (q - 1) → K) × K)) hac)
        (exteriorPower.ιMulti K a u) =
      exteriorPower.ιMulti K c (u ∘ Fin.cast hac.symm) := by
    intro a c hac u; subst hac; rfl
  let idxR : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  let v0K : Fin (r - idxR.1) → K := Fin.elim0 ∘ Fin.cast (Nat.sub_self r)
  have hι_extProd : ∀ a, extProd (ι a) =
      Pi.single (M := fun i : Fin (r + 1) ↦
          (⋀[K]^i.1 (Fin (q - 1) → K)) ⊗[K] (⋀[K]^(r - i.1) K))
        idxR (a ⊗ₜ[K] exteriorPower.ιMulti K (r - idxR.1) v0K) := by
    intro a
    let LHS : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K]
        (∀ i : Fin (r + 1), (⋀[K]^i.1 (Fin (q - 1) → K)) ⊗[K] (⋀[K]^(r - i.1) K)) :=
      extProd.toLinearMap.comp ι
    let RHS : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K]
        (∀ i : Fin (r + 1), (⋀[K]^i.1 (Fin (q - 1) → K)) ⊗[K] (⋀[K]^(r - i.1) K)) :=
      (LinearMap.single K
        (fun i : Fin (r + 1) ↦ (⋀[K]^i.1 (Fin (q - 1) → K)) ⊗[K] (⋀[K]^(r - i.1) K)) idxR).comp
        ((TensorProduct.mk K (⋀[K]^idxR.1 (Fin (q - 1) → K)) (⋀[K]^(r - idxR.1) K)).flip
          (exteriorPower.ιMulti K (r - idxR.1) v0K))
    suffices hLR : LHS = RHS from LinearMap.congr_fun hLR a
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    apply (extProdEquiv K (Fin (q - 1) → K) K r).injective
    simp only [LinearMap.compAlternatingMap_apply, LHS, RHS, LinearMap.comp_apply,
      LinearMap.single_apply, LinearMap.flip_apply, extProd, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe]
    change exteriorPower.map r splitE.toLinearMap
        (exteriorPower.map r ι₀ (exteriorPower.ιMulti K r w)) =
      extProdTo K (Fin (q - 1) → K) K r _
    simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single idxR]
    · simp only [Pi.single_eq_same, exteriorPower.map_apply_ιMulti]
      change _ = extProdSummand K (Fin (q - 1) → K) K r idxR
        (exteriorPower.ιMulti K idxR.1 w ⊗ₜ[K] exteriorPower.ιMulti K (r - idxR.1) v0K)
      rw [extProdSummand_tmul_ιMulti r idxR w v0K,
        hcast_ι_prod (Nat.add_sub_of_le (Nat.le_of_lt_succ idxR.2))]
      congr 1
      funext t
      have hfin : Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ idxR.2)).symm t =
          Fin.castAdd (r - idxR.1) t := Fin.ext rfl
      simp [Function.comp_apply, hfin, ι₀]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let castR : (⋀[K]^((r - 1) + 1) (Fin q → K)) ≃ₗ[K] (⋀[K]^r (Fin q → K)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin q → K)) (Nat.sub_add_cancel hr1))
  let sec : (⋀[K]^(r - 1) (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^r (Fin q → K)) :=
    castR.toLinearMap.comp
      (((exteriorPower.wedge K (Fin q → K) (r - 1) 1).flip
        (exteriorPower.ιMulti K 1 ![eq_last])).comp (exteriorPower.map (r - 1) ι₀))
  let v1K : Fin (r - idx1.1) → K := ![(1 : K)] ∘ Fin.cast hidx1_sub
  have hsec_extProd : ∀ b, extProd (sec b) =
      Pi.single (M := fun i : Fin (r + 1) ↦
          (⋀[K]^i.1 (Fin (q - 1) → K)) ⊗[K] (⋀[K]^(r - i.1) K))
        idx1 (b ⊗ₜ[K] exteriorPower.ιMulti K (r - idx1.1) v1K) := by
    intro b
    let LHS : (⋀[K]^(r - 1) (Fin (q - 1) → K)) →ₗ[K]
        (∀ i : Fin (r + 1), (⋀[K]^i.1 (Fin (q - 1) → K)) ⊗[K] (⋀[K]^(r - i.1) K)) :=
      extProd.toLinearMap.comp sec
    let RHS : (⋀[K]^(r - 1) (Fin (q - 1) → K)) →ₗ[K]
        (∀ i : Fin (r + 1), (⋀[K]^i.1 (Fin (q - 1) → K)) ⊗[K] (⋀[K]^(r - i.1) K)) :=
      (LinearMap.single K
        (fun i : Fin (r + 1) ↦ (⋀[K]^i.1 (Fin (q - 1) → K)) ⊗[K] (⋀[K]^(r - i.1) K)) idx1).comp
        ((TensorProduct.mk K (⋀[K]^idx1.1 (Fin (q - 1) → K)) (⋀[K]^(r - idx1.1) K)).flip
          (exteriorPower.ιMulti K (r - idx1.1) v1K))
    suffices hLR : LHS = RHS from LinearMap.congr_fun hLR b
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    apply (extProdEquiv K (Fin (q - 1) → K) K r).injective
    simp only [LinearMap.compAlternatingMap_apply, LHS, RHS, LinearMap.comp_apply,
      LinearMap.single_apply, LinearMap.flip_apply, extProd, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe]
    change exteriorPower.map r splitE.toLinearMap (sec (exteriorPower.ιMulti K (r - 1) w)) =
      extProdTo K (Fin (q - 1) → K) K r _
    simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single idx1]
    · simp only [Pi.single_eq_same, sec, castR, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.flip_apply, exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]
      change _ = extProdSummand K (Fin (q - 1) → K) K r idx1
        (exteriorPower.ιMulti K idx1.1 w ⊗ₜ[K] exteriorPower.ιMulti K (r - idx1.1) v1K)
      rw [extProdSummand_tmul_ιMulti r idx1 w v1K]
      have hcast_map : ∀ {a c : ℕ} (hac : a = c) (z : ⋀[K]^a (Fin q → K)),
          exteriorPower.map c splitE.toLinearMap
            (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin q → K)) hac) z) =
          LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d ((Fin (q - 1) → K) × K)) hac)
            (exteriorPower.map a splitE.toLinearMap z) := by
        intro a c hac z; subst hac; rfl
      rw [hcast_map (Nat.sub_add_cancel hr1), exteriorPower.map_apply_ιMulti,
        hcast_ι_prod (Nat.sub_add_cancel hr1),
        hcast_ι_prod (Nat.add_sub_of_le (Nat.le_of_lt_succ idx1.2))]
      congr 1
      funext t
      by_cases ht : t.1 < r - 1
      · have h1 : Fin.cast (Nat.sub_add_cancel hr1).symm t = Fin.castAdd 1 ⟨t.1, ht⟩ :=
          Fin.ext rfl
        have h2 : Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ idx1.2)).symm t =
            Fin.castAdd (r - idx1.1) ⟨t.1, ht⟩ := Fin.ext rfl
        simp only [Function.comp_apply, h1, h2, Fin.append_left, ι₀, LinearMap.comp_apply,
          LinearMap.inl_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      · have ht' : t.1 = r - 1 := by omega
        have h1 : Fin.cast (Nat.sub_add_cancel hr1).symm t = Fin.natAdd (r - 1) 0 :=
          Fin.ext (by dsimp; omega)
        have h2 : Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ idx1.2)).symm t =
            Fin.natAdd idx1.1 ⟨0, by dsimp [idx1]; omega⟩ := Fin.ext (by dsimp [idx1]; omega)
        simp only [Function.comp_apply, h1, h2, Fin.append_right, Matrix.cons_val_zero, eq_last,
          v1K]
        have h3 : Fin.cast hidx1_sub ⟨0, by dsimp [idx1]; omega⟩ = (0 : Fin 1) := Fin.ext rfl
        simp [h3]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hπ_sec : ∀ b, π (sec b) = b := fun b ↦ by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply, hsec_extProd,
      Pi.single_eq_same, proj1, TensorProduct.map_tmul, LinearMap.id_apply]
    have hcast_K : ∀ {a c : ℕ} (hac : a = c) (u : Fin a → K),
        LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d K) hac) (exteriorPower.ιMulti K a u) =
        exteriorPower.ιMulti K c (u ∘ Fin.cast hac.symm) := by
      intro a c hac u; subst hac; rfl
    rw [hcast_K hidx1_sub v1K]
    have hv1 : v1K ∘ Fin.cast hidx1_sub.symm = ![1] := by
      funext i; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; rfl
    rw [hv1]
    have he1 : eK1 (exteriorPower.ιMulti K 1 ![1]) = 1 := by simp [eK1, extOneEquiv]
    rw [he1, TensorProduct.rid_tmul, one_smul]
  have hπ_surj : Function.Surjective π := fun b ↦ ⟨sec b, hπ_sec b⟩
  have hπ_ι : ∀ a, π (ι a) = 0 := fun a ↦ by
    have hne : idx1 ≠ idxR := by
      intro h; have := congrArg Fin.val h; dsimp [idx1, idxR] at this; omega
    simp [π, hι_extProd, Pi.single_eq_of_ne hne]
  -- Exactness `range ι = ker π` by dimension count (`range ι ≤ ker π` and equal finranks).
  have hexact : LinearMap.range ι = LinearMap.ker π := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨a, rfl⟩; exact hπ_ι a
    · have hrn := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top] at hrn
      rw [LinearMap.finrank_range_of_inj hι_inj]
      simp only [exteriorPower.finrank_eq, finrank_fin_fun] at hrn ⊢
      have hpas : Nat.choose q r = Nat.choose (q - 1) r + Nat.choose (q - 1) (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq, ← Nat.sub_add_cancel hr1]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr1, add_comm]
      omega
  -- Check `π (extMap r (J_q) z) = extMap (r - 1) (J_{q-1}) (π z)` on `ι a` and on `sec b`.
  have hπ_map : ∀ z, π (extMap r (jordanBlock K q) z) =
      extMap (r - 1) (jordanBlock K (q - 1)) (π z) := by
    intro z
    have hker : z - sec (π z) ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hπ_sec, sub_self]
    rw [← hexact] at hker
    obtain ⟨a, ha⟩ := hker
    have hz : z = ι a + sec (π z) := eq_add_of_sub_eq ha.symm
    rw [hz, map_add, map_add, map_add, map_add, hπ_ι, map_zero, zero_add,
      ← hι_map, hπ_ι, zero_add, hπ_sec]
    -- Reduce to showing `π (extMap r (J_q) (sec b)) = extMap (r - 1) (J_{q - 1}) b`.
    set b := π z
    let L₁ : (⋀[K]^(r - 1) (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^(r - 1) (Fin (q - 1) → K)) :=
      π.comp ((extMap r (jordanBlock K q)).comp sec)
    suffices hL : L₁ = extMap (r - 1) (jordanBlock K (q - 1)) from LinearMap.congr_fun hL b
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    simp only [LinearMap.compAlternatingMap_apply, L₁, LinearMap.comp_apply, extMap, sec, castR,
      LinearEquiv.coe_coe, LinearMap.flip_apply, exteriorPower.map_apply_ιMulti,
      exteriorPower.wedge_ιMulti]
    have hcast_map : ∀ {a c : ℕ} (hac : a = c) (L : (Fin q → K) →ₗ[K] (Fin q → K))
        (u : ⋀[K]^a (Fin q → K)),
        exteriorPower.map c L
          (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin q → K)) hac) u) =
        LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin q → K)) hac)
          (exteriorPower.map a L u) := by
      intro a c hac L u; subst hac; rfl
    rw [hcast_map (Nat.sub_add_cancel hr1), exteriorPower.map_apply_ιMulti]
    -- `jordanBlock K q eq_last = eq_last + ι₀ v_top` where `v_top ∈ Fin (q - 1) → K`.
    let v_top : Fin (q - 1) → K :=
      if h : 0 < q - 1 then Pi.single ⟨q - 2, by omega⟩ 1 else 0
    have hJ_last : jordanBlock K q eq_last = eq_last + ι₀ v_top := by
      funext i
      simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
        LinearMap.pi_apply, eq_last, ι₀, LinearMap.comp_apply, LinearMap.inl_apply,
        LinearEquiv.coe_coe, splitE, LinearEquiv.coe_symm_mk]
      congr 1
      by_cases h1 : i.1 + 1 < q
      · have hi1 : i.1 < q - 1 := by omega
        have hq2 : 0 < q - 1 := by omega
        by_cases h2 : i.1 + 1 < q - 1
        · have hne : (⟨i.1, hi1⟩ : Fin (q - 1)) ≠ ⟨q - 2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, hi1, h2, v_top, hq2, Pi.single_eq_of_ne hne]
        · have heq : (⟨i.1, hi1⟩ : Fin (q - 1)) = ⟨q - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp [h1, hi1, h2, v_top, hq2, heq]
      · have hi1 : ¬ i.1 < q - 1 := by omega
        simp [h1, hi1]
    let base : Fin ((r - 1) + 1) → (Fin q → K) :=
      Fin.append (fun i ↦ ι₀ (jordanBlock K (q - 1) (w i))) ![eq_last]
    let lastIdx : Fin ((r - 1) + 1) := Fin.natAdd (r - 1) 0
    have hcomp : jordanBlock K q ∘ Fin.append (ι₀ ∘ w) ![eq_last] =
        Function.update base lastIdx (eq_last + ι₀ v_top) := by
      funext t
      refine Fin.addCases (m := r - 1) (n := 1) ?_ ?_ t
      · intro i
        have hne : Fin.castAdd 1 i ≠ lastIdx := by
          intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
        simp [base, Function.update_of_ne hne, hι₀_map]
      · intro i
        have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        simp [lastIdx, hJ_last]
    have hbase_eq : Function.update base lastIdx eq_last = base := by
      funext t
      refine Fin.addCases (m := r - 1) (n := 1) ?_ ?_ t
      · intro i
        have hne : Fin.castAdd 1 i ≠ lastIdx := by
          intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
        simp [Function.update_of_ne hne]
      · intro i
        have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        simp [base, lastIdx]
    have hrem_in_ι : castR (exteriorPower.ιMulti K ((r - 1) + 1)
        (Function.update base lastIdx (ι₀ v_top))) ∈ LinearMap.range ι := by
      let w' : Fin r → (Fin (q - 1) → K) :=
        (Fin.append (fun i ↦ jordanBlock K (q - 1) (w i)) ![v_top]) ∘
          Fin.cast (Nat.sub_add_cancel hr1).symm
      refine ⟨exteriorPower.ιMulti K r w', ?_⟩
      change exteriorPower.map r ι₀ (exteriorPower.ιMulti K r w') = _
      rw [exteriorPower.map_apply_ιMulti]
      have hcast_ι : ∀ {a c : ℕ} (hac : a = c) (u : Fin a → (Fin q → K)),
          LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin q → K)) hac)
            (exteriorPower.ιMulti K a u) =
          exteriorPower.ιMulti K c (u ∘ Fin.cast hac.symm) := by
        intro a c hac u; subst hac; rfl
      change _ = LinearEquiv.ofEq _ _ _ _
      rw [hcast_ι (Nat.sub_add_cancel hr1)]
      congr 1
      funext t
      simp only [Function.comp_apply, w']
      generalize Fin.cast (Nat.sub_add_cancel hr1).symm t = u
      refine Fin.addCases (m := r - 1) (n := 1) ?_ ?_ u
      · intro i
        have hne : Fin.castAdd 1 i ≠ lastIdx := by
          intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
        simp [base, Function.update_of_ne hne]
      · intro i
        have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        simp [lastIdx]
    rw [hcomp, (exteriorPower.ιMulti K ((r - 1) + 1)).map_update_add, hbase_eq, map_add, map_add]
    have hkill : π (castR (exteriorPower.ιMulti K ((r - 1) + 1)
        (Function.update base lastIdx (ι₀ v_top)))) = 0 := by
      rw [← LinearMap.mem_ker, ← hexact]; exact hrem_in_ι
    rw [hkill, add_zero]
    have hsec_eq : castR (exteriorPower.ιMulti K ((r - 1) + 1) base) =
        sec (exteriorPower.ιMulti K (r - 1) (fun i ↦ jordanBlock K (q - 1) (w i))) := by
      simp only [sec, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
        exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti, base]
      rfl
    rw [hsec_eq, hπ_sec]
    rfl
  have hFq : (extMap r (jordanBlock K q) - 1) ^ q = 0 := by
    rw [sub_one_pow_prime_pow p _ k, extMap_pow]
    have hJ : jordanBlock K q ^ q = 1 := by
      have h1 : (jordanBlock K q - 1) ^ q = 0 := by
        rw [jordanBlock_sub_one]
        refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
        rw [shift_pow_apply]; simp
      rw [sub_one_pow_prime_pow p (jordanBlock K q) k, sub_eq_zero] at h1
      exact h1
    rw [hJ, extMap, Module.End.one_eq_id, exteriorPower.map_id, Module.End.one_eq_id, sub_self]
  have hFfree : ∀ c, c ≠ q → blockCount (extMap r (jordanBlock K q)) c = 0 :=
    fun c hc ↦ blockCount_extMap_jordanBlock_prime_pow_free p k r c hr hc
  exact (heller_shift_blockCount ι π hι_inj hπ_surj hexact hι_map hπ_map hFq hFfree).1 j hj1 hjq

end CyclicAndPerm

end OddPJordan

