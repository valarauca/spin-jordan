module

public import OddPBarrier.Restriction
public import OddPBarrier.ParityEquivalence

set_option linter.style.header false

/-!
# Bottom-Layer Functors, Layer Criteria, and Lemma Z

Formalizes the core reviewed and refereed layer-functor infrastructure of the `COD-338`
odd-characteristic Jordan-block investigation:

1. **Functoriality and additivity of `BottomLayer D c` (`F_c`)**
   (`results/half-spin-oddp-tx-proof.md` §2, `2d094b2`, refereed in
   `results/half-spin-oddp-tx-referee.md` §3, `87c68b4`):
   * `bottomLayerHom`, `bottomLayerHom_id`, `bottomLayerHom_comp`, `bottomLayerHom_add`
   * `blockCount_bottomLayerMap_conj`, `blockCount_bottomLayerMap_prodMap`,
     `blockCount_bottomLayerMap_piMap`
   * `finrank_bottomLayer_eq_blockCount` (`Benson Lemma 5.4.1`, reproved in `tx-proof.md` §2)

2. **Exact Layer Dictionary on `J_m`** (`results/half-spin-oddp-n1-contra-r2.md` Cor. 2.2,
   `632c10a`; `results/half-spin-oddp-quiet-referee.md` Step S4, `4134ee2`;
   `results/half-spin-oddp-tx-proof.md` §2, `2d094b2`):
   * `bottomLayerJordanBlockEquiv`: for `D = shift K m ^ s`, `F_c(J_m) ≅ J_{L(c) - L(c + 1)}`
     where `L(c) = min s (m - (c - 1) * s)`.

3. **Triangular Read-Off, Layer Parity Criterion, Layer `sdim` Formula (N3), and Square-Zero Layer
   Lemma**:
   * `blockCount_bottomLayerMap_lt` & `sameModIp_of_bottomLayer_sameModIp` (`tx-proof.md` §2,
     refereed `87c68b4`)
   * `layer_parity_criterion` (`n1-contra-r2.md` Thm. 2.3, verified in `factcheck-contra-r2.md`
     row 3, `632c10a`)
   * `sdim_eq_sum_bottomLayer` (Formula N3, `kgen-phi-extend.md` §1, verified `25a6757`)
   * `square_zero_layer_readoff` (`n1-extend.md` Lemma 4.1 & Cor. 4.2, verified `632c10a`)

4. **Lemma Z** (`results/half-spin-oddp-tx-proof.md` §3.2, `2d094b2`, independently refereed in
   `results/half-spin-oddp-tx-referee.md` §§3, 4.2, `87c68b4`):
   * `lemmaZ`: for any `C_p`-module `W` and `1 ≤ k ≤ p - 1`, `F_k(π ⊗ id_W) = 0`,
     `F_k(ι ⊗ id_W) = 0`, and `F_k(X_2 ⊗ id_W) = 0`.

5. **`Δ`-adic Layer Criterion (`Lemma R2.1`)** (`results/half-spin-oddp-adams-extend-r2.md` §2,
   verified in `factcheck-extend-r2.md` row 1, `3bb4c16`):
   * `DeltaLayer`, `deltaLayerMap`, `deltaLayer_blockCount`, `inIp_iff_deltaLayer_free`.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section BottomLayerFunctor

variable {K M N P : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]
variable [AddCommGroup P] [Module K P]

/-- A linear map intertwining `DM` and `DN` maps `ker DM ∩ im DM^k` into `ker DN ∩ im DN^k`. -/
theorem mapsTo_ker_inf_range_pow_hom {DM : Module.End K M} {DN : Module.End K N}
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (k : ℕ) :
    Submodule.map φ (LinearMap.ker DM ⊓ LinearMap.range (DM ^ k)) ≤
      LinearMap.ker DN ⊓ LinearMap.range (DN ^ k) := by
  have hpow : ∀ x, φ ((DM ^ k) x) = (DN ^ k) (φ x) := by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, hφ, pow_succ, Module.End.mul_apply]
  rintro _ ⟨v, ⟨hvker, ⟨w, rfl⟩⟩, rfl⟩
  refine ⟨?_, ⟨φ w, (hpow w).symm⟩⟩
  change DN (φ ((DM ^ k) w)) = 0
  rw [← hφ, LinearMap.mem_ker.mp hvker, map_zero]

/-- The functorial map `F_c(φ) : BottomLayer DM c →ₗ[K] BottomLayer DN c` induced by any
intertwiner `φ : M →ₗ[K] N` (`results/half-spin-oddp-tx-proof.md` §2, `2d094b2`). -/
def bottomLayerHom (DM : Module.End K M) (DN : Module.End K N)
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (c : ℕ) :
    BottomLayer DM c →ₗ[K] BottomLayer DN c :=
  Submodule.mapQ (layerDen DM c) (layerDen DN c)
    (φ.restrict (p := layerNum DM c) (q := layerNum DN c) fun v hv ↦
      mapsTo_ker_inf_range_pow_hom φ hφ (c - 1) ⟨v, hv, rfl⟩)
    (by
      intro v hv
      exact mapsTo_ker_inf_range_pow_hom φ hφ c ⟨v.1, hv, rfl⟩)

@[simp]
theorem bottomLayerHom_mkQ (DM : Module.End K M) (DN : Module.End K N)
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (c : ℕ) (v : layerNum DM c) :
    bottomLayerHom DM DN φ hφ c (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨φ v.1, mapsTo_ker_inf_range_pow_hom φ hφ (c - 1) ⟨v.1, v.2, rfl⟩⟩ :=
  rfl

theorem bottomLayerHom_id (DM : Module.End K M) (c : ℕ) :
    bottomLayerHom DM DM LinearMap.id (fun _ ↦ rfl) c = LinearMap.id := by
  ext v
  rfl

theorem bottomLayerHom_comp {DM : Module.End K M} {DN : Module.End K N} {DP : Module.End K P}
    (ψ : N →ₗ[K] P) (hψ : ∀ y, ψ (DN y) = DP (ψ y))
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (c : ℕ) :
    (bottomLayerHom DN DP ψ hψ c).comp (bottomLayerHom DM DN φ hφ c) =
      bottomLayerHom DM DP (ψ.comp φ) (fun x ↦ by simp [hφ, hψ]) c := by
  ext v
  rfl

theorem bottomLayerHom_add {DM : Module.End K M} {DN : Module.End K N}
    (φ ψ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (hψ : ∀ x, ψ (DM x) = DN (ψ x)) (c : ℕ) :
    bottomLayerHom DM DN (φ + ψ) (fun x ↦ by simp [hφ, hψ]) c =
      bottomLayerHom DM DN φ hφ c + bottomLayerHom DM DN ψ hψ c := by
  ext v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
    bottomLayerHom_mkQ, ← Submodule.Quotient.mk_add]
  rfl

theorem bottomLayerHom_zero (DM : Module.End K M) (DN : Module.End K N) (c : ℕ) :
    bottomLayerHom DM DN 0 (fun _ ↦ by simp) c = 0 := by
  ext v
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ, LinearMap.zero_apply]
  exact Submodule.Quotient.mk_zero _

@[simp]
theorem bottomLayerMap_mkQ (D x : Module.End K M) (hDx : Commute D x) (c : ℕ) (v : layerNum D c) :
    bottomLayerMap D x hDx c (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨x v.1, mapsTo_ker_inf_range_pow hDx (c - 1) ⟨v.1, v.2, rfl⟩⟩ :=
  rfl

theorem bottomLayerHom_eq_bottomLayerMap (D x : Module.End K M) (hDx : Commute D x) (c : ℕ) :
    bottomLayerHom D D x (fun v ↦ by simpa [Module.End.mul_apply] using
      (LinearMap.congr_fun hDx.eq v).symm) c = bottomLayerMap D x hDx c := by
  ext v
  rfl

/-- An equivalence intertwining `DM` and `DN` induces an equivalence on `BottomLayer`. -/
def bottomLayerEquiv (DM : Module.End K M) (DN : Module.End K N)
    (e : M ≃ₗ[K] N) (he : ∀ x, e (DM x) = DN (e x)) (c : ℕ) :
    BottomLayer DM c ≃ₗ[K] BottomLayer DN c :=
  have he_symm : ∀ y, e.symm (DN y) = DM (e.symm y) := fun y ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  LinearEquiv.ofLinearMap
    (bottomLayerHom DM DN e.toLinearMap he c)
    (bottomLayerHom DN DM e.symm.toLinearMap he_symm c)
    (by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        bottomLayerHom_mkQ, LinearEquiv.coe_coe]
      congr 1; exact Subtype.ext (e.apply_symm_apply v.1))
    (by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        bottomLayerHom_mkQ, LinearEquiv.coe_coe]
      congr 1; exact Subtype.ext (e.symm_apply_apply v.1))

@[simp]
theorem bottomLayerEquiv_mkQ (DM : Module.End K M) (DN : Module.End K N)
    (e : M ≃ₗ[K] N) (he : ∀ x, e (DM x) = DN (e x)) (c : ℕ) (v : layerNum DM c) :
    bottomLayerEquiv DM DN e he c (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk
        ⟨e v.1, mapsTo_ker_inf_range_pow_hom e.toLinearMap he (c - 1) ⟨v.1, v.2, rfl⟩⟩ :=
  rfl

/-- `bottomLayerEquiv` intertwines `bottomLayerMap` when `e` intertwines both `D` and `x`. -/
theorem bottomLayerEquiv_map {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN)
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) (c : ℕ)
    (z : BottomLayer DM c) :
    bottomLayerEquiv DM DN e heD c (bottomLayerMap DM xM hM c z) =
      bottomLayerMap DN xN hN c (bottomLayerEquiv DM DN e heD c z) := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    simp only [bottomLayerEquiv_mkQ, bottomLayerMap_mkQ]
    congr 1
    exact Subtype.ext (hex v.1)

/-- Conjugacy invariance of `blockCount` on `bottomLayerMap`. -/
theorem blockCount_bottomLayerMap_conj {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN)
    (e : M ≃ₗ[K] N) (heD : ∀ v, e (DM v) = DN (e v)) (hex : ∀ v, e (xM v) = xN (e v)) (c d : ℕ) :
    blockCount (bottomLayerMap DM xM hM c) d = blockCount (bottomLayerMap DN xN hN c) d :=
  blockCount_conj' _ _ (bottomLayerEquiv DM DN e heD c)
    (bottomLayerEquiv_map hM hN e heD hex c) d

/-- Binary direct-sum decomposition of `BottomLayer`:
`F_c(M × N) ≃ F_c(M) × F_c(N)`. -/
def bottomLayerProdEquiv (DM : Module.End K M) (DN : Module.End K N) (c : ℕ) :
    BottomLayer (LinearMap.prodMap DM DN) c ≃ₗ[K] BottomLayer DM c × BottomLayer DN c :=
  let hfst : ∀ x : M × N, LinearMap.fst K M N (LinearMap.prodMap DM DN x) =
      DM (LinearMap.fst K M N x) := fun _ ↦ rfl
  let hsnd : ∀ x : M × N, LinearMap.snd K M N (LinearMap.prodMap DM DN x) =
      DN (LinearMap.snd K M N x) := fun _ ↦ rfl
  let hinl : ∀ x : M, LinearMap.inl K M N (DM x) =
      LinearMap.prodMap DM DN (LinearMap.inl K M N x) :=
    fun _ ↦ Prod.ext rfl (map_zero DN).symm
  let hinr : ∀ y : N, LinearMap.inr K M N (DN y) =
      LinearMap.prodMap DM DN (LinearMap.inr K M N y) :=
    fun _ ↦ Prod.ext (map_zero DM).symm rfl
  let f1 := bottomLayerHom (LinearMap.prodMap DM DN) DM (LinearMap.fst K M N) hfst c
  let f2 := bottomLayerHom (LinearMap.prodMap DM DN) DN (LinearMap.snd K M N) hsnd c
  let g1 := bottomLayerHom DM (LinearMap.prodMap DM DN) (LinearMap.inl K M N) hinl c
  let g2 := bottomLayerHom DN (LinearMap.prodMap DM DN) (LinearMap.inr K M N) hinr c
  LinearEquiv.ofLinearMap (f1.prod f2) (g1.coprod g2)
    (by
      apply LinearMap.ext
      rintro ⟨z1, z2⟩
      induction z1 using Submodule.Quotient.induction_on with
      | H v1 =>
        induction z2 using Submodule.Quotient.induction_on with
        | H v2 =>
          apply Prod.ext
          · change f1 (g1 (Submodule.Quotient.mk v1) + g2 (Submodule.Quotient.mk v2)) =
              Submodule.Quotient.mk v1
            rw [map_add]
            simp only [f1, g1, g2, bottomLayerHom_mkQ, ← Submodule.Quotient.mk_add]
            congr 1; exact Subtype.ext (add_zero v1.1)
          · change f2 (g1 (Submodule.Quotient.mk v1) + g2 (Submodule.Quotient.mk v2)) =
              Submodule.Quotient.mk v2
            rw [map_add]
            simp only [f2, g1, g2, bottomLayerHom_mkQ, ← Submodule.Quotient.mk_add]
            congr 1; exact Subtype.ext (zero_add v2.1))
    (by
      apply LinearMap.ext
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H v =>
        change g1 (f1 (Submodule.Quotient.mk v)) + g2 (f2 (Submodule.Quotient.mk v)) =
          Submodule.Quotient.mk v
        simp only [f1, f2, g1, g2, bottomLayerHom_mkQ, ← Submodule.Quotient.mk_add]
        congr 1
        exact Subtype.ext (Prod.ext (add_zero v.1.1) (zero_add v.1.2)))

theorem commute_prodMap {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) :
    Commute (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN) := by
  rw [Commute, SemiconjBy]
  refine LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext ?_ ?_
  · simpa [Module.End.mul_apply] using LinearMap.congr_fun hM.eq a
  · simpa [Module.End.mul_apply] using LinearMap.congr_fun hN.eq b

theorem bottomLayerProdEquiv_map {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (c : ℕ)
    (z : BottomLayer (LinearMap.prodMap DM DN) c) :
    bottomLayerProdEquiv DM DN c
        (bottomLayerMap (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN)
          (commute_prodMap hM hN) c z) =
      LinearMap.prodMap (bottomLayerMap DM xM hM c) (bottomLayerMap DN xN hN c)
        (bottomLayerProdEquiv DM DN c z) := by
  induction z using Submodule.Quotient.induction_on with
  | H v => rfl

/-- `blockCount` of `bottomLayerMap` is additive over binary direct sums (`prodMap`). -/
theorem blockCount_bottomLayerMap_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN) (c d : ℕ) :
    blockCount (bottomLayerMap (LinearMap.prodMap DM DN) (LinearMap.prodMap xM xN)
      (commute_prodMap hM hN) c) d =
      blockCount (bottomLayerMap DM xM hM c) d + blockCount (bottomLayerMap DN xN hN c) d := by
  rw [blockCount_conj' _ _ (bottomLayerProdEquiv DM DN c) (bottomLayerProdEquiv_map hM hN c) d,
    blockCount_prodMap]

/-- Finite direct-sum decomposition of `BottomLayer`:
`F_c(∏ i, Q i) ≃ ∏ i, F_c(Q i)`. -/
def bottomLayerPiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (D : ∀ i, Module.End K (Q i)) (c : ℕ) :
    BottomLayer (LinearMap.piMap D) c ≃ₗ[K] ∀ i, BottomLayer (D i) c :=
  let projInter : ∀ i (v : ∀ j, Q j),
      LinearMap.proj i (LinearMap.piMap D v) = D i (LinearMap.proj i v) :=
    fun _ _ ↦ rfl
  let singleInter : ∀ i (v : Q i),
      LinearMap.single K Q i (D i v) = LinearMap.piMap D (LinearMap.single K Q i v) :=
    fun i v ↦ by
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
  let projF (i : ι) : BottomLayer (LinearMap.piMap D) c →ₗ[K] BottomLayer (D i) c :=
    bottomLayerHom (LinearMap.piMap D) (D i) (LinearMap.proj i) (projInter i) c
  let singleF (i : ι) : BottomLayer (D i) c →ₗ[K] BottomLayer (LinearMap.piMap D) c :=
    bottomLayerHom (D i) (LinearMap.piMap D) (LinearMap.single K Q i) (singleInter i) c
  let toF : BottomLayer (LinearMap.piMap D) c →ₗ[K] ∀ i, BottomLayer (D i) c :=
    LinearMap.pi projF
  let invF : (∀ i, BottomLayer (D i) c) →ₗ[K] BottomLayer (LinearMap.piMap D) c :=
    ∑ i : ι, (singleF i).comp (LinearMap.proj i)
  LinearEquiv.ofLinearMap toF invF
    (by
      apply LinearMap.ext
      intro f
      ext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.sum_apply,
        LinearMap.pi_apply, LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · induction f j using Submodule.Quotient.induction_on with
        | H v =>
          dsimp only [projF, singleF]
          rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]
          congr 1
          exact Subtype.ext (Pi.single_eq_same j v.1)
      · intro i _ hij
        induction f i using Submodule.Quotient.induction_on with
        | H v =>
          dsimp only [projF, singleF]
          rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ, Submodule.Quotient.mk_eq_zero]
          have hv0 : (LinearMap.single K Q i v.1) j = 0 := Pi.single_eq_of_ne (Ne.symm hij) v.1
          change (LinearMap.single K Q i v.1) j ∈
            (LinearMap.ker (D j) ⊓ LinearMap.range (D j ^ c) : Submodule K (Q j))
          rw [hv0]
          exact Submodule.zero_mem _
      · intro h; exact absurd (Finset.mem_univ j) h)
    (by
      apply LinearMap.ext
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H v =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.sum_apply,
          LinearMap.pi_apply, LinearMap.proj_apply]
        have hterm : ∀ i : ι,
            singleF i (projF i (Submodule.Quotient.mk v)) =
            (Submodule.mkQ (layerDen (LinearMap.piMap D) c))
              ⟨LinearMap.single K Q i (v.1 i),
                mapsTo_ker_inf_range_pow_hom (LinearMap.single K Q i) (singleInter i) (c - 1)
                  ⟨v.1 i, mapsTo_ker_inf_range_pow_hom (LinearMap.proj i) (projInter i) (c - 1)
                    ⟨v.1, v.2, rfl⟩, rfl⟩⟩ := fun i ↦ by
          dsimp only [singleF, projF]
          rw [bottomLayerHom_mkQ, bottomLayerHom_mkQ]
          rfl
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← map_sum, Submodule.mkQ_apply]
        congr 1
        apply Subtype.ext
        ext j
        simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact absurd (Finset.mem_univ j) h)

theorem commute_piMap {ι : Type*} {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i)) :
    Commute (LinearMap.piMap D) (LinearMap.piMap x) := by
  rw [Commute, SemiconjBy]
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simpa [Module.End.mul_apply] using LinearMap.congr_fun (hDx i).eq (v i)

theorem bottomLayerPiEquiv_map {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i)) (c : ℕ)
    (z : BottomLayer (LinearMap.piMap D) c) :
    bottomLayerPiEquiv D c
        (bottomLayerMap (LinearMap.piMap D) (LinearMap.piMap x) (commute_piMap hDx) c z) =
      LinearMap.piMap (fun i ↦ bottomLayerMap (D i) (x i) (hDx i) c)
        (bottomLayerPiEquiv D c z) := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    ext i
    rfl

/-- `blockCount` of `bottomLayerMap` is additive over finite direct sums (`piMap`). -/
theorem blockCount_bottomLayerMap_piMap {ι : Type*} [Fintype ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    {D x : ∀ i, Module.End K (Q i)} (hDx : ∀ i, Commute (D i) (x i)) (c d : ℕ) :
    blockCount (bottomLayerMap (LinearMap.piMap D) (LinearMap.piMap x)
      (commute_piMap hDx) c) d =
      ∑ i, blockCount (bottomLayerMap (D i) (x i) (hDx i) c) d := by
  classical
  rw [blockCount_conj' _ _ (bottomLayerPiEquiv D c) (bottomLayerPiEquiv_map hDx c) d,
    blockCount_piMap]

/-- **Benson Lemma 5.4.1** (reproved in `results/half-spin-oddp-tx-proof.md` §2, `2d094b2`):
at `D = u - 1`, `finrank K (BottomLayer (u - 1) c) = blockCount u c` for every `c ≥ 1`. -/
theorem finrank_bottomLayer_eq_blockCount [FiniteDimensional K M] (u : Module.End K M)
    {c : ℕ} (hc : 1 ≤ c) :
    finrank K (BottomLayer (u - 1) c) = blockCount u c := by
  have hle : LinearMap.ker (u - 1) ⊓ LinearMap.range ((u - 1) ^ c) ≤ layerNum (u - 1) c := by
    refine inf_le_inf_left _ ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨(u - 1) v, ?_⟩
    rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hc]
  have hden : finrank K (layerDen (u - 1) c) =
      finrank K (LinearMap.ker (u - 1) ⊓ LinearMap.range ((u - 1) ^ c) : Submodule K M) := by
    have hmap : Submodule.map (layerNum (u - 1) c).subtype (layerDen (u - 1) c) =
        LinearMap.ker (u - 1) ⊓ LinearMap.range ((u - 1) ^ c) := by
      ext x
      simp only [Submodule.mem_map, Submodule.coe_subtype, layerDen, Submodule.mem_comap]
      constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hle hx⟩, hx, rfl⟩
    rw [← hmap]
    exact (Submodule.equivMapOfInjective (layerNum (u - 1) c).subtype Subtype.val_injective
      (layerDen (u - 1) c)).finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank (layerDen (u - 1) c)
  have hnum : finrank K (layerNum (u - 1) c) = rankSeq u (c - 1) - rankSeq u c := by
    have h1 := rankSeq_sub_succ_eq_finrank_ker_inf_range u (c - 1)
    rw [Nat.sub_add_cancel hc] at h1
    exact h1.symm
  have hden' : finrank K (layerDen (u - 1) c) = rankSeq u c - rankSeq u (c + 1) := by
    rw [hden]
    exact (rankSeq_sub_succ_eq_finrank_ker_inf_range u c).symm
  have hconv := rankSeq_convex u hc
  change finrank K (BottomLayer (u - 1) c) + finrank K (layerDen (u - 1) c) =
    finrank K (layerNum (u - 1) c) at hquot
  rw [blockCount]
  omega

end BottomLayerFunctor

section LayerDictionary

variable {K : Type*} [Field K]

theorem mem_ker_shift_pow_iff (m s : ℕ) (v : Fin m → K) :
    v ∈ LinearMap.ker (shift K m ^ s) ↔ ∀ j : Fin m, s ≤ j.1 → v j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hv j hj
    have h1 := congr_fun hv ⟨j.1 - s, by omega⟩
    rw [shift_pow_apply] at h1
    have hlt : j.1 - s + s < m := by omega
    simp only [hlt, ↓reduceDIte, Pi.zero_apply] at h1
    have hfin : (⟨j.1 - s + s, hlt⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    rwa [hfin] at h1
  · intro hv
    funext i
    rw [shift_pow_apply]
    split_ifs with hlt
    · exact hv ⟨i.1 + s, hlt⟩ (by dsimp; omega)
    · rfl

theorem mem_range_shift_pow_iff (m k : ℕ) (v : Fin m → K) :
    v ∈ LinearMap.range (shift K m ^ k) ↔ ∀ j : Fin m, m - k ≤ j.1 → v j = 0 := by
  rw [range_shift_pow]
  constructor
  · rintro ⟨w, rfl⟩ j hj
    rw [extendByZero_apply]
    have hnot : ¬ j.1 < m - k := by omega
    simp [hnot]
  · intro hv
    refine ⟨fun i ↦ v ⟨i.1, by omega⟩, funext fun j ↦ ?_⟩
    rw [extendByZero_apply]
    split_ifs with hlt
    · rfl
    · exact (hv j (by omega)).symm

theorem mem_layerNum_shift_pow_iff (m s c : ℕ) (v : Fin m → K) :
    v ∈ layerNum (shift K m ^ s) c ↔
      ∀ j : Fin m, min s (m - (c - 1) * s) ≤ j.1 → v j = 0 := by
  dsimp [layerNum]
  rw [Submodule.mem_inf, mem_ker_shift_pow_iff, ← pow_mul, mul_comm s (c - 1),
    mem_range_shift_pow_iff]
  constructor
  · intro ⟨h1, h2⟩ j hj
    rcases le_or_gt s (m - (c - 1) * s) with hle | hgt
    · exact h1 j (by omega)
    · exact h2 j (by omega)
  · intro h
    exact ⟨fun j hj ↦ h j (by omega), fun j hj ↦ h j (by omega)⟩

theorem mem_layerDen_shift_pow_iff (m s c : ℕ) (v : layerNum (shift K m ^ s) c) :
    v ∈ layerDen (shift K m ^ s) c ↔
      ∀ j : Fin m, min s (m - c * s) ≤ j.1 → v.1 j = 0 := by
  change v.1 ∈ LinearMap.ker (shift K m ^ s) ⊓ LinearMap.range ((shift K m ^ s) ^ c) ↔ _
  rw [Submodule.mem_inf, mem_ker_shift_pow_iff, ← pow_mul, mul_comm s c,
    mem_range_shift_pow_iff]
  constructor
  · intro ⟨h1, h2⟩ j hj
    rcases le_or_gt s (m - c * s) with hle | hgt
    · exact h1 j (by omega)
    · exact h2 j (by omega)
  · intro h
    exact ⟨fun j hj ↦ h j (by omega), fun j hj ↦ h j (by omega)⟩

/-- **Exact Layer Dictionary on `J_m`** (`results/half-spin-oddp-n1-contra-r2.md` Cor. 2.2,
`632c10a`; `results/half-spin-oddp-quiet-referee.md` Step S4, `4134ee2`;
`results/half-spin-oddp-tx-proof.md` §2, `2d094b2`):
for `D = shift K m ^ s` on `J_m`, the `c`-th bottom layer `F_c(J_m)` is `J_m`-equivariantly
isomorphic to `J_{L(c) - L(c + 1)}` where `L(c) = min s (m - (c - 1) * s)`. -/
noncomputable def bottomLayerJordanBlockEquiv (m s c : ℕ) :
    BottomLayer (shift K m ^ s) c ≃ₗ[K]
      (Fin (min s (m - (c - 1) * s) - min s (m - c * s)) → K) := by
  let d₁ := min s (m - c * s)
  let d₂ := min s (m - (c - 1) * s)
  have hd12 : d₁ ≤ d₂ := by
    have : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1)
    dsimp [d₁, d₂]; omega
  have hd2m : d₂ ≤ m := by dsimp [d₂]; omega
  let proj : layerNum (shift K m ^ s) c →ₗ[K] (Fin (d₂ - d₁) → K) :=
    { toFun := fun v i ↦ v.1 ⟨d₁ + i.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker proj = layerDen (shift K m ^ s) c := by
    ext v
    rw [LinearMap.mem_ker, mem_layerDen_shift_pow_iff]
    constructor
    · intro hv j hj
      by_cases hlt : j.1 < d₂
      · have h1 := congr_fun hv ⟨j.1 - d₁, by omega⟩
        have hfin : (⟨d₁ + (j.1 - d₁), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        simpa only [proj, LinearMap.coe_mk, AddHom.coe_mk, hfin, Pi.zero_apply] using h1
      · exact (mem_layerNum_shift_pow_iff m s c v.1).mp v.2 j (by omega)
    · intro hv
      funext i
      exact hv ⟨d₁ + i.1, by omega⟩ (by dsimp; omega)
  have hsurj : Function.Surjective proj := by
    intro w
    let v : Fin m → K := fun j ↦
      if h : d₁ ≤ j.1 ∧ j.1 < d₂ then w ⟨j.1 - d₁, by omega⟩ else 0
    have hvmem : v ∈ layerNum (shift K m ^ s) c := by
      rw [mem_layerNum_shift_pow_iff]
      intro j hj
      have hnot : ¬ (d₁ ≤ j.1 ∧ j.1 < d₂) := by dsimp [d₂] at *; omega
      simp [v, hnot]
    refine ⟨⟨v, hvmem⟩, funext fun i ↦ ?_⟩
    have hcond : d₁ ≤ d₁ + i.1 ∧ d₁ + i.1 < d₂ := by omega
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, v, hcond, and_self, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp; omega)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective proj hsurj)

theorem bottomLayerJordanBlockEquiv_map (m s c : ℕ)
    (hcomm : Commute (shift K m ^ s) (jordanBlock K m))
    (z : BottomLayer (shift K m ^ s) c) :
    bottomLayerJordanBlockEquiv m s c
        (bottomLayerMap (shift K m ^ s) (jordanBlock K m) hcomm c z) =
      jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s))
        (bottomLayerJordanBlockEquiv m s c z) := by
  let d₁ := min s (m - c * s)
  let d₂ := min s (m - (c - 1) * s)
  have hd12 : d₁ ≤ d₂ := by
    have : (c - 1) * s ≤ c * s := Nat.mul_le_mul_right s (Nat.sub_le c 1)
    dsimp [d₁, d₂]; omega
  have hd2m : d₂ ≤ m := by dsimp [d₂]; omega
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    funext i
    change jordanBlock K m v.1 ⟨d₁ + i.1, by omega⟩ =
      jordanBlock K (d₂ - d₁) (fun j ↦ v.1 ⟨d₁ + j.1, by omega⟩) i
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
      LinearMap.pi_apply]
    congr 1
    by_cases hi : i.1 + 1 < d₂ - d₁
    · have hlt : d₁ + i.1 + 1 < m := by omega
      simp only [hi, hlt, ↓reduceDIte, LinearMap.proj_apply]
      congr 1
    · simp only [hi, ↓reduceDIte]
      split_ifs with hlt
      · exact (mem_layerNum_shift_pow_iff m s c v.1).mp v.2 ⟨d₁ + i.1 + 1, hlt⟩
          (by dsimp [d₂]; omega)
      · rfl

/-- Exact `blockCount` of `F_c(J_m)` for `D = shift K m ^ s`. -/
theorem blockCount_bottomLayerMap_jordanBlock_shift (m s c d : ℕ)
    (hcomm : Commute (shift K m ^ s) (jordanBlock K m)) :
    blockCount (bottomLayerMap (shift K m ^ s) (jordanBlock K m) hcomm c) d =
      blockCount (jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s))) d :=
  blockCount_conj' _ _ (bottomLayerJordanBlockEquiv m s c)
    (bottomLayerJordanBlockEquiv_map m s c hcomm) d

/-- Exact `blockCount` of `F_c(J_m)` for `D = J_m^(p^i) - 1` in characteristic `p`
(`results/half-spin-oddp-n1-contra-r2.md` Cor. 2.2, `632c10a`). -/
theorem blockCount_bottomLayerMap_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (i m c d : ℕ)
    (hcomm : Commute ((jordanBlock K m) ^ (p ^ i) - 1) (jordanBlock K m)) :
    blockCount (bottomLayerMap ((jordanBlock K m) ^ (p ^ i) - 1) (jordanBlock K m) hcomm c) d =
      blockCount (jordanBlock K (min (p ^ i) (m - (c - 1) * p ^ i) -
        min (p ^ i) (m - c * p ^ i))) d := by
  have hD : (jordanBlock K m) ^ (p ^ i) - 1 = shift K m ^ (p ^ i) := by
    have h := sub_one_pow_prime_pow p (jordanBlock K m) i
    rw [jordanBlock_sub_one] at h
    exact h.symm
  have hcomm' : Commute (shift K m ^ (p ^ i)) (jordanBlock K m) := by rwa [← hD]
  have heq : blockCount
      (bottomLayerMap ((jordanBlock K m) ^ (p ^ i) - 1) (jordanBlock K m) hcomm c) d =
      blockCount (bottomLayerMap (shift K m ^ (p ^ i)) (jordanBlock K m) hcomm' c) d := by
    refine blockCount_conj' _ _ (bottomLayerEquiv _ _ (LinearEquiv.refl K _)
      (fun v ↦ by simp [hD]) c) (bottomLayerEquiv_map hcomm hcomm' (LinearEquiv.refl K _)
        (fun v ↦ by simp [hD]) (fun _ ↦ rfl) c) d
  rw [heq, blockCount_bottomLayerMap_jordanBlock_shift]

end LayerDictionary

section LayerReadOff

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

/-- Helper: `u ^ k - 1` commutes with `u`. -/
theorem commute_pow_sub_one (u : Module.End K M) (k : ℕ) :
    Commute (u ^ k - 1) u := by
  have h1 : Commute (u ^ k) u := Commute.pow_left rfl k
  exact h1.sub_left (Commute.one_left u)

/-- Helper: if `(f - 1) ^ B = 0` then `blockCount f m = 0` for all `m > B`. -/
theorem blockCount_eq_zero_of_sub_one_pow_eq_zero [FiniteDimensional K M]
    {f : Module.End K M} {B m : ℕ} (hf : (f - 1) ^ B = 0) (hm : B < m) :
    blockCount f m = 0 := by
  have hr : ∀ k, B ≤ k → rankSeq f k = 0 := fun k hk ↦ by
    rw [rankSeq, show k = B + (k - B) by omega, pow_add, hf, zero_mul,
      LinearMap.range_zero, finrank_bot]
  rw [blockCount, hr (m - 1) (by omega), hr m (by omega), hr (m + 1) (by omega)]

/-- Sum formula for `blockCount (bottomLayerMap (u^(p^i) - 1) u _ c) β` over all Jordan blocks
of a unipotent operator `u`. -/
theorem blockCount_bottomLayerMap_eq_sum (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] {u : Module.End K M} (hu : IsUnipotent u) (i c β : ℕ)
    {B : ℕ} (hB : finrank K M ≤ B) :
    blockCount (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c) β =
      ∑ m ∈ Finset.Icc 1 B, blockCount u m *
        blockCount (jordanBlock K (min (p ^ i) (m - (c - 1) * p ^ i) -
          min (p ^ i) (m - c * p ^ i))) β := by
  classical
  obtain ⟨k, d, e, hpos, he, _⟩ := exists_piMap_jordanBlock hu
  let s := p ^ i
  have hpow : ∀ x, e ((u ^ s) x) = (LinearMap.piMap fun j ↦ jordanBlock K (d j) ^ s) (e x) := by
    have h1 : ∀ n x, e ((u ^ n) x) = (LinearMap.piMap fun j ↦ jordanBlock K (d j) ^ n) (e x) := by
      intro n
      induction n with
      | zero => intro x; ext j; simp
      | succ n ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, he, ih]
        ext j
        simp [pow_succ', Module.End.mul_apply]
    exact h1 s
  have hD : ∀ x, e ((u ^ s - 1) x) =
      (LinearMap.piMap fun j ↦ jordanBlock K (d j) ^ s - 1) (e x) := fun x ↦ by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hpow x]
    ext j
    simp
  have hbc : ∀ m, blockCount u m = (Finset.univ.filter fun j : Fin k ↦ d j = m).card := fun m ↦ by
    rw [blockCount_conj' u _ e he m, blockCount_piMap, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockCount_jordanBlock K (hpos j) m]
    by_cases h : d j = m
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [blockCount_bottomLayerMap_conj (commute_pow_sub_one u s)
      (commute_piMap fun j ↦ commute_pow_sub_one (jordanBlock K (d j)) s)
      e hD he c β,
    blockCount_bottomLayerMap_piMap (fun j ↦ commute_pow_sub_one (jordanBlock K (d j)) s) c β]
  have hjordan : ∀ j : Fin k,
      blockCount (bottomLayerMap (jordanBlock K (d j) ^ s - 1) (jordanBlock K (d j))
        (commute_pow_sub_one (jordanBlock K (d j)) s) c) β =
      blockCount (jordanBlock K (min s (d j - (c - 1) * s) - min s (d j - c * s))) β := fun j ↦
    blockCount_bottomLayerMap_jordanBlock p i (d j) c β
      (commute_pow_sub_one (jordanBlock K (d j)) (p ^ i))
  rw [Finset.sum_congr rfl fun j _ ↦ hjordan j]
  have hdim_le : ∀ j : Fin k, d j ∈ Finset.Icc 1 B := fun j ↦ by
    rw [Finset.mem_Icc]
    refine ⟨hpos j, ?_⟩
    have hsum : ∑ l : Fin k, d l = finrank K M := by
      rw [e.finrank_eq, Module.finrank_pi_fintype]
      simp
    have hle : d j ≤ ∑ l : Fin k, d l :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := d) (fun j _ ↦ hdim_le j)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hbc m]
  have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ d j = m),
      blockCount (jordanBlock K (min s (d j - (c - 1) * s) - min s (d j - c * s))) β =
      blockCount (jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s))) β := fun j hj ↦ by
    rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- Arithmetic helper characterizing when `min s (m - (c - 1) * s) - min s (m - c * s) = β`
for `1 ≤ β < s`. -/
private lemma layerLen_eq_iff {m s c β : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c) (hβ1 : 1 ≤ β) (hβs : β < s) :
    min s (m - (c - 1) * s) - min s (m - c * s) = β ↔
      m = s * (c - 1) + β ∨ m = s * (c + 1) - β := by
  have hcs : (c - 1) * s + s = c * s := by
    calc (c - 1) * s + s = (c - 1 + 1) * s := by ring
      _ = c * s := by rw [Nat.sub_add_cancel hc]
  have hc1s : c * s + s = (c + 1) * s := by ring
  constructor
  · intro h
    by_cases h1 : m ≤ (c - 1) * s
    · have : m - (c - 1) * s = 0 := by omega
      have : m - c * s = 0 := by omega
      omega
    · by_cases h2 : m < c * s
      · have : m - (c - 1) * s < s := by omega
        have : m - c * s = 0 := by omega
        left
        have : m - (c - 1) * s = β := by omega
        calc m = (c - 1) * s + β := by omega
          _ = s * (c - 1) + β := by ring
      · by_cases h3 : m < (c + 1) * s
        · have : s ≤ m - (c - 1) * s := by omega
          have : m - c * s < s := by omega
          right
          have : s - (m - c * s) = β := by omega
          have : m = (c + 1) * s - β := by omega
          rw [this, mul_comm (c + 1) s]
        · have : s ≤ m - (c - 1) * s := by omega
          have : s ≤ m - c * s := by omega
          omega
  · rintro (rfl | rfl)
    · have h1 : s * (c - 1) + β - (c - 1) * s = β := by
        rw [mul_comm s (c - 1)]; omega
      have h2 : s * (c - 1) + β - c * s = 0 := by
        rw [← hcs, mul_comm s (c - 1)]; omega
      rw [h1, h2]; omega
    · have h1 : s * (c + 1) - β - (c - 1) * s ≥ s := by
        rw [mul_comm s (c + 1), ← hc1s, ← hcs]; omega
      have h2 : s * (c + 1) - β - c * s = s - β := by
        rw [mul_comm s (c + 1), ← hc1s]; omega
      rw [h2]; omega

/-- **Triangular Read-Off Formula** (`results/half-spin-oddp-tx-proof.md` §2, `2d094b2`,
independently refereed in `results/half-spin-oddp-tx-referee.md` §3, `87c68b4`):
for `s = p^i`, `(u - 1)^(p * s) = 0`, `1 ≤ c ≤ p`, and `1 ≤ β < s`:
`blockCount (F_c u) β = blockCount u (s * (c - 1) + β) +
  (if c < p then blockCount u (s * (c + 1) - β) else 0)`. -/
theorem blockCount_bottomLayerMap_lt (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {i : ℕ} {u : Module.End K M} (hu : (u - 1) ^ (p * p ^ i) = 0)
    {c β : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p) (hβ1 : 1 ≤ β) (hβs : β < p ^ i) :
    blockCount (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c) β =
      blockCount u (p ^ i * (c - 1) + β) +
        if c < p then blockCount u (p ^ i * (c + 1) - β) else 0 := by
  classical
  have hp : p.Prime := Fact.out
  let s := p ^ i
  have hs : 1 ≤ s := pow_pos hp.pos i
  have hsp_comm : s * p = p * s := mul_comm s p
  have hu_unip : IsUnipotent u := ⟨p * s, hu⟩
  let B := max (finrank K M) (p * s + s)
  rw [blockCount_bottomLayerMap_eq_sum p hu_unip i c β (B := B) (le_max_left _ _)]
  let m₁ := s * (c - 1) + β
  let m₂ := s * (c + 1) - β
  have hm1_ne_m2 : m₁ ≠ m₂ := by
    have hcs : s * (c - 1) + s = s * c := by
      calc s * (c - 1) + s = s * (c - 1 + 1) := by ring
        _ = s * c := by rw [Nat.sub_add_cancel hc1]
    have hc1s : s * c + s = s * (c + 1) := by ring
    dsimp [m₁, m₂]; omega
  have hm1_mem : m₁ ∈ Finset.Icc 1 B := by
    rw [Finset.mem_Icc]
    have hle : s * (c - 1) + β ≤ p * s + s := by
      have : s * (c - 1) ≤ s * p := Nat.mul_le_mul_left s (by omega)
      omega
    exact ⟨by dsimp [m₁]; omega, le_trans hle (le_max_right _ _)⟩
  have hm2_mem : m₂ ∈ Finset.Icc 1 B := by
    rw [Finset.mem_Icc]
    have hle : s * (c + 1) - β ≤ p * s + s := by
      have h1 : s * (c + 1) ≤ s * (p + 1) := Nat.mul_le_mul_left s (by omega)
      have h2 : s * (p + 1) = p * s + s := by ring
      omega
    have hge : 1 ≤ s * (c + 1) - β := by
      have : 2 * s ≤ s * (c + 1) := by nlinarith
      omega
    exact ⟨hge, le_trans hle (le_max_right _ _)⟩
  have hsub : ({m₁, m₂} : Finset ℕ) ⊆ Finset.Icc 1 B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hm1_mem
    · exact hm2_mem
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hm1_ne_m2]
    have hL1 : min s (m₁ - (c - 1) * s) - min s (m₁ - c * s) = β :=
      (layerLen_eq_iff hs hc1 hβ1 hβs).mpr (Or.inl rfl)
    have hL2 : min s (m₂ - (c - 1) * s) - min s (m₂ - c * s) = β :=
      (layerLen_eq_iff hs hc1 hβ1 hβs).mpr (Or.inr rfl)
    rw [hL1, hL2, blockCount_jordanBlock K (by omega : 0 < β) β]
    simp only [↓reduceIte, mul_one]
    split_ifs with hlt
    · rfl
    · have hcp_eq : c = p := by omega
      have hgt : p * s < m₂ := by
        dsimp [m₂]; rw [hcp_eq]
        have : s * (p + 1) = p * s + s := by ring
        omega
      rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hu hgt]
  · intro m _ hm_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
    set L := min s (m - (c - 1) * s) - min s (m - c * s)
    by_cases hL0 : L = 0
    · rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) β, mul_zero]
    · have hLne : L ≠ β := fun h ↦ by
        rcases (layerLen_eq_iff hs hc1 hβ1 hβs).mp h with h1 | h2
        · exact hm_not.1 h1
        · exact hm_not.2 h2
      rw [blockCount_jordanBlock K (by omega : 0 < L) β,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hLne), mul_zero]

/-- **Triangular Uniqueness mod `I_p`** (`results/half-spin-oddp-tx-proof.md` §2, `2d094b2`,
independently refereed in `results/half-spin-oddp-tx-referee.md` §3, `87c68b4`):
for `s = p^i` (`i ≥ 1`) and operators `u, v` with `(u - 1)^(p * s) = 0` and `(v - 1)^(p * s) = 0`,
if `F_c(u) ≡ F_c(v) (mod I_p)` for all `1 ≤ c ≤ p`, then `u ≡ v (mod I_p)`. -/
theorem sameModIp_of_bottomLayer_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N] {i : ℕ} (hi : 1 ≤ i)
    {u : Module.End K M} {v : Module.End K N}
    (hu : (u - 1) ^ (p * p ^ i) = 0) (hv : (v - 1) ^ (p * p ^ i) = 0)
    (hlayers : ∀ c, 1 ≤ c → c ≤ p →
      SameModIp p
        (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c)
        (bottomLayerMap (v ^ (p ^ i) - 1) v (commute_pow_sub_one v (p ^ i)) c)) :
    SameModIp p u v := by
  have hp : p.Prime := Fact.out
  let s := p ^ i
  have hs_dvd : p ∣ s := dvd_pow_self p (by omega)
  have hs_pos : 1 ≤ s := pow_pos hp.pos i
  -- Solve downward on `t = p - c` (so `c = p - t` runs from `p` down to `1`)
  have hdown : ∀ t, t < p → ∀ β, 1 ≤ β → β < s → ¬ p ∣ β →
      blockCount u (s * (p - 1 - t) + β) = blockCount v (s * (p - 1 - t) + β) := by
    intro t
    induction t with
    | zero =>
      intro _ β hβ1 hβs hβndvd
      have hu' := blockCount_bottomLayerMap_lt p hu (c := p) (β := β) hp.one_le le_rfl hβ1 hβs
      have hv' := blockCount_bottomLayerMap_lt p hv (c := p) (β := β) hp.one_le le_rfl hβ1 hβs
      have hlayer := hlayers p hp.one_le le_rfl β hβndvd
      simp only [lt_self_iff_false, ↓reduceIte, add_zero] at hu' hv'
      simpa only [Nat.sub_zero] using hu'.symm.trans (hlayer.trans hv')
    | succ t ih =>
      intro ht β hβ1 hβs hβndvd
      let c := p - 1 - t
      have hc1 : 1 ≤ c := by dsimp [c]; omega
      have hcp : c < p := by dsimp [c]; omega
      have hu' := blockCount_bottomLayerMap_lt p hu (c := c) (β := β) hc1 hcp.le hβ1 hβs
      have hv' := blockCount_bottomLayerMap_lt p hv (c := c) (β := β) hc1 hcp.le hβ1 hβs
      have hlayer := hlayers c hc1 hcp.le β hβndvd
      simp only [hcp, ↓reduceIte] at hu' hv'
      have hhi : blockCount u (s * (c + 1) - β) = blockCount v (s * (c + 1) - β) := by
        have hβ'1 : 1 ≤ s - β := by omega
        have hβ's : s - β < s := by omega
        have hβ'ndvd : ¬ p ∣ (s - β) := by
          intro hdvd
          have : p ∣ s - (s - β) := Nat.dvd_sub hs_dvd hdvd
          rw [Nat.sub_sub_self hβs.le] at this
          exact hβndvd this
        have hih := ih (by omega) (s - β) hβ'1 hβ's hβ'ndvd
        have hidx : s * (c + 1) - β = s * (p - 1 - t) + (s - β) := by
          have : s * (c + 1) = s * c + s := by ring
          dsimp [c] at this ⊢
          omega
        rwa [hidx]
      have hc_sub : c - 1 = p - 1 - (t + 1) := by dsimp [c]; omega
      rw [hc_sub] at hu' hv'
      have heq := hu'.symm.trans (hlayer.trans hv')
      change blockCount u (s * (p - 1 - (t + 1)) + β) + blockCount u (s * (c + 1) - β) =
        blockCount v (s * (p - 1 - (t + 1)) + β) + blockCount v (s * (c + 1) - β) at heq
      rw [hhi] at heq
      exact Nat.add_right_cancel heq
  intro m hm_ndvd
  by_cases hm_gt : p * s < m
  · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hu hm_gt,
      blockCount_eq_zero_of_sub_one_pow_eq_zero hv hm_gt]
  · have hm_lt : m < p * s := by
      rcases lt_or_eq_of_le (not_lt.mp hm_gt) with hlt | rfl
      · exact hlt
      · exact absurd (dvd_mul_right p s) hm_ndvd
    have hp2 : 2 ≤ p := hp.two_le
    let a := m / s
    let β := m % s
    have ha_lt : a < p := by
      dsimp [a]
      rw [Nat.div_lt_iff_lt_mul hs_pos]
      exact hm_lt
    have hβ_lt : β < s := Nat.mod_lt m hs_pos
    have hm_eq : m = s * a + β := (Nat.div_add_mod m s).symm
    have hβ_ndvd : ¬ p ∣ β := by
      intro hdvd
      apply hm_ndvd
      rw [hm_eq]
      exact dvd_add (dvd_mul_of_dvd_left hs_dvd a) hdvd
    have hβ1 : 1 ≤ β := by
      by_contra h0
      have : β = 0 := by omega
      exact hβ_ndvd (this ▸ dvd_zero p)
    have hpa_lt : p - 1 - a < p :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp.pos Nat.one_pos)
    have hres := hdown (p - 1 - a) hpa_lt β hβ1 hβ_lt hβ_ndvd
    have ha_eq : p - 1 - (p - 1 - a) = a := Nat.sub_sub_self (Nat.le_sub_one_of_lt ha_lt)
    rw [ha_eq, ← hm_eq] at hres
    exact hres

/-- **Non-determination from layers `F_1, …, F_{p - 1}` alone**
(`results/half-spin-oddp-kgen-phi-factcheck-extend.md` §1 row 14 & §3.3, `25a6757`):
over any field `K` of characteristic `3`, the `C_9`-modules `J_4` and `J_8 ⊕ J_2` have
identical non-free layers `F_1 ≅ J_2` and `F_2 ≅ J_1` (matching on every layer `1 ≤ c < 3`),
yet differ on the free layer `F_3` (`0` vs `J_2`) and are not congruent modulo `I_3`
(`¬ SameModIp 3 J_4 (J_8 ⊕ J_2)`). Thus `F_1, …, F_{p - 1}` determine parity
(`layer_parity_criterion`) but do NOT determine a module modulo `I_p` without `F_p`. -/
theorem barrier_layers_lt_p_not_determining {K : Type*} [Field K] [CharP K 3] :
    let u₁ : Module.End K (Fin 4 → K) := jordanBlock K 4
    let u₂ : Module.End K ((Fin 8 → K) × (Fin 2 → K)) :=
      LinearMap.prodMap (jordanBlock K 8) (jordanBlock K 2)
    (∀ c, 1 ≤ c → c < 3 → ∀ d,
      blockCount (bottomLayerMap (u₁ ^ 3 - 1) u₁ (commute_pow_sub_one u₁ 3) c) d =
        blockCount (bottomLayerMap (u₂ ^ 3 - 1) u₂ (commute_pow_sub_one u₂ 3) c) d) ∧
      (∀ d, blockCount (bottomLayerMap (u₁ ^ 3 - 1) u₁ (commute_pow_sub_one u₁ 3) 3) d = 0) ∧
      blockCount (bottomLayerMap (u₂ ^ 3 - 1) u₂ (commute_pow_sub_one u₂ 3) 3) 2 = 1 ∧
      ¬ SameModIp 3 u₁ u₂ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  set u₁ : Module.End K (Fin 4 → K) := jordanBlock K 4
  set u₂ : Module.End K ((Fin 8 → K) × (Fin 2 → K)) :=
    LinearMap.prodMap (jordanBlock K 8) (jordanBlock K 2)
  have hu₂_unip : IsUnipotent u₂ := by
    refine ⟨8, ?_⟩
    have hsub : u₂ - 1 = LinearMap.prodMap (shift K 8) (shift K 2) := by
      ext ⟨x, y⟩ <;> simp [u₂, jordanBlock]
    have hpow : ∀ n, (LinearMap.prodMap (shift K 8) (shift K 2)) ^ n =
        LinearMap.prodMap (shift K 8 ^ n) (shift K 2 ^ n) := by
      intro n; induction n with
      | zero => exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl
      | succ n ih =>
        rw [pow_succ, ih, pow_succ, pow_succ]
        exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl
    rw [hsub, hpow 8, shift_pow_self, show (8 : ℕ) = 2 + 6 by decide, pow_add, shift_pow_self,
      zero_mul]
    exact LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have hdim2 : finrank K ((Fin 8 → K) × (Fin 2 → K)) ≤ 10 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hbc2 : ∀ m, blockCount u₂ m =
      (if m = 8 then 1 else 0) + (if m = 2 then 1 else 0) := fun m ↦ by
    simp only [u₂, blockCount_prodMap, blockCount_jordanBlock K (by decide : 0 < 8),
      blockCount_jordanBlock K (by decide : 0 < 2)]
  have hlayer2 : ∀ c d,
      blockCount (bottomLayerMap (u₂ ^ 3 - 1) u₂ (commute_pow_sub_one u₂ 3) c) d =
        blockCount (jordanBlock K (min 3 (8 - (c - 1) * 3) - min 3 (8 - c * 3))) d +
        blockCount (jordanBlock K (min 3 (2 - (c - 1) * 3) - min 3 (2 - c * 3))) d := by
    intro c d
    have hsum : blockCount (bottomLayerMap (u₂ ^ 3 - 1) u₂ (commute_pow_sub_one u₂ 3) c) d =
        ∑ m ∈ Finset.Icc 1 10, blockCount u₂ m *
          blockCount (jordanBlock K (min 3 (m - (c - 1) * 3) - min 3 (m - c * 3))) d := by
      simpa [pow_one] using blockCount_bottomLayerMap_eq_sum (K := K) 3 hu₂_unip 1 c d hdim2
    rw [hsum, show Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
    rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ _),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ _),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ _),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ _),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ _),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ _),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ _),
      Finset.sum_insert (by decide : (8 : ℕ) ∉ _),
      Finset.sum_insert (by decide : (9 : ℕ) ∉ _),
      Finset.sum_singleton]
    simp only [hbc2, Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero, zero_mul, one_mul]
    omega
  have hlayer1 : ∀ c d,
      blockCount (bottomLayerMap (u₁ ^ 3 - 1) u₁ (commute_pow_sub_one u₁ 3) c) d =
        blockCount (jordanBlock K (min 3 (4 - (c - 1) * 3) - min 3 (4 - c * 3))) d := by
    intro c d
    simpa [pow_one] using blockCount_bottomLayerMap_jordanBlock (K := K) 3 1 4 c d
      (by simp [pow_one])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc1 hc3 d
    rw [hlayer1 c d, hlayer2 c d]
    interval_cases c
    · rw [show min 3 (4 - (1 - 1) * 3) - min 3 (4 - 1 * 3) = 2 by decide,
          show min 3 (8 - (1 - 1) * 3) - min 3 (8 - 1 * 3) = 0 by decide,
          show min 3 (2 - (1 - 1) * 3) - min 3 (2 - 1 * 3) = 2 by decide,
          blockCount_of_subsingleton (jordanBlock K 0) d, zero_add]
    · rw [show min 3 (4 - (2 - 1) * 3) - min 3 (4 - 2 * 3) = 1 by decide,
          show min 3 (8 - (2 - 1) * 3) - min 3 (8 - 2 * 3) = 1 by decide,
          show min 3 (2 - (2 - 1) * 3) - min 3 (2 - 2 * 3) = 0 by decide,
          blockCount_of_subsingleton (jordanBlock K 0) d, add_zero]
  · intro d
    rw [hlayer1 3 d, show min 3 (4 - (3 - 1) * 3) - min 3 (4 - 3 * 3) = 0 by decide]
    exact blockCount_of_subsingleton (jordanBlock K 0) d
  · rw [hlayer2 3 2,
      show min 3 (8 - (3 - 1) * 3) - min 3 (8 - 3 * 3) = 2 by decide,
      show min 3 (2 - (3 - 1) * 3) - min 3 (2 - 3 * 3) = 0 by decide,
      blockCount_jordanBlock K (by decide : 0 < 2) 2,
      blockCount_of_subsingleton (jordanBlock K 0) 2]
    decide
  · intro hsame
    have h4 := hsame 4 (by decide)
    rw [hbc2 4] at h4
    simp only [u₁, blockCount_jordanBlock K (by decide : 0 < 4)] at h4
    norm_num at h4

/-- **Theorem 2.3 (Layer Parity Criterion)** (`results/half-spin-oddp-n1-contra-r2.md` §2,
`632c10a`, verified in `results/half-spin-oddp-n1-factcheck-contra-r2.md` row 3, `632c10a`;
see also `results/half-spin-oddp-n1-extend-r2.md` Prop. 3.1, `632c10a`):
for an odd prime `p`, `s = p^i` (`i ≥ 1`), and unipotent `u` with `(u - 1)^(p * s) = 0`,
`HasParity p u ε` holds if and only if for every non-free layer `1 ≤ c ≤ p - 1`,
`HasParity p (F_c u) (ε + c + 1)` holds. (The free layer `F_p` is never needed.) -/
theorem layer_parity_criterion (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2)
    [FiniteDimensional K M] {i : ℕ} (hi : 1 ≤ i) {u : Module.End K M}
    (hu : (u - 1) ^ (p * p ^ i) = 0) (ε : ZMod 2) :
    HasParity p u ε ↔
      ∀ c, 1 ≤ c → c ≤ p - 1 →
        HasParity p
          (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c)
          (ε + (c : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
  let s := p ^ i
  have hs_odd : Odd s := hp_odd'.pow
  have hs_zmod : (s : ZMod 2) = 1 := by
    rcases hs_odd with ⟨k, hk⟩
    rw [hk]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hs_dvd : p ∣ s := dvd_pow_self p (by omega)
  have hs_pos : 1 ≤ s := pow_pos hp.pos i
  have htwo : ∀ x : ZMod 2, x + x = 0 := by decide
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hzero_layer_gt : ∀ c β, 1 ≤ c → c ≤ p - 1 → s < β →
      blockCount (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) c) β = 0 := by
    intro c β _ _ hβgt
    rw [blockCount_bottomLayerMap_eq_sum p ⟨p * s, hu⟩ i c β le_rfl]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    set L := min s (m - (c - 1) * s) - min s (m - c * s)
    have hLle : L ≤ s := by dsimp [L]; omega
    by_cases hL0 : L = 0
    · rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) β, mul_zero]
    · rw [blockCount_jordanBlock K (by omega : 0 < L) β,
        ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  constructor
  · intro hpar c hc1 hcp β hβndvd hβpos
    have hβ1 : 1 ≤ β := by
      by_contra h0; have : β = 0 := by omega
      exact hβndvd (this ▸ dvd_zero p)
    have hβs : β < s := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact hβndvd hs_dvd
      · exact hβpos (hzero_layer_gt c β hc1 hcp hgt)
    have hlt_c : c < p := by omega
    rw [blockCount_bottomLayerMap_lt p hu hc1 (by omega) hβ1 hβs,
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt_c h)] at hβpos
    change blockCount u (s * (c - 1) + β) + blockCount u (s * (c + 1) - β) ≠ 0 at hβpos
    rcases (by omega : 0 < blockCount u (s * (c - 1) + β) ∨
        0 < blockCount u (s * (c + 1) - β)) with h1 | h2'
    · have hndvd1 : ¬ p ∣ (s * (c - 1) + β) := fun h ↦
        hβndvd ((Nat.dvd_add_right (dvd_mul_of_dvd_left hs_dvd (c - 1))).mp h)
      have hm := hpar (s * (c - 1) + β) hndvd1 h1.ne'
      have hcast : ((s * (c - 1) + β : ℕ) : ZMod 2) = (c : ZMod 2) + 1 + (β : ZMod 2) := by
        rw [Nat.cast_add, Nat.cast_mul, hs_zmod, one_mul, Nat.cast_sub hc1, Nat.cast_one,
          sub_eq_add_neg, hneg]
      rw [hcast] at hm
      calc (β : ZMod 2) = ((c : ZMod 2) + 1) + ((c : ZMod 2) + 1 + (β : ZMod 2)) := by
            rw [← add_assoc, htwo, zero_add]
        _ = ((c : ZMod 2) + 1) + ε := by rw [hm]
        _ = ε + (c : ZMod 2) + 1 := by ring
    · have hle_sub : β ≤ s * (c + 1) := by nlinarith
      have hndvd2 : ¬ p ∣ (s * (c + 1) - β) := fun h ↦ by
        have hdvd_sum : p ∣ s * (c + 1) := dvd_mul_of_dvd_left hs_dvd (c + 1)
        have : p ∣ s * (c + 1) - (s * (c + 1) - β) := Nat.dvd_sub hdvd_sum h
        rw [Nat.sub_sub_self hle_sub] at this
        exact hβndvd this
      have hm := hpar (s * (c + 1) - β) hndvd2 h2'.ne'
      have hcast : ((s * (c + 1) - β : ℕ) : ZMod 2) = (c : ZMod 2) + 1 + (β : ZMod 2) := by
        rw [Nat.cast_sub hle_sub, Nat.cast_mul, hs_zmod, one_mul, Nat.cast_add, Nat.cast_one,
          sub_eq_add_neg, hneg]
      rw [hcast] at hm
      calc (β : ZMod 2) = ((c : ZMod 2) + 1) + ((c : ZMod 2) + 1 + (β : ZMod 2)) := by
            rw [← add_assoc, htwo, zero_add]
        _ = ((c : ZMod 2) + 1) + ε := by rw [hm]
        _ = ε + (c : ZMod 2) + 1 := by ring
  · intro hlayers m hm_ndvd hm_pos
    have hp2 : 2 ≤ p := hp.two_le
    have hm_lt : m < p * s := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact hm_ndvd (dvd_mul_right p s)
      · exact hm_pos (blockCount_eq_zero_of_sub_one_pow_eq_zero hu hgt)
    let a := m / s
    let b := m % s
    have ha_lt : a < p := by
      dsimp [a]; rw [Nat.div_lt_iff_lt_mul hs_pos]; exact hm_lt
    have hb_lt : b < s := Nat.mod_lt m hs_pos
    have hm_eq : m = s * a + b := (Nat.div_add_mod m s).symm
    have hb_ndvd : ¬ p ∣ b := fun h ↦ hm_ndvd (hm_eq ▸ dvd_add (dvd_mul_of_dvd_left hs_dvd a) h)
    have hb1 : 1 ≤ b := by
      by_contra h0; have : b = 0 := by omega
      exact hb_ndvd (this ▸ dvd_zero p)
    by_cases ha_le : a ≤ p - 2
    · have ha1_le : a + 1 ≤ p := by omega
      have ha1_le' : a + 1 ≤ p - 1 := by omega
      have hpos_layer : 0 < blockCount
          (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) (a + 1)) b := by
        rw [blockCount_bottomLayerMap_lt p hu (Nat.succ_pos a) ha1_le hb1 hb_lt]
        have : a + 1 - 1 = a := Nat.add_sub_cancel a 1
        rw [this]
        change 0 < blockCount u (s * a + b) + _
        rw [← hm_eq]
        omega
      have hb_par := hlayers (a + 1) (Nat.succ_pos a) ha1_le' b hb_ndvd hpos_layer.ne'
      rw [hm_eq, Nat.cast_add, Nat.cast_mul, hs_zmod, one_mul, hb_par, Nat.cast_add, Nat.cast_one]
      calc (a : ZMod 2) + (ε + ((a : ZMod 2) + 1) + 1) =
            ε + ((a : ZMod 2) + (a : ZMod 2)) + ((1 : ZMod 2) + 1) := by ring
        _ = ε := by rw [htwo, htwo, add_zero, add_zero]
    · have ha_eq : a = p - 1 := by omega
      have hsb1 : 1 ≤ s - b := by omega
      have hsb_lt : s - b < s := by omega
      have hsb_ndvd : ¬ p ∣ (s - b) := fun h ↦ by
        have : p ∣ s - (s - b) := Nat.dvd_sub hs_dvd h
        rw [Nat.sub_sub_self hb_lt.le] at this
        exact hb_ndvd this
      have hp1 : 1 ≤ p - 1 := by omega
      have hp1_lt : p - 1 < p := by omega
      have hpos_layer : 0 < blockCount
          (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) (p - 1)) (s - b) := by
        rw [blockCount_bottomLayerMap_lt p hu hp1 (by omega) hsb1 hsb_lt,
          ite_eq_left_iff.mpr (fun h ↦ absurd hp1_lt h)]
        have hidx : s * (p - 1 + 1) - (s - b) = m := by
          rw [Nat.sub_add_cancel hp.one_le, hm_eq, ha_eq]
          have : s * (p - 1) + s = s * p := by
            calc s * (p - 1) + s = s * (p - 1 + 1) := by ring
              _ = s * p := by rw [Nat.sub_add_cancel hp.one_le]
          omega
        change 0 < blockCount u _ + blockCount u (s * (p - 1 + 1) - (s - b))
        rw [hidx]
        omega
      have hsb_par := hlayers (p - 1) hp1 le_rfl (s - b) hsb_ndvd hpos_layer.ne'
      have hcast_sb : ((s - b : ℕ) : ZMod 2) = 1 + (b : ZMod 2) := by
        rw [Nat.cast_sub hb_lt.le, hs_zmod, sub_eq_add_neg, hneg]
      rw [hcast_sb] at hsb_par
      rw [hm_eq, ha_eq, Nat.cast_add, Nat.cast_mul, hs_zmod, one_mul]
      calc ((p - 1 : ℕ) : ZMod 2) + (b : ZMod 2) =
            ((p - 1 : ℕ) : ZMod 2) + (1 + (1 + (b : ZMod 2))) := by
              rw [← add_assoc (1 : ZMod 2), htwo, zero_add]
        _ = ((p - 1 : ℕ) : ZMod 2) + (1 + (ε + ((p - 1 : ℕ) : ZMod 2) + 1)) := by rw [hsb_par]
        _ = ε + (((p - 1 : ℕ) : ZMod 2) + ((p - 1 : ℕ) : ZMod 2)) + ((1 : ZMod 2) + 1) := by ring
        _ = ε := by rw [htwo, htwo, add_zero, add_zero]

/-- Additivity of `sdim` over finite direct sums (`piMap`) of unipotent operators. -/
theorem sdim_piMap (p : ℕ) {α : Type*} [Fintype α] {Q : α → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module K (Q j)] [∀ j, FiniteDimensional K (Q j)]
    (f : ∀ j, Module.End K (Q j)) (hf : ∀ j, IsUnipotent (f j)) :
    sdim p (LinearMap.piMap f) = ∑ j : α, sdim p (f j) := by
  dsimp [sdim]
  have hfin_eq : finrank K (∀ j, Q j) = ∑ j : α, finrank K (Q j) := Module.finrank_pi_fintype K
  rw [hfin_eq]
  have hrew : ∀ c ∈ Finset.Icc 1 (∑ j, finrank K (Q j)),
      (blockCount (LinearMap.piMap f) c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p)) =
      ∑ j : α, (blockCount (f j) c : ZMod p) * ((-1 : ZMod p) ^ (c + 1) * (c : ZMod p)) := by
    intro c _
    rw [blockCount_piMap, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : Finset.Icc 1 (finrank K (Q j)) ⊆ Finset.Icc 1 (∑ l, finrank K (Q l)) := by
    intro c hc
    rw [Finset.mem_Icc] at hc ⊢
    exact ⟨hc.1, le_trans hc.2 (Finset.single_le_sum
      (f := fun l ↦ finrank K (Q l)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))⟩
  rw [← Finset.sum_subset hsub]
  intro c hc hnot
  rw [Finset.mem_Icc] at hc hnot
  rw [blockCount_eq_zero_of_isUnipotent (hf j) (by omega), Nat.cast_zero, zero_mul]

/-- **Layer `sdim` Formula (N3 / `Q7` / Lemma A)**
(`results/half-spin-oddp-kgen-phi-extend.md` §1, `results/half-spin-oddp-kgen-phi-dossier.md`
§3 N3, verified in `results/half-spin-oddp-kgen-phi-factcheck-extend.md` row 1, `25a6757`;
`results/half-spin-oddp-level72-check.md` §2 Lemma A, `88c314b` / `a392de0`):
for an odd prime `p`, `s = p^i` (`i ≥ 1`), and unipotent `u` with `(u - 1)^(p * s) = 0`:
`sdim p u = ∑ c ∈ Finset.Icc 1 (p - 1), (-1)^(c + 1) * c * sdim p (F_c u)`. -/
theorem sdim_eq_sum_bottomLayer (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : p ≠ 2)
    [FiniteDimensional K M] {i : ℕ} (hi : 1 ≤ i) {u : Module.End K M}
    (hu : (u - 1) ^ (p * p ^ i) = 0) :
    sdim p u =
      ∑ c ∈ Finset.Icc 1 (p - 1),
        ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) *
          sdim p (bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) c) := by
  have hp : p.Prime := Fact.out
  have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
  let s := p ^ i
  have hs_odd : Odd s := hp_odd'.pow
  have hs_pos : 1 ≤ s := pow_pos hp.pos i
  have hs_dvd : p ∣ s := dvd_pow_self p (by omega)
  have hs_zmod : (s : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff s p).mpr hs_dvd
  have hneg1_s : (-1 : ZMod p) ^ s = -1 := hs_odd.neg_one_pow
  -- First prove the identity for a single block `jordanBlock K m` (`1 ≤ m ≤ p * s`)
  have hsingle : ∀ m, 1 ≤ m → m ≤ p * s →
      sdim p (jordanBlock K m) =
        ∑ c ∈ Finset.Icc 1 (p - 1),
          ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) *
            sdim p (jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s))) := by
    intro m hm1 hmle
    let a := m / s
    let b := m % s
    have hm_eq : m = a * s + b := by rw [mul_comm a s]; exact (Nat.div_add_mod m s).symm
    have hb_lt : b < s := Nat.mod_lt m hs_pos
    have hL_eval : ∀ c, 1 ≤ c → c ≤ p - 1 →
        min s (m - (c - 1) * s) - min s (m - c * s) =
          if c = a + 1 then b else if c = a then s - b else 0 := by
      intro c hc1 hcp
      by_cases hca1 : c = a + 1
      · subst hca1
        have h1 : m - (a + 1 - 1) * s = b := by rw [hm_eq]; simp
        have h2 : m - (a + 1) * s = 0 := by
          have : (a + 1) * s = a * s + s := by ring
          rw [hm_eq, this]; omega
        rw [h1, h2]; simp [hb_lt.le]
      · simp only [hca1, ↓reduceIte]
        by_cases hca : c = a
        · subst hca
          have h1 : s ≤ m - (a - 1) * s := by
            have : (a - 1) * s + s = a * s := by
              calc (a - 1) * s + s = (a - 1 + 1) * s := by ring
                _ = a * s := by rw [Nat.sub_add_cancel hc1]
            rw [hm_eq]; omega
          have h2 : m - a * s = b := by rw [hm_eq]; simp
          rw [h2, min_eq_left h1, min_eq_right hb_lt.le]
          simp
        · simp only [hca, ↓reduceIte]
          by_cases hlt : c < a
          · have h1 : s ≤ m - (c - 1) * s := by
              have : (c - 1) * s + s ≤ a * s := by
                have : (c - 1) + 1 = c := Nat.sub_add_cancel hc1
                nlinarith
              rw [hm_eq]; omega
            have h2 : s ≤ m - c * s := by
              have : c * s + s ≤ a * s := by nlinarith
              rw [hm_eq]; omega
            rw [min_eq_left h1, min_eq_left h2, Nat.sub_self]
          · have hca2 : a + 2 ≤ c := by omega
            have h1 : m - (c - 1) * s = 0 := by
              have hle1 : (a + 1) * s ≤ (c - 1) * s := Nat.mul_le_mul_right s (by omega)
              have : a * s + s ≤ (c - 1) * s := by linarith
              rw [hm_eq]; omega
            have h2 : m - c * s = 0 := by
              have hle2 : (a + 1) * s ≤ c * s := Nat.mul_le_mul_right s (by omega)
              have : a * s + s ≤ c * s := by linarith
              rw [hm_eq]; omega
            rw [h1, h2]; simp
    have hsdim_zero : sdim p (jordanBlock K 0) = 0 := by
      dsimp [sdim]
      rw [finrank_zero_of_subsingleton]
      simp
    have hsum_eq :
        ∑ c ∈ Finset.Icc 1 (p - 1),
          ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) *
            sdim p (jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s))) =
        (if a + 1 ≤ p - 1 then
          ((-1 : ZMod p) ^ (a + 2)) * ((a + 1 : ℕ) : ZMod p) * sdim p (jordanBlock K b)
        else 0) +
        (if 1 ≤ a ∧ a ≤ p - 1 then
          ((-1 : ZMod p) ^ (a + 1)) * (a : ZMod p) * sdim p (jordanBlock K (s - b))
        else 0) := by
      have hrew : ∀ c ∈ Finset.Icc 1 (p - 1),
          ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) *
            sdim p (jordanBlock K (min s (m - (c - 1) * s) - min s (m - c * s))) =
          (if c = a + 1 then
            ((-1 : ZMod p) ^ (a + 2)) * ((a + 1 : ℕ) : ZMod p) * sdim p (jordanBlock K b)
          else 0) +
          (if c = a then
            ((-1 : ZMod p) ^ (a + 1)) * (a : ZMod p) * sdim p (jordanBlock K (s - b))
          else 0) := by
        intro c hc
        rw [Finset.mem_Icc] at hc
        have hL := hL_eval c hc.1 hc.2
        by_cases hca1 : c = a + 1
        · subst hca1
          have hLb : min s (m - (a + 1 - 1) * s) - min s (m - (a + 1) * s) = b := by
            simpa using hL
          have hne : a + 1 ≠ a := by omega
          rw [hLb]
          simp only [ite_true, hne, ite_false, add_zero]
        · by_cases hca : c = a
          · subst hca
            have hLsb : min s (m - (a - 1) * s) - min s (m - a * s) = s - b := by
              simpa [hca1] using hL
            rw [hLsb]
            simp only [hca1, ite_false, ite_true, zero_add]
          · have hL0 : min s (m - (c - 1) * s) - min s (m - c * s) = 0 := by
              simpa [hca1, hca] using hL
            rw [hL0, hsdim_zero, mul_zero]
            simp only [hca1, hca, ite_false, add_zero]
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      congr 1
      · by_cases h : a + 1 ≤ p - 1 <;> simp [Finset.mem_Icc, h]
      · by_cases h : 1 ≤ a ∧ a ≤ p - 1 <;> simp [Finset.mem_Icc, h]
    rw [hsum_eq]
    by_cases hb0 : b = 0
    · have hm_dvd : p ∣ m := by rw [hm_eq, hb0, add_zero]; exact dvd_mul_of_dvd_right hs_dvd a
      rw [sdim_jordanBlock_of_dvd p hm1 hm_dvd, hb0, hsdim_zero, mul_zero, ite_self, zero_add,
        Nat.sub_zero, sdim_jordanBlock_of_dvd p hs_pos hs_dvd, mul_zero, ite_self]
    · have hp2 : 2 ≤ p := hp.two_le
      have hb1 : 1 ≤ b := by omega
      have hsb1 : 1 ≤ s - b := by omega
      have ha_lt : a < p := by
        by_contra hge
        have : p * s ≤ a * s := Nat.mul_le_mul_right s (not_lt.mp hge)
        rw [hm_eq] at hmle
        omega
      rw [sdim_jordanBlock p hm1, sdim_jordanBlock p hb1, sdim_jordanBlock p hsb1]
      have hpow_m : (-1 : ZMod p) ^ (m + 1) = (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ (b + 1) := by
        rw [hm_eq, show a * s + b + 1 = s * a + (b + 1) by ring, pow_add, pow_mul, hneg1_s]
      have hpow_sb : (-1 : ZMod p) ^ (s - b + 1) = -((-1 : ZMod p) ^ (b + 1)) := by
        have h1 : (-1 : ZMod p) ^ (s - b + 1) * (-1 : ZMod p) ^ (b + 1) = -1 := by
          rw [← pow_add, show s - b + 1 + (b + 1) = s + 2 by omega, pow_add, hneg1_s]
          ring
        have h2 : (-((-1 : ZMod p) ^ (b + 1))) * (-1 : ZMod p) ^ (b + 1) = -1 := by
          rw [neg_mul, ← pow_add, ← two_mul, pow_mul]; ring
        have hne : (-1 : ZMod p) ^ (b + 1) ≠ 0 := pow_ne_zero _ (by simp)
        exact mul_right_cancel₀ hne (h1.trans h2.symm)
      have hcast_m : (m : ZMod p) = (b : ZMod p) := by
        rw [hm_eq, Nat.cast_add, Nat.cast_mul, hs_zmod, mul_zero, zero_add]
      have hcast_sb : ((s - b : ℕ) : ZMod p) = -(b : ZMod p) := by
        rw [Nat.cast_sub hb_lt.le, hs_zmod, zero_sub]
      rw [hpow_m, hpow_sb, hcast_m, hcast_sb]
      by_cases ha0 : a = 0
      · rw [ha0]
        have hp1 : 1 ≤ p - 1 := by omega
        simp only [zero_add, hp1, ↓reduceIte, nonpos_iff_eq_zero, one_ne_zero, false_and, add_zero,
          pow_zero, one_mul, Nat.cast_one]
        ring
      · by_cases hap1 : a = p - 1
        · rw [hap1]
          have hnot : ¬ (p - 1 + 1 ≤ p - 1) := by omega
          have h1p : 1 ≤ p - 1 ∧ p - 1 ≤ p - 1 := ⟨by omega, le_rfl⟩
          have hp1_zmod : ((p - 1 : ℕ) : ZMod p) = -1 := by
            rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
          simp only [hnot, h1p, and_self, ↓reduceIte, zero_add, hp1_zmod]
          rw [show p - 1 + 1 = (p - 1) + 1 by rfl, pow_succ]
          ring
        · have ha_le_p1 : a ≤ p - 1 := Nat.le_sub_one_of_lt ha_lt
          have h1 : a + 1 ≤ p - 1 := Nat.succ_le_of_lt (lt_of_le_of_ne ha_le_p1 hap1)
          have h2 : 1 ≤ a ∧ a ≤ p - 1 := ⟨Nat.pos_of_ne_zero ha0, ha_le_p1⟩
          simp only [h1, h2, and_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          rw [show a + 2 = a + 1 + 1 by omega, pow_succ, pow_succ]
          ring
  -- Extend from single blocks to general `u` via `exists_piMap_jordanBlock`
  have hu_unip : IsUnipotent u := ⟨p * s, hu⟩
  obtain ⟨k, d, e, hpos, he, _⟩ := exists_piMap_jordanBlock hu_unip
  have hd_le : ∀ j : Fin k, d j ≤ p * s := fun j ↦ by
    by_contra hgt
    have hbc0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hu (not_le.mp hgt)
    rw [blockCount_conj' u _ e he (d j), blockCount_piMap] at hbc0
    have hle : blockCount (jordanBlock K (d j)) (d j) ≤
        ∑ l : Fin k, blockCount (jordanBlock K (d l)) (d j) :=
      Finset.single_le_sum (f := fun l ↦ blockCount (jordanBlock K (d l)) (d j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [blockCount_jordanBlock K (hpos j) (d j)] at hle
    simp at hle
    omega
  have hpow : ∀ x, e ((u ^ s) x) = (LinearMap.piMap fun j ↦ jordanBlock K (d j) ^ s) (e x) := by
    have h1 : ∀ n x, e ((u ^ n) x) = (LinearMap.piMap fun j ↦ jordanBlock K (d j) ^ n) (e x) := by
      intro n
      induction n with
      | zero => intro x; ext j; simp
      | succ n ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, he, ih]
        ext j; simp [pow_succ', Module.End.mul_apply]
    exact h1 s
  have hD : ∀ x, e ((u ^ s - 1) x) =
      (LinearMap.piMap fun j ↦ jordanBlock K (d j) ^ s - 1) (e x) := fun x ↦ by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hpow x]
    ext j; simp
  rw [sdim_conj p u _ e he, sdim_piMap p _ (fun j ↦ isUnipotent_jordanBlock K (d j))]
  have hRHS : ∀ c ∈ Finset.Icc 1 (p - 1),
      sdim p (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) c) =
      ∑ j : Fin k, sdim p (jordanBlock K (min s (d j - (c - 1) * s) - min s (d j - c * s))) := by
    intro c _
    classical
    have he1 := bottomLayerEquiv_map (commute_pow_sub_one u s)
      (commute_piMap fun j ↦ commute_pow_sub_one (jordanBlock K (d j)) s) e hD he c
    rw [sdim_conj p _ _ (bottomLayerEquiv _ _ e hD c) he1,
      sdim_conj p _ _ (bottomLayerPiEquiv _ c)
        (bottomLayerPiEquiv_map (fun j ↦ commute_pow_sub_one (jordanBlock K (d j)) s) c),
      sdim_piMap p]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hDj : (jordanBlock K (d j)) ^ s - 1 = shift K (d j) ^ s := by
        have h := sub_one_pow_prime_pow p (jordanBlock K (d j)) i
        rw [jordanBlock_sub_one] at h
        exact h.symm
      have hcomm' : Commute (shift K (d j) ^ s) (jordanBlock K (d j)) := by
        rw [← hDj]; exact commute_pow_sub_one (jordanBlock K (d j)) s
      rw [sdim_conj p _ _ (bottomLayerEquiv _ _ (LinearEquiv.refl K _) (fun v ↦ by simp [hDj]) c)
          (bottomLayerEquiv_map (commute_pow_sub_one (jordanBlock K (d j)) s) hcomm'
            (LinearEquiv.refl K _) (fun v ↦ by simp [hDj]) (fun _ ↦ rfl) c),
        sdim_conj p _ _ (bottomLayerJordanBlockEquiv (d j) s c)
          (bottomLayerJordanBlockEquiv_map (d j) s c hcomm')]
    · intro j
      have hDj : (jordanBlock K (d j)) ^ s - 1 = shift K (d j) ^ s := by
        have h := sub_one_pow_prime_pow p (jordanBlock K (d j)) i
        rw [jordanBlock_sub_one] at h
        exact h.symm
      have hcomm' : Commute (shift K (d j) ^ s) (jordanBlock K (d j)) := by
        rw [← hDj]; exact commute_pow_sub_one (jordanBlock K (d j)) s
      let eJ := (bottomLayerEquiv (jordanBlock K (d j) ^ s - 1) (shift K (d j) ^ s)
          (LinearEquiv.refl K _) (fun v ↦ by simp [hDj]) c).trans
        (bottomLayerJordanBlockEquiv (d j) s c)
      have heJ : ∀ z, eJ (bottomLayerMap ((jordanBlock K (d j)) ^ s - 1) (jordanBlock K (d j))
          (commute_pow_sub_one (jordanBlock K (d j)) s) c z) =
          jordanBlock K (min s (d j - (c - 1) * s) - min s (d j - c * s)) (eJ z) := fun z ↦ by
        simp only [eJ, LinearEquiv.trans_apply]
        rw [bottomLayerEquiv_map (commute_pow_sub_one (jordanBlock K (d j)) s) hcomm'
          (LinearEquiv.refl K _) (fun v ↦ by simp [hDj]) (fun _ ↦ rfl) c,
          bottomLayerJordanBlockEquiv_map (d j) s c hcomm']
      obtain ⟨t, ht⟩ := isUnipotent_jordanBlock K (min s (d j - (c - 1) * s) - min s (d j - c * s))
      refine ⟨t, LinearMap.ext fun z ↦ ?_⟩
      apply eJ.injective
      rw [LinearMap.zero_apply, map_zero]
      have hpow_eJ : ∀ (n : ℕ) (w : BottomLayer (jordanBlock K (d j) ^ s - 1) c),
          eJ (((bottomLayerMap ((jordanBlock K (d j)) ^ s - 1) (jordanBlock K (d j))
              (commute_pow_sub_one (jordanBlock K (d j)) s) c - 1) ^ n) w) =
          ((jordanBlock K (min s (d j - (c - 1) * s) - min s (d j - c * s)) - 1) ^ n) (eJ w) := by
        intro n
        induction n with
        | zero => intro w; simp
        | succ n ihn =>
          intro w
          rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
            heJ, ihn, pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
      rw [hpow_eJ, ht, LinearMap.zero_apply]
  have hRHS_rew :
      ∑ c ∈ Finset.Icc 1 (p - 1),
        ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) *
          sdim p (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) c) =
      ∑ j : Fin k, ∑ c ∈ Finset.Icc 1 (p - 1),
        ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) *
          sdim p (jordanBlock K (min s (d j - (c - 1) * s) - min s (d j - c * s))) := by
    calc ∑ c ∈ Finset.Icc 1 (p - 1),
            ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) *
              sdim p (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) c)
        = ∑ c ∈ Finset.Icc 1 (p - 1), ∑ j : Fin k,
            ((-1 : ZMod p) ^ (c + 1)) * (c : ZMod p) *
              sdim p (jordanBlock K (min s (d j - (c - 1) * s) - min s (d j - c * s))) :=
          Finset.sum_congr rfl fun c hc ↦ by rw [hRHS c hc, Finset.mul_sum]
      _ = _ := Finset.sum_comm
  rw [hRHS_rew]
  exact Finset.sum_congr rfl fun j _ ↦ hsingle (d j) (hpos j) (hd_le j)

/-- **Square-Zero Layer Lemma** (`results/half-spin-oddp-n1-extend.md` Lemma 4.1 & Cor. 4.2,
`632c10a`, verified in `results/half-spin-oddp-n1-factcheck-extend.md` §2, `632c10a`):
for any prime `p`, `s = p^i`, and unipotent `u` satisfying `(u^s - 1)^2 = 0`:
1. Every Jordan block of `u` has size at most `2 * s`.
2. For `1 ≤ k ≤ s`, `blockCount u (s + k) = blockCount (F_2 u) k`.
3. For `1 ≤ k < s`, `blockCount u k + blockCount (F_2 u) (s - k) = blockCount (F_1 u) k`.
4. `blockCount u s = blockCount (F_1 u) s`. -/
theorem square_zero_layer_readoff (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    (i : ℕ) {u : Module.End K M} (hu2 : (u ^ (p ^ i) - 1) ^ 2 = 0) :
    let F₁ := bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) 1
    let F₂ := bottomLayerMap (u ^ (p ^ i) - 1) u (commute_pow_sub_one u (p ^ i)) 2
    (∀ m, 2 * p ^ i < m → blockCount u m = 0) ∧
    (∀ k, 1 ≤ k → k ≤ p ^ i → blockCount u (p ^ i + k) = blockCount F₂ k) ∧
    (∀ k, 1 ≤ k → k < p ^ i → blockCount u k + blockCount F₂ (p ^ i - k) = blockCount F₁ k) ∧
    (blockCount u (p ^ i) = blockCount F₁ (p ^ i)) := by
  have hp : p.Prime := Fact.out
  let s := p ^ i
  have hs : 1 ≤ s := pow_pos hp.pos i
  have hsub2 : (u - 1) ^ (2 * s) = 0 := by
    have h1 := sub_one_pow_prime_pow p u i
    rw [mul_comm 2 s, pow_mul, h1]
    exact hu2
  have hu_unip : IsUnipotent u := ⟨2 * s, hsub2⟩
  let B := max (finrank K M) (2 * s)
  have hF2 : ∀ k, 1 ≤ k → k ≤ s →
      blockCount (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) 2) k =
        blockCount u (s + k) := by
    intro k hk1 hks
    rw [blockCount_bottomLayerMap_eq_sum p hu_unip i 2 k (B := B) (le_max_left _ _)]
    have hmem : s + k ∈ Finset.Icc 1 B := by
      rw [Finset.mem_Icc]
      exact ⟨by omega, le_trans (by omega) (le_max_right _ _)⟩
    rw [Finset.sum_eq_single (s + k)]
    · have h1 : min s (s + k - (2 - 1) * s) - min s (s + k - 2 * s) = k := by omega
      rw [h1, blockCount_jordanBlock K (by omega : 0 < k) k]
      simp
    · intro m _ hne
      by_cases hmgt : 2 * s < m
      · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hsub2 hmgt, zero_mul]
      · set L := min s (m - (2 - 1) * s) - min s (m - 2 * s)
        have hL_eq : L = if s ≤ m then m - s else 0 := by
          dsimp [L]
          rw [show (2 - 1) * s = s by omega]
          split_ifs <;> omega
        by_cases hL0 : L = 0
        · rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) k, mul_zero]
        · have hLne : L ≠ k := by omega
          rw [blockCount_jordanBlock K (by omega : 0 < L) k,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hLne), mul_zero]
    · intro h; exact absurd hmem h
  have hF1_lt : ∀ k, 1 ≤ k → k < s →
      blockCount (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) 1) k =
        blockCount u k + blockCount u (2 * s - k) := by
    intro k hk1 hks
    rw [blockCount_bottomLayerMap_eq_sum p hu_unip i 1 k (B := B) (le_max_left _ _)]
    have hne : k ≠ 2 * s - k := by omega
    have hsub : ({k, 2 * s - k} : Finset ℕ) ⊆ Finset.Icc 1 B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      rcases hx with rfl | rfl
      · exact ⟨hk1, le_trans (by omega) (le_max_right _ _)⟩
      · exact ⟨by omega, le_trans (by omega) (le_max_right _ _)⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      have h1 : min s (k - (1 - 1) * s) - min s (k - 1 * s) = k := by omega
      have h2 : min s (2 * s - k - (1 - 1) * s) - min s (2 * s - k - 1 * s) = k := by omega
      rw [h1, h2, blockCount_jordanBlock K (by omega : 0 < k) k]
      simp
    · intro m _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hmgt : 2 * s < m
      · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hsub2 hmgt, zero_mul]
      · set L := min s (m - (1 - 1) * s) - min s (m - 1 * s)
        have hL_eq : L = if m ≤ s then m else 2 * s - m := by
          dsimp [L]
          rw [show (1 - 1) * s = 0 by omega, Nat.sub_zero, one_mul]
          split_ifs <;> omega
        by_cases hL0 : L = 0
        · rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) k, mul_zero]
        · have hLne : L ≠ k := by omega
          rw [blockCount_jordanBlock K (by omega : 0 < L) k,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hLne), mul_zero]
  have hF1_eq : blockCount (bottomLayerMap (u ^ s - 1) u (commute_pow_sub_one u s) 1) s =
      blockCount u s := by
    rw [blockCount_bottomLayerMap_eq_sum p hu_unip i 1 s (B := B) (le_max_left _ _)]
    have hmem : s ∈ Finset.Icc 1 B := by
      rw [Finset.mem_Icc]
      exact ⟨hs, le_trans (by omega) (le_max_right _ _)⟩
    rw [Finset.sum_eq_single s]
    · have h1 : min s (s - (1 - 1) * s) - min s (s - 1 * s) = s := by omega
      rw [h1, blockCount_jordanBlock K (by omega : 0 < s) s]
      simp
    · intro m _ hne
      by_cases hmgt : 2 * s < m
      · rw [blockCount_eq_zero_of_sub_one_pow_eq_zero hsub2 hmgt, zero_mul]
      · set L := min s (m - (1 - 1) * s) - min s (m - 1 * s)
        have hL_eq : L = if m ≤ s then m else 2 * s - m := by
          dsimp [L]
          rw [show (1 - 1) * s = 0 by omega, Nat.sub_zero, one_mul]
          split_ifs <;> omega
        by_cases hL0 : L = 0
        · rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) s, mul_zero]
        · have hLne : L ≠ s := by omega
          rw [blockCount_jordanBlock K (by omega : 0 < L) s,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hLne), mul_zero]
    · intro h; exact absurd hmem h
  refine ⟨fun m hm ↦ blockCount_eq_zero_of_sub_one_pow_eq_zero hsub2 hm,
    fun k hk1 hks ↦ (hF2 k hk1 hks).symm, fun k hk1 hks ↦ ?_, hF1_eq.symm⟩
  rw [hF1_lt k hk1 hks, hF2 (s - k) (by omega) (by omega),
    show s + (s - k) = 2 * s - k by omega]

end LayerReadOff

section LemmaZ

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Projection `π : J_2 → J_1` onto the top (`v ↦ ![v 1]`), intertwining `J_2` with `J_1 = 1`. -/
def j2Proj (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 1 → K) where
  toFun v _ := v 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inclusion `ι : J_1 → J_2` of the socle (`v ↦ ![v 0, 0]`), intertwining `J_1 = 1` with `J_2`. -/
def j2Incl (K : Type*) [Field K] : (Fin 1 → K) →ₗ[K] (Fin 2 → K) where
  toFun v := ![v 0, 0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

theorem j2Proj_intertwine (v : Fin 2 → K) :
    j2Proj K (jordanBlock K 2 v) = jordanBlock K 1 (j2Proj K v) := by
  funext i; fin_cases i
  simp [j2Proj, jordanBlock, shift]

theorem j2Incl_intertwine (v : Fin 1 → K) :
    j2Incl K (jordanBlock K 1 v) = jordanBlock K 2 (j2Incl K v) := by
  funext i; fin_cases i <;> simp [j2Incl, jordanBlock, shift]

theorem j2Incl_comp_j2Proj : (j2Incl K).comp (j2Proj K) = shift K 2 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  fin_cases i <;> simp [j2Incl, j2Proj, shift]

private lemma bottomLayerHom_eq_zero_of_finrank_zero {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {DM : Module.End K M} {DN : Module.End K N}
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (DM x) = DN (φ x)) (k : ℕ)
    (h : finrank K (BottomLayer DM k) = 0 ∨ finrank K (BottomLayer DN k) = 0) :
    bottomLayerHom DM DN φ hφ k = 0 := by
  rcases h with hM | hN
  · have : Subsingleton (BottomLayer DM k) := Module.finrank_zero_iff.mp hM
    exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have : Subsingleton (BottomLayer DN k) := Module.finrank_zero_iff.mp hN
    exact LinearMap.ext fun x ↦ Subsingleton.elim _ _

theorem j2Proj_tensor_intertwine (w : Module.End K W) (x : (Fin 2 → K) ⊗[K] W) :
    TensorProduct.map (j2Proj K) LinearMap.id
        ((TensorProduct.map (jordanBlock K 2) w - 1) x) =
      (TensorProduct.map (jordanBlock K 1) w - 1)
        (TensorProduct.map (j2Proj K) LinearMap.id x) := by
  have hcomp : (TensorProduct.map (j2Proj K) (LinearMap.id : Module.End K W)).comp
      (TensorProduct.map (jordanBlock K 2) w) =
      (TensorProduct.map (jordanBlock K 1) w).comp
        (TensorProduct.map (j2Proj K) LinearMap.id) := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
      show (j2Proj K).comp (jordanBlock K 2) = (jordanBlock K 1).comp (j2Proj K) from
        LinearMap.ext j2Proj_intertwine]
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
  rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply]

theorem j2Incl_tensor_intertwine (w : Module.End K W) (x : (Fin 1 → K) ⊗[K] W) :
    TensorProduct.map (j2Incl K) LinearMap.id
        ((TensorProduct.map (jordanBlock K 1) w - 1) x) =
      (TensorProduct.map (jordanBlock K 2) w - 1)
        (TensorProduct.map (j2Incl K) LinearMap.id x) := by
  have hcomp : (TensorProduct.map (j2Incl K) (LinearMap.id : Module.End K W)).comp
      (TensorProduct.map (jordanBlock K 1) w) =
      (TensorProduct.map (jordanBlock K 2) w).comp
        (TensorProduct.map (j2Incl K) LinearMap.id) := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
      show (j2Incl K).comp (jordanBlock K 1) = (jordanBlock K 2).comp (j2Incl K) from
        LinearMap.ext j2Incl_intertwine]
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
  rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply]

theorem shift2_tensor_intertwine (w : Module.End K W) (x : (Fin 2 → K) ⊗[K] W) :
    TensorProduct.map (shift K 2) LinearMap.id
        ((TensorProduct.map (jordanBlock K 2) w - 1) x) =
      (TensorProduct.map (jordanBlock K 2) w - 1)
        (TensorProduct.map (shift K 2) LinearMap.id x) := by
  have hfac : TensorProduct.map (shift K 2) (LinearMap.id : Module.End K W) =
      (TensorProduct.map (j2Incl K) LinearMap.id).comp
        (TensorProduct.map (j2Proj K) LinearMap.id) := by
    rw [← TensorProduct.map_comp, LinearMap.id_comp, j2Incl_comp_j2Proj]
  rw [hfac, LinearMap.comp_apply, j2Proj_tensor_intertwine, j2Incl_tensor_intertwine,
    LinearMap.comp_apply]

/-- **Lemma Z** (`results/half-spin-oddp-tx-proof.md` §3.2, `2d094b2`, independently refereed in
`results/half-spin-oddp-tx-referee.md` §§3, 4.2, `87c68b4`):
over a field `K` of prime characteristic `p`, for any finite-dimensional `C_p`-module `(W, w)`
(`w ^ p = 1`) and any `1 ≤ k ≤ p - 1`, the bottom-layer functor `F_k` kills `π ⊗ id_W`,
`ι ⊗ id_W`, and `X_2 ⊗ id_W` (where `X_2 = ι ∘ π = shift K 2`). -/
theorem lemmaZ (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K W]
    {w : Module.End K W} (hw : w ^ p = 1) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    bottomLayerHom (TensorProduct.map (jordanBlock K 2) w - 1)
      (TensorProduct.map (jordanBlock K 1) w - 1)
      (TensorProduct.map (j2Proj K) LinearMap.id) (j2Proj_tensor_intertwine w) k = 0 ∧
    bottomLayerHom (TensorProduct.map (jordanBlock K 1) w - 1)
      (TensorProduct.map (jordanBlock K 2) w - 1)
      (TensorProduct.map (j2Incl K) LinearMap.id) (j2Incl_tensor_intertwine w) k = 0 ∧
    bottomLayerHom (TensorProduct.map (jordanBlock K 2) w - 1)
      (TensorProduct.map (jordanBlock K 2) w - 1)
      (TensorProduct.map (shift K 2) LinearMap.id) (shift2_tensor_intertwine w) k = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hw_nil : (w - 1) ^ p = 0 := by
    have h1 := sub_one_pow_prime_pow p w 1
    rw [pow_one, hw, sub_self] at h1
    exact h1
  have hw_unip : IsUnipotent w := ⟨p, hw_nil⟩
  obtain ⟨r, d, eW, hpos, heW, _⟩ := exists_piMap_jordanBlock hw_unip
  have hd_le : ∀ j : Fin r, d j ≤ p := fun j ↦ by
    by_contra hgt
    have hbc0 := blockCount_eq_zero_of_sub_one_pow_eq_zero hw_nil (not_le.mp hgt)
    rw [blockCount_conj' w _ eW heW (d j), blockCount_piMap] at hbc0
    have hle : blockCount (jordanBlock K (d j)) (d j) ≤
        ∑ l : Fin r, blockCount (jordanBlock K (d l)) (d j) :=
      Finset.single_le_sum (f := fun l ↦ blockCount (jordanBlock K (d l)) (d j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [blockCount_jordanBlock K (hpos j) (d j)] at hle
    simp at hle
    omega
  have hsingle : ∀ m, 1 ≤ m → m ≤ p →
      finrank K (BottomLayer (TensorProduct.map (jordanBlock K 2)
        (jordanBlock K m) - 1) k) = 0 ∨
      finrank K (BottomLayer (TensorProduct.map (jordanBlock K 1)
        (jordanBlock K m) - 1) k) = 0 := by
    intro m hm1 hmp
    rw [finrank_bottomLayer_eq_blockCount _ hk1, finrank_bottomLayer_eq_blockCount _ hk1]
    have hJ1 : jordanBlock K 1 = (1 : Module.End K (Fin 1 → K)) := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      fin_cases i; simp [jordanBlock, shift]
    have h1K : (Fin 1 → K) ≃ₗ[K] K := LinearEquiv.funUnique (Fin 1) K K
    have he1 : ∀ x, h1K (jordanBlock K 1 x) = (1 : Module.End K K) (h1K x) := fun x ↦ by
      rw [hJ1]; rfl
    have h1m : blockCount (TensorProduct.map (jordanBlock K 1) (jordanBlock K m)) k =
        if k = m then 1 else 0 := by
      rw [blockCount_tensor_conj (f := jordanBlock K 1) (f' := (1 : Module.End K K))
          (g := jordanBlock K m) (g' := jordanBlock K m)
          h1K (LinearEquiv.refl K _) he1 (fun _ ↦ rfl) k,
        blockCount_tensor_one_left, blockCount_jordanBlock K hm1 k]
    by_cases hkm : k = m
    · left
      subst hkm
      by_cases hm1' : k = 1
      · subst hm1'
        rw [blockCount_tensor_conj (f := jordanBlock K 2) (f' := jordanBlock K 2)
            (g := jordanBlock K 1) (g' := (1 : Module.End K K))
            (LinearEquiv.refl K _) h1K (fun _ ↦ rfl) he1 1,
          blockCount_tensor_one_right, blockCount_jordanBlock K (by decide : 0 < 2) 1]
        simp
      · have hndvd : ¬ p ∣ k := fun h ↦ by
          have := Nat.le_of_dvd hk1 h; omega
        rw [blockCount_tensor_jordanBlock_two p (by omega : 2 ≤ k) hndvd k]
        simp [show k ≠ k - 1 by omega]
    · right
      rw [h1m, ite_eq_right_iff.mpr (fun h ↦ absurd h hkm)]
  let e2 : ((Fin 2 → K) ⊗[K] W) ≃ₗ[K] ∀ j : Fin r, (Fin 2 → K) ⊗[K] (Fin (d j) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) eW).trans
      (TensorProduct.piRight K K (Fin 2 → K) (fun j ↦ Fin (d j) → K))
  let e1 : ((Fin 1 → K) ⊗[K] W) ≃ₗ[K] ∀ j : Fin r, (Fin 1 → K) ⊗[K] (Fin (d j) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) eW).trans
      (TensorProduct.piRight K K (Fin 1 → K) (fun j ↦ Fin (d j) → K))
  let u2 := TensorProduct.map (jordanBlock K 2) w
  let u1 := TensorProduct.map (jordanBlock K 1) w
  let u2' : ∀ j : Fin r, Module.End K ((Fin 2 → K) ⊗[K] (Fin (d j) → K)) :=
    fun j ↦ TensorProduct.map (jordanBlock K 2) (jordanBlock K (d j))
  let u1' : ∀ j : Fin r, Module.End K ((Fin 1 → K) ⊗[K] (Fin (d j) → K)) :=
    fun j ↦ TensorProduct.map (jordanBlock K 1) (jordanBlock K (d j))
  have he2_tmul : ∀ a b j, (e2 (a ⊗ₜ[K] b)) j = a ⊗ₜ[K] (eW b j) := fun a b j ↦ by
    simp [e2, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  have he1_tmul : ∀ a b j, (e1 (a ⊗ₜ[K] b)) j = a ⊗ₜ[K] (eW b j) := fun a b j ↦ by
    simp [e1, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  have he2_u : ∀ x, e2 (u2 x) = LinearMap.piMap u2' (e2 x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      ext j
      simp only [u2, u2', TensorProduct.map_tmul, he2_tmul, heW b]
      rfl
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  have he1_u : ∀ x, e1 (u1 x) = LinearMap.piMap u1' (e1 x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      ext j
      simp only [u1, u1', TensorProduct.map_tmul, he1_tmul, heW b]
      rfl
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  have he2_D : ∀ x, e2 ((u2 - 1) x) = (LinearMap.piMap fun j ↦ u2' j - 1) (e2 x) := fun x ↦ by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, he2_u x]
    ext j; simp
  have he1_D : ∀ x, e1 ((u1 - 1) x) = (LinearMap.piMap fun j ↦ u1' j - 1) (e1 x) := fun x ↦ by
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, he1_u x]
    ext j; simp
  have hproj_eq : bottomLayerHom (u2 - 1) (u1 - 1)
      (TensorProduct.map (j2Proj K) LinearMap.id) (j2Proj_tensor_intertwine w) k = 0 := by
    let E2 := (bottomLayerEquiv _ _ e2 he2_D k).trans (bottomLayerPiEquiv (fun j ↦ u2' j - 1) k)
    let E1 := (bottomLayerEquiv _ _ e1 he1_D k).trans (bottomLayerPiEquiv (fun j ↦ u1' j - 1) k)
    apply LinearMap.ext
    intro z
    apply E1.injective
    rw [LinearMap.zero_apply, map_zero]
    ext j
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      let φj := TensorProduct.map (j2Proj K) (LinearMap.id : Module.End K (Fin (d j) → K))
      have hφj : ∀ x, φj ((u2' j - 1) x) = (u1' j - 1) (φj x) :=
        j2Proj_tensor_intertwine (jordanBlock K (d j))
      have hcomm_j : (E1 (bottomLayerHom (u2 - 1) (u1 - 1)
          (TensorProduct.map (j2Proj K) LinearMap.id) (j2Proj_tensor_intertwine w) k
            (Submodule.Quotient.mk v))) j =
          bottomLayerHom (u2' j - 1) (u1' j - 1) φj hφj k ((E2 (Submodule.Quotient.mk v)) j) := by
        simp only [E1, E2, LinearEquiv.trans_apply, bottomLayerHom_mkQ]
        change Submodule.Quotient.mk
            (⟨(e1 (TensorProduct.map (j2Proj K) LinearMap.id v.1)) j, _⟩ :
              layerNum (u1' j - 1) k) =
          Submodule.Quotient.mk (⟨φj ((e2 v.1) j), _⟩ : layerNum (u1' j - 1) k)
        congr 1
        apply Subtype.ext
        have hval : ∀ x : (Fin 2 → K) ⊗[K] W,
            (e1 (TensorProduct.map (j2Proj K) LinearMap.id x)) j = φj ((e2 x) j) := fun x ↦ by
          induction x using TensorProduct.inductionOn with
          | tmul a b => simp [φj, he1_tmul, he2_tmul]
          | add x y ihx ihy => simp [map_add, ihx, ihy]
        exact hval v.1
      rw [hcomm_j, bottomLayerHom_eq_zero_of_finrank_zero φj hφj k
        (hsingle (d j) (hpos j) (hd_le j)), LinearMap.zero_apply]
      rfl
  have hincl_eq : bottomLayerHom (u1 - 1) (u2 - 1)
      (TensorProduct.map (j2Incl K) LinearMap.id) (j2Incl_tensor_intertwine w) k = 0 := by
    let E2 := (bottomLayerEquiv _ _ e2 he2_D k).trans (bottomLayerPiEquiv (fun j ↦ u2' j - 1) k)
    let E1 := (bottomLayerEquiv _ _ e1 he1_D k).trans (bottomLayerPiEquiv (fun j ↦ u1' j - 1) k)
    apply LinearMap.ext
    intro z
    apply E2.injective
    rw [LinearMap.zero_apply, map_zero]
    ext j
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      let φj := TensorProduct.map (j2Incl K) (LinearMap.id : Module.End K (Fin (d j) → K))
      have hφj : ∀ x, φj ((u1' j - 1) x) = (u2' j - 1) (φj x) :=
        j2Incl_tensor_intertwine (jordanBlock K (d j))
      have hcomm_j : (E2 (bottomLayerHom (u1 - 1) (u2 - 1)
          (TensorProduct.map (j2Incl K) LinearMap.id) (j2Incl_tensor_intertwine w) k
            (Submodule.Quotient.mk v))) j =
          bottomLayerHom (u1' j - 1) (u2' j - 1) φj hφj k ((E1 (Submodule.Quotient.mk v)) j) := by
        simp only [E1, E2, LinearEquiv.trans_apply, bottomLayerHom_mkQ]
        change Submodule.Quotient.mk
            (⟨(e2 (TensorProduct.map (j2Incl K) LinearMap.id v.1)) j, _⟩ :
              layerNum (u2' j - 1) k) =
          Submodule.Quotient.mk (⟨φj ((e1 v.1) j), _⟩ : layerNum (u2' j - 1) k)
        congr 1
        apply Subtype.ext
        have hval : ∀ x : (Fin 1 → K) ⊗[K] W,
            (e2 (TensorProduct.map (j2Incl K) LinearMap.id x)) j = φj ((e1 x) j) := fun x ↦ by
          induction x using TensorProduct.inductionOn with
          | tmul a b => simp [φj, he1_tmul, he2_tmul]
          | add x y ihx ihy => simp [map_add, ihx, ihy]
        exact hval v.1
      rw [hcomm_j, bottomLayerHom_eq_zero_of_finrank_zero φj hφj k
        (Or.symm (hsingle (d j) (hpos j) (hd_le j))), LinearMap.zero_apply]
      rfl
  have hrad_eq : bottomLayerHom (u2 - 1) (u2 - 1)
      (TensorProduct.map (shift K 2) LinearMap.id) (shift2_tensor_intertwine w) k = 0 := by
    have hcomp_eq : (TensorProduct.map (j2Incl K) (LinearMap.id : Module.End K W)).comp
        (TensorProduct.map (j2Proj K) LinearMap.id) =
        TensorProduct.map (shift K 2) LinearMap.id := by
      rw [← TensorProduct.map_comp, LinearMap.id_comp, j2Incl_comp_j2Proj]
    have hfac := bottomLayerHom_comp
      (TensorProduct.map (j2Incl K) (LinearMap.id : Module.End K W)) (j2Incl_tensor_intertwine w)
      (TensorProduct.map (j2Proj K) LinearMap.id) (j2Proj_tensor_intertwine w) k
    rw [hproj_eq, LinearMap.comp_zero] at hfac
    have heq : bottomLayerHom (u2 - 1) (u2 - 1)
        (TensorProduct.map (shift K 2) LinearMap.id) (shift2_tensor_intertwine w) k =
        bottomLayerHom (u2 - 1) (u2 - 1)
          ((TensorProduct.map (j2Incl K) LinearMap.id).comp
            (TensorProduct.map (j2Proj K) LinearMap.id))
          (fun x ↦ by
            rw [LinearMap.comp_apply, j2Proj_tensor_intertwine, j2Incl_tensor_intertwine,
              LinearMap.comp_apply]) k := by
      ext v
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, bottomLayerHom_mkQ]
      congr 1
      apply Subtype.ext
      exact LinearMap.congr_fun hcomp_eq.symm v.1
    rw [heq, ← hfac]
  exact ⟨hproj_eq, hincl_eq, hrad_eq⟩

end LemmaZ

section DeltaAdicLayers

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

/-- The `a`-th `Δ`-adic layer `gr^a M = im(Δ^a) / im(Δ^(a + 1))` for `Δ = u^p - 1`
(`results/half-spin-oddp-adams-extend-r2.md` §2, Lemma R2.1, `3bb4c16`). -/
abbrev DeltaLayer (p : ℕ) (u : Module.End K M) (a : ℕ) : Type _ :=
  LinearMap.range ((u ^ p - 1) ^ a) ⧸
    (LinearMap.range ((u ^ p - 1) ^ (a + 1))).comap (LinearMap.range ((u ^ p - 1) ^ a)).subtype

/-- The induced action of `u` on `DeltaLayer p u a`. -/
def deltaLayerMap (p : ℕ) (u : Module.End K M) (a : ℕ) : Module.End K (DeltaLayer p u a) :=
  have hmaps : ∀ k, Submodule.map u (LinearMap.range ((u ^ p - 1) ^ k)) ≤
      LinearMap.range ((u ^ p - 1) ^ k) := fun k ↦ by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨u w, ?_⟩
    have hc : Commute ((u ^ p - 1) ^ k) u := (commute_pow_sub_one u p).pow_left k
    simpa only [Module.End.mul_apply] using LinearMap.congr_fun hc.eq w
  Submodule.mapQ _ _
    (u.restrict fun v hv ↦ hmaps a ⟨v, hv, rfl⟩)
    (fun v hv ↦ hmaps (a + 1) ⟨v.1, hv, rfl⟩)

/-- Conjugacy invariance of `DeltaLayer` and `deltaLayerMap`. -/
def deltaLayerEquiv (p : ℕ) {u : Module.End K M} {v : Module.End K N}
    (e : M ≃ₗ[K] N) (he : ∀ x, e (u x) = v (e x)) (a : ℕ) :
    DeltaLayer p u a ≃ₗ[K] DeltaLayer p v a :=
  have heD : ∀ (k : ℕ) (x : M), e (((u ^ p - 1) ^ k) x) = ((v ^ p - 1) ^ k) (e x) := by
    have hpow : ∀ (n : ℕ) (x : M), e ((u ^ n) x) = (v ^ n) (e x) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x; rw [pow_succ', Module.End.mul_apply, he, ih, pow_succ', Module.End.mul_apply]
    have h1 : ∀ x : M, e ((u ^ p - 1) x) = (v ^ p - 1) (e x) := fun x ↦ by
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hpow p x]; rfl
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ', Module.End.mul_apply, h1, ih, pow_succ', Module.End.mul_apply]
  have heD_symm : ∀ (k : ℕ) (y : N),
      e.symm (((v ^ p - 1) ^ k) y) = ((u ^ p - 1) ^ k) (e.symm y) := fun k y ↦
    e.injective (by rw [e.apply_symm_apply, heD, e.apply_symm_apply])
  let toF : DeltaLayer p u a →ₗ[K] DeltaLayer p v a :=
    Submodule.mapQ _ _
      (e.toLinearMap.restrict (p := LinearMap.range ((u ^ p - 1) ^ a))
        (q := LinearMap.range ((v ^ p - 1) ^ a))
        (by rintro _ ⟨w, rfl⟩; exact ⟨e w, (heD a w).symm⟩))
      (by rintro ⟨_, ⟨w, rfl⟩⟩ ⟨w', hw'⟩; exact ⟨e w', by simp [← heD, hw']⟩)
  let invF : DeltaLayer p v a →ₗ[K] DeltaLayer p u a :=
    Submodule.mapQ _ _
      (e.symm.toLinearMap.restrict (p := LinearMap.range ((v ^ p - 1) ^ a))
        (q := LinearMap.range ((u ^ p - 1) ^ a))
        (by rintro _ ⟨w, rfl⟩; exact ⟨e.symm w, (heD_symm a w).symm⟩))
      (by rintro ⟨_, ⟨w, rfl⟩⟩ ⟨w', hw'⟩; exact ⟨e.symm w', by simp [← heD_symm, hw']⟩)
  LinearEquiv.ofLinearMap toF invF
    (by
      ext w
      change Submodule.Quotient.mk
          (⟨e (e.symm w.1), _⟩ : LinearMap.range ((v ^ p - 1) ^ a)) =
        Submodule.Quotient.mk w
      congr 1; exact Subtype.ext (e.apply_symm_apply w.1))
    (by
      ext w
      change Submodule.Quotient.mk
          (⟨e.symm (e w.1), _⟩ : LinearMap.range ((u ^ p - 1) ^ a)) =
        Submodule.Quotient.mk w
      congr 1; exact Subtype.ext (e.symm_apply_apply w.1))

theorem deltaLayerEquiv_map (p : ℕ) {u : Module.End K M} {v : Module.End K N}
    (e : M ≃ₗ[K] N) (he : ∀ x, e (u x) = v (e x)) (a : ℕ) (z : DeltaLayer p u a) :
    deltaLayerEquiv p e he a (deltaLayerMap p u a z) =
      deltaLayerMap p v a (deltaLayerEquiv p e he a z) := by
  induction z using Submodule.Quotient.induction_on with
  | H w =>
    change Submodule.Quotient.mk
        (⟨e (u w.1), _⟩ : LinearMap.range ((v ^ p - 1) ^ a)) =
      Submodule.Quotient.mk
        (⟨v (e w.1), _⟩ : LinearMap.range ((v ^ p - 1) ^ a))
    congr 1; exact Subtype.ext (he w.1)

theorem blockCount_deltaLayerMap_conj (p : ℕ) [FiniteDimensional K M] [FiniteDimensional K N]
    {u : Module.End K M} {v : Module.End K N}
    (e : M ≃ₗ[K] N) (he : ∀ x, e (u x) = v (e x)) (a s : ℕ) :
    blockCount (deltaLayerMap p u a) s = blockCount (deltaLayerMap p v a) s :=
  blockCount_conj' (deltaLayerMap p u a) (deltaLayerMap p v a)
    (deltaLayerEquiv p e he a) (deltaLayerEquiv_map p e he a) s

/-- Finite direct-sum decomposition of `DeltaLayer`. -/
def deltaLayerPiEquiv (p : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (u : ∀ i, Module.End K (Q i)) (a : ℕ) :
    DeltaLayer p (LinearMap.piMap u) a ≃ₗ[K] ∀ i, DeltaLayer p (u i) a :=
  have hpiD : ∀ k : ℕ, (LinearMap.piMap u ^ p - 1) ^ k =
      LinearMap.piMap fun i ↦ (u i ^ p - 1) ^ k := by
    have hpow : ∀ n : ℕ, LinearMap.piMap u ^ n = LinearMap.piMap fun i ↦ u i ^ n := by
      intro n; induction n with
      | zero => ext x i; simp
      | succ n ih => ext x i; simp [pow_succ', Module.End.mul_apply, ih]
    have h1 : LinearMap.piMap u ^ p - 1 = LinearMap.piMap fun i ↦ u i ^ p - 1 := by
      rw [hpow]; ext x i; simp
    intro k; rw [h1]
    induction k with
    | zero => ext x i; simp
    | succ k ih => ext x i; simp [pow_succ', Module.End.mul_apply, ih]
  let projF (i : ι) : DeltaLayer p (LinearMap.piMap u) a →ₗ[K] DeltaLayer p (u i) a :=
    Submodule.mapQ _ _
      ((LinearMap.proj i).restrict (p := LinearMap.range ((LinearMap.piMap u ^ p - 1) ^ a))
        (q := LinearMap.range ((u i ^ p - 1) ^ a))
        (by rintro _ ⟨w, rfl⟩; rw [hpiD]; exact ⟨w i, rfl⟩))
      (by rintro ⟨_, _⟩ ⟨w, hw⟩; rw [hpiD] at hw; exact ⟨w i, congr_fun hw i⟩)
  let singleF (i : ι) : DeltaLayer p (u i) a →ₗ[K] DeltaLayer p (LinearMap.piMap u) a :=
    Submodule.mapQ _ _
      ((LinearMap.single K Q i).restrict (p := LinearMap.range ((u i ^ p - 1) ^ a))
        (q := LinearMap.range ((LinearMap.piMap u ^ p - 1) ^ a))
        (by
          rintro _ ⟨w, rfl⟩
          refine ⟨LinearMap.single K Q i w, ?_⟩
          rw [hpiD]; ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne hji]))
      (by
        rintro ⟨_, _⟩ ⟨w, hw⟩
        refine ⟨LinearMap.single K Q i w, ?_⟩
        rw [hpiD]; ext j
        by_cases hji : j = i
        · subst hji; simp [hw]
        · simp [Pi.single_eq_of_ne hji])
  let toF : DeltaLayer p (LinearMap.piMap u) a →ₗ[K] ∀ i, DeltaLayer p (u i) a :=
    LinearMap.pi projF
  let invF : (∀ i, DeltaLayer p (u i) a) →ₗ[K] DeltaLayer p (LinearMap.piMap u) a :=
    ∑ i : ι, (singleF i).comp (LinearMap.proj i)
  LinearEquiv.ofLinearMap toF invF
    (by
      apply LinearMap.ext
      intro f
      ext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.sum_apply,
        LinearMap.pi_apply, LinearMap.proj_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · induction f j using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk
              (⟨Pi.single j v.1 j, _⟩ : LinearMap.range ((u j ^ p - 1) ^ a)) =
            Submodule.Quotient.mk v
          simp only [Pi.single_eq_same]
      · intro i _ hij
        induction f i using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk _ = (0 : DeltaLayer p (u j) a)
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨0, ?_⟩
          simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ j) h)
    (by
      apply LinearMap.ext
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H v =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.sum_apply,
          LinearMap.pi_apply, LinearMap.proj_apply]
        have hterm : ∀ i : ι,
            singleF i (projF i (Submodule.Quotient.mk v)) =
            Submodule.mkQ _ (⟨LinearMap.single K Q i (v.1 i), by
              obtain ⟨w, hw⟩ := v.2
              have hw' : (LinearMap.piMap fun j ↦ (u j ^ p - 1) ^ a) w = v.1 := by
                simpa [hpiD] using hw
              refine ⟨LinearMap.single K Q i (w i), ?_⟩
              trans (LinearMap.piMap fun j ↦ (u j ^ p - 1) ^ a) (LinearMap.single K Q i (w i))
              · exact LinearMap.congr_fun (hpiD a) _
              · ext j
                by_cases hji : j = i
                · subst hji; simpa using congr_fun hw' j
                · simp [Pi.single_eq_of_ne hji]⟩ :
              LinearMap.range ((LinearMap.piMap u ^ p - 1) ^ a)) := fun i ↦ rfl
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← map_sum, Submodule.mkQ_apply]
        congr 1
        apply Subtype.ext
        ext j
        simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact absurd (Finset.mem_univ j) h)

theorem deltaLayerPiEquiv_map (p : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
    (u : ∀ i, Module.End K (Q i)) (a : ℕ) (z : DeltaLayer p (LinearMap.piMap u) a) :
    deltaLayerPiEquiv p u a (deltaLayerMap p (LinearMap.piMap u) a z) =
      LinearMap.piMap (fun i ↦ deltaLayerMap p (u i) a) (deltaLayerPiEquiv p u a z) := by
  induction z using Submodule.Quotient.induction_on with
  | H v => ext i; rfl

theorem blockCount_deltaLayerMap_piMap (p : ℕ) {ι : Type*} [Fintype ι] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [∀ i, FiniteDimensional K (Q i)]
    (u : ∀ i, Module.End K (Q i)) (a s : ℕ) :
    blockCount (deltaLayerMap p (LinearMap.piMap u) a) s =
      ∑ i, blockCount (deltaLayerMap p (u i) a) s := by
  classical
  rw [blockCount_conj' (deltaLayerMap p (LinearMap.piMap u) a)
      (LinearMap.piMap fun i ↦ deltaLayerMap p (u i) a)
      (deltaLayerPiEquiv p u a) (deltaLayerPiEquiv_map p u a) s,
    blockCount_piMap]

/-- Exact `Δ`-adic layer of a single Jordan block `J_m`:
`gr^a(J_m) ≅ J_{min(p, m - p * a)}` in characteristic `p`. -/
noncomputable def deltaLayerJordanBlockEquiv (p : ℕ) [Fact p.Prime] [CharP K p] (m a : ℕ) :
    DeltaLayer p (jordanBlock K m) a ≃ₗ[K] (Fin (min p (m - p * a)) → K) := by
  have hD : ∀ k, ((jordanBlock K m) ^ p - 1) ^ k = shift K m ^ (p * k) := fun k ↦ by
    have h1 := sub_one_pow_prime_pow p (jordanBlock K m) 1
    rw [pow_one, jordanBlock_sub_one] at h1
    rw [← h1, ← pow_mul]
  let d₁ := m - p * (a + 1)
  let d₂ := m - p * a
  have hd_eq : d₂ - d₁ = min p (m - p * a) := by
    have : p * (a + 1) = p * a + p := by ring
    dsimp [d₁, d₂]; omega
  have hd2m : d₂ ≤ m := Nat.sub_le _ _
  let proj : LinearMap.range (((jordanBlock K m) ^ p - 1) ^ a) →ₗ[K]
      (Fin (min p (m - p * a)) → K) :=
    { toFun := fun v i ↦ v.1 ⟨d₁ + i.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmem_a : ∀ v : Fin m → K,
      v ∈ LinearMap.range (((jordanBlock K m) ^ p - 1) ^ a) ↔ ∀ j : Fin m, d₂ ≤ j.1 → v j = 0 :=
    fun v ↦ by rw [hD a, mem_range_shift_pow_iff]
  have hmem_a1 : ∀ v : Fin m → K,
      v ∈ LinearMap.range (((jordanBlock K m) ^ p - 1) ^ (a + 1)) ↔
        ∀ j : Fin m, d₁ ≤ j.1 → v j = 0 :=
    fun v ↦ by rw [hD (a + 1), mem_range_shift_pow_iff]
  have hker : LinearMap.ker proj =
      (LinearMap.range (((jordanBlock K m) ^ p - 1) ^ (a + 1))).comap
        (LinearMap.range (((jordanBlock K m) ^ p - 1) ^ a)).subtype := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, hmem_a1]
    constructor
    · intro hv j hj
      by_cases hlt : j.1 < d₂
      · have h1 := congr_fun hv ⟨j.1 - d₁, by omega⟩
        have hfin : (⟨d₁ + (j.1 - d₁), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        simpa only [proj, LinearMap.coe_mk, AddHom.coe_mk, hfin, Pi.zero_apply] using h1
      · exact (hmem_a v.1).mp v.2 j (by omega)
    · intro hv
      funext i
      exact hv ⟨d₁ + i.1, by omega⟩ (by dsimp; omega)
  have hsurj : Function.Surjective proj := by
    intro w
    let v : Fin m → K := fun j ↦
      if h : d₁ ≤ j.1 ∧ j.1 < d₂ then w ⟨j.1 - d₁, by omega⟩ else 0
    have hv : v ∈ LinearMap.range (((jordanBlock K m) ^ p - 1) ^ a) := by
      rw [hmem_a]
      intro j hj
      have hnot : ¬ (d₁ ≤ j.1 ∧ j.1 < d₂) := by omega
      simp [v, hnot]
    refine ⟨⟨v, hv⟩, funext fun i ↦ ?_⟩
    have hc : d₁ ≤ d₁ + i.1 ∧ d₁ + i.1 < d₂ := by omega
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, v, hc, and_self, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective proj hsurj)

theorem deltaLayerJordanBlockEquiv_map (p : ℕ) [Fact p.Prime] [CharP K p] (m a : ℕ)
    (z : DeltaLayer p (jordanBlock K m) a) :
    deltaLayerJordanBlockEquiv p m a (deltaLayerMap p (jordanBlock K m) a z) =
      jordanBlock K (min p (m - p * a)) (deltaLayerJordanBlockEquiv p m a z) := by
  have hD : ((jordanBlock K m) ^ p - 1) ^ a = shift K m ^ (p * a) := by
    have h1 := sub_one_pow_prime_pow p (jordanBlock K m) 1
    rw [pow_one, jordanBlock_sub_one] at h1
    rw [← h1, ← pow_mul]
  let d₁ := m - p * (a + 1)
  let d₂ := m - p * a
  have hd_eq : d₂ - d₁ = min p (m - p * a) := by
    have : p * (a + 1) = p * a + p := by ring
    dsimp [d₁, d₂]; omega
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    funext i
    change jordanBlock K m v.1 ⟨d₁ + i.1, by omega⟩ =
      jordanBlock K (min p (m - p * a)) (fun j ↦ v.1 ⟨d₁ + j.1, by omega⟩) i
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift,
      LinearMap.pi_apply]
    congr 1
    by_cases hi : i.1 + 1 < min p (m - p * a)
    · have hlt : d₁ + i.1 + 1 < m := by omega
      simp only [hi, hlt, ↓reduceDIte, LinearMap.proj_apply]
      congr 1
    · simp only [hi, ↓reduceDIte]
      split_ifs with hlt
      · have hv : v.1 ∈ LinearMap.range (shift K m ^ (p * a)) := by simpa [hD] using v.2
        rw [mem_range_shift_pow_iff] at hv
        exact hv ⟨d₁ + i.1 + 1, hlt⟩ (by dsimp [d₂]; omega)
      · rfl

theorem blockCount_deltaLayerMap_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] (m a s : ℕ) :
    blockCount (deltaLayerMap p (jordanBlock K m) a) s =
      blockCount (jordanBlock K (min p (m - p * a))) s :=
  blockCount_conj' (deltaLayerMap p (jordanBlock K m) a) (jordanBlock K (min p (m - p * a)))
    (deltaLayerJordanBlockEquiv p m a) (deltaLayerJordanBlockEquiv_map p m a) s

/-- **Lemma R2.1 (`Δ`-adic Layer Criterion)** (`results/half-spin-oddp-adams-extend-r2.md` §2,
verified in `results/half-spin-oddp-adams-factcheck-extend-r2.md` row 1, `3bb4c16`):
for any unipotent operator `u` in characteristic `p`, any `a : ℕ`, and any `1 ≤ s ≤ p - 1`,
the multiplicity of `J_s` in `gr^a(M) = Δ^a M / Δ^(a + 1) M` equals the multiplicity of
`J_(p * a + s)` in `M`. -/
theorem deltaLayer_blockCount (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {u : Module.End K M} (hu : IsUnipotent u) (a : ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) :
    blockCount (deltaLayerMap p u a) s = blockCount u (p * a + s) := by
  obtain ⟨k, d, e, hpos, he, _⟩ := exists_piMap_jordanBlock hu
  rw [blockCount_deltaLayerMap_conj p e he a s,
    blockCount_deltaLayerMap_piMap p (fun j ↦ jordanBlock K (d j)) a s,
    blockCount_conj' u _ e he (p * a + s), blockCount_piMap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [blockCount_deltaLayerMap_jordanBlock p (d j) a s]
  set L := min p (d j - p * a)
  rw [blockCount_jordanBlock K (hpos j) (p * a + s)]
  by_cases hL0 : L = 0
  · rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) s]
    have hne : p * a + s ≠ d j := by dsimp [L] at hL0; omega
    simp [hne]
  · rw [blockCount_jordanBlock K (by omega : 0 < L) s]
    have hiff : s = L ↔ p * a + s = d j := by dsimp [L]; omega
    by_cases h : s = L
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mp h) hn)]
    · simp [h, mt hiff.mpr h]

/-- Corollary of Lemma R2.1: a unipotent operator `u` lies in `I_p` iff every `Δ`-adic layer
`gr^a(u)` is free over `K[C_p]` (has no block of size `1 ≤ s ≤ p - 1`). -/
theorem inIp_iff_deltaLayer_free (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K M]
    {u : Module.End K M} (hu : IsUnipotent u) :
    InIp p u ↔ ∀ a s, 1 ≤ s → s ≤ p - 1 → blockCount (deltaLayerMap p u a) s = 0 := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hIp a s hs1 hsp
    rw [deltaLayer_blockCount p hu a hs1 hsp]
    apply hIp
    intro hdvd
    have : p ∣ s := (Nat.dvd_add_right (dvd_mul_right p a)).mp hdvd
    have := Nat.le_of_dvd hs1 this
    omega
  · intro hfree m hm_ndvd
    let a := m / p
    let s := m % p
    have hm_eq : m = p * a + s := (Nat.div_add_mod m p).symm
    have hs_lt : s < p := Nat.mod_lt m hp.pos
    have hs1 : 1 ≤ s := by
      by_contra h0
      have : s = 0 := by omega
      exact hm_ndvd (by rw [hm_eq, this, add_zero]; exact dvd_mul_right p a)
    rw [hm_eq, ← deltaLayer_blockCount p hu a hs1 (by omega)]
    exact hfree a s hs1 (by omega)

end DeltaAdicLayers

/-! ### 8. Shared Linear-Algebra, Unipotence, and Zero-Differential Layer Utilities -/

section SharedUtilities

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Conjugating `(f - 1) ^ k` along a linear equivalence. -/
lemma pow_sub_one_conj (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N}
    (he : ∀ x, e (f x) = g (e x)) :
    ∀ (k : ℕ) (x : M), e (((f - 1) ^ k) x) = ((g - 1) ^ k) (e x) := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [pow_succ' (f - 1), pow_succ' (g - 1), Module.End.mul_apply, Module.End.mul_apply]
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, he, ih]

/-- Unipotence transfers backwards along a linear equivalence. -/
lemma isUnipotent_of_conj (e : M ≃ₗ[K] N) {f : Module.End K M} {g : Module.End K N}
    (he : ∀ x, e (f x) = g (e x)) (hg : IsUnipotent g) : IsUnipotent f := by
  obtain ⟨k, hk⟩ := hg
  refine ⟨k, ?_⟩
  apply LinearMap.ext; intro x
  apply e.injective
  rw [pow_sub_one_conj e he k x, hk, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Every unipotent endomorphism is a unit (explicit geometric-series inverse). -/
lemma isUnit_of_isUnipotent {f : Module.End K M} (hf : IsUnipotent f) : IsUnit f := by
  rcases hf with ⟨k, hk⟩
  let g : Module.End K M := ∑ t ∈ Finset.range k, (-(f - 1)) ^ t
  have hneg : (-(f - 1)) ^ k = 0 := by rw [neg_pow, hk, mul_zero]
  have hgl : g * f = 1 := by
    have h := geom_sum_mul (-(f - 1)) k
    rw [hneg, zero_sub] at h
    have h1 : g * f = -(g * (-(f - 1) - 1)) := by
      rw [← mul_neg]; congr 1; abel
    rw [h1, h, neg_neg]
  have hgr : f * g = 1 := by
    have h := mul_geom_sum (-(f - 1)) k
    rw [hneg, zero_sub] at h
    have h1 : f * g = -((-(f - 1) - 1) * g) := by
      rw [← neg_mul]; congr 1; abel
    rw [h1, h, neg_neg]
  exact ⟨⟨f, g, hgr, hgl⟩, rfl⟩

/-- The inverse of a unipotent linear automorphism is unipotent. -/
lemma isUnipotent_inv (gE : M ≃ₗ[K] M) (hg : IsUnipotent gE.toLinearMap) :
    IsUnipotent gE.symm.toLinearMap := by
  obtain ⟨r, hr⟩ := hg
  refine ⟨r, ?_⟩
  have hsub : gE.symm.toLinearMap - 1 = (-gE.symm.toLinearMap) * (gE.toLinearMap - 1) := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
      LinearMap.neg_apply, LinearEquiv.coe_coe]
    rw [map_sub, gE.symm_apply_apply]
    abel
  have hcomm : Commute (-gE.symm.toLinearMap) (gE.toLinearMap - 1) := by
    apply LinearMap.ext; intro x
    simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sub_apply,
      Module.End.one_apply, LinearEquiv.coe_coe, map_sub, map_neg]
    rw [gE.symm_apply_apply, gE.apply_symm_apply]
    abel
  rw [hsub, hcomm.mul_pow, hr, mul_zero]

/-- `(jordanBlock K m - 1) ^ p = 0` whenever `m ≤ p`. -/
lemma jordanBlock_sub_one_pow_eq_zero {m p : ℕ} (hmp : m ≤ p) :
    (jordanBlock K m - 1) ^ p = 0 := by
  rw [jordanBlock_sub_one]
  exact shift_pow_eq_zero_of_le K hmp

/-- Powers of `LinearMap.prodMap` act componentwise. -/
lemma prodMap_pow_eq (f : Module.End K M) (g : Module.End K N) (k : ℕ) :
    LinearMap.prodMap f g ^ k = LinearMap.prodMap (f ^ k) (g ^ k) := by
  induction k with
  | zero => apply LinearMap.ext; rintro ⟨x, y⟩; rfl
  | succ k ih =>
    apply LinearMap.ext; rintro ⟨x, y⟩
    rw [pow_succ', pow_succ', pow_succ', Module.End.mul_apply, ih]
    rfl

/-- `(LinearMap.prodMap f g - 1) ^ k = 0` when `(f - 1) ^ k = 0` and `(g - 1) ^ k = 0`. -/
lemma prodMap_sub_one_pow_eq_zero {f : Module.End K M} {g : Module.End K N} (k : ℕ)
    (hf : (f - 1) ^ k = 0) (hg : (g - 1) ^ k = 0) :
    (LinearMap.prodMap f g - 1) ^ k = 0 := by
  have hsub : LinearMap.prodMap f g - 1 = LinearMap.prodMap (f - 1) (g - 1) := by
    apply LinearMap.ext; rintro ⟨x, y⟩; simp
  rw [hsub, prodMap_pow_eq, hf, hg]
  apply LinearMap.ext; rintro ⟨x, y⟩; simp

/-- Jordan block counts add over complementary `f`-invariant submodules. -/
lemma blockCount_add_of_isCompl [FiniteDimensional K M]
    {f : Module.End K M} {W₁ W₂ : Submodule K M} (hc : IsCompl W₁ W₂)
    (h1 : W₁.map f ≤ W₁) (h2 : W₂.map f ≤ W₂) (d : ℕ) :
    blockCount f d =
      blockCount (f.restrict (fun x hx ↦ h1 ⟨x, hx, rfl⟩)) d +
      blockCount (f.restrict (fun x hx ↦ h2 ⟨x, hx, rfl⟩)) d := by
  let e : (W₁ × W₂) ≃ₗ[K] M := Submodule.prodEquivOfIsCompl W₁ W₂ hc
  let f1 := f.restrict (fun x hx ↦ h1 ⟨x, hx, rfl⟩)
  let f2 := f.restrict (fun x hx ↦ h2 ⟨x, hx, rfl⟩)
  have hconj : ∀ p : W₁ × W₂, e (LinearMap.prodMap f1 f2 p) = f (e p) := fun p ↦ by
    simp [e, f1, f2, Submodule.coe_prodEquivOfIsCompl']
  rw [← blockCount_conj' (LinearMap.prodMap f1 f2) f e hconj d]
  exact blockCount_prodMap f1 f2 d

/-- An invertible endomorphism and its inverse have identical Jordan block counts. -/
lemma blockCount_inv_eq [FiniteDimensional K M] (gE : M ≃ₗ[K] M) (m : ℕ) :
    blockCount gE.symm.toLinearMap m = blockCount gE.toLinearMap m := by
  have hrank : ∀ r, rankSeq gE.symm.toLinearMap r = rankSeq gE.toLinearMap r := fun r ↦ by
    rw [rankSeq, rankSeq]
    have hsub : gE.symm.toLinearMap - 1 = (-gE.symm.toLinearMap) * (gE.toLinearMap - 1) := by
      apply LinearMap.ext; intro x
      simp only [LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
        LinearMap.neg_apply, LinearEquiv.coe_coe]
      rw [map_sub, gE.symm_apply_apply]
      abel
    have hcomm : Commute (-gE.symm.toLinearMap) (gE.toLinearMap - 1) := by
      apply LinearMap.ext; intro x
      simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sub_apply,
        Module.End.one_apply, LinearEquiv.coe_coe, map_sub, map_neg]
      rw [gE.symm_apply_apply, gE.apply_symm_apply]
      abel
    rw [hsub, hcomm.mul_pow]
    have hbij : Function.Bijective ((-gE.symm.toLinearMap) ^ r) := by
      induction r with
      | zero => exact Function.bijective_id
      | succ r ih =>
        rw [pow_succ']
        have hneg : Function.Bijective (-gE.symm.toLinearMap) := by
          have : ⇑(-gE.symm.toLinearMap) = (fun x ↦ -x) ∘ ⇑gE.symm := rfl
          rw [this]
          exact neg_involutive.bijective.comp gE.symm.bijective
        exact hneg.comp ih
    let eu : M ≃ₗ[K] M := LinearEquiv.ofBijective ((-gE.symm.toLinearMap) ^ r) hbij
    have hrange : LinearMap.range (((-gE.symm.toLinearMap) ^ r) * (gE.toLinearMap - 1) ^ r) =
        (LinearMap.range ((gE.toLinearMap - 1) ^ r)).map eu.toLinearMap := by
      ext v
      simp only [LinearMap.mem_range, Module.End.mul_apply, Submodule.mem_map,
        LinearEquiv.coe_coe, eu, LinearEquiv.ofBijective_apply]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨((gE.toLinearMap - 1) ^ r) x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    rw [hrange, LinearEquiv.finrank_map_eq]
  simp only [blockCount, hrank]

/-- The contragredient `(g⁻¹)*` of an invertible endomorphism has the same Jordan block counts
as `g`. -/
lemma blockCount_dual_inv_eq [FiniteDimensional K M] (gE : M ≃ₗ[K] M) (m : ℕ) :
    blockCount (Module.Dual.transpose (R := K) gE.symm.toLinearMap) m =
      blockCount gE.toLinearMap m := by
  rw [← blockCount_inv_eq gE m]
  exact blockCount_dualMap gE.symm.toLinearMap m

/-- Any unipotent endomorphism on a space of `finrank ≤ 1` equals `1`. -/
lemma eq_one_of_isUnipotent_of_finrank_le_one [FiniteDimensional K M]
    {u : Module.End K M} (hu : IsUnipotent u) (hdim : finrank K M ≤ 1) : u = 1 := by
  by_cases h0 : finrank K M = 0
  · have : Subsingleton M := Module.finrank_zero_iff.mp h0
    apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
  · have h1 : finrank K M = 1 := by omega
    have hsum : blockCount u 1 = 1 := by
      have hbc := finrank_eq_sum_blockCount_of_isUnipotent hu
      rw [h1] at hbc
      have hIcc : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc, Finset.sum_singleton, one_mul] at hbc
      exact hbc.symm
    have hker : finrank K (LinearMap.ker (u - 1)) = 1 := by
      have hbl := finrank_bottomLayer_eq_blockCount u le_rfl
      have hle : finrank K (LinearMap.ker (u - 1)) ≤ 1 := by
        rw [← h1]; exact Submodule.finrank_le _
      have hge : 1 ≤ finrank K (LinearMap.ker (u - 1)) := by
        have h1' : finrank K (BottomLayer (u - 1) 1) = 1 := by rw [hbl, hsum]
        have hq : finrank K (BottomLayer (u - 1) 1) ≤ finrank K (layerNum (u - 1) 1) :=
          Submodule.finrank_quotient_le _
        have hln : layerNum (u - 1) 1 ≤ LinearMap.ker (u - 1) := fun _ hx ↦ hx.1
        have h2 := Submodule.finrank_mono hln
        omega
      omega
    have htop : LinearMap.ker (u - 1) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hker, h1])
    apply LinearMap.ext; intro x
    have hx : x ∈ LinearMap.ker (u - 1) := htop ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hx)

/-- `sdim p f = 0` on any subsingleton module. -/
lemma sdim_eq_zero_of_subsingleton [FiniteDimensional K M] (hsub : Subsingleton M)
    (p : ℕ) (f : Module.End K M) : sdim p f = 0 := by
  rw [sdim, (Module.finrank_zero_iff (R := K) (M := M)).mpr hsub]
  simp

/-- Canonical equivalence `BottomLayer (0 : End K M) 1 ≃ₗ[K] M`. -/
def bottomLayerZeroOneEquiv : BottomLayer (0 : Module.End K M) 1 ≃ₗ[K] M :=
  have hnum : layerNum (0 : Module.End K M) 1 = ⊤ := by
    dsimp [layerNum]
    rw [LinearMap.ker_zero, pow_zero]
    change ⊤ ⊓ LinearMap.range (LinearMap.id : M →ₗ[K] M) = ⊤
    rw [LinearMap.range_id, top_inf_eq]
  have hden : layerDen (0 : Module.End K M) 1 = ⊥ := by
    ext v
    change v.1 ∈ LinearMap.ker (0 : Module.End K M) ⊓ LinearMap.range (0 ^ 1) ↔ v = 0
    rw [pow_one, LinearMap.range_zero, inf_bot_eq, Submodule.mem_bot, ← Submodule.coe_eq_zero]
  (Submodule.quotEquivOfEq _ _ hden).trans
    ((Submodule.quotEquivOfEqBot _ rfl).trans
      ((LinearEquiv.ofEq _ _ hnum).trans Submodule.topEquiv))

/-- `bottomLayerZeroOneEquiv` intertwines `bottomLayerMap 0 f _ 1` with `f`. -/
lemma bottomLayerZeroOneEquiv_map (f : Module.End K M) (hcomm : Commute (0 : Module.End K M) f)
    (z : BottomLayer (0 : Module.End K M) 1) :
    bottomLayerZeroOneEquiv (bottomLayerMap (0 : Module.End K M) f hcomm 1 z) =
      f (bottomLayerZeroOneEquiv z) := by
  induction z using Submodule.Quotient.induction_on with
  | H v => rfl

/-- All higher layers `BottomLayer 0 k` (`2 ≤ k`) vanish. -/
lemma blockCount_bottomLayerMap_zero_of_two_le (f : Module.End K M)
    (hcomm : Commute (0 : Module.End K M) f) {k : ℕ} (hk2 : 2 ≤ k) (d : ℕ) :
    blockCount (bottomLayerMap (0 : Module.End K M) f hcomm k) d = 0 := by
  have hnum : layerNum (0 : Module.End K M) k = ⊥ := by
    dsimp [layerNum]
    rw [zero_pow (by omega : k - 1 ≠ 0), LinearMap.range_zero, inf_bot_eq]
  have : Subsingleton (BottomLayer (0 : Module.End K M) k) := by
    refine ⟨fun x y ↦ ?_⟩
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      induction y using Submodule.Quotient.induction_on with
      | H w =>
        have hv : v = 0 := Subtype.ext (by simpa [hnum] using v.2)
        have hw : w = 0 := Subtype.ext (by simpa [hnum] using w.2)
        rw [hv, hw]
  exact blockCount_of_subsingleton _ d

/-- If `(ι, π)` is a `(D, x)`-equivariant retraction (`π ∘ ι = id`), then every `BottomLayer`
Jordan block count of `M` is bounded above by that of `N`. -/
lemma blockCount_bottomLayerMap_of_retract [FiniteDimensional K M] [FiniteDimensional K N]
    {DM xM : Module.End K M} {DN xN : Module.End K N}
    (hM : Commute DM xM) (hN : Commute DN xN)
    (ι : M →ₗ[K] N) (π : N →ₗ[K] M) (hπι : π.comp ι = LinearMap.id)
    (hιD : ∀ v, ι (DM v) = DN (ι v)) (hπD : ∀ w, π (DN w) = DM (π w))
    (hιx : ∀ v, ι (xM v) = xN (ι v)) (hπx : ∀ w, π (xN w) = xM (π w))
    (c' d : ℕ) :
    blockCount (bottomLayerMap DM xM hM c') d ≤ blockCount (bottomLayerMap DN xN hN c') d := by
  let ιL : BottomLayer DM c' →ₗ[K] BottomLayer DN c' := bottomLayerHom DM DN ι hιD c'
  let πL : BottomLayer DN c' →ₗ[K] BottomLayer DM c' := bottomLayerHom DN DM π hπD c'
  have hπιL : πL.comp ιL = LinearMap.id := by
    apply LinearMap.ext; intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, ιL, πL, bottomLayerHom_mkQ]
    congr 1; apply Subtype.ext
    exact LinearMap.congr_fun hπι v
  have hιL_x : ∀ z, ιL (bottomLayerMap DM xM hM c' z) = bottomLayerMap DN xN hN c' (ιL z) := by
    intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hv⟩, rfl⟩
    simp only [ιL, bottomLayerHom_mkQ, bottomLayerMap_mkQ]
    congr 1; exact Subtype.ext (hιx v)
  have hπL_x : ∀ w, πL (bottomLayerMap DN xN hN c' w) = bottomLayerMap DM xM hM c' (πL w) := by
    intro w
    rcases Submodule.Quotient.mk_surjective _ w with ⟨⟨v, hv⟩, rfl⟩
    simp only [πL, bottomLayerHom_mkQ, bottomLayerMap_mkQ]
    congr 1; exact Subtype.ext (hπx v)
  let Kker := LinearMap.ker πL
  have hker_inv : ∀ w ∈ Kker, bottomLayerMap DN xN hN c' w ∈ Kker := fun w hw ↦ by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hπL_x, hw, map_zero]
  let fKer : Module.End K Kker := (bottomLayerMap DN xN hN c').restrict hker_inv
  have hπιL_app : ∀ z, πL (ιL z) = z := fun z ↦ LinearMap.congr_fun hπιL z
  let eSplit : (BottomLayer DM c' × Kker) ≃ₗ[K] BottomLayer DN c' :=
    LinearEquiv.ofBijective (ιL.coprod Kker.subtype)
      ⟨fun ⟨z₁, k₁⟩ ⟨z₂, k₂⟩ hab ↦ by
          change ιL z₁ + k₁.1 = ιL z₂ + k₂.1 at hab
          have hz : z₁ = z₂ := by
            have h := congrArg πL hab
            rw [map_add, map_add, hπιL_app, hπιL_app, LinearMap.mem_ker.mp k₁.2,
              LinearMap.mem_ker.mp k₂.2, add_zero, add_zero] at h
            exact h
          subst hz
          exact Prod.ext rfl (Subtype.ext (add_left_cancel hab)),
        fun w ↦ by
          have hk : w - ιL (πL w) ∈ Kker := by
            rw [LinearMap.mem_ker, map_sub, hπιL_app, sub_self]
          exact ⟨(πL w, ⟨w - ιL (πL w), hk⟩), by
            change ιL (πL w) + (w - ιL (πL w)) = w; abel⟩⟩
  have heSplit_x : ∀ p0 : BottomLayer DM c' × Kker,
      eSplit (LinearMap.prodMap (bottomLayerMap DM xM hM c') fKer p0) =
        bottomLayerMap DN xN hN c' (eSplit p0) := by
    rintro ⟨z, ⟨k, hk⟩⟩
    change ιL (bottomLayerMap DM xM hM c' z) + bottomLayerMap DN xN hN c' k =
      bottomLayerMap DN xN hN c' (ιL z + k)
    rw [map_add, hιL_x]
  have hbc := blockCount_conj' _ _ eSplit heSplit_x d
  rw [blockCount_prodMap] at hbc
  omega

end SharedUtilities

end OddPJordan
