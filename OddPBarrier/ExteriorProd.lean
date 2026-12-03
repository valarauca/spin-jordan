module

public import OddPBarrier.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.TensorProduct.Pi

set_option linter.style.header false

/-!
# Exterior powers of direct sums, Jordan conjugacy, and the `I_p` tensor ideal

Shared structural machinery used by the semisimplification (`B1`, `B10`, `B13`),
restriction (`B4`, Prop. 6.1), and parity-equivalence (`B-O1`) barriers:

* **Conjugacy from `blockCount`** (`exists_linearEquiv_of_blockCount_eq`): two unipotent
  endomorphisms with the same `blockCount` are conjugate (via `SpinJordan.exists_blockCount_eq_card`
  from `SpinJordan/Bridge/KrullSchmidt.lean`).
* **Jordan block extraction** (`exists_prodMap_jordanBlock_of_blockCount_pos`): any unipotent
  operator with `0 < blockCount f d` splits off a `jordanBlock K d` direct summand.
* **Tensor product invariance & distributivity**: `blockCount_tensor_congr`,
  `blockCount_tensor_piMap_left`, `blockCount_tensor_piMap_right`,
  `blockCount_tensor_prodMap_left`, `blockCount_tensor_prodMap_right`.
* **Exterior powers of direct sums** (`extProdEquiv`, `blockCount_extMap_prodMap`,
  `blockCount_extEven_prodMap`, `blockCount_extOdd_prodMap`,
  `blockCount_extEven_prodMap_eq_extOdd_of_odd_finrank`).
* **Cyclic shifts & char-`p` tensor ideal** (`cyclicShift`,
  `exists_linearEquiv_jordanBlock_cyclicShift`, `inIp_tensor_jordanBlock_prime`,
  `blockCount_tensor_jordanBlock_prime`).
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan Polynomial MulOpposite
open scoped TensorProduct DirectSum

section ConjugacyAndTensor

variable {K M N M' N' : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']

private lemma cyc_cast_add {n a b : ℕ} (h : a = b) (u v : cyc K n a) :
    (h ▸ (u + v) : cyc K n b) = (h ▸ u : cyc K n b) + (h ▸ v : cyc K n b) := by
  subst h; rfl

private lemma cyc_cast_smul {n a b : ℕ} (h : a = b) (c : K) (u : cyc K n a) :
    (h ▸ (c • u) : cyc K n b) = c • (h ▸ u : cyc K n b) := by
  subst h; rfl

private lemma cyc_cast_eq_of_eq {ι : Type*} {n : ℕ} (a : ι → ℕ) {i j : ι} {m : ℕ}
    (hij : i = j) (h1 : a i = m) (h2 : m = a j) (v : ∀ k, cyc K n (a k)) :
    (h2 ▸ (h1 ▸ v i : cyc K n m) : cyc K n (a j)) = v j := by
  subst hij; subst h1; rfl

private lemma smul_cyc_cast {n a b : ℕ} (h : a = b) (r : (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ)
    (x : cyc K n a) :
    r • (h ▸ x : cyc K n b) = h ▸ (r • x) := by
  subst h; rfl

/-- Two unipotent endomorphisms on finite-dimensional spaces over `K` with identical `blockCount`
are conjugate. -/
theorem exists_linearEquiv_of_blockCount_eq [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g)
    (hbc : ∀ d, blockCount f d = blockCount g d) :
    ∃ e : M ≃ₗ[K] N, ∀ x, e (f x) = g (e x) := by
  classical
  set n := max (finrank K M) (finrank K N)
  have hfn : (f - 1) ^ n = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_left (finrank K M) (finrank K N))
    change (f - 1) ^ max (finrank K M) (finrank K N) = 0
    rw [ht, pow_add, sub_one_pow_finrank_of_isUnipotent hf, zero_mul]
  have hgn : (g - 1) ^ n = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_right (finrank K M) (finrank K N))
    change (g - 1) ^ max (finrank K M) (finrank K N) = 0
    rw [ht, pow_add, sub_one_pow_finrank_of_isUnipotent hg, zero_mul]
  obtain ⟨k₁, a, e₁, ha, hfe₁, hc₁⟩ := exists_blockCount_eq_card f hfn
  obtain ⟨k₂, b, e₂, hb, hge₂, hc₂⟩ := exists_blockCount_eq_card g hgn
  have hcard : ∀ d : ℕ, Fintype.card {j : Fin k₁ // a j = d} =
      Fintype.card {j : Fin k₂ // b j = d} := fun d ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hd : d = 0
    · subst hd
      have h1 : Finset.univ.filter (fun j : Fin k₁ ↦ a j = 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ (ha j).1.ne'
      have h2 : Finset.univ.filter (fun j : Fin k₂ ↦ b j = 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ (hb j).1.ne'
      simp [h1, h2]
    · rw [← hc₁ d (Nat.pos_of_ne_zero hd), ← hc₂ d (Nat.pos_of_ne_zero hd), hbc d]
  let φ : ∀ d : ℕ, {j : Fin k₁ // a j = d} ≃ {j : Fin k₂ // b j = d} :=
    fun d ↦ Fintype.equivOfCardEq (hcard d)
  let σ : Fin k₁ ≃ Fin k₂ :=
    (Equiv.sigmaFiberEquiv a).symm.trans
      ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv b))
  have hσ : ∀ j : Fin k₁, b (σ j) = a j := fun j ↦ (φ (a j) ⟨j, rfl⟩).2
  have hσ' : ∀ j : Fin k₂, a (σ.symm j) = b j := fun j ↦ by
    simpa [Equiv.apply_symm_apply] using (hσ (σ.symm j)).symm
  let e₁' : M ≃ₗ[K] ∀ j, cyc K n (a j) :=
    e₁.trans (DirectSum.linearEquivFunOnFintype K _ _)
  let e₂' : N ≃ₗ[K] ∀ j, cyc K n (b j) :=
    e₂.trans (DirectSum.linearEquivFunOnFintype K _ _)
  let ψ : (∀ j, cyc K n (a j)) ≃ₗ[K] (∀ j, cyc K n (b j)) :=
    { toFun := fun v j ↦ (hσ' j) ▸ v (σ.symm j)
      map_add' := fun u v ↦ funext fun j ↦ cyc_cast_add (hσ' j) (u (σ.symm j)) (v (σ.symm j))
      map_smul' := fun c v ↦ funext fun j ↦ cyc_cast_smul (hσ' j) c (v (σ.symm j))
      invFun := fun v j ↦ (hσ j) ▸ v (σ j)
      left_inv := fun v ↦ funext fun j ↦
        cyc_cast_eq_of_eq a (σ.symm_apply_apply j) (hσ' (σ j)) (hσ j) v
      right_inv := fun v ↦ funext fun j ↦
        cyc_cast_eq_of_eq b (σ.apply_symm_apply j) (hσ (σ.symm j)) (hσ' j) v }
  let e : M ≃ₗ[K] N := e₁'.trans (ψ.trans e₂'.symm)
  refine ⟨e, fun x ↦ ?_⟩
  have hsub : e ((f - 1) x) = (g - 1) (e x) := by
    apply e₂'.injective
    have he₁' : ∀ m j, e₁' ((f - 1) m) j = op (AdjoinRoot.root (X ^ n : K[X])) • e₁' m j :=
      fun m j ↦ by
        simp only [e₁', LinearEquiv.trans_apply, DirectSum.linearEquivFunOnFintype_apply, hfe₁ m]
        rfl
    have he₂' : ∀ m j, e₂' ((g - 1) m) j = op (AdjoinRoot.root (X ^ n : K[X])) • e₂' m j :=
      fun m j ↦ by
        simp only [e₂', LinearEquiv.trans_apply, DirectSum.linearEquivFunOnFintype_apply, hge₂ m]
        rfl
    funext j
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [he₂', LinearEquiv.apply_symm_apply]
    change (hσ' j) ▸ e₁' ((f - 1) x) (σ.symm j) =
      op (AdjoinRoot.root (X ^ n : K[X])) • ((hσ' j) ▸ e₁' x (σ.symm j))
    rw [he₁', smul_cyc_cast]
  have hlin : e (f x) - e x = g (e x) - e x := by
    simpa [LinearMap.sub_apply, map_sub] using hsub
  exact sub_left_inj.mp hlin

/-- Tensor product of conjugate endomorphisms has the same `blockCount`. -/
theorem blockCount_tensor_conj [FiniteDimensional K M] [FiniteDimensional K N]
    [FiniteDimensional K M'] [FiniteDimensional K N']
    {f : Module.End K M} {f' : Module.End K M'} {g : Module.End K N} {g' : Module.End K N'}
    (ef : M ≃ₗ[K] M') (eg : N ≃ₗ[K] N')
    (hf : ∀ x, ef (f x) = f' (ef x)) (hg : ∀ y, eg (g y) = g' (eg y)) (d : ℕ) :
    blockCount (TensorProduct.map f g) d = blockCount (TensorProduct.map f' g') d := by
  refine blockCount_conj' (TensorProduct.map f g) (TensorProduct.map f' g')
    (TensorProduct.congr ef eg) (fun z ↦ ?_) d
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [hf x, hg y]
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- `blockCount` of a tensor product of unipotent operators depends only on the `blockCount`s of
its two factors. -/
theorem blockCount_tensor_congr [FiniteDimensional K M] [FiniteDimensional K N]
    [FiniteDimensional K M'] [FiniteDimensional K N']
    {f : Module.End K M} {f' : Module.End K M'} {g : Module.End K N} {g' : Module.End K N'}
    (hf : IsUnipotent f) (hf' : IsUnipotent f') (hg : IsUnipotent g) (hg' : IsUnipotent g')
    (hbf : ∀ d, blockCount f d = blockCount f' d)
    (hbg : ∀ d, blockCount g d = blockCount g' d) (d : ℕ) :
    blockCount (TensorProduct.map f g) d = blockCount (TensorProduct.map f' g') d := by
  obtain ⟨ef, hef⟩ := exists_linearEquiv_of_blockCount_eq hf hf' hbf
  obtain ⟨eg, heg⟩ := exists_linearEquiv_of_blockCount_eq hg hg' hbg
  exact blockCount_tensor_conj ef eg hef heg d

/-- `blockCount` of `f ⊗ g` is symmetric in `f` and `g`. -/
theorem blockCount_tensor_comm [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (d : ℕ) :
    blockCount (TensorProduct.map f g) d = blockCount (TensorProduct.map g f) d := by
  refine blockCount_conj' (TensorProduct.map f g) (TensorProduct.map g f)
    (TensorProduct.comm K M N) (fun z ↦ ?_) d
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- `f ⊗ 1_K` has the same `blockCount` as `f`. -/
theorem blockCount_tensor_one_right [FiniteDimensional K M] (f : Module.End K M) (d : ℕ) :
    blockCount (TensorProduct.map f (1 : Module.End K K)) d = blockCount f d := by
  refine blockCount_conj' (TensorProduct.map f (1 : Module.End K K)) f
    (TensorProduct.rid K M) (fun z ↦ ?_) d
  induction z using TensorProduct.inductionOn with
  | tmul x c => simp
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- `1_K ⊗ g` has the same `blockCount` as `g`. -/
theorem blockCount_tensor_one_left [FiniteDimensional K N] (g : Module.End K N) (d : ℕ) :
    blockCount (TensorProduct.map (1 : Module.End K K) g) d = blockCount g d := by
  rw [blockCount_tensor_comm, blockCount_tensor_one_right]

/-- `blockCount` of `f ⊗ (piMap g)` distributes as a sum over the index type. -/
theorem blockCount_tensor_piMap_right {ι : Type*} [Fintype ι] {P : ι → Type*}
    [FiniteDimensional K M]
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    (f : Module.End K M) (g : ∀ i, Module.End K (P i)) (d : ℕ) :
    blockCount (TensorProduct.map f (LinearMap.piMap g)) d =
      ∑ i, blockCount (TensorProduct.map f (g i)) d := by
  classical
  rw [← blockCount_piMap (fun i ↦ TensorProduct.map f (g i)) d]
  refine blockCount_conj' (TensorProduct.map f (LinearMap.piMap g))
    (LinearMap.piMap fun i ↦ TensorProduct.map f (g i))
    (TensorProduct.piRight K K M P) (fun z ↦ ?_) d
  induction z using TensorProduct.inductionOn with
  | tmul x v =>
    funext i
    simp [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- `blockCount` of `(piMap f) ⊗ g` distributes as a sum over the index type. -/
theorem blockCount_tensor_piMap_left {ι : Type*} [Fintype ι] {P : ι → Type*}
    [FiniteDimensional K N]
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [∀ i, FiniteDimensional K (P i)]
    (f : ∀ i, Module.End K (P i)) (g : Module.End K N) (d : ℕ) :
    blockCount (TensorProduct.map (LinearMap.piMap f) g) d =
      ∑ i, blockCount (TensorProduct.map (f i) g) d := by
  rw [blockCount_tensor_comm, blockCount_tensor_piMap_right]
  refine Finset.sum_congr rfl fun i _ ↦ blockCount_tensor_comm g (f i) d

/-- `blockCount` of `f ⊗ (g₁ ⊕ g₂)` is `blockCount (f ⊗ g₁) + blockCount (f ⊗ g₂)`. -/
theorem blockCount_tensor_prodMap_right [FiniteDimensional K M]
    [FiniteDimensional K N] [FiniteDimensional K N']
    (f : Module.End K M) (g₁ : Module.End K N) (g₂ : Module.End K N') (d : ℕ) :
    blockCount (TensorProduct.map f (LinearMap.prodMap g₁ g₂)) d =
      blockCount (TensorProduct.map f g₁) d + blockCount (TensorProduct.map f g₂) d := by
  rw [← blockCount_prodMap (TensorProduct.map f g₁) (TensorProduct.map f g₂) d]
  let eqv : M ⊗[K] (N × N') ≃ₗ[K] (M ⊗[K] N) × (M ⊗[K] N') :=
    LinearEquiv.ofLinearMap
      (TensorProduct.map LinearMap.id (LinearMap.fst K N N') |>.prod
        (TensorProduct.map LinearMap.id (LinearMap.snd K N N')))
      (LinearMap.coprod
        (TensorProduct.map LinearMap.id (LinearMap.inl K N N'))
        (TensorProduct.map LinearMap.id (LinearMap.inr K N N')))
      (LinearMap.ext fun p ↦ by
        have h11 : ∀ z₁ : M ⊗[K] N,
            TensorProduct.map (LinearMap.id : M →ₗ[K] M) (LinearMap.fst K N N')
              (TensorProduct.map LinearMap.id (LinearMap.inl K N N') z₁) = z₁ := fun z₁ ↦ by
          induction z₁ using TensorProduct.inductionOn with
          | tmul x y => simp
          | add a b ha hb => rw [map_add, map_add, ha, hb]
        have h12 : ∀ z₂ : M ⊗[K] N',
            TensorProduct.map (LinearMap.id : M →ₗ[K] M) (LinearMap.fst K N N')
              (TensorProduct.map LinearMap.id (LinearMap.inr K N N') z₂) = 0 := fun z₂ ↦ by
          induction z₂ using TensorProduct.inductionOn with
          | tmul x y => simp
          | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
        have h21 : ∀ z₁ : M ⊗[K] N,
            TensorProduct.map (LinearMap.id : M →ₗ[K] M) (LinearMap.snd K N N')
              (TensorProduct.map LinearMap.id (LinearMap.inl K N N') z₁) = 0 := fun z₁ ↦ by
          induction z₁ using TensorProduct.inductionOn with
          | tmul x y => simp
          | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
        have h22 : ∀ z₂ : M ⊗[K] N',
            TensorProduct.map (LinearMap.id : M →ₗ[K] M) (LinearMap.snd K N N')
              (TensorProduct.map LinearMap.id (LinearMap.inr K N N') z₂) = z₂ := fun z₂ ↦ by
          induction z₂ using TensorProduct.inductionOn with
          | tmul x y => simp
          | add a b ha hb => rw [map_add, map_add, ha, hb]
        rcases p with ⟨z₁, z₂⟩
        refine Prod.ext ?_ ?_
        · change TensorProduct.map (LinearMap.id : M →ₗ[K] M) (LinearMap.fst K N N')
            (TensorProduct.map LinearMap.id (LinearMap.inl K N N') z₁ +
              TensorProduct.map LinearMap.id (LinearMap.inr K N N') z₂) = z₁
          rw [map_add, h11, h12, add_zero]
        · change TensorProduct.map (LinearMap.id : M →ₗ[K] M) (LinearMap.snd K N N')
            (TensorProduct.map LinearMap.id (LinearMap.inl K N N') z₁ +
              TensorProduct.map LinearMap.id (LinearMap.inr K N N') z₂) = z₂
          rw [map_add, h21, h22, zero_add])
      (TensorProduct.ext' fun x y ↦ by
        simp [← TensorProduct.tmul_add])
  refine blockCount_conj' (TensorProduct.map f (LinearMap.prodMap g₁ g₂))
    (LinearMap.prodMap (TensorProduct.map f g₁) (TensorProduct.map f g₂)) eqv (fun z ↦ ?_) d
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [eqv]
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- `blockCount` of `(f₁ ⊕ f₂) ⊗ g` is `blockCount (f₁ ⊗ g) + blockCount (f₂ ⊗ g)`. -/
theorem blockCount_tensor_prodMap_left [FiniteDimensional K M] [FiniteDimensional K M']
    [FiniteDimensional K N]
    (f₁ : Module.End K M) (f₂ : Module.End K M') (g : Module.End K N) (d : ℕ) :
    blockCount (TensorProduct.map (LinearMap.prodMap f₁ f₂) g) d =
      blockCount (TensorProduct.map f₁ g) d + blockCount (TensorProduct.map f₂ g) d := by
  rw [blockCount_tensor_comm, blockCount_tensor_prodMap_right,
    blockCount_tensor_comm g f₁, blockCount_tensor_comm g f₂]

omit [AddCommGroup M] [Module K M] in
private lemma piMap_jordanBlock_isUnipotent {ι : Type*} [Finite ι] (a : ι → ℕ) :
    IsUnipotent (LinearMap.piMap (fun j : ι ↦ jordanBlock K (a j))) := by
  cases nonempty_fintype ι
  set g : Module.End K (∀ j : ι, Fin (a j) → K) :=
    LinearMap.piMap fun j ↦ jordanBlock K (a j)
  let B := ∑ j : ι, a j
  refine ⟨B, ?_⟩
  have hpow : ∀ t, (g - 1) ^ t = LinearMap.piMap fun j ↦ (jordanBlock K (a j) - 1) ^ t := by
    intro t
    induction t with
    | zero =>
      refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
      simp
    | succ t ih =>
      rw [pow_succ, ih]
      refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
      simp [g, pow_succ, Module.End.mul_apply]
  rw [hpow B]
  refine LinearMap.ext fun v ↦ funext fun j ↦ funext fun i ↦ ?_
  change (((jordanBlock K (a j) - 1) ^ B) (v j)) i = 0
  rw [jordanBlock_sub_one, shift_pow_apply]
  have hle : a j ≤ B := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have : ¬ i.1 + B < a j := by omega
  simp [this]

/-- Any unipotent endomorphism `f` on `M` is conjugate to a finite direct sum of standard Jordan
blocks `jordanBlock K (a j)`. -/
theorem exists_piMap_jordanBlock [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) :
    ∃ (k : ℕ) (a : Fin k → ℕ) (e : M ≃ₗ[K] ∀ j : Fin k, Fin (a j) → K),
      (∀ j, 0 < a j) ∧
      (∀ x, e (f x) = LinearMap.piMap (fun j ↦ jordanBlock K (a j)) (e x)) ∧
      ∀ d, 0 < d → blockCount f d = (Finset.univ.filter fun j ↦ a j = d).card := by
  classical
  obtain ⟨k, a, _, ha, _, hc⟩ := exists_blockCount_eq_card f (sub_one_pow_finrank_of_isUnipotent hf)
  let g : Module.End K (∀ j : Fin k, Fin (a j) → K) :=
    LinearMap.piMap fun j ↦ jordanBlock K (a j)
  have hg : IsUnipotent g := piMap_jordanBlock_isUnipotent a
  have hbc : ∀ d, blockCount f d = blockCount g d := fun d ↦ by
    by_cases hd : d = 0
    · subst hd; simp [blockCount]
    · rw [hc d (Nat.pos_of_ne_zero hd), blockCount_piMap]
      trans ∑ j : Fin k, if a j = d then 1 else 0
      · rw [Finset.card_filter]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockCount_jordanBlock K (ha j).1 d]
        by_cases h : d = a j <;> simp [h, eq_comm]
  obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq hf hg hbc
  exact ⟨k, a, e, fun j ↦ (ha j).1, he, hc⟩

/-- If `f` is unipotent and `0 < blockCount f d`, then `f` splits off a `jordanBlock K d` direct
summand: `f` is conjugate to `prodMap (jordanBlock K d) g` for a unipotent `g` on `Fin m → K`. -/
theorem exists_prodMap_jordanBlock_of_blockCount_pos [FiniteDimensional K M] {f : Module.End K M}
    (hf : IsUnipotent f) {d : ℕ} (hpos : 0 < blockCount f d) :
    ∃ (m : ℕ) (g : Module.End K (Fin m → K)) (e : M ≃ₗ[K] (Fin d → K) × (Fin m → K)),
      IsUnipotent g ∧
      ∀ x, e (f x) = LinearMap.prodMap (jordanBlock K d) g (e x) := by
  classical
  have hd : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this
    simp [blockCount] at hpos
  obtain ⟨k, a, e₁, _, he₁, hc⟩ := exists_piMap_jordanBlock hf
  rw [hc d hd] at hpos
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
  have haj₀ : a j₀ = d := (Finset.mem_filter.mp hj₀).2
  let R := ∀ j : {j : Fin k // j ≠ j₀}, Fin (a j.1) → K
  let gR : Module.End K R := LinearMap.piMap fun j ↦ jordanBlock K (a j.1)
  have hgR : IsUnipotent gR := piMap_jordanBlock_isUnipotent (fun j : {j : Fin k // j ≠ j₀} ↦ a j.1)
  let split : (∀ j : Fin k, Fin (a j) → K) ≃ₗ[K] (Fin d → K) × R :=
    { toFun := fun v ↦ (fun i ↦ v j₀ (Fin.cast haj₀.symm i), fun j ↦ v j.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p j ↦
        if hj : j = j₀ then fun i ↦ p.1 (Fin.cast (hj ▸ haj₀) i) else p.2 ⟨j, hj⟩
      left_inv := fun v ↦ funext fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; funext i; simp
        · simp [hj]
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp [j.2]) }
  have hsplit : ∀ v, split (LinearMap.piMap (fun j ↦ jordanBlock K (a j)) v) =
      LinearMap.prodMap (jordanBlock K d) gR (split v) := fun v ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ rfl)
    change v j₀ (Fin.cast haj₀.symm i) + shift K (a j₀) (v j₀) (Fin.cast haj₀.symm i) =
      v j₀ (Fin.cast haj₀.symm i) + shift K d (fun t ↦ v j₀ (Fin.cast haj₀.symm t)) i
    congr 1
    simp only [shift]
    have hlt : i.1 + 1 < a j₀ ↔ i.1 + 1 < d := by rw [haj₀]
    by_cases h1 : i.1 + 1 < a j₀
    · have h2 : i.1 + 1 < d := hlt.mp h1
      simp [h1, h2]
    · have h2 : ¬ i.1 + 1 < d := fun h ↦ h1 (hlt.mpr h)
      simp [h1, h2]
  let m := finrank K R
  let eR : R ≃ₗ[K] (Fin m → K) := (Module.finBasis K R).equivFun
  let g : Module.End K (Fin m → K) := eR.toLinearMap ∘ₗ gR ∘ₗ eR.symm.toLinearMap
  have hg : IsUnipotent g := by
    obtain ⟨t, ht⟩ := hgR
    refine ⟨t, ?_⟩
    have hsub : g - 1 = eR.toLinearMap ∘ₗ (gR - 1) ∘ₗ eR.symm.toLinearMap := by
      refine LinearMap.ext fun x ↦ ?_; simp [g]
    have hpow : ∀ s, (g - 1) ^ s = eR.toLinearMap ∘ₗ ((gR - 1) ^ s) ∘ₗ eR.symm.toLinearMap := by
      intro s
      induction s with
      | zero => refine LinearMap.ext fun x ↦ ?_; simp
      | succ s ih =>
        rw [pow_succ, pow_succ, ih, hsub]
        refine LinearMap.ext fun x ↦ ?_
        simp [Module.End.mul_apply]
    rw [hpow t, ht]
    refine LinearMap.ext fun x ↦ ?_; simp
  let e : M ≃ₗ[K] (Fin d → K) × (Fin m → K) :=
    e₁.trans (split.trans (LinearEquiv.prodCongr (LinearEquiv.refl K _) eR))
  refine ⟨m, g, e, hg, fun x ↦ ?_⟩
  simp only [e, LinearEquiv.trans_apply, he₁, hsplit, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, LinearMap.prodMap_apply]
  refine Prod.ext rfl ?_
  simp [g]

end ConjugacyAndTensor

section ExteriorProd

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Transporting `extMap` along a degree equality `a = b`. -/
private lemma extMap_ofEq {a b : ℕ} (h : a = b) (T : Module.End K M) (x : ⋀[K]^a M) :
    extMap b T (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h) x) =
      LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h) (extMap a T x) := by
  subst h
  rfl

/-- The `i`-th summand map `Λ^i M ⊗ Λ^(r - i) N → Λ^r (M × N)` given by wedging images under
`inl` and `inr`. -/
noncomputable def extProdSummand (K M N : Type*) [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (r : ℕ) (i : Fin (r + 1)) :
    (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N) →ₗ[K] (⋀[K]^r (M × N)) :=
  TensorProduct.lift <|
    ((exteriorPower.wedge K (M × N) i.1 (r - i.1)).compl₁₂
      (exteriorPower.map i.1 (LinearMap.inl K M N))
      (exteriorPower.map (r - i.1) (LinearMap.inr K M N))).compr₂
      (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M × N)) (by have := i.2; omega))).toLinearMap

lemma extProdSummand_tmul_ιMulti (r : ℕ) (i : Fin (r + 1))
    (u : Fin i.1 → M) (v : Fin (r - i.1) → N) :
    extProdSummand K M N r i (exteriorPower.ιMulti K i.1 u ⊗ₜ exteriorPower.ιMulti K (r - i.1) v) =
      LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M × N)) (by have := i.2; omega))
        (exteriorPower.ιMulti K (i.1 + (r - i.1))
          (Fin.append (LinearMap.inl K M N ∘ u) (LinearMap.inr K M N ∘ v))) := by
  simp only [extProdSummand, TensorProduct.lift.tmul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti,
    LinearEquiv.coe_coe]

/-- The canonical linear map `⨁_{i=0}^r (Λ^i M ⊗ Λ^(r - i) N) → Λ^r (M × N)`. -/
noncomputable def extProdTo (K M N : Type*) [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (r : ℕ) :
    (∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) →ₗ[K] (⋀[K]^r (M × N)) :=
  ∑ i : Fin (r + 1), (extProdSummand K M N r i).comp (LinearMap.proj i)

lemma extProdSummand_naturality (f : Module.End K M) (g : Module.End K N)
    (r : ℕ) (i : Fin (r + 1)) :
    (extMap r (LinearMap.prodMap f g)).comp (extProdSummand K M N r i) =
      (extProdSummand K M N r i).comp
        (TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g)) := by
  apply TensorProduct.ext'
  intro x y
  have hi : i.1 + (r - i.1) = r := by have := i.2; omega
  have h1 : ∀ u : Fin i.1 → M, ∀ v : Fin (r - i.1) → N,
      extMap r (LinearMap.prodMap f g)
        (extProdSummand K M N r i
          (exteriorPower.ιMulti K i.1 u ⊗ₜ exteriorPower.ιMulti K (r - i.1) v)) =
      extProdSummand K M N r i
        (extMap i.1 f (exteriorPower.ιMulti K i.1 u) ⊗ₜ
          extMap (r - i.1) g (exteriorPower.ιMulti K (r - i.1) v)) := by
    intro u v
    rw [extProdSummand_tmul_ιMulti, extMap_ofEq hi, extMap, extMap, extMap,
      exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti, extProdSummand_tmul_ιMulti]
    congr 2
    funext k
    refine Fin.addCases ?_ ?_ k <;> intro j <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply,
        LinearMap.prodMap_apply, LinearMap.inl_apply, LinearMap.inr_apply, map_zero]
  let L₁ : (⋀[K]^i.1 M) →ₗ[K] (⋀[K]^(r - i.1) N) →ₗ[K] (⋀[K]^r (M × N)) :=
    LinearMap.mk₂ K
      (fun a b ↦ extMap r (LinearMap.prodMap f g) (extProdSummand K M N r i (a ⊗ₜ b)))
      (fun a₁ a₂ b ↦ by rw [TensorProduct.add_tmul, map_add, map_add])
      (fun c a b ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul])
      (fun a b₁ b₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add])
      (fun c a b ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul])
  let L₂ : (⋀[K]^i.1 M) →ₗ[K] (⋀[K]^(r - i.1) N) →ₗ[K] (⋀[K]^r (M × N)) :=
    LinearMap.mk₂ K
      (fun a b ↦ extProdSummand K M N r i (extMap i.1 f a ⊗ₜ extMap (r - i.1) g b))
      (fun a₁ a₂ b ↦ by rw [map_add, TensorProduct.add_tmul, map_add])
      (fun c a b ↦ by rw [map_smul, ← TensorProduct.smul_tmul', map_smul])
      (fun a b₁ b₂ ↦ by rw [map_add, TensorProduct.tmul_add, map_add])
      (fun c a b ↦ by rw [map_smul, TensorProduct.tmul_smul, map_smul])
  have heq : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro u
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    exact h1 u v
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

lemma extProdTo_surjective (r : ℕ) : Function.Surjective (extProdTo K M N r) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff, ← exteriorPower.ιMulti_span K r (M × N),
    Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  have hsplit : v = (fun k ↦ LinearMap.inl K M N (v k).1) + (fun k ↦ LinearMap.inr K M N (v k).2) :=
    funext fun k ↦ by ext <;> simp
  rw [hsplit]
  have hadd := (exteriorPower.ιMulti K r (M := M × N)).toMultilinearMap.map_add_univ
    (fun k ↦ LinearMap.inl K M N (v k).1) (fun k ↦ LinearMap.inr K M N (v k).2)
  change (exteriorPower.ιMulti K r (M := M × N)).toMultilinearMap _ ∈
    LinearMap.range (extProdTo K M N r)
  rw [hadd]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  set i := s.card
  have hi : i ≤ r := by
    calc i = s.card := rfl
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ s
      _ = r := by simp
  have hsc : sᶜ.card = r - i := by
    have := Finset.card_compl s
    simp only [Fintype.card_fin] at this
    exact this
  let e₁ : Fin i ≃ {k : Fin r // k ∈ s} := s.equivFin.symm
  let e₂ : Fin (r - i) ≃ {k : Fin r // k ∉ s} :=
    ((finCongr hsc.symm).trans (sᶜ).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun k ↦ Finset.mem_compl)
  let hsum : i + (r - i) = r := Nat.add_sub_of_le hi
  let σ : Equiv.Perm (Fin r) :=
    ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
  have hperm := (exteriorPower.ιMulti K r (M := M × N)).map_perm
    (fun k ↦ if k ∈ s then LinearMap.inl K M N (v k).1 else LinearMap.inr K M N (v k).2) σ
  let u : Fin i → M := fun j ↦ (v (e₁ j).1).1
  let w : Fin (r - i) → N := fun j ↦ (v (e₂ j).1).2
  have hfun : (fun k ↦ if σ k ∈ s then LinearMap.inl K M N (v (σ k)).1
        else LinearMap.inr K M N (v (σ k)).2) =
      Fin.append (LinearMap.inl K M N ∘ u) (LinearMap.inr K M N ∘ w) ∘ Fin.cast hsum.symm := by
    funext k
    simp only [Function.comp_apply, σ, Equiv.trans_apply, finCongr_apply]
    generalize Fin.cast hsum.symm k = k'
    refine Fin.addCases ?_ ?_ k'
    · intro j
      simp only [Fin.append_left, Function.comp_apply]
      have hfin : finSumFinEquiv.symm (Fin.castAdd (r - i) j) = Sum.inl j := by
        apply finSumFinEquiv.injective; simp
      rw [hfin]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      simp [(e₁ j).2]
      rfl
    · intro j
      simp only [Fin.append_right, Function.comp_apply]
      have hfin : finSumFinEquiv.symm (Fin.natAdd i j) = Sum.inr j := by
        apply finSumFinEquiv.injective; simp
      rw [hfin]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      simp [(e₂ j).2]
      rfl
  have hcast : ∀ {a b : ℕ} (h : a = b) (f : Fin a → M × N),
      exteriorPower.ιMulti K b (f ∘ Fin.cast h.symm) =
        LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (M × N)) h)
          (exteriorPower.ιMulti K a f) := by
    intro a b h f; subst h; rfl
  have hmem : extProdSummand K M N r ⟨i, by omega⟩
      (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) ∈
      LinearMap.range (extProdTo K M N r) := by
    refine ⟨Pi.single ⟨i, by omega⟩
      (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w), ?_⟩
    simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (r + 1))]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hvec : exteriorPower.ιMulti K r
      (fun k ↦ if k ∈ s then LinearMap.inl K M N (v k).1 else LinearMap.inr K M N (v k).2) =
      (Equiv.Perm.sign σ) • extProdSummand K M N r ⟨i, by omega⟩
        (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) := by
    have h1 : (Equiv.Perm.sign σ) • exteriorPower.ιMulti K r
        (fun k ↦ if k ∈ s then LinearMap.inl K M N (v k).1 else LinearMap.inr K M N (v k).2) =
        extProdSummand K M N r ⟨i, by omega⟩
          (exteriorPower.ιMulti K i u ⊗ₜ exteriorPower.ιMulti K (r - i) w) := by
      rw [← hperm, Function.comp_def, hfun, hcast hsum, extProdSummand_tmul_ιMulti]
    calc exteriorPower.ιMulti K r _
        = (1 : ℤˣ) • exteriorPower.ιMulti K r _ := (one_smul _ _).symm
      _ = (Equiv.Perm.sign σ * Equiv.Perm.sign σ) • exteriorPower.ιMulti K r _ := by
          rw [Int.units_mul_self]
      _ = Equiv.Perm.sign σ • (Equiv.Perm.sign σ • exteriorPower.ιMulti K r _) :=
          mul_smul _ _ _
      _ = _ := by rw [h1]
  change exteriorPower.ιMulti K r
    (fun k ↦ if k ∈ s then LinearMap.inl K M N (v k).1 else LinearMap.inr K M N (v k).2) ∈ _
  rw [hvec, Units.smul_def]
  exact Submodule.smul_of_tower_mem _ _ hmem

/-- Natural isomorphism `⨁_{i=0}^r (Λ^i M ⊗ Λ^(r - i) N) ≃ₗ[K] Λ^r (M × N)`. -/
noncomputable def extProdEquiv (K M N : Type*) [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K M] [FiniteDimensional K N] (r : ℕ) :
    (∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) ≃ₗ[K] (⋀[K]^r (M × N)) := by
  have hfin : finrank K (∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) =
      finrank K (⋀[K]^r (M × N)) := by
    rw [Module.finrank_pi_fintype, exteriorPower.finrank_eq, Module.finrank_prod, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Module.finrank_tensorProduct, exteriorPower.finrank_eq]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (finrank K M).choose i * (finrank K N).choose (r - i))]
  have hsurj := extProdTo_surjective (K := K) (M := M) (N := N) r
  have hinj : Function.Injective (extProdTo K M N r) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  exact LinearEquiv.ofBijective (extProdTo K M N r) ⟨hinj, hsurj⟩

lemma extProdEquiv_naturality [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (r : ℕ)
    (x : ∀ i : Fin (r + 1), (⋀[K]^i.1 M) ⊗[K] (⋀[K]^(r - i.1) N)) :
    extProdEquiv K M N r
      (LinearMap.piMap (fun i : Fin (r + 1) ↦ TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g))
        x) =
      extMap r (LinearMap.prodMap f g) (extProdEquiv K M N r x) := by
  change extProdTo K M N r _ = extMap r (LinearMap.prodMap f g) (extProdTo K M N r x)
  simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (LinearMap.congr_fun (extProdSummand_naturality f g r i) (x i)).symm

/-- `blockCount` of `Λ^r(f ⊕ g)` decomposes as the sum over `i = 0, ..., r` of
`blockCount (Λ^i(f) ⊗ Λ^(r - i)(g))`. -/
theorem blockCount_extMap_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (r d : ℕ) :
    blockCount (extMap r (LinearMap.prodMap f g)) d =
      ∑ i : Fin (r + 1), blockCount (TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g)) d := by
  rw [← blockCount_piMap
    (fun i : Fin (r + 1) ↦ TensorProduct.map (extMap i.1 f) (extMap (r - i.1) g)) d]
  exact (blockCount_conj' _ (extMap r (LinearMap.prodMap f g)) (extProdEquiv K M N r)
    (extProdEquiv_naturality f g r) d).symm

/-- `Λ^r M` is subsingleton when `finrank K M < r`. -/
theorem blockCount_extMap_of_finrank_lt [FiniteDimensional K M]
    (f : Module.End K M) {r : ℕ} (hr : finrank K M < r) (d : ℕ) :
    blockCount (extMap r f) d = 0 := by
  have hfin : finrank K (⋀[K]^r M) = 0 := by
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hr]
  have : Subsingleton (⋀[K]^r M) := Module.finrank_zero_iff.mp hfin
  exact blockCount_of_subsingleton (extMap r f) d

/-- `blockCount (Λ^a f ⊗ Λ^b g) d = 0` when `finrank K M < a` or `finrank K N < b`. -/
private lemma blockCount_tensor_extMap_zero_of_lt [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) {a b : ℕ}
    (h : finrank K M < a ∨ finrank K N < b) (d : ℕ) :
    blockCount (TensorProduct.map (extMap a f) (extMap b g)) d = 0 := by
  have hfin : finrank K ((⋀[K]^a M) ⊗[K] (⋀[K]^b N)) = 0 := by
    rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, exteriorPower.finrank_eq]
    rcases h with ha | hb
    · rw [Nat.choose_eq_zero_of_lt ha, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt hb, mul_zero]
  have : Subsingleton ((⋀[K]^a M) ⊗[K] (⋀[K]^b N)) := Module.finrank_zero_iff.mp hfin
  exact blockCount_of_subsingleton _ d

/-- `blockCount` of `Λ^ev(f ⊕ g)` equals
`blockCount (Λ^ev f ⊗ Λ^ev g) + blockCount (Λ^odd f ⊗ Λ^odd g)`. -/
theorem blockCount_extEven_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (d : ℕ) :
    blockCount (extEven (LinearMap.prodMap f g)) d =
      blockCount (TensorProduct.map (extEven f) (extEven g)) d +
        blockCount (TensorProduct.map (extOdd f) (extOdd g)) d := by
  classical
  set m := finrank K M
  set n := finrank K N
  rw [extEven, blockCount_piMap]
  simp_rw [blockCount_extMap_prodMap]
  rw [extEven, extEven, extOdd, extOdd, blockCount_tensor_piMap_left, blockCount_tensor_piMap_left]
  simp_rw [blockCount_tensor_piMap_right]
  have hmn : finrank K (M × N) = m + n := Module.finrank_prod
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range (m + 1)) ×ˢ (Finset.range (n + 1))).filter fun p ↦ Even (p.1 + p.2)
  have hLHS : (∑ r : {r : Fin (finrank K (M × N) + 1) // Even r.1},
      ∑ i : Fin (r.1.1 + 1),
        blockCount (TensorProduct.map (extMap i.1 f) (extMap (r.1.1 - i.1) g)) d) =
      ∑ p ∈ S, blockCount (TensorProduct.map (extMap p.1 f) (extMap p.2 g)) d := by
    let T : Finset (ℕ × ℕ) :=
      (Finset.range (m + n + 1)).filter Even |>.biUnion fun r ↦
        (Finset.range (r + 1)).image fun i ↦ (i, r - i)
    have h1 : (∑ r : {r : Fin (finrank K (M × N) + 1) // Even r.1},
        ∑ i : Fin (r.1.1 + 1),
          blockCount (TensorProduct.map (extMap i.1 f) (extMap (r.1.1 - i.1) g)) d) =
        ∑ r ∈ (Finset.range (m + n + 1)).filter Even,
          ∑ i ∈ Finset.range (r + 1),
            blockCount (TensorProduct.map (extMap i f) (extMap (r - i) g)) d := by
      refine Finset.sum_bij (fun r _ ↦ r.1.1)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := r.1.2; omega), r.2⟩)
        (fun r₁ _ r₂ _ h ↦ Subtype.ext (Fin.ext h))
        (fun r hr ↦ ⟨⟨⟨r, by have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; omega⟩,
          (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
        (fun r _ ↦ Fin.sum_univ_eq_sum_range
          (fun i ↦ blockCount (TensorProduct.map (extMap i f) (extMap (r.1.1 - i) g)) d)
          (r.1.1 + 1))
    rw [h1]
    have hdisj : Set.PairwiseDisjoint (↑((Finset.range (m + n + 1)).filter Even))
        (fun r ↦ (Finset.range (r + 1)).image fun i ↦ (i, r - i)) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨i₂, hi₂, heq⟩
      have hi1 : i₁ ≤ r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
      have hi2 : i₂ ≤ r₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
      have : r₁ = r₂ := by
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp at hfst hsnd
        omega
      exact hne this
    have h2 : (∑ r ∈ (Finset.range (m + n + 1)).filter Even,
        ∑ i ∈ Finset.range (r + 1),
          blockCount (TensorProduct.map (extMap i f) (extMap (r - i) g)) d) =
        ∑ p ∈ T, blockCount (TensorProduct.map (extMap p.1 f) (extMap p.2 g)) d := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_image]
      intro i₁ _ i₂ _ h
      exact congrArg Prod.fst h
    rw [h2]
    have hST : S ⊆ T := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨p.1 + p.2, ⟨by omega, hp.2⟩, p.1, by omega, Prod.ext rfl (by omega)⟩
    symm
    refine Finset.sum_subset hST fun p hpT hpS ↦ ?_
    simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image] at hpT
    rcases hpT with ⟨r, ⟨hr, hev⟩, i, hi, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hpS
    have hnot : ¬ (i < m + 1 ∧ r - i < n + 1) := by
      intro h
      exact hpS h (by rwa [Nat.add_sub_of_le (by omega)])
    have hlt : m < i ∨ n < r - i := by omega
    exact blockCount_tensor_extMap_zero_of_lt f g hlt d
  rw [hLHS]
  let S_ee : Finset (ℕ × ℕ) :=
    ((Finset.range (m + 1)).filter Even) ×ˢ ((Finset.range (n + 1)).filter Even)
  let S_oo : Finset (ℕ × ℕ) :=
    ((Finset.range (m + 1)).filter Odd) ×ˢ ((Finset.range (n + 1)).filter Odd)
  have hS : S = S_ee ∪ S_oo := by
    ext ⟨a, b⟩
    simp only [S, S_ee, S_oo, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Nat.even_add]
    have ha := Nat.not_even_iff_odd (n := a)
    have hb := Nat.not_even_iff_odd (n := b)
    tauto
  have hSdisj : Disjoint S_ee S_oo := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_ee, S_oo, Finset.mem_product, Finset.mem_filter] at hp1 hp2
    exact (Nat.not_even_iff_odd.mpr hp2.1.2) hp1.1.2
  rw [hS, Finset.sum_union hSdisj, Finset.sum_product, Finset.sum_product]
  congr 1
  · symm
    refine Finset.sum_bij (fun a _ ↦ a.1.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.1.2, a.2⟩)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun a ha ↦ ⟨⟨⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩,
        (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ ?_)
    refine Finset.sum_bij (fun b _ ↦ b.1.1)
      (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.1.2, b.2⟩)
      (fun b₁ _ b₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun b hb ↦ ⟨⟨⟨b, Finset.mem_range.mp (Finset.mem_filter.mp hb).1⟩,
        (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · symm
    refine Finset.sum_bij (fun a _ ↦ a.1.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.1.2, a.2⟩)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun a ha ↦ ⟨⟨⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩,
        (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ ?_)
    refine Finset.sum_bij (fun b _ ↦ b.1.1)
      (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.1.2, b.2⟩)
      (fun b₁ _ b₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun b hb ↦ ⟨⟨⟨b, Finset.mem_range.mp (Finset.mem_filter.mp hb).1⟩,
        (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- `blockCount` of `Λ^odd(f ⊕ g)` equals
`blockCount (Λ^ev f ⊗ Λ^odd g) + blockCount (Λ^odd f ⊗ Λ^ev g)`. -/
theorem blockCount_extOdd_prodMap [FiniteDimensional K M] [FiniteDimensional K N]
    (f : Module.End K M) (g : Module.End K N) (d : ℕ) :
    blockCount (extOdd (LinearMap.prodMap f g)) d =
      blockCount (TensorProduct.map (extEven f) (extOdd g)) d +
        blockCount (TensorProduct.map (extOdd f) (extEven g)) d := by
  classical
  set m := finrank K M
  set n := finrank K N
  rw [extOdd, blockCount_piMap]
  simp_rw [blockCount_extMap_prodMap]
  rw [extEven, extEven, extOdd, extOdd, blockCount_tensor_piMap_left, blockCount_tensor_piMap_left]
  simp_rw [blockCount_tensor_piMap_right]
  have hmn : finrank K (M × N) = m + n := Module.finrank_prod
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range (m + 1)) ×ˢ (Finset.range (n + 1))).filter fun p ↦ Odd (p.1 + p.2)
  have hLHS : (∑ r : {r : Fin (finrank K (M × N) + 1) // Odd r.1},
      ∑ i : Fin (r.1.1 + 1),
        blockCount (TensorProduct.map (extMap i.1 f) (extMap (r.1.1 - i.1) g)) d) =
      ∑ p ∈ S, blockCount (TensorProduct.map (extMap p.1 f) (extMap p.2 g)) d := by
    let T : Finset (ℕ × ℕ) :=
      (Finset.range (m + n + 1)).filter Odd |>.biUnion fun r ↦
        (Finset.range (r + 1)).image fun i ↦ (i, r - i)
    have h1 : (∑ r : {r : Fin (finrank K (M × N) + 1) // Odd r.1},
        ∑ i : Fin (r.1.1 + 1),
          blockCount (TensorProduct.map (extMap i.1 f) (extMap (r.1.1 - i.1) g)) d) =
        ∑ r ∈ (Finset.range (m + n + 1)).filter Odd,
          ∑ i ∈ Finset.range (r + 1),
            blockCount (TensorProduct.map (extMap i f) (extMap (r - i) g)) d := by
      refine Finset.sum_bij (fun r _ ↦ r.1.1)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := r.1.2; omega), r.2⟩)
        (fun r₁ _ r₂ _ h ↦ Subtype.ext (Fin.ext h))
        (fun r hr ↦ ⟨⟨⟨r, by have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; omega⟩,
          (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
        (fun r _ ↦ Fin.sum_univ_eq_sum_range
          (fun i ↦ blockCount (TensorProduct.map (extMap i f) (extMap (r.1.1 - i) g)) d)
          (r.1.1 + 1))
    rw [h1]
    have hdisj : Set.PairwiseDisjoint (↑((Finset.range (m + n + 1)).filter Odd))
        (fun r ↦ (Finset.range (r + 1)).image fun i ↦ (i, r - i)) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨i₂, hi₂, heq⟩
      have hi1 : i₁ ≤ r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
      have hi2 : i₂ ≤ r₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
      have : r₁ = r₂ := by
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp at hfst hsnd
        omega
      exact hne this
    have h2 : (∑ r ∈ (Finset.range (m + n + 1)).filter Odd,
        ∑ i ∈ Finset.range (r + 1),
          blockCount (TensorProduct.map (extMap i f) (extMap (r - i) g)) d) =
        ∑ p ∈ T, blockCount (TensorProduct.map (extMap p.1 f) (extMap p.2 g)) d := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_image]
      intro i₁ _ i₂ _ h
      exact congrArg Prod.fst h
    rw [h2]
    have hST : S ⊆ T := by
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨p.1 + p.2, ⟨by omega, hp.2⟩, p.1, by omega, Prod.ext rfl (by omega)⟩
    symm
    refine Finset.sum_subset hST fun p hpT hpS ↦ ?_
    simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image] at hpT
    rcases hpT with ⟨r, ⟨hr, hodd⟩, i, hi, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hpS
    have hnot : ¬ (i < m + 1 ∧ r - i < n + 1) := by
      intro h
      exact hpS h (by rwa [Nat.add_sub_of_le (by omega)])
    have hlt : m < i ∨ n < r - i := by omega
    exact blockCount_tensor_extMap_zero_of_lt f g hlt d
  rw [hLHS]
  let S_eo : Finset (ℕ × ℕ) :=
    ((Finset.range (m + 1)).filter Even) ×ˢ ((Finset.range (n + 1)).filter Odd)
  let S_oe : Finset (ℕ × ℕ) :=
    ((Finset.range (m + 1)).filter Odd) ×ˢ ((Finset.range (n + 1)).filter Even)
  have hS : S = S_eo ∪ S_oe := by
    ext ⟨a, b⟩
    simp only [S, S_eo, S_oe, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Nat.odd_add]
    have ha := Nat.not_even_iff_odd (n := a)
    have hb := Nat.not_even_iff_odd (n := b)
    tauto
  have hSdisj : Disjoint S_eo S_oe := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_eo, S_oe, Finset.mem_product, Finset.mem_filter] at hp1 hp2
    exact (Nat.not_even_iff_odd.mpr hp2.1.2) hp1.1.2
  rw [hS, Finset.sum_union hSdisj, Finset.sum_product, Finset.sum_product]
  congr 1
  · symm
    refine Finset.sum_bij (fun a _ ↦ a.1.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.1.2, a.2⟩)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun a ha ↦ ⟨⟨⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩,
        (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ ?_)
    refine Finset.sum_bij (fun b _ ↦ b.1.1)
      (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.1.2, b.2⟩)
      (fun b₁ _ b₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun b hb ↦ ⟨⟨⟨b, Finset.mem_range.mp (Finset.mem_filter.mp hb).1⟩,
        (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · symm
    refine Finset.sum_bij (fun a _ ↦ a.1.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.1.2, a.2⟩)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun a ha ↦ ⟨⟨⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩,
        (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ ?_)
    refine Finset.sum_bij (fun b _ ↦ b.1.1)
      (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.1.2, b.2⟩)
      (fun b₁ _ b₂ _ h ↦ Subtype.ext (Fin.ext h))
      (fun b hb ↦ ⟨⟨⟨b, Finset.mem_range.mp (Finset.mem_filter.mp hb).1⟩,
        (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- If `f` and `g` are unipotent in characteristic `p` and `g` acts on an odd-dimensional space,
then `Λ^ev(f ⊕ g)` and `Λ^odd(f ⊕ g)` have identical Jordan block counts. -/
theorem blockCount_extEven_prodMap_eq_extOdd_of_odd_finrank (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N}
    (hf : IsUnipotent f) (hg : IsUnipotent g) (hodd : Odd (finrank K N)) (d : ℕ) :
    blockCount (extEven (LinearMap.prodMap f g)) d =
      blockCount (extOdd (LinearMap.prodMap f g)) d := by
  rw [blockCount_extEven_prodMap, blockCount_extOdd_prodMap]
  have heq : ∀ c, blockCount (extEven g) c = blockCount (extOdd g) c :=
    blockCount_extEven_eq_extOdd_of_odd_finrank hg hodd
  have h1 := blockCount_tensor_congr (isUnipotent_extEven p hf) (isUnipotent_extEven p hf)
    (isUnipotent_extEven p hg) (isUnipotent_extOdd p hg) (fun _ ↦ rfl) heq d
  have h2 := blockCount_tensor_congr (isUnipotent_extOdd p hf) (isUnipotent_extOdd p hf)
    (isUnipotent_extOdd p hg) (isUnipotent_extEven p hg) (fun _ ↦ rfl) (fun c ↦ (heq c).symm) d
  rw [h1, h2]

end ExteriorProd

section CyclicShiftAndTensorIdeal

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The cyclic shift endomorphism on `Fin n → K`: `(cyclicShift K n v) i = v (i - 1)`, so it
sends the standard basis vector `Pi.single j 1` to `Pi.single (j + 1) 1`. -/
def cyclicShift (K : Type*) [Field K] (n : ℕ) [NeZero n] : Module.End K (Fin n → K) where
  toFun v i := v (i - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cyclicShift_apply (n : ℕ) [NeZero n] (v : Fin n → K) (i : Fin n) :
    cyclicShift K n v i = v (i - 1) := rfl

lemma cyclicShift_pow_apply (n : ℕ) [NeZero n] (k : ℕ) (v : Fin n → K) (i : Fin n) :
    ((cyclicShift K n) ^ k) v i = v (i - Fin.ofNat n k) := by
  induction k generalizing v i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, cyclicShift_apply, sub_sub]
    congr 2
    ext
    simp [Fin.val_add]

lemma cyclicShift_pow_self (n : ℕ) [NeZero n] : (cyclicShift K n) ^ n = 1 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [cyclicShift_pow_apply]
  have h0 : Fin.ofNat n n = 0 := Fin.ext (by simp)
  rw [h0, sub_zero]
  rfl

lemma cyclicShift_single (n : ℕ) [NeZero n] (j : Fin n) :
    cyclicShift K n (Pi.single j (1 : K)) = Pi.single (j + 1) (1 : K) := by
  ext i
  rw [cyclicShift_apply]
  by_cases h : i = j + 1
  · subst h; simp
  · have h' : i - 1 ≠ j := fun h1 ↦ h (eq_add_of_sub_eq h1)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- A unipotent operator `f` on an `n`-dimensional space with `dim ker (f - 1) = 1` consists of a
single Jordan block of size `n`. -/
theorem blockCount_eq_single_of_finrank_ker_eq_one [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hker : finrank K (LinearMap.ker (f - 1)) = 1)
    (d : ℕ) :
    blockCount f d = if d = finrank K M then 1 else 0 := by
  set n := finrank K M
  let δ : ℕ → ℕ := fun j ↦ rankSeq f j - rankSeq f (j + 1)
  have hδ_anti : Antitone δ := antitone_nat_of_succ_le fun j ↦ rankSeq_convex f (by omega)
  have hδ0 : δ 0 = 1 := by
    dsimp [δ]
    rw [rankSeq_sub_succ_eq_finrank_ker_inf_range]
    have hr0 : LinearMap.range ((f - 1) ^ 0) = ⊤ := by
      rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id]
    rw [hr0, inf_top_eq, hker]
  have hδ_le : ∀ j, δ j ≤ 1 := fun j ↦ by
    calc δ j ≤ δ 0 := hδ_anti (Nat.zero_le j)
      _ = 1 := hδ0
  have hr0 : rankSeq f 0 = n := by
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]
  have hrn : ∀ j, n ≤ j → rankSeq f j = 0 := fun j hj ↦ rankSeq_eq_zero_of_isUnipotent hf hj
  have hsum : ∑ j ∈ Finset.range n, δ j = n := by
    have htele : ∀ k, ∑ j ∈ Finset.range k, δ j = rankSeq f 0 - rankSeq f k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 := rankSeq_succ_le f k
        have h2 := rankSeq_antitone f (Nat.zero_le k)
        dsimp [δ]
        omega
    rw [htele n, hr0, hrn n le_rfl, Nat.sub_zero]
  have hδ_lt : ∀ j, j < n → δ j = 1 := by
    intro j hj
    by_contra hne
    have h0 : δ j = 0 := by have := hδ_le j; omega
    have hlt : ∑ i ∈ Finset.range n, δ i < ∑ _i ∈ Finset.range n, 1 := by
      refine Finset.sum_lt_sum (fun i _ ↦ hδ_le i) ⟨j, Finset.mem_range.mpr hj, by omega⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hlt
    omega
  have hδ_ge : ∀ j, n ≤ j → δ j = 0 := fun j hj ↦ by
    dsimp [δ]
    rw [hrn j hj, hrn (j + 1) (by omega), Nat.sub_zero]
  by_cases hd0 : d = 0
  · subst hd0
    have hn : 0 < n := by
      calc 0 < 1 := one_pos
        _ = finrank K (LinearMap.ker (f - 1)) := hker.symm
        _ ≤ finrank K M := Submodule.finrank_le _
    simp [blockCount, hn.ne]
  · have hbc : blockCount f d = δ (d - 1) - δ d := by
      simp only [blockCount, δ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hbc]
    by_cases hdn : d = n
    · rw [hdn, hδ_lt (n - 1) (by omega), hδ_ge n le_rfl]
      simp
    · simp only [hdn, ↓reduceIte]
      by_cases hlt : d < n
      · rw [hδ_lt (d - 1) (by omega), hδ_lt d hlt, Nat.sub_self]
      · rw [hδ_ge (d - 1) (by omega), hδ_ge d (by omega), Nat.sub_self]

/-- In characteristic `p`, `cyclicShift K n` has the exact same `blockCount` as
`jordanBlock K n` whenever `n = p ^ e`. -/
theorem blockCount_cyclicShift_eq_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} [NeZero n] (e : ℕ) (hn : n = p ^ e) (d : ℕ) :
    blockCount (cyclicShift K n) d = blockCount (jordanBlock K n) d := by
  have hunip : IsUnipotent (cyclicShift K n) := by
    rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
    exact ⟨e, by rw [← hn]; exact cyclicShift_pow_self n⟩
  have hker : finrank K (LinearMap.ker (cyclicShift K n - 1)) = 1 := by
    let constMap : K ≃ₗ[K] LinearMap.ker (cyclicShift K n - 1) :=
      { toFun := fun c ↦ ⟨fun _ ↦ c, by
          rw [LinearMap.mem_ker]
          ext i; simp [cyclicShift_apply]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun v ↦ v.1 0
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ by
          refine Subtype.ext (funext fun i ↦ ?_)
          have hv : ∀ k : Fin n, v.1 (k - 1) = v.1 k := fun k ↦ by
            have := congr_fun (LinearMap.mem_ker.mp v.2) k
            simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, Pi.zero_apply,
              cyclicShift_apply, sub_eq_zero] at this
            exact this
          have hwalk : ∀ m : ℕ, v.1 (Fin.ofNat n m) = v.1 0 := fun m ↦ by
            induction m with
            | zero => rfl
            | succ m ih =>
              have hstep := hv (Fin.ofNat n (m + 1))
              have hsub : Fin.ofNat n (m + 1) - 1 = Fin.ofNat n m := by
                have hadd : Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 :=
                  Fin.ext (by simp [Fin.val_add])
                rw [hadd, add_sub_cancel_right]
              rw [hsub, ih] at hstep
              exact hstep.symm
          have hi : Fin.ofNat n i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2)
          rw [← hi]
          exact (hwalk i.1).symm }
    rw [← constMap.finrank_eq, finrank_self]
  rw [blockCount_eq_single_of_finrank_ker_eq_one hunip hker d, finrank_fin_fun,
    blockCount_jordanBlock K (NeZero.pos n) d]

/-- In characteristic `p`, `jordanBlock K n` is conjugate to `cyclicShift K n` whenever `n = p ^ e`.
-/
theorem exists_linearEquiv_jordanBlock_cyclicShift (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} [NeZero n] (e : ℕ) (hn : n = p ^ e) :
    ∃ eqv : (Fin n → K) ≃ₗ[K] (Fin n → K),
      ∀ x, eqv (jordanBlock K n x) = cyclicShift K n (eqv x) := by
  have h1 : IsUnipotent (jordanBlock K n) := by
    rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
    exact ⟨e, jordanBlock_pow_prime_pow p (by omega)⟩
  have h2 : IsUnipotent (cyclicShift K n) := by
    rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
    exact ⟨e, by rw [← hn]; exact cyclicShift_pow_self n⟩
  exact exists_linearEquiv_of_blockCount_eq h1 h2
    (fun d ↦ (blockCount_cyclicShift_eq_jordanBlock p e hn d).symm)

/-- The twisted shift operator on `Fin p → M` conjugating `f ⊗ cyclicShift K p`:
`(T w) 0 = f^p (w (p - 1))` and `(T w) (i + 1) = w i`. -/
private def twistedShift (p : ℕ) [NeZero p] (f : Module.End K M) :
    Module.End K (Fin p → M) where
  toFun w i := if i = 0 then (f ^ p) (w ⟨p - 1, Nat.sub_lt (NeZero.pos p) one_pos⟩)
    else w ⟨i.1 - 1, by omega⟩
  map_add' u v := funext fun i ↦ by
    by_cases h : i = 0 <;> simp [h]
  map_smul' c u := funext fun i ↦ by
    by_cases h : i = 0 <;> simp [h]

private lemma twistedShift_pow_p (p : ℕ) [NeZero p] (f : Module.End K M) :
    (twistedShift p f) ^ p = LinearMap.piMap (fun _ : Fin p ↦ f ^ p) := by
  have hp : 0 < p := NeZero.pos p
  have hiter : ∀ k, k ≤ p → ∀ (w : Fin p → M) (i : Fin p),
      ((twistedShift p f) ^ k) w i =
        if h : k ≤ i.1 then w ⟨i.1 - k, by omega⟩
        else (f ^ p) (w ⟨i.1 + p - k, by omega⟩) := by
    intro k hk
    induction k with
    | zero =>
      intro w i
      simp
    | succ k ih =>
      intro w i
      rw [pow_succ, Module.End.mul_apply, ih (by omega)]
      by_cases h1 : k ≤ i.1
      · simp only [h1, ↓reduceDIte, twistedShift, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h2 : i.1 - k = 0
        · have hnot : ¬ k + 1 ≤ i.1 := by omega
          have hi0 : (⟨i.1 - k, by omega⟩ : Fin p) = 0 := Fin.ext h2
          simp only [hi0, ↓reduceIte, hnot, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp; omega)
        · have hle : k + 1 ≤ i.1 := by omega
          have hi0 : (⟨i.1 - k, by omega⟩ : Fin p) ≠ 0 := fun h ↦ h2 (congrArg Fin.val h)
          simp only [hi0, ↓reduceIte, hle, ↓reduceDIte]
          exact congrArg w (Fin.ext (by dsimp; omega))
      · have hnot : ¬ k + 1 ≤ i.1 := by omega
        have hnz : (⟨i.1 + p - k, by omega⟩ : Fin p) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [h1, hnot, hnz, ↓reduceDIte, ↓reduceIte, twistedShift, LinearMap.coe_mk,
          AddHom.coe_mk]
        exact congrArg (f ^ p) (congrArg w (Fin.ext (by dsimp; omega)))
  refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
  rw [hiter p le_rfl]
  have hnot : ¬ p ≤ i.1 := by omega
  simp only [hnot, ↓reduceDIte]
  exact congrArg (f ^ p) (congrArg w (Fin.ext (by dsimp; omega)))

/-- For any unipotent `f` on `M` in characteristic `p`, the tensor product `f ⊗ J_p` lies in `I_p`
(`blockCount = 0` for all `p ∤ c`) and satisfies
`blockCount (f ⊗ J_p) (p * m) = blockCount (f^p) m`. -/
theorem blockCount_tensor_jordanBlock_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) :
    InIp p (TensorProduct.map f (jordanBlock K p)) ∧
      ∀ m, 1 ≤ m → blockCount (TensorProduct.map f (jordanBlock K p)) (p * m) =
        blockCount (f ^ p) m := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hconjJ : ∀ d, blockCount (TensorProduct.map f (jordanBlock K p)) d =
      blockCount (TensorProduct.map f (cyclicShift K p)) d := fun d ↦ by
    have h1 : IsUnipotent (jordanBlock K p) := by
      rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
      exact ⟨1, jordanBlock_pow_prime_pow p (by simp)⟩
    have h2 : IsUnipotent (cyclicShift K p) := by
      rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
      exact ⟨1, by simpa using cyclicShift_pow_self (K := K) p⟩
    exact blockCount_tensor_congr hf hf h1 h2 (fun _ ↦ rfl)
      (fun c ↦ (blockCount_cyclicShift_eq_jordanBlock (K := K) p 1 (pow_one p).symm c).symm) d
  let uf : (Module.End K M)ˣ := hf.isUnit_one_add.unit
  have huf : (uf : Module.End K M) = f := by change 1 + (f - 1) = f; abel
  let ΨinvBil : M →ₗ[K] (Fin p → K) →ₗ[K] (Fin p → M) :=
    { toFun := fun x ↦
        { toFun := fun v i ↦ v i • (((uf⁻¹ : (Module.End K M)ˣ) : Module.End K M) ^ i.1) x
          map_add' := fun v₁ v₂ ↦ funext fun i ↦ by simp [add_smul]
          map_smul' := fun c v ↦ funext fun i ↦ by simp [mul_smul] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun v ↦ funext fun i ↦ by simp [smul_add]
      map_smul' := fun c x ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          RingHom.id_apply, map_smul]
        exact smul_comm (v i) c _ }
  let Ψinv : M ⊗[K] (Fin p → K) →ₗ[K] (Fin p → M) := TensorProduct.lift ΨinvBil
  let Ψ : (Fin p → M) ≃ₗ[K] M ⊗[K] (Fin p → K) :=
    { toFun := fun w ↦ ∑ i : Fin p, ((f ^ i.1) (w i)) ⊗ₜ Pi.single i (1 : K)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, map_smul, TensorProduct.smul_tmul', RingHom.id_apply,
          Finset.smul_sum]
      invFun := Ψinv
      left_inv := fun w ↦ funext fun i ↦ by
        simp only [Ψinv, map_sum, TensorProduct.lift.tmul, ΨinvBil, LinearMap.coe_mk, AddHom.coe_mk,
          Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, one_smul]
          rw [← Module.End.mul_apply, ← huf, ← Units.val_pow_eq_pow_val,
            ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel,
            Units.val_one, Module.End.one_apply]
        · intro j _ hji
          rw [Pi.single_eq_of_ne (Ne.symm hji), zero_smul]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      right_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul x v =>
          simp only [Ψinv, TensorProduct.lift.tmul, ΨinvBil, LinearMap.coe_mk, AddHom.coe_mk]
          have hv : v = ∑ i : Fin p, v i • Pi.single i (1 : K) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hv, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
          congr 1
          rw [← Module.End.mul_apply, ← huf, ← Units.val_pow_eq_pow_val,
            ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel,
            Units.val_one, Module.End.one_apply]
        | add z₁ z₂ ih₁ ih₂ =>
          rw [map_add]
          simp only [Pi.add_apply, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) ih₁ ih₂ }
  have hΨ : ∀ w, Ψ (twistedShift p f w) =
      TensorProduct.map f (cyclicShift K p) (Ψ w) := fun w ↦ by
    simp only [Ψ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      TensorProduct.map_tmul, cyclicShift_single]
    let rot : Fin p ≃ Fin p := Equiv.addRight (1 : Fin p)
    rw [← Equiv.sum_comp rot]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [rot, twistedShift]
    have h1val : (1 : Fin p).1 = 1 := Nat.mod_eq_of_lt hp.one_lt
    by_cases hlast : i.1 + 1 = p
    · have hi1 : i + 1 = (0 : Fin p) := Fin.ext (by
        rw [Fin.val_add, h1val, hlast, Nat.mod_self, Fin.val_zero])
      simp only [hi1, ↓reduceIte, Fin.val_zero, pow_zero, Module.End.one_apply]
      have hi_eq : (⟨p - 1, Nat.sub_lt hp.pos one_pos⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
      rw [hi_eq]
      congr 1
      rw [← Module.End.mul_apply, ← pow_succ', hlast]
    · have hi1val : (i + 1 : Fin p).1 = i.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have hnz : i + 1 ≠ (0 : Fin p) := fun h ↦ by
        have := congrArg Fin.val h; rw [hi1val, Fin.val_zero] at this; omega
      simp only [hnz, ↓reduceIte]
      have hsub : (⟨(i + 1 : Fin p).1 - 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
      rw [hsub, hi1val]
      congr 1
      rw [← Module.End.mul_apply, ← pow_succ']
  have hconjT : ∀ d, blockCount (TensorProduct.map f (jordanBlock K p)) d =
      blockCount (twistedShift p f) d := fun d ↦ by
    rw [hconjJ d]
    exact (blockCount_conj' (twistedShift p f) (TensorProduct.map f (cyclicShift K p))
      Ψ hΨ d).symm
  set T := twistedShift p f
  have hTp : (T - 1) ^ p = LinearMap.piMap (fun _ : Fin p ↦ f ^ p - 1) := by
    have h := sub_one_pow_prime_pow p T 1
    rw [pow_one, twistedShift_pow_p] at h
    rw [h]
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    rfl
  have hTpq : ∀ q, (T - 1) ^ (p * q) = LinearMap.piMap (fun _ : Fin p ↦ (f ^ p - 1) ^ q) := by
    intro q
    rw [pow_mul, hTp]
    induction q with
    | zero =>
      refine LinearMap.ext fun w ↦ funext fun i ↦ ?_; simp
    | succ q ih =>
      rw [pow_succ, ih]
      refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
      simp [pow_succ, Module.End.mul_apply]
  have hrpq : ∀ q, rankSeq T (p * q) = p * rankSeq (f ^ p) q := fun q ↦ by
    rw [rankSeq, hTpq q, finrank_range_piMap]
    simp [rankSeq]
  let δ : ℕ → ℕ := fun j ↦ rankSeq T j - rankSeq T (j + 1)
  have hδ_anti : Antitone δ := antitone_nat_of_succ_le fun j ↦ rankSeq_convex T (by omega)
  have hδpq : ∀ q, δ (p * q) = rankSeq (f ^ p) q - rankSeq (f ^ p) (q + 1) := fun q ↦ by
    dsimp [δ]
    rw [rankSeq_sub_succ_eq_finrank_ker_inf_range, rankSeq_sub_succ_eq_finrank_ker_inf_range,
      hTpq q]
    let diag :
        (LinearMap.ker (f ^ p - 1) ⊓ LinearMap.range ((f ^ p - 1) ^ q) : Submodule K M) ≃ₗ[K]
        (LinearMap.ker (T - 1) ⊓
          LinearMap.range (LinearMap.piMap (fun _ : Fin p ↦ (f ^ p - 1) ^ q)) :
          Submodule K (Fin p → M)) :=
      { toFun := fun v ↦ ⟨fun _ ↦ v.1, by
          refine ⟨?_, ?_⟩
          · change (fun _ ↦ v.1) ∈ LinearMap.ker (T - 1)
            rw [LinearMap.mem_ker]
            ext i
            simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, Pi.zero_apply,
              T, twistedShift, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases h : i = 0
            · simp only [h, ↓reduceIte]; exact LinearMap.mem_ker.mp v.2.1
            · simp only [h, ↓reduceIte, sub_self]
          · rcases v.2.2 with ⟨x, hx⟩
            exact ⟨fun _ ↦ x, funext fun _ ↦ hx⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun w ↦ ⟨w.1 ⟨0, hp.pos⟩, by
          have hwker : ∀ i : Fin p, T w.1 i = w.1 i := fun i ↦ by
            have := congr_fun (LinearMap.mem_ker.mp w.2.1) i
            simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, Pi.zero_apply,
              sub_eq_zero] at this
            exact this
          have hconst : ∀ i : Fin p, w.1 i = w.1 ⟨0, hp.pos⟩ := fun i ↦ by
            obtain ⟨k, hk⟩ := i
            induction k with
            | zero => rfl
            | succ k ih =>
              have hstep := hwker ⟨k + 1, hk⟩
              have hnz : (⟨k + 1, hk⟩ : Fin p) ≠ 0 := fun h ↦ by
                have := congrArg Fin.val h; simp at this
              simp only [T, twistedShift, LinearMap.coe_mk, AddHom.coe_mk, hnz, ↓reduceIte,
                Nat.add_sub_cancel] at hstep
              exact hstep.symm.trans (ih (by omega))
          refine ⟨?_, ?_⟩
          · change w.1 ⟨0, hp.pos⟩ ∈ LinearMap.ker (f ^ p - 1)
            rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
            have h0 := hwker ⟨0, hp.pos⟩
            have hzero : (⟨0, hp.pos⟩ : Fin p) = 0 := rfl
            simp only [T, twistedShift, LinearMap.coe_mk, AddHom.coe_mk, hzero, ↓reduceIte,
              hconst ⟨p - 1, Nat.sub_lt hp.pos one_pos⟩] at h0
            exact h0
          · rcases w.2.2 with ⟨u, hu⟩
            exact ⟨u ⟨0, hp.pos⟩, congr_fun hu ⟨0, hp.pos⟩⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ by
          refine Subtype.ext (funext fun i ↦ ?_)
          have hwker : ∀ j : Fin p, T w.1 j = w.1 j := fun j ↦ by
            have := congr_fun (LinearMap.mem_ker.mp w.2.1) j
            simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, Pi.zero_apply,
              sub_eq_zero] at this
            exact this
          obtain ⟨k, hk⟩ := i
          induction k with
          | zero => rfl
          | succ k ih =>
            have hstep := hwker ⟨k + 1, hk⟩
            have hnz : (⟨k + 1, hk⟩ : Fin p) ≠ 0 := fun h ↦ by
              have := congrArg Fin.val h; simp at this
            simp only [T, twistedShift, LinearMap.coe_mk, AddHom.coe_mk, hnz, ↓reduceIte,
              Nat.add_sub_cancel] at hstep
            exact (ih (by omega)).trans hstep }
    exact diag.finrank_eq.symm
  have hδ_const : ∀ q r, r < p → δ (p * q + r) = δ (p * q) := by
    intro q r hr
    have htele : ∑ j ∈ Finset.range p, δ (p * q + j) = p * δ (p * q) := by
      have h1 : ∀ k, ∑ j ∈ Finset.range k, δ (p * q + j) =
          rankSeq T (p * q) - rankSeq T (p * q + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have ha := rankSeq_antitone T (Nat.le_add_right (p * q) k)
          have hb := rankSeq_succ_le T (p * q + k)
          rw [Nat.add_assoc] at hb
          dsimp [δ]
          rw [Nat.add_assoc]
          omega
      rw [h1 p, show p * q + p = p * (q + 1) by ring, hrpq q, hrpq (q + 1), hδpq q,
        Nat.mul_sub_left_distrib]
    have hle : ∀ j ∈ Finset.range p, δ (p * q + j) ≤ δ (p * q) := fun j _ ↦
      hδ_anti (Nat.le_add_right _ _)
    by_contra hne
    have hlt_j : δ (p * q + r) < δ (p * q) :=
      lt_of_le_of_ne (hle r (Finset.mem_range.mpr hr)) hne
    have hlt_sum : ∑ j ∈ Finset.range p, δ (p * q + j) < ∑ _j ∈ Finset.range p, δ (p * q) :=
      Finset.sum_lt_sum hle ⟨r, Finset.mem_range.mpr hr, hlt_j⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
    omega
  refine ⟨?_, ?_⟩
  · intro c hc
    rw [hconjT c]
    have hc0 : 1 ≤ c := by
      by_contra h
      have : c = 0 := by omega
      subst this; exact hc (dvd_zero p)
    set q := c / p
    set r := c % p
    have hr_pos : 1 ≤ r := by
      by_contra h
      have : r = 0 := by omega
      exact hc (Nat.dvd_of_mod_eq_zero this)
    have hr_lt : r < p := Nat.mod_lt c hp.pos
    have hc_eq : c = p * q + r := (Nat.div_add_mod c p).symm
    have hbc : blockCount T c = δ (c - 1) - δ c := by
      simp only [blockCount, δ, Nat.sub_add_cancel hc0]
    rw [hbc]
    have hcm1 : c - 1 = p * q + (r - 1) := by omega
    rw [hcm1, hc_eq, hδ_const q (r - 1) (by omega), hδ_const q r hr_lt, Nat.sub_self]
  · intro m hm
    rw [hconjT (p * m)]
    have hpm0 : 1 ≤ p * m := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero (by omega))
    have hbc : blockCount T (p * m) = δ (p * m - 1) - δ (p * m) := by
      simp only [blockCount, δ, Nat.sub_add_cancel hpm0]
    rw [hbc]
    have hpm1 : p * m - 1 = p * (m - 1) + (p - 1) := by
      have hp1' : 1 ≤ p := hp.one_le
      calc p * m - 1 = p * (m - 1 + 1) - 1 := by congr 2; omega
        _ = p * (m - 1) + p - 1 := by ring_nf
        _ = p * (m - 1) + (p - 1) := by omega
    rw [hpm1, hδ_const (m - 1) (p - 1) (by have := hp.pos; omega), hδpq (m - 1), hδpq m,
      show m - 1 + 1 = m by omega, blockCount]

/-- In characteristic `p`, tensoring any unipotent operator with `jordanBlock K p` lies in `I_p`. -/
theorem inIp_tensor_jordanBlock_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) :
    InIp p (TensorProduct.map f (jordanBlock K p)) :=
  (blockCount_tensor_jordanBlock_prime p hf).1

end CyclicShiftAndTensorIdeal

end OddPBarrier
