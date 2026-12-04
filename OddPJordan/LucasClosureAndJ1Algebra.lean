module

public import OddPJordan.TenHeller
public import OddPBarrier.Basic
public import OddPBarrier.ExteriorProd
public import Mathlib.Data.Nat.Choose.Lucas

set_option linter.style.header false

/-!
# Lucas Base-`p` Closure, `J_1`-Quotient Algebra `Ā(L)`, and Graded Tensor Induction

Formalizes the reviewed and fact-checked structural theorems from
`results/half-spin-oddp-solve.md` (§§5–7, `f21407e`, verified in
`results/half-spin-oddp-check.md`, `f21407e`) and
`results/half-spin-oddp-n1-extend.md` (§2, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-extend.md`, `632c10a`):

1. **Twisted cyclic induction & the tensor ideal `I_p`** (`solve.md` Lemma 5.1(b)):
   * `inIp_of_twistedCyclicOp`: any unipotent endomorphism conjugate to a twisted cyclic shift
     `twistedCyclicOp K p A` lies in `I_p`.
   * `inIp_tensor_right`, `inIp_tensor_left`: `I_p` is a two-sided tensor ideal on unipotent
     endomorphisms over fields of characteristic `p`.

2. **Exterior summand lemma, Lucas base-`p` closure, and parity consequences**
   (`solve.md` Cor. 2.3, Lemma 6.6, Prop. 6.7, Thms. 6.8–6.9):
   * `wedge_summand_of_choose_ne_zero`: if `b ≤ a` and `(a.choose b : K) ≠ 0`, then `⋀^a V` is an
     equivariant direct summand of `⋀^b V ⊗ ⋀^(a - b) V`, so
     `blockCount (extMap a f) c ≤ blockCount (TensorProduct.map (extMap b f) (extMap (a - b) f)) c`.
   * `lucas_parity_closure` & `lucas_parity_closure_lt_two_mul`: base-`p` closure from `< p`,
     symmetry `a ↦ d - a`, non-`p`-divisible binomial additions, and `p^j` (`2 * p^j ≤ d`).
   * `hasParity_extMap_of_bCore`, `n1_extEven_ge_two`, `n1_extOdd_eq_zero_of_parity`,
     `half_spin_sep_of_n1_extOdd_zero`, and `half_spin_sep_of_bCore`.

3. **The `J_1`-quotient Poincaré duality algebra `Ā(L)`** (`n1-extend.md` Lemma 2.2,
   Props. 2.3–2.4):
   * `n1_eq_finrank_ker_sub_ker_inf_range` & `finrank_j1Quot_eq_n1`:
     `n_1(f) = dim(ker(f - 1)) - dim(ker(f - 1) ∩ im(f - 1)) = dim J1Quot f`.
   * `j1QuotPairing_isPerfPair`: an invariant perfect pairing induces a perfect pairing on `J1Quot`.
   * `j1ExtMul`, `j1ExtMul_comm`, `j1ExtPairing_isPerfPair`: `Ā(L)` is a graded-commutative
     Poincaré duality algebra with `dim Ā^r(L) = n_1(Λ^r L)` and `dim Ā^0 = dim Ā^ℓ = 1`.
   * `j1ExtProdMap_injective`: the graded algebra map `Ā(L₁) ⊗ Ā(L₂) → Ā(L₁ ⊕ L₂)` is injective.

4. **Graded tensor induction & `Ten` ring homomorphism mod `I_p`** (`solve.md` Prop. 7.1,
   Lemma 7.2, Cor. 7.3):
   * `tenOp_prodMap_sameModIp`: `Ten(h₁ ⊕ h₂) ≡ Ten(h₁) ⊕ Ten(h₂) (mod I_p)`.
   * `tenOp_tensor_conj`: `Ten(h₁ ⊗ h₂) ≅ Ten(h₁) ⊗ Ten(h₂)`.
   * `tenOp_cyclicIndOp_inIp`: `Ten(Ind(h)) ∈ I_p`.
   * `extMap_cyclicIndOp_inIp_of_not_dvd` & `extMap_cyclicIndOp_sameModIp_tenOp`:
     for odd prime `p`, `Λ^a(Ind(h)) ∈ I_p` for `p ∤ a`, and
     `Λ^(p * b)(Ind(h)) ≡ Ten(Λ^b(h)) (mod I_p)`.
   * `extMap_jordanBlock_mul_prime_inIp` & `extMap_jordanBlock_mul_prime_sameModIp`:
     specialization to `J_{p * e}` (`e ≥ 1`).
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

/-! ### 1. Twisted cyclic shifts and the tensor ideal `I_p` -/

section TwistedCyclicAndIdealIp

variable {K : Type*} [Field K]

/-- Any unipotent endomorphism conjugate to `twistedCyclicOp K p A` lies in `I_p`: unipotency
forces each piece `A i` to be invertible and the monodromy `A 0 * prefixProd A (p - 1)` to be
unipotent, so `twistedCyclicOp_conj_cyclicIndOp` and `inIp_of_cyclic_pieces` apply. -/
theorem inIp_of_twistedCyclicOp (p : ℕ) [Fact p.Prime] [CharP K p] {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {u : Module.End K V} (hu : IsUnipotent u) (A : Fin p → Module.End K W)
    (e : V ≃ₗ[K] (Fin p → W)) (he : ∀ v, e (u v) = twistedCyclicOp K p A (e v)) :
    InIp p u := by
  classical
  have hp : p.Prime := Fact.out
  -- Each `A i` is injective, hence bijective on finite-dimensional `W`.
  have hu_inj : Function.Injective u := by
    let unitU : (Module.End K V)ˣ := hu.isUnit_one_add.unit
    have hEq : (unitU : Module.End K V) = u := by change 1 + (u - 1) = u; abel
    intro x y hxy
    have h1 := congrArg ((unitU⁻¹ : (Module.End K V)ˣ) : Module.End K V) hxy
    simp only [← Module.End.mul_apply, ← hEq, Units.inv_mul, Module.End.one_apply] at h1
    exact h1
  have htw_inj : Function.Injective (twistedCyclicOp K p A) := by
    intro w₁ w₂ hEq
    apply e.symm.injective
    apply hu_inj
    apply e.injective
    rw [he, he, e.apply_symm_apply, e.apply_symm_apply, hEq]
  have hA_bij : ∀ i : Fin p, Function.Bijective (A i) := fun i ↦ by
    have hinj : Function.Injective (A i) := by
      intro x y hxy
      let prev : Fin p := if h : i.1 = 0 then ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
        else ⟨i.1 - 1, by omega⟩
      have htw : twistedCyclicOp K p A (Pi.single prev x) =
          twistedCyclicOp K p A (Pi.single prev y) := by
        funext j
        dsimp only [twistedCyclicOp, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hj : j = i
        · subst hj
          by_cases hi0 : j.1 = 0
          · simp only [hi0, ↓reduceDIte, prev, Pi.single_eq_same, hxy]
          · simp only [hi0, ↓reduceDIte, prev, Pi.single_eq_same, hxy]
        · by_cases hj0 : j.1 = 0
          · have hne : (⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ : Fin p) ≠ prev := by
              intro hEq; apply hj
              by_cases hi0 : i.1 = 0
              · exact Fin.ext (by omega)
              · simp only [prev, hi0, ↓reduceDIte] at hEq
                have := congrArg Fin.val hEq; dsimp at this; omega
            simp only [hj0, ↓reduceDIte, Pi.single_eq_of_ne hne, map_zero]
          · have hne : (⟨j.1 - 1, by omega⟩ : Fin p) ≠ prev := by
              intro hEq; apply hj
              by_cases hi0 : i.1 = 0
              · simp only [prev, hi0, ↓reduceDIte] at hEq
                have := congrArg Fin.val hEq; dsimp at this; omega
              · simp only [prev, hi0, ↓reduceDIte] at hEq
                have := congrArg Fin.val hEq; dsimp at this; exact Fin.ext (by omega)
            simp only [hj0, ↓reduceDIte, Pi.single_eq_of_ne hne, map_zero]
      have hsing := htw_inj htw
      have hval := congrFun hsing prev
      simpa using hval
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Ainv : Fin p → Module.End K W := fun i ↦ (LinearEquiv.ofBijective (A i) (hA_bij i)).symm
  have hAI : ∀ i, A i * Ainv i = 1 := fun i ↦
    LinearMap.ext fun w ↦ (LinearEquiv.ofBijective (A i) (hA_bij i)).apply_symm_apply w
  have hIA : ∀ i, Ainv i * A i = 1 := fun i ↦
    LinearMap.ext fun w ↦ (LinearEquiv.ofBijective (A i) (hA_bij i)).symm_apply_apply w
  obtain ⟨etw, hetw⟩ := twistedCyclicOp_conj_cyclicIndOp p A Ainv hAI hIA
  let M := A ⟨0, hp.pos⟩ * prefixProd A (p - 1) (Nat.sub_lt hp.pos Nat.one_pos)
  let eAll : V ≃ₗ[K] (Fin p → W) := e.trans etw
  have heAll : ∀ v, eAll (u v) = cyclicIndOp K p M (eAll v) := fun v ↦ by
    simp only [eAll, LinearEquiv.trans_apply, he, hetw, M]
  -- Unipotency of `u` transfers to `cyclicIndOp K p M`, hence to `M`.
  have hM_unip : IsUnipotent M := by
    obtain ⟨N, hN⟩ := hu
    refine ⟨N, ?_⟩
    have hconj_sub : ∀ v, eAll ((u - 1) v) = (cyclicIndOp K p M - 1) (eAll v) := fun v ↦ by
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, heAll]
    have hconj_pow : ∀ (k : ℕ) v,
        eAll (((u - 1) ^ k) v) = ((cyclicIndOp K p M - 1) ^ k) (eAll v) := by
      intro k; induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, hconj_sub, ih, ← Module.End.mul_apply, ← pow_succ']
    have hcyc_nil : (cyclicIndOp K p M - 1) ^ N = 0 := by
      refine LinearMap.ext fun w ↦ ?_
      have h1 := hconj_pow N (eAll.symm w)
      rw [hN, LinearMap.zero_apply, map_zero, eAll.apply_symm_apply] at h1
      exact h1.symm
    have hpow_mul : ∀ k (w : Fin p → W) (i : Fin p),
        ((cyclicIndOp K p M - 1) ^ (p * k)) w i = ((M - 1) ^ k) (w i) := by
      intro k; induction k with
      | zero => intro w i; simp
      | succ k ih =>
        intro w i
        rw [Nat.mul_succ, pow_add, Module.End.mul_apply, ih, cyclicIndOp_sub_one_pow_p,
          pow_succ, Module.End.mul_apply]
    refine LinearMap.ext fun x ↦ ?_
    have h0 : ((cyclicIndOp K p M - 1) ^ (p * N)) (fun _ ↦ x) ⟨0, hp.pos⟩ = 0 := by
      rw [mul_comm, pow_mul, hcyc_nil]
      have : (0 : Module.End K (Fin p → W)) ^ p = 0 := zero_pow hp.ne_zero
      rw [this, LinearMap.zero_apply, Pi.zero_apply]
    rwa [hpow_mul N (fun _ ↦ x) ⟨0, hp.pos⟩] at h0
  exact inIp_of_cyclic_pieces p hM_unip eAll heAll

/-- Tensoring a unipotent operator with `cyclicIndOp K p g` lies in `I_p`
(`results/half-spin-oddp-solve.md` Lemma 5.1(b), `f21407e`). -/
theorem inIp_tensor_cyclicIndOp (p : ℕ) [Fact p.Prime] [CharP K p] {M W : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {f : Module.End K M} {g : Module.End K W} (hf : IsUnipotent f) (hg : IsUnipotent g) :
    InIp p (TensorProduct.map f (cyclicIndOp K p g)) := by
  have hp : p.Prime := Fact.out
  have hcyc_unip : IsUnipotent (cyclicIndOp K p g) := by
    obtain ⟨N, hN⟩ := hg
    refine ⟨p * N, ?_⟩
    have hpow : ∀ k (w : Fin p → W) (i : Fin p),
        ((cyclicIndOp K p g - 1) ^ (p * k)) w i = ((g - 1) ^ k) (w i) := by
      intro k; induction k with
      | zero => intro w i; simp
      | succ k ih =>
        intro w i
        rw [Nat.mul_succ, pow_add, Module.End.mul_apply, ih, cyclicIndOp_sub_one_pow_p,
          pow_succ, Module.End.mul_apply]
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    rw [hpow N w i, hN]; rfl
  have hten_unip : IsUnipotent (TensorProduct.map f (cyclicIndOp K p g)) := by
    rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p] at hf hcyc_unip ⊢
    obtain ⟨k₁, hk₁⟩ := hf
    obtain ⟨k₂, hk₂⟩ := hcyc_unip
    refine ⟨max k₁ k₂, ?_⟩
    have hpow : ∀ n : ℕ, (TensorProduct.map f (cyclicIndOp K p g)) ^ n =
        TensorProduct.map (f ^ n) (cyclicIndOp K p g ^ n) := by
      intro n; induction n with
      | zero => exact TensorProduct.ext' fun x y ↦ rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, pow_succ, ih]
        exact TensorProduct.ext' fun x y ↦ rfl
    have h1 : f ^ p ^ max k₁ k₂ = 1 := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_left k₁ k₂)
      rw [ht, pow_add, pow_mul, hk₁, one_pow]
    have h2 : cyclicIndOp K p g ^ p ^ max k₁ k₂ = 1 := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_right k₁ k₂)
      rw [ht, pow_add, pow_mul, hk₂, one_pow]
    rw [hpow, h1, h2]
    exact TensorProduct.ext' fun x y ↦ rfl
  let A : Fin p → Module.End K (M ⊗[K] W) := fun i ↦
    if i.1 = 0 then TensorProduct.map f g else TensorProduct.map f 1
  refine inIp_of_twistedCyclicOp p hten_unip A
    (TensorProduct.piRight K K M (fun _ : Fin p ↦ W)) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x w =>
    funext i
    simp only [TensorProduct.map_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      twistedCyclicOp, LinearMap.coe_mk, AddHom.coe_mk, A]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, cyclicIndOp, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul]
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, cyclicIndOp, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.map_tmul, Module.End.one_apply]
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- **Tensor ideal property of `I_p` (right)** (`results/half-spin-oddp-solve.md` Lemma 5.1(b),
`f21407e`): if `f` and `g` are unipotent in characteristic `p` and `InIp p g`, then
`InIp p (TensorProduct.map f g)`. -/
theorem inIp_tensor_right (p : ℕ) [Fact p.Prime] [CharP K p] {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g)
    (hgIp : InIp p g) : InIp p (TensorProduct.map f g) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨k, a, eg, hpos, heg, hcard⟩ := exists_piMap_jordanBlock hg
  intro c hc
  rw [blockCount_tensor_conj (f := f) (f' := f) (LinearEquiv.refl K M) eg (fun _ ↦ rfl) heg c,
    blockCount_tensor_piMap_right]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hdvd : p ∣ a j := by
    by_contra hndvd
    have hbc_pos : 0 < blockCount g (a j) := by
      rw [hcard (a j) (hpos j)]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    have h0 := hgIp (a j) hndvd
    omega
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    have := hpos j; rw [hm] at this; nlinarith
  have hJm_unip : IsUnipotent (jordanBlock K m) := ⟨m, by rw [jordanBlock_sub_one, shift_pow_self]⟩
  have hcyc_unip : IsUnipotent (cyclicIndOp K p (jordanBlock K m)) := by
    refine ⟨p * m, ?_⟩
    have hpow : ∀ t (w : Fin p → Fin m → K) (i : Fin p),
        ((cyclicIndOp K p (jordanBlock K m) - 1) ^ (p * t)) w i =
          ((jordanBlock K m - 1) ^ t) (w i) := by
      intro t; induction t with
      | zero => intro w i; simp
      | succ t ih =>
        intro w i
        rw [Nat.mul_succ, pow_add, Module.End.mul_apply, ih, cyclicIndOp_sub_one_pow_p,
          pow_succ, Module.End.mul_apply]
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    rw [hpow m w i, jordanBlock_sub_one, shift_pow_self]; rfl
  have hbc_eq : ∀ d, blockCount (jordanBlock K (a j)) d =
      blockCount (cyclicIndOp K p (jordanBlock K m)) d := fun d ↦ by
    rw [hm, blockCount_jordanBlock K (Nat.mul_pos hp.pos hm_pos) d,
      blockCount_cyclicIndOp_jordanBlock p hm_pos d]
  have hJa_unip : IsUnipotent (jordanBlock K (a j)) :=
    ⟨a j, by rw [jordanBlock_sub_one, shift_pow_self]⟩
  rw [blockCount_tensor_congr hf hf hJa_unip hcyc_unip (fun _ ↦ rfl) hbc_eq c]
  exact inIp_tensor_cyclicIndOp p hf hJm_unip c hc

/-- **Tensor ideal property of `I_p` (left)** (`results/half-spin-oddp-solve.md` Lemma 5.1(b),
`f21407e`): if `f` and `g` are unipotent in characteristic `p` and `InIp p f`, then
`InIp p (TensorProduct.map f g)`. -/
theorem inIp_tensor_left (p : ℕ) [Fact p.Prime] [CharP K p] {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g)
    (hfIp : InIp p f) : InIp p (TensorProduct.map f g) := by
  intro c hc
  rw [blockCount_tensor_comm]
  exact inIp_tensor_right p hg hf hfIp c hc

end TwistedCyclicAndIdealIp

/-! ### 2. Exterior summand lemma, Lucas base-`p` closure, and parity consequences -/

section WedgeSummandAndLucasClosure

variable {K : Type*} [Field K]

/-- Equivariant retraction lemma: if `ι : V →ₗ[K] W` and `π : W →ₗ[K] V` satisfy `π ∘ₗ ι = 1`
and both intertwine `g : End K V` with `h : End K W`, then `V` is an equivariant direct summand
of `W`, so `blockCount g c ≤ blockCount h c` for every `c`. -/
theorem blockCount_le_of_retract {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {g : Module.End K V} {h : Module.End K W}
    (ι : V →ₗ[K] W) (π : W →ₗ[K] V) (hπι : ∀ x, π (ι x) = x)
    (hι : ∀ x, ι (g x) = h (ι x)) (hπ : ∀ y, π (h y) = g (π y)) (c : ℕ) :
    blockCount g c ≤ blockCount h c := by
  have hker_inv : ∀ z ∈ LinearMap.ker π, h z ∈ LinearMap.ker π := fun z hz ↦ by
    rw [LinearMap.mem_ker, hπ, LinearMap.mem_ker.mp hz, map_zero]
  let hKer : Module.End K (LinearMap.ker π) := LinearMap.restrict h hker_inv
  let e : W ≃ₗ[K] V × LinearMap.ker π :=
    { toFun := fun y ↦ (π y, ⟨y - ι (π y), by rw [LinearMap.mem_ker, map_sub, hπι, sub_self]⟩)
      invFun := fun p ↦ ι p.1 + p.2.1
      map_add' := fun y₁ y₂ ↦ Prod.ext (map_add π y₁ y₂)
        (Subtype.ext (by simp [map_add]; abel))
      map_smul' := fun r y ↦ Prod.ext (map_smul π r y)
        (Subtype.ext (by simp [map_smul, smul_sub]))
      left_inv := fun y ↦ by dsimp; abel
      right_inv := fun ⟨x, ⟨z, hz⟩⟩ ↦ by
        have hπz : π z = 0 := LinearMap.mem_ker.mp hz
        refine Prod.ext ?_ (Subtype.ext ?_)
        · dsimp; rw [map_add, hπι, hπz, add_zero]
        · dsimp; rw [map_add, hπι, hπz, add_zero, add_sub_cancel_left] }
  have he : ∀ y, e (h y) = LinearMap.prodMap g hKer (e y) := fun y ↦ by
    refine Prod.ext (hπ y) (Subtype.ext ?_)
    change h y - ι (π (h y)) = h (y - ι (π y))
    rw [hπ, hι, map_sub]
  rw [blockCount_conj' h (LinearMap.prodMap g hKer) e he c, blockCount_prodMap]
  exact Nat.le_add_right _ _

/-- **Exterior summand lemma** (`results/half-spin-oddp-solve.md` Lemma 6.6, `f21407e`):
if `b ≤ a` and `(Nat.choose a b : K) ≠ 0`, then `⋀^a M` is a natural direct summand of
`⋀^b M ⊗ ⋀^(a - b) M` via the shuffle coproduct `Δ` and exterior multiplication `μ`
(`μ ∘ Δ = C(a, b) • id`). In particular,
`blockCount (extMap a f) c ≤ blockCount (TensorProduct.map (extMap b f) (extMap (a - b) f)) c`. -/
theorem wedge_summand_of_choose_ne_zero {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (f : Module.End K M) {a b : ℕ} (hba : b ≤ a) (hch : (a.choose b : K) ≠ 0) (c : ℕ) :
    blockCount (extMap a f) c ≤
      blockCount (TensorProduct.map (extMap b f) (extMap (a - b) f)) c := by
  classical
  have hsum : b + (a - b) = a := Nat.add_sub_of_le hba
  -- Multiplication `μ : ⋀^b M ⊗ ⋀^(a - b) M →ₗ[K] ⋀^a M`
  let castE : (⋀[K]^(b + (a - b)) M) ≃ₗ[K] (⋀[K]^a M) :=
    LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) hsum)
  let μ : (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) →ₗ[K] (⋀[K]^a M) :=
    TensorProduct.lift ((exteriorPower.wedge K M b (a - b)).compr₂ castE.toLinearMap)
  have hμ_ι : ∀ (u : Fin b → M) (w : Fin (a - b) → M),
      μ (exteriorPower.ιMulti K b u ⊗ₜ[K] exteriorPower.ιMulti K (a - b) w) =
        castE (exteriorPower.ιMulti K (b + (a - b)) (Fin.append u w)) := fun u w ↦ by
    simp only [μ, TensorProduct.lift.tmul, LinearMap.compr₂_apply, exteriorPower.wedge_ιMulti,
      LinearEquiv.coe_coe]
  have hcast_ext : ∀ (g : Module.End K M) (x : ⋀[K]^(b + (a - b)) M),
      extMap a g (castE x) = castE (extMap (b + (a - b)) g x) := by
    intro g
    have : ∀ {m n : ℕ} (h : m = n) (x : ⋀[K]^m M),
        extMap n g (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h) x) =
          LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h) (extMap m g x) := by
      rintro m n rfl x; rfl
    exact this hsum
  have hcast_ι : ∀ (v : Fin (b + (a - b)) → M),
      castE (exteriorPower.ιMulti K (b + (a - b)) v) =
        exteriorPower.ιMulti K a (v ∘ Fin.cast hsum.symm) := by
    have : ∀ {m n : ℕ} (h : m = n) (v : Fin m → M),
        LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d M) h) (exteriorPower.ιMulti K m v) =
          exteriorPower.ιMulti K n (v ∘ Fin.cast h.symm) := by
      rintro m n rfl v; rfl
    exact this hsum
  -- Naturality of `μ`
  have hμ_nat : ∀ z, μ (TensorProduct.map (extMap b f) (extMap (a - b) f) z) =
      extMap a f (μ z) := by
    have hcomp : μ.comp (TensorProduct.map (extMap b f) (extMap (a - b) f)) =
        (extMap a f).comp μ := by
      apply TensorProduct.ext'
      intro x y
      let L₁ : (⋀[K]^b M) →ₗ[K] (⋀[K]^(a - b) M) →ₗ[K] (⋀[K]^a M) :=
        LinearMap.mk₂ K (fun p q ↦ μ (extMap b f p ⊗ₜ[K] extMap (a - b) f q))
          (fun p₁ p₂ q ↦ by rw [map_add, TensorProduct.add_tmul, map_add])
          (fun r p q ↦ by rw [map_smul, ← TensorProduct.smul_tmul', map_smul])
          (fun p q₁ q₂ ↦ by rw [map_add, TensorProduct.tmul_add, map_add])
          (fun r p q ↦ by rw [map_smul, TensorProduct.tmul_smul, map_smul])
      let L₂ : (⋀[K]^b M) →ₗ[K] (⋀[K]^(a - b) M) →ₗ[K] (⋀[K]^a M) :=
        LinearMap.mk₂ K (fun p q ↦ extMap a f (μ (p ⊗ₜ[K] q)))
          (fun p₁ p₂ q ↦ by rw [TensorProduct.add_tmul, map_add, map_add])
          (fun r p q ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul])
          (fun p q₁ q₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add])
          (fun r p q ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul])
      have hL : L₁ = L₂ := by
        apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro u
        apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
        change μ (extMap b f (exteriorPower.ιMulti K b u) ⊗ₜ[K]
            extMap (a - b) f (exteriorPower.ιMulti K (a - b) w)) =
          extMap a f (μ (exteriorPower.ιMulti K b u ⊗ₜ[K] exteriorPower.ιMulti K (a - b) w))
        rw [extMap, extMap, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
          hμ_ι, hμ_ι, hcast_ext, extMap, exteriorPower.map_apply_ιMulti]
        congr 2
        funext k
        refine Fin.addCases ?_ ?_ k <;> intro j <;> simp
      exact LinearMap.congr_fun (LinearMap.congr_fun hL x) y
    intro z; exact LinearMap.congr_fun hcomp z
  -- For each `b`-subset `s` of `Fin a`, define the shuffle permutation `σ s : Perm (Fin a)`.
  let SubB := {s : Finset (Fin a) // s.card = b}
  have hsc : ∀ s : SubB, s.1ᶜ.card = a - b := fun s ↦ by
    have := Finset.card_compl s.1; simp only [Fintype.card_fin, s.2] at this; exact this
  let e₁ : ∀ s : SubB, Fin b ≃ {k : Fin a // k ∈ s.1} := fun s ↦
    (finCongr s.2.symm).trans s.1.equivFin.symm
  let e₂ : ∀ s : SubB, Fin (a - b) ≃ {k : Fin a // k ∉ s.1} := fun s ↦
    ((finCongr (hsc s).symm).trans s.1ᶜ.equivFin.symm).trans
      (Equiv.subtypeEquivRight fun k ↦ Finset.mem_compl)
  let σ : SubB → Equiv.Perm (Fin a) := fun s ↦
    ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr (e₁ s) (e₂ s)).trans (Equiv.sumCompl (· ∈ s.1)))
  have hσ_left : ∀ (s : SubB) (j : Fin b),
      σ s (Fin.cast hsum (Fin.castAdd (a - b) j)) = (e₁ s j).1 := fun s j ↦ by
    simp only [σ, Equiv.trans_apply, finCongr_apply]
    have hcast_eq : Fin.cast hsum.symm (Fin.cast hsum (Fin.castAdd (a - b) j)) =
        Fin.castAdd (a - b) j := Fin.ext rfl
    have hfin : finSumFinEquiv.symm (Fin.castAdd (a - b) j) = Sum.inl j := by
      apply finSumFinEquiv.injective; simp
    rw [hcast_eq, hfin]; rfl
  have hσ_right : ∀ (s : SubB) (j : Fin (a - b)),
      σ s (Fin.cast hsum (Fin.natAdd b j)) = (e₂ s j).1 := fun s j ↦ by
    simp only [σ, Equiv.trans_apply, finCongr_apply]
    have hcast_eq : Fin.cast hsum.symm (Fin.cast hsum (Fin.natAdd b j)) =
        Fin.natAdd b j := Fin.ext rfl
    have hfin : finSumFinEquiv.symm (Fin.natAdd b j) = Sum.inr j := by
      apply finSumFinEquiv.injective; simp
    rw [hcast_eq, hfin]; rfl
  -- Term function for `s : SubB`
  let term : SubB → (Fin a → M) → (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) := fun s v ↦
    (Equiv.Perm.sign (σ s)) •
      (exteriorPower.ιMulti K b (fun j ↦ v (e₁ s j).1) ⊗ₜ[K]
        exteriorPower.ιMulti K (a - b) (fun j ↦ v (e₂ s j).1))
  -- `term s v` is multilinear in `v`.
  have hterm_add : ∀ (s : SubB) (v : Fin a → M) (k : Fin a) (x y : M),
      term s (Function.update v k (x + y)) =
        term s (Function.update v k x) + term s (Function.update v k y) := fun s v k x y ↦ by
    dsimp only [term]
    rw [← smul_add]
    congr 1
    by_cases hk : k ∈ s.1
    · let j₀ : Fin b := (e₁ s).symm ⟨k, hk⟩
      have hj₀ : (e₁ s j₀).1 = k := congrArg Subtype.val ((e₁ s).apply_symm_apply ⟨k, hk⟩)
      have hL : ∀ w : M, (fun j ↦ Function.update v k w (e₁ s j).1) =
          Function.update (fun j ↦ v (e₁ s j).1) j₀ w := fun w ↦ by
        funext j
        by_cases hjj : j = j₀
        · subst hjj; simp [hj₀]
        · have hne : (e₁ s j).1 ≠ k :=
            fun hEq ↦ hjj ((e₁ s).injective (Subtype.ext (hEq.trans hj₀.symm)))
          rw [Function.update_of_ne hne, Function.update_of_ne hjj]
      have hR : ∀ w : M, (fun j ↦ Function.update v k w (e₂ s j).1) =
          (fun j ↦ v (e₂ s j).1) := fun w ↦ by
        funext j
        have hne : (e₂ s j).1 ≠ k := fun hEq ↦ (e₂ s j).2 (hEq ▸ hk)
        rw [Function.update_of_ne hne]
      rw [hL, hL, hL, hR, hR, hR, (exteriorPower.ιMulti K b).map_update_add, TensorProduct.add_tmul]
    · let j₀ : Fin (a - b) := (e₂ s).symm ⟨k, hk⟩
      have hj₀ : (e₂ s j₀).1 = k := congrArg Subtype.val ((e₂ s).apply_symm_apply ⟨k, hk⟩)
      have hL : ∀ w : M, (fun j ↦ Function.update v k w (e₁ s j).1) =
          (fun j ↦ v (e₁ s j).1) := fun w ↦ by
        funext j
        have hne : (e₁ s j).1 ≠ k := fun hEq ↦ hk (hEq ▸ (e₁ s j).2)
        rw [Function.update_of_ne hne]
      have hR : ∀ w : M, (fun j ↦ Function.update v k w (e₂ s j).1) =
          Function.update (fun j ↦ v (e₂ s j).1) j₀ w := fun w ↦ by
        funext j
        by_cases hjj : j = j₀
        · subst hjj; simp [hj₀]
        · have hne : (e₂ s j).1 ≠ k :=
            fun hEq ↦ hjj ((e₂ s).injective (Subtype.ext (hEq.trans hj₀.symm)))
          rw [Function.update_of_ne hne, Function.update_of_ne hjj]
      rw [hL, hL, hL, hR, hR, hR, (exteriorPower.ιMulti K (a - b)).map_update_add,
        TensorProduct.tmul_add]
  have hterm_smul : ∀ (s : SubB) (v : Fin a → M) (k : Fin a) (r : K) (x : M),
      term s (Function.update v k (r • x)) = r • term s (Function.update v k x) := by
    intro s v k r x
    dsimp only [term]
    rw [smul_comm]
    congr 1
    by_cases hk : k ∈ s.1
    · let j₀ : Fin b := (e₁ s).symm ⟨k, hk⟩
      have hj₀ : (e₁ s j₀).1 = k := congrArg Subtype.val ((e₁ s).apply_symm_apply ⟨k, hk⟩)
      have hL : ∀ w : M, (fun j ↦ Function.update v k w (e₁ s j).1) =
          Function.update (fun j ↦ v (e₁ s j).1) j₀ w := fun w ↦ by
        funext j
        by_cases hjj : j = j₀
        · subst hjj; simp [hj₀]
        · have hne : (e₁ s j).1 ≠ k :=
            fun hEq ↦ hjj ((e₁ s).injective (Subtype.ext (hEq.trans hj₀.symm)))
          rw [Function.update_of_ne hne, Function.update_of_ne hjj]
      have hR : ∀ w : M, (fun j ↦ Function.update v k w (e₂ s j).1) =
          (fun j ↦ v (e₂ s j).1) := fun w ↦ by
        funext j
        have hne : (e₂ s j).1 ≠ k := fun hEq ↦ (e₂ s j).2 (hEq ▸ hk)
        rw [Function.update_of_ne hne]
      rw [hL, hL, hR, hR, (exteriorPower.ιMulti K b).map_update_smul, TensorProduct.smul_tmul']
    · let j₀ : Fin (a - b) := (e₂ s).symm ⟨k, hk⟩
      have hj₀ : (e₂ s j₀).1 = k := congrArg Subtype.val ((e₂ s).apply_symm_apply ⟨k, hk⟩)
      have hL : ∀ w : M, (fun j ↦ Function.update v k w (e₁ s j).1) =
          (fun j ↦ v (e₁ s j).1) := fun w ↦ by
        funext j
        have hne : (e₁ s j).1 ≠ k := fun hEq ↦ hk (hEq ▸ (e₁ s j).2)
        rw [Function.update_of_ne hne]
      have hR : ∀ w : M, (fun j ↦ Function.update v k w (e₂ s j).1) =
          Function.update (fun j ↦ v (e₂ s j).1) j₀ w := fun w ↦ by
        funext j
        by_cases hjj : j = j₀
        · subst hjj; simp [hj₀]
        · have hne : (e₂ s j).1 ≠ k :=
            fun hEq ↦ hjj ((e₂ s).injective (Subtype.ext (hEq.trans hj₀.symm)))
          rw [Function.update_of_ne hne, Function.update_of_ne hjj]
      rw [hL, hL, hR, hR, (exteriorPower.ιMulti K (a - b)).map_update_smul, TensorProduct.tmul_smul]
  -- Shuffle coproduct `Δ : ⋀^a M →ₗ[K] ⋀^b M ⊗ ⋀^(a - b) M`
  let ΔAlt : M [⋀^Fin a]→ₗ[K] ((⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M)) :=
    AlternatingMap.mk
      (MultilinearMap.mk'
        (fun v ↦ ∑ s : SubB, term s v)
        (fun v k x y ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ hterm_add s v k x y)
        (fun v k r x ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ hterm_smul s v k r x))
      (fun v i j hv hij ↦ by
        change ∑ s : SubB, term s v = 0
        -- Define the involution `sw : SubB → SubB` induced by `Equiv.swap i j`.
        let swPerm : Equiv.Perm (Fin a) := Equiv.swap i j
        have hsw_v : ∀ k, v (swPerm k) = v k := fun k ↦ by
          by_cases hki : k = i
          · subst hki; simp [swPerm, hv]
          · by_cases hkj : k = j
            · subst hkj; simp [swPerm, hv]
            · simp [swPerm, Equiv.swap_apply_of_ne_of_ne hki hkj]
        let sw : SubB → SubB := fun s ↦ ⟨s.1.map swPerm.toEmbedding, by
          rw [Finset.card_map, s.2]⟩
        have hsw_invol : ∀ s : SubB, sw (sw s) = s := fun s ↦ by
          apply Subtype.ext; ext k
          simp [sw, swPerm]
        -- For every `s : SubB`, `term (sw s) v = - term s v`!
        have hterm_sw : ∀ s : SubB, term (sw s) v = -term s v := fun s ↦ by
          let τ₁ : Equiv.Perm (Fin b) :=
            (e₁ s).trans
              ((Equiv.subtypeEquiv swPerm fun k ↦ by
                  simp only [sw, Finset.mem_map, Equiv.coe_toEmbedding]
                  exact ⟨fun hk ↦ ⟨k, hk, rfl⟩, fun ⟨m, hm, hEq⟩ ↦ swPerm.injective hEq ▸ hm⟩).trans
                (e₁ (sw s)).symm)
          let τ₂ : Equiv.Perm (Fin (a - b)) :=
            (e₂ s).trans
              ((Equiv.subtypeEquiv swPerm fun k ↦ by
                  simp only [sw, Finset.mem_map, Equiv.coe_toEmbedding]
                  constructor
                  · rintro hk ⟨m, hm, hEq⟩; exact hk (swPerm.injective hEq ▸ hm)
                  · intro hnot hk; exact hnot ⟨k, hk, rfl⟩).trans
                (e₂ (sw s)).symm)
          have hτ₁_val : ∀ k : Fin b, (e₁ (sw s) (τ₁ k)).1 = swPerm (e₁ s k).1 := fun k ↦ by
            dsimp only [τ₁, Equiv.trans_apply]
            rw [Equiv.apply_symm_apply]; rfl
          have hτ₂_val : ∀ k : Fin (a - b), (e₂ (sw s) (τ₂ k)).1 = swPerm (e₂ s k).1 := fun k ↦ by
            dsimp only [τ₂, Equiv.trans_apply]
            rw [Equiv.apply_symm_apply]; rfl
          -- Build the block permutation `τ : Perm (Fin a)` combining `τ₁` and `τ₂`.
          let eAB : Fin a ≃ Fin b ⊕ Fin (a - b) := (finCongr hsum.symm).trans finSumFinEquiv.symm
          let τ : Equiv.Perm (Fin a) := eAB.trans ((Equiv.sumCongr τ₁ τ₂).trans eAB.symm)
          have hperm_eq : swPerm * σ s = σ (sw s) * τ := by
            ext k
            simp only [Equiv.Perm.mul_apply]
            have hk := eAB.symm_apply_apply k
            generalize eAB k = sAB at hk
            rw [← hk]
            rcases sAB with k₁ | k₂
            · have h1 : eAB.symm (Sum.inl k₁) = Fin.cast hsum (Fin.castAdd (a - b) k₁) := rfl
              have h2 : τ (eAB.symm (Sum.inl k₁)) =
                  Fin.cast hsum (Fin.castAdd (a - b) (τ₁ k₁)) := by
                simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
                  Sum.map_inl]; rfl
              rw [h2, h1, hσ_left, hσ_left, hτ₁_val]
            · have h1 : eAB.symm (Sum.inr k₂) = Fin.cast hsum (Fin.natAdd b k₂) := rfl
              have h2 : τ (eAB.symm (Sum.inr k₂)) =
                  Fin.cast hsum (Fin.natAdd b (τ₂ k₂)) := by
                simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
                  Sum.map_inr]; rfl
              rw [h2, h1, hσ_right, hσ_right, hτ₂_val]
          have hsign_τ : Equiv.Perm.sign τ = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
            have hconj : Equiv.Perm.sign τ =
                Equiv.Perm.sign (Equiv.sumCongr τ₁ τ₂) := by
              have hτ_eq : τ = Equiv.permCongr eAB.symm (Equiv.sumCongr τ₁ τ₂) := by
                ext x; simp [τ, Equiv.permCongr_apply]
              rw [hτ_eq, Equiv.Perm.sign_permCongr]
            rw [hconj, Equiv.Perm.sign_sumCongr]
          have hsign_rel : Equiv.Perm.sign (σ (sw s)) *
              (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂) = -(Equiv.Perm.sign (σ s)) := by
            have h1 := congrArg Equiv.Perm.sign hperm_eq
            rw [map_mul, map_mul, Equiv.Perm.sign_swap hij, hsign_τ] at h1
            simpa using h1.symm
          have hcomp₁ : (fun k ↦ v (e₁ (sw s) k).1) ∘ τ₁ = fun k ↦ v (e₁ s k).1 := by
            funext k; simp only [Function.comp_apply, hτ₁_val, hsw_v]
          have hcomp₂ : (fun k ↦ v (e₂ (sw s) k).1) ∘ τ₂ = fun k ↦ v (e₂ s k).1 := by
            funext k; simp only [Function.comp_apply, hτ₂_val, hsw_v]
          have hι₁ : exteriorPower.ιMulti K b (fun k ↦ v (e₁ s k).1) =
              Equiv.Perm.sign τ₁ • exteriorPower.ιMulti K b (fun k ↦ v (e₁ (sw s) k).1) := by
            rw [← hcomp₁, (exteriorPower.ιMulti K b).map_perm]
          have hι₂ : exteriorPower.ιMulti K (a - b) (fun k ↦ v (e₂ s k).1) =
              Equiv.Perm.sign τ₂ • exteriorPower.ιMulti K (a - b) (fun k ↦ v (e₂ (sw s) k).1) := by
            rw [← hcomp₂, (exteriorPower.ιMulti K (a - b)).map_perm]
          have hmul_self : ∀ ε : ℤˣ, ε * ε = 1 := Int.units_mul_self
          dsimp only [term]
          have htmul : ∀ (ε₁ ε₂ : ℤˣ) (p : ⋀[K]^b M) (q : ⋀[K]^(a - b) M),
              (ε₁ • p) ⊗ₜ[K] (ε₂ • q) = (ε₁ * ε₂) • (p ⊗ₜ[K] q) := fun ε₁ ε₂ p q ↦ by
            simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul K, TensorProduct.tmul_smul,
              ← TensorProduct.smul_tmul', smul_smul, Units.val_mul, Int.cast_mul, mul_comm]
          rw [hι₁, hι₂, htmul, ← mul_smul]
          have hε : Equiv.Perm.sign (σ (sw s)) =
              -(Equiv.Perm.sign (σ s) * (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂)) := by
            have := congrArg (· * (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂)) hsign_rel
            rw [mul_assoc, hmul_self, mul_one] at this
            simpa [neg_mul] using this
          rw [hε, Units.smul_def, Units.val_neg, neg_zsmul, ← Units.smul_def]
        -- If `sw s = s` then `term s v = 0` directly (both `i, j ∈ s` or both `∉ s`).
        -- Wait: we only need `term s v = 0` when `sw s = s`, and for `sw s ≠ s` pairs cancel!
        have hfix_zero : ∀ s : SubB, sw s = s → term s v = 0 := fun s hfix ↦ by
          dsimp only [term]
          by_cases hi : i ∈ s.1
          · have hj : j ∈ s.1 := by
              have : swPerm i ∈ (sw s).1 := Finset.mem_map_of_mem _ hi
              rw [hfix] at this; simpa [swPerm] using this
            let k₁ := (e₁ s).symm ⟨i, hi⟩
            let k₂ := (e₁ s).symm ⟨j, hj⟩
            have hk_ne : k₁ ≠ k₂ := fun hEq ↦ hij (by
              have := congrArg (fun k ↦ (e₁ s k).1) hEq
              simpa [k₁, k₂] using this)
            have h0 : exteriorPower.ιMulti K b (fun k ↦ v (e₁ s k).1) = 0 :=
              (exteriorPower.ιMulti K b).map_eq_zero_of_eq _ (i := k₁) (j := k₂) (by
                have h1 : (e₁ s k₁).1 = i := congrArg Subtype.val ((e₁ s).apply_symm_apply ⟨i, hi⟩)
                have h2 : (e₁ s k₂).1 = j := congrArg Subtype.val ((e₁ s).apply_symm_apply ⟨j, hj⟩)
                rw [h1, h2, hv]) hk_ne
            rw [h0, TensorProduct.zero_tmul, smul_zero]
          · have hj : j ∉ s.1 := fun hj ↦ by
              have : swPerm j ∈ (sw s).1 := Finset.mem_map_of_mem _ hj
              rw [hfix] at this; exact hi (by simpa [swPerm] using this)
            let k₁ := (e₂ s).symm ⟨i, hi⟩
            let k₂ := (e₂ s).symm ⟨j, hj⟩
            have hk_ne : k₁ ≠ k₂ := fun hEq ↦ hij (by
              have := congrArg (fun k ↦ (e₂ s k).1) hEq
              simpa [k₁, k₂] using this)
            have h0 : exteriorPower.ιMulti K (a - b) (fun k ↦ v (e₂ s k).1) = 0 :=
              (exteriorPower.ιMulti K (a - b)).map_eq_zero_of_eq _ (i := k₁) (j := k₂) (by
                have h1 : (e₂ s k₁).1 = i := congrArg Subtype.val ((e₂ s).apply_symm_apply ⟨i, hi⟩)
                have h2 : (e₂ s k₂).1 = j := congrArg Subtype.val ((e₂ s).apply_symm_apply ⟨j, hj⟩)
                rw [h1, h2, hv]) hk_ne
            rw [h0, TensorProduct.tmul_zero, smul_zero]
        -- Partition `SubB` into `i ∈ s, j ∉ s`, `j ∈ s, i ∉ s`, and `sw s = s`.
        let P₁ : Finset SubB := Finset.univ.filter fun s ↦ i ∈ s.1 ∧ j ∉ s.1
        let P₂ : Finset SubB := Finset.univ.filter fun s ↦ i ∉ s.1 ∧ j ∈ s.1
        let P₀ : Finset SubB := Finset.univ.filter fun s ↦ sw s = s
        have hpart : (Finset.univ : Finset SubB) = P₁ ∪ P₂ ∪ P₀ := by
          ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, P₁,
            P₂, P₀, true_iff]
          by_cases hi : i ∈ s.1 <;> by_cases hj : j ∈ s.1
          · right; apply Subtype.ext; ext k
            simp only [sw, Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨m, hm, rfl⟩
              by_cases hmi : m = i
              · subst hmi; simpa [swPerm] using hj
              · by_cases hmj : m = j
                · subst hmj; simpa [swPerm] using hi
                · rwa [Equiv.swap_apply_of_ne_of_ne hmi hmj]
            · intro hk
              refine ⟨swPerm k, ?_, by simp [swPerm]⟩
              by_cases hki : k = i
              · subst hki; simpa [swPerm] using hj
              · by_cases hkj : k = j
                · subst hkj; simpa [swPerm] using hi
                · rwa [Equiv.swap_apply_of_ne_of_ne hki hkj]
          · left; left; exact ⟨hi, hj⟩
          · left; right; exact ⟨hi, hj⟩
          · right; apply Subtype.ext; ext k
            simp only [sw, Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨m, hm, rfl⟩
              have hmi : m ≠ i := fun h ↦ hi (h ▸ hm)
              have hmj : m ≠ j := fun h ↦ hj (h ▸ hm)
              rwa [Equiv.swap_apply_of_ne_of_ne hmi hmj]
            · intro hk
              have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
              have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
              exact ⟨k, hk, Equiv.swap_apply_of_ne_of_ne hki hkj⟩
        have hdisj12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun s h1 h2 ↦
          (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        have hdisj120 : Disjoint (P₁ ∪ P₂) P₀ := Finset.disjoint_left.mpr fun s h12 h0 ↦ by
          have hfix := (Finset.mem_filter.mp h0).2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · have ⟨hi, hj⟩ := (Finset.mem_filter.mp h1).2
            have : swPerm i ∈ (sw s).1 := Finset.mem_map_of_mem _ hi
            rw [hfix] at this; exact hj (by simpa [swPerm] using this)
          · have ⟨hi, hj⟩ := (Finset.mem_filter.mp h2).2
            have : swPerm j ∈ (sw s).1 := Finset.mem_map_of_mem _ hj
            rw [hfix] at this; exact hi (by simpa [swPerm] using this)
        rw [hpart, Finset.sum_union hdisj120, Finset.sum_union hdisj12]
        have hsum0 : ∑ s ∈ P₀, term s v = 0 :=
          Finset.sum_eq_zero fun s hs ↦ hfix_zero s (Finset.mem_filter.mp hs).2
        have hsum2 : ∑ s ∈ P₂, term s v = -(∑ s ∈ P₁, term s v) := by
          rw [← Finset.sum_neg_distrib]
          refine (Finset.sum_bij (fun s _ ↦ sw s) ?_ ?_ ?_ ?_).symm
          · intro s hs
            have ⟨hi, hj⟩ := (Finset.mem_filter.mp hs).2
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · intro hi'; obtain ⟨m, hm, hEq⟩ := Finset.mem_map.mp hi'
              have hmj : m = j := swPerm.injective (by simpa [swPerm] using hEq)
              exact hj (hmj ▸ hm)
            · exact Finset.mem_map.mpr ⟨i, hi, by simp [swPerm]⟩
          · intro s₁ _ s₂ _ hEq
            have := congrArg sw hEq; rwa [hsw_invol, hsw_invol] at this
          · intro s hs
            have ⟨hi, hj⟩ := (Finset.mem_filter.mp hs).2
            refine ⟨sw s, ?_, hsw_invol s⟩
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · exact Finset.mem_map.mpr ⟨j, hj, by simp [swPerm]⟩
            · intro hj'; obtain ⟨m, hm, hEq⟩ := Finset.mem_map.mp hj'
              have hmi : m = i := swPerm.injective (by simpa [swPerm] using hEq)
              exact hi (hmi ▸ hm)
          · intro s _; exact (hterm_sw s).symm
        rw [hsum0, add_zero, hsum2, add_neg_cancel])
  let Δ : (⋀[K]^a M) →ₗ[K] ((⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M)) :=
    exteriorPower.alternatingMapLinearEquiv ΔAlt
  have hΔ_ι : ∀ v : Fin a → M, Δ (exteriorPower.ιMulti K a v) = ∑ s : SubB, term s v :=
    fun v ↦ by simp [Δ, ΔAlt]
  -- Naturality of `Δ`
  have hΔ_nat : ∀ x, Δ (extMap a f x) =
      TensorProduct.map (extMap b f) (extMap (a - b) f) (Δ x) := by
    have hcomp : Δ.comp (extMap a f) =
        (TensorProduct.map (extMap b f) (extMap (a - b) f)).comp Δ := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, extMap,
        exteriorPower.map_apply_ιMulti, hΔ_ι, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [term]
      rw [Units.smul_def, Units.smul_def, map_zsmul, TensorProduct.map_tmul,
        exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
      rfl
    intro x; exact LinearMap.congr_fun hcomp x
  -- Composition `μ ∘ Δ = (a.choose b : K) • id`
  have hμΔ : ∀ x, μ (Δ x) = (a.choose b : K) • x := by
    have hcomp : μ.comp Δ = (a.choose b : K) • LinearMap.id := by
      apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hΔ_ι, map_sum]
      have hterm_μ : ∀ s : SubB, μ (term s v) = exteriorPower.ιMulti K a v := fun s ↦ by
        dsimp only [term]
        rw [Units.smul_def, map_zsmul, ← Units.smul_def, hμ_ι, hcast_ι]
        have hcomp_v : Fin.append (fun j ↦ v (e₁ s j).1) (fun j ↦ v (e₂ s j).1) ∘
            Fin.cast hsum.symm = v ∘ σ s := by
          funext k
          simp only [Function.comp_apply]
          have hfin := Fin.addCases
            (motive := fun x ↦ Fin.append (fun j ↦ v (e₁ s j).1) (fun j ↦ v (e₂ s j).1) x =
              v (σ s (Fin.cast hsum x)))
            (fun j ↦ by simp [hσ_left])
            (fun j ↦ by simp [hσ_right])
            (Fin.cast hsum.symm k)
          simpa using hfin
        rw [hcomp_v, (exteriorPower.ιMulti K a).map_perm, ← mul_smul, Int.units_mul_self, one_smul]
      rw [Finset.sum_congr rfl fun s _ ↦ hterm_μ s, Finset.sum_const, Finset.card_univ]
      have hcard : Fintype.card SubB = a.choose b := by
        rw [Fintype.card_subtype]
        have hEq : (Finset.univ.filter fun x : Finset (Fin a) ↦ x.card = b) =
            Finset.powersetCard b (Finset.univ : Finset (Fin a)) := by
          ext x; simp [Finset.mem_powersetCard]
        rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard, Nat.cast_smul_eq_nsmul]
    intro x; exact LinearMap.congr_fun hcomp x
  -- Retract with `ι = (C(a, b) : K)⁻¹ • Δ` and `π = μ`.
  refine blockCount_le_of_retract ((a.choose b : K)⁻¹ • Δ) μ ?_ ?_ hμ_nat c
  · intro x
    simp only [LinearMap.smul_apply, map_smul, hμΔ, smul_smul, inv_mul_cancel₀ hch, one_smul]
  · intro x
    simp only [LinearMap.smul_apply, map_smul, hΔ_nat]

/-- Iterated Lucas congruence: `(m * p ^ j).choose (k * p ^ j) ≡ m.choose k [MOD p]`. -/
private lemma choose_mul_prime_pow_modEq {p : ℕ} [Fact p.Prime] (m k j : ℕ) :
    (m * p ^ j).choose (k * p ^ j) ≡ m.choose k [MOD p] := by
  induction j with
  | zero => simp [Nat.ModEq.refl]
  | succ j ih =>
    have h1 : (m * p ^ (j + 1)).choose (k * p ^ (j + 1)) =
        (p * (m * p ^ j)).choose (p * (k * p ^ j)) := by ring_nf
    rw [h1]
    exact (Choose.choose_mul_mul_modEq_choose_nat (p := p)).trans ih

/-- **Lucas base-`p` closure** (`results/half-spin-oddp-solve.md` Prop. 6.7, `f21407e`):
let `p` be a prime, `d : ℕ`, and `𝒜 : Set ℕ` satisfy:
1. `𝒜` contains `[0, p - 1] ∩ [0, d]`,
2. `𝒜` is symmetric under `a ↦ d - a` on `[0, d]`,
3. `𝒜` is closed under `(b, a - b) ↦ a` whenever `¬ p ∣ a.choose b`,
4. `𝒜` contains `p ^ j` for every `j ≥ 1` with `2 * p ^ j ≤ d`.
Then `𝒜` contains every `a ≤ d`. -/
theorem lucas_parity_closure (p : ℕ) [Fact p.Prime] (d : ℕ) (𝒜 : Set ℕ)
    (hlow : ∀ a, a < p → a ≤ d → a ∈ 𝒜)
    (hsym : ∀ a, a ≤ d → a ∈ 𝒜 → d - a ∈ 𝒜)
    (hadd : ∀ a b, b ≤ a → a ≤ d → b ∈ 𝒜 → (a - b) ∈ 𝒜 → ¬ p ∣ a.choose b → a ∈ 𝒜)
    (hpow : ∀ j, 1 ≤ j → 2 * p ^ j ≤ d → p ^ j ∈ 𝒜) :
    ∀ a, a ≤ d → a ∈ 𝒜 := by
  have hp : p.Prime := Fact.out
  -- First prove `a ∈ 𝒜` for all `a` with `2 * a ≤ d` by strong induction on `a`.
  have hle : ∀ a, 2 * a ≤ d → a ∈ 𝒜 := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro hhalf
      have ha : a ≤ d := by omega
      by_cases hlt : a < p
      · exact hlow a hlt ha
      · by_cases hdvd : p ∣ a
        · have ha_pos : 0 < a := by have := hp.two_le; omega
          have hex : ∃ j m, 1 ≤ j ∧ 1 ≤ m ∧ ¬ p ∣ m ∧ a = m * p ^ j := by
            have hfac : ∀ t, 0 < t → ∃ j m, 1 ≤ m ∧ ¬ p ∣ m ∧ t = m * p ^ j := by
              intro t
              induction t using Nat.strong_induction_on with
              | h t iht =>
                intro ht
                by_cases hpt : p ∣ t
                · obtain ⟨t', rfl⟩ := hpt
                  have ht'_pos : 0 < t' := by nlinarith [hp.two_le]
                  have ht'_lt : t' < p * t' := by nlinarith [hp.two_le]
                  obtain ⟨j, m, hm1, hpm, hEq⟩ := iht t' ht'_lt ht'_pos
                  exact ⟨j + 1, m, hm1, hpm, by rw [hEq]; ring⟩
                · exact ⟨0, t, ht, hpt, by simp⟩
            obtain ⟨j, m, hm1, hpm, hEq⟩ := hfac a ha_pos
            have hj1 : 1 ≤ j := by
              by_contra hj0
              have hjz : j = 0 := by omega
              rw [hjz, pow_zero, mul_one] at hEq
              exact hpm (hEq ▸ hdvd)
            exact ⟨j, m, hj1, hm1, hpm, hEq⟩
          obtain ⟨j, m, hj1, hm1, hpm, ha_eq⟩ := hex
          by_cases hm_one : m = 1
          · rw [ha_eq, hm_one, one_mul]
            exact hpow j hj1 (by rw [ha_eq, hm_one, one_mul] at hhalf; omega)
          · have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
            have hm2 : 2 ≤ m := by omega
            by_cases hmp : m < p
            · let b := p ^ j
              have hb_pos : 0 < b := hpj_pos
              have hba : b < a := by change p ^ j < a; rw [ha_eq]; nlinarith
              have hch_ndvd : ¬ p ∣ a.choose b := by
                have hmod : a.choose b ≡ m.choose 1 [MOD p] := by
                  rw [ha_eq]; simpa [b] using choose_mul_prime_pow_modEq (p := p) m 1 j
                rw [Nat.choose_one_right] at hmod
                intro hd
                exact hpm (Nat.dvd_iff_mod_eq_zero.mpr
                  (Eq.trans hmod.symm (Nat.dvd_iff_mod_eq_zero.mp hd)))
              exact hadd a b hba.le ha (ih b hba (by omega))
                (ih (a - b) (by omega) (by omega)) hch_ndvd
            · let r := m % p
              have hr_pos : 0 < r := by
                by_contra h0; exact hpm (Nat.dvd_of_mod_eq_zero (by omega))
              have hr_lt : r < p := Nat.mod_lt m hp.pos
              have hr_lt_m : r < m := lt_of_lt_of_le hr_lt (not_lt.mp hmp)
              let b := r * p ^ j
              have hb_pos : 0 < b := Nat.mul_pos hr_pos hpj_pos
              have hba : b < a := by
                change r * p ^ j < a; rw [ha_eq]
                exact Nat.mul_lt_mul_of_pos_right hr_lt_m hpj_pos
              have hch_ndvd : ¬ p ∣ a.choose b := by
                have hmod1 : a.choose b ≡ m.choose r [MOD p] := by
                  rw [ha_eq]; exact choose_mul_prime_pow_modEq (p := p) m r j
                have hmod2 : m.choose r ≡ (m % p).choose (r % p) * (m / p).choose (r / p) [MOD p] :=
                  Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
                have hmod3 : (m % p).choose (r % p) * (m / p).choose (r / p) = 1 := by
                  rw [Nat.mod_eq_of_lt hr_lt, Nat.div_eq_of_lt hr_lt, Nat.choose_zero_right,
                    Nat.choose_self, mul_one]
                rw [hmod3] at hmod2
                have hmod : a.choose b ≡ 1 [MOD p] := hmod1.trans hmod2
                intro hd
                have h10 : 1 % p = 0 :=
                  Eq.trans hmod.symm (Nat.dvd_iff_mod_eq_zero.mp hd)
                rw [Nat.mod_eq_of_lt hp.one_lt] at h10
                exact one_ne_zero h10
              exact hadd a b hba.le ha (ih b hba (by omega))
                (ih (a - b) (by omega) (by omega)) hch_ndvd
        · let b := a % p
          have hb_pos : 0 < b := by
            by_contra h0; exact hdvd (Nat.dvd_of_mod_eq_zero (by omega))
          have hb_lt_p : b < p := Nat.mod_lt a hp.pos
          have hba : b < a := lt_of_lt_of_le hb_lt_p (not_lt.mp hlt)
          have hch_ndvd : ¬ p ∣ a.choose b := by
            have hmod : a.choose b ≡ (a % p).choose (b % p) * (a / p).choose (b / p) [MOD p] :=
              Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
            rw [Nat.mod_eq_of_lt hb_lt_p, Nat.div_eq_of_lt hb_lt_p, Nat.choose_zero_right,
              Nat.choose_self, mul_one] at hmod
            intro hd
            have h10 : 1 % p = 0 := Eq.trans hmod.symm (Nat.dvd_iff_mod_eq_zero.mp hd)
            rw [Nat.mod_eq_of_lt hp.one_lt] at h10
            exact one_ne_zero h10
          exact hadd a b hba.le ha (ih b hba (by omega))
            (ih (a - b) (by omega) (by omega)) hch_ndvd
  intro a ha
  by_cases hhalf : 2 * a ≤ d
  · exact hle a hhalf
  · have hda : 2 * (d - a) ≤ d := by omega
    rw [← Nat.sub_sub_self ha]
    exact hsym (d - a) (Nat.sub_le d a) (hle (d - a) hda)

/-- For `d < 2 * p`, the prime-power condition in `lucas_parity_closure` is vacuous. -/
theorem lucas_parity_closure_lt_two_mul (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : d < 2 * p)
    (𝒜 : Set ℕ)
    (hlow : ∀ a, a < p → a ≤ d → a ∈ 𝒜)
    (hsym : ∀ a, a ≤ d → a ∈ 𝒜 → d - a ∈ 𝒜)
    (hadd : ∀ a b, b ≤ a → a ≤ d → b ∈ 𝒜 → (a - b) ∈ 𝒜 → ¬ p ∣ a.choose b → a ∈ 𝒜) :
    ∀ a, a ≤ d → a ∈ 𝒜 :=
  lucas_parity_closure p d 𝒜 hlow hsym hadd fun j hj hle ↦ by
    have hp : p.Prime := Fact.out
    have hpow : p ≤ p ^ j := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
    omega

/-- **Parity law `(A)` for tensor products of Jordan blocks**
(`results/half-spin-oddp-solve.md` Thm. 5.2, `f21407e`):
for all `m, n, c` not divisible by `p`, every non-`p`-divisible block `J_c` of `J_m ⊗ J_n`
satisfies `c ≡ m + n - 1 (mod 2)`. -/
def TensorParityLaw (K : Type*) [Field K] (p : ℕ) : Prop :=
  ∀ m n c : ℕ, ¬ p ∣ m → ¬ p ∣ n → ¬ p ∣ c →
    0 < blockCount (TensorProduct.map (jordanBlock K m) (jordanBlock K n)) c →
    (c : ZMod 2) = ((m + n - 1 : ℕ) : ZMod 2)

/-- Under `TensorParityLaw K p`, `HasParity` multiplies across tensor products of arbitrary
unipotent operators: `HasParity p f ε₁ → HasParity p g ε₂ → HasParity p (f ⊗ g) (ε₁ + ε₂ + 1)`. -/
theorem hasParity_tensor_of_tensorParityLaw (p : ℕ) [Fact p.Prime] [CharP K p]
    (hA : TensorParityLaw K p) {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {f : Module.End K M} {g : Module.End K N} (hf : IsUnipotent f) (hg : IsUnipotent g)
    {ε₁ ε₂ : ZMod 2} (hpf : HasParity p f ε₁) (hpg : HasParity p g ε₂) :
    HasParity p (TensorProduct.map f g) (ε₁ + ε₂ + 1) := by
  classical
  intro c hc hne
  obtain ⟨k₁, a, ef, ha_pos, hef, ha_card⟩ := exists_piMap_jordanBlock hf
  obtain ⟨k₂, b, eg, hb_pos, heg, hb_card⟩ := exists_piMap_jordanBlock hg
  rw [blockCount_tensor_conj ef eg hef heg c, blockCount_tensor_piMap_left] at hne
  simp_rw [blockCount_tensor_piMap_right] at hne
  have hsum_pos : 0 < ∑ i : Fin k₁, ∑ j : Fin k₂,
      blockCount (TensorProduct.map (jordanBlock K (a i)) (jordanBlock K (b j))) c :=
    Nat.pos_of_ne_zero hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hpos_ij : 0 < blockCount (TensorProduct.map (jordanBlock K (a i)) (jordanBlock K (b j))) c :=
    Nat.pos_of_ne_zero hj
  have hai_ndvd : ¬ p ∣ a i := by
    intro hdvd
    have hJa_unip : IsUnipotent (jordanBlock K (a i)) :=
      ⟨a i, by rw [jordanBlock_sub_one, shift_pow_self]⟩
    have hJb_unip : IsUnipotent (jordanBlock K (b j)) :=
      ⟨b j, by rw [jordanBlock_sub_one, shift_pow_self]⟩
    have hJa_ip : InIp p (jordanBlock K (a i)) := fun d hd ↦ by
      rw [blockCount_jordanBlock K (ha_pos i) d]
      have hne_da : d ≠ a i := fun hEq ↦ hd (hEq ▸ hdvd)
      simp [hne_da]
    have h0 := inIp_tensor_left p hJa_unip hJb_unip hJa_ip c hc
    omega
  have hbj_ndvd : ¬ p ∣ b j := by
    intro hdvd
    have hJa_unip : IsUnipotent (jordanBlock K (a i)) :=
      ⟨a i, by rw [jordanBlock_sub_one, shift_pow_self]⟩
    have hJb_unip : IsUnipotent (jordanBlock K (b j)) :=
      ⟨b j, by rw [jordanBlock_sub_one, shift_pow_self]⟩
    have hJb_ip : InIp p (jordanBlock K (b j)) := fun d hd ↦ by
      rw [blockCount_jordanBlock K (hb_pos j) d]
      have hne_db : d ≠ b j := fun hEq ↦ hd (hEq ▸ hdvd)
      simp [hne_db]
    have h0 := inIp_tensor_right p hJa_unip hJb_unip hJb_ip c hc
    omega
  have ha_par : (a i : ZMod 2) = ε₁ := by
    apply hpf (a i) hai_ndvd
    rw [ha_card (a i) (ha_pos i)]
    refine (Finset.card_pos.mpr ?_).ne'
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hb_par : (b j : ZMod 2) = ε₂ := by
    apply hpg (b j) hbj_ndvd
    rw [hb_card (b j) (hb_pos j)]
    refine (Finset.card_pos.mpr ?_).ne'
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  have hc_par := hA (a i) (b j) c hai_ndvd hbj_ndvd hc hpos_ij
  have hge1 : 1 ≤ a i + b j := by have := ha_pos i; omega
  rw [hc_par, Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one, ha_par, hb_par]
  have hsub_add : ∀ x : ZMod 2, x - 1 = x + 1 := fun x ↦ by fin_cases x <;> decide
  exact hsub_add (ε₁ + ε₂)

/-- **Reduction of full exterior parity `(B)` to `(B_core)` and below-`p` parity**
(`results/half-spin-oddp-solve.md` Prop. 6.7 & Thm. 6.9, `f21407e`):
given `TensorParityLaw K p`, if `f` is unipotent on an even-dimensional space `M`, satisfies
`HasParity p (extMap r f) ((r + 1 : ℕ) : ZMod 2)` for `r < p`, and satisfies `(B_core)` at
all `p ^ j` with `j ≥ 1` and `2 * p ^ j ≤ finrank K M`, then `HasParity p (extMap a f)
((a + 1 : ℕ) : ZMod 2)` holds for EVERY `a ≤ finrank K M`. -/
theorem hasParity_extMap_of_bCore (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (hA : TensorParityLaw K p) {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) (hd_even : Even (finrank K M))
    (hlow : ∀ r, r < p → r ≤ finrank K M →
      HasParity p (extMap r f) ((r + 1 : ℕ) : ZMod 2))
    (hcore : ∀ j, 1 ≤ j → 2 * p ^ j ≤ finrank K M →
      HasParity p (extMap (p ^ j) f) 0) :
    ∀ a, a ≤ finrank K M → HasParity p (extMap a f) ((a + 1 : ℕ) : ZMod 2) := by
  let d := finrank K M
  let 𝒜 : Set ℕ := {a | HasParity p (extMap a f) ((a + 1 : ℕ) : ZMod 2)}
  refine lucas_parity_closure p d 𝒜 hlow ?_ ?_ ?_
  · intro a ha ha_mem c hc hne
    have hcompl := blockCount_extMap_compl hf (Nat.sub_add_cancel ha) c
    rw [hcompl] at hne
    have hpar := ha_mem c hc hne
    rw [hpar]
    rcases hd_even with ⟨t, ht⟩
    have hEq : (d - a + 1 : ℕ) % 2 = (a + 1) % 2 := by omega
    have hcast : ∀ m : ℕ, (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := fun m ↦ by
      conv_lhs => rw [← Nat.div_add_mod m 2]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add]
    rw [hcast (a + 1), hcast (d - a + 1), hEq]
  · intro a b hba _ hb hab hch
    have hch_K : (a.choose b : K) ≠ 0 := fun h0 ↦ hch ((CharP.cast_eq_zero_iff K p _).mp h0)
    have hten := hasParity_tensor_of_tensorParityLaw p hA
      (isUnipotent_extMap p hf b) (isUnipotent_extMap p hf (a - b)) hb hab
    intro c hc hne
    have hle := wedge_summand_of_choose_ne_zero f hba hch_K c
    have hten_ne : blockCount (TensorProduct.map (extMap b f) (extMap (a - b) f)) c ≠ 0 := by omega
    have hpar := hten c hc hten_ne
    rw [hpar]
    have hsum : b + (a - b) = a := Nat.add_sub_of_le hba
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc ((b + 1 : ℕ) : ZMod 2) + ((a - b + 1 : ℕ) : ZMod 2) + 1
        = ((b + (a - b) : ℕ) : ZMod 2) + 2 + 1 := by push_cast; ring
      _ = ((a + 1 : ℕ) : ZMod 2) := by rw [hsum, h2, add_zero]; push_cast; rfl
  · intro j hj hle
    have hpj_odd : Odd (p ^ j) := hp_odd.pow
    have hpar0 : ((p ^ j + 1 : ℕ) : ZMod 2) = 0 := by
      rcases hpj_odd with ⟨t, ht⟩
      rw [ht]
      have hEq : (2 * t + 1 + 1 : ℕ) = 2 * (t + 1) := by omega
      rw [hEq, Nat.cast_mul, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
    change HasParity p (extMap (p ^ j) f) ((p ^ j + 1 : ℕ) : ZMod 2)
    rw [hpar0]
    exact hcore j hj hle

/-- **Corollary 2.3 (lower bound on `n_1(S⁺)`)** (`results/half-spin-oddp-solve.md` Cor. 2.3,
`f21407e`): if `M` has even dimension `≥ 2` and `f` is unipotent, then `2 ≤ n_1(Λ^ev f)`. -/
theorem n1_extEven_ge_two {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f)
    (heven : Even (finrank K M)) (h2 : 2 ≤ finrank K M) :
    2 ≤ n1 (extEven f) := by
  classical
  dsimp [n1]
  rw [extEven, blockCount_piMap]
  let r₀ : {r : Fin (finrank K M + 1) // Even r.1} := ⟨⟨0, by omega⟩, ⟨0, rfl⟩⟩
  let r₁ : {r : Fin (finrank K M + 1) // Even r.1} := ⟨⟨finrank K M, by omega⟩, heven⟩
  have hne : r₀ ≠ r₁ := fun h ↦ by
    have := congrArg (fun x ↦ x.1.1) h; dsimp [r₀, r₁] at this; omega
  have hsub : ({r₀, r₁} : Finset {r : Fin (finrank K M + 1) // Even r.1}) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun r : {r : Fin (finrank K M + 1) // Even r.1} ↦ blockCount (extMap r.1.1 f) 1)
    (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne] at hle
  have h0 : blockCount (extMap r₀.1.1 f) 1 = 1 := by
    change blockCount (extMap 0 f) 1 = 1
    rw [blockCount_extMap_zero]; simp
  have h1 : blockCount (extMap r₁.1.1 f) 1 = 1 := by
    change blockCount (extMap (finrank K M) f) 1 = 1
    rw [blockCount_extMap_finrank hf]; simp
  omega

/-- If every odd exterior power `Λ^r(f)` has only even non-`p`-divisible blocks, then
`n_1(Λ^odd f) = 0`. -/
theorem n1_extOdd_eq_zero_of_parity (p : ℕ) [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (f : Module.End K M)
    (hodd : ∀ r : Fin (finrank K M + 1), Odd r.1 → HasParity p (extMap r.1 f) 0) :
    n1 (extOdd f) = 0 := by
  have hp : p.Prime := Fact.out
  dsimp [n1]
  rw [extOdd, blockCount_piMap]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_contra hne
  have hndvd : ¬ p ∣ 1 := by
    intro hd; have := Nat.le_of_dvd one_pos hd; have := hp.two_le; omega
  have h10 := hodd r.1 r.2 1 hndvd hne
  simp at h10

/-- **Half-spin separation from `n_1(Λ^odd f) = 0`** (`results/half-spin-oddp-solve.md` Cor. 2.3,
`f21407e`): if `M` has even dimension `≥ 2`, `f` is unipotent, and `n_1(Λ^odd f) = 0`, then
`Λ^ev(f)` and `Λ^odd(f)` are NOT conjugate (`S⁺ ≇ S⁻`). -/
theorem half_spin_sep_of_n1_extOdd_zero {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f)
    (heven : Even (finrank K M)) (h2 : 2 ≤ finrank K M)
    (hn1 : n1 (extOdd f) = 0) :
    ¬ ∃ e : ExtEven K M ≃ₗ[K] ExtOdd K M, ∀ x, e (extEven f x) = extOdd f (e x) := by
  rintro ⟨e, he⟩
  have hEq : n1 (extEven f) = n1 (extOdd f) := blockCount_conj' _ _ e he 1
  have hge := n1_extEven_ge_two hf heven h2
  omega

/-- **Half-spin separation from `(A)` + below-`p` parity + `(B_core)`**
(`results/half-spin-oddp-solve.md` Thms. 6.8–6.9, `f21407e`). -/
theorem half_spin_sep_of_bCore (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (hA : TensorParityLaw K p) {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f)
    (heven : Even (finrank K M)) (h2 : 2 ≤ finrank K M)
    (hlow : ∀ r, r < p → r ≤ finrank K M →
      HasParity p (extMap r f) ((r + 1 : ℕ) : ZMod 2))
    (hcore : ∀ j, 1 ≤ j → 2 * p ^ j ≤ finrank K M →
      HasParity p (extMap (p ^ j) f) 0) :
    n1 (extOdd f) = 0 ∧
      ¬ ∃ e : ExtEven K M ≃ₗ[K] ExtOdd K M, ∀ x, e (extEven f x) = extOdd f (e x) := by
  have hall := hasParity_extMap_of_bCore p hp_odd hA hf heven hlow hcore
  have hn1 : n1 (extOdd f) = 0 := by
    refine n1_extOdd_eq_zero_of_parity p f fun r hr ↦ ?_
    have hpar := hall r.1 (Nat.lt_succ_iff.mp r.2)
    have hzero : ((r.1 + 1 : ℕ) : ZMod 2) = 0 := by
      rcases hr with ⟨t, ht⟩
      rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
      have h2z : (2 : ZMod 2) = 0 := rfl
      rw [h2z, zero_mul]
    rwa [hzero] at hpar
  exact ⟨hn1, half_spin_sep_of_n1_extOdd_zero hf heven h2 hn1⟩

end WedgeSummandAndLucasClosure

/-! ### 3. The `J_1`-quotient Poincaré duality algebra `Ā(L)` -/

section J1QuotientAlgebra

variable {K : Type*} [Field K]

/-- The invariant subspace `M^G = ker (f - 1)` of an endomorphism `f`. -/
def invSub {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) : Submodule K M :=
  LinearMap.ker (f - 1)

/-- The radical `R(f) = ker (f - 1) ∩ im (f - 1)` viewed as a submodule of `invSub f`. -/
def radInv {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) :
    Submodule K (invSub f) :=
  (LinearMap.ker (f - 1) ⊓ LinearMap.range (f - 1)).comap (invSub f).subtype

/-- The `J_1`-quotient space `Ā(f) = ker (f - 1) / (ker (f - 1) ∩ im (f - 1))`
(`results/half-spin-oddp-n1-extend.md` §2.2, `632c10a`). -/
abbrev J1Quot {M : Type*} [AddCommGroup M] [Module K M] (f : Module.End K M) : Type _ :=
  invSub f ⧸ radInv f

/-- **Lemma 2.2 (first half)** (`results/half-spin-oddp-n1-extend.md` §2.2, `632c10a`):
`n_1(f) = dim ker(f - 1) - dim (ker(f - 1) ∩ im(f - 1))`. -/
theorem n1_eq_finrank_ker_sub_ker_inf_range {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (f : Module.End K M) :
    n1 f = finrank K (LinearMap.ker (f - 1)) -
      finrank K (LinearMap.ker (f - 1) ⊓ LinearMap.range (f - 1) : Submodule K M) := by
  have h0 := rankSeq_sub_succ_eq_finrank_ker_inf_range f 0
  have h1 := rankSeq_sub_succ_eq_finrank_ker_inf_range f 1
  have hr0 : LinearMap.range ((f - 1) ^ 0) = ⊤ := by
    rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id]
  rw [hr0, inf_top_eq] at h0
  rw [pow_one] at h1
  change (rankSeq f 0 - rankSeq f 1) - (rankSeq f 1 - rankSeq f 2) = _
  rw [h0, h1]

/-- `dim J1Quot f = n_1(f)` (`results/half-spin-oddp-n1-extend.md` Lemma 2.2, `632c10a`). -/
theorem finrank_j1Quot_eq_n1 {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] (f : Module.End K M) :
    finrank K (J1Quot f) = n1 f := by
  have hquot := Submodule.finrank_quotient_add_finrank (radInv f)
  have hrad : finrank K (radInv f) =
      finrank K (LinearMap.ker (f - 1) ⊓ LinearMap.range (f - 1) : Submodule K M) := by
    let e : radInv f ≃ₗ[K] (LinearMap.ker (f - 1) ⊓ LinearMap.range (f - 1) : Submodule K M) :=
      { toFun := fun v ↦ ⟨v.1.1, v.2⟩
        invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  rw [n1_eq_finrank_ker_sub_ker_inf_range]
  change finrank K (invSub f ⧸ radInv f) = finrank K (invSub f) - _
  omega

/-- Helper: on a finite-dimensional space `Q`, any nonzero vector has a dual functional sending
it to `1`. -/
private lemma exists_functional_eq_one {Q : Type*} [AddCommGroup Q] [Module K Q]
    [FiniteDimensional K Q] {v : Q} (hv : v ≠ 0) :
    ∃ ψ : Q →ₗ[K] K, ψ v = 1 := by
  let eQ := (Module.finBasis K Q).equivFun
  have hne : eQ v ≠ 0 := fun h ↦ hv (eQ.injective (by simpa using h))
  have hex : ∃ i, eQ v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  refine ⟨((eQ v i)⁻¹ • LinearMap.proj i).comp eQ.toLinearMap, ?_⟩
  simp [inv_mul_cancel₀ hi]

/-- **Lemma 2.2 (second half)** (`results/half-spin-oddp-n1-extend.md` §2.2, `632c10a`):
if `B : M →ₗ[K] M' →ₗ[K] K` is a perfect `(f, g)`-invariant pairing (with `f, g` bijective),
then for `x ∈ invSub f`, `(∀ y ∈ invSub g, B x y = 0) ↔ x ∈ LinearMap.range (f - 1)`. -/
theorem pairing_zero_on_invSub_iff_mem_range {M M' : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
    {f : Module.End K M} {g : Module.End K M'}
    (hf_surj : Function.Surjective f)
    {B : M →ₗ[K] M' →ₗ[K] K} (hB : B.IsPerfPair)
    (hinv : ∀ x y, B (f x) (g y) = B x y) :
    ∀ x ∈ invSub f, (∀ y ∈ invSub g, B x y = 0) ↔ x ∈ LinearMap.range (f - 1) := by
  -- Characterize `y ∈ invSub g ↔ ∀ z, B ((f - 1) z) y = 0`.
  have hchar : ∀ y : M', y ∈ invSub g ↔ ∀ z : M, B ((f - 1) z) y = 0 := fun y ↦ by
    constructor
    · intro hy z
      have hgy : g y = y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply,
        ← hinv z y, hgy, sub_self]
    · intro hzero
      rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply]
      have hflip_zero : B.flip (g y - y) = 0 := by
        refine LinearMap.ext fun w ↦ ?_
        obtain ⟨z, rfl⟩ := hf_surj w
        change B (f z) (g y - y) = 0
        rw [map_sub, hinv]
        have hz := hzero z
        rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply] at hz
        rw [sub_eq_zero]
        exact (sub_eq_zero.mp hz).symm
      exact hB.bijective_right.1 (by rw [hflip_zero, map_zero])
  intro x _
  constructor
  · intro hall
    by_contra hnot
    let W := LinearMap.range (f - 1)
    have hq_ne : (Submodule.Quotient.mk x : M ⧸ W) ≠ 0 := by
      intro h0; exact hnot ((Submodule.Quotient.mk_eq_zero W).mp h0)
    obtain ⟨ψ, hψ⟩ := exists_functional_eq_one (K := K) hq_ne
    let φ : Module.Dual K M := ψ.comp W.mkQ
    obtain ⟨y, hy⟩ := hB.bijective_right.2 φ
    have hy_inv : y ∈ invSub g := by
      rw [hchar]
      intro z
      have h1 : B ((f - 1) z) y = φ ((f - 1) z) := LinearMap.congr_fun hy ((f - 1) z)
      rw [h1]
      change ψ (Submodule.Quotient.mk ((f - 1) z)) = 0
      have hmem : (f - 1) z ∈ W := ⟨z, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero W).mpr hmem, map_zero]
    have h0 := hall y hy_inv
    have h1 : B x y = φ x := LinearMap.congr_fun hy x
    rw [h0] at h1
    exact one_ne_zero (hψ.symm.trans h1.symm)
  · rintro ⟨z, rfl⟩ y hy
    exact (hchar y).mp hy z

/-- Descend an `(f, g)`-invariant pairing `B : M × M' → K` to `J1Quot f × J1Quot g → K`. -/
def j1QuotPairing {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
    {f : Module.End K M} {g : Module.End K M'}
    (B : M →ₗ[K] M' →ₗ[K] K) (hinv : ∀ x y, B (f x) (g y) = B x y) :
    J1Quot f →ₗ[K] J1Quot g →ₗ[K] K :=
  Submodule.liftQ (radInv f)
    (LinearMap.flip (Submodule.liftQ (radInv g)
      (LinearMap.flip ((B.compl₁₂ (invSub f).subtype (invSub g).subtype)))
      (by
        intro y hy
        refine LinearMap.ext fun x ↦ ?_
        change B x.1 y.1 = 0
        have hfx : f x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
        have hy2 : y.1 ∈ LinearMap.range (g - 1) := hy.2
        rcases hy2 with ⟨w, hw⟩
        rw [← hw, LinearMap.sub_apply, Module.End.one_apply, map_sub,
          ← hinv x.1 w, hfx, sub_self])))
    (by
      intro x hx
      refine LinearMap.ext fun qy ↦ Submodule.Quotient.induction_on _ qy fun y ↦ ?_
      change B x.1 y.1 = 0
      have hgy : g y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
      have hx2 : x.1 ∈ LinearMap.range (f - 1) := hx.2
      rcases hx2 with ⟨w, hw⟩
      rw [← hw, LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply,
        ← hinv w y.1, hgy, sub_self])

@[simp]
theorem j1QuotPairing_mk {M M' : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] {f : Module.End K M} {g : Module.End K M'}
    (B : M →ₗ[K] M' →ₗ[K] K) (hinv : ∀ x y, B (f x) (g y) = B x y)
    (x : invSub f) (y : invSub g) :
    j1QuotPairing B hinv (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x.1 y.1 :=
  rfl

/-- **Lemma 2.2 (perfectness on `J1Quot`)** (`results/half-spin-oddp-n1-extend.md` §2.2, `632c10a`):
if `B` is a perfect `(f, g)`-invariant pairing (with `f, g` surjective), then `j1QuotPairing B`
is a perfect pairing `J1Quot f × J1Quot g → K`. -/
theorem j1QuotPairing_isPerfPair_of_surjective {M M' : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
    {f : Module.End K M} {g : Module.End K M'}
    (hf_surj : Function.Surjective f) (hg_surj : Function.Surjective g)
    {B : M →ₗ[K] M' →ₗ[K] K} (hB : B.IsPerfPair)
    (hinv : ∀ x y, B (f x) (g y) = B x y) :
    (j1QuotPairing B hinv).IsPerfPair := by
  have hinj_left : Function.Injective (j1QuotPairing B hinv) := by
    rw [injective_iff_map_eq_zero]
    intro qx hqx
    refine Submodule.Quotient.induction_on _ qx (fun x hx ↦ ?_) hqx
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨x.2, ?_⟩
    change x.1 ∈ LinearMap.range (f - 1)
    rw [← pairing_zero_on_invSub_iff_mem_range hf_surj hB hinv x.1 x.2]
    intro y hy
    have h0 := LinearMap.congr_fun hx (Submodule.Quotient.mk ⟨y, hy⟩)
    simpa [j1QuotPairing_mk] using h0
  have hinj_right : Function.Injective (j1QuotPairing B hinv).flip := by
    rw [injective_iff_map_eq_zero]
    intro qy hqy
    refine Submodule.Quotient.induction_on _ qy (fun y hy ↦ ?_) hqy
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨y.2, ?_⟩
    change y.1 ∈ LinearMap.range (g - 1)
    have hBflip : B.flip.IsPerfPair :=
      ⟨hB.bijective_right, hB.bijective_left⟩
    rw [← pairing_zero_on_invSub_iff_mem_range hg_surj hBflip
      (fun a b ↦ hinv b a) y.1 y.2]
    intro x hx
    have h0 := LinearMap.congr_fun hy (Submodule.Quotient.mk ⟨x, hx⟩)
    simpa [j1QuotPairing_mk] using h0
  have hdim_le1 : finrank K (J1Quot f) ≤ finrank K (J1Quot g) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj_left
    rwa [Subspace.dual_finrank_eq] at h1
  have hdim_le2 : finrank K (J1Quot g) ≤ finrank K (J1Quot f) := by
    have h2 := LinearMap.finrank_le_finrank_of_injective hinj_right
    rwa [Subspace.dual_finrank_eq] at h2
  have hdim_eq : finrank K (J1Quot f) = finrank K (J1Quot g) := le_antisymm hdim_le1 hdim_le2
  have hbij_left : Function.Bijective (j1QuotPairing B hinv) :=
    ⟨hinj_left, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, hdim_eq])).mp hinj_left⟩
  have hbij_right : Function.Bijective (j1QuotPairing B hinv).flip :=
    ⟨hinj_right, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, hdim_eq])).mp hinj_right⟩
  exact ⟨hbij_left, hbij_right⟩

theorem j1QuotPairing_isPerfPair {M M' : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']
    {f : Module.End K M} {g : Module.End K M'} (hf : IsUnipotent f) (hg : IsUnipotent g)
    {B : M →ₗ[K] M' →ₗ[K] K} (hB : B.IsPerfPair)
    (hinv : ∀ x y, B (f x) (g y) = B x y) :
    (j1QuotPairing B hinv).IsPerfPair := by
  have hf_surj : Function.Surjective f := by
    let u := hf.isUnit_one_add.unit
    have hu : (u : Module.End K M) = f := by change 1 + (f - 1) = f; abel
    intro y; refine ⟨((u⁻¹ : (Module.End K M)ˣ) : Module.End K M) y, ?_⟩
    rw [← Module.End.mul_apply, ← hu, Units.mul_inv, Module.End.one_apply]
  have hg_surj : Function.Surjective g := by
    let u := hg.isUnit_one_add.unit
    have hu : (u : Module.End K M') = g := by change 1 + (g - 1) = g; abel
    intro y; refine ⟨((u⁻¹ : (Module.End K M')ˣ) : Module.End K M') y, ?_⟩
    rw [← Module.End.mul_apply, ← hu, Units.mul_inv, Module.End.one_apply]
  exact j1QuotPairing_isPerfPair_of_surjective hf_surj hg_surj hB hinv

/-- Degree-`r` component `Ā^r(u) = J1Quot (extMap r u)` of the `J_1`-quotient algebra
(`results/half-spin-oddp-n1-extend.md` Prop. 2.3, `632c10a`). -/
abbrev j1ExtQuot {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M) (r : ℕ) : Type _ :=
  J1Quot (extMap r u)

/-- Naturality of the exterior wedge product with respect to `extMap`. -/
lemma extMap_wedge {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M) (r s : ℕ)
    (x : ⋀[K]^r M) (y : ⋀[K]^s M) :
    extMap (r + s) u (exteriorPower.wedge K M r s x y) =
      exteriorPower.wedge K M r s (extMap r u x) (extMap s u y) := by
  let L₁ : (⋀[K]^r M) →ₗ[K] (⋀[K]^s M) →ₗ[K] (⋀[K]^(r + s) M) :=
    (exteriorPower.wedge K M r s).compr₂ (extMap (r + s) u)
  let L₂ : (⋀[K]^r M) →ₗ[K] (⋀[K]^s M) →ₗ[K] (⋀[K]^(r + s) M) :=
    (exteriorPower.wedge K M r s).compl₁₂ (extMap r u) (extMap s u)
  have hL : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro a
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro b
    simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply, exteriorPower.wedge_ιMulti, extMap,
      exteriorPower.map_apply_ιMulti]
    congr 1; funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  exact LinearMap.congr_fun (LinearMap.congr_fun hL x) y

/-- **Proposition 2.3 (graded multiplication on `Ā(L)`)**
(`results/half-spin-oddp-n1-extend.md` §2.2, `632c10a`):
the radical `R(L) = Λ(L)^G ∩ (u - 1) Λ(L)` is a two-sided graded ideal of `Λ(L)^G`, so wedge
product descends to a bilinear map `Ā^r(u) × Ā^s(u) → Ā^(r + s)(u)`. -/
noncomputable def j1ExtMul {M : Type*} [AddCommGroup M] [Module K M]
    (u : Module.End K M) (r s : ℕ) :
    j1ExtQuot u r →ₗ[K] j1ExtQuot u s →ₗ[K] j1ExtQuot u (r + s) := by
  -- Bilinear map on `invSub (extMap r u) × invSub (extMap s u)` landing in `j1ExtQuot u (r + s)`.
  have hmem_inv : ∀ (x : invSub (extMap r u)) (y : invSub (extMap s u)),
      exteriorPower.wedge K M r s x.1 y.1 ∈ invSub (extMap (r + s) u) := fun x y ↦ by
    rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, extMap_wedge]
    have hx : extMap r u x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
    have hy : extMap s u y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
    rw [hx, hy, sub_self]
  let mulInv : invSub (extMap r u) →ₗ[K] invSub (extMap s u) →ₗ[K] j1ExtQuot u (r + s) :=
    LinearMap.mk₂ K
      (fun x y ↦ Submodule.Quotient.mk ⟨exteriorPower.wedge K M r s x.1 y.1, hmem_inv x y⟩)
      (fun x₁ x₂ y ↦ by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (exteriorPower.wedge K M r s) x₁.1 x₂.1 |>
          (LinearMap.congr_fun · y.1))
      (fun c x y ↦ by
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact LinearMap.congr_fun
          (map_smul (exteriorPower.wedge K M r s) c x.1) y.1)
      (fun x y₁ y₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (exteriorPower.wedge K M r s x.1) y₁.1 y₂.1)
      (fun c x y ↦ by
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul (exteriorPower.wedge K M r s x.1) c y.1)
  refine Submodule.liftQ (radInv (extMap r u))
    (LinearMap.flip (Submodule.liftQ (radInv (extMap s u)) (LinearMap.flip mulInv) ?_)) ?_
  · intro y hy
    refine LinearMap.ext fun x ↦ ?_
    change Submodule.Quotient.mk
      (⟨exteriorPower.wedge K M r s x.1 y.1, hmem_inv x y⟩ : invSub (extMap (r + s) u)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change exteriorPower.wedge K M r s x.1 y.1 ∈
      LinearMap.ker (extMap (r + s) u - 1) ⊓ LinearMap.range (extMap (r + s) u - 1)
    refine ⟨hmem_inv x y, ?_⟩
    have hy2 : y.1 ∈ LinearMap.range (extMap s u - 1) := hy.2
    rcases hy2 with ⟨z, hz⟩
    refine ⟨exteriorPower.wedge K M r s x.1 z, ?_⟩
    have hx : extMap r u x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
    rw [LinearMap.sub_apply, Module.End.one_apply, extMap_wedge, hx, ← map_sub]
    change exteriorPower.wedge K M r s x.1 ((extMap s u - 1) z) = _
    rw [hz]
  · intro x hx
    refine LinearMap.ext fun qy ↦ Submodule.Quotient.induction_on _ qy fun y ↦ ?_
    change Submodule.Quotient.mk
      (⟨exteriorPower.wedge K M r s x.1 y.1, hmem_inv x y⟩ : invSub (extMap (r + s) u)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change exteriorPower.wedge K M r s x.1 y.1 ∈
      LinearMap.ker (extMap (r + s) u - 1) ⊓ LinearMap.range (extMap (r + s) u - 1)
    refine ⟨hmem_inv x y, ?_⟩
    have hx2 : x.1 ∈ LinearMap.range (extMap r u - 1) := hx.2
    rcases hx2 with ⟨z, hz⟩
    refine ⟨exteriorPower.wedge K M r s z y.1, ?_⟩
    have hy : extMap s u y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
    rw [LinearMap.sub_apply, Module.End.one_apply, extMap_wedge, hy]
    change exteriorPower.wedge K M r s (extMap r u z) y.1 - exteriorPower.wedge K M r s z y.1 = _
    rw [← LinearMap.sub_apply, ← map_sub]
    change exteriorPower.wedge K M r s ((extMap r u - 1) z) y.1 = _
    rw [hz]

@[simp]
theorem j1ExtMul_mk {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M)
    (r s : ℕ) (x : invSub (extMap r u)) (y : invSub (extMap s u)) :
    j1ExtMul u r s (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨exteriorPower.wedge K M r s x.1 y.1, by
        rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, extMap_wedge]
        have hx : extMap r u x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
        have hy : extMap s u y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
        rw [hx, hy, sub_self]⟩ :=
  rfl

/-- **Proposition 2.3 (Poincaré duality and boundary dimensions of `Ā(L)`)**
(`results/half-spin-oddp-n1-extend.md` §2.2, `632c10a`):
for unipotent `u : End K M` on finite-dimensional `M`:
1. `finrank K (j1ExtQuot u r) = n1 (extMap r u)` for all `r`,
2. `finrank K (j1ExtQuot u 0) = 1` and `finrank K (j1ExtQuot u (finrank K M)) = 1`,
3. for `r + s = finrank K M`, the wedge pairing descends to a perfect pairing
   `j1ExtQuot u r × j1ExtQuot u s → K`. -/
theorem j1ExtQuot_poincare_duality {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {u : Module.End K M} (hu : IsUnipotent u) :
    (∀ r, finrank K (j1ExtQuot u r) = n1 (extMap r u)) ∧
    finrank K (j1ExtQuot u 0) = 1 ∧
    finrank K (j1ExtQuot u (finrank K M)) = 1 ∧
    ∀ {r s : ℕ} (hrs : r + s = finrank K M),
      ∃ B : j1ExtQuot u r →ₗ[K] j1ExtQuot u s →ₗ[K] K,
        B.IsPerfPair ∧
        ∀ (x : invSub (extMap r u)) (y : invSub (extMap s u)),
          B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
            exteriorPower.wedgePairing (Module.finBasis K M).exteriorPowerTopEquiv hrs x.1 y.1 := by
  refine ⟨fun r ↦ finrank_j1Quot_eq_n1 (extMap r u), ?_, ?_, ?_⟩
  · rw [finrank_j1Quot_eq_n1, n1, blockCount_extMap_zero]; simp
  · rw [finrank_j1Quot_eq_n1, n1, blockCount_extMap_finrank hu]; simp
  · intro r s hrs
    let vol := (Module.finBasis K M).exteriorPowerTopEquiv
    let W := exteriorPower.wedgePairing vol hrs
    have hW : (exteriorPower.wedgePairing vol hrs).IsPerfPair := inferInstance
    have hinv : ∀ x y, W (extMap r u x) (extMap s u y) = W x y := by
      have hcomp : W.compl₁₂ (extMap r u) (extMap s u) = W := by
        apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro a
        apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro b
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply, W,
          exteriorPower.wedgePairing, LinearMap.compr₂_apply, exteriorPower.wedge_ιMulti,
          extMap, exteriorPower.map_apply_ιMulti]
        have happ : Fin.append (u ∘ a) (u ∘ b) = u ∘ Fin.append a b := by
          funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
        rw [happ]
        have hmap : ∀ {n : ℕ} (h : r + s = n) (vol' : (⋀[K]^n M) ≃ₗ[K] K)
            (h1 : extMap n u = 1),
            (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
              (exteriorPower.ιMulti K (r + s) (u ∘ Fin.append a b)) =
            (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
              (exteriorPower.ιMulti K (r + s) (Fin.append a b)) := by
          intro n h vol' h1; subst h
          change vol' (exteriorPower.ιMulti K (r + s) (u ∘ Fin.append a b)) =
            vol' (exteriorPower.ιMulti K (r + s) (Fin.append a b))
          rw [← exteriorPower.map_apply_ιMulti, ← extMap, h1, Module.End.one_apply]
        exact hmap hrs vol (extMap_finrank_eq_one hu)
      intro x y; exact LinearMap.congr_fun (LinearMap.congr_fun hcomp x) y
    have hru_surj : Function.Surjective (extMap r u) := (OddPBarrier.extMapEquiv hu r).surjective
    have hsu_surj : Function.Surjective (extMap s u) := (OddPBarrier.extMapEquiv hu s).surjective
    exact ⟨j1QuotPairing W hinv,
      j1QuotPairing_isPerfPair_of_surjective hru_surj hsu_surj hW hinv,
      fun x y ↦ rfl⟩

/-- Transport `j1ExtQuot u` along a degree equality `m = n`. -/
noncomputable def j1ExtQuotCast {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M)
    {m n : ℕ} (h : m = n) : j1ExtQuot u m ≃ₗ[K] j1ExtQuot u n := by
  subst h; exact LinearEquiv.refl K _

/-- Graded-commutativity of the exterior wedge product:
`wedge s r b a = (-1)^(r * s) • cast (wedge r s a b)`. -/
private lemma wedge_comm_eq {M : Type*} [AddCommGroup M] [Module K M] (r s : ℕ)
    (a : ⋀[K]^r M) (b : ⋀[K]^s M) :
    exteriorPower.wedge K M s r b a =
      ((-1 : K) ^ (r * s)) •
        (LinearEquiv.ofEq (⋀[K]^(r + s) M) (⋀[K]^(s + r) M) (by rw [add_comm]))
          (exteriorPower.wedge K M r s a b) := by
  let castW := LinearEquiv.ofEq (⋀[K]^(r + s) M) (⋀[K]^(s + r) M) (by rw [add_comm])
  let L₁ : (⋀[K]^r M) →ₗ[K] (⋀[K]^s M) →ₗ[K] (⋀[K]^(s + r) M) :=
    (exteriorPower.wedge K M s r).flip
  let L₂ : (⋀[K]^r M) →ₗ[K] (⋀[K]^s M) →ₗ[K] (⋀[K]^(s + r) M) :=
    ((-1 : K) ^ (r * s)) • ((exteriorPower.wedge K M r s).compr₂ castW.toLinearMap)
  have hL : L₁ = L₂ := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro v
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro w
    change exteriorPower.wedge K M s r (exteriorPower.ιMulti K s w) (exteriorPower.ιMulti K r v) =
      ((-1 : K) ^ (r * s)) •
        castW (exteriorPower.wedge K M r s (exteriorPower.ιMulti K r v)
          (exteriorPower.ιMulti K s w))
    rw [exteriorPower.wedge_ιMulti, exteriorPower.wedge_ιMulti]
    have hcast_ι : ∀ {m n : ℕ} (h : m = n) (f : Fin m → M),
        LinearEquiv.ofEq (⋀[K]^m M) (⋀[K]^n M) (congrArg (fun d ↦ ⋀[K]^d M) h)
          (exteriorPower.ιMulti K m f) = exteriorPower.ιMulti K n (f ∘ Fin.cast h.symm) := by
      rintro m n rfl f; rfl
    rw [hcast_ι (add_comm r s)]
    let eSR : Fin (s + r) ≃ Fin s ⊕ Fin r := finSumFinEquiv.symm
    let eRS : Fin (r + s) ≃ Fin r ⊕ Fin s := finSumFinEquiv.symm
    let σ : Equiv.Perm (Fin (s + r)) :=
      eSR.trans ((Equiv.sumComm (Fin s) (Fin r)).trans (eRS.symm.trans (finCongr (add_comm r s))))
    have hcomp : Fin.append w v = (Fin.append v w ∘ Fin.cast (add_comm r s).symm) ∘ σ := by
      funext k
      simp only [Function.comp_apply]
      refine Fin.addCases ?_ ?_ k
      · intro j
        have h1 : eSR (Fin.castAdd r j) = Sum.inl j := by
          apply finSumFinEquiv.injective; simp [eSR]
        have h2 : σ (Fin.castAdd r j) = Fin.cast (add_comm r s) (Fin.natAdd r j) := by
          simp only [σ, Equiv.trans_apply, h1, Equiv.sumComm_apply, Sum.swap_inl,
            finCongr_apply]
          rfl
        have h3 : Fin.cast (add_comm r s).symm (Fin.cast (add_comm r s) (Fin.natAdd r j)) =
            Fin.natAdd r j := Fin.ext rfl
        rw [h2, h3, Fin.append_left, Fin.append_right]
      · intro j
        have h1 : eSR (Fin.natAdd s j) = Sum.inr j := by
          apply finSumFinEquiv.injective; simp [eSR]
        have h2 : σ (Fin.natAdd s j) = Fin.cast (add_comm r s) (Fin.castAdd s j) := by
          simp only [σ, Equiv.trans_apply, h1, Equiv.sumComm_apply, Sum.swap_inr,
            finCongr_apply]
          rfl
        have h3 : Fin.cast (add_comm r s).symm (Fin.cast (add_comm r s) (Fin.castAdd s j)) =
            Fin.castAdd s j := Fin.ext rfl
        rw [h2, h3, Fin.append_right, Fin.append_left]
    have hsign : (Equiv.Perm.sign σ : K) = (-1 : K) ^ (r * s) := by
      have hσ_val : ∀ k : Fin (s + r),
          (σ k).1 = if k.1 < s then k.1 + r else k.1 - s := fun k ↦ by
        refine Fin.addCases ?_ ?_ k
        · intro j
          have h1 : eSR (Fin.castAdd r j) = Sum.inl j := by
            apply finSumFinEquiv.injective; simp [eSR]
          have h2 : σ (Fin.castAdd r j) = Fin.cast (add_comm r s) (Fin.natAdd r j) := by
            simp only [σ, Equiv.trans_apply, h1, Equiv.sumComm_apply, Sum.swap_inl,
              finCongr_apply]; rfl
          rw [h2]; dsimp; simp [j.2, add_comm]
        · intro j
          have h1 : eSR (Fin.natAdd s j) = Sum.inr j := by
            apply finSumFinEquiv.injective; simp [eSR]
          have h2 : σ (Fin.natAdd s j) = Fin.cast (add_comm r s) (Fin.castAdd s j) := by
            simp only [σ, Equiv.trans_apply, h1, Equiv.sumComm_apply, Sum.swap_inr,
              finCongr_apply]; rfl
          rw [h2]; dsimp; have : ¬ (s + j.1 < s) := by omega
          simp [this]
      have hrot : ∀ (m : ℕ) (τ : Equiv.Perm (Fin (m + r))),
          (∀ k : Fin (m + r), (τ k).1 = if k.1 < m then k.1 + r else k.1 - m) →
          (Equiv.Perm.sign τ : ℤ) = (-1 : ℤ) ^ (r * m) := by
        intro m
        induction m with
        | zero =>
          intro τ hτ
          have h1 : τ = 1 := by
            ext k; rw [hτ]; simp
          rw [h1, map_one]; simp
        | succ m ih =>
          intro τ hτ
          have hcyc : ∀ (t : ℕ) (ht : t < m + 1 + r),
              ∃ γ : Equiv.Perm (Fin (m + 1 + r)),
                (Equiv.Perm.sign γ : ℤ) = (-1 : ℤ) ^ t ∧
                ∀ k : Fin (m + 1 + r), (γ k).1 =
                  if k.1 = 0 then t else if k.1 ≤ t then k.1 - 1 else k.1 := by
            intro t
            induction t with
            | zero =>
              intro _
              refine ⟨1, by simp, fun k ↦ ?_⟩
              by_cases hk : k.1 = 0 <;> simp [hk]
            | succ t iht =>
              intro ht
              obtain ⟨γ₀, hs₀, hγ₀⟩ := iht (by omega)
              let sw : Equiv.Perm (Fin (m + 1 + r)) :=
                Equiv.swap ⟨t, by omega⟩ ⟨t + 1, ht⟩
              refine ⟨sw * γ₀, ?_, fun k ↦ ?_⟩
              · rw [map_mul, Units.val_mul, Equiv.Perm.sign_swap (by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega),
                  Units.val_neg, Units.val_one, hs₀, pow_succ]; ring
              · simp only [Equiv.Perm.mul_apply, sw]
                by_cases hk0 : k.1 = 0
                · have h0 : γ₀ k = ⟨t, by omega⟩ := Fin.ext (by rw [hγ₀]; simp [hk0])
                  rw [h0, Equiv.swap_apply_left]; simp [hk0]
                · by_cases hkt : k.1 ≤ t
                  · have hne1 : γ₀ k ≠ ⟨t, by omega⟩ := fun h ↦ by
                      have := congrArg Fin.val h; rw [hγ₀] at this
                      simp only [hk0, hkt, ↓reduceIte] at this; omega
                    have hne2 : γ₀ k ≠ ⟨t + 1, ht⟩ := fun h ↦ by
                      have := congrArg Fin.val h; rw [hγ₀] at this
                      simp only [hk0, hkt, ↓reduceIte] at this; omega
                    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hγ₀]
                    simp only [hk0, hkt, show k.1 ≤ t + 1 by omega, ↓reduceIte]
                  · by_cases hkt1 : k.1 = t + 1
                    · have h1 : γ₀ k = ⟨t + 1, ht⟩ := Fin.ext (by
                        rw [hγ₀]; simp only [hk0, hkt, ↓reduceIte]; exact hkt1)
                      rw [h1, Equiv.swap_apply_right]
                      simp only [hkt1, Nat.succ_ne_zero, le_refl, ↓reduceIte, Nat.add_sub_cancel]
                    · have hne1 : γ₀ k ≠ ⟨t, by omega⟩ := fun h ↦ by
                        have := congrArg Fin.val h; rw [hγ₀] at this
                        simp only [hk0, hkt, ↓reduceIte] at this; omega
                      have hne2 : γ₀ k ≠ ⟨t + 1, ht⟩ := fun h ↦ by
                        have := congrArg Fin.val h; rw [hγ₀] at this
                        simp only [hk0, hkt, ↓reduceIte] at this; omega
                      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hγ₀]
                      have hnot : ¬ (k.1 ≤ t + 1) := by omega
                      simp only [hk0, hkt, hnot, ↓reduceIte]
          obtain ⟨γ, hγ_sign, hγ_val⟩ := hcyc r (by omega)
          let τ_sub : Equiv.Perm (Fin (m + r)) :=
            { toFun := fun k ↦ ⟨if k.1 < m then k.1 + r else k.1 - m, by
                split_ifs <;> omega⟩
              invFun := fun k ↦ ⟨if k.1 < r then k.1 + m else k.1 - r, by
                split_ifs <;> omega⟩
              left_inv := fun k ↦ Fin.ext (by dsimp; split_ifs <;> omega)
              right_inv := fun k ↦ Fin.ext (by dsimp; split_ifs <;> omega) }
          have hτ_sub_sign : (Equiv.Perm.sign τ_sub : ℤ) = (-1 : ℤ) ^ (r * m) :=
            ih τ_sub fun k ↦ rfl
          let e1 : Fin (m + 1 + r) ≃ Fin 1 ⊕ Fin (m + r) :=
            (finCongr (by omega : m + 1 + r = 1 + (m + r))).trans finSumFinEquiv.symm
          let lift : Equiv.Perm (Fin (m + 1 + r)) :=
            Equiv.permCongr e1.symm (Equiv.sumCongr (1 : Equiv.Perm (Fin 1)) τ_sub)
          have hlift_sign : (Equiv.Perm.sign lift : ℤ) = (-1 : ℤ) ^ (r * m) := by
            rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, one_mul,
              hτ_sub_sign]
          have hlift_val : ∀ k : Fin (m + 1 + r),
              (lift k).1 = if k.1 = 0 then 0
                else if k.1 - 1 < m then k.1 + r else k.1 - m := fun k ↦ by
            by_cases hk0 : k.1 = 0
            · have he0 : e1 k = Sum.inl 0 := by
                apply finSumFinEquiv.injective
                simp only [e1, Equiv.trans_apply, Equiv.apply_symm_apply]
                exact Fin.ext (by simp [hk0])
              change (e1.symm (Equiv.sumCongr 1 τ_sub (e1 k))).1 = _
              rw [he0, Equiv.sumCongr_apply, Sum.map_inl, Equiv.Perm.one_apply]
              simp [e1, hk0]
            · let j : Fin (m + r) := ⟨k.1 - 1, by omega⟩
              have hej : e1 k = Sum.inr j := by
                apply finSumFinEquiv.injective
                simp only [e1, Equiv.trans_apply, Equiv.apply_symm_apply]
                exact Fin.ext (by dsimp [j]; omega)
              change (e1.symm (Equiv.sumCongr 1 τ_sub (e1 k))).1 = _
              rw [hej, Equiv.sumCongr_apply, Sum.map_inr]
              have h2 : (e1.symm (Sum.inr (τ_sub j))).1 = 1 + (τ_sub j).1 := by
                simp [e1]
              rw [h2]
              dsimp [τ_sub, j]
              split_ifs <;> omega
          have hfact : τ = γ * lift := by
            ext k
            rw [Equiv.Perm.mul_apply, hτ, hγ_val, hlift_val]
            by_cases hk0 : k.1 = 0
            · simp [hk0]
            · simp only [hk0, ↓reduceIte]
              by_cases hkm : k.1 - 1 < m
              · have h1 : k.1 < m + 1 := by omega
                have h2 : ¬ (k.1 + r = 0) := by omega
                have h3 : ¬ (k.1 + r ≤ r) := by omega
                simp only [hkm, h1, h2, h3, ↓reduceIte]
              · have h1 : ¬ (k.1 < m + 1) := by omega
                have h2 : ¬ (k.1 - m = 0) := by omega
                have h3 : k.1 - m ≤ r := by omega
                simp only [hkm, h1, h2, h3, ↓reduceIte]; omega
          rw [hfact, map_mul, Units.val_mul, hγ_sign, hlift_sign, Nat.mul_succ, pow_add,
            mul_comm]
      have hz := hrot s σ hσ_val
      have hK : ((Equiv.Perm.sign σ : ℤ) : K) = (((-1 : ℤ) ^ (r * s) : ℤ) : K) :=
        congrArg (Int.cast : ℤ → K) hz
      simpa using hK
    rw [hcomp, (exteriorPower.ιMulti K (s + r)).map_perm, Units.smul_def,
      ← Int.cast_smul_eq_zsmul K, hsign]
  exact LinearMap.congr_fun (LinearMap.congr_fun hL a) b

/-- Graded-commutativity of `j1ExtMul`:
`j1ExtMul u s r y x = (-1)^(r * s) • cast (j1ExtMul u r s x y)`. -/
theorem j1ExtMul_comm {M : Type*} [AddCommGroup M] [Module K M] (u : Module.End K M)
    (r s : ℕ) (x : j1ExtQuot u r) (y : j1ExtQuot u s) :
    j1ExtMul u s r y x =
      ((-1 : K) ^ (r * s)) •
        j1ExtQuotCast u (add_comm r s) (j1ExtMul u r s x y) := by
  have hwedge_comm := wedge_comm_eq (K := K) (M := M) r s
  -- Descend `hwedge_comm` to `j1ExtQuot`.
  refine Submodule.Quotient.induction_on _ x fun a ↦
    Submodule.Quotient.induction_on _ y fun b ↦ ?_
  rw [j1ExtMul_mk, j1ExtMul_mk]
  have hcast_mk : ∀ {m n : ℕ} (h : m = n) (z : invSub (extMap m u)),
      j1ExtQuotCast u h (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨LinearEquiv.ofEq (⋀[K]^m M) (⋀[K]^n M) (congrArg (fun d ↦ ⋀[K]^d M) h) z.1,
          by subst h; exact z.2⟩ := by
    rintro m n rfl z; rfl
  rw [hcast_mk (add_comm r s), ← Submodule.Quotient.mk_smul]
  congr 1; apply Subtype.ext
  exact hwedge_comm a.1 b.1

/-- Canonical map `J1Quot f₁ ⊗ J1Quot f₂ →ₗ[K] J1Quot (TensorProduct.map f₁ f₂)` sending
`[x] ⊗ₜ [y] ↦ [x ⊗ₜ y]`. -/
def j1QuotTensorMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (f₁ : Module.End K M₁) (f₂ : Module.End K M₂) :
    J1Quot f₁ ⊗[K] J1Quot f₂ →ₗ[K] J1Quot (TensorProduct.map f₁ f₂) := by
  have hmem_inv : ∀ (x : invSub f₁) (y : invSub f₂),
      x.1 ⊗ₜ[K] y.1 ∈ invSub (TensorProduct.map f₁ f₂) := fun x y ↦ by
    rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      TensorProduct.map_tmul]
    have hx : f₁ x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
    have hy : f₂ y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
    rw [hx, hy, sub_self]
  let bil : invSub f₁ →ₗ[K] invSub f₂ →ₗ[K] J1Quot (TensorProduct.map f₁ f₂) :=
    LinearMap.mk₂ K
      (fun x y ↦ Submodule.Quotient.mk ⟨x.1 ⊗ₜ[K] y.1, hmem_inv x y⟩)
      (fun x₁ x₂ y ↦ by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (TensorProduct.add_tmul x₁.1 x₂.1 y.1)))
      (fun c x y ↦ by
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk
          (Subtype.ext (TensorProduct.smul_tmul' c x.1 y.1).symm))
      (fun x y₁ y₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (TensorProduct.tmul_add x.1 y₁.1 y₂.1)))
      (fun c x y ↦ by
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (TensorProduct.tmul_smul c x.1 y.1)))
  refine TensorProduct.lift (Submodule.liftQ (radInv f₁)
    (LinearMap.flip (Submodule.liftQ (radInv f₂) (LinearMap.flip bil) ?_)) ?_)
  · intro y hy
    refine LinearMap.ext fun x ↦ ?_
    change Submodule.Quotient.mk
      (⟨x.1 ⊗ₜ[K] y.1, hmem_inv x y⟩ : invSub (TensorProduct.map f₁ f₂)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ⊗ₜ[K] y.1 ∈ LinearMap.ker (TensorProduct.map f₁ f₂ - 1) ⊓
      LinearMap.range (TensorProduct.map f₁ f₂ - 1)
    refine ⟨hmem_inv x y, ?_⟩
    have hy2 : y.1 ∈ LinearMap.range (f₂ - 1) := hy.2
    rcases hy2 with ⟨z, hz⟩
    refine ⟨x.1 ⊗ₜ[K] z, ?_⟩
    have hx : f₁ x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
    rw [LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul, hx,
      ← TensorProduct.tmul_sub]
    change x.1 ⊗ₜ[K] ((f₂ - 1) z) = _
    rw [hz]
  · intro x hx
    refine LinearMap.ext fun qy ↦ Submodule.Quotient.induction_on _ qy fun y ↦ ?_
    change Submodule.Quotient.mk
      (⟨x.1 ⊗ₜ[K] y.1, hmem_inv x y⟩ : invSub (TensorProduct.map f₁ f₂)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ⊗ₜ[K] y.1 ∈ LinearMap.ker (TensorProduct.map f₁ f₂ - 1) ⊓
      LinearMap.range (TensorProduct.map f₁ f₂ - 1)
    refine ⟨hmem_inv x y, ?_⟩
    have hx2 : x.1 ∈ LinearMap.range (f₁ - 1) := hx.2
    rcases hx2 with ⟨z, hz⟩
    refine ⟨z ⊗ₜ[K] y.1, ?_⟩
    have hy : f₂ y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
    rw [LinearMap.sub_apply, Module.End.one_apply, TensorProduct.map_tmul, hy,
      ← TensorProduct.sub_tmul]
    change ((f₁ - 1) z) ⊗ₜ[K] y.1 = _
    rw [hz]

@[simp]
theorem j1QuotTensorMap_tmul_mk {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (f₁ : Module.End K M₁) (f₂ : Module.End K M₂)
    (x : invSub f₁) (y : invSub f₂) :
    j1QuotTensorMap f₁ f₂ (Submodule.Quotient.mk x ⊗ₜ[K] Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨x.1 ⊗ₜ[K] y.1, by
        rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
          TensorProduct.map_tmul]
        have hx : f₁ x.1 = x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
        have hy : f₂ y.1 = y.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
        rw [hx, hy, sub_self]⟩ :=
  rfl

/-- Functorial action of an equivariant linear map `φ : M →ₗ[K] N` on `J1Quot`. -/
def j1QuotMap {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : Module.End K M} {g : Module.End K N}
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (f x) = g (φ x)) :
    J1Quot f →ₗ[K] J1Quot g :=
  Submodule.mapQ (radInv f) (radInv g)
    (φ.restrict (p := invSub f) (q := invSub g) fun x hx ↦ by
      rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, ← hφ, ← map_sub]
      change φ ((f - 1) x) = 0
      rw [LinearMap.mem_ker.mp hx, map_zero])
    (by
      intro x hx
      refine ⟨?_, ?_⟩
      · change φ x.1 ∈ LinearMap.ker (g - 1)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, ← hφ, ← map_sub]
        change φ ((f - 1) x.1) = 0
        have hx1 : x.1 ∈ LinearMap.ker (f - 1) := hx.1
        rw [LinearMap.mem_ker.mp hx1, map_zero]
      · have hx2 : x.1 ∈ LinearMap.range (f - 1) := hx.2
        rcases hx2 with ⟨z, hz⟩
        refine ⟨φ z, ?_⟩
        rw [LinearMap.sub_apply, Module.End.one_apply, ← hφ, ← map_sub]
        change φ ((f - 1) z) = φ x.1
        rw [hz])

@[simp]
theorem j1QuotMap_mk {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : Module.End K M} {g : Module.End K N}
    (φ : M →ₗ[K] N) (hφ : ∀ x, φ (f x) = g (φ x)) (x : invSub f) :
    j1QuotMap φ hφ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨φ x.1, by
        rw [invSub, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, ← hφ, ← map_sub]
        change φ ((f - 1) x.1) = 0
        rw [LinearMap.mem_ker.mp x.2, map_zero]⟩ :=
  rfl

/-- An equivariant linear equivalence induces a linear equivalence on `J1Quot`. -/
def j1QuotEquiv {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : Module.End K M} {g : Module.End K N}
    (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) :
    J1Quot f ≃ₗ[K] J1Quot g :=
  LinearEquiv.ofLinearMap
    (j1QuotMap e.toLinearMap he)
    (j1QuotMap e.symm.toLinearMap fun y ↦ by
      apply e.injective
      change e (e.symm (g y)) = e (f (e.symm y))
      rw [e.apply_symm_apply, he, e.apply_symm_apply])
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, j1QuotMap_mk]
      congr 1; apply Subtype.ext; exact e.apply_symm_apply y.1)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, j1QuotMap_mk]
      congr 1; apply Subtype.ext; exact e.symm_apply_apply x.1)

/-- Helper: if `P₁` and `P₂` are left-nondegenerate bilinear pairings on finite-dimensional spaces,
then their tensor product pairing is left-nondegenerate. -/
private lemma tensor_eq_zero_of_pairing_eq_zero {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (P₁ : V₁ →ₗ[K] W₁ →ₗ[K] K) (P₂ : V₂ →ₗ[K] W₂ →ₗ[K] K)
    (hP₁ : ∀ v₁ : V₁, (∀ w₁ : W₁, P₁ v₁ w₁ = 0) → v₁ = 0)
    (hP₂ : ∀ v₂ : V₂, (∀ w₂ : W₂, P₂ v₂ w₂ = 0) → v₂ = 0)
    (z : V₁ ⊗[K] V₂)
    (hz : ∀ (w₁ : W₁) (w₂ : W₂),
      TensorProduct.lift (LinearMap.mk₂ K (fun v₁ v₂ ↦ P₁ v₁ w₁ * P₂ v₂ w₂)
        (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, add_mul])
        (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
        (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add])
        (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm])) z = 0) :
    z = 0 := by
  -- For each `w₂ : W₂`, contract the right factor via `L w₂ : V₁ ⊗ V₂ →ₗ[K] V₁`.
  let L : W₂ → (V₁ ⊗[K] V₂ →ₗ[K] V₁) := fun w₂ ↦
    TensorProduct.lift (LinearMap.mk₂ K (fun v₁ v₂ ↦ P₂ v₂ w₂ • v₁)
      (fun _ _ _ ↦ smul_add _ _ _)
      (fun _ _ _ ↦ smul_comm _ _ _)
      (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, add_smul])
      (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]))
  have hL0 : ∀ w₂ : W₂, L w₂ z = 0 := fun w₂ ↦ by
    apply hP₁
    intro w₁
    have hEq : ∀ t : V₁ ⊗[K] V₂, P₁ (L w₂ t) w₁ =
        TensorProduct.lift (LinearMap.mk₂ K (fun v₁ v₂ ↦ P₁ v₁ w₁ * P₂ v₂ w₂)
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, add_mul])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
            mul_left_comm])) t := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul v₁ v₂ => simp [L, map_smul, mul_comm]
      | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb]
    rw [hEq z, hz w₁ w₂]
  let b₁ := Module.finBasis K V₁
  let b₂ := Module.finBasis K V₂
  let b12 := b₁.tensorProduct b₂
  have hz_exp : z = ∑ i : Fin (finrank K V₁),
      b₁ i ⊗ₜ[K] (∑ j : Fin (finrank K V₂), b12.repr z (i, j) • b₂ j) := by
    have h1 := (b12.sum_repr z).symm
    rw [Fintype.sum_prod_type] at h1
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul, b₁.tensorProduct_apply]
  have hcoeff : ∀ i : Fin (finrank K V₁),
      ∑ j : Fin (finrank K V₂), b12.repr z (i, j) • b₂ j = 0 := fun i ↦ by
    apply hP₂
    intro w₂
    have h0 := hL0 w₂
    rw [hz_exp, map_sum] at h0
    have hsum : ∑ k : Fin (finrank K V₁),
        P₂ (∑ j : Fin (finrank K V₂), b12.repr z (k, j) • b₂ j) w₂ • b₁ k = 0 := by
      have hterm : ∀ k : Fin (finrank K V₁),
          L w₂ (b₁ k ⊗ₜ[K] (∑ j : Fin (finrank K V₂), b12.repr z (k, j) • b₂ j)) =
            P₂ (∑ j : Fin (finrank K V₂), b12.repr z (k, j) • b₂ j) w₂ • b₁ k := fun k ↦ rfl
      simpa only [hterm] using h0
    exact Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hsum i
  rw [hz_exp]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hcoeff i, TensorProduct.tmul_zero]

/-- If `f₁` and `f₂` admit perfect invariant pairings `(B₁, g₁)` and `(B₂, g₂)` (with surjective
operators), then `j1QuotTensorMap f₁ f₂ : J1Quot f₁ ⊗ J1Quot f₂ →ₗ[K] J1Quot (f₁ ⊗ f₂)` is
injective (`results/half-spin-oddp-n1-extend.md` Prop. 2.4 core mechanism, `632c10a`). -/
theorem j1QuotTensorMap_injective {M₁ M₁' M₂ M₂' : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₁'] [Module K M₁'] [FiniteDimensional K M₁']
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    [AddCommGroup M₂'] [Module K M₂'] [FiniteDimensional K M₂']
    {f₁ : Module.End K M₁} {g₁ : Module.End K M₁'}
    {f₂ : Module.End K M₂} {g₂ : Module.End K M₂'}
    (hf₁ : Function.Surjective f₁) (hg₁ : Function.Surjective g₁)
    (hf₂ : Function.Surjective f₂) (hg₂ : Function.Surjective g₂)
    {B₁ : M₁ →ₗ[K] M₁' →ₗ[K] K} (hB₁ : B₁.IsPerfPair)
    (hinv₁ : ∀ x y, B₁ (f₁ x) (g₁ y) = B₁ x y)
    {B₂ : M₂ →ₗ[K] M₂' →ₗ[K] K} (hB₂ : B₂.IsPerfPair)
    (hinv₂ : ∀ x y, B₂ (f₂ x) (g₂ y) = B₂ x y) :
    Function.Injective (j1QuotTensorMap f₁ f₂) := by
  let P₁ := j1QuotPairing B₁ hinv₁
  let P₂ := j1QuotPairing B₂ hinv₂
  have hP₁ := j1QuotPairing_isPerfPair_of_surjective hf₁ hg₁ hB₁ hinv₁
  have hP₂ := j1QuotPairing_isPerfPair_of_surjective hf₂ hg₂ hB₂ hinv₂
  -- Tensor product pairing `B12` on `(M₁ ⊗ M₂) × (M₁' ⊗ M₂')`
  let B12 : (M₁ ⊗[K] M₂) →ₗ[K] (M₁' ⊗[K] M₂') →ₗ[K] K :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun x₁ x₂ ↦ TensorProduct.lift (LinearMap.mk₂ K (fun y₁ y₂ ↦ B₁ x₁ y₁ * B₂ x₂ y₂)
        (fun _ _ _ ↦ by rw [map_add, add_mul])
        (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
        (fun _ _ _ ↦ by rw [map_add, mul_add])
        (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])))
      (fun a b c ↦ TensorProduct.ext' fun y₁ y₂ ↦ by simp [map_add, add_mul])
      (fun r a c ↦ TensorProduct.ext' fun y₁ y₂ ↦ by simp [map_smul, mul_assoc])
      (fun a b c ↦ TensorProduct.ext' fun y₁ y₂ ↦ by simp [map_add, mul_add])
      (fun r a c ↦ TensorProduct.ext' fun y₁ y₂ ↦ by simp [map_smul, mul_left_comm]))
  have hinv12 : ∀ z w, B12 (TensorProduct.map f₁ f₂ z) (TensorProduct.map g₁ g₂ w) = B12 z w := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x₁ x₂ =>
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul y₁ y₂ => simp [B12, hinv₁, hinv₂]
      | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | add z₁ z₂ ih₁ ih₂ =>
      intro w
      rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ih₁ w, ih₂ w]
  let P12 := j1QuotPairing B12 hinv12
  have hcompat : ∀ (z : J1Quot f₁ ⊗[K] J1Quot f₂) (w₁ : J1Quot g₁) (w₂ : J1Quot g₂),
      P12 (j1QuotTensorMap f₁ f₂ z) (j1QuotTensorMap g₁ g₂ (w₁ ⊗ₜ[K] w₂)) =
        TensorProduct.lift (LinearMap.mk₂ K (fun v₁ v₂ ↦ P₁ v₁ w₁ * P₂ v₂ w₂)
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, add_mul])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
            mul_left_comm])) z := by
    intro z w₁ w₂
    refine Submodule.Quotient.induction_on _ w₁ fun y₁ ↦
      Submodule.Quotient.induction_on _ w₂ fun y₂ ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      refine Submodule.Quotient.induction_on _ v₁ fun x₁ ↦
        Submodule.Quotient.induction_on _ v₂ fun x₂ ↦ ?_
      simp [P12, P₁, P₂, B12]
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb]
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine tensor_eq_zero_of_pairing_eq_zero P₁ P₂
    (fun v₁ hv₁ ↦ hP₁.bijective_left.1 (by rw [map_zero]; exact LinearMap.ext hv₁))
    (fun v₂ hv₂ ↦ hP₂.bijective_left.1 (by rw [map_zero]; exact LinearMap.ext hv₂)) z
    fun w₁ w₂ ↦ ?_
  rw [← hcompat z w₁ w₂, hz, map_zero, LinearMap.zero_apply]

/-- Degree-`r` component of the canonical map `Ā(L₁) ⊗ Ā(L₂) → Ā(L₁ ⊕ L₂)`
(`results/half-spin-oddp-n1-extend.md` Prop. 2.4, `632c10a`). -/
noncomputable def j1ExtProdMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂]
    (u₁ : Module.End K M₁) (u₂ : Module.End K M₂) (r : ℕ) :
    (∀ i : Fin (r + 1), j1ExtQuot u₁ i.1 ⊗[K] j1ExtQuot u₂ (r - i.1)) →ₗ[K]
      j1ExtQuot (LinearMap.prodMap u₁ u₂) r :=
  ∑ i : Fin (r + 1),
    (j1QuotMap (extProdSummand K M₁ M₂ r i) (fun z ↦
      (LinearMap.congr_fun (extProdSummand_naturality u₁ u₂ r i) z).symm)).comp
      ((j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂)).comp (LinearMap.proj i))

/-- Helper: canonical inclusion `(∀ i, J1Quot (f i)) →ₗ[K] J1Quot (LinearMap.piMap f)` is
injective. Extracted on abstract modules to avoid unfolding exterior/tensor types in `isDefEq`. -/
private lemma j1QuotPi_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    (f : ∀ i, Module.End K (P i)) :
    Function.Injective (∑ i : ι,
      (j1QuotMap (LinearMap.single K P i) (fun x ↦ by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji])).comp (LinearMap.proj i) :
      (∀ i, J1Quot (f i)) →ₗ[K] J1Quot (LinearMap.piMap f)) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hlift : ∀ i : ι, ∃ x : invSub (f i), Submodule.Quotient.mk x = q i :=
    fun i ↦ Submodule.Quotient.mk_surjective _ (q i)
  choose x hx using hlift
  let xAll : invSub (LinearMap.piMap f) :=
    ⟨fun i ↦ (x i).1, by
      rw [invSub, LinearMap.mem_ker]; funext i
      exact LinearMap.mem_ker.mp (x i).2⟩
  have hsum_single : xAll =
      ∑ i : ι, ⟨Pi.single i (x i).1, by
        rw [invSub, LinearMap.mem_ker]; funext j
        by_cases hji : j = i
        · subst hji; simpa using LinearMap.mem_ker.mp (x j).2
        · simp [Pi.single_eq_of_ne hji]⟩ := by
    apply Subtype.ext; funext j
    simp [xAll, Finset.sum_apply]
  have heq : (∑ i : ι,
      (j1QuotMap (LinearMap.single K P i) (fun x ↦ by
        funext j; by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji])).comp (LinearMap.proj i)) q =
      Submodule.Quotient.mk xAll := by
    rw [hsum_single]
    change _ = (radInv (LinearMap.piMap f)).mkQ _
    rw [map_sum]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hx i, j1QuotMap_mk]
    rfl
  rw [heq, Submodule.Quotient.mk_eq_zero] at hq
  have hq2 : xAll.1 ∈ LinearMap.range (LinearMap.piMap f - 1) := hq.2
  rcases hq2 with ⟨w, hw⟩
  funext i
  rw [← hx i, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
  change (x i).1 ∈ LinearMap.ker (f i - 1) ⊓ LinearMap.range (f i - 1)
  refine ⟨(x i).2, ⟨w i, ?_⟩⟩
  exact congrFun hw i

/-- Helper: the exterior wedge pairing in complementary degrees `k` and `finrank K M - k` is
perfect and `(extMap k u, extMap (finrank K M - k) u)`-invariant for any unipotent `u`. -/
private lemma wedgePairing_isPerfPair_inv {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {u : Module.End K M} (hu : IsUnipotent u) {k : ℕ}
    (hk : k ≤ finrank K M) :
    ∃ B : (⋀[K]^k M) →ₗ[K] (⋀[K]^(finrank K M - k) M) →ₗ[K] K,
      B.IsPerfPair ∧ ∀ a b, B (extMap k u a) (extMap (finrank K M - k) u b) = B a b := by
  let vol := (Module.finBasis K M).exteriorPowerTopEquiv
  let W := exteriorPower.wedgePairing vol (Nat.add_sub_of_le hk)
  have hW : (exteriorPower.wedgePairing vol (Nat.add_sub_of_le hk)).IsPerfPair := inferInstance
  refine ⟨W, hW, ?_⟩
  have hcomp : W.compl₁₂ (extMap k u) (extMap (finrank K M - k) u) = W := by
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro a
    apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro b
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply, W,
      exteriorPower.wedgePairing, LinearMap.compr₂_apply, exteriorPower.wedge_ιMulti,
      extMap, exteriorPower.map_apply_ιMulti]
    have happ : Fin.append (u ∘ a) (u ∘ b) = u ∘ Fin.append a b := by
      funext t; refine Fin.addCases ?_ ?_ t <;> intro j <;> simp
    rw [happ]
    have hmap : ∀ {n : ℕ} (h : k + (finrank K M - k) = n) (vol' : (⋀[K]^n M) ≃ₗ[K] K)
        (h1 : extMap n u = 1),
        (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
          (exteriorPower.ιMulti K (k + (finrank K M - k)) (u ∘ Fin.append a b)) =
        (h ▸ (vol' : (⋀[K]^n M) →ₗ[K] K))
          (exteriorPower.ιMulti K (k + (finrank K M - k)) (Fin.append a b)) := by
      intro n h vol' h1; subst h
      change vol' (exteriorPower.ιMulti K (k + (finrank K M - k)) (u ∘ Fin.append a b)) =
        vol' (exteriorPower.ιMulti K (k + (finrank K M - k)) (Fin.append a b))
      rw [← exteriorPower.map_apply_ιMulti, ← extMap, h1, Module.End.one_apply]
    exact hmap (Nat.add_sub_of_le hk) vol (extMap_finrank_eq_one hu)
  intro a b; exact LinearMap.congr_fun (LinearMap.congr_fun hcomp a) b

/-- **Proposition 2.4 (Q11b)** (`results/half-spin-oddp-n1-extend.md` §2.3, `632c10a`):
for any unipotent `u₁ : End K M₁` and `u₂ : End K M₂` on finite-dimensional spaces, the degree-`r`
graded product map `⨁_{i=0}^r Ā^i(u₁) ⊗ Ā^(r - i)(u₂) → Ā^r(u₁ ⊕ u₂)` is injective. -/
theorem j1ExtProdMap_injective {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    {u₁ : Module.End K M₁} {u₂ : Module.End K M₂}
    (hu₁ : IsUnipotent u₁) (hu₂ : IsUnipotent u₂) (r : ℕ) :
    Function.Injective (j1ExtProdMap u₁ u₂ r) := by
  classical
  let fPi : ∀ i : Fin (r + 1), Module.End K ((⋀[K]^i.1 M₁) ⊗[K] (⋀[K]^(r - i.1) M₂)) :=
    fun i ↦ TensorProduct.map (extMap i.1 u₁) (extMap (r - i.1) u₂)
  let ePiTo : (∀ i : Fin (r + 1), J1Quot (fPi i)) →ₗ[K] J1Quot (LinearMap.piMap fPi) :=
    ∑ i : Fin (r + 1),
      (j1QuotMap (LinearMap.single K (fun j : Fin (r + 1) ↦
          (⋀[K]^j.1 M₁) ⊗[K] (⋀[K]^(r - j.1) M₂)) i) (fun x ↦ by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji])).comp (LinearMap.proj i)
  have hePiTo_inj : Function.Injective ePiTo := j1QuotPi_injective fPi
  -- Check that `j1ExtProdMap u₁ u₂ r` factors as `j1QuotEquiv ∘ ePiTo ∘ piMap (...)`.
  have hfac : j1ExtProdMap u₁ u₂ r =
      (j1QuotEquiv (extProdEquiv K M₁ M₂ r) (extProdEquiv_naturality u₁ u₂ r)).toLinearMap.comp
        (ePiTo.comp (LinearMap.piMap fun i : Fin (r + 1) ↦
          j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂))) := by
    refine LinearMap.ext fun q ↦ ?_
    have hlift : ∀ i : Fin (r + 1),
        (j1QuotMap (extProdSummand K M₁ M₂ r i) (fun z ↦
            (LinearMap.congr_fun (extProdSummand_naturality u₁ u₂ r i) z).symm))
          (j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂) (q i)) =
        j1QuotEquiv (extProdEquiv K M₁ M₂ r) (extProdEquiv_naturality u₁ u₂ r)
          (j1QuotMap (LinearMap.single K (fun j : Fin (r + 1) ↦
                (⋀[K]^j.1 M₁) ⊗[K] (⋀[K]^(r - j.1) M₂)) i) (fun x ↦ by
              funext j; by_cases hji : j = i
              · subst hji; simp
              · simp [Pi.single_eq_of_ne hji])
            (j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂) (q i))) := fun i ↦ by
      generalize j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂) (q i) = t
      refine Submodule.Quotient.induction_on _ t fun z ↦ ?_
      simp only [j1QuotMap_mk, j1QuotEquiv, LinearEquiv.coe_ofLinearMap]
      congr 1; apply Subtype.ext
      change extProdSummand K M₁ M₂ r i z.1 = extProdTo K M₁ M₂ r (Pi.single i z.1)
      simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [j1ExtProdMap, ePiTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, map_sum, LinearEquiv.coe_coe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hlift i
  rw [hfac]
  refine (j1QuotEquiv (extProdEquiv K M₁ M₂ r) (extProdEquiv_naturality u₁ u₂ r)).injective.comp
    (hePiTo_inj.comp ?_)
  -- Coordinatewise injectivity of `j1QuotTensorMap (extMap i u₁) (extMap (r - i) u₂)`.
  intro x y hxy
  funext i
  have hi : j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂) (x i) =
      j1QuotTensorMap (extMap i.1 u₁) (extMap (r - i.1) u₂) (y i) := congrFun hxy i
  by_cases hle₁ : i.1 ≤ finrank K M₁
  · by_cases hle₂ : r - i.1 ≤ finrank K M₂
    · -- Both degrees are within bounds, so both have perfect invariant wedge pairings!
      obtain ⟨B₁, hB₁, hinv₁⟩ := wedgePairing_isPerfPair_inv hu₁ hle₁
      obtain ⟨B₂, hB₂, hinv₂⟩ := wedgePairing_isPerfPair_inv hu₂ hle₂
      exact j1QuotTensorMap_injective
        (OddPBarrier.extMapEquiv hu₁ i.1).surjective
        (OddPBarrier.extMapEquiv hu₁ (finrank K M₁ - i.1)).surjective
        (OddPBarrier.extMapEquiv hu₂ (r - i.1)).surjective
        (OddPBarrier.extMapEquiv hu₂ (finrank K M₂ - (r - i.1))).surjective
        hB₁ hinv₁ hB₂ hinv₂ hi
    · -- `finrank K M₂ < r - i.1`, so `j1ExtQuot u₂ (r - i.1)` is subsingleton.
      have h0 : finrank K (j1ExtQuot u₂ (r - i.1)) = 0 := by
        rw [finrank_j1Quot_eq_n1, n1, blockCount_extMap_of_finrank_lt u₂ (by omega)]
      have hsub : Subsingleton (j1ExtQuot u₂ (r - i.1)) := Module.finrank_zero_iff.mp h0
      have hzero : ∀ z : j1ExtQuot u₁ i.1 ⊗[K] j1ExtQuot u₂ (r - i.1), z = 0 := fun z ↦ by
        refine TensorProduct.inductionOn z (fun a b ↦ ?_)
          (fun a b ha hb ↦ by rw [ha, hb, add_zero])
        rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
      exact (hzero (x i)).trans (hzero (y i)).symm
  · -- `finrank K M₁ < i.1`, so `j1ExtQuot u₁ i.1` is subsingleton.
    have h0 : finrank K (j1ExtQuot u₁ i.1) = 0 := by
      rw [finrank_j1Quot_eq_n1, n1, blockCount_extMap_of_finrank_lt u₁ (by omega)]
    have hsub : Subsingleton (j1ExtQuot u₁ i.1) := Module.finrank_zero_iff.mp h0
    have hzero : ∀ z : j1ExtQuot u₁ i.1 ⊗[K] j1ExtQuot u₂ (r - i.1), z = 0 := fun z ↦ by
      refine TensorProduct.inductionOn z (fun a b ↦ ?_)
        (fun a b ha hb ↦ by rw [ha, hb, add_zero])
      rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    exact (hzero (x i)).trans (hzero (y i)).symm

end J1QuotientAlgebra

/-! ### 4. Graded tensor induction and `Ten` ring homomorphism mod `I_p` -/

section GradedTensorInductionAndTenRingHom

variable {K : Type*} [Field K]

/-- Cyclic induction preserves unipotency in characteristic `p`. -/
private lemma isUnipotent_cyclicIndOp (p : ℕ) [Fact p.Prime] [CharP K p] {W : Type*}
    [AddCommGroup W] [Module K W] {h : Module.End K W} (hh : IsUnipotent h) :
    IsUnipotent (cyclicIndOp K p h) := by
  obtain ⟨N, hN⟩ := hh
  refine ⟨p * N, ?_⟩
  have hpow : ∀ k (w : Fin p → W) (i : Fin p),
      ((cyclicIndOp K p h - 1) ^ (p * k)) w i = ((h - 1) ^ k) (w i) := by
    intro k; induction k with
    | zero => intro w i; simp
    | succ k ih =>
      intro w i
      rw [Nat.mul_succ, pow_add, Module.End.mul_apply, ih, cyclicIndOp_sub_one_pow_p,
        pow_succ, Module.End.mul_apply]
  refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
  rw [hpow N w i, hN]; rfl

/-- Tensor induction `tenOp K p h` preserves unipotency in characteristic `p`. -/
private lemma isUnipotent_tenOp (p : ℕ) [Fact p.Prime] [CharP K p] {I : Type*}
    [Fintype I] [DecidableEq I] {h : Module.End K (I → K)} (hh : IsUnipotent h) :
    IsUnipotent (tenOp K p h) := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, hN⟩ := hh
  refine ⟨p ^ (N + 1), ?_⟩
  have hle : N ≤ p ^ N := (Nat.lt_pow_self hp.one_lt).le
  have hpow : (h - 1) ^ (p ^ N) = 0 := by
    rw [← Nat.sub_add_cancel hle, pow_add, hN, mul_zero]
  exact tenOp_inflation p hpow

/-- Explicit matrix entry of `tenOp K p h` on a standard basis vector `Pi.single γ 1`. -/
private lemma tenOp_single (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) (γ β : Fin p → I) :
    tenOp K p h (Pi.single γ (1 : K)) β =
      if ∀ i : Fin p, i ≠ ⟨0, (Fact.out : p.Prime).pos⟩ →
          β i = γ ((cycPerm p (Fact.out : p.Prime).pos).symm i)
      then h (Pi.single (γ ((cycPerm p (Fact.out : p.Prime).pos).symm
          ⟨0, (Fact.out : p.Prime).pos⟩)) 1) (β ⟨0, (Fact.out : p.Prime).pos⟩)
      else 0 := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  change ∑ x : I, h (Pi.single x 1) (β ⟨0, hp.pos⟩) *
      Pi.single (M := fun _ ↦ K) γ (1 : K) (Function.update β ⟨0, hp.pos⟩ x ∘ σ) =
    if ∀ i : Fin p, i ≠ ⟨0, hp.pos⟩ → β i = γ (σ.symm i)
    then h (Pi.single (γ (σ.symm ⟨0, hp.pos⟩)) 1) (β ⟨0, hp.pos⟩)
    else 0
  split_ifs with hcond
  · rw [Finset.sum_eq_single (γ (σ.symm ⟨0, hp.pos⟩))]
    · have hupd : Function.update β ⟨0, hp.pos⟩ (γ (σ.symm ⟨0, hp.pos⟩)) ∘ σ = γ := by
        funext j
        change Function.update β ⟨0, hp.pos⟩ (γ (σ.symm ⟨0, hp.pos⟩)) (σ j) = γ j
        by_cases hj : σ j = ⟨0, hp.pos⟩
        · rw [hj, Function.update_self, ← hj, Equiv.symm_apply_apply]
        · rw [Function.update_of_ne hj, hcond (σ j) hj, Equiv.symm_apply_apply]
      rw [hupd, Pi.single_eq_same, mul_one]
    · intro x _ hne
      have hupd : Function.update β ⟨0, hp.pos⟩ x ∘ σ ≠ γ := by
        intro hEq
        have := congrFun hEq (σ.symm ⟨0, hp.pos⟩)
        simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_self] at this
        exact hne this
      rw [Pi.single_eq_of_ne hupd, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hupd : Function.update β ⟨0, hp.pos⟩ x ∘ σ ≠ γ := by
      intro hEq; apply hcond; intro i hi
      have := congrFun hEq (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      rwa [Function.update_of_ne hi] at this
    rw [Pi.single_eq_of_ne hupd, mul_zero]

/-- Universe-polymorphic collapse of a sum weighted by `tenOp K p h (Pi.single γ 1) β`. -/
private lemma sum_tenOp_single (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (h : Module.End K (I → K)) (β : Fin p → I) (F : (Fin p → I) → K) :
    ∑ γ : Fin p → I, tenOp K p h (Pi.single γ 1) β * F γ =
      ∑ x : I, h (Pi.single x 1) (β ⟨0, (Fact.out : p.Prime).pos⟩) *
        F (Function.update β ⟨0, (Fact.out : p.Prime).pos⟩ x ∘
          cycPerm p (Fact.out : p.Prime).pos) := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  let φ : I → (Fin p → I) := fun x ↦ Function.update β ⟨0, hp.pos⟩ x ∘ σ
  have hφ_inj : Function.Injective φ := fun x₁ x₂ hEq ↦ by
    have := congrFun hEq (σ.symm ⟨0, hp.pos⟩)
    simp only [φ, Function.comp_apply, Equiv.apply_symm_apply, Function.update_self] at this
    exact this
  have hsub : ∑ γ ∈ Finset.univ.image φ, tenOp K p h (Pi.single γ 1) β * F γ =
      ∑ γ : Fin p → I, tenOp K p h (Pi.single γ 1) β * F γ := by
    refine Finset.sum_subset (Finset.subset_univ _) fun γ _ hnot ↦ ?_
    rw [tenOp_single]
    have hfail : ¬ ∀ i : Fin p, i ≠ ⟨0, hp.pos⟩ → β i = γ (σ.symm i) := by
      intro hcond; apply hnot
      refine Finset.mem_image.mpr ⟨γ (σ.symm ⟨0, hp.pos⟩), Finset.mem_univ _, ?_⟩
      funext j; dsimp only [φ, Function.comp_apply]
      by_cases hj : σ j = ⟨0, hp.pos⟩
      · rw [hj, Function.update_self, ← hj, Equiv.symm_apply_apply]
      · rw [Function.update_of_ne hj, hcond (σ j) hj, Equiv.symm_apply_apply]
    split_ifs with hc
    · exact absurd hc hfail
    · rw [zero_mul]
  rw [← hsub, Finset.sum_image (fun _ _ _ _ h' ↦ hφ_inj h')]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tenOp_single]
  have hcond : ∀ i : Fin p, i ≠ ⟨0, hp.pos⟩ → β i = φ x (σ.symm i) := fun i hi ↦ by
    simp only [φ, Function.comp_apply, Equiv.apply_symm_apply, Function.update_of_ne hi]
  have h0 : φ x (σ.symm ⟨0, hp.pos⟩) = x := by
    simp only [φ, Function.comp_apply, Equiv.apply_symm_apply, Function.update_self]
  split_ifs with hc
  · rw [h0]
  · exact absurd hcond hc

/-- Helper: sum over a subtype equals sum over the corresponding filtered finset. -/
private lemma sum_subtype_eq_sum_filter {α β : Type*} [Fintype α] [AddCommMonoid β]
    (P : α → Prop) [DecidablePred P] [Fintype {x : α // P x}] (f : α → β) :
    (∑ x : {x : α // P x}, f x.1) = ∑ x ∈ Finset.univ.filter P, f x := by
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun x₁ _ x₂ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Unified orbit criterion for membership in `I_p`: if a unipotent operator `u` on `I → K`
strictly shifts a tag `tag : I → T` along a fixed-point-free order-`p` permutation `ρ` of `T`
that lifts to a bijection `shift : Equiv.Perm I`, then `InIp p u`. -/
private lemma inIp_of_free_cyc_action (p : ℕ) [Fact p.Prime] [CharP K p] {I T : Type*}
    [Finite I] [DecidableEq I] [Finite T]
    {u : Module.End K (I → K)} (hu : IsUnipotent u)
    (tag : I → T) (ρ : Equiv.Perm T) (hρ_pow : ρ ^ p = 1) (hρ_free : ∀ t, ρ t ≠ t)
    (shift : Equiv.Perm I) (hshift : ∀ x, tag (shift x) = ρ (tag x))
    (hu_tag : ∀ x y : I, u (Pi.single x 1) y ≠ 0 → tag y = ρ (tag x)) :
    InIp p u := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : Fintype T := Fintype.ofFinite T
  have hp : p.Prime := Fact.out
  have hρ_mod : ∀ n : ℕ, ρ ^ n = ρ ^ (n % p) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hρ_pow, one_pow, one_mul]
  have hshift_pow : ∀ (k : ℕ) (x : I), tag ((shift ^ k) x) = (ρ ^ k) (tag x) := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, hshift, ih, pow_succ', Equiv.Perm.mul_apply]
  have hρ_inj : ∀ (t : T) (k₁ k₂ : Fin p), (ρ ^ k₁.1) t = (ρ ^ k₂.1) t → k₁ = k₂ := by
    intro t k₁ k₂ hEq
    by_contra hne
    have hfix : ∃ d : ℕ, 0 < d ∧ d < p ∧ (ρ ^ d) t = t := by
      by_cases hlt : k₁.1 < k₂.1
      · refine ⟨k₂.1 - k₁.1, by omega, by omega, ?_⟩
        apply (ρ ^ k₁.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hEq]
      · have hgt : k₂.1 < k₁.1 := by omega
        refine ⟨k₁.1 - k₂.1, by omega, by omega, ?_⟩
        apply (ρ ^ k₂.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, hEq]
    obtain ⟨d, hd_pos, hd_lt, hd_fix⟩ := hfix
    have hd_nz : (d : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hd_pos hd_lt
    let m : ℕ := ((d : ZMod p)⁻¹).val
    have hdm_mod : (d * m) % p = 1 := by
      have hz : ((d * m : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [Nat.cast_mul]
        change (d : ZMod p) * (((d : ZMod p)⁻¹).val : ZMod p) = 1
        rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hd_nz]
      have h1 := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_one] at h1
      exact h1
    have hpow_fix : ∀ r : ℕ, ((ρ ^ d) ^ r) t = t := by
      intro r; induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hd_fix]
    have hρt : ρ t = t := by
      calc ρ t = (ρ ^ 1) t := by simp
        _ = (ρ ^ ((d * m) % p)) t := by rw [hdm_mod]
        _ = (ρ ^ (d * m)) t := by rw [← hρ_mod]
        _ = ((ρ ^ d) ^ m) t := by rw [pow_mul]
        _ = t := hpow_fix m
    exact hρ_free t hρt
  let rel : Setoid T :=
    { r := fun t₁ t₂ ↦ ∃ k : Fin p, (ρ ^ k.1) t₁ = t₂
      iseqv :=
        { refl := fun t ↦ ⟨⟨0, hp.pos⟩, by simp⟩
          symm := by
            rintro t₁ t₂ ⟨k, rfl⟩
            refine ⟨⟨(p - k.1) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
            rw [← Equiv.Perm.mul_apply, ← hρ_mod, ← pow_add, Nat.sub_add_cancel k.2.le, hρ_pow]
            rfl
          trans := by
            rintro t₁ t₂ t₃ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
            refine ⟨⟨(k₂.1 + k₁.1) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
            rw [← hρ_mod, pow_add, Equiv.Perm.mul_apply] } }
  let Q := Quotient rel
  let Iq (q : Q) := {x : I // Quotient.mk rel (tag x) = q}
  let uq (q : Q) : Module.End K (Iq q → K) :=
    { toFun := fun v y ↦ ∑ x : Iq q, u (Pi.single x.1 1) y.1 * v x
      map_add' := fun v w ↦ funext fun y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ funext fun y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring }
  let eSplit : (I → K) ≃ₗ[K] (∀ q : Q, Iq q → K) :=
    { toFun := fun v q x ↦ v x.1
      invFun := fun w x ↦ w (Quotient.mk rel (tag x)) ⟨x, rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ funext fun q ↦ funext fun x ↦ by
        rcases x with ⟨x, rfl⟩; rfl }
  have hexp : ∀ (v : I → K) (y : I), u v y = ∑ x : I, u (Pi.single x 1) y * v x := fun v y ↦ by
    have hv : v = ∑ x : I, v x • Pi.single x (1 : K) := by
      funext z; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hconj : ∀ v, eSplit (u v) = LinearMap.piMap uq (eSplit v) := fun v ↦ by
    funext q y
    change u v y.1 = ∑ x : Iq q, u (Pi.single x.1 1) y.1 * v x.1
    rw [hexp v y.1]
    symm
    rw [sum_subtype_eq_sum_filter (fun x : I ↦ Quotient.mk rel (tag x) = q)
      (fun x ↦ u (Pi.single x 1) y.1 * v x), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hmem : Quotient.mk rel (tag x) = q
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      by_cases hnz : u (Pi.single x 1) y.1 = 0
      · simp [hnz]
      · exfalso; apply hmem
        have hty : tag y.1 = ρ (tag x) := hu_tag x y.1 hnz
        have hrel : rel.r (tag x) (tag y.1) := ⟨⟨1, hp.one_lt⟩, by simpa using hty.symm⟩
        exact (Quotient.sound hrel).trans y.2
  have huq_unip : ∀ q : Q, IsUnipotent (uq q) := by
    obtain ⟨N, hN⟩ := hu
    have hpow_conj : ∀ (k : ℕ) (v : I → K),
        eSplit (((u - 1) ^ k) v) = ((LinearMap.piMap uq - 1) ^ k) (eSplit v) := by
      intro k; induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change eSplit (u (((u - 1) ^ k) v) - ((u - 1) ^ k) v) = _
        rw [map_sub, hconj, ih]; rfl
    have hpi_pow : ∀ (k : ℕ) (w : ∀ q : Q, Iq q → K) (q : Q),
        (((LinearMap.piMap uq - 1) ^ k) w) q = ((uq q - 1) ^ k) (w q) := by
      intro k; induction k with
      | zero => intro w q; simp
      | succ k ih =>
        intro w q
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change (LinearMap.piMap uq (((LinearMap.piMap uq - 1) ^ k) w)) q -
            (((LinearMap.piMap uq - 1) ^ k) w) q = _
        rw [← ih]; rfl
    intro q; refine ⟨N, LinearMap.ext fun v ↦ ?_⟩
    let w : ∀ r : Q, Iq r → K := Pi.single q v
    have h0 := congrFun (hpow_conj N (eSplit.symm w)) q
    rw [hN, LinearMap.zero_apply, map_zero, eSplit.apply_symm_apply, hpi_pow] at h0
    simpa [w] using h0.symm
  -- Each orbit piece `uq q` is conjugate to `twistedCyclicOp K p Aq`, hence lies in `I_p`.
  have huq_inIp : ∀ q : Q, InIp p (uq q) := fun q ↦ by
    let t₀ : T := Quotient.out q
    have ht₀ : Quotient.mk rel t₀ = q := Quotient.out_eq q
    let F₀ := {x : I // tag x = t₀}
    let toF : Fin p × F₀ → Iq q := fun p' ↦
      ⟨(shift ^ p'.1.1) p'.2.1, by
        rw [hshift_pow, p'.2.2, ← ht₀]
        have hrel : rel.r t₀ ((ρ ^ p'.1.1) t₀) := ⟨p'.1, rfl⟩
        exact (Quotient.sound hrel).symm⟩
    have htoF_bij : Function.Bijective toF := by
      constructor
      · rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ hEq
        have hval : (shift ^ k₁.1) x₁.1 = (shift ^ k₂.1) x₂.1 := congrArg Subtype.val hEq
        have htag := congrArg tag hval
        rw [hshift_pow, hshift_pow, x₁.2, x₂.2] at htag
        have hk : k₁ = k₂ := hρ_inj t₀ k₁ k₂ htag
        subst hk
        have hx : x₁.1 = x₂.1 := (shift ^ k₁.1).injective hval
        exact Prod.ext rfl (Subtype.ext hx)
      · rintro ⟨y, hy⟩
        have hrel : rel.r t₀ (tag y) := Quotient.exact (ht₀.trans hy.symm)
        obtain ⟨k, hk⟩ := hrel
        let x : I := (shift ^ k.1).symm y
        have hx : tag x = t₀ := by
          apply (ρ ^ k.1).injective
          rw [← hshift_pow, Equiv.apply_symm_apply, hk]
        exact ⟨(k, ⟨x, hx⟩), Subtype.ext (Equiv.apply_symm_apply (shift ^ k.1) y)⟩
    let eOrb : (Fin p × F₀) ≃ Iq q := Equiv.ofBijective toF htoF_bij
    let prev : Fin p → Fin p := fun k ↦
      if h : k.1 = 0 then ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ else ⟨k.1 - 1, by omega⟩
    let eQ : (Iq q → K) ≃ₗ[K] (Fin p → F₀ → K) :=
      { toFun := fun v k x ↦ v (eOrb (k, x))
        invFun := fun w y ↦ w (eOrb.symm y).1 (eOrb.symm y).2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun y ↦ by simp
        right_inv := fun w ↦ funext fun k ↦ funext fun x ↦ by simp }
    let Aq : Fin p → Module.End K (F₀ → K) := fun k ↦
      { toFun := fun w x₀ ↦
          ∑ x₁ : F₀, u (Pi.single (eOrb (prev k, x₁)).1 1) (eOrb (k, x₀)).1 * w x₁
        map_add' := fun w₁ w₂ ↦ funext fun x₀ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c w ↦ funext fun x₀ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x₁ _ ↦ by ring }
    have hQ_conj : ∀ v, eQ (uq q v) = twistedCyclicOp K p Aq (eQ v) := fun v ↦ by
      funext k x₀
      change ∑ x : Iq q, u (Pi.single x.1 1) (eOrb (k, x₀)).1 * v x =
        twistedCyclicOp K p Aq (eQ v) k x₀
      rw [← Equiv.sum_comp eOrb, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (prev k)]
      · dsimp only [twistedCyclicOp, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hk0 : k.1 = 0
        · simp only [hk0, ↓reduceDIte, Aq, LinearMap.coe_mk, AddHom.coe_mk, prev, eQ,
            LinearEquiv.coe_mk]
        · simp only [hk0, ↓reduceDIte, Aq, LinearMap.coe_mk, AddHom.coe_mk, prev, eQ,
            LinearEquiv.coe_mk]
      · intro k' _ hne
        refine Finset.sum_eq_zero fun x₁ _ ↦ ?_
        by_cases hnz : u (Pi.single (eOrb (k', x₁)).1 1) (eOrb (k, x₀)).1 = 0
        · simp [hnz]
        · exfalso; apply hne
          have htag := hu_tag _ _ hnz
          have h1 : tag (eOrb (k, x₀)).1 = (ρ ^ k.1) t₀ := by
            change tag ((shift ^ k.1) x₀.1) = _; rw [hshift_pow, x₀.2]
          have h2 : tag (eOrb (k', x₁)).1 = (ρ ^ k'.1) t₀ := by
            change tag ((shift ^ k'.1) x₁.1) = _; rw [hshift_pow, x₁.2]
          rw [h1, h2] at htag
          have hsucc : ρ ((ρ ^ k'.1) t₀) = (ρ ^ ((k'.1 + 1) % p)) t₀ := by
            rw [← hρ_mod, pow_succ', Equiv.Perm.mul_apply]
          rw [hsucc] at htag
          have hk_eq : k = ⟨(k'.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ := hρ_inj t₀ _ _ htag
          have hval : k.1 = (k'.1 + 1) % p := congrArg Fin.val hk_eq
          dsimp only [prev]
          by_cases hk0 : k.1 = 0
          · simp only [hk0, ↓reduceDIte]
            apply Fin.ext; dsimp
            by_cases hlt : k'.1 + 1 < p
            · rw [Nat.mod_eq_of_lt hlt] at hval; omega
            · omega
          · simp only [hk0, ↓reduceDIte]
            apply Fin.ext; dsimp
            by_cases hlt : k'.1 + 1 < p
            · rw [Nat.mod_eq_of_lt hlt] at hval; omega
            · have heq : k'.1 + 1 = p := by omega
              rw [heq, Nat.mod_self] at hval; omega
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact inIp_of_twistedCyclicOp p (huq_unip q) Aq eQ hQ_conj
  intro c hc
  rw [blockCount_conj' u (LinearMap.piMap uq) eSplit hconj c, blockCount_piMap]
  exact Finset.sum_eq_zero fun q _ ↦ huq_inIp q c hc

/-- Direct-sum operator on `(I₁ ⊕ I₂) → K` induced by `h₁ : End K (I₁ → K)` and
`h₂ : End K (I₂ → K)`. -/
def sumFunOp {I₁ I₂ : Type*} (h₁ : Module.End K (I₁ → K)) (h₂ : Module.End K (I₂ → K)) :
    Module.End K ((I₁ ⊕ I₂) → K) where
  toFun v s := Sum.casesOn s (fun i₁ ↦ h₁ (v ∘ Sum.inl) i₁) (fun i₂ ↦ h₂ (v ∘ Sum.inr) i₂)
  map_add' v w := funext fun s ↦ by
    cases s with
    | inl i₁ =>
      change h₁ (fun x ↦ v (Sum.inl x) + w (Sum.inl x)) i₁ = _
      exact congrFun (map_add h₁ (v ∘ Sum.inl) (w ∘ Sum.inl)) i₁
    | inr i₂ =>
      change h₂ (fun x ↦ v (Sum.inr x) + w (Sum.inr x)) i₂ = _
      exact congrFun (map_add h₂ (v ∘ Sum.inr) (w ∘ Sum.inr)) i₂
  map_smul' c v := funext fun s ↦ by
    cases s with
    | inl i₁ =>
      change h₁ (c • (v ∘ Sum.inl)) i₁ = c * h₁ (v ∘ Sum.inl) i₁
      rw [map_smul]; rfl
    | inr i₂ =>
      change h₂ (c • (v ∘ Sum.inr)) i₂ = c * h₂ (v ∘ Sum.inr) i₂
      rw [map_smul]; rfl

/-- **Lemma 7.2(a) (`Ten` additivity mod `I_p`)** (`results/half-spin-oddp-solve.md` §7, `f21407e`,
verified in `results/half-spin-oddp-check.md` §2.13):
for prime `p` in char `p` and unipotent `h₁, h₂`,
`Ten(h₁ ⊕ h₂) ≡ Ten(h₁) ⊕ Ten(h₂) (mod I_p)`. -/
theorem tenOp_prodMap_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p] {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {h₁ : Module.End K (I₁ → K)} {h₂ : Module.End K (I₂ → K)}
    (hh₁ : IsUnipotent h₁) (hh₂ : IsUnipotent h₂) :
    SameModIp p (tenOp K p (sumFunOp h₁ h₂))
      (LinearMap.prodMap (tenOp K p h₁) (tenOp K p h₂)) := by
  classical
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  have hsum_unip : IsUnipotent (sumFunOp h₁ h₂) := by
    let eS : ((I₁ ⊕ I₂) → K) ≃ₗ[K] ((I₁ → K) × (I₂ → K)) :=
      { toFun := fun v ↦ (v ∘ Sum.inl, v ∘ Sum.inr)
        invFun := fun p' s ↦ Sum.casesOn s p'.1 p'.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun s ↦ by cases s <;> rfl
        right_inv := fun _ ↦ rfl }
    obtain ⟨N₁, hN₁⟩ := hh₁
    obtain ⟨N₂, hN₂⟩ := hh₂
    refine ⟨max N₁ N₂, LinearMap.ext fun v ↦ funext fun s ↦ ?_⟩
    have hpow : ∀ (k : ℕ) (v : (I₁ ⊕ I₂) → K),
        eS (((sumFunOp h₁ h₂ - 1) ^ k) v) =
          (((h₁ - 1) ^ k) (v ∘ Sum.inl), ((h₂ - 1) ^ k) (v ∘ Sum.inr)) := by
      intro k; induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply]
        have hstep : ∀ w, eS ((sumFunOp h₁ h₂ - 1) w) =
            ((h₁ - 1) (w ∘ Sum.inl), (h₂ - 1) (w ∘ Sum.inr)) := fun _ ↦ rfl
        rw [hstep]
        have h1 : (((sumFunOp h₁ h₂ - 1) ^ k) v) ∘ Sum.inl = ((h₁ - 1) ^ k) (v ∘ Sum.inl) :=
          congrArg Prod.fst (ih v)
        have h2 : (((sumFunOp h₁ h₂ - 1) ^ k) v) ∘ Sum.inr = ((h₂ - 1) ^ k) (v ∘ Sum.inr) :=
          congrArg Prod.snd (ih v)
        rw [h1, h2, ← Module.End.mul_apply, ← pow_succ', ← Module.End.mul_apply, ← pow_succ']
    have hN1' : (h₁ - 1) ^ max N₁ N₂ = 0 := by
      rw [← Nat.sub_add_cancel (le_max_left N₁ N₂), pow_add, hN₁, mul_zero]
    have hN2' : (h₂ - 1) ^ max N₁ N₂ = 0 := by
      rw [← Nat.sub_add_cancel (le_max_right N₁ N₂), pow_add, hN₂, mul_zero]
    have h0 := hpow (max N₁ N₂) v
    rw [hN1', hN2'] at h0
    cases s with
    | inl i₁ => exact congrFun (congrArg Prod.fst h0) i₁
    | inr i₂ => exact congrFun (congrArg Prod.snd h0) i₂
  have hten_unip : IsUnipotent (tenOp K p (sumFunOp h₁ h₂)) := isUnipotent_tenOp p hsum_unip
  -- Helpers for `sumFunOp` on `Pi.single`.
  have hsum_inl_inl : ∀ (x y : I₁),
      sumFunOp h₁ h₂ (Pi.single (Sum.inl x) (1 : K)) (Sum.inl y) = h₁ (Pi.single x 1) y := by
    intro x y
    change h₁ (Pi.single (Sum.inl x) (1 : K) ∘ Sum.inl) y = h₁ (Pi.single x 1) y
    refine congrFun (congrArg h₁ ?_) y
    funext z; simp [Pi.single_apply]
  have hsum_inr_inr : ∀ (x y : I₂),
      sumFunOp h₁ h₂ (Pi.single (Sum.inr x) (1 : K)) (Sum.inr y) = h₂ (Pi.single x 1) y := by
    intro x y
    change h₂ (Pi.single (Sum.inr x) (1 : K) ∘ Sum.inr) y = h₂ (Pi.single x 1) y
    refine congrFun (congrArg h₂ ?_) y
    funext z; simp [Pi.single_apply]
  have hsum_inl_inr : ∀ (x : I₁) (y : I₂),
      sumFunOp h₁ h₂ (Pi.single (Sum.inl x) (1 : K)) (Sum.inr y) = 0 := by
    intro x y
    change h₂ (Pi.single (Sum.inl x) (1 : K) ∘ Sum.inr) y = 0
    have h0 : Pi.single (Sum.inl x) (1 : K) ∘ Sum.inr = (0 : I₂ → K) := by
      funext z; simp
    rw [h0, map_zero]; rfl
  have hsum_inr_inl : ∀ (x : I₂) (y : I₁),
      sumFunOp h₁ h₂ (Pi.single (Sum.inr x) (1 : K)) (Sum.inl y) = 0 := by
    intro x y
    change h₁ (Pi.single (Sum.inr x) (1 : K) ∘ Sum.inl) y = 0
    have h0 : Pi.single (Sum.inr x) (1 : K) ∘ Sum.inl = (0 : I₁ → K) := by
      funext z; simp
    rw [h0, map_zero]; rfl
  -- Partition `Fin p → I₁ ⊕ I₂` into pure-left, pure-right, and mixed tuples.
  let isPureL (α : Fin p → I₁ ⊕ I₂) : Prop := ∀ j, (α j).isLeft = true
  let isPureR (α : Fin p → I₁ ⊕ I₂) : Prop := ∀ j, (α j).isLeft = false
  let Mixed := {α : Fin p → I₁ ⊕ I₂ // ¬ isPureL α ∧ ¬ isPureR α}
  let uM : Module.End K (Mixed → K) :=
    { toFun := fun v β ↦ ∑ x : I₁ ⊕ I₂,
        sumFunOp h₁ h₂ (Pi.single x 1) (β.1 ⟨0, hp.pos⟩) *
          if hm : ¬ isPureL (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ) ∧
                  ¬ isPureR (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ)
          then v ⟨Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ, hm⟩ else 0
      map_add' := fun v w ↦ funext fun β ↦ by
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
      map_smul' := fun c v ↦ funext fun β ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring }
  let ePart : ((Fin p → I₁ ⊕ I₂) → K) ≃ₗ[K]
      (((Fin p → I₁) → K) × ((Fin p → I₂) → K)) × (Mixed → K) :=
    { toFun := fun v ↦
        ((fun α₁ ↦ v (Sum.inl ∘ α₁), fun α₂ ↦ v (Sum.inr ∘ α₂)), fun α ↦ v α.1)
      invFun := fun w α ↦
        if hL : isPureL α then
          w.1.1 (fun j ↦ match h : α j with
            | Sum.inl x => x
            | Sum.inr _ => False.elim (by have hj := hL j; rw [h] at hj; simp at hj))
        else if hR : isPureR α then
          w.1.2 (fun j ↦ match h : α j with
            | Sum.inr x => x
            | Sum.inl _ => False.elim (by have hj := hR j; rw [h] at hj; simp at hj))
        else w.2 ⟨α, hL, hR⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ by
        dsimp only
        by_cases hL : isPureL α
        · simp only [hL, ↓reduceDIte]
          congr 1; funext j
          dsimp only [Function.comp_apply]
          split
          · next x h => exact h.symm
          · next y h => exact False.elim (by have hj := hL j; rw [h] at hj; simp at hj)
        · simp only [hL, ↓reduceDIte]
          by_cases hR : isPureR α
          · simp only [hR, ↓reduceDIte]
            congr 1; funext j
            dsimp only [Function.comp_apply]
            split
            · next y h => exact h.symm
            · next x h => exact False.elim (by have hj := hR j; rw [h] at hj; simp at hj)
          · simp only [hR, ↓reduceDIte]
      right_inv := by
        rintro ⟨⟨w₁, w₂⟩, wM⟩
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext α₁
          have hL : isPureL (Sum.inl ∘ α₁) := fun _ ↦ rfl
          simp only [hL, ↓reduceDIte]; rfl
        · funext α₂
          have hR : isPureR (Sum.inr ∘ α₂) := fun _ ↦ rfl
          have hnotL : ¬ isPureL (Sum.inr ∘ α₂) := fun h ↦ by
            have := h ⟨0, hp.pos⟩; simp at this
          simp only [hnotL, hR, ↓reduceDIte]; rfl
        · funext ⟨α, hL, hR⟩
          simp only [hL, hR, ↓reduceDIte] }
  have hpart_conj : ∀ v, ePart (tenOp K p (sumFunOp h₁ h₂) v) =
      LinearMap.prodMap (LinearMap.prodMap (tenOp K p h₁) (tenOp K p h₂)) uM (ePart v) := by
    intro v
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext α₁
      change ∑ x : I₁ ⊕ I₂, sumFunOp h₁ h₂ (Pi.single x 1) (Sum.inl (α₁ ⟨0, hp.pos⟩)) *
          v (Function.update (Sum.inl ∘ α₁) ⟨0, hp.pos⟩ x ∘ σ) =
        ∑ x : I₁, h₁ (Pi.single x 1) (α₁ ⟨0, hp.pos⟩) *
          v (Sum.inl ∘ (Function.update α₁ ⟨0, hp.pos⟩ x ∘ σ))
      rw [Fintype.sum_sum_type]
      have hR0 : ∑ x : I₂, sumFunOp h₁ h₂ (Pi.single (Sum.inr x) 1) (Sum.inl (α₁ ⟨0, hp.pos⟩)) *
          v (Function.update (Sum.inl ∘ α₁) ⟨0, hp.pos⟩ (Sum.inr x) ∘ σ) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ by rw [hsum_inr_inl, zero_mul]
      rw [hR0, add_zero]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hsum_inl_inl]
      congr 2; funext j
      change Function.update (Sum.inl ∘ α₁) ⟨0, hp.pos⟩ (Sum.inl x) (σ j) =
        Sum.inl (Function.update α₁ ⟨0, hp.pos⟩ x (σ j))
      by_cases hj : σ j = ⟨0, hp.pos⟩
      · rw [hj, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
    · funext α₂
      change ∑ x : I₁ ⊕ I₂, sumFunOp h₁ h₂ (Pi.single x 1) (Sum.inr (α₂ ⟨0, hp.pos⟩)) *
          v (Function.update (Sum.inr ∘ α₂) ⟨0, hp.pos⟩ x ∘ σ) =
        ∑ x : I₂, h₂ (Pi.single x 1) (α₂ ⟨0, hp.pos⟩) *
          v (Sum.inr ∘ (Function.update α₂ ⟨0, hp.pos⟩ x ∘ σ))
      rw [Fintype.sum_sum_type]
      have hL0 : ∑ x : I₁, sumFunOp h₁ h₂ (Pi.single (Sum.inl x) 1) (Sum.inr (α₂ ⟨0, hp.pos⟩)) *
          v (Function.update (Sum.inr ∘ α₂) ⟨0, hp.pos⟩ (Sum.inl x) ∘ σ) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ by rw [hsum_inl_inr, zero_mul]
      rw [hL0, zero_add]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hsum_inr_inr]
      congr 2; funext j
      change Function.update (Sum.inr ∘ α₂) ⟨0, hp.pos⟩ (Sum.inr x) (σ j) =
        Sum.inr (Function.update α₂ ⟨0, hp.pos⟩ x (σ j))
      by_cases hj : σ j = ⟨0, hp.pos⟩
      · rw [hj, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
    · funext β
      change ∑ x : I₁ ⊕ I₂, sumFunOp h₁ h₂ (Pi.single x 1) (β.1 ⟨0, hp.pos⟩) *
          v (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ) = _
      dsimp only [uM, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hnz : sumFunOp h₁ h₂ (Pi.single x 1) (β.1 ⟨0, hp.pos⟩) = 0
      · rw [hnz, zero_mul, zero_mul]
      · have hisL : x.isLeft = (β.1 ⟨0, hp.pos⟩).isLeft := by
          cases x <;> cases hβ0 : β.1 ⟨0, hp.pos⟩
          · rfl
          · exfalso; rw [hβ0, hsum_inl_inr] at hnz; exact hnz rfl
          · exfalso; rw [hβ0, hsum_inr_inl] at hnz; exact hnz rfl
          · rfl
        have hm : ¬ isPureL (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ) ∧
                  ¬ isPureR (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ) := by
          have hisL_upd : ∀ j, (Function.update β.1 ⟨0, hp.pos⟩ x j).isLeft = (β.1 j).isLeft := by
            intro j; by_cases hj : j = ⟨0, hp.pos⟩
            · subst hj; simpa using hisL
            · rw [Function.update_of_ne hj]
          constructor
          · intro hL; apply β.2.1; intro j
            have := hL (σ.symm j)
            simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
            rwa [hisL_upd] at this
          · intro hR; apply β.2.2; intro j
            have := hR (σ.symm j)
            simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
            rwa [hisL_upd] at this
        split_ifs
        rfl
  -- `uM` is unipotent (a direct summand of the unipotent operator `tenOp K p (sumFunOp h₁ h₂)`).
  have huM_unip : IsUnipotent uM := by
    obtain ⟨N, hN⟩ := hten_unip
    refine ⟨N, LinearMap.ext fun w ↦ ?_⟩
    have hpow : ∀ (k : ℕ) (v : (Fin p → I₁ ⊕ I₂) → K),
        (ePart (((tenOp K p (sumFunOp h₁ h₂) - 1) ^ k) v)).2 = ((uM - 1) ^ k) (ePart v).2 := by
      intro k; induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        have h1 := congrArg Prod.snd (hpart_conj (((tenOp K p (sumFunOp h₁ h₂) - 1) ^ k) v))
        change (ePart (tenOp K p (sumFunOp h₁ h₂) (((tenOp K p (sumFunOp h₁ h₂) - 1) ^ k) v) -
            ((tenOp K p (sumFunOp h₁ h₂) - 1) ^ k) v)).2 = _
        rw [map_sub, Prod.snd_sub, h1, LinearMap.prodMap_apply, ih]; rfl
    have h0 := hpow N (ePart.symm ((0, 0), w))
    rw [hN, LinearMap.zero_apply, map_zero, ePart.apply_symm_apply] at h0
    exact h0.symm
  -- Apply `inIp_of_free_cyc_action` to `uM` with tag `m j = (α j).isLeft` and `ρ m = m ∘ σ.symm`.
  let Mask := {m : Fin p → Bool // ¬ (∀ j, m j = true) ∧ ¬ (∀ j, m j = false)}
  let tag : Mixed → Mask := fun α ↦ ⟨fun j ↦ (α.1 j).isLeft, α.2.1, α.2.2⟩
  let ρ : Equiv.Perm Mask :=
    { toFun := fun m ↦ ⟨m.1 ∘ σ.symm,
        fun h ↦ m.2.1 fun j ↦ by simpa using h (σ j),
        fun h ↦ m.2.2 fun j ↦ by simpa using h (σ j)⟩
      invFun := fun m ↦ ⟨m.1 ∘ σ,
        fun h ↦ m.2.1 fun j ↦ by simpa using h (σ.symm j),
        fun h ↦ m.2.2 fun j ↦ by simpa using h (σ.symm j)⟩
      left_inv := fun m ↦ Subtype.ext (funext fun j ↦ by simp)
      right_inv := fun m ↦ Subtype.ext (funext fun j ↦ by simp) }
  have hρ_pow_val : ∀ k (m : Mask) (j : Fin p), ((ρ ^ k) m).1 j = m.1 ((σ.symm ^ k) j) := by
    intro k; induction k with
    | zero => intro m j; simp
    | succ k ih =>
      intro m j
      rw [pow_succ', Equiv.Perm.mul_apply]
      change ((ρ ^ k) m).1 (σ.symm j) = _
      rw [ih, pow_succ, Equiv.Perm.mul_apply]
  have hρ_pow : ρ ^ p = 1 := by
    ext m j
    rw [hρ_pow_val]
    have hsp : σ⁻¹ ^ p = 1 := by
      rw [inv_pow, show σ ^ p = 1 from cycPerm_pow_self p hp.pos, inv_one]
    change m.1 ((σ⁻¹ ^ p) j) = m.1 j
    rw [hsp]; rfl
  have hρ_free : ∀ m : Mask, ρ m ≠ m := fun m hEq ↦ by
    have hstep : ∀ j : Fin p, m.1 (σ.symm j) = m.1 j := fun j ↦
      congrFun (congrArg Subtype.val hEq) j
    have hconst : ∀ k (hk : k < p), m.1 ⟨k, hk⟩ = m.1 ⟨0, hp.pos⟩ := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hprev : σ.symm ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
          apply σ.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext; exact (Nat.mod_eq_of_lt hk).symm
        have h1 := hstep ⟨k + 1, hk⟩
        rw [hprev] at h1
        exact h1.symm.trans (ih (by omega))
    cases h0 : m.1 ⟨0, hp.pos⟩
    · exact m.2.2 fun j ↦ (hconst j.1 j.2).trans h0
    · exact m.2.1 fun j ↦ (hconst j.1 j.2).trans h0
  let shift : Equiv.Perm Mixed :=
    { toFun := fun α ↦ ⟨α.1 ∘ σ.symm,
        fun h ↦ α.2.1 fun j ↦ by simpa using h (σ j),
        fun h ↦ α.2.2 fun j ↦ by simpa using h (σ j)⟩
      invFun := fun α ↦ ⟨α.1 ∘ σ,
        fun h ↦ α.2.1 fun j ↦ by simpa using h (σ.symm j),
        fun h ↦ α.2.2 fun j ↦ by simpa using h (σ.symm j)⟩
      left_inv := fun α ↦ Subtype.ext (funext fun j ↦ by simp)
      right_inv := fun α ↦ Subtype.ext (funext fun j ↦ by simp) }
  have huM_tag : ∀ α β : Mixed, uM (Pi.single α 1) β ≠ 0 → tag β = ρ (tag α) := by
    intro α β hnz
    dsimp only [uM, LinearMap.coe_mk, AddHom.coe_mk] at hnz
    obtain ⟨x, _, hx_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hsum_nz : sumFunOp h₁ h₂ (Pi.single x 1) (β.1 ⟨0, hp.pos⟩) ≠ 0 :=
      left_ne_zero_of_mul hx_nz
    have hisL : x.isLeft = (β.1 ⟨0, hp.pos⟩).isLeft := by
      cases x <;> cases hβ0 : β.1 ⟨0, hp.pos⟩
      · rfl
      · exfalso; rw [hβ0, hsum_inl_inr] at hsum_nz; exact hsum_nz rfl
      · exfalso; rw [hβ0, hsum_inr_inl] at hsum_nz; exact hsum_nz rfl
      · rfl
    have hif_nz : (if hm : ¬ isPureL (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ) ∧
        ¬ isPureR (Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ)
        then Pi.single (M := fun _ ↦ K) α (1 : K) ⟨Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ, hm⟩
        else (0 : K)) ≠ 0 :=
      right_ne_zero_of_mul hx_nz
    split_ifs at hif_nz with hm
    · have hEq : (⟨Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ, hm⟩ : Mixed) = α := by
        by_contra hne; exact hif_nz (Pi.single_eq_of_ne (M := fun _ ↦ K) hne (1 : K))
      have hα : Function.update β.1 ⟨0, hp.pos⟩ x ∘ σ = α.1 := congrArg Subtype.val hEq
      apply Subtype.ext; funext j
      change (β.1 j).isLeft = (α.1 (σ.symm j)).isLeft
      rw [← hα, Function.comp_apply, Equiv.apply_symm_apply]
      by_cases hj : j = ⟨0, hp.pos⟩
      · subst hj; simpa using hisL.symm
      · rw [Function.update_of_ne hj]
    · exact absurd rfl hif_nz
  have huM_inIp : InIp p uM :=
    inIp_of_free_cyc_action p huM_unip tag ρ hρ_pow hρ_free shift (fun _ ↦ rfl) huM_tag
  intro c hc
  rw [blockCount_conj' _ _ ePart hpart_conj c, blockCount_prodMap, huM_inIp c hc, add_zero]

/-- Equivalence `((Fin p → I₁ × I₂) → K) ≃ₗ[K] (((Fin p → I₁) × (Fin p → I₂)) → K)` witnessing
multiplicativity of `tenOp`. -/
def tenOpProdEquiv (K : Type*) [Field K] (p : ℕ) (I₁ I₂ : Type*) :
    ((Fin p → I₁ × I₂) → K) ≃ₗ[K] (((Fin p → I₁) × (Fin p → I₂)) → K) where
  toFun v β := v (fun j ↦ (β.1 j, β.2 j))
  invFun w α := w (fun j ↦ (α j).1, fun j ↦ (α j).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma 7.2(b) (`Ten` multiplicativity)** (`results/half-spin-oddp-solve.md` §7, `f21407e`,
verified in `results/half-spin-oddp-check.md` §2.13):
`Ten(h₁ ⊗ h₂)` is canonically conjugate to `Ten(h₁) ⊗ Ten(h₂)`. -/
theorem tenOp_prodFunOp_conj (p : ℕ) [Fact p.Prime] {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (h₁ : Module.End K (I₁ → K)) (h₂ : Module.End K (I₂ → K))
    (v : (Fin p → I₁ × I₂) → K) :
    tenOpProdEquiv K p I₁ I₂ (tenOp K p (prodFunOp h₁ h₂) v) =
      prodFunOp (tenOp K p h₁) (tenOp K p h₂) (tenOpProdEquiv K p I₁ I₂ v) := by
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  funext ⟨β₁, β₂⟩
  change ∑ x : I₁ × I₂, prodFunOp h₁ h₂ (Pi.single x 1) (β₁ ⟨0, hp.pos⟩, β₂ ⟨0, hp.pos⟩) *
      v (Function.update (fun j ↦ (β₁ j, β₂ j)) ⟨0, hp.pos⟩ x ∘ σ) =
    ∑ γ₁ : Fin p → I₁, ∑ γ₂ : Fin p → I₂,
      tenOp K p h₁ (Pi.single γ₁ 1) β₁ * tenOp K p h₂ (Pi.single γ₂ 1) β₂ *
        v (fun j ↦ (γ₁ j, γ₂ j))
  -- Simplify LHS via `Fintype.sum_prod_type` and `prodFunOp` on `Pi.single (x₁, x₂) 1`.
  have hpf_single : ∀ (x₁ : I₁) (x₂ : I₂) (y₁ : I₁) (y₂ : I₂),
      prodFunOp h₁ h₂ (Pi.single (x₁, x₂) (1 : K)) (y₁, y₂) =
        h₁ (Pi.single x₁ 1) y₁ * h₂ (Pi.single x₂ 1) y₂ := by
    intro x₁ x₂ y₁ y₂
    dsimp only [prodFunOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single x₂]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne (fun h ↦ hb (congrArg Prod.snd h)), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Pi.single_eq_of_ne (fun h ↦ ha (congrArg Prod.fst h)), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Fintype.sum_prod_type]
  -- Simplify RHS by collapsing `γ₁` and `γ₂` sums using `sum_tenOp_single`.
  have hrhs : ∑ γ₁ : Fin p → I₁, ∑ γ₂ : Fin p → I₂,
        tenOp K p h₁ (Pi.single γ₁ 1) β₁ * tenOp K p h₂ (Pi.single γ₂ 1) β₂ *
          v (fun j ↦ (γ₁ j, γ₂ j)) =
      ∑ γ₁ : Fin p → I₁, tenOp K p h₁ (Pi.single γ₁ 1) β₁ *
        (∑ γ₂ : Fin p → I₂, tenOp K p h₂ (Pi.single γ₂ 1) β₂ * v (fun j ↦ (γ₁ j, γ₂ j))) := by
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ₂ _ ↦ by ring
  rw [hrhs]
  have h1 := sum_tenOp_single p h₁ β₁ (fun γ₁ ↦ ∑ γ₂ : Fin p → I₂,
    tenOp K p h₂ (Pi.single γ₂ 1) β₂ * v (fun j ↦ (γ₁ j, γ₂ j)))
  rw [h1]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  have h2 := sum_tenOp_single p h₂ β₂ (fun γ₂ ↦
    v (fun j ↦ ((Function.update β₁ ⟨0, hp.pos⟩ x₁ ∘ σ) j, γ₂ j)))
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [hpf_single, mul_assoc]
  congr 2; congr 1; funext j
  change Function.update (fun i ↦ (β₁ i, β₂ i)) ⟨0, hp.pos⟩ (x₁, x₂) (σ j) =
    (Function.update β₁ ⟨0, hp.pos⟩ x₁ (σ j), Function.update β₂ ⟨0, hp.pos⟩ x₂ (σ j))
  by_cases hj : σ j = ⟨0, hp.pos⟩
  · rw [hj, Function.update_self, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj]

/-- **Lemma 7.2(b) (Jordan block form)** (`results/half-spin-oddp-solve.md` §7, `f21407e`):
`Ten(h₁ ⊗ h₂)` has the exact same Jordan block counts as `Ten(h₁) ⊗ Ten(h₂)`. -/
theorem blockCount_tenOp_prodFunOp (p : ℕ) [Fact p.Prime] {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (h₁ : Module.End K (I₁ → K)) (h₂ : Module.End K (I₂ → K)) (c : ℕ) :
    blockCount (tenOp K p (prodFunOp h₁ h₂)) c =
      blockCount (TensorProduct.map (tenOp K p h₁) (tenOp K p h₂)) c := by
  rw [blockCount_conj' _ _ (tenOpProdEquiv K p I₁ I₂) (tenOp_prodFunOp_conj p h₁ h₂) c]
  exact blockCount_conj' _ _ (prodFunEquivTensor K (Fin p → I₁) (Fin p → I₂))
    (prodFunEquivTensor_map (tenOp K p h₁) (tenOp K p h₂)) c

/-- Uncurried cyclic-induction operator on `(Fin p × I) → K`, canonically conjugate to
`cyclicIndOp K p h`. -/
def curryIndOp (p : ℕ) [Fact p.Prime] {I : Type*}
    (h : Module.End K (I → K)) : Module.End K ((Fin p × I) → K) where
  toFun v cx :=
    if h0 : cx.1.1 = 0 then
      h (fun y ↦ v (⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩, y)) cx.2
    else
      v (⟨cx.1.1 - 1, by omega⟩, cx.2)
  map_add' v w := funext fun cx ↦ by
    by_cases h0 : cx.1.1 = 0
    · simp only [h0, ↓reduceDIte, Pi.add_apply]
      change h ((fun y ↦ v (⟨p - 1, _⟩, y)) + (fun y ↦ w (⟨p - 1, _⟩, y))) cx.2 = _
      rw [map_add]; rfl
    · simp only [h0, ↓reduceDIte, Pi.add_apply]
  map_smul' c v := funext fun cx ↦ by
    by_cases h0 : cx.1.1 = 0
    · simp only [h0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      change h (c • fun y ↦ v (⟨p - 1, _⟩, y)) cx.2 = _
      rw [map_smul]; rfl
    · simp only [h0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- **Lemma 7.2(c) (`Ten` kills `I_p`)** (`results/half-spin-oddp-solve.md` §7, `f21407e`,
verified in `results/half-spin-oddp-check.md` §2.13):
for prime `p` in char `p` and any unipotent `h : End K (I → K)`, `Ten(Ind(h)) ∈ I_p`. -/
theorem tenOp_cyclicIndOp_inIp (p : ℕ) [Fact p.Prime] [CharP K p] {I : Type*}
    [Fintype I] [DecidableEq I] {h : Module.End K (I → K)} (hh : IsUnipotent h) :
    InIp p (tenOp K p (curryIndOp p h)) := by
  classical
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  -- `curryIndOp p h` is conjugate to `cyclicIndOp K p h`, hence unipotent.
  have hcur_unip : IsUnipotent (curryIndOp p h) := by
    let eC : ((Fin p × I) → K) ≃ₗ[K] (Fin p → I → K) :=
      { toFun := fun v c x ↦ v (c, x)
        invFun := fun w cx ↦ w cx.1 cx.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hconj : ∀ v, eC (curryIndOp p h v) = cyclicIndOp K p h (eC v) := fun v ↦ by
      funext c x
      dsimp only [eC, curryIndOp, cyclicIndOp, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h0 : c.1 = 0 <;> simp [h0]
    obtain ⟨N, hN⟩ := isUnipotent_cyclicIndOp p hh
    refine ⟨N, ?_⟩
    have hpow : ∀ (k : ℕ) v, eC (((curryIndOp p h - 1) ^ k) v) =
        ((cyclicIndOp K p h - 1) ^ k) (eC v) := by
      intro k; induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change eC (curryIndOp p h (((curryIndOp p h - 1) ^ k) v) -
            ((curryIndOp p h - 1) ^ k) v) = _
        rw [map_sub, hconj, ih]; rfl
    refine LinearMap.ext fun v ↦ eC.injective ?_
    rw [hpow N v, hN, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  have hten_unip : IsUnipotent (tenOp K p (curryIndOp p h)) := isUnipotent_tenOp p hcur_unip
  -- Key property of `curryIndOp`: `(c₀, x₀) ↦ (c₁, x₁)` vanishes unless `c₁ = σ c₀`.
  have hcur_nz : ∀ (a b : Fin p × I),
      curryIndOp p h (Pi.single a 1) b ≠ 0 → b.1 = σ a.1 := by
    rintro ⟨c₀, x₀⟩ ⟨c₁, x₁⟩ hnz
    dsimp only [curryIndOp, LinearMap.coe_mk, AddHom.coe_mk] at hnz
    by_cases h0 : c₁.1 = 0
    · simp only [h0, ↓reduceDIte] at hnz
      have hc₀ : c₀ = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := by
        by_contra hne
        have hzero : (fun y ↦ Pi.single (M := fun _ ↦ K) (c₀, x₀) (1 : K)
            (⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩, y)) = (0 : I → K) := by
          funext y
          exact Pi.single_eq_of_ne (M := fun _ ↦ K)
            (fun hEq ↦ hne (congrArg Prod.fst hEq).symm) (1 : K)
        rw [hzero, map_zero] at hnz; exact hnz rfl
      rw [hc₀]; apply Fin.ext
      change c₁.1 = (p - 1 + 1) % p
      rw [Nat.sub_add_cancel hp.one_le, Nat.mod_self, h0]
    · simp only [h0, ↓reduceDIte] at hnz
      have hEq : (⟨c₁.1 - 1, by omega⟩, x₁) = (c₀, x₀) := by
        by_contra hne
        exact hnz (Pi.single_eq_of_ne (M := fun _ ↦ K) hne (1 : K))
      have hc₀ : c₀.1 = c₁.1 - 1 := (congrArg Prod.fst hEq).symm |> congrArg Fin.val
      apply Fin.ext
      change c₁.1 = (c₀.1 + 1) % p
      rw [hc₀, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt c₁.2]
  -- Partition `Fin p → Fin p × I` globally by `sumMod α := (∑ j, (α j).1) % p`.
  let sumMod (α : Fin p → Fin p × I) : Fin p :=
    ⟨(∑ j : Fin p, (α j).1.1) % p, Nat.mod_lt _ hp.pos⟩
  let shift0 (m : Fin p) (α : Fin p → Fin p × I) : Fin p → Fin p × I :=
    Function.update α ⟨0, hp.pos⟩
      (⟨((α ⟨0, hp.pos⟩).1.1 + m.1) % p, Nat.mod_lt _ hp.pos⟩, (α ⟨0, hp.pos⟩).2)
  have hsumMod_shift0 : ∀ (m : Fin p) (α : Fin p → Fin p × I),
      (sumMod (shift0 m α)).1 = ((sumMod α).1 + m.1) % p := fun m α ↦ by
    dsimp only [sumMod]
    have hsplit : ∀ (f : Fin p → ℕ),
        ∑ j : Fin p, f j = f ⟨0, hp.pos⟩ + ∑ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, f j := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
    rw [hsplit (fun j ↦ (shift0 m α j).1.1), hsplit (fun j ↦ (α j).1.1)]
    have herase : ∑ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, (shift0 m α j).1.1 =
        ∑ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, (α j).1.1 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ ⟨0, hp.pos⟩ := (Finset.mem_erase.mp hj).1
      simp only [shift0, Function.update_of_ne hne]
    rw [herase]
    have h0 : (shift0 m α ⟨0, hp.pos⟩).1.1 = ((α ⟨0, hp.pos⟩).1.1 + m.1) % p := by
      simp [shift0]
    rw [h0]
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  let S0 := {α : Fin p → Fin p × I // (sumMod α).1 = 0}
  let negMod (m : Fin p) : Fin p := ⟨(p - m.1) % p, Nat.mod_lt _ hp.pos⟩
  have hshift0_add : ∀ (m₁ m₂ : Fin p) (α : Fin p → Fin p × I),
      shift0 m₂ (shift0 m₁ α) =
        shift0 ⟨(m₁.1 + m₂.1) % p, Nat.mod_lt _ hp.pos⟩ α := fun m₁ m₂ α ↦ by
    funext j
    by_cases hj : j = ⟨0, hp.pos⟩
    · subst hj
      simp only [shift0, Function.update_self]
      refine Prod.ext (Fin.ext ?_) rfl
      change (((α ⟨0, hp.pos⟩).1.1 + m₁.1) % p + m₂.1) % p =
        ((α ⟨0, hp.pos⟩).1.1 + (m₁.1 + m₂.1) % p) % p
      conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [add_assoc]
    · simp only [shift0, Function.update_of_ne hj]
  have hshift0_zero : ∀ α : Fin p → Fin p × I, shift0 ⟨0, hp.pos⟩ α = α := fun α ↦ by
    funext j
    by_cases hj : j = ⟨0, hp.pos⟩
    · subst hj
      simp only [shift0, Function.update_self, add_zero, Nat.mod_eq_of_lt (α ⟨0, hp.pos⟩).1.2,
        Fin.eta, Prod.mk.eta]
    · simp only [shift0, Function.update_of_ne hj]
  let eSum : (Fin p × S0) ≃ (Fin p → Fin p × I) :=
    { toFun := fun p' ↦ shift0 p'.1 p'.2.1
      invFun := fun α ↦
        (sumMod α, ⟨shift0 (negMod (sumMod α)) α, by
          rw [hsumMod_shift0]
          dsimp only [negMod, sumMod]
          have hlt : (∑ j : Fin p, (α j).1.1) % p < p := Nat.mod_lt _ hp.pos
          rw [Nat.add_mod_mod, Nat.add_sub_cancel' hlt.le, Nat.mod_self]⟩)
      left_inv := by
        rintro ⟨m, ⟨α, hα⟩⟩
        have hm : sumMod (shift0 m α) = m := Fin.ext (by
          rw [hsumMod_shift0, hα, zero_add, Nat.mod_eq_of_lt m.2])
        refine Prod.ext hm (Subtype.ext ?_)
        dsimp only
        rw [hm, hshift0_add]
        have h0 : (m.1 + (negMod m).1) % p = 0 := by
          dsimp only [negMod]
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_sub_cancel' m.2.le, Nat.mod_self]
        have hfin : (⟨(m.1 + (negMod m).1) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = ⟨0, hp.pos⟩ :=
          Fin.ext h0
        rw [hfin, hshift0_zero]
      right_inv := fun α ↦ by
        dsimp only
        rw [hshift0_add]
        have h0 : ((negMod (sumMod α)).1 + (sumMod α).1) % p = 0 := by
          dsimp only [negMod]
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.sub_add_cancel (sumMod α).2.le, Nat.mod_self]
        have hfin : (⟨((negMod (sumMod α)).1 + (sumMod α).1) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
            ⟨0, hp.pos⟩ := Fin.ext h0
        rw [hfin, hshift0_zero] }
  let e : ((Fin p → Fin p × I) → K) ≃ₗ[K] (Fin p → S0 → K) :=
    { toFun := fun v m α₀ ↦ v (eSum (m, α₀))
      invFun := fun w α ↦ w (eSum.symm α).1 (eSum.symm α).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun α ↦ by simp
      right_inv := fun w ↦ funext fun m ↦ funext fun α₀ ↦ by simp }
  let prev : Fin p → Fin p := fun m ↦
    if h : m.1 = 0 then ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ else ⟨m.1 - 1, by omega⟩
  let A : Fin p → Module.End K (S0 → K) := fun m ↦
    { toFun := fun w α₀ ↦
        let β := shift0 m α₀.1
        ∑ x₀ : I,
          let a : Fin p × I := (σ.symm (β ⟨0, hp.pos⟩).1, x₀)
          curryIndOp p h (Pi.single a 1) (β ⟨0, hp.pos⟩) *
            w (eSum.symm (Function.update β ⟨0, hp.pos⟩ a ∘ σ)).2
      map_add' := fun w₁ w₂ ↦ funext fun α₀ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ funext fun α₀ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x₀ _ ↦ by ring }
  have hconj : ∀ v, e (tenOp K p (curryIndOp p h) v) = twistedCyclicOp K p A (e v) := fun v ↦ by
    funext m α₀
    let β := shift0 m α₀.1
    change ∑ a : Fin p × I, curryIndOp p h (Pi.single a 1) (β ⟨0, hp.pos⟩) *
        v (Function.update β ⟨0, hp.pos⟩ a ∘ σ) =
      twistedCyclicOp K p A (e v) m α₀
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (σ.symm (β ⟨0, hp.pos⟩).1)]
    · have hsum_prev : ∀ x₀ : I,
          sumMod (Function.update β ⟨0, hp.pos⟩ (σ.symm (β ⟨0, hp.pos⟩).1, x₀) ∘ σ) = prev m := by
        intro x₀
        let c := (β ⟨0, hp.pos⟩).1
        have hcomp_sum : ∑ j : Fin p,
            ((Function.update β ⟨0, hp.pos⟩ (σ.symm c, x₀) ∘ σ) j).1.1 =
            ∑ j : Fin p, (Function.update β ⟨0, hp.pos⟩ (σ.symm c, x₀) j).1.1 :=
          Equiv.sum_comp σ fun j ↦ (Function.update β ⟨0, hp.pos⟩ (σ.symm c, x₀) j).1.1
        have hsplit : ∀ (f : Fin p → ℕ),
            ∑ j : Fin p, f j = f ⟨0, hp.pos⟩ + ∑ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, f j := fun f ↦
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
        have hβ_sum : (sumMod β).1 = m.1 := by
          rw [hsumMod_shift0, α₀.2, zero_add, Nat.mod_eq_of_lt m.2]
        have herase : ∑ j ∈ Finset.univ.erase ⟨0, hp.pos⟩,
              (Function.update β ⟨0, hp.pos⟩ (σ.symm c, x₀) j).1.1 =
            ∑ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, (β j).1.1 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hσc : ((σ.symm c).1 + 1) % p = c.1 := by
          have h1 := Equiv.apply_symm_apply σ c
          exact congrArg Fin.val h1
        have hmod_step : ((∑ j : Fin p,
            (Function.update β ⟨0, hp.pos⟩ (σ.symm c, x₀) j).1.1) + 1) % p = m.1 := by
          rw [hsplit (fun j ↦ (Function.update β ⟨0, hp.pos⟩ (σ.symm c, x₀) j).1.1),
            herase, Function.update_self]
          have h1 : ((σ.symm c).1 + ∑ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, (β j).1.1 + 1) % p =
              (((σ.symm c).1 + 1) % p + ∑ j ∈ Finset.univ.erase ⟨0, hp.pos⟩, (β j).1.1) % p := by
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [h1, hσc]
          have h2 := hsplit (fun j ↦ (β j).1.1)
          rw [← h2]
          exact hβ_sum
        apply Fin.ext
        change (∑ j : Fin p,
            ((Function.update β ⟨0, hp.pos⟩ (σ.symm c, x₀) ∘ σ) j).1.1) % p = (prev m).1
        rw [hcomp_sum]
        set S := ∑ j : Fin p, (Function.update β ⟨0, hp.pos⟩ (σ.symm c, x₀) j).1.1
        have hSlt : S % p < p := Nat.mod_lt S hp.pos
        have hS1 : (S % p + 1) % p = m.1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact hmod_step
        dsimp only [prev]
        by_cases hm0 : m.1 = 0
        · simp only [hm0, ↓reduceDIte]
          by_cases hlt : S % p + 1 < p
          · rw [Nat.mod_eq_of_lt hlt] at hS1; omega
          · omega
        · simp only [hm0, ↓reduceDIte]
          by_cases hlt : S % p + 1 < p
          · rw [Nat.mod_eq_of_lt hlt] at hS1; omega
          · have heq : S % p + 1 = p := by omega
            rw [heq, Nat.mod_self] at hS1; omega
      have hterm : ∀ x₀ : I,
          v (Function.update β ⟨0, hp.pos⟩ (σ.symm (β ⟨0, hp.pos⟩).1, x₀) ∘ σ) =
          e v (prev m) (eSum.symm
            (Function.update β ⟨0, hp.pos⟩ (σ.symm (β ⟨0, hp.pos⟩).1, x₀) ∘ σ)).2 := fun x₀ ↦ by
        let α := Function.update β ⟨0, hp.pos⟩ (σ.symm (β ⟨0, hp.pos⟩).1, x₀) ∘ σ
        have hfst : (eSum.symm α).1 = prev m := hsum_prev x₀
        change v α = v (eSum (prev m, (eSum.symm α).2))
        rw [← hfst, Prod.mk.eta, Equiv.apply_symm_apply]
      dsimp only [twistedCyclicOp, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hm0 : m.1 = 0
      · simp only [hm0, ↓reduceDIte, A, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        have hpv : (⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ : Fin p) = prev m :=
          Fin.ext (by dsimp only [prev]; simp [hm0])
        rw [hpv, hterm x₀]
      · simp only [hm0, ↓reduceDIte, A, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        have hpv : (⟨m.1 - 1, by omega⟩ : Fin p) = prev m :=
          Fin.ext (by dsimp only [prev]; simp [hm0])
        rw [hpv, hterm x₀]
    · intro c₀ _ hne
      refine Finset.sum_eq_zero fun x₀ _ ↦ ?_
      have h0 : curryIndOp p h (Pi.single (c₀, x₀) 1) (β ⟨0, hp.pos⟩) = 0 := by
        by_contra hnz
        have hEq := hcur_nz (c₀, x₀) (β ⟨0, hp.pos⟩) hnz
        apply hne
        exact (σ.symm_apply_eq.mpr hEq).symm
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact inIp_of_twistedCyclicOp p hten_unip A e hconj

/-- Exterior-power operator `extMap b h` represented in the standard basis
`((Pi.basisFun K (Fin d)).exteriorPower b)` as an endomorphism of
`Set.powersetCard (Fin d) b → K`. -/
noncomputable def extMapBasisOp {d : ℕ} (b : ℕ) (h : Module.End K (Fin d → K)) :
    Module.End K (Set.powersetCard (Fin d) b → K) :=
  let B := (Pi.basisFun K (Fin d)).exteriorPower b
  B.equivFun.toLinearMap.comp ((extMap b h).comp B.equivFun.symm.toLinearMap)

theorem blockCount_extMapBasisOp {d : ℕ} (b : ℕ) (h : Module.End K (Fin d → K)) (c : ℕ) :
    blockCount (extMapBasisOp b h) c = blockCount (extMap b h) c := by
  let B := (Pi.basisFun K (Fin d)).exteriorPower b
  exact (blockCount_conj' (extMap b h) (extMapBasisOp b h) B.equivFun (fun x ↦ by
    dsimp only [extMapBasisOp, B]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]) c).symm

/-- Helper: wedging two exterior basis vectors whose index sets satisfy `A < B` yields the
exterior basis vector indexed by `A ∪ B`. -/
private lemma basis_exteriorPower_wedge_union {n : ℕ} (A B : Finset (Fin n))
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    let b := Pi.basisFun K (Fin n)
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
      lt_irrefl x (hAB x hxA x hxB)
    exteriorPower.wedge K (Fin n → K) A.card B.card
        (b.exteriorPower A.card ⟨A, rfl⟩) (b.exteriorPower B.card ⟨B, rfl⟩) =
      b.exteriorPower (A.card + B.card) ⟨A ∪ B, Finset.card_union_of_disjoint hdisj⟩ := by
  intro b hdisj
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.wedge_ιMulti]
  have happ : Fin.append (b ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨A, rfl⟩)
      (b ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨B, rfl⟩) =
      b ∘ Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) := by
    funext k
    refine Fin.addCases ?_ ?_ k <;> intro j <;>
      simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [happ]
  congr 1; congr 1
  have hmem : ∀ k : Fin (A.card + B.card),
      Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) k ∈ A ∪ B := fun k ↦ by
    refine Fin.addCases ?_ ?_ k
    · intro j; rw [Fin.append_left]
      exact Finset.mem_union_left B (Finset.orderEmbOfFin_mem A rfl j)
    · intro j; rw [Fin.append_right]
      exact Finset.mem_union_right A (Finset.orderEmbOfFin_mem B rfl j)
  have hmono : StrictMono (Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)) := by
    intro i j
    refine Fin.addCases (motive := fun i ↦ i < j →
        Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) i <
        Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) j) ?_ ?_ i
    · intro i₁
      refine Fin.addCases (motive := fun j ↦ Fin.castAdd B.card i₁ < j →
          Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) (Fin.castAdd B.card i₁) <
          Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) j) ?_ ?_ j
      · intro j₁ hj
        rw [Fin.append_left, Fin.append_left]
        exact (A.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hj))
      · intro j₂ _
        rw [Fin.append_left, Fin.append_right]
        exact hAB _ (Finset.orderEmbOfFin_mem A rfl i₁) _ (Finset.orderEmbOfFin_mem B rfl j₂)
    · intro i₂
      refine Fin.addCases (motive := fun j ↦ Fin.natAdd A.card i₂ < j →
          Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) (Fin.natAdd A.card i₂) <
          Fin.append (A.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) j) ?_ ?_ j
      · intro j₁ hj
        exfalso; have := Fin.lt_def.mp hj; dsimp at this; omega
      · intro j₂ hj
        rw [Fin.append_right, Fin.append_right]
        have : i₂ < j₂ := Fin.lt_def.mpr (by have := Fin.lt_def.mp hj; dsimp at this; omega)
        exact (B.orderEmbOfFin rfl).strictMono this
  have heq := Finset.orderEmbOfFin_unique (Finset.card_union_of_disjoint hdisj) hmem hmono
  funext k
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact congrFun heq k

/-- Helper: casting degree in `exteriorPower` maps `b.exteriorPower n₁ ⟨S, h₁⟩` to
`b.exteriorPower n₂ ⟨S, h₂⟩`. -/
private lemma cast_basis_exteriorPower {n n₁ n₂ : ℕ} (h : n₁ = n₂) (S : Finset (Fin n))
    (h₁ : S.card = n₁) :
    let b := Pi.basisFun K (Fin n)
    LinearEquiv.ofEq (⋀[K]^n₁ (Fin n → K)) (⋀[K]^n₂ (Fin n → K))
      (congrArg (fun k ↦ ⋀[K]^k (Fin n → K)) h) (b.exteriorPower n₁ ⟨S, h₁⟩) =
      b.exteriorPower n₂ ⟨S, h₁.trans h⟩ := by
  subst h; rfl

/-- Helper: `extMap` commutes with `LinearEquiv.ofEq` on degrees. -/
private lemma cast_extMap {M : Type*} [AddCommGroup M] [Module K M] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (u : Module.End K M) (x : ⋀[K]^n₁ M) :
    LinearEquiv.ofEq (⋀[K]^n₁ M) (⋀[K]^n₂ M) (congrArg (fun k ↦ ⋀[K]^k M) h)
      (extMap n₁ u x) =
    extMap n₂ u (LinearEquiv.ofEq (⋀[K]^n₁ M) (⋀[K]^n₂ M)
      (congrArg (fun k ↦ ⋀[K]^k M) h) x) := by
  subst h; rfl

/-- Linear equivalence on `⋀[K]^a` induced by `e : M ≃ₗ[K] N`. -/
private noncomputable def extMapEquivLin {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (a : ℕ) (e : M ≃ₗ[K] N) :
    (⋀[K]^a M) ≃ₗ[K] (⋀[K]^a N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map a e.toLinearMap)
    (exteriorPower.map a e.symm.toLinearMap)
    (by
      rw [← exteriorPower.map_comp]
      have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [h, exteriorPower.map_id])
    (by
      rw [← exteriorPower.map_comp]
      have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [h, exteriorPower.map_id])

/-- Any endomorphism of a `0`-dimensional space has `blockCount f c = 0` for all `c`. -/
private lemma blockCount_of_finrank_zero {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (hdim : finrank K M = 0) (f : Module.End K M) (c : ℕ) :
    blockCount f c = 0 := by
  have : Subsingleton M := Module.finrank_zero_iff.mp hdim
  have hf : f = 1 := Subsingleton.elim f 1
  rw [hf, blockCount_one, hdim]; simp

section PDIndex

variable {p d : ℕ}

private def pdRow (z : Fin (p * d)) : Fin p :=
  ⟨z.1 / d, Nat.div_lt_of_lt_mul (mul_comm p d ▸ z.2)⟩

private def pdCol (hd : 0 < d) (z : Fin (p * d)) : Fin d :=
  ⟨z.1 % d, Nat.mod_lt _ hd⟩

private def pdMkIdx (j : Fin p) (x : Fin d) : Fin (p * d) :=
  ⟨j.1 * d + x.1, by
    have h1 : (j.1 + 1) * d ≤ p * d := Nat.mul_le_mul_right d j.2
    rw [Nat.add_mul, one_mul] at h1
    omega⟩

private lemma pdRow_mkIdx (hd : 0 < d) (j : Fin p) (x : Fin d) :
    pdRow (pdMkIdx j x) = j := Fin.ext (by
  change (j.1 * d + x.1) / d = j.1
  rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt x.2, add_zero])

private lemma pdCol_mkIdx (hd : 0 < d) (j : Fin p) (x : Fin d) :
    pdCol hd (pdMkIdx j x) = x := Fin.ext (by
  change (j.1 * d + x.1) % d = x.1
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2])

private lemma pdMkIdx_row_col (hd : 0 < d) (z : Fin (p * d)) :
    pdMkIdx (pdRow z) (pdCol hd z) = z := Fin.ext (by
  change (z.1 / d) * d + z.1 % d = z.1
  rw [mul_comm]; exact Nat.div_add_mod z.1 d)

private def pdEmbed0 (hp : 0 < p) (x : Fin d) : Fin (p * d) :=
  pdMkIdx ⟨0, hp⟩ x

private def pdShiftZ (hp : 0 < p) (hd : 0 < d) (z : Fin (p * d)) : Fin (p * d) :=
  pdMkIdx (cycPerm p hp (pdRow z)) (pdCol hd z)

private lemma pdShiftZ_bijective (hp : 0 < p) (hd : 0 < d) :
    Function.Bijective (pdShiftZ (p := p) (d := d) hp hd) := by
  refine ⟨fun z₁ z₂ hEq ↦ ?_, fun w ↦ ⟨pdMkIdx ((cycPerm p hp).symm (pdRow w)) (pdCol hd w), ?_⟩⟩
  · have hr := (cycPerm p hp).injective (by
      simpa [pdShiftZ, pdRow_mkIdx hd] using congrArg pdRow hEq)
    have hc : pdCol hd z₁ = pdCol hd z₂ := by
      simpa [pdShiftZ, pdCol_mkIdx hd] using congrArg (pdCol hd) hEq
    rw [← pdMkIdx_row_col hd z₁, ← pdMkIdx_row_col hd z₂, hr, hc]
  · simp [pdShiftZ, pdRow_mkIdx hd, pdCol_mkIdx hd, pdMkIdx_row_col hd]

private lemma pdShiftZ_lo (hp : 0 < p) (hd : 0 < d) (z : Fin (p * d)) (hlo : z.1 < (p - 1) * d) :
    pdShiftZ hp hd z = ⟨z.1 + d, by
      have : (p - 1) * d + d = p * d := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hp]
      omega⟩ := by
  have hrow_lt : (pdRow z).1 < p - 1 :=
    Nat.div_lt_of_lt_mul (mul_comm (p - 1) d ▸ hlo)
  apply Fin.ext
  change ((pdRow z).1 + 1) % p * d + (pdCol hd z).1 = z.1 + d
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_mul, one_mul]
  have hrc : (pdRow z).1 * d + (pdCol hd z).1 = z.1 := congrArg Fin.val (pdMkIdx_row_col hd z)
  omega

private def pdSlice (hd : 0 < d) (s : Finset (Fin (p * d))) (j : Fin p) : Finset (Fin d) :=
  (s.filter fun z ↦ pdRow z = j).image (pdCol hd)

private lemma pdSlice_card (hd : 0 < d) (s : Finset (Fin (p * d))) (j : Fin p) :
    (pdSlice hd s j).card = (s.filter fun z ↦ pdRow z = j).card := by
  refine Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ hc ↦ ?_
  have hr₁ : pdRow z₁ = j := (Finset.mem_filter.mp hz₁).2
  have hr₂ : pdRow z₂ = j := (Finset.mem_filter.mp hz₂).2
  rw [← pdMkIdx_row_col hd z₁, ← pdMkIdx_row_col hd z₂, hr₁, hr₂, hc]

private lemma pdSlice_card_sum (hd : 0 < d) (s : Finset (Fin (p * d))) :
    ∑ j : Fin p, (pdSlice hd s j).card = s.card := by
  calc ∑ j : Fin p, (pdSlice hd s j).card
      = ∑ j : Fin p, (s.filter fun z ↦ pdRow z = j).card :=
        Finset.sum_congr rfl fun j _ ↦ pdSlice_card hd s j
    _ = s.card := (Finset.card_eq_sum_card_fiberwise fun z _ ↦ Finset.mem_univ (pdRow z)).symm

private lemma pdRow_eq_last_iff (hp : 0 < p) (hd : 0 < d) (z : Fin (p * d)) :
    pdRow z = ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ↔ ¬ (z.1 < (p - 1) * d) := by
  constructor
  · intro hr hlt
    have hlt' : (pdRow z).1 < p - 1 := Nat.div_lt_of_lt_mul (mul_comm (p - 1) d ▸ hlt)
    rw [hr] at hlt'; exact lt_irrefl _ hlt'
  · intro hnot
    apply Fin.ext; change z.1 / d = p - 1
    have hge : p - 1 ≤ z.1 / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have hlt : z.1 / d < p := (pdRow z).2
    omega

private def pdEquiv (K : Type*) [Field K] (p d : ℕ) (hd : 0 < d) :
    (Fin p → Fin d → K) ≃ₗ[K] (Fin (p * d) → K) where
  toFun v z := v (pdRow z) (pdCol hd z)
  invFun w j x := w (pdMkIdx j x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun j ↦ funext fun x ↦ by simp [pdRow_mkIdx hd, pdCol_mkIdx hd]
  right_inv w := funext fun z ↦ by simp [pdMkIdx_row_col hd]

private def pdOp (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) : Module.End K (Fin (p * d) → K) :=
  (pdEquiv K p d hd).toLinearMap.comp
    ((cyclicIndOp K p h).comp (pdEquiv K p d hd).symm.toLinearMap)

private def pdIota0 (K : Type*) [Field K] (p d : ℕ) (hd : 0 < d) :
    (Fin d → K) →ₗ[K] (Fin (p * d) → K) where
  toFun v z := if (pdRow z).1 = 0 then v (pdCol hd z) else 0
  map_add' v w := funext fun z ↦ by
    by_cases h0 : (pdRow z).1 = 0 <;> simp [h0]
  map_smul' c v := funext fun z ↦ by
    by_cases h0 : (pdRow z).1 = 0 <;> simp [h0]

private lemma pdIota0_single {K : Type*} [Field K] (p d : ℕ) (hp : 0 < p) (hd : 0 < d)
    (x : Fin d) :
    pdIota0 K p d hd (Pi.basisFun K (Fin d) x) =
      Pi.basisFun K (Fin (p * d)) (pdEmbed0 hp x) := by
  funext z
  simp only [Pi.basisFun_apply]
  change (if (pdRow z).1 = 0 then Pi.single (M := fun _ ↦ K) x (1 : K) (pdCol hd z) else 0) =
    Pi.single (M := fun _ ↦ K) (pdMkIdx ⟨0, hp⟩ x) (1 : K) z
  by_cases h0 : (pdRow z).1 = 0
  · simp only [h0, ↓reduceIte, Pi.single_apply]
    have hiff : pdCol hd z = x ↔ z = pdMkIdx ⟨0, hp⟩ x := by
      constructor
      · intro hx; rw [← pdMkIdx_row_col hd z, hx]; congr 1; exact Fin.ext h0
      · rintro rfl; exact pdCol_mkIdx hd _ _
    simp [hiff]
  · simp only [h0, ↓reduceIte]
    have hne : z ≠ pdMkIdx ⟨0, hp⟩ x := fun hEq ↦ by apply h0; rw [hEq, pdRow_mkIdx hd]
    rw [Pi.single_eq_of_ne hne]

private lemma pdOp_basis_lo {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) (z : Fin (p * d)) (hlo : z.1 < (p - 1) * d) :
    pdOp K p hd h (Pi.basisFun K (Fin (p * d)) z) =
      Pi.basisFun K (Fin (p * d)) (pdShiftZ (Fact.out : p.Prime).pos hd z) := by
  have hp : p.Prime := Fact.out
  rw [pdShiftZ_lo hp.pos hd z hlo]
  funext w
  simp only [Pi.basisFun_apply, pdOp, pdEquiv, cyclicIndOp, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_symm_mk, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h0 : (pdRow w).1 = 0
  · simp only [h0, ↓reduceDIte]
    have hzero : (fun y : Fin d ↦ Pi.single (M := fun _ ↦ K) z (1 : K)
        (pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ y)) = 0 := by
      funext y
      refine Pi.single_eq_of_ne (M := fun _ ↦ K) (fun hEq ↦ ?_) (1 : K)
      have h1 : (p - 1) * d + y.1 = z.1 := congrArg Fin.val hEq
      omega
    rw [hzero, map_zero, Pi.zero_apply]
    have hne : w ≠ ⟨z.1 + d, by
        have : (p - 1) * d + d = p * d := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le]
        omega⟩ := fun hEq ↦ by
      have hw0 : w.1 / d = 0 := h0
      have hw1 : w.1 = z.1 + d := congrArg Fin.val hEq
      have : 1 ≤ w.1 / d := by rw [hw1]; exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
      omega
    rw [Pi.single_eq_of_ne (M := fun _ ↦ K) hne]
  · simp only [h0, ↓reduceDIte, Pi.single_apply]
    have hiff : pdMkIdx ⟨(pdRow w).1 - 1, by omega⟩ (pdCol hd w) = z ↔
        w = ⟨z.1 + d, by
          have : (p - 1) * d + d = p * d := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le]
          omega⟩ := by
      constructor
      · intro hEq
        have hval : ((pdRow w).1 - 1) * d + (pdCol hd w).1 = z.1 := congrArg Fin.val hEq
        have hrw : (pdRow w).1 * d + (pdCol hd w).1 = w.1 :=
          congrArg Fin.val (pdMkIdx_row_col hd w)
        have hsub : ((pdRow w).1 - 1) * d + d = (pdRow w).1 * d := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        exact Fin.ext (by dsimp; omega)
      · intro hEq
        have hval : w.1 = z.1 + d := congrArg Fin.val hEq
        have hdiv : (pdRow w).1 = (pdRow z).1 + 1 := by
          change w.1 / d = z.1 / d + 1; rw [hval, Nat.add_div_right _ hd]
        have hmod : (pdCol hd w).1 = (pdCol hd z).1 := by
          change w.1 % d = z.1 % d; rw [hval, Nat.add_mod_right]
        apply Fin.ext
        change ((pdRow w).1 - 1) * d + (pdCol hd w).1 = z.1
        rw [hdiv, Nat.add_sub_cancel, hmod]
        exact congrArg Fin.val (pdMkIdx_row_col hd z)
    simp [hiff]

private lemma pdOp_basis_hi {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (h : Module.End K (Fin d → K)) (x : Fin d) :
    pdOp K p hd h (Pi.basisFun K (Fin (p * d))
        (pdMkIdx ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩ x)) =
      pdIota0 K p d hd (h (Pi.basisFun K (Fin d) x)) := by
  have hp : p.Prime := Fact.out
  funext w
  simp only [Pi.basisFun_apply, pdOp, pdEquiv, cyclicIndOp, pdIota0, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_symm_mk, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h0 : (pdRow w).1 = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    refine congrFun (congrArg h ?_) (pdCol hd w)
    funext y
    simp only [Pi.single_apply]
    have hiff : pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ y =
        pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ x ↔ y = x := by
      constructor
      · intro hEq; have := congrArg (pdCol hd) hEq; rwa [pdCol_mkIdx, pdCol_mkIdx] at this
      · rintro rfl; rfl
    simp [hiff]
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    refine Pi.single_eq_of_ne (M := fun _ ↦ K) (fun hEq ↦ ?_) (1 : K)
    have hr := congrArg pdRow hEq
    rw [pdRow_mkIdx hd, pdRow_mkIdx hd] at hr
    have := congrArg Fin.val hr; dsimp at this
    have := (pdRow w).2; omega

/-- Helper: shifted union of `r` in slice `0` and `sLo` shifted up one slice has cardinality `a`. -/
private lemma pdJoin_card (hp : 0 < p) (hd : 0 < d) {a : ℕ}
    (s : Set.powersetCard (Fin (p * d)) a)
    (r : Set.powersetCard (Fin d) (pdSlice hd s.1 ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩).card) :
    (r.1.image (pdEmbed0 hp) ∪
      (s.1.filter fun z ↦ z.1 < (p - 1) * d).image (pdShiftZ hp hd)).card = a := by
  have hdisj : Disjoint (r.1.image (pdEmbed0 hp))
      ((s.1.filter fun z ↦ z.1 < (p - 1) * d).image (pdShiftZ hp hd)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨z, hz, hEq⟩
    have hlo : z.1 < (p - 1) * d := (Finset.mem_filter.mp hz).2
    rw [pdShiftZ_lo hp hd z hlo] at hEq
    have := congrArg Fin.val hEq
    change z.1 + d = 0 * d + x.1 at this
    omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun x₁ x₂ hEq ↦ by
      have := congrArg (pdCol hd) hEq; rwa [pdEmbed0, pdEmbed0, pdCol_mkIdx, pdCol_mkIdx] at this),
    Finset.card_image_of_injective _ (pdShiftZ_bijective hp hd).1, r.2]
  have hhi_eq : (pdSlice hd s.1 ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩).card =
      (s.1.filter fun z ↦ ¬ (z.1 < (p - 1) * d)).card := by
    rw [pdSlice_card]
    congr 1; ext z; simp only [Finset.mem_filter, and_congr_right_iff]
    intro _; exact pdRow_eq_last_iff hp hd z
  rw [hhi_eq, add_comm, Finset.card_filter_add_card_filter_not, s.2]

/-- Exact basis-action formula for `extMap a (pdOp K p hd h)` on `bPD.exteriorPower a s`. -/
private lemma extMap_pdOp_basis_act {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] {d : ℕ}
    (hd : 0 < d) (h : Module.End K (Fin d → K)) (a : ℕ) (s : Set.powersetCard (Fin (p * d)) a) :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    let Ba := (Pi.basisFun K (Fin (p * d))).exteriorPower a
    let sLo := s.1.filter fun z ↦ z.1 < (p - 1) * d
    let sLast := pdSlice hd s.1 ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
    extMap a (pdOp K p hd h) (Ba s) =
      ((-1 : K) ^ (sLast.card * sLo.card)) •
        ∑ r : Set.powersetCard (Fin d) sLast.card,
          extMapBasisOp sLast.card h (Pi.single ⟨sLast, rfl⟩ 1) r •
            Ba ⟨r.1.image (pdEmbed0 hp) ∪ sLo.image (pdShiftZ hp hd), pdJoin_card hp hd s r⟩ := by
  have hp : p.Prime := Fact.out
  dsimp only
  let bPD := Pi.basisFun K (Fin (p * d))
  let bD := Pi.basisFun K (Fin d)
  let sLo := s.1.filter fun z ↦ z.1 < (p - 1) * d
  let sHi := s.1.filter fun z ↦ ¬ (z.1 < (p - 1) * d)
  let sLast := pdSlice hd s.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
  have hsHi_eq : sHi = s.1.filter fun z ↦ pdRow z = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := by
    ext z; simp only [sHi, Finset.mem_filter, and_congr_right_iff]
    intro _; exact (pdRow_eq_last_iff hp.pos hd z).symm
  have hsLast_card : sLast.card = sHi.card := by rw [pdSlice_card, hsHi_eq]
  have hsUnion : sLo ∪ sHi = s.1 := Finset.filter_union_filter_not_eq _ s.1
  have hLoHi : ∀ x ∈ sLo, ∀ y ∈ sHi, x < y := fun x hx y hy ↦ by
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    exact Fin.lt_def.mpr (by omega)
  have hcard_sum : sLo.card + sHi.card = a := by
    rw [Finset.card_filter_add_card_filter_not, s.2]
  have hsplit : bPD.exteriorPower a s =
      LinearEquiv.ofEq (⋀[K]^(sLo.card + sHi.card) (Fin (p * d) → K))
        (⋀[K]^a (Fin (p * d) → K)) (congrArg (fun k ↦ ⋀[K]^k _) hcard_sum)
        (exteriorPower.wedge K (Fin (p * d) → K) sLo.card sHi.card
          (bPD.exteriorPower sLo.card ⟨sLo, rfl⟩)
          (bPD.exteriorPower sHi.card ⟨sHi, rfl⟩)) := by
    rw [basis_exteriorPower_wedge_union sLo sHi hLoHi, cast_basis_exteriorPower hcard_sum]
    congr 1; exact Subtype.ext hsUnion.symm
  have hact_lo : extMap sLo.card (pdOp K p hd h) (bPD.exteriorPower sLo.card ⟨sLo, rfl⟩) =
      bPD.exteriorPower sLo.card ⟨sLo.image (pdShiftZ hp.pos hd),
        Finset.card_image_of_injective sLo (pdShiftZ_bijective hp.pos hd).1⟩ := by
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_family, extMap, exteriorPower.map_apply_ιMulti]
    have hcomp : pdOp K p hd h ∘ (bPD ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨sLo, rfl⟩) =
        bPD ∘ (pdShiftZ hp.pos hd ∘ sLo.orderEmbOfFin rfl) := by
      funext i
      simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      have hlo : (sLo.orderEmbOfFin rfl i).1 < (p - 1) * d :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sLo rfl i)).2
      exact pdOp_basis_lo p hd h _ hlo
    rw [hcomp]
    have hmono : StrictMono (pdShiftZ hp.pos hd ∘ sLo.orderEmbOfFin rfl) := fun i j hij ↦ by
      have hlt := (sLo.orderEmbOfFin rfl).strictMono hij
      have hlo_i : (sLo.orderEmbOfFin rfl i).1 < (p - 1) * d :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sLo rfl i)).2
      have hlo_j : (sLo.orderEmbOfFin rfl j).1 < (p - 1) * d :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sLo rfl j)).2
      change pdShiftZ hp.pos hd (sLo.orderEmbOfFin rfl i) <
        pdShiftZ hp.pos hd (sLo.orderEmbOfFin rfl j)
      rw [pdShiftZ_lo hp.pos hd _ hlo_i, pdShiftZ_lo hp.pos hd _ hlo_j]
      exact Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hlt; omega)
    have hmem : ∀ i, (pdShiftZ hp.pos hd ∘ sLo.orderEmbOfFin rfl) i ∈
        sLo.image (pdShiftZ hp.pos hd) := fun i ↦
      Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem sLo rfl i)
    have heq := Finset.orderEmbOfFin_unique
      (Finset.card_image_of_injective sLo (pdShiftZ_bijective hp.pos hd).1) hmem hmono
    congr 1; funext i
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact congrArg bPD (congrFun heq i)
  have hcard_emb : ∀ r : Set.powersetCard (Fin d) sLast.card,
      (r.1.image (pdEmbed0 hp.pos)).card = sLast.card := fun r ↦ by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ hEq ↦ by
      have := congrArg (pdCol hd) hEq
      rwa [pdEmbed0, pdEmbed0, pdCol_mkIdx, pdCol_mkIdx] at this), r.2]
  have hact_hi : extMap sHi.card (pdOp K p hd h) (bPD.exteriorPower sHi.card ⟨sHi, rfl⟩) =
      LinearEquiv.ofEq (⋀[K]^sLast.card (Fin (p * d) → K))
        (⋀[K]^sHi.card (Fin (p * d) → K)) (congrArg (fun k ↦ ⋀[K]^k _) hsLast_card)
        (∑ r : Set.powersetCard (Fin d) sLast.card,
          extMapBasisOp sLast.card h (Pi.single ⟨sLast, rfl⟩ 1) r •
            bPD.exteriorPower sLast.card ⟨r.1.image (pdEmbed0 hp.pos), hcard_emb r⟩) := by
    have hι₀_basis : ∀ r : Set.powersetCard (Fin d) sLast.card,
        exteriorPower.map sLast.card (pdIota0 K p d hd) (bD.exteriorPower sLast.card r) =
        bPD.exteriorPower sLast.card ⟨r.1.image (pdEmbed0 hp.pos), hcard_emb r⟩ := fun r ↦ by
      rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
      have hcomp : pdIota0 K p d hd ∘ (bD ∘ Set.powersetCard.ofFinEmbEquiv.symm r) =
          bPD ∘ (pdEmbed0 hp.pos ∘ r.1.orderEmbOfFin r.2) := by
        funext i
        simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
        exact pdIota0_single p d hp.pos hd _
      rw [hcomp]
      have hmono : StrictMono (pdEmbed0 hp.pos ∘ r.1.orderEmbOfFin r.2) := fun i j hij ↦ by
        have hlt := (r.1.orderEmbOfFin r.2).strictMono hij
        exact Fin.lt_def.mpr (by dsimp [pdEmbed0, pdMkIdx]; have := Fin.lt_def.mp hlt; omega)
      have hmem : ∀ i, (pdEmbed0 hp.pos ∘ r.1.orderEmbOfFin r.2) i ∈
          r.1.image (pdEmbed0 hp.pos) := fun i ↦
        Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem r.1 r.2 i)
      have heq := Finset.orderEmbOfFin_unique (hcard_emb r) hmem hmono
      congr 1; funext i
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact congrArg bPD (congrFun heq i)
    have hexp_h : extMap sLast.card h (bD.exteriorPower sLast.card ⟨sLast, rfl⟩) =
        ∑ r : Set.powersetCard (Fin d) sLast.card,
          extMapBasisOp sLast.card h (Pi.single ⟨sLast, rfl⟩ 1) r •
            bD.exteriorPower sLast.card r := by
      let B := bD.exteriorPower sLast.card
      have h1 := (B.sum_repr (extMap sLast.card h (B ⟨sLast, rfl⟩))).symm
      rw [h1]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      have hsymm : B.equivFun.symm (Pi.single ⟨sLast, rfl⟩ (1 : K)) = B ⟨sLast, rfl⟩ := by
        apply B.equivFun.injective
        rw [LinearEquiv.apply_symm_apply]
        funext t; simp [Pi.single_apply, eq_comm]
      change (B.equivFun (extMap sLast.card h (B ⟨sLast, rfl⟩))) r =
        (B.equivFun (extMap sLast.card h (B.equivFun.symm (Pi.single ⟨sLast, rfl⟩ 1)))) r
      rw [hsymm]
    have hsum_map : exteriorPower.map sLast.card (pdIota0 K p d hd)
        (extMap sLast.card h (bD.exteriorPower sLast.card ⟨sLast, rfl⟩)) =
        ∑ r : Set.powersetCard (Fin d) sLast.card,
          extMapBasisOp sLast.card h (Pi.single ⟨sLast, rfl⟩ 1) r •
            bPD.exteriorPower sLast.card ⟨r.1.image (pdEmbed0 hp.pos), hcard_emb r⟩ := by
      rw [hexp_h, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hι₀_basis r]
    rw [← hsum_map]
    have hcast_hi : bPD.exteriorPower sHi.card ⟨sHi, rfl⟩ =
        LinearEquiv.ofEq (⋀[K]^sLast.card (Fin (p * d) → K))
          (⋀[K]^sHi.card (Fin (p * d) → K)) (congrArg (fun k ↦ ⋀[K]^k _) hsLast_card)
          (bPD.exteriorPower sLast.card ⟨sHi, hsLast_card.symm⟩) :=
      (cast_basis_exteriorPower hsLast_card sHi hsLast_card.symm).symm
    rw [hcast_hi, ← cast_extMap hsLast_card]
    congr 1
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_family, extMap, extMap, exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
    congr 1
    have hmk_last_eq : sHi.orderEmbOfFin hsLast_card.symm =
        (fun x : Fin d ↦ pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ x) ∘
          sLast.orderEmbOfFin rfl := by
      symm
      refine Finset.orderEmbOfFin_unique hsLast_card.symm (fun i ↦ ?_) (fun i j hij ↦ ?_)
      · have hx := Finset.orderEmbOfFin_mem sLast rfl i
        rcases Finset.mem_image.mp hx with ⟨z, hz, hcol⟩
        have hz_hi : z ∈ sHi := by rwa [hsHi_eq]
        have hr : pdRow z = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := (Finset.mem_filter.mp hz).2
        have hmk : pdMkIdx ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
            (sLast.orderEmbOfFin rfl i) = z := by
          rw [← hcol, ← hr, pdMkIdx_row_col hd z]
        simpa [Function.comp_apply, hmk] using hz_hi
      · have hlt := (sLast.orderEmbOfFin rfl).strictMono hij
        exact Fin.lt_def.mpr (by dsimp [pdMkIdx]; have := Fin.lt_def.mp hlt; omega)
    funext i
    simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    rw [congrFun hmk_last_eq i, Function.comp_apply, pdOp_basis_hi]
  have hcast_trans : ∀ {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃)
      (x : ⋀[K]^n₁ (Fin (p * d) → K)),
      LinearEquiv.ofEq (⋀[K]^n₂ (Fin (p * d) → K)) (⋀[K]^n₃ (Fin (p * d) → K))
          (congrArg (fun k ↦ ⋀[K]^k _) h₂)
        (LinearEquiv.ofEq (⋀[K]^n₁ (Fin (p * d) → K)) (⋀[K]^n₂ (Fin (p * d) → K))
          (congrArg (fun k ↦ ⋀[K]^k _) h₁) x) =
      LinearEquiv.ofEq (⋀[K]^n₁ (Fin (p * d) → K)) (⋀[K]^n₃ (Fin (p * d) → K))
        (congrArg (fun k ↦ ⋀[K]^k _) (h₁.trans h₂)) x := by
    rintro n₁ n₂ n₃ rfl rfl x; rfl
  have hwedge_castL : ∀ {n₁ n₂ m : ℕ} (h : n₁ = n₂) (x : ⋀[K]^n₁ (Fin (p * d) → K))
      (y : ⋀[K]^m (Fin (p * d) → K)),
      exteriorPower.wedge K (Fin (p * d) → K) n₂ m
        (LinearEquiv.ofEq (⋀[K]^n₁ _) (⋀[K]^n₂ _) (congrArg (fun k ↦ ⋀[K]^k _) h) x) y =
      LinearEquiv.ofEq (⋀[K]^(n₁ + m) _) (⋀[K]^(n₂ + m) _)
        (congrArg (fun k ↦ ⋀[K]^k _) (congrArg (· + m) h))
        (exteriorPower.wedge K (Fin (p * d) → K) n₁ m x y) := by
    rintro n₁ n₂ m rfl x y; rfl
  have hcast_pair : ∀ (A B : Finset (Fin (p * d))) (m₁ m₂ : ℕ) (hA : A.card = m₁)
      (hB : B.card = m₂) (hAB : ∀ x ∈ A, ∀ y ∈ B, x < y) (hsum : m₁ + m₂ = a),
      LinearEquiv.ofEq (⋀[K]^(m₁ + m₂) (Fin (p * d) → K)) (⋀[K]^a (Fin (p * d) → K))
        (congrArg (fun k ↦ ⋀[K]^k _) hsum)
        (exteriorPower.wedge K (Fin (p * d) → K) m₁ m₂
          (bPD.exteriorPower m₁ ⟨A, hA⟩) (bPD.exteriorPower m₂ ⟨B, hB⟩)) =
      bPD.exteriorPower a ⟨A ∪ B, by
        change (A ∪ B).card = a
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxA hxB ↦
          lt_irrefl x (hAB x hxA x hxB)), hA, hB, hsum]⟩ := by
    intro A B m₁ m₂ hA hB hAB hsum
    subst hA; subst hB
    rw [basis_exteriorPower_wedge_union A B hAB, cast_basis_exteriorPower hsum]
  rw [hsplit, ← cast_extMap hcard_sum, extMap_wedge, hact_lo, hact_hi]
  have hcomm := wedge_comm_eq (K := K) (M := Fin (p * d) → K) sHi.card sLo.card
    (LinearEquiv.ofEq (⋀[K]^sLast.card (Fin (p * d) → K))
      (⋀[K]^sHi.card (Fin (p * d) → K)) (congrArg (fun k ↦ ⋀[K]^k _) hsLast_card)
      (∑ r : Set.powersetCard (Fin d) sLast.card,
        extMapBasisOp sLast.card h (Pi.single ⟨sLast, rfl⟩ 1) r •
          bPD.exteriorPower sLast.card ⟨r.1.image (pdEmbed0 hp.pos), hcard_emb r⟩))
    (bPD.exteriorPower sLo.card ⟨sLo.image (pdShiftZ hp.pos hd),
      Finset.card_image_of_injective sLo (pdShiftZ_bijective hp.pos hd).1⟩)
  rw [hcomm, map_smul, hcast_trans (add_comm sHi.card sLo.card) hcard_sum,
    hwedge_castL hsLast_card,
    hcast_trans (congrArg (· + sLo.card) hsLast_card)
      ((add_comm sHi.card sLo.card).trans hcard_sum)]
  have hpow_eq : (-1 : K) ^ (sHi.card * sLo.card) = (-1 : K) ^ (sLast.card * sLo.card) := by
    rw [hsLast_card]
  rw [hpow_eq]
  congr 1
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.smul_apply, map_smul]
  congr 1
  have hord : ∀ x ∈ r.1.image (pdEmbed0 hp.pos), ∀ y ∈ sLo.image (pdShiftZ hp.pos hd), x < y := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨x₀, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have hlo : z.1 < (p - 1) * d := (Finset.mem_filter.mp hz).2
    rw [pdShiftZ_lo hp.pos hd z hlo]
    exact Fin.lt_def.mpr (by dsimp [pdEmbed0, pdMkIdx]; omega)
  exact hcast_pair (r.1.image (pdEmbed0 hp.pos)) (sLo.image (pdShiftZ hp.pos hd))
    sLast.card sLo.card (hcard_emb r)
    (Finset.card_image_of_injective sLo (pdShiftZ_bijective hp.pos hd).1) hord (by omega)

/-- Slice preservation of the joined set `r.image embed0 ∪ sLo.image shiftZ`. -/
private lemma pdSlice_join_eq (hp : 0 < p) (hd : 0 < d) {a : ℕ}
    (s : Set.powersetCard (Fin (p * d)) a)
    (r : Set.powersetCard (Fin d) (pdSlice hd s.1 ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩).card)
    (j : Fin p) :
    pdSlice hd (r.1.image (pdEmbed0 hp) ∪
        (s.1.filter fun z ↦ z.1 < (p - 1) * d).image (pdShiftZ hp hd)) j =
      if j.1 = 0 then r.1 else pdSlice hd s.1 ((cycPerm p hp).symm j) := by
  let σ := cycPerm p hp
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte]
    have hj_eq : j = ⟨0, hp⟩ := Fin.ext hj0
    ext x
    simp only [pdSlice, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨hw, hrw⟩, rfl⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_image.mp hw1 with ⟨x₀, hx₀, rfl⟩
        rwa [pdEmbed0, pdCol_mkIdx]
      · rcases Finset.mem_image.mp hw2 with ⟨z, hz, rfl⟩
        have hlo : z.1 < (p - 1) * d := (Finset.mem_filter.mp hz).2
        rw [pdShiftZ_lo hp hd z hlo] at hrw
        have h1 : 1 ≤ (pdRow (⟨z.1 + d, by
            have : (p - 1) * d + d = p * d := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp]
            omega⟩ : Fin (p * d))).1 := by
          change 1 ≤ (z.1 + d) / d
          exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
        rw [hrw] at h1; omega
    · intro hx
      refine ⟨pdEmbed0 hp x, ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx), ?_⟩,
        pdCol_mkIdx hd _ _⟩
      rw [hj_eq]; exact pdRow_mkIdx hd _ _
  · simp only [hj0, ↓reduceIte]
    have hprev : σ.symm j = ⟨j.1 - 1, by omega⟩ := by
      apply σ.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; change j.1 = (j.1 - 1 + 1) % p
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.2]
    ext x
    simp only [pdSlice, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨hw, hrw⟩, rfl⟩
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_image.mp hw1 with ⟨x₀, _, rfl⟩
        have h0 : (pdRow (pdEmbed0 hp x₀)).1 = 0 := congrArg Fin.val (pdRow_mkIdx hd ⟨0, hp⟩ x₀)
        rw [hrw] at h0; exact absurd h0 hj0
      · rcases Finset.mem_image.mp hw2 with ⟨z, hz, rfl⟩
        refine ⟨z, ⟨(Finset.mem_filter.mp hz).1, ?_⟩, (pdCol_mkIdx hd _ _).symm⟩
        apply σ.injective
        rw [Equiv.apply_symm_apply, ← hrw]; exact (pdRow_mkIdx hd _ _).symm
    · rintro ⟨z, ⟨hz, hrz⟩, rfl⟩
      have hlo : z.1 < (p - 1) * d := by
        have hlt : (pdRow z).1 < p - 1 := by rw [hrz, hprev]; dsimp; omega
        have h1 : (pdRow z).1 * d + (pdCol hd z).1 = z.1 :=
          congrArg Fin.val (pdMkIdx_row_col hd z)
        have h2 : ((pdRow z).1 + 1) * d ≤ (p - 1) * d := Nat.mul_le_mul_right d hlt
        rw [Nat.add_mul, one_mul] at h2; omega
      refine ⟨pdShiftZ hp hd z, ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hz, hlo⟩)), ?_⟩, pdCol_mkIdx hd _ _⟩
      rw [pdShiftZ, pdRow_mkIdx hd, hrz, Equiv.apply_symm_apply]

/-- Core graded-induction engine for `extMap a (cyclicIndOp K p h)` when `0 < d`. -/
private theorem extMap_cyclicIndOp_core {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {d : ℕ} (hd : 0 < d) {h : Module.End K (Fin d → K)} (hh : IsUnipotent h) (a : ℕ) :
    (¬ p ∣ a → InIp p (extMap a (cyclicIndOp K p h))) ∧
    (∀ b : ℕ, Odd p → a = p * b →
      SameModIp p (extMap a (cyclicIndOp K p h)) (tenOp K p (extMapBasisOp b h))) := by
  classical
  have hp : p.Prime := Fact.out
  let σ := cycPerm p hp.pos
  let uPD := pdOp K p hd h
  have huPD_conj : ∀ v, pdEquiv K p d hd (cyclicIndOp K p h v) = uPD (pdEquiv K p d hd v) :=
    fun v ↦ by simp [uPD, pdOp]
  have huPD_unip : IsUnipotent uPD := by
    obtain ⟨N, hN⟩ := isUnipotent_cyclicIndOp p hh
    refine ⟨N, ?_⟩
    have hpow : ∀ (k : ℕ) v, pdEquiv K p d hd (((cyclicIndOp K p h - 1) ^ k) v) =
        ((uPD - 1) ^ k) (pdEquiv K p d hd v) := by
      intro k; induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change pdEquiv K p d hd (cyclicIndOp K p h (((cyclicIndOp K p h - 1) ^ k) v) -
            ((cyclicIndOp K p h - 1) ^ k) v) = _
        rw [map_sub, huPD_conj, ih]; rfl
    refine LinearMap.ext fun w ↦ ?_
    have h0 := hpow N ((pdEquiv K p d hd).symm w)
    rw [hN, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply] at h0
    exact h0.symm
  let Ba := (Pi.basisFun K (Fin (p * d))).exteriorPower a
  let Ea : Module.End K (Set.powersetCard (Fin (p * d)) a → K) :=
    Ba.equivFun.toLinearMap.comp ((extMap a uPD).comp Ba.equivFun.symm.toLinearMap)
  let deg (s : Set.powersetCard (Fin (p * d)) a) (j : Fin p) : ℕ := (pdSlice hd s.1 j).card
  have hdeg_sum : ∀ s : Set.powersetCard (Fin (p * d)) a, ∑ j : Fin p, deg s j = a := fun s ↦ by
    simpa [deg, s.2] using pdSlice_card_sum hd s.1
  have hEa_single : ∀ s t : Set.powersetCard (Fin (p * d)) a,
      Ea (Pi.single s 1) t ≠ 0 → deg t = deg s ∘ σ.symm := by
    intro s t hnz
    have hsymm : Ba.equivFun.symm (Pi.single s (1 : K)) = Ba s := by
      apply Ba.equivFun.injective; rw [LinearEquiv.apply_symm_apply]
      funext u; simp [Pi.single_apply, eq_comm]
    change (Ba.equivFun (extMap a uPD (Ba.equivFun.symm (Pi.single s 1)))) t ≠ 0 at hnz
    rw [hsymm, extMap_pdOp_basis_act p hd h a s, map_smul, Pi.smul_apply, smul_eq_mul] at hnz
    have hsum_nz := right_ne_zero_of_mul hnz
    rw [map_sum, Finset.sum_apply] at hsum_nz
    obtain ⟨r, _, hr_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_nz
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hr_nz
    have hba_nz := right_ne_zero_of_mul hr_nz
    have ht_eq : t.1 = r.1.image (pdEmbed0 hp.pos) ∪
        (s.1.filter fun z : Fin (p * d) ↦ z.1 < (p - 1) * d).image (pdShiftZ hp.pos hd) := by
      by_contra hne
      let s' : Set.powersetCard (Fin (p * d)) a :=
        ⟨r.1.image (pdEmbed0 hp.pos) ∪
          (s.1.filter fun z : Fin (p * d) ↦ z.1 < (p - 1) * d).image (pdShiftZ hp.pos hd),
          pdJoin_card hp.pos hd s r⟩
      have hne' : s' ≠ t := fun hEq ↦ hne (congrArg Subtype.val hEq).symm
      have h0 : Ba.equivFun (Ba s') t = 0 := by simp [hne']
      exact hba_nz h0
    funext j
    change (pdSlice hd t.1 j).card = (pdSlice hd s.1 (σ.symm j)).card
    rw [ht_eq, pdSlice_join_eq hp.pos hd s r j]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte]
      have hj_eq : j = ⟨0, hp.pos⟩ := Fin.ext hj0
      have hprev : σ.symm j = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := by
        apply σ.injective; rw [Equiv.apply_symm_apply, hj_eq]
        apply Fin.ext; change 0 = (p - 1 + 1) % p
        rw [Nat.sub_add_cancel hp.one_le, Nat.mod_self]
      rw [hprev]; exact r.2
    · simp only [hj0, ↓reduceIte]; rfl
  -- Split into constant-degree and non-constant-degree summands.
  let isConst (s : Set.powersetCard (Fin (p * d)) a) : Prop :=
    ∀ j : Fin p, deg s j = deg s ⟨0, hp.pos⟩
  let SConst := {s : Set.powersetCard (Fin (p * d)) a // isConst s}
  let SNonConst := {s : Set.powersetCard (Fin (p * d)) a // ¬ isConst s}
  let uConst : Module.End K (SConst → K) :=
    { toFun := fun v t ↦ ∑ s : SConst, Ea (Pi.single s.1 1) t.1 * v s
      map_add' := fun v w ↦ funext fun t ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ funext fun t ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring }
  let uNonConst : Module.End K (SNonConst → K) :=
    { toFun := fun v t ↦ ∑ s : SNonConst, Ea (Pi.single s.1 1) t.1 * v s
      map_add' := fun v w ↦ funext fun t ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ funext fun t ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring }
  let eSplit : (Set.powersetCard (Fin (p * d)) a → K) ≃ₗ[K]
      ((SConst → K) × (SNonConst → K)) :=
    { toFun := fun v ↦ (fun s ↦ v s.1, fun s ↦ v s.1)
      invFun := fun w s ↦ if hc : isConst s then w.1 ⟨s, hc⟩ else w.2 ⟨s, hc⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun s ↦ by by_cases hc : isConst s <;> simp [hc]
      right_inv := fun ⟨w₁, w₂⟩ ↦ Prod.ext
        (funext fun ⟨s, hc⟩ ↦ by simp [hc])
        (funext fun ⟨s, hc⟩ ↦ by simp [hc]) }
  have hexp_Ea : ∀ (v : Set.powersetCard (Fin (p * d)) a → K) t,
      Ea v t = ∑ s : Set.powersetCard (Fin (p * d)) a, Ea (Pi.single s 1) t * v s := fun v t ↦ by
    have hv : v = ∑ s, v s • Pi.single s (1 : K) := by
      funext u; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hconst_iff : ∀ s t : Set.powersetCard (Fin (p * d)) a,
      deg t = deg s ∘ σ.symm → (isConst t ↔ isConst s) := fun s t hEq ↦ by
    constructor
    · intro ht j
      have h1 := ht (σ j); have h2 := ht (σ ⟨0, hp.pos⟩)
      rw [hEq, Function.comp_apply, Equiv.symm_apply_apply] at h1 h2
      exact h1.trans h2.symm
    · intro hs j
      rw [hEq, Function.comp_apply, Function.comp_apply, hs (σ.symm j), hs (σ.symm ⟨0, hp.pos⟩)]
  have hsplit_conj : ∀ v, eSplit (Ea v) = LinearMap.prodMap uConst uNonConst (eSplit v) := by
    intro v
    refine Prod.ext ?_ ?_
    · funext t
      change Ea v t.1 = ∑ s : SConst, Ea (Pi.single s.1 1) t.1 * v s.1
      rw [hexp_Ea]; symm
      rw [sum_subtype_eq_sum_filter isConst (fun s ↦ Ea (Pi.single s 1) t.1 * v s),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hc
      · rfl
      · by_cases hnz : Ea (Pi.single s 1) t.1 = 0
        · simp [hnz]
        · exfalso; exact hc ((hconst_iff s t.1 (hEa_single s t.1 hnz)).mp t.2)
    · funext t
      change Ea v t.1 = ∑ s : SNonConst, Ea (Pi.single s.1 1) t.1 * v s.1
      rw [hexp_Ea]; symm
      rw [sum_subtype_eq_sum_filter (fun s ↦ ¬ isConst s) (fun s ↦ Ea (Pi.single s 1) t.1 * v s),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hc
      · by_cases hnz : Ea (Pi.single s 1) t.1 = 0
        · simp [hnz]
        · exfalso; exact t.2 ((hconst_iff s t.1 (hEa_single s t.1 hnz)).mpr hc)
      · rfl
  have hEa_unip : IsUnipotent Ea := by
    obtain ⟨N, hN⟩ := isUnipotent_extMap (K := K) p huPD_unip a
    refine ⟨N, ?_⟩
    have hBa_conj : ∀ x, Ba.equivFun (extMap a uPD x) = Ea (Ba.equivFun x) := fun x ↦ by
      dsimp only [Ea]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
    have hpow : ∀ (k : ℕ) x, Ba.equivFun (((extMap a uPD - 1) ^ k) x) =
        ((Ea - 1) ^ k) (Ba.equivFun x) := by
      intro k; induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change Ba.equivFun (extMap a uPD (((extMap a uPD - 1) ^ k) x) -
            ((extMap a uPD - 1) ^ k) x) = _
        rw [map_sub, hBa_conj, ih]; rfl
    refine LinearMap.ext fun w ↦ ?_
    have h0 := hpow N (Ba.equivFun.symm w)
    rw [hN, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply] at h0
    exact h0.symm
  have huNC_unip : IsUnipotent uNonConst := by
    obtain ⟨N, hN⟩ := hEa_unip
    refine ⟨N, LinearMap.ext fun w ↦ ?_⟩
    have hpow : ∀ (k : ℕ) v,
        (eSplit (((Ea - 1) ^ k) v)).2 = ((uNonConst - 1) ^ k) (eSplit v).2 := by
      intro k; induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        have h1 := congrArg Prod.snd (hsplit_conj (((Ea - 1) ^ k) v))
        change (eSplit (Ea (((Ea - 1) ^ k) v) - ((Ea - 1) ^ k) v)).2 = _
        rw [map_sub, Prod.snd_sub, h1, LinearMap.prodMap_apply, ih]; rfl
    have h0 := hpow N (eSplit.symm (0, w))
    rw [hN, LinearMap.zero_apply, map_zero, eSplit.apply_symm_apply] at h0
    exact h0.symm
  have huNC_inIp : InIp p uNonConst := by
    let eShiftZ : Equiv.Perm (Fin (p * d)) :=
      Equiv.ofBijective (pdShiftZ hp.pos hd) (pdShiftZ_bijective hp.pos hd)
    let DegNC := {t : Fin p → Fin (a + 1) // ¬ ∀ j : Fin p, t j = t ⟨0, hp.pos⟩}
    let tag : SNonConst → DegNC := fun s ↦
      ⟨fun j ↦ ⟨deg s.1 j, by
        have hle : deg s.1 j ≤ ∑ i : Fin p, deg s.1 i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        rw [hdeg_sum] at hle; omega⟩,
       fun hEq ↦ s.2 fun j ↦ congrArg Fin.val (hEq j)⟩
    let ρ : Equiv.Perm DegNC :=
      { toFun := fun t ↦ ⟨t.1 ∘ σ.symm, fun hEq ↦ t.2 fun j ↦ by
          have h1 := hEq (σ j); have h2 := hEq (σ ⟨0, hp.pos⟩)
          simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1 h2
          exact h1.trans h2.symm⟩
        invFun := fun t ↦ ⟨t.1 ∘ σ, fun hEq ↦ t.2 fun j ↦ by
          have h1 := hEq (σ.symm j); have h2 := hEq (σ.symm ⟨0, hp.pos⟩)
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
          exact h1.trans h2.symm⟩
        left_inv := fun t ↦ Subtype.ext (funext fun j ↦ by simp)
        right_inv := fun t ↦ Subtype.ext (funext fun j ↦ by simp) }
    have hρ_pow_val : ∀ k (t : DegNC) (j : Fin p), ((ρ ^ k) t).1 j = t.1 ((σ.symm ^ k) j) := by
      intro k; induction k with
      | zero => intro t j; simp
      | succ k ih =>
        intro t j
        rw [pow_succ', Equiv.Perm.mul_apply]
        change ((ρ ^ k) t).1 (σ.symm j) = _
        rw [ih, pow_succ, Equiv.Perm.mul_apply]
    have hρ_pow : ρ ^ p = 1 := by
      refine Equiv.ext fun t ↦ Subtype.ext (funext fun j ↦ ?_)
      rw [hρ_pow_val]
      have hsp : σ⁻¹ ^ p = 1 := by
        rw [inv_pow, show σ ^ p = 1 from cycPerm_pow_self p hp.pos, inv_one]
      change t.1 ((σ⁻¹ ^ p) j) = t.1 j
      rw [hsp]; rfl
    have hρ_free : ∀ t : DegNC, ρ t ≠ t := fun t hEq ↦ by
      have hstep : ∀ j : Fin p, t.1 (σ.symm j) = t.1 j := fun j ↦
        congrFun (congrArg Subtype.val hEq) j
      have hconst : ∀ k (hk : k < p), t.1 ⟨k, hk⟩ = t.1 ⟨0, hp.pos⟩ := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hprev : σ.symm ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
            apply σ.injective; rw [Equiv.apply_symm_apply]
            apply Fin.ext; exact (Nat.mod_eq_of_lt hk).symm
          have h1 := hstep ⟨k + 1, hk⟩
          rw [hprev] at h1
          exact h1.symm.trans (ih (by omega))
      exact t.2 fun j ↦ hconst j.1 j.2
    let shiftS (s : Set.powersetCard (Fin (p * d)) a) : Set.powersetCard (Fin (p * d)) a :=
      ⟨s.1.image eShiftZ, by
        change (s.1.image eShiftZ).card = a
        rw [Finset.card_image_of_injective _ eShiftZ.injective, s.2]⟩
    have hdeg_shiftS : ∀ s, deg (shiftS s) = deg s ∘ σ.symm := fun s ↦ by
      funext j
      change (pdSlice hd (s.1.image eShiftZ) j).card = (pdSlice hd s.1 (σ.symm j)).card
      congr 1; ext x
      simp only [pdSlice, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w, ⟨⟨z, hz, rfl⟩, hrw⟩, rfl⟩
        refine ⟨z, ⟨hz, ?_⟩, (pdCol_mkIdx hd _ _).symm⟩
        apply σ.injective; rw [Equiv.apply_symm_apply, ← hrw]; exact (pdRow_mkIdx hd _ _).symm
      · rintro ⟨z, ⟨hz, hrz⟩, rfl⟩
        refine ⟨eShiftZ z, ⟨⟨z, hz, rfl⟩, ?_⟩, pdCol_mkIdx hd _ _⟩
        change pdRow (pdShiftZ hp.pos hd z) = j
        rw [pdShiftZ, pdRow_mkIdx hd, hrz, Equiv.apply_symm_apply]
    let unshiftS (s : Set.powersetCard (Fin (p * d)) a) : Set.powersetCard (Fin (p * d)) a :=
      ⟨s.1.image eShiftZ.symm, by
        change (s.1.image eShiftZ.symm).card = a
        rw [Finset.card_image_of_injective _ eShiftZ.symm.injective, s.2]⟩
    have hshift_unshift : ∀ s, shiftS (unshiftS s) = s := fun s ↦ Subtype.ext (by
      ext z; simp only [shiftS, unshiftS, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hEq⟩ ↦ by simpa [← hEq] using hy,
        fun hz ↦ ⟨eShiftZ.symm z, ⟨z, hz, rfl⟩, eShiftZ.apply_symm_apply z⟩⟩)
    have hunshift_shift : ∀ s, unshiftS (shiftS s) = s := fun s ↦ Subtype.ext (by
      ext z; simp only [shiftS, unshiftS, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hEq⟩ ↦ by simpa [← hEq] using hy,
        fun hz ↦ ⟨eShiftZ z, ⟨z, hz, rfl⟩, eShiftZ.symm_apply_apply z⟩⟩)
    let shiftNC : Equiv.Perm SNonConst :=
      { toFun := fun s ↦ ⟨shiftS s.1, fun hc ↦ s.2 ((hconst_iff s.1 (shiftS s.1)
          (hdeg_shiftS s.1)).mp hc)⟩
        invFun := fun s ↦ ⟨unshiftS s.1, fun hc ↦ by
          apply s.2
          rw [← hshift_unshift s.1]
          exact (hconst_iff _ _ (hdeg_shiftS _)).mpr hc⟩
        left_inv := fun s ↦ Subtype.ext (hunshift_shift s.1)
        right_inv := fun s ↦ Subtype.ext (hshift_unshift s.1) }
    have huNC_tag : ∀ x y : SNonConst, uNonConst (Pi.single x 1) y ≠ 0 → tag y = ρ (tag x) := by
      intro x y hnz
      dsimp only [uNonConst, LinearMap.coe_mk, AddHom.coe_mk] at hnz
      rw [Finset.sum_eq_single x] at hnz
      · rw [Pi.single_eq_same, mul_one] at hnz
        have hdeg := hEa_single x.1 y.1 hnz
        apply Subtype.ext; funext j; apply Fin.ext
        exact congrFun hdeg j
      · intro s _ hs; rw [Pi.single_eq_of_ne hs, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact inIp_of_free_cyc_action p huNC_unip tag ρ hρ_pow hρ_free shiftNC
      (fun x ↦ Subtype.ext (funext fun j ↦ Fin.ext (congrFun (hdeg_shiftS x.1) j))) huNC_tag
  have hbc_split : ∀ c, blockCount (extMap a (cyclicIndOp K p h)) c =
      blockCount uConst c + blockCount uNonConst c := fun c ↦ by
    have h1 : blockCount (extMap a (cyclicIndOp K p h)) c = blockCount (extMap a uPD) c :=
      blockCount_conj' _ _ (extMapEquivLin a (pdEquiv K p d hd))
        (fun x ↦ by
          change exteriorPower.map a (pdEquiv K p d hd).toLinearMap
              (exteriorPower.map a (cyclicIndOp K p h) x) =
            exteriorPower.map a uPD (exteriorPower.map a (pdEquiv K p d hd).toLinearMap x)
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
            ← exteriorPower.map_comp, ← exteriorPower.map_comp]
          exact congrArg (fun f ↦ exteriorPower.map a f x) (LinearMap.ext huPD_conj)) c
    have h2 : blockCount (extMap a uPD) c = blockCount Ea c :=
      blockCount_conj' _ _ Ba.equivFun (fun x ↦ by
        simp only [Ea, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]) c
    rw [h1, h2, blockCount_conj' _ _ eSplit hsplit_conj c, blockCount_prodMap]
  constructor
  · intro hndvd c hc
    have : IsEmpty SConst := ⟨fun ⟨s, hs⟩ ↦ by
      apply hndvd
      have hsum : ∑ j : Fin p, deg s j = p * deg s ⟨0, hp.pos⟩ := by
        calc ∑ j : Fin p, deg s j = ∑ _j : Fin p, deg s ⟨0, hp.pos⟩ :=
              Finset.sum_congr rfl fun j _ ↦ hs j
          _ = p * deg s ⟨0, hp.pos⟩ := by simp
      rw [hdeg_sum] at hsum
      exact ⟨deg s ⟨0, hp.pos⟩, hsum⟩⟩
    have hdim0 : finrank K (SConst → K) = 0 := by
      rw [Module.finrank_pi_fintype]; simp
    rw [hbc_split, blockCount_of_finrank_zero hdim0, huNC_inIp c hc, zero_add]
  · intro b hp_odd ha_eq c hc
    rw [hbc_split, huNC_inIp c hc, add_zero]
    have hdeg_b : ∀ s : SConst, ∀ j : Fin p, deg s.1 j = b := fun s j ↦ by
      have hsum : p * deg s.1 ⟨0, hp.pos⟩ = p * b := by
        calc p * deg s.1 ⟨0, hp.pos⟩ = ∑ _i : Fin p, deg s.1 ⟨0, hp.pos⟩ := by simp
          _ = ∑ i : Fin p, deg s.1 i := Finset.sum_congr rfl fun i _ ↦ (s.2 i).symm
          _ = a := hdeg_sum s.1
          _ = p * b := ha_eq
      rw [s.2 j]
      exact mul_left_cancel₀ hp.ne_zero hsum
    let toTuple (s : SConst) : Fin p → Set.powersetCard (Fin d) b :=
      fun j ↦ ⟨pdSlice hd s.1.1 j, hdeg_b s j⟩
    let ofTupleSet (α : Fin p → Set.powersetCard (Fin d) b) : Finset (Fin (p * d)) :=
      Finset.univ.biUnion fun j : Fin p ↦ (α j).1.image (pdMkIdx j)
    have hof_slice : ∀ α j, pdSlice hd (ofTupleSet α) j = (α j).1 := fun α j ↦ by
      ext x
      simp only [pdSlice, ofTupleSet, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, ⟨⟨i, ⟨y, hy, rfl⟩⟩, hrw⟩, rfl⟩
        have hik : i = j := by rwa [pdRow_mkIdx hd] at hrw
        subst hik; rwa [pdCol_mkIdx hd]
      · intro hx; exact ⟨pdMkIdx j x, ⟨⟨j, ⟨x, hx, rfl⟩⟩, pdRow_mkIdx hd j x⟩, pdCol_mkIdx hd j x⟩
    have hof_card : ∀ α, (ofTupleSet α).card = a := fun α ↦ by
      rw [← pdSlice_card_sum hd]
      calc ∑ j : Fin p, (pdSlice hd (ofTupleSet α) j).card
          = ∑ j : Fin p, (α j).1.card := Finset.sum_congr rfl fun j _ ↦ by rw [hof_slice]
        _ = ∑ _j : Fin p, b := Finset.sum_congr rfl fun j _ ↦ (α j).2
        _ = p * b := by simp
        _ = a := ha_eq.symm
    let ofTuple (α : Fin p → Set.powersetCard (Fin d) b) : SConst :=
      ⟨⟨ofTupleSet α, hof_card α⟩, fun j ↦ by
        change (pdSlice hd (ofTupleSet α) j).card = (pdSlice hd (ofTupleSet α) ⟨0, hp.pos⟩).card
        rw [hof_slice, hof_slice, (α j).2, (α ⟨0, hp.pos⟩).2]⟩
    have hof_to : ∀ s : SConst, ofTuple (toTuple s) = s := fun s ↦ Subtype.ext (Subtype.ext (by
      ext z
      simp only [ofTuple, ofTupleSet, toTuple, pdSlice, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨x, ⟨w, ⟨hw, hrw⟩, rfl⟩, rfl⟩⟩; rwa [← hrw, pdMkIdx_row_col hd]
      · intro hz; exact ⟨pdRow z, ⟨pdCol hd z, ⟨z, ⟨hz, rfl⟩, rfl⟩, pdMkIdx_row_col hd z⟩⟩))
    have hto_of : ∀ α : Fin p → Set.powersetCard (Fin d) b, toTuple (ofTuple α) = α :=
      fun α ↦ funext fun j ↦ Subtype.ext (hof_slice α j)
    let eT : (Fin p → Set.powersetCard (Fin d) b) ≃ SConst :=
      { toFun := ofTuple, invFun := toTuple, left_inv := hto_of, right_inv := hof_to }
    let eConst : (SConst → K) ≃ₗ[K] ((Fin p → Set.powersetCard (Fin d) b) → K) :=
      { toFun := fun v α ↦ v (ofTuple α)
        invFun := fun w s ↦ w (toTuple s)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun s ↦ by dsimp only; rw [hof_to]
        right_inv := fun w ↦ funext fun α ↦ by dsimp only; rw [hto_of] }
    have hsign_one : ∀ s : SConst,
        (-1 : K) ^ ((pdSlice hd s.1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩).card *
          (s.1.1.filter fun z ↦ z.1 < (p - 1) * d).card) = 1 := fun s ↦ by
      have hcard_last : (pdSlice hd s.1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩).card = b :=
        hdeg_b s ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
      have hcard_lo : (s.1.1.filter fun z ↦ z.1 < (p - 1) * d).card = (p - 1) * b := by
        have hhi : (s.1.1.filter fun z ↦ ¬ (z.1 < (p - 1) * d)).card = b := by
          rw [← hcard_last, pdSlice_card]
          congr 1; ext z; simp only [Finset.mem_filter, and_congr_right_iff]
          intro _; exact (pdRow_eq_last_iff hp.pos hd z).symm
        have htot := Finset.card_filter_add_card_filter_not
          (s := s.1.1) (p := fun z : Fin (p * d) ↦ z.1 < (p - 1) * d)
        have hcard_s : s.1.1.card = p * b := s.1.2.trans ha_eq
        rw [hhi, hcard_s] at htot
        have hp1 : (p - 1) * b + b = p * b := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le]
        omega
      rw [hcard_last, hcard_lo]
      rcases hp_odd with ⟨q, hq⟩
      have heven : Even (b * ((p - 1) * b)) := ⟨b * (q * b), by
        have : p - 1 = 2 * q := by omega
        rw [this]; ring⟩
      exact heven.neg_one_pow
    have hmat : ∀ α β : Fin p → Set.powersetCard (Fin d) b,
        Ea (Pi.single (ofTuple α).1 1) (ofTuple β).1 =
          tenOp K p (extMapBasisOp b h) (Pi.single α 1) β := by
      intro α β
      rw [tenOp_single]
      have hsymm : Ba.equivFun.symm (Pi.single (ofTuple α).1 (1 : K)) = Ba (ofTuple α).1 := by
        apply Ba.equivFun.injective; rw [LinearEquiv.apply_symm_apply]
        funext u; simp [Pi.single_apply, eq_comm]
      change (Ba.equivFun (extMap a uPD (Ba.equivFun.symm (Pi.single (ofTuple α).1 1))))
        (ofTuple β).1 = _
      rw [hsymm, extMap_pdOp_basis_act p hd h a (ofTuple α).1, hsign_one (ofTuple α), one_smul,
        map_sum, Finset.sum_apply]
      have hcard_eq :
          (pdSlice hd (ofTuple α).1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩).card = b :=
        hdeg_b (ofTuple α) ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
      have hsLast_eq : pdSlice hd (ofTuple α).1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ =
          (α ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩).1 := hof_slice α _
      have hprev0 : σ.symm ⟨0, hp.pos⟩ = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := by
        apply σ.injective; rw [Equiv.apply_symm_apply]
        apply Fin.ext; change 0 = (p - 1 + 1) % p
        rw [Nat.sub_add_cancel hp.one_le, Nat.mod_self]
      have hsum_cast : ∀ (k : ℕ) (hk : k = b) (S : Finset (Fin d)) (hS : S.card = k)
          (F : Set.powersetCard (Fin d) k → K) (G : Set.powersetCard (Fin d) b → K),
          (∀ r : Set.powersetCard (Fin d) k, F r = G ⟨r.1, r.2.trans hk⟩) →
          ∑ r : Set.powersetCard (Fin d) k, extMapBasisOp k h (Pi.single ⟨S, hS⟩ 1) r * F r =
          ∑ r : Set.powersetCard (Fin d) b,
            extMapBasisOp b h (Pi.single ⟨S, hS.trans hk⟩ 1) r * G r := by
        rintro k rfl S hS F G hFG
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hFG r]
      have hjoin_eq_iff : ∀ r : Set.powersetCard (Fin d)
          (pdSlice hd (ofTuple α).1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩).card,
          (r.1.image (pdEmbed0 hp.pos) ∪
            ((ofTuple α).1.1.filter fun z : Fin (p * d) ↦ z.1 < (p - 1) * d).image
              (pdShiftZ hp.pos hd)) = (ofTuple β).1.1 ↔
            (⟨r.1, r.2.trans hcard_eq⟩ : Set.powersetCard (Fin d) b) = β ⟨0, hp.pos⟩ ∧
              ∀ i : Fin p, i ≠ ⟨0, hp.pos⟩ → β i = α (σ.symm i) := by
        intro r
        constructor
        · intro hset
          have hsl : ∀ j : Fin p, pdSlice hd (ofTuple β).1.1 j =
              if j.1 = 0 then r.1 else pdSlice hd (ofTuple α).1.1 (σ.symm j) := fun j ↦ by
            rw [← hset, pdSlice_join_eq hp.pos hd (ofTuple α).1 r j]
          constructor
          · apply Subtype.ext
            have h0 := hsl ⟨0, hp.pos⟩
            simp only [↓reduceIte] at h0
            dsimp only [ofTuple] at h0
            rw [hof_slice β] at h0
            exact h0.symm
          · intro i hi
            apply Subtype.ext
            have hne0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
            have hi' := hsl i
            simp only [hne0, ↓reduceIte] at hi'
            dsimp only [ofTuple] at hi'
            rw [hof_slice β, hof_slice α] at hi'
            exact hi'
        · rintro ⟨hr0, hcond⟩
          have hsl_eq : ∀ j : Fin p,
              pdSlice hd (r.1.image (pdEmbed0 hp.pos) ∪
                ((ofTuple α).1.1.filter fun z : Fin (p * d) ↦ z.1 < (p - 1) * d).image
                  (pdShiftZ hp.pos hd)) j =
              pdSlice hd (ofTuple β).1.1 j := fun j ↦ by
            rw [pdSlice_join_eq hp.pos hd (ofTuple α).1 r j]
            dsimp only [ofTuple]
            rw [hof_slice β]
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceIte]
              have hj_eq : j = ⟨0, hp.pos⟩ := Fin.ext hj0
              rw [hj_eq]; exact congrArg Subtype.val hr0
            · simp only [hj0, ↓reduceIte]
              rw [hof_slice α]
              exact (congrArg Subtype.val (hcond j (fun hEq ↦ hj0 (congrArg Fin.val hEq)))).symm
          ext z
          have hmem_slice : ∀ (A : Finset (Fin (p * d))),
              z ∈ A ↔ pdCol hd z ∈ pdSlice hd A (pdRow z) := fun A ↦ by
            simp only [pdSlice, Finset.mem_image, Finset.mem_filter]
            constructor
            · intro hz; exact ⟨z, ⟨hz, rfl⟩, rfl⟩
            · rintro ⟨w, ⟨hw, hrw⟩, hcw⟩
              have hwz : w = z := by rw [← pdMkIdx_row_col hd w, ← pdMkIdx_row_col hd z, hrw, hcw]
              rwa [← hwz]
          rw [hmem_slice, hmem_slice, hsl_eq]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsum_cast _ hcard_eq _ rfl
        (fun r ↦ Ba.equivFun (Ba ⟨r.1.image (pdEmbed0 hp.pos) ∪
          ((ofTuple α).1.1.filter fun z : Fin (p * d) ↦ z.1 < (p - 1) * d).image
            (pdShiftZ hp.pos hd),
          pdJoin_card hp.pos hd (ofTuple α).1 r⟩) (ofTuple β).1)
        (fun r ↦ if r = β ⟨0, hp.pos⟩ ∧ ∀ i : Fin p, i ≠ ⟨0, hp.pos⟩ → β i = α (σ.symm i)
          then 1 else 0)
        (fun r ↦ by
          let s' : Set.powersetCard (Fin (p * d)) a :=
            ⟨r.1.image (pdEmbed0 hp.pos) ∪
              ((ofTuple α).1.1.filter fun z : Fin (p * d) ↦ z.1 < (p - 1) * d).image
                (pdShiftZ hp.pos hd),
              pdJoin_card hp.pos hd (ofTuple α).1 r⟩
          change Ba.equivFun (Ba s') (ofTuple β).1 = _
          by_cases hEq : s' = (ofTuple β).1
          · rw [hEq]
            have hcond' := (hjoin_eq_iff r).mp (congrArg Subtype.val hEq)
            split_ifs with hc
            · simp
            · exact absurd hcond' hc
          · have hneq_val : s'.1 ≠ (ofTuple β).1.1 := fun hV ↦ hEq (Subtype.ext hV)
            split_ifs with hc
            · exact absurd ((hjoin_eq_iff r).mpr hc) hneq_val
            · simp [hEq])]
      have hsLast_sub : (⟨pdSlice hd (ofTuple α).1.1 ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩,
          hcard_eq⟩ : Set.powersetCard (Fin d) b) = α (σ.symm ⟨0, hp.pos⟩) := by
        apply Subtype.ext
        change pdSlice hd (ofTupleSet α) ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ =
          (α (σ.symm ⟨0, hp.pos⟩)).1
        rw [hprev0, hof_slice]
      rw [hsLast_sub]
      split_ifs with hcond
      · rw [Finset.sum_eq_single (β ⟨0, hp.pos⟩)]
        · split_ifs with hc
          · rw [mul_one]
          · exact absurd ⟨rfl, hcond⟩ hc
        · intro r _ hr
          split_ifs with hc
          · exact absurd hc.1 hr
          · rw [mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · exact Finset.sum_eq_zero fun r _ ↦ by
          split_ifs with hc
          · exact absurd hc.2 hcond
          · rw [mul_zero]
    have hconst_conj : ∀ v, eConst (uConst v) =
        tenOp K p (extMapBasisOp b h) (eConst v) := fun v ↦ by
      funext β
      change ∑ s : SConst, Ea (Pi.single s.1 1) (ofTuple β).1 * v s =
        tenOp K p (extMapBasisOp b h) (fun α ↦ v (ofTuple α)) β
      rw [← Equiv.sum_comp eT]
      change ∑ α : Fin p → Set.powersetCard (Fin d) b,
          Ea (Pi.single (ofTuple α).1 1) (ofTuple β).1 * v (ofTuple α) = _
      have hlhs : ∑ α : Fin p → Set.powersetCard (Fin d) b,
            Ea (Pi.single (ofTuple α).1 1) (ofTuple β).1 * v (ofTuple α) =
          ∑ α : Fin p → Set.powersetCard (Fin d) b,
            tenOp K p (extMapBasisOp b h) (Pi.single α 1) β * v (ofTuple α) :=
        Finset.sum_congr rfl fun α _ ↦ by rw [hmat α β]
      rw [hlhs]
      have hexp : ∀ w : (Fin p → Set.powersetCard (Fin d) b) → K,
          tenOp K p (extMapBasisOp b h) w β =
            ∑ α, tenOp K p (extMapBasisOp b h) (Pi.single α 1) β * w α := fun w ↦ by
        have hw : w = ∑ α, w α • Pi.single α (1 : K) := by
          funext γ; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      exact (hexp (fun α ↦ v (ofTuple α))).symm
    exact blockCount_conj' uConst (tenOp K p (extMapBasisOp b h)) eConst hconst_conj c

end PDIndex

/-- **Proposition 7.1 (part 1, non-divisible degrees)** (`results/half-spin-oddp-solve.md` §7,
`f21407e`, verified in `results/half-spin-oddp-check.md` §2.12):
for prime `p` in char `p`, unipotent `h : End K (Fin d → K)`, and `¬ p ∣ a`,
`Λ^a(Ind(h)) ∈ I_p`. -/
theorem extMap_cyclicIndOp_inIp_of_not_dvd (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    {h : Module.End K (Fin d → K)} (hh : IsUnipotent h) {a : ℕ} (hndvd : ¬ p ∣ a) :
    InIp p (extMap a (cyclicIndOp K p h)) := by
  by_cases hd : d = 0
  · subst hd
    intro c _
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    have hdim : finrank K (Fin p → Fin 0 → K) = 0 := by
      rw [Module.finrank_pi_fintype]; simp
    exact blockCount_extMap_of_finrank_lt (cyclicIndOp K p h) (by omega) c
  · exact (extMap_cyclicIndOp_core p (Nat.pos_of_ne_zero hd) hh a).1 hndvd

/-- **Proposition 7.1 (part 2, degrees `p * b`)** (`results/half-spin-oddp-solve.md` §7,
`f21407e`, verified in `results/half-spin-oddp-check.md` §2.12):
for odd prime `p` in char `p`, unipotent `h : End K (Fin d → K)`, and any `b : ℕ`,
`Λ^(p * b)(Ind(h)) ≡ Ten(Λ^b(h)) (mod I_p)`. -/
theorem extMap_cyclicIndOp_sameModIp_tenOp (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {d : ℕ} {h : Module.End K (Fin d → K)} (hh : IsUnipotent h) (b : ℕ) :
    SameModIp p (extMap (p * b) (cyclicIndOp K p h)) (tenOp K p (extMapBasisOp b h)) := by
  have hp : p.Prime := Fact.out
  by_cases hd : d = 0
  · subst hd
    intro c _
    by_cases hb : b = 0
    · subst hb
      rw [mul_zero, blockCount_extMap_zero]
      have hcard1 : Fintype.card (Set.powersetCard (Fin 0) 0) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨∅, rfl⟩, fun ⟨s, hs⟩ ↦ Subtype.ext (Finset.card_eq_zero.mp hs)⟩
      have hdim : finrank K ((Fin p → Set.powersetCard (Fin 0) 0) → K) = 1 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, hcard1, one_pow]
      have hten_id : tenOp K p (extMapBasisOp 0 h) = 1 := by
        have h0 : extMap 0 h = 1 := by
          apply exteriorPower.linearMap_ext; apply AlternatingMap.ext; intro f
          change exteriorPower.map 0 h (exteriorPower.ιMulti K 0 f) = exteriorPower.ιMulti K 0 f
          rw [exteriorPower.map_apply_ιMulti]
          congr 1; exact funext fun i ↦ Fin.elim0 i
        have h1 : extMapBasisOp 0 h = 1 := by
          refine LinearMap.ext fun v ↦ ?_
          simp only [extMapBasisOp, h0, LinearMap.comp_apply, LinearEquiv.coe_coe,
            Module.End.one_apply, LinearEquiv.apply_symm_apply]
        rw [h1, tenOp, coordAct_one, one_mul]
        refine LinearMap.ext fun v ↦ funext fun α ↦ ?_
        change v (α ∘ cycPerm p hp.pos) = v α
        congr 1; funext j
        exact Subtype.ext ((Finset.card_eq_zero.mp (α _).2).trans
          (Finset.card_eq_zero.mp (α j).2).symm)
      rw [hten_id, blockCount_one, hdim]
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
      have hdim1 : finrank K (Fin p → Fin 0 → K) = 0 := by
        rw [Module.finrank_pi_fintype]; simp
      rw [blockCount_extMap_of_finrank_lt (cyclicIndOp K p h) (by
        have := Nat.mul_pos hp.pos hb_pos; omega) c]
      have : IsEmpty (Fin p → Set.powersetCard (Fin 0) b) :=
        ⟨fun f ↦ by
          have hcard : (f ⟨0, hp.pos⟩).1.card = b := (f ⟨0, hp.pos⟩).2
          have h0 : (f ⟨0, hp.pos⟩).1 = ∅ := Finset.eq_empty_of_isEmpty _
          rw [h0, Finset.card_empty] at hcard; omega⟩
      have hdim2 : finrank K ((Fin p → Set.powersetCard (Fin 0) b) → K) = 0 := by
        rw [Module.finrank_fintype_fun_eq_card]; simp
      exact (blockCount_of_finrank_zero hdim2 _ c).symm
  · exact (extMap_cyclicIndOp_core p (Nat.pos_of_ne_zero hd) hh (p * b)).2 b hp_odd rfl

/-- Helper: in characteristic `p`, `jordanBlock K (p * e)` (`1 ≤ e`) is conjugate to
`cyclicIndOp K p (jordanBlock K e)`. -/
private lemma exists_equiv_cyclicIndOp_jordanBlock (p : ℕ) [Fact p.Prime] [CharP K p] {e : ℕ}
    (he : 1 ≤ e) :
    ∃ eqv : (Fin p → Fin e → K) ≃ₗ[K] (Fin (p * e) → K),
      ∀ v, eqv (cyclicIndOp K p (jordanBlock K e) v) = jordanBlock K (p * e) (eqv v) := by
  have hp : p.Prime := Fact.out
  have hu : IsUnipotent (cyclicIndOp K p (jordanBlock K e)) :=
    isUnipotent_cyclicIndOp p (isUnipotent_jordanBlock K e)
  obtain ⟨r, dims, eJ, hpos, heJ, _⟩ := exists_piMap_jordanBlock hu
  have hbc : ∀ c, (∑ j : Fin r, if c = dims j then 1 else 0) =
      if c = p * e then 1 else 0 := fun c ↦ by
    have h1 := blockCount_cyclicIndOp_jordanBlock (K := K) p he c
    rw [blockCount_conj' _ _ eJ heJ c, blockCount_piMap] at h1
    simpa [blockCount_jordanBlock K (hpos _)] using h1
  have hr_eq : r = 1 := by
    have h1 := hbc (p * e)
    simp only [↓reduceIte] at h1
    have hex : ∃ j₀ : Fin r, dims j₀ = p * e := by
      by_contra hno
      have h0 : ∑ j : Fin r, (if p * e = dims j then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hne : p * e ≠ dims j := fun hEq ↦ hno ⟨j, hEq.symm⟩
          simp [hne]
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    have hdim : ∑ j : Fin r, dims j = p * e := by
      have hfin := eJ.finrank_eq
      simp only [Module.finrank_pi_fintype, Module.finrank_self, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hfin
      exact hfin.symm
    by_contra hr1
    have hgt : 1 < r := by
      have h0 : r ≠ 0 := fun h0 ↦ Fin.elim0 (h0 ▸ j₀)
      omega
    have hex2 : ∃ j₁ : Fin r, j₁ ≠ j₀ := by
      by_cases hj : j₀.1 = 0
      · exact ⟨⟨1, hgt⟩, fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega⟩
    obtain ⟨j₁, hj₁⟩ := hex2
    have hsum_ge : dims j₀ + dims j₁ ≤ ∑ j : Fin r, dims j := by
      have hsub : ({j₀, j₁} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := dims) hsub
      rwa [Finset.sum_pair hj₁.symm] at hle
    have hpos1 := hpos j₁
    omega
  subst hr_eq
  have hd0 : dims 0 = p * e := by
    have h1 := hbc (dims 0)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte] at h1
    by_contra hne
    simp [hne] at h1
  let e1 : (∀ j : Fin 1, Fin (dims j) → K) ≃ₗ[K] (Fin (p * e) → K) :=
    { toFun := fun w i ↦ w 0 (Fin.cast hd0.symm i)
      invFun := fun v j i ↦ v (Fin.cast (by rw [Fin.eq_zero j, hd0]) i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ funext fun j ↦ by
        obtain rfl : j = 0 := Fin.eq_zero j
        funext i; congr 1
      right_inv := fun v ↦ funext fun i ↦ by congr 1 }
  refine ⟨eJ.trans e1, fun v ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, heJ]
  funext i
  change jordanBlock K (dims 0) (eJ v 0) (Fin.cast hd0.symm i) =
    jordanBlock K (p * e) (fun k ↦ eJ v 0 (Fin.cast hd0.symm k)) i
  have hsh : ∀ (m : ℕ) (w : Fin m → K) (k : Fin m),
      jordanBlock K m w k = w k + if h : k.1 + 1 < m then w ⟨k.1 + 1, h⟩ else 0 := fun m w k ↦ by
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply]
    congr 1; simpa using shift_pow_apply K m 1 w k
  rw [hsh, hsh]
  congr 1
  by_cases hlt : i.1 + 1 < p * e
  · have hlt' : (Fin.cast hd0.symm i).1 + 1 < dims 0 := by simp [hd0, hlt]
    simp only [hlt, hlt', ↓reduceDIte]; rfl
  · have hlt' : ¬ ((Fin.cast hd0.symm i).1 + 1 < dims 0) := by simp [hd0, hlt]
    simp only [hlt, hlt', ↓reduceDIte]

/-- **Corollary 7.3 (part 1)** (`results/half-spin-oddp-solve.md` §7, `f21407e`, verified in
`results/half-spin-oddp-check.md` §2.12):
for prime `p` in char `p`, `1 ≤ e`, and `¬ p ∣ a`, `Λ^a(J_{p * e}) ∈ I_p`. -/
theorem extMap_jordanBlock_mul_prime_inIp (p : ℕ) [Fact p.Prime] [CharP K p] {e : ℕ}
    (he : 1 ≤ e) {a : ℕ} (hndvd : ¬ p ∣ a) :
    InIp p (extMap a (jordanBlock K (p * e))) := by
  obtain ⟨eqv, heqv⟩ := exists_equiv_cyclicIndOp_jordanBlock (K := K) p he
  intro c hc
  rw [← blockCount_conj' _ _ (extMapEquivLin a eqv) (fun x ↦ by
    change exteriorPower.map a eqv.toLinearMap
        (exteriorPower.map a (cyclicIndOp K p (jordanBlock K e)) x) =
      exteriorPower.map a (jordanBlock K (p * e)) (exteriorPower.map a eqv.toLinearMap x)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← exteriorPower.map_comp, ← exteriorPower.map_comp]
    exact congrArg (fun f ↦ exteriorPower.map a f x) (LinearMap.ext heqv)) c]
  exact extMap_cyclicIndOp_inIp_of_not_dvd p (isUnipotent_jordanBlock K e) hndvd c hc

/-- **Corollary 7.3 (part 2)** (`results/half-spin-oddp-solve.md` §7, `f21407e`, verified in
`results/half-spin-oddp-check.md` §2.12):
for odd prime `p` in char `p`, `1 ≤ e`, and any `b : ℕ`,
`Λ^(p * b)(J_{p * e}) ≡ Ten(Λ^b(J_e)) (mod I_p)`. -/
theorem extMap_jordanBlock_mul_prime_sameModIp (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {e : ℕ} (he : 1 ≤ e) (b : ℕ) :
    SameModIp p (extMap (p * b) (jordanBlock K (p * e)))
      (tenOp K p (extMapBasisOp b (jordanBlock K e))) := by
  obtain ⟨eqv, heqv⟩ := exists_equiv_cyclicIndOp_jordanBlock (K := K) p he
  intro c hc
  rw [← blockCount_conj' _ _ (extMapEquivLin (p * b) eqv) (fun x ↦ by
    change exteriorPower.map (p * b) eqv.toLinearMap
        (exteriorPower.map (p * b) (cyclicIndOp K p (jordanBlock K e)) x) =
      exteriorPower.map (p * b) (jordanBlock K (p * e))
        (exteriorPower.map (p * b) eqv.toLinearMap x)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← exteriorPower.map_comp, ← exteriorPower.map_comp]
    exact congrArg (fun f ↦ exteriorPower.map (p * b) f x) (LinearMap.ext heqv)) c]
  exact extMap_cyclicIndOp_sameModIp_tenOp p hp_odd (isUnipotent_jordanBlock K e) b c hc

end GradedTensorInductionAndTenRingHom

end OddPJordan
