module

public import OddPJordan.HellerShift
public import OddPBarrier.AdditionalBarriers

set_option linter.style.header false

/-!
# Kouwenhoven `(K1)` and Unconditional Parity Theorem 1

Formalizes the independently refereed proofs of:
- **Free tensor absorption** (`blockCount_tensor_of_free_right`): for any `K[C_{p^k}]`-modules
  `M, N` with `N` free, `M ⊗ N` is free of rank `(dim M) * (rank N)`.
- **Lemma 1** (`k1_lemma1`, `results/half-spin-oddp-k1-proof.md` §3.1, `919926f`):
  restriction of `Λ^(np)(I)` to `P = ⟨y⟩ ≅ C_p` has only `J_1` and `J_p` blocks, with
  `blockCount = Nat.choose (m - 1) n` for `J_1`.
- **Lemma 2** (`k1_lemma2`, `results/half-spin-oddp-k1-proof.md` §3.2, `919926f`):
  for `(u - 1)^q = 0` whose `P`-restriction is trivial + free, all blocks of size `m < s < q`
  vanish and `[u : J_s] = [F_1(u) : J_s]` for `1 ≤ s ≤ m`.
- **Lemmas 3, 4, 5 & Kouwenhoven `(K1)`** (`kouwenhoven_K1`,
  `results/half-spin-oddp-k1-proof.md` §§3.3–3.5, `919926f`, independently refereed in
  `results/half-spin-oddp-k1-check.md`, `a60ee1e`): over any field `K` of odd prime
  characteristic `p`, `k ≥ 1`, `q = p^k`, `m = p^(k-1)`, `n : ℕ`:
  `Λ^(np)(J_{q-1})` has no blocks of size `m < s < q` or `s > q`, matches `Λ^n(J_{m-1})`
  on all block sizes `1 ≤ s ≤ m`, and has free multiplicity
  `q * blockCount (Λ^(np) J_{q-1}) q + C(m - 1, n) = C(q - 1, np)`.
- **Unconditional Theorem 1** (`theorem1_sub_one`, `theorem1_add_one`,
  `papers/oddp-parity-note/oddp-parity-note.md` §4, `a392de0`): for every odd prime `p`,
  every field `K` of characteristic `p`, and all `k r : ℕ`,
  - `HasParity p (extMap r (jordanBlock K (p ^ k - 1))) ((r + 1 : ℕ) : ZMod 2)`, and
  - `HasParity p (extMap r (jordanBlock K (p ^ k + 1))) ((r + 1 : ℕ) : ZMod 2)` (all `k : ℕ`,
    handling `k = 0` directly on `J_2` and `k ≥ 1` unconditionally via `kouwenhoven_K2` +
    `theorem1_sub_one`).
- **Characteristic-2 counterexample and full Nam–Oh Lemma 4.7** (`k1_p2_counterexample`,
  `nam_oh_lemma47`, `results/half-spin-oddp-k1-proof.md` §§3.8–3.9, `919926f`).
-/

@[expose] public section

open Module OddPBarrier SpinJordan
open scoped TensorProduct

namespace OddPJordan

/-! ### 1. Free-module recognition and Hopf tensor absorption -/

section FreeAbsorption

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Any finite-dimensional `K[C_q]`-module (`q = p^k`, `char K = p`) whose Jordan blocks are all
of size `q` is isomorphic to `Fin m → (ZMod q → K)` acting as `cycOp K q` on each copy. -/
theorem exists_free_cycOp_equiv [FiniteDimensional K N] (p : ℕ) [Fact p.Prime] [CharP K p]
    (k : ℕ) (g : Module.End K N) (hg : (g - 1) ^ (p ^ k) = 0)
    (hfree : ∀ c, c ≠ p ^ k → blockCount g c = 0) :
    ∃ e : (Fin (blockCount g (p ^ k)) → (ZMod (p ^ k) → K)) ≃ₗ[K] N,
      ∀ f, e (LinearMap.piMap (fun _ ↦ cycOp K (p ^ k)) f) = g (e f) := by
  let q := p ^ k
  let m := blockCount g q
  have hgp : g ^ q = 1 := by
    have h1 := hg
    rw [sub_one_pow_prime_pow p g k, sub_eq_zero] at h1
    exact h1
  obtain ⟨hr, _, _⟩ := free_module_rank_ker_range hg hfree
  have hdimN : finrank K N = q * m := by
    have h0 := hr 0 (Nat.zero_le q)
    rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top,
      Nat.sub_zero] at h0
    exact h0
  have hrank1 : finrank K (LinearMap.range (g - 1)) = (q - 1) * m := by
    have h1 := hr 1 (pow_pos (Fact.out : p.Prime).pos k)
    rw [rankSeq, pow_one] at h1
    exact h1
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (g - 1))
  have hdimW : finrank K W = m := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW
    rw [hrank1, hdimN] at hadd
    have hq1 : 1 ≤ q := pow_pos (Fact.out : p.Prime).pos k
    have hmul : q * m = (q - 1) * m + m := by
      conv_lhs => rw [← Nat.sub_add_cancel hq1]
      rw [add_mul, one_mul]
    omega
  let bW : Basis (Fin m) K W := Module.finBasisOfFinrankEq K W hdimW
  let Φ_comp (j : Fin m) : (ZMod q → K) →ₗ[K] N :=
    (Pi.basisFun K (ZMod q)).constr K fun a ↦ (g ^ a.val) (bW j).1
  let Φ : (Fin m → (ZMod q → K)) →ₗ[K] N :=
    ∑ j : Fin m, (Φ_comp j).comp (LinearMap.proj j)
  have hΦ_single : ∀ (j : Fin m) (a : ZMod q),
      Φ (Pi.single j (Pi.single a 1)) = (g ^ a.val) (bW j).1 := by
    intro j a
    simp only [Φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, Φ_comp]
      rw [← Pi.basisFun_apply K (ZMod q) a]
      exact Basis.constr_basis (Pi.basisFun K (ZMod q)) K _ a
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hΦ_map : ∀ f, Φ (LinearMap.piMap (fun _ ↦ cycOp K q) f) = g (Φ f) := by
    have hlin : Φ.comp (LinearMap.piMap (fun _ : Fin m ↦ cycOp K q)) = g.comp Φ := by
      refine LinearMap.ext fun f ↦ ?_
      have hf : f = ∑ j : Fin m, ∑ a : ZMod q, f j a • Pi.single j (Pi.single a (1 : K)) := by
        funext j a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Pi.single_eq_of_ne hba.symm]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro i _ hij
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Pi.single_eq_of_ne hij.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      conv_lhs => rw [hf]
      conv_rhs => rw [hf]
      simp only [LinearMap.comp_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      have hpi : LinearMap.piMap (fun _ : Fin m ↦ cycOp K q) (Pi.single j (Pi.single a (1 : K))) =
          Pi.single j (Pi.single (a + 1) (1 : K)) := by
        funext i
        change cycOp K q ((Pi.single j (Pi.single a (1 : K)) : Fin m → ZMod q → K) i) = _
        by_cases hij : i = j
        · subst hij; simp [cycOp_single]
        · simp [Pi.single_eq_of_ne hij]
      rw [hpi, hΦ_single, hΦ_single, ← Module.End.mul_apply, ← pow_succ']
      have ha_lt : a.val < q := a.val_lt
      by_cases hwrap : a.val + 1 = q
      · have ha1 : (a + 1).val = 0 := by
          have h1 : (a + 1 : ZMod q) = ((a.val + 1 : ℕ) : ZMod q) := by simp
          rw [h1, hwrap, ZMod.natCast_self, ZMod.val_zero]
        rw [ha1, pow_zero, hwrap, hgp]
      · have ha1 : (a + 1).val = a.val + 1 := by
          have h1 : (a + 1 : ZMod q) = ((a.val + 1 : ℕ) : ZMod q) := by simp
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
        rw [ha1]
    exact LinearMap.congr_fun hlin
  -- Nakayama surjectivity: `range Φ` is `(g - 1)`-invariant and contains `W`, so
  -- `range Φ ⊔ range ((g - 1)^t) = ⊤` for all `t`, and `(g - 1)^q = 0`.
  have hW_le : W ≤ LinearMap.range Φ := by
    intro x hx
    have hrep : (⟨x, hx⟩ : W) = ∑ j : Fin m, (bW.repr ⟨x, hx⟩ j) • bW j := (bW.sum_repr _).symm
    have hx_eq : x = ∑ j : Fin m, (bW.repr ⟨x, hx⟩ j) • (bW j).1 := by
      have hval := congrArg Subtype.val hrep
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
    rw [hx_eq]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    refine ⟨Pi.single j (Pi.single (0 : ZMod q) (1 : K)), ?_⟩
    rw [hΦ_single, ZMod.val_zero, pow_zero, Module.End.one_apply]
  have hinv : ∀ x ∈ LinearMap.range Φ, (g - 1) x ∈ LinearMap.range Φ := by
    rintro _ ⟨f, rfl⟩
    refine ⟨LinearMap.piMap (fun _ ↦ cycOp K q) f - f, ?_⟩
    rw [map_sub, hΦ_map, LinearMap.sub_apply, Module.End.one_apply]
  have hsup : ∀ t : ℕ, LinearMap.range Φ ⊔ LinearMap.range ((g - 1) ^ t) = ⊤ := by
    intro t
    induction t with
    | zero =>
      rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, sup_top_eq]
    | succ t ih =>
      rw [eq_top_iff]
      intro x _
      have hx1 : x ∈ LinearMap.range Φ ⊔ LinearMap.range ((g - 1) ^ t) := by rw [ih]; trivial
      obtain ⟨u, hu, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx1
      have hy1 : y ∈ LinearMap.range (g - 1) ⊔ W := by rw [hW.codisjoint.eq_top]; trivial
      obtain ⟨_, ⟨z, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hy1
      rw [map_add]
      have hgt : ∀ (s : ℕ) (v : N), v ∈ LinearMap.range Φ →
          ((g - 1) ^ s) v ∈ LinearMap.range Φ := by
        intro s
        induction s with
        | zero => intro v hv; simpa using hv
        | succ s ihs =>
          intro v hv; rw [pow_succ', Module.End.mul_apply]; exact hinv _ (ihs v hv)
      have h1 : u + ((g - 1) ^ t) w ∈ LinearMap.range Φ :=
        Submodule.add_mem _ hu (hgt t w (hW_le hw))
      have h2 : ((g - 1) ^ t) ((g - 1) z) ∈ LinearMap.range ((g - 1) ^ (t + 1)) :=
        ⟨z, by rw [pow_succ, Module.End.mul_apply]⟩
      have hEq : u + (((g - 1) ^ t) ((g - 1) z) + ((g - 1) ^ t) w) =
          (u + ((g - 1) ^ t) w) + ((g - 1) ^ t) ((g - 1) z) := by abel
      rw [hEq]
      exact Submodule.add_mem_sup h1 h2
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    have hq0 := hsup q
    rwa [hg, LinearMap.range_zero, sup_bot_eq] at hq0
  have hfin : finrank K (Fin m → (ZMod q → K)) = finrank K N := by
    rw [hdimN, Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card, ZMod.card q, mul_comm]
  exact ⟨LinearEquiv.ofBijective Φ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩, hΦ_map⟩

/-- **Free tensor absorption (Hopf shear for general free modules)**: if `f ^ (p^k) = 1`,
`(g - 1) ^ (p^k) = 0`, and `g` is free (`∀ c ≠ p^k, blockCount g c = 0`), then
`TensorProduct.map f g` is free of rank `(finrank K M) * (blockCount g (p^k))`. -/
theorem blockCount_tensor_of_free_right [FiniteDimensional K M] [FiniteDimensional K N]
    (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    (f : Module.End K M) (hf : f ^ (p ^ k) = 1)
    (g : Module.End K N) (hg : (g - 1) ^ (p ^ k) = 0)
    (hfree : ∀ c, c ≠ p ^ k → blockCount g c = 0) (c : ℕ) :
    blockCount (TensorProduct.map f g) c =
      if c = p ^ k then blockCount g (p ^ k) * finrank K M else 0 := by
  let q := p ^ k
  let m := blockCount g q
  obtain ⟨eN, heN⟩ := exists_free_cycOp_equiv p k g hg hfree
  have heN_symm : ∀ y, eN.symm (g y) = LinearMap.piMap (fun _ ↦ cycOp K q) (eN.symm y) := fun y ↦
    eN.injective (by rw [eN.apply_symm_apply, heN, eN.apply_symm_apply])
  rw [blockCount_tensor_conj (f := f) (f' := f) (g := g)
      (g' := LinearMap.piMap (fun _ : Fin m ↦ cycOp K q))
      (LinearEquiv.refl K M) eN.symm (fun _ ↦ rfl) heN_symm c,
    blockCount_tensor_piMap_right]
  have hterm : blockCount (TensorProduct.map f (cycOp K q)) c =
      if c = p ^ k then finrank K M else 0 := by
    rw [blockCount_tensor_comm, blockCount_tensor_cycOp_free p k f hf c]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  split_ifs <;> simp [m, q]

end FreeAbsorption

/-! ### 2. Lemma 1: Restriction of `Λ^(np)(I)` to `P = ⟨y⟩ ≅ C_p` -/

section K1Lemma1

variable {K : Type*} [Field K]

/-- Explicit `y`-equivariant decomposition of the augmentation ideal
`augIdeal K (p ^ k) ≃ₗ[K] augIdeal K p × (Fin (p ^ (k - 1) - 1) × ZMod p → K)`
for `k ≥ 1`, intertwining `augIdealOp K (p ^ k) ^ (p ^ (k - 1))` with
`prodMap (augIdealOp K p) (permOp K σ)`. -/
noncomputable def augIdealSplitP (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    augIdeal K (p ^ k) ≃ₗ[K] augIdeal K p × (Fin (p ^ (k - 1) - 1) × ZMod p → K) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let q := p ^ k
  let m := p ^ (k - 1)
  have hm : 1 ≤ m := pow_pos hp.pos (k - 1)
  have hqm : q = m * p := by
    dsimp [q, m]
    rw [← pow_succ, Nat.sub_add_cancel hk]
  let φ_to : Fin m × ZMod p → ZMod q := fun x ↦ ((x.1.1 + x.2.val * m : ℕ) : ZMod q)
  have hφ_lt : ∀ x : Fin m × ZMod p, x.1.1 + x.2.val * m < q := fun ⟨a, b⟩ ↦ by
    dsimp only
    have hb : b.val + 1 ≤ p := b.val_lt
    have h1 : b.val * m + m ≤ p * m := by
      have : (b.val + 1) * m ≤ p * m := Nat.mul_le_mul_right m hb
      linarith
    have ha : a.1 < m := a.2
    rw [hqm, mul_comm m p]
    omega
  let φ_inv : ZMod q → Fin m × ZMod p := fun g ↦
    (⟨g.val % m, Nat.mod_lt g.val hm⟩, ((g.val / m : ℕ) : ZMod p))
  let φ : Fin m × ZMod p ≃ ZMod q :=
    { toFun := φ_to
      invFun := φ_inv
      left_inv := fun ⟨a, b⟩ ↦ by
        have hval : (φ_to (a, b)).val = a.1 + b.val * m :=
          ZMod.val_natCast_of_lt (hφ_lt (a, b))
        refine Prod.ext (Fin.ext ?_) ?_
        · dsimp only [φ_inv]; rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
        · dsimp only [φ_inv]
          rw [hval, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.2, zero_add,
            ZMod.natCast_zmod_val]
      right_inv := fun g ↦ by
        have hdiv_lt : g.val / m < p := by
          rw [Nat.div_lt_iff_lt_mul hm, mul_comm, ← hqm]; exact g.val_lt
        dsimp only [φ_to, φ_inv]
        rw [ZMod.val_natCast_of_lt hdiv_lt, mul_comm (g.val / m) m, Nat.mod_add_div,
          ZMod.natCast_zmod_val] }
  let toF : augIdeal K q →ₗ[K] augIdeal K p × (Fin (m - 1) × ZMod p → K) :=
    { toFun := fun v ↦
        (⟨fun b ↦ ∑ a : Fin m, v.1 (φ (a, b)), by
            rw [augIdeal, LinearMap.mem_ker]
            change ∑ b : ZMod p, ∑ a : Fin m, v.1 (φ (a, b)) = 0
            rw [Finset.sum_comm, ← Fintype.sum_prod_type']
            rw [Fintype.sum_equiv φ (fun x ↦ v.1 (φ x)) v.1 (fun _ ↦ rfl)]
            exact v.2⟩,
          fun x ↦ v.1 (φ (⟨x.1.1 + 1, by omega⟩, x.2)))
      map_add' := fun u w ↦ Prod.ext (Subtype.ext (funext fun b ↦ by
        simp [Finset.sum_add_distrib])) rfl
      map_smul' := fun c u ↦ Prod.ext (Subtype.ext (funext fun b ↦ by
        simp [Finset.mul_sum])) rfl }
  let invF : augIdeal K p × (Fin (m - 1) × ZMod p → K) →ₗ[K] augIdeal K q :=
    { toFun := fun p' ↦
        let w : Fin m × ZMod p → K := fun x ↦
          if h : x.1.1 = 0 then p'.1.1 x.2 - ∑ i : Fin (m - 1), p'.2 (i, x.2)
          else p'.2 (⟨x.1.1 - 1, by omega⟩, x.2)
        ⟨fun g ↦ w (φ.symm g), by
          rw [augIdeal, LinearMap.mem_ker]
          change ∑ g : ZMod q, w (φ.symm g) = 0
          rw [Fintype.sum_equiv φ.symm (fun g ↦ w (φ.symm g)) w (fun _ ↦ rfl),
            Fintype.sum_prod_type_right]
          have hinner : ∀ b : ZMod p, ∑ a : Fin m, w (a, b) = p'.1.1 b := fun b ↦ by
            have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
            rw [← Finset.add_sum_erase _ _ h0]
            have hw0 : w (⟨0, hm⟩, b) = p'.1.1 b - ∑ i : Fin (m - 1), p'.2 (i, b) := by
              simp [w]
            rw [hw0]
            have hrest : ∑ a ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), w (a, b) =
                ∑ i : Fin (m - 1), p'.2 (i, b) := by
              symm
              refine Finset.sum_bij (fun i _ ↦ (⟨i.1 + 1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
              · intro i _; rw [Finset.mem_erase]
                exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
                  Finset.mem_univ _⟩
              · intro i₁ _ i₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
              · intro a ha
                rw [Finset.mem_erase] at ha
                have ha0 : a.1 ≠ 0 := fun h ↦ ha.1 (Fin.ext h)
                refine ⟨⟨a.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
              · intro i _
                simp [w]
            rw [hrest, sub_add_cancel]
          simp only [hinner]
          exact p'.1.2⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun g ↦ by
        change (if h : (φ.symm g).1.1 = 0 then
            (x.1.1 (φ.symm g).2 + y.1.1 (φ.symm g).2) -
              ∑ i : Fin (m - 1), (x.2 (i, (φ.symm g).2) + y.2 (i, (φ.symm g).2))
          else x.2 (⟨(φ.symm g).1.1 - 1, _⟩, (φ.symm g).2) +
            y.2 (⟨(φ.symm g).1.1 - 1, _⟩, (φ.symm g).2)) =
          (if h : (φ.symm g).1.1 = 0 then x.1.1 (φ.symm g).2 - ∑ i, x.2 (i, (φ.symm g).2)
            else x.2 (⟨(φ.symm g).1.1 - 1, _⟩, (φ.symm g).2)) +
          (if h : (φ.symm g).1.1 = 0 then y.1.1 (φ.symm g).2 - ∑ i, y.2 (i, (φ.symm g).2)
            else y.2 (⟨(φ.symm g).1.1 - 1, _⟩, (φ.symm g).2))
        by_cases h : (φ.symm g).1.1 = 0
        · simp only [h, ↓reduceDIte, Finset.sum_add_distrib]; ring
        · simp only [h, ↓reduceDIte])
      map_smul' := fun c x ↦ Subtype.ext (funext fun g ↦ by
        change (if h : (φ.symm g).1.1 = 0 then
            c * x.1.1 (φ.symm g).2 - ∑ i : Fin (m - 1), c * x.2 (i, (φ.symm g).2)
          else c * x.2 (⟨(φ.symm g).1.1 - 1, _⟩, (φ.symm g).2)) =
          c * (if h : (φ.symm g).1.1 = 0 then x.1.1 (φ.symm g).2 - ∑ i, x.2 (i, (φ.symm g).2)
            else x.2 (⟨(φ.symm g).1.1 - 1, _⟩, (φ.symm g).2))
        by_cases h : (φ.symm g).1.1 = 0
        · simp only [h, ↓reduceDIte, ← Finset.mul_sum]; ring
        · simp only [h, ↓reduceDIte]) }
  exact LinearEquiv.ofLinearMap toF invF
    (by
      refine LinearMap.ext fun ⟨u, f⟩ ↦ Prod.ext (Subtype.ext (funext fun b ↦ ?_))
        (funext fun ⟨i, b⟩ ↦ ?_)
      · change ∑ a : Fin m, (if h : (φ.symm (φ (a, b))).1.1 = 0 then
            u.1 (φ.symm (φ (a, b))).2 - ∑ i : Fin (m - 1), f (i, (φ.symm (φ (a, b))).2)
          else f (⟨(φ.symm (φ (a, b))).1.1 - 1, by omega⟩, (φ.symm (φ (a, b))).2)) = u.1 b
        simp only [Equiv.symm_apply_apply]
        have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0]
        simp only [↓reduceDIte]
        have hrest : ∑ a ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
            (if h : a.1 = 0 then u.1 b - ∑ i : Fin (m - 1), f (i, b)
              else f (⟨a.1 - 1, by omega⟩, b)) = ∑ i : Fin (m - 1), f (i, b) := by
          symm
          refine Finset.sum_bij (fun i _ ↦ (⟨i.1 + 1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro i _; rw [Finset.mem_erase]
            exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
          · intro i₁ _ i₂ _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          · intro a ha
            rw [Finset.mem_erase] at ha
            have ha0 : a.1 ≠ 0 := fun h ↦ ha.1 (Fin.ext h)
            refine ⟨⟨a.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro i _
            simp
        rw [hrest, sub_add_cancel]
      · change (if h : (φ.symm (φ (⟨i.1 + 1, by omega⟩, b))).1.1 = 0 then _ else _) = f (i, b)
        simp only [Equiv.symm_apply_apply, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        exact congrArg (fun a ↦ f (a, b)) (Fin.ext rfl))
    (by
      refine LinearMap.ext fun v ↦ Subtype.ext (funext fun g ↦ ?_)
      change (if h : (φ.symm g).1.1 = 0 then
          (∑ a : Fin m, v.1 (φ (a, (φ.symm g).2))) -
            ∑ i : Fin (m - 1), v.1 (φ (⟨i.1 + 1, by omega⟩, (φ.symm g).2))
        else v.1 (φ (⟨(φ.symm g).1.1 - 1 + 1, by omega⟩, (φ.symm g).2))) = v.1 g
      split_ifs with h
      · have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ h0]
        have hrest : ∑ a ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), v.1 (φ (a, (φ.symm g).2)) =
            ∑ i : Fin (m - 1), v.1 (φ (⟨i.1 + 1, by omega⟩, (φ.symm g).2)) := by
          symm
          refine Finset.sum_bij (fun i _ ↦ (⟨i.1 + 1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro i _; rw [Finset.mem_erase]
            exact ⟨fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega, Finset.mem_univ _⟩
          · intro i₁ _ i₂ _ h'; apply Fin.ext; have := congrArg Fin.val h'; dsimp at this; omega
          · intro a ha
            rw [Finset.mem_erase] at ha
            have ha0 : a.1 ≠ 0 := fun h' ↦ ha.1 (Fin.ext h')
            refine ⟨⟨a.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro i _; rfl
        rw [hrest, add_sub_cancel_right]
        have hpair : ((⟨0, hm⟩ : Fin m), (φ.symm g).2) = φ.symm g :=
          Prod.ext (Fin.ext h.symm) rfl
        rw [hpair, Equiv.apply_symm_apply]
      · have hpair : ((⟨(φ.symm g).1.1 - 1 + 1, by omega⟩ : Fin m), (φ.symm g).2) = φ.symm g :=
          Prod.ext (Fin.ext (by dsimp; omega)) rfl
        rw [hpair, Equiv.apply_symm_apply])

/-- `augIdealSplitP` intertwines `augIdealOp K (p ^ k) ^ (p ^ (k - 1))` with
`prodMap (augIdealOp K p) (permOp K σ)`. -/
theorem augIdealSplitP_map (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k)
    (v : augIdeal K (p ^ k)) :
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let σ : Equiv.Perm (Fin (p ^ (k - 1) - 1) × ZMod p) :=
      { toFun := fun x ↦ (x.1, x.2 + 1)
        invFun := fun x ↦ (x.1, x.2 - 1)
        left_inv := fun ⟨i, a⟩ ↦ by simp
        right_inv := fun ⟨i, a⟩ ↦ by simp }
    augIdealSplitP K p k hk ((augIdealOp K (p ^ k) ^ (p ^ (k - 1))) v) =
      LinearMap.prodMap (augIdealOp K p) (permOp K σ) (augIdealSplitP K p k hk v) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let q := p ^ k
  let m := p ^ (k - 1)
  have hm : 1 ≤ m := pow_pos hp.pos (k - 1)
  have hqm : q = m * p := by dsimp [q, m]; rw [← pow_succ, Nat.sub_add_cancel hk]
  have hpow_val : ∀ (n : ℕ) (u : augIdeal K q),
      ((augIdealOp K q ^ n) u).1 = (cycOp K q ^ n) u.1 := by
    intro n u
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change cycOp K q ((augIdealOp K q ^ n) u).1 = _
      rw [ih]
  have hshift : ∀ (a : Fin m) (b : ZMod p),
      ((a.1 + b.val * m : ℕ) : ZMod q) - (m : ZMod q) =
        ((a.1 + (b - 1).val * m : ℕ) : ZMod q) := by
    intro a b
    have hb_lt : b.val < p := b.val_lt
    by_cases hb0 : b.val = 0
    · have hb_eq : b = 0 := by rw [← ZMod.natCast_zmod_val b, hb0, Nat.cast_zero]
      have hbm1 : (b - 1).val = p - 1 := by
        rw [hb_eq, zero_sub]
        have : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
          rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
        rw [this, ZMod.val_natCast_of_lt (by omega)]
      rw [hb0, hbm1, zero_mul, add_zero]
      have hsub : ((a.1 + (p - 1) * m : ℕ) : ZMod q) + (m : ZMod q) = (a.1 : ZMod q) := by
        rw [← Nat.cast_add]
        have hpm : (p - 1) * m + m = m * p := by
          rw [mul_comm m p]
          conv_rhs => rw [← Nat.sub_add_cancel hp.one_le]
          rw [add_mul, one_mul]
        have hEq : a.1 + (p - 1) * m + m = a.1 + q := by rw [hqm, ← hpm]; omega
        rw [hEq, Nat.cast_add, ZMod.natCast_self, add_zero]
      exact (eq_sub_of_add_eq hsub).symm
    · have hbm1 : (b - 1).val = b.val - 1 := by
        have h1 : b - 1 = ((b.val - 1 : ℕ) : ZMod p) := by
          rw [Nat.cast_sub (by omega : 1 ≤ b.val), ZMod.natCast_zmod_val, Nat.cast_one]
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [hbm1]
      have hsub : ((a.1 + (b.val - 1) * m : ℕ) : ZMod q) + (m : ZMod q) =
          ((a.1 + b.val * m : ℕ) : ZMod q) := by
        rw [← Nat.cast_add]
        congr 1
        have : (b.val - 1) * m + m = b.val * m := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b.val)]
          rw [add_mul, one_mul]
        omega
      exact (eq_sub_of_add_eq hsub).symm
  refine Prod.ext (Subtype.ext (funext fun b ↦ ?_)) (funext fun ⟨i, b⟩ ↦ ?_)
  · change ∑ a : Fin m, ((augIdealOp K q ^ m) v).1 ((a.1 + b.val * m : ℕ) : ZMod q) =
      ∑ a : Fin m, v.1 ((a.1 + (b - 1).val * m : ℕ) : ZMod q)
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hpow_val m v, cycOp_pow_apply, hshift a b]
  · change ((augIdealOp K q ^ m) v).1 (((i.1 + 1) + b.val * m : ℕ) : ZMod q) =
      v.1 (((i.1 + 1) + (b - 1).val * m : ℕ) : ZMod q)
    rw [hpow_val m v, cycOp_pow_apply, hshift ⟨i.1 + 1, by omega⟩ b]

/-- **Lemma 1** (`results/half-spin-oddp-k1-proof.md` §3.1, `919926f`, refereed in
`results/half-spin-oddp-k1-check.md` §3.1, `a60ee1e`): over any field `K` of odd prime
characteristic `p`, for `k ≥ 1`, `q = p ^ k`, `m = p ^ (k - 1)`, and any `n : ℕ`,
`Λ^(np)(I)` restricted to `P = ⟨y⟩ ≅ C_p` has only `J_1` and `J_p` blocks, and its `J_1`-count
is `Nat.choose (m - 1) n`. -/
theorem k1_lemma1 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    let q := p ^ k
    let m := p ^ (k - 1)
    let yI := extMap (n * p) (augIdealOp K q) ^ m
    (∀ c, c ≠ 1 → c ≠ p → blockCount yI c = 0) ∧
    blockCount yI 1 = Nat.choose (m - 1) n := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let q := p ^ k
  let m := p ^ (k - 1)
  let σ : Equiv.Perm (Fin (m - 1) × ZMod p) :=
    { toFun := fun x ↦ (x.1, x.2 + 1)
      invFun := fun x ↦ (x.1, x.2 - 1)
      left_inv := fun ⟨i, a⟩ ↦ by simp
      right_inv := fun ⟨i, a⟩ ↦ by simp }
  let eI := augIdealSplitP K p k hk
  let A := augIdeal K p
  let B := Fin (m - 1) × ZMod p → K
  let fA : Module.End K A := augIdealOp K p
  let fB : Module.End K B := permOp K σ
  let r := n * p
  let eExt : (⋀[K]^r (augIdeal K q)) ≃ₗ[K]
      (∀ i : Fin (r + 1), (⋀[K]^i.1 A) ⊗[K] (⋀[K]^(r - i.1) B)) :=
    (extMapLinearEquiv r eI).trans (extProdEquiv K A B r).symm
  let F : ∀ i : Fin (r + 1), Module.End K ((⋀[K]^i.1 A) ⊗[K] (⋀[K]^(r - i.1) B)) :=
    fun i ↦ TensorProduct.map (extMap i.1 fA) (extMap (r - i.1) fB)
  have hconj : ∀ z, eExt ((extMap r (augIdealOp K q) ^ m) z) =
      LinearMap.piMap F (eExt z) := by
    have h1 : ∀ z, extMapLinearEquiv r eI (extMap r (augIdealOp K q ^ m) z) =
        extMap r (LinearMap.prodMap fA fB) (extMapLinearEquiv r eI z) := fun z ↦ by
      have hlin : (extMapLinearEquiv r eI).toLinearMap.comp (extMap r (augIdealOp K q ^ m)) =
          (extMap r (LinearMap.prodMap fA fB)).comp (extMapLinearEquiv r eI).toLinearMap := by
        change (exteriorPower.map r eI.toLinearMap).comp
            (exteriorPower.map r (augIdealOp K q ^ m)) =
          (exteriorPower.map r (LinearMap.prodMap fA fB)).comp (exteriorPower.map r eI.toLinearMap)
        rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
        congr 1
        exact LinearMap.ext (augIdealSplitP_map p k hk)
      exact LinearMap.congr_fun hlin z
    intro z
    rw [extMap_pow]
    dsimp only [eExt, LinearEquiv.trans_apply]
    rw [h1 z]
    apply (extProdEquiv K A B r).injective
    rw [LinearEquiv.apply_symm_apply]
    have hnat := extProdEquiv_naturality fA fB r
      ((extProdEquiv K A B r).symm (extMapLinearEquiv r eI z))
    rw [LinearEquiv.apply_symm_apply] at hnat
    exact hnat.symm
  have hbc : ∀ c, blockCount (extMap r (augIdealOp K q) ^ m) c =
      ∑ i : Fin (r + 1), blockCount (F i) c := fun c ↦ by
    rw [blockCount_conj' _ _ eExt hconj c, blockCount_piMap]
  -- Properties of `fA` and `fB` (both satisfy `^ p = 1`, `dim A = p - 1`).
  have hfA_pow : fA ^ p = 1 := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    have hiter : ∀ (t : ℕ) (u : augIdeal K p),
        ((augIdealOp K p ^ t) u).1 = (cycOp K p ^ t) u.1 := by
      intro t u; induction t with
      | zero => rfl
      | succ t ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change cycOp K p ((augIdealOp K p ^ t) u).1 = _; rw [ih]
    rw [hiter p v, cycOp_pow_eq_one p, Module.End.one_apply, Module.End.one_apply]
  have hσ_pow : ∀ (t : ℕ) (x : Fin (m - 1) × ZMod p), (σ ^ t) x = (x.1, x.2 + (t : ZMod p)) := by
    intro t x; induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [σ, Nat.cast_succ, add_assoc]
  have hσp : σ ^ p = 1 := by ext ⟨i, a⟩ <;> simp [hσ_pow]
  have hσ_free : ∀ t : Fin (p ^ 1), 0 < t.1 → ∀ x, (σ ^ t.1) x ≠ x := by
    intro t ht ⟨i, a⟩ h
    rw [hσ_pow] at h
    have h2 : a + (t.1 : ZMod p) = a := congrArg Prod.snd h
    have h0 : (t.1 : ZMod p) = 0 := by simpa using congrArg (· - a) h2
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by simpa using t.2), ZMod.val_zero] at hv
    omega
  have hfB_pow : fB ^ p = 1 := by
    rw [show fB = permOp K σ from rfl, permOp_pow, hσp]
    refine LinearMap.ext fun v ↦ funext fun x ↦ ?_; simp [Equiv.Perm.one_def]
  have hdimA : finrank K A = p - 1 := by
    have hsurj : Function.Surjective (augForm K p) := fun c ↦ ⟨Pi.single 0 c, by simp [augForm]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (augForm K p)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, ZMod.card p] at hrn
    change finrank K (LinearMap.ker (augForm K p)) = p - 1
    omega
  -- Evaluate `blockCount (F i) c` for `i = 0`, `1 ≤ i < p`, and `p ≤ i`.
  have hFi_pos : ∀ (i : Fin (r + 1)), 0 < i.1 → ∀ c, c ≠ p → blockCount (F i) c = 0 := by
    intro i hi c hcp
    by_cases hip : i.1 < p
    · -- `1 ≤ i < p` ⇒ `p ∤ (r - i)`, so `extMap (r - i) fB` is free over `C_p`!
      have hndvd : ¬ p ∣ (r - i.1) := by
        intro hdvd
        have hle : i.1 ≤ n * p := by omega
        have hi_dvd : p ∣ i.1 := by
          have h1 : p ∣ n * p := dvd_mul_left p n
          have h2 : (n * p - i.1) + i.1 = n * p := Nat.sub_add_cancel hle
          exact (Nat.dvd_add_right hdvd).mp (by rwa [h2])
        exact Nat.not_dvd_of_pos_of_lt hi hip hi_dvd
      have hB_free : ∀ d, d ≠ p ^ 1 → blockCount (extMap (r - i.1) fB) d = 0 :=
        fun d hd ↦ blockCount_extMap_permOp_free p 1 (r - i.1) σ (by simpa using hσp)
          hσ_free hndvd d hd
      have hA_pow_i : extMap i.1 fA ^ (p ^ 1) = 1 := by
        rw [pow_one, extMap_pow, hfA_pow, extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
      have hB_pow_i : (extMap (r - i.1) fB - 1) ^ (p ^ 1) = 0 := by
        rw [sub_one_pow_prime_pow p _ 1, pow_one, extMap_pow, hfB_pow, extMap,
          Module.End.one_eq_id, exteriorPower.map_id, Module.End.one_eq_id, sub_self]
      have habs := blockCount_tensor_of_free_right p 1 (extMap i.1 fA) hA_pow_i
        (extMap (r - i.1) fB) hB_pow_i hB_free c
      simp only [pow_one, hcp, ↓reduceIte] at habs
      exact habs
    · -- `i ≥ p > dim A = p - 1`, so `⋀^i A = 0` (`Subsingleton`).
      have hfin0 : finrank K (⋀[K]^i.1 A) = 0 := by
        rw [exteriorPower.finrank_eq, hdimA, Nat.choose_eq_zero_of_lt (by omega)]
      have _ : Subsingleton (⋀[K]^i.1 A) := Module.finrank_zero_iff.mp hfin0
      exact blockCount_of_subsingleton (F i) c
  -- Summand `i = 0`: `(⋀^0 A) ⊗ (⋀^r B) ≃ ⋀^r B`.
  have hF0 : ∀ c, blockCount (F ⟨0, Nat.zero_lt_succ r⟩) c = blockCount (extMap r fB) c := by
    intro c
    let e0 : ((⋀[K]^0 A) ⊗[K] (⋀[K]^r B)) ≃ₗ[K] (⋀[K]^r B) :=
      (TensorProduct.congr (exteriorPower.zeroEquiv K A) (LinearEquiv.refl K _)).trans
        (TensorProduct.lid K (⋀[K]^r B))
    have he0_map : ∀ z, e0 (F ⟨0, Nat.zero_lt_succ r⟩ z) = extMap r fB (e0 z) := by
      have hlin : e0.toLinearMap.comp (F ⟨0, Nat.zero_lt_succ r⟩) =
          (extMap r fB).comp e0.toLinearMap := by
        apply TensorProduct.ext'
        intro a b
        have hzero : extMap 0 fA a = a := by
          have ha : a = (exteriorPower.zeroEquiv K A a) • exteriorPower.ιMulti K 0 Fin.elim0 := by
            apply (exteriorPower.zeroEquiv K A).injective
            simp [exteriorPower.zeroEquiv]
          rw [ha, map_smul, extMap, exteriorPower.map_apply_ιMulti]
          congr 2
          funext t; exact Fin.elim0 t
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, F, TensorProduct.map_tmul, hzero,
          e0, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          TensorProduct.lid_tmul, map_smul]
        rfl
      exact LinearMap.congr_fun hlin
    exact blockCount_conj' _ _ e0 he0_map c
  obtain ⟨hB_other, hB_one⟩ := blockCount_extMap_permOp_prime (K := K) p hp_odd (m - 1) r
  refine ⟨fun c hc1 hcp ↦ ?_, ?_⟩
  · rw [hbc c]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hi0
      rw [hi, hF0 c]
      exact hB_other c hc1 hcp
    · exact hFi_pos i (by omega) c hcp
  · rw [hbc 1, Finset.sum_eq_single (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1))]
    · rw [hF0 1, hB_one]
      have hdvd : p ∣ n * p := dvd_mul_left p n
      simp only [r, hdvd, ↓reduceIte, Nat.mul_div_cancel n hp.pos]
      rfl
    · intro i _ hi0
      have hipos : 0 < i.1 := by
        by_contra h; apply hi0; apply Fin.ext; dsimp; omega
      exact hFi_pos i hipos 1 (by have := hp.two_le; omega)
    · intro h; exact absurd (Finset.mem_univ _) h

end K1Lemma1

/-! ### 3. Lemma 2: Block-size read-off from `F_1` when `P`-restriction is trivial + free -/

section K1Lemma2

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **Lemma 2** (`results/half-spin-oddp-k1-proof.md` §3.2, `919926f`, refereed in
`results/half-spin-oddp-k1-check.md` §3.2, `a60ee1e`): for an odd prime `p`, `k ≥ 1`,
`q = p ^ k`, `m = p ^ (k - 1)`, and `u : End K M` with `(u - 1) ^ q = 0`, if `u ^ m` has only
`J_1` and `J_p` blocks, then:
1. `blockCount u s = 0` for all `m < s` with `s ≠ q`, and
2. `blockCount u s = blockCount (bottomLayerMap (u ^ m - 1) u _ 1) s` for all `1 ≤ s ≤ m`. -/
theorem k1_lemma2 [FiniteDimensional K M] (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (k : ℕ) (hk : 1 ≤ k) (u : Module.End K M)
    (hu : (u - 1) ^ (p ^ k) = 0)
    (hP : ∀ c, c ≠ 1 → c ≠ p → blockCount (u ^ (p ^ (k - 1))) c = 0) :
    let q := p ^ k
    let m := p ^ (k - 1)
    (∀ s, m < s → s ≠ q → blockCount u s = 0) ∧
    (∀ s, 1 ≤ s → s ≤ m →
      blockCount u s =
        blockCount (bottomLayerMap (u ^ m - 1) u (commute_pow_sub_one u m) 1) s) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    obtain ⟨t, ht⟩ := hp_odd
    have := hp.two_le; omega
  let i := k - 1
  let m := p ^ i
  let q := p ^ k
  have hm : 1 ≤ m := pow_pos hp.pos i
  have hqpm : p * m = q := by
    dsimp [q, m, i]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  have hu' : (u - 1) ^ (p * p ^ i) = 0 := by rwa [show p * p ^ i = p ^ k from hqpm]
  have hu_unip : IsUnipotent u := ⟨q, hu⟩
  -- For every `2 ≤ c ≤ p - 1`, `BottomLayer (u^m - 1) c` has finrank `0`.
  have hlayer0 : ∀ c, 2 ≤ c → c < p → ∀ β,
      blockCount (bottomLayerMap (u ^ m - 1) u (commute_pow_sub_one u m) c) β = 0 := by
    intro c hc2 hcp β
    have hfin : finrank K (BottomLayer (u ^ m - 1) c) = 0 := by
      have h1 := finrank_bottomLayer_eq_blockCount (K := K) (u := u ^ m) (c := c) (by omega)
      rw [h1]
      exact hP c (by omega) (by omega)
    have _ : Subsingleton (BottomLayer (u ^ m - 1) c) := Module.finrank_zero_iff.mp hfin
    exact blockCount_of_subsingleton _ β
  -- Part 1: every `s` with `m < s` and `s ≠ q` has `blockCount u s = 0`.
  have hpart1 : ∀ s, m < s → s ≠ q → blockCount u s = 0 := by
    intro s hms hsq
    by_cases hgt : q < s
    · exact blockCount_eq_zero_of_sub_one_pow_eq_zero hu hgt
    · have hlt : s < q := by omega
      have hdiv_ge : 1 ≤ s / m := by
        rw [Nat.le_div_iff_mul_le hm, one_mul]; omega
      have hdiv_lt : s / m < p := by
        rw [Nat.div_lt_iff_lt_mul hm, hqpm]; exact hlt
      by_cases hmod0 : s % m = 0
      · -- `s = c * m` with `2 ≤ c < p`: killed by `F_c` at `β = m`!
        let c := s / m
        have hsm : s = c * m := by
          have := Nat.div_add_mod s m; rw [hmod0, add_zero, mul_comm] at this; exact this.symm
        have hc2 : 2 ≤ c := by
          by_contra hc1
          have : c = 1 := by omega
          rw [this, one_mul] at hsm; omega
        have h0 := hlayer0 c hc2 hdiv_lt m
        let B := max (finrank K M) q
        rw [blockCount_bottomLayerMap_eq_sum p hu_unip i c m (B := B) (le_max_left _ _)] at h0
        have hs_mem : s ∈ Finset.Icc 1 B :=
          Finset.mem_Icc.mpr ⟨by omega, le_trans hlt.le (le_max_right _ _)⟩
        have hterm0 : blockCount u s *
            blockCount (jordanBlock K (min m (s - (c - 1) * m) - min m (s - c * m))) m = 0 :=
          (Finset.sum_eq_zero_iff.mp h0) s hs_mem
        have hlen : min m (s - (c - 1) * m) - min m (s - c * m) = m := by
          rw [hsm]
          have h1 : c * m - (c - 1) * m = m := by
            rw [Nat.sub_mul, one_mul]
            have hmc : m ≤ c * m := Nat.le_mul_of_pos_left m (by omega)
            omega
          rw [h1, Nat.sub_self, min_self, Nat.min_zero, Nat.sub_zero]
        rw [hlen, blockCount_jordanBlock K hm m] at hterm0
        simpa using hterm0
      · -- `s = (s / m) * m + β` with `1 ≤ β < m`.
        let β := s % m
        have hβ1 : 1 ≤ β := by omega
        have hβm : β < m := Nat.mod_lt s hm
        have hs_eq : s = m * (s / m) + β := (Nat.div_add_mod s m).symm
        by_cases htop : s / m < p - 1
        · -- Put `c = s / m + 1`, so `2 ≤ c < p` and `s = m * (c - 1) + β`.
          let c := s / m + 1
          have hc2 : 2 ≤ c := by dsimp [c]; omega
          have hcp : c < p := by dsimp [c]; omega
          have h0 := hlayer0 c hc2 hcp β
          have hread := blockCount_bottomLayerMap_lt p hu' (c := c) (β := β) (by omega) hcp.le
            hβ1 hβm
          rw [h0] at hread
          have hs' : p ^ i * (c - 1) + β = s := by
            change m * (s / m + 1 - 1) + β = s
            rw [Nat.add_sub_cancel]; exact hs_eq.symm
          rw [hs'] at hread
          omega
        · -- `s / m = p - 1`, so `s = m * p - (m - β) = m * ((p - 1) + 1) - (m - β)`.
          have hdiv_eq : s / m = p - 1 := by omega
          let β' := m - β
          have hβ'1 : 1 ≤ β' := by dsimp [β']; omega
          have hβ'm : β' < m := by dsimp [β']; omega
          have h0 := hlayer0 (p - 1) (by omega) (by omega) β'
          have hread := blockCount_bottomLayerMap_lt p hu' (c := p - 1) (β := β')
            (by omega) (by omega) hβ'1 hβ'm
          rw [h0] at hread
          have hltp : p - 1 < p := by omega
          simp only [hltp, ↓reduceIte] at hread
          have hs' : m * (p - 1 + 1) - β' = s := by
            rw [Nat.sub_add_cancel hp.one_le]
            have hm1 : m * (p - 1) + m = m * p := by
              conv_rhs => rw [← Nat.sub_add_cancel hp.one_le]
              rw [mul_add, mul_one]
            rw [hs_eq, hdiv_eq]
            dsimp [β']; omega
          rw [hs'] at hread
          omega
  -- Part 2: for `1 ≤ s ≤ m`, `blockCount u s = blockCount (F_1 u) s`.
  refine ⟨hpart1, fun s hs1 hsm ↦ ?_⟩
  by_cases hlt : s < m
  · have hread := blockCount_bottomLayerMap_lt p hu' (c := 1) (β := s) le_rfl hp.one_le hs1 hlt
    have h1p : 1 < p := hp.one_lt
    simp only [h1p, ↓reduceIte, Nat.sub_self, mul_zero, zero_add] at hread
    have h2ms : m < m * (1 + 1) - s := by omega
    have h2neq : m * (1 + 1) - s ≠ q := by
      rw [← hqpm]
      have h3m : 3 * m ≤ p * m := Nat.mul_le_mul_right m hp3
      omega
    rw [hpart1 _ h2ms h2neq, add_zero] at hread
    exact hread.symm
  · have hseq : s = m := by dsimp [m, i] at *; omega
    subst hseq
    let B := max (finrank K M) q
    rw [blockCount_bottomLayerMap_eq_sum p hu_unip i 1 m (B := B) (le_max_left _ _)]
    have hm_mem : m ∈ Finset.Icc 1 B :=
      Finset.mem_Icc.mpr ⟨hm, le_trans (by rw [← hqpm]; exact Nat.le_mul_of_pos_left m hp.pos)
        (le_max_right _ _)⟩
    rw [Finset.sum_eq_single m]
    · have hL : min (p ^ i) (m - (1 - 1) * p ^ i) - min (p ^ i) (m - 1 * p ^ i) = m := by
        change min m (m - 0 * m) - min m (m - 1 * m) = m
        simp
      rw [hL, blockCount_jordanBlock K hm m]
      simp only [↓reduceIte, mul_one]
    · intro d hd hdm
      simp only [Finset.mem_Icc] at hd
      have hL0' : min (p ^ i) (d - (1 - 1) * p ^ i) - min (p ^ i) (d - 1 * p ^ i) =
          min m d - min m (d - m) := by
        change min m (d - 0 * m) - min m (d - 1 * m) = _
        simp
      rw [hL0']
      by_cases hdlt : d < m
      · have hL : min m d - min m (d - m) = d := by
          have : d - m = 0 := by omega
          rw [this, Nat.min_zero, Nat.sub_zero, min_eq_right hdlt.le]
        rw [hL, blockCount_jordanBlock K hd.1 m,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hdm), mul_zero]
      · have hdgt : m < d := by omega
        have hLlt : min m d - min m (d - m) < m := by
          have h1 : 1 ≤ min m (d - m) := le_min hm (by omega)
          have h2 : min m d = m := min_eq_left hdgt.le
          omega
        by_cases hL0 : min m d - min m (d - m) = 0
        · rw [hL0, blockCount_of_subsingleton (jordanBlock K 0) m, mul_zero]
        · rw [blockCount_jordanBlock K (by omega) m,
            ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
    · intro h; exact absurd hm_mem h

end K1Lemma2

/-! ### 4. Lemmas 3, 4, 5 and Kouwenhoven `(K1)` -/

section K1Proof

private lemma add_mul_right_div {a b p : ℕ} (hp : 0 < p) (hb : b < p) :
    (a * p + b) / p = a := by
  rw [mul_comm a p, Nat.mul_add_div hp, Nat.div_eq_of_lt hb, add_zero]

private lemma add_mul_right_mod {a b p : ℕ} (hb : b < p) :
    (a * p + b) % p = b := by
  rw [mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma fin_mul_eq_of_div_mod {n p : ℕ} {t₁ t₂ : Fin (n * p)}
    (hd : t₁.1 / p = t₂.1 / p) (hm : t₁.1 % p = t₂.1 % p) : t₁ = t₂ :=
  Fin.ext (by rw [← Nat.div_add_mod t₁.1 p, ← Nat.div_add_mod t₂.1 p, hd, hm])

/-- Helper: cyclic shift by `1` inside each block of length `p` on `Fin (n * p)`. -/
private def blockShiftPerm (p n : ℕ) (hp : 0 < p) : Equiv.Perm (Fin (n * p)) where
  toFun t := ⟨(t.1 / p) * p + (t.1 % p + 1) % p, by
    have hdiv : t.1 / p < n := (Nat.div_lt_iff_lt_mul hp).mpr t.2
    have hmod : (t.1 % p + 1) % p < p := Nat.mod_lt _ hp
    have hle : (t.1 / p + 1) * p ≤ n * p := Nat.mul_le_mul_right p hdiv
    rw [add_mul, one_mul] at hle
    omega⟩
  invFun t := ⟨(t.1 / p) * p + (t.1 % p + (p - 1)) % p, by
    have hdiv : t.1 / p < n := (Nat.div_lt_iff_lt_mul hp).mpr t.2
    have hmod : (t.1 % p + (p - 1)) % p < p := Nat.mod_lt _ hp
    have hle : (t.1 / p + 1) * p ≤ n * p := Nat.mul_le_mul_right p hdiv
    rw [add_mul, one_mul] at hle
    omega⟩
  left_inv t := by
    apply Fin.ext
    dsimp only
    have hmod_lt : (t.1 % p + 1) % p < p := Nat.mod_lt _ hp
    rw [add_mul_right_div hp hmod_lt, add_mul_right_mod hmod_lt, Nat.mod_add_mod]
    have hadd : t.1 % p + 1 + (p - 1) = t.1 % p + p := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt t.1 hp), mul_comm,
      Nat.div_add_mod]
  right_inv t := by
    apply Fin.ext
    dsimp only
    have hmod_lt : (t.1 % p + (p - 1)) % p < p := Nat.mod_lt _ hp
    rw [add_mul_right_div hp hmod_lt, add_mul_right_mod hmod_lt, Nat.mod_add_mod]
    have hadd : t.1 % p + (p - 1) + 1 = t.1 % p + p := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt t.1 hp), mul_comm,
      Nat.div_add_mod]

private theorem blockShiftPerm_pow (p n : ℕ) (hp : 0 < p) (s : ℕ) (t : Fin (n * p)) :
    ((blockShiftPerm p n hp ^ s) t).1 = (t.1 / p) * p + (t.1 % p + s) % p := by
  induction s with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero, Nat.mod_eq_of_lt (Nat.mod_lt t.1 hp),
      mul_comm, Nat.div_add_mod]
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((blockShiftPerm p n hp ^ s) t).1 / p) * p +
      (((blockShiftPerm p n hp ^ s) t).1 % p + 1) % p = _
    rw [ih]
    have hmod_lt : (t.1 % p + s) % p < p := Nat.mod_lt _ hp
    rw [add_mul_right_div hp hmod_lt, add_mul_right_mod hmod_lt, Nat.mod_add_mod, add_assoc]

private theorem blockShiftPerm_sign (p n : ℕ) (hp : 0 < p) (hp_odd : Odd p) :
    Equiv.Perm.sign (blockShiftPerm p n hp) = 1 := by
  have hord : blockShiftPerm p n hp ^ p = 1 := by
    refine Equiv.ext fun t ↦ Fin.ext ?_
    rw [blockShiftPerm_pow, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt t.1 hp), mul_comm,
      Nat.div_add_mod, Equiv.Perm.one_apply]
  have hsp : (Equiv.Perm.sign (blockShiftPerm p n hp)) ^ p = 1 := by
    rw [← map_pow, hord, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (blockShiftPerm p n hp)) with h | h
  · exact h
  · rw [h, hp_odd.neg_one_pow] at hsp
    exact absurd (congrArg Units.val hsp) (by decide)

/-- The raw `n`-fold norm-wedge map `W_y(w) = ⋀_{i < n} ⋀_{j < p} y^j(w_i)` in `⋀^(np) M`. -/
noncomputable def normWedge {M : Type*} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) M] (y : Module.End (ZMod p) M) (n : ℕ) (w : Fin n → M) :
    ⋀[ZMod p]^(n * p) M :=
  have hp : 0 < p := (Fact.out : p.Prime).pos
  exteriorPower.ιMulti (ZMod p) (n * p) fun t ↦
    (y ^ (t.1 % p)) (w ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)

/-- `normWedge` lands in `ker (extMap (n * p) y - 1)` when `p` is odd and `y ^ p = 1`. -/
private theorem extMap_normWedge_fixed {M : Type*} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
    (hp_odd : Odd p) [Module (ZMod p) M] (y : Module.End (ZMod p) M) (hy : y ^ p = 1)
    (n : ℕ) (w : Fin n → M) :
    extMap (n * p) y (normWedge p y n w) = normWedge p y n w := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let Γ := blockShiftPerm p n hp
  rw [normWedge, extMap, exteriorPower.map_apply_ιMulti]
  have hfun : (y ∘ fun t : Fin (n * p) ↦
      (y ^ (t.1 % p)) (w ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)) =
      (fun t : Fin (n * p) ↦
        (y ^ (t.1 % p)) (w ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)) ∘ Γ := by
    funext t
    simp only [Function.comp_apply, ← Module.End.mul_apply, ← pow_succ']
    have hmod_lt : (t.1 % p + 1) % p < p := Nat.mod_lt _ hp
    have hdiv : (Γ t).1 / p = t.1 / p := add_mul_right_div hp hmod_lt
    have hmod : (Γ t).1 % p = (t.1 % p + 1) % p := add_mul_right_mod hmod_lt
    have hidx : (⟨(Γ t).1 / p, (Nat.div_lt_iff_lt_mul hp).mpr (Γ t).2⟩ : Fin n) =
        ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ := Fin.ext hdiv
    rw [hmod, hidx]
    by_cases hwrap : t.1 % p + 1 = p
    · rw [hwrap, Nat.mod_self, pow_zero, hy]
    · have hlt : t.1 % p + 1 < p := by have := Nat.mod_lt t.1 hp; omega
      rw [Nat.mod_eq_of_lt hlt]
  rw [hfun, (exteriorPower.ιMulti (ZMod p) (n * p)).map_perm, blockShiftPerm_sign p n hp hp_odd,
    one_smul]

/-- Multilinear expansion of `ιMulti` on a single block of `p` indices `{t | t / p = i}`:
`normWedge p y n (update w i (u + v)) - normWedge p y n (update w i u) -
 normWedge p y n (update w i v)` lies in `range ((extMap (n * p) y - 1) ^ (p - 1))`. -/
private theorem normWedge_update_add_mem_range_tr {M : Type*} [AddCommGroup M] (p : ℕ)
    [Fact p.Prime] (hp_odd : Odd p) [Module (ZMod p) M]
    (y : Module.End (ZMod p) M) (hy : y ^ p = 1) (n : ℕ) (w : Fin n → M) (i : Fin n) (u v : M) :
    normWedge p y n (Function.update w i (u + v)) -
      normWedge p y n (Function.update w i u) -
      normWedge p y n (Function.update w i v) ∈
      LinearMap.range ((extMap (n * p) y - 1) ^ (p - 1)) := by
  have hp_prime : p.Prime := Fact.out
  have hp : 0 < p := hp_prime.pos
  -- For any `S : Finset (Fin p)`, `term S` picks `u` on `S` and `v` outside `S` in block `i`.
  let baseVec : Finset (Fin p) → Fin (n * p) → M := fun S t ↦
    if t.1 / p = i.1 then
      if ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ S then (y ^ (t.1 % p)) u else (y ^ (t.1 % p)) v
    else
      (y ^ (t.1 % p)) (w ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)
  let term : Finset (Fin p) → ⋀[ZMod p]^(n * p) M := fun S ↦
    exteriorPower.ιMulti (ZMod p) (n * p) (baseVec S)
  -- Step 1: Expand `normWedge (update w i (u + v)) = ∑ S : Finset (Fin p), term S`.
  have hexpand : ∀ (A U : Finset (Fin p)), Disjoint A U →
      exteriorPower.ιMulti (ZMod p) (n * p) (fun t ↦
        if t.1 / p = i.1 then
          if ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ A then (y ^ (t.1 % p)) (u + v)
          else if ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ U then (y ^ (t.1 % p)) u
          else (y ^ (t.1 % p)) v
        else
          (y ^ (t.1 % p)) (w ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)) =
      ∑ S ∈ A.powerset, term (U ∪ S) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro U _
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.powerset_empty, Finset.sum_singleton,
        Finset.union_empty]
      rfl
    | @insert a A ha ih =>
      intro U hdisj
      have haU : a ∉ U := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a A)
      have hdisjA : Disjoint A U := Finset.disjoint_of_subset_left (Finset.subset_insert a A) hdisj
      have hdisjAU : Disjoint A (insert a U) :=
        Finset.disjoint_insert_right.mpr ⟨ha, hdisjA⟩
      let t₀ : Fin (n * p) := ⟨i.1 * p + a.1, by
        have hle : (i.1 + 1) * p ≤ n * p := Nat.mul_le_mul_right p i.2
        rw [add_mul, one_mul] at hle; omega⟩
      have ht₀_div : t₀.1 / p = i.1 := add_mul_right_div hp a.2
      have ht₀_mod : t₀.1 % p = a.1 := add_mul_right_mod a.2
      let f_base : Fin (n * p) → M := fun t ↦
        if t.1 / p = i.1 then
          if ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ A then (y ^ (t.1 % p)) (u + v)
          else if ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ U then (y ^ (t.1 % p)) u
          else (y ^ (t.1 % p)) v
        else
          (y ^ (t.1 % p)) (w ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)
      have ht_mod_ne : ∀ t : Fin (n * p), t ≠ t₀ → t.1 / p = i.1 →
          (⟨t.1 % p, Nat.mod_lt t.1 hp⟩ : Fin p) ≠ a := fun t ht hdiv heq ↦
        ht (fin_mul_eq_of_div_mod (hdiv.trans ht₀_div.symm)
          ((congrArg Fin.val heq).trans ht₀_mod.symm))
      have hupd_add : (fun t ↦
          if t.1 / p = i.1 then
            if ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ insert a A then (y ^ (t.1 % p)) (u + v)
            else if ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ U then (y ^ (t.1 % p)) u
            else (y ^ (t.1 % p)) v
          else
            (y ^ (t.1 % p)) (w ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)) =
          Function.update f_base t₀ ((y ^ a.1) u + (y ^ a.1) v) := by
        funext t
        by_cases ht : t = t₀
        · subst ht
          simp only [Function.update_self, ht₀_div, ↓reduceIte, ht₀_mod, Fin.eta,
            Finset.mem_insert_self, map_add]
        · rw [Function.update_of_ne ht]
          dsimp only [f_base]
          by_cases h1 : t.1 / p = i.1
          · have hne_a := ht_mod_ne t ht h1
            simp only [h1, ↓reduceIte, Finset.mem_insert, hne_a, false_or]
          · simp only [h1, ↓reduceIte]
      have hupd_u : Function.update f_base t₀ ((y ^ a.1) u) = (fun t ↦
          if t.1 / p = i.1 then
            if ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ A then (y ^ (t.1 % p)) (u + v)
            else if ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ insert a U then (y ^ (t.1 % p)) u
            else (y ^ (t.1 % p)) v
          else
            (y ^ (t.1 % p)) (w ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)) := by
        funext t
        by_cases ht : t = t₀
        · subst ht
          simp only [Function.update_self, ht₀_div, ↓reduceIte, ht₀_mod, Fin.eta, ha,
            Finset.mem_insert_self]
        · rw [Function.update_of_ne ht]
          dsimp only [f_base]
          by_cases h1 : t.1 / p = i.1
          · have hne_a := ht_mod_ne t ht h1
            simp only [h1, ↓reduceIte, Finset.mem_insert, hne_a, false_or]
          · simp only [h1, ↓reduceIte]
      have hupd_v : Function.update f_base t₀ ((y ^ a.1) v) = f_base := by
        funext t
        by_cases ht : t = t₀
        · subst ht
          simp only [Function.update_self, f_base, ht₀_div, ↓reduceIte, ht₀_mod, Fin.eta, ha, haU]
        · rw [Function.update_of_ne ht]
      rw [hupd_add, (exteriorPower.ιMulti (ZMod p) (n * p)).map_update_add, hupd_u, hupd_v,
        ih (insert a U) hdisjAU, ih U hdisjA]
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [add_comm, Finset.sum_image]
        · congr 1
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          congr 1; ext x; simp
        · intro S₁ hS₁ S₂ hS₂ hEq
          have h1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have h2 : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T ↦ T.erase a) hEq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · rw [Finset.disjoint_left]
        intro S hS hmem
        rcases Finset.mem_image.mp hmem with ⟨T, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))
  have hfull : normWedge p y n (Function.update w i (u + v)) = ∑ S : Finset (Fin p), term S := by
    have h1 := hexpand Finset.univ ∅ (Finset.disjoint_empty_right _)
    simp only [Finset.mem_univ, ↓reduceIte, Finset.powerset_univ, Finset.empty_union] at h1
    rw [← h1, normWedge]
    congr 1
    funext t
    by_cases hdiv : t.1 / p = i.1
    · have hidx : (⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ : Fin n) = i := Fin.ext hdiv
      simp [hdiv]
    · have hidx : (⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ : Fin n) ≠ i :=
        fun h ↦ hdiv (congrArg Fin.val h)
      simp [hdiv, Function.update_of_ne hidx]
  have hterm_univ : term Finset.univ = normWedge p y n (Function.update w i u) := by
    rw [normWedge]; dsimp only [term, baseVec]; congr 1; funext t
    by_cases hdiv : t.1 / p = i.1
    · have hidx : (⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ : Fin n) = i := Fin.ext hdiv
      simp [hdiv]
    · have hidx : (⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ : Fin n) ≠ i :=
        fun h ↦ hdiv (congrArg Fin.val h)
      simp [hdiv, Function.update_of_ne hidx]
  have hterm_empty : term ∅ = normWedge p y n (Function.update w i v) := by
    rw [normWedge]; dsimp only [term, baseVec]; congr 1; funext t
    by_cases hdiv : t.1 / p = i.1
    · have hidx : (⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ : Fin n) = i := Fin.ext hdiv
      simp [hdiv]
    · have hidx : (⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ : Fin n) ≠ i :=
        fun h ↦ hdiv (congrArg Fin.val h)
      simp [hdiv, Function.update_of_ne hidx]
  -- Step 2: Subtract `term univ` and `term ∅` leaving `Proper = univ \ {∅, univ}`.
  let Proper : Finset (Finset (Fin p)) :=
    (Finset.univ.erase (∅ : Finset (Fin p))).erase Finset.univ
  have hne_eu : (Finset.univ : Finset (Fin p)) ≠ ∅ := by
    intro h
    have : (⟨0, hp⟩ : Fin p) ∈ (∅ : Finset (Fin p)) := by rw [← h]; exact Finset.mem_univ _
    exact Finset.notMem_empty _ this
  have hdiff_eq : normWedge p y n (Function.update w i (u + v)) -
      normWedge p y n (Function.update w i u) -
      normWedge p y n (Function.update w i v) = ∑ S ∈ Proper, term S := by
    rw [hfull, ← hterm_univ, ← hterm_empty]
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin p))) term
      (Finset.mem_univ (∅ : Finset (Fin p)))
    have hmem_u : (Finset.univ : Finset (Fin p)) ∈ Finset.univ.erase (∅ : Finset (Fin p)) :=
      Finset.mem_erase.mpr ⟨hne_eu, Finset.mem_univ _⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase (∅ : Finset (Fin p))) term hmem_u
    rw [← h1, ← h2]
    abel
  -- Step 3: `extMap (n * p) y (term S) = term (σ_sub S)` and `σ_sub` acts freely on `Proper`.
  let γ := cycPerm p hp
  let σ_sub : Equiv.Perm (Finset (Fin p)) :=
    { toFun := fun S ↦ S.map γ.toEmbedding
      invFun := fun S ↦ S.map γ.symm.toEmbedding
      left_inv := fun S ↦ by ext x; simp
      right_inv := fun S ↦ by ext x; simp }
  have hγp : γ ^ p = 1 := by
    refine Equiv.ext fun j ↦ Fin.ext ?_
    rw [cycPerm_pow, Nat.add_mod_right, Nat.mod_eq_of_lt j.2, Equiv.Perm.one_apply]
  have hσ_sub_pow : ∀ (k : ℕ) (S : Finset (Fin p)),
      (σ_sub ^ k) S = S.map (γ ^ k).toEmbedding := by
    intro k S
    induction k with
    | zero => ext x; simp [Equiv.Perm.one_def]
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih]
      ext x
      simp only [σ_sub, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply,
        Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨(γ ^ k) a, ⟨a, ha, rfl⟩, rfl⟩
  have hσ_sub_p : σ_sub ^ p = 1 := by
    ext S x; rw [hσ_sub_pow, hγp]; simp [Equiv.Perm.one_def]
  have hy_term : ∀ S : Finset (Fin p), extMap (n * p) y (term S) = term (σ_sub S) := by
    intro S
    let Γ := blockShiftPerm p n hp
    dsimp only [term]
    rw [extMap, exteriorPower.map_apply_ιMulti]
    have hfun : (y ∘ baseVec S) = baseVec (σ_sub S) ∘ Γ := by
      funext t
      simp only [Function.comp_apply, baseVec]
      have hmod_lt : (t.1 % p + 1) % p < p := Nat.mod_lt _ hp
      have hdiv : (Γ t).1 / p = t.1 / p := add_mul_right_div hp hmod_lt
      have hmod : (Γ t).1 % p = (t.1 % p + 1) % p := add_mul_right_mod hmod_lt
      have hpow_step : y * (y ^ (t.1 % p)) = y ^ ((t.1 % p + 1) % p) := by
        rw [← pow_succ']
        by_cases hwrap : t.1 % p + 1 = p
        · rw [hwrap, Nat.mod_self, pow_zero, hy]
        · have hlt : t.1 % p + 1 < p := by have := Nat.mod_lt t.1 hp; omega
          rw [Nat.mod_eq_of_lt hlt]
      have hidx : (⟨(Γ t).1 / p, (Nat.div_lt_iff_lt_mul hp).mpr (Γ t).2⟩ : Fin n) =
          ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ := Fin.ext hdiv
      rw [hidx]
      simp only [hdiv, hmod]
      by_cases hdi : t.1 / p = i.1
      · simp only [hdi, ↓reduceIte]
        have hmem_iff : (⟨(t.1 % p + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ σ_sub S ↔
            (⟨t.1 % p, Nat.mod_lt t.1 hp⟩ : Fin p) ∈ S := by
          have hγ_eq : γ ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ = ⟨(t.1 % p + 1) % p, Nat.mod_lt _ hp⟩ := rfl
          rw [← hγ_eq]
          simp [σ_sub]
        by_cases hS : (⟨t.1 % p, Nat.mod_lt t.1 hp⟩ : Fin p) ∈ S
        · have hS' := hmem_iff.mpr hS
          simp only [hS, hS', ↓reduceIte, ← Module.End.mul_apply, hpow_step]
        · have hS' : ¬ (⟨(t.1 % p + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ σ_sub S :=
            fun h ↦ hS (hmem_iff.mp h)
          simp only [hS, hS', ↓reduceIte, ← Module.End.mul_apply, hpow_step]
      · simp only [hdi, ↓reduceIte, ← Module.End.mul_apply, hpow_step]
    rw [hfun, (exteriorPower.ιMulti (ZMod p) (n * p)).map_perm, blockShiftPerm_sign p n hp hp_odd,
      one_smul]
  have hy_term_pow : ∀ (k : ℕ) (S : Finset (Fin p)),
      (extMap (n * p) y ^ k) (term S) = term ((σ_sub ^ k) S) := by
    intro k S
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Equiv.Perm.mul_apply, ih, hy_term]
  have hProper_closed : ∀ S ∈ Proper, σ_sub S ∈ Proper := by
    intro S hS
    simp only [Proper, Finset.mem_erase, Finset.mem_univ, and_true] at hS ⊢
    refine ⟨fun h ↦ hS.1 ?_, fun h ↦ hS.2 ?_⟩
    · ext x
      have hx : γ x ∈ σ_sub S := by rw [h]; exact Finset.mem_univ _
      simpa [σ_sub] using hx
    · ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have : γ x ∈ (∅ : Finset (Fin p)) := by rw [← h]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      exact Finset.notMem_empty _ this
  have hProper_free : ∀ S ∈ Proper, ∀ t : Fin p, 0 < t.1 → (σ_sub ^ t.1) S ≠ S := by
    intro S hS t ht hfix
    have hcop : Nat.Coprime t.1 p :=
      ((hp_prime.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt ht t.2)).symm
    have hbez : ∃ a : ℕ, (a * t.1) % p = 1 := by
      have hg := Nat.gcd_eq_gcd_ab t.1 p
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      let a_int : ℤ := Nat.gcdA t.1 p
      have hp_int : (p : ℤ) > 0 := by exact_mod_cast hp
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
          Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp_prime.one_lt)]
      exact_mod_cast hmod
    obtain ⟨a, ha⟩ := hbez
    have hstab : ∀ k : ℕ, (σ_sub ^ (k * t.1)) S = S := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hfix, ih]
    have hfix1 : σ_sub S = S := by
      have h1 := hstab a
      have hmod : σ_sub ^ (a * t.1) = σ_sub ^ ((a * t.1) % p) := by
        conv_lhs => rw [← Nat.div_add_mod (a * t.1) p]
        rw [pow_add, pow_mul, hσ_sub_p, one_pow, one_mul]
      rwa [hmod, ha, pow_one] at h1
    simp only [Proper, Finset.mem_erase, Finset.mem_univ, and_true] at hS
    obtain ⟨a₀, ha₀⟩ : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS.2
    apply hS.1
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hiter : ∀ k : ℕ, (γ ^ k) a₀ ∈ S := by
      intro k
      have hSk : (σ_sub ^ k) S = S := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix1]
      rw [← hSk, hσ_sub_pow]
      exact Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩
    let d := (x.1 + p - a₀.1) % p
    have hreach : (γ ^ d) a₀ = x := by
      apply Fin.ext
      rw [cycPerm_pow]
      have hd : (a₀.1 + d) % p = x.1 := by
        dsimp [d]
        rw [Nat.add_mod_mod, show a₀.1 + (x.1 + p - a₀.1) = x.1 + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
      exact hd
    rw [← hreach]
    exact hiter d
  -- Step 4: Partition `Proper` into `σ_sub`-orbits and sum `term` along each orbit.
  let rel : Setoid {S : Finset (Fin p) // S ∈ Proper} :=
    { r := fun S₁ S₂ ↦ ∃ k : ℕ, (σ_sub ^ k) S₁.1 = S₂.1
      iseqv :=
        { refl := fun S ↦ ⟨0, by simp⟩
          symm := fun {S₁ S₂} ⟨k, hk⟩ ↦ ⟨p - k % p, by
            have hmod : σ_sub ^ k = σ_sub ^ (k % p) := by
              conv_lhs => rw [← Nat.div_add_mod k p]
              rw [pow_add, pow_mul, hσ_sub_p, one_pow, one_mul]
            rw [← hk, hmod, ← Equiv.Perm.mul_apply, ← pow_add,
              Nat.sub_add_cancel (le_of_lt (Nat.mod_lt k hp)), hσ_sub_p]; rfl⟩
          trans := fun {S₁ S₂ S₃} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦
            ⟨k₂ + k₁, by rw [pow_add, Equiv.Perm.mul_apply, h₁, h₂]⟩ } }
  let _ : DecidableRel rel.r := fun _ _ ↦ Classical.propDecidable _
  let Orb := Quotient rel
  let _ : Fintype Orb := Quotient.fintype rel
  let _ : DecidableEq Orb := Classical.decEq _
  let rep : Orb → {S : Finset (Fin p) // S ∈ Proper} := fun o ↦ Quotient.out o
  have hrep_mk : ∀ o : Orb, Quotient.mk rel (rep o) = o := fun o ↦ Quotient.out_eq o
  have hProper_pow : ∀ (k : ℕ) (S : Finset (Fin p)), S ∈ Proper → (σ_sub ^ k) S ∈ Proper := by
    intro k S hS
    induction k with
    | zero => simpa using hS
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hProper_closed _ ih
  -- Bijection `Orb × Fin p ≃ {S // S ∈ Proper}` sending `(o, t) ↦ (σ_sub ^ t) (rep o)`.
  let orbFun : Orb × Fin p → {S : Finset (Fin p) // S ∈ Proper} :=
    fun x ↦ ⟨(σ_sub ^ x.2.1) (rep x.1).1, hProper_pow x.2.1 _ (rep x.1).2⟩
  have horb_bij : Function.Bijective orbFun := by
    refine ⟨fun ⟨o₁, t₁⟩ ⟨o₂, t₂⟩ hEq ↦ ?_, ?_⟩
    · have hval : (σ_sub ^ t₁.1) (rep o₁).1 = (σ_sub ^ t₂.1) (rep o₂).1 := congrArg Subtype.val hEq
      have ho : o₁ = o₂ := by
        rw [← hrep_mk o₁, ← hrep_mk o₂]
        have h1 : Quotient.mk rel (rep o₁) = Quotient.mk rel (orbFun (o₁, t₁)) :=
          Quotient.sound ⟨t₁.1, rfl⟩
        have h2 : Quotient.mk rel (rep o₂) = Quotient.mk rel (orbFun (o₂, t₂)) :=
          Quotient.sound ⟨t₂.1, rfl⟩
        rw [h1, h2, hEq]
      subst ho
      refine Prod.ext rfl ?_
      by_contra hne
      have hvne : t₁.1 ≠ t₂.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · have hsub : (σ_sub ^ (t₂.1 - t₁.1)) (rep o₁).1 = (rep o₁).1 := by
          have := congrArg (σ_sub ^ t₁.1).symm hval
          rw [Equiv.symm_apply_apply] at this
          have hd : t₂.1 = t₁.1 + (t₂.1 - t₁.1) := by omega
          rw [hd, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at this
          exact this.symm
        exact hProper_free (rep o₁).1 (rep o₁).2 ⟨t₂.1 - t₁.1, by omega⟩ (by dsimp; omega) hsub
      · have hsub : (σ_sub ^ (t₁.1 - t₂.1)) (rep o₁).1 = (rep o₁).1 := by
          have := congrArg (σ_sub ^ t₂.1).symm hval
          rw [Equiv.symm_apply_apply] at this
          have hd : t₁.1 = t₂.1 + (t₁.1 - t₂.1) := by omega
          rw [hd, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at this
          exact this
        exact hProper_free (rep o₁).1 (rep o₁).2 ⟨t₁.1 - t₂.1, by omega⟩ (by dsimp; omega) hsub
    · intro S
      let o := Quotient.mk rel S
      obtain ⟨k, hk⟩ := Quotient.exact ((hrep_mk o).trans rfl)
      refine ⟨(o, ⟨k % p, Nat.mod_lt k hp⟩), Subtype.ext ?_⟩
      change (σ_sub ^ (k % p)) (rep o).1 = S.1
      rw [← hk]
      conv_rhs => rw [← Nat.div_add_mod k p]
      rw [pow_add, pow_mul, hσ_sub_p, one_pow, one_mul]
  let orbEquiv := Equiv.ofBijective orbFun horb_bij
  rw [hdiff_eq]
  refine ⟨∑ o : Orb, term (rep o).1, ?_⟩
  have htr : ((extMap (n * p) y - 1) ^ (p - 1)) =
      ∑ t : Fin p, extMap (n * p) y ^ t.1 := by
    have h1 := sum_pow_eq_sub_one_pow_pred (K := ZMod p) p 1 (extMap (n * p) y)
    rw [Fin.sum_univ_eq_sum_range, pow_one] at h1
    rw [Fin.sum_univ_eq_sum_range]
    exact h1.symm
  rw [htr, LinearMap.coe_sum, Finset.sum_apply]
  have hL : ∑ t : Fin p, (extMap (n * p) y ^ t.1) (∑ o : Orb, term (rep o).1) =
      ∑ x : Orb × Fin p, term (orbEquiv x).1 := by
    simp only [map_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    exact hy_term_pow t.1 (rep o).1
  rw [hL, Fintype.sum_equiv orbEquiv (fun x ↦ term (orbEquiv x).1) (fun S ↦ term S.1)
    (fun _ ↦ rfl), Finset.sum_coe_sort]

/-- Homogeneity of `normWedge` over `ZMod p`: scaling block `i` by `c : ZMod p` multiplies by
`c ^ p = c`. -/
private theorem normWedge_update_smul {M : Type*} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) M] (y : Module.End (ZMod p) M) (n : ℕ) (w : Fin n → M) (i : Fin n)
    (c : ZMod p) (u : M) :
    normWedge p y n (Function.update w i (c • u)) =
      c • normWedge p y n (Function.update w i u) := by
  have hp_prime : p.Prime := Fact.out
  have hp : 0 < p := hp_prime.pos
  let g : Fin (n * p) → M := fun t ↦
    (y ^ (t.1 % p)) (Function.update w i u ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)
  have hscale : ∀ (A : Finset (Fin p)),
      exteriorPower.ιMulti (ZMod p) (n * p) (fun t ↦
        if t.1 / p = i.1 ∧ ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ A then c • g t else g t) =
      c ^ A.card • exteriorPower.ιMulti (ZMod p) (n * p) g := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      let t₀ : Fin (n * p) := ⟨i.1 * p + a.1, by
        have hle : (i.1 + 1) * p ≤ n * p := Nat.mul_le_mul_right p i.2
        rw [add_mul, one_mul] at hle; omega⟩
      have ht₀_div : t₀.1 / p = i.1 := add_mul_right_div hp a.2
      have ht₀_mod : t₀.1 % p = a.1 := add_mul_right_mod a.2
      let fA : Fin (n * p) → M := fun t ↦
        if t.1 / p = i.1 ∧ ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ A then c • g t else g t
      have hupd : (fun t ↦
          if t.1 / p = i.1 ∧ ⟨t.1 % p, Nat.mod_lt t.1 hp⟩ ∈ insert a A then c • g t else g t) =
          Function.update fA t₀ (c • g t₀) := by
        funext t
        by_cases ht : t = t₀
        · subst ht; simp [Function.update_self, ht₀_div, ht₀_mod]
        · rw [Function.update_of_ne ht]
          dsimp only [fA]
          by_cases h1 : t.1 / p = i.1
          · have hne_a : (⟨t.1 % p, Nat.mod_lt t.1 hp⟩ : Fin p) ≠ a := fun heq ↦
              ht (fin_mul_eq_of_div_mod (h1.trans ht₀_div.symm)
                ((congrArg Fin.val heq).trans ht₀_mod.symm))
            simp only [h1, true_and, Finset.mem_insert, hne_a, false_or]
          · simp only [h1, false_and, ↓reduceIte]
      have hupd_base : Function.update fA t₀ (g t₀) = fA := by
        funext t
        by_cases ht : t = t₀
        · subst ht; simp [Function.update_self, fA, ht₀_div, ht₀_mod, ha]
        · rw [Function.update_of_ne ht]
      rw [hupd, (exteriorPower.ιMulti (ZMod p) (n * p)).map_update_smul, hupd_base, ih, smul_smul,
        Finset.card_insert_of_notMem ha, pow_succ']
  have hcp : c ^ p = c := by
    rw [← ZMod.natCast_zmod_val c]
    induction c.val with
    | zero => simp [zero_pow hp.ne']
    | succ k ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
  have hfull := hscale Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, hcp] at hfull
  change exteriorPower.ιMulti (ZMod p) (n * p) _ = c • exteriorPower.ιMulti (ZMod p) (n * p) g
  rw [← hfull]
  congr 1
  funext t
  by_cases hdiv : t.1 / p = i.1
  · have hidx : (⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ : Fin n) = i := Fin.ext hdiv
    simp [g, hdiv, map_smul]
  · have hidx : (⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩ : Fin n) ≠ i :=
      fun h ↦ hdiv (congrArg Fin.val h)
    simp [g, hdiv, Function.update_of_ne hidx]

/-- Annihilation of trace-zero elements: if `∑ j : Fin p, (y ^ j.1) δ = 0`, then
`normWedge p y n (Function.update w i δ) = 0`. -/
private theorem normWedge_update_zero_sum {M : Type*} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) M] (y : Module.End (ZMod p) M) (n : ℕ) (w : Fin n → M) (i : Fin n)
    (δ : M) (hδ : ∑ j : Fin p, (y ^ j.1) δ = 0) :
    normWedge p y n (Function.update w i δ) = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : Fin (n * p) → M := fun t ↦
    (y ^ (t.1 % p)) (Function.update w i δ ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t.2⟩)
  let t₀ : Fin (n * p) := ⟨i.1 * p, by
    have hle : (i.1 + 1) * p ≤ n * p := Nat.mul_le_mul_right p i.2
    rw [add_mul, one_mul] at hle; omega⟩
  have ht₀_div : t₀.1 / p = i.1 := by
    dsimp [t₀]; exact Nat.mul_div_cancel i.1 hp
  have ht₀_mod : t₀.1 % p = 0 := by
    dsimp [t₀]; exact Nat.mul_mod_left i.1 p
  have hδ0 : δ = - ∑ j ∈ Finset.univ.erase (⟨0, hp⟩ : Fin p), (y ^ j.1) δ := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin p)) (fun j ↦ (y ^ j.1) δ)
      (Finset.mem_univ (⟨0, hp⟩ : Fin p))
    rw [hδ, pow_zero, Module.End.one_apply] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hf_upd : f = Function.update f t₀
      (- ∑ j ∈ Finset.univ.erase (⟨0, hp⟩ : Fin p), (y ^ j.1) δ) := by
    funext t
    by_cases ht : t = t₀
    · subst ht
      rw [Function.update_self]
      dsimp only [f]
      have hidx : (⟨t₀.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t₀.2⟩ : Fin n) = i :=
        Fin.ext ht₀_div
      rw [ht₀_mod, hidx, Function.update_self, pow_zero, Module.End.one_apply]
      exact hδ0
    · rw [Function.update_of_ne ht]
  rw [normWedge]
  change exteriorPower.ιMulti (ZMod p) (n * p) f = 0
  rw [hf_upd, (exteriorPower.ιMulti (ZMod p) (n * p)).map_update_neg,
    (exteriorPower.ιMulti (ZMod p) (n * p)).map_update_sum]
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  let t₁ : Fin (n * p) := ⟨i.1 * p + j.1, by
    have hle : (i.1 + 1) * p ≤ n * p := Nat.mul_le_mul_right p i.2
    rw [add_mul, one_mul] at hle; omega⟩
  have hne : t₀ ≠ t₁ := by
    intro h; have := congrArg Fin.val h; dsimp [t₀, t₁] at this; omega
  refine (exteriorPower.ιMulti (ZMod p) (n * p)).map_eq_zero_of_eq _ (i := t₀) (j := t₁) ?_ hne
  rw [Function.update_self, Function.update_of_ne hne.symm]
  dsimp only [f]
  have ht₁_div : t₁.1 / p = i.1 := add_mul_right_div hp j.2
  have ht₁_mod : t₁.1 % p = j.1 := add_mul_right_mod j.2
  have hidx : (⟨t₁.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t₁.2⟩ : Fin n) = i := Fin.ext ht₁_div
  rw [ht₁_mod, hidx, Function.update_self]

/-- Alternating property of `normWedge`: repeating any coordinate kills `normWedge`. -/
private theorem normWedge_eq_zero_of_eq {M : Type*} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) M] (y : Module.End (ZMod p) M) (n : ℕ) (w : Fin n → M) {i j : Fin n}
    (hw : w i = w j) (hij : i ≠ j) :
    normWedge p y n w = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let t₁ : Fin (n * p) := ⟨i.1 * p, by
    have hle : (i.1 + 1) * p ≤ n * p := Nat.mul_le_mul_right p i.2
    rw [add_mul, one_mul] at hle; omega⟩
  let t₂ : Fin (n * p) := ⟨j.1 * p, by
    have hle : (j.1 + 1) * p ≤ n * p := Nat.mul_le_mul_right p j.2
    rw [add_mul, one_mul] at hle; omega⟩
  have hne : t₁ ≠ t₂ := by
    intro h; apply hij; apply Fin.ext
    have := congrArg Fin.val h; dsimp [t₁, t₂] at this
    exact Nat.eq_of_mul_eq_mul_right hp this
  refine (exteriorPower.ιMulti (ZMod p) (n * p)).map_eq_zero_of_eq _ (i := t₁) (j := t₂) ?_ hne
  have hdiv1 : (⟨t₁.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t₁.2⟩ : Fin n) = i :=
    Fin.ext (Nat.mul_div_cancel i.1 hp)
  have hdiv2 : (⟨t₂.1 / p, (Nat.div_lt_iff_lt_mul hp).mpr t₂.2⟩ : Fin n) = j :=
    Fin.ext (Nat.mul_div_cancel j.1 hp)
  have hmod1 : t₁.1 % p = 0 := Nat.mul_mod_left i.1 p
  have hmod2 : t₂.1 % p = 0 := Nat.mul_mod_left j.1 p
  simp only [hdiv1, hdiv2, hmod1, hmod2, pow_zero, Module.End.one_apply, hw]

/-- `range ((extMap r y - 1) ^ (p - 1)) ≤ ker (extMap r y - 1) ⊓ range (extMap r y - 1)`
whenever `y ^ p = 1`. -/
private theorem range_tr_le_bottomLayerDen {M : Type*} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) M] (y : Module.End (ZMod p) M) (hy : y ^ p = 1) (r : ℕ) :
    LinearMap.range ((extMap r y - 1) ^ (p - 1)) ≤
      LinearMap.ker (extMap r y - 1) ⊓ LinearMap.range (extMap r y - 1) := by
  have hp : p.Prime := Fact.out
  have hpow : (extMap r y - 1) ^ p = 0 := by
    have h1 := sub_one_pow_prime_pow (K := ZMod p) p (extMap r y) 1
    rw [pow_one, extMap_pow, hy] at h1
    have hmap1 : extMap r (1 : Module.End (ZMod p) M) = 1 := by
      rw [extMap, Module.End.one_eq_id, exteriorPower.map_id]; rfl
    rw [hmap1, sub_self] at h1
    exact h1
  rintro _ ⟨z, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hp.one_le, hpow, LinearMap.zero_apply]
  · refine ⟨((extMap r y - 1) ^ (p - 2)) z, ?_⟩
    rw [← Module.End.mul_apply, ← pow_succ', show p - 2 + 1 = p - 1 by have := hp.two_le; omega]

/-- The lifted norm-wedge homomorphism
`normWedgeLift : ⋀^n M →ₗ BottomLayer (extMap (n * p) y - 1) 1` over `ZMod p`
(`results/half-spin-oddp-k1-proof.md` Lemma 4, `919926f`). -/
noncomputable def normWedgeLift {M : Type*} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
    (hp_odd : Odd p) [Module (ZMod p) M] (y : Module.End (ZMod p) M) (hy : y ^ p = 1) (n : ℕ) :
    (⋀[ZMod p]^n M) →ₗ[ZMod p] BottomLayer (extMap (n * p) y - 1) 1 :=
  let D := extMap (n * p) y - 1
  have hker : ∀ w : Fin n → M, normWedge p y n w ∈ layerNum D 1 := fun w ↦
    ⟨by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
          extMap_normWedge_fixed p hp_odd y hy n w, sub_self],
      by rw [Nat.sub_self, pow_zero, Module.End.one_eq_id, LinearMap.range_id]; trivial⟩
  let altMap : AlternatingMap (ZMod p) M (BottomLayer D 1) (Fin n) :=
    { toFun := fun w ↦ Submodule.Quotient.mk ⟨normWedge p y n w, hker w⟩
      map_update_add' := @fun dec w i u v ↦ by
        cases Subsingleton.elim dec (instDecidableEqFin n)
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        change normWedge p y n (Function.update w i (u + v)) -
          (normWedge p y n (Function.update w i u) + normWedge p y n (Function.update w i v)) ∈
          LinearMap.ker D ⊓ LinearMap.range (D ^ 1)
        rw [← sub_sub, pow_one]
        exact range_tr_le_bottomLayerDen p y hy (n * p)
          (normWedge_update_add_mem_range_tr p hp_odd y hy n w i u v)
      map_update_smul' := @fun dec w i c u ↦ by
        cases Subsingleton.elim dec (instDecidableEqFin n)
        rw [← Submodule.Quotient.mk_smul]
        congr 1
        apply Subtype.ext
        simpa using normWedge_update_smul p y n w i c u
      map_eq_zero_of_eq' := fun w {i j} hw hij ↦ by
        rw [Submodule.Quotient.mk_eq_zero]
        change normWedge p y n w ∈ LinearMap.ker D ⊓ LinearMap.range (D ^ 1)
        rw [normWedge_eq_zero_of_eq p y n w hw hij]
        exact Submodule.zero_mem _ }
  exteriorPower.alternatingMapLinearEquiv altMap

theorem normWedgeLift_ιMulti {M : Type*} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
    (hp_odd : Odd p) [Module (ZMod p) M] (y : Module.End (ZMod p) M) (hy : y ^ p = 1)
    (n : ℕ) (w : Fin n → M) :
    normWedgeLift p hp_odd y hy n (exteriorPower.ιMulti (ZMod p) n w) =
      Submodule.Quotient.mk ⟨normWedge p y n w,
        ⟨by
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
            extMap_normWedge_fixed p hp_odd y hy n w, sub_self],
         by rw [Nat.sub_self, pow_zero, Module.End.one_eq_id, LinearMap.range_id]; trivial⟩⟩ := by
  simp [normWedgeLift, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

/-- Naturality of `normWedgeLift` under any `y`-equivariant linear map `f : M →ₗ N`. -/
private theorem normWedgeLift_naturality {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) [Module (ZMod p) M] [Module (ZMod p) N]
    (yM : Module.End (ZMod p) M) (hyM : yM ^ p = 1)
    (yN : Module.End (ZMod p) N) (hyN : yN ^ p = 1)
    (f : M →ₗ[ZMod p] N) (hf : ∀ v, f (yM v) = yN (f v)) (n : ℕ) (z : ⋀[ZMod p]^n M) :
    have hD : ∀ u, exteriorPower.map (n * p) f ((extMap (n * p) yM - 1) u) =
        (extMap (n * p) yN - 1) (exteriorPower.map (n * p) f u) := fun u ↦ by
      have hcomm : (exteriorPower.map (n * p) f).comp (extMap (n * p) yM) =
          (extMap (n * p) yN).comp (exteriorPower.map (n * p) f) := by
        rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]
        congr 1; exact LinearMap.ext hf
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
      congr 1
      exact LinearMap.congr_fun hcomm u
    bottomLayerHom (extMap (n * p) yM - 1) (extMap (n * p) yN - 1)
        (exteriorPower.map (n * p) f) hD 1 (normWedgeLift p hp_odd yM hyM n z) =
      normWedgeLift p hp_odd yN hyN n (exteriorPower.map n f z) := by
  intro hD
  have hlin : (bottomLayerHom (extMap (n * p) yM - 1) (extMap (n * p) yN - 1)
      (exteriorPower.map (n * p) f) hD 1).comp (normWedgeLift p hp_odd yM hyM n) =
      (normWedgeLift p hp_odd yN hyN n).comp (exteriorPower.map n f) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      exteriorPower.map_apply_ιMulti, normWedgeLift_ιMulti, bottomLayerHom_mkQ]
    congr 1
    apply Subtype.ext
    dsimp only [normWedge]
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext t
    have hf_pow : ∀ (k : ℕ) (v : M), f ((yM ^ k) v) = (yN ^ k) (f v) := by
      intro k v; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hf, ih]
    exact hf_pow (t.1 % p) _
  exact LinearMap.congr_fun hlin z

private theorem bottomLayerMap_normWedgeLift {M : Type*} [AddCommGroup M] (p : ℕ) [Fact p.Prime]
    (hp_odd : Odd p) [Module (ZMod p) M] (y x : Module.End (ZMod p) M) (hy : y ^ p = 1)
    (hxy : ∀ v, x (y v) = y (x v)) (n : ℕ)
    (hcomm : Commute (extMap (n * p) y - 1) (extMap (n * p) x)) (z : ⋀[ZMod p]^n M) :
    bottomLayerMap (extMap (n * p) y - 1) (extMap (n * p) x) hcomm 1
        (normWedgeLift p hp_odd y hy n z) =
      normWedgeLift p hp_odd y hy n (extMap n x z) := by
  exact normWedgeLift_naturality p hp_odd y hy y hy x hxy n z

/-- Modifying each coordinate of `w` by an element with zero `∑_j y^j`-trace leaves
`normWedgeLift` unchanged. -/
private theorem normWedgeLift_eq_of_sub_zero_sum {M : Type*} [AddCommGroup M]
    (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) [Module (ZMod p) M]
    (y : Module.End (ZMod p) M) (hy : y ^ p = 1) (n : ℕ) (w₁ w₂ : Fin n → M)
    (hdiff : ∀ i : Fin n, ∑ j : Fin p, (y ^ j.1) (w₁ i - w₂ i) = 0) :
    normWedgeLift p hp_odd y hy n (exteriorPower.ιMulti (ZMod p) n w₁) =
      normWedgeLift p hp_odd y hy n (exteriorPower.ιMulti (ZMod p) n w₂) := by
  have hstep : ∀ (w : Fin n → M) (i : Fin n) (δ : M), (∑ j : Fin p, (y ^ j.1) δ = 0) →
      normWedgeLift p hp_odd y hy n
          (exteriorPower.ιMulti (ZMod p) n (Function.update w i (w i + δ))) =
      normWedgeLift p hp_odd y hy n (exteriorPower.ιMulti (ZMod p) n w) := by
    intro w i δ hδ
    rw [(exteriorPower.ιMulti (ZMod p) n).map_update_add, map_add, Function.update_eq_self]
    have hkill : normWedgeLift p hp_odd y hy n
        (exteriorPower.ιMulti (ZMod p) n (Function.update w i δ)) = 0 := by
      rw [normWedgeLift_ιMulti, Submodule.Quotient.mk_eq_zero]
      change normWedge p y n (Function.update w i δ) ∈
        LinearMap.ker (extMap (n * p) y - 1) ⊓ LinearMap.range ((extMap (n * p) y - 1) ^ 1)
      rw [normWedge_update_zero_sum p y n w i δ hδ]
      exact Submodule.zero_mem _
    rw [hkill, add_zero]
  have hind : ∀ (r : ℕ), r ≤ n →
      normWedgeLift p hp_odd y hy n (exteriorPower.ιMulti (ZMod p) n
        (fun i ↦ if i.1 < r then w₁ i else w₂ i)) =
      normWedgeLift p hp_odd y hy n (exteriorPower.ιMulti (ZMod p) n w₂) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      let idx : Fin n := ⟨r, hr⟩
      let cur : Fin n → M := fun i ↦ if i.1 < r then w₁ i else w₂ i
      have hcur_idx : cur idx = w₂ idx := by
        have hnot : ¬ idx.1 < r := by dsimp [idx]; omega
        simp [cur, hnot]
      have hupd : (fun i : Fin n ↦ if i.1 < r + 1 then w₁ i else w₂ i) =
          Function.update cur idx (cur idx + (w₁ idx - w₂ idx)) := by
        funext i
        by_cases hi : i = idx
        · subst hi
          have hlt : idx.1 < r + 1 := by dsimp [idx]; omega
          simp [Function.update_self, hcur_idx, hlt]
        · rw [Function.update_of_ne hi]
          have hne : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
          have hiff : i.1 < r + 1 ↔ i.1 < r := by omega
          simp [cur, hiff]
      rw [hupd, hstep cur idx (w₁ idx - w₂ idx) (hdiff idx), ih (by omega)]
  have hfinal := hind n le_rfl
  have heq : (fun i : Fin n ↦ if i.1 < n then w₁ i else w₂ i) = w₁ := by
    funext i; simp [i.2]
  rwa [heq] at hfinal

/-- Abstract intertwining of `normWedgeLift ∘ ⋀^n sec` with `bottomLayerMap` when `sec` commutes
with the action up to `∑_{j < p} y^j`-trace-zero errors. -/
theorem normWedgeLift_comp_equivariant {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) [Module (ZMod p) M] [Module (ZMod p) N]
    (yN xN : Module.End (ZMod p) N) (hyN : yN ^ p = 1) (hxyN : ∀ v, xN (yN v) = yN (xN v))
    (xM : Module.End (ZMod p) M) (sec : M →ₗ[ZMod p] N)
    (hsec_tr : ∀ u : M, ∑ j : Fin p, (yN ^ j.1) (sec (xM u) - xN (sec u)) = 0)
    (n : ℕ) (hcomm : Commute (extMap (n * p) yN - 1) (extMap (n * p) xN))
    (z : ⋀[ZMod p]^n M) :
    normWedgeLift p hp_odd yN hyN n (exteriorPower.map n sec (extMap n xM z)) =
      bottomLayerMap (extMap (n * p) yN - 1) (extMap (n * p) xN) hcomm 1
        (normWedgeLift p hp_odd yN hyN n (exteriorPower.map n sec z)) := by
  have hlin :
      ((normWedgeLift p hp_odd yN hyN n).comp (exteriorPower.map n sec)).comp (extMap n xM) =
      (bottomLayerMap (extMap (n * p) yN - 1) (extMap (n * p) xN) hcomm 1).comp
        ((normWedgeLift p hp_odd yN hyN n).comp (exteriorPower.map n sec)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply]
    rw [bottomLayerMap_normWedgeLift p hp_odd yN xN hyN hxyN n hcomm]
    dsimp only [extMap]
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
    exact normWedgeLift_eq_of_sub_zero_sum p hp_odd yN hyN n
      (sec ∘ xM ∘ w) (xN ∘ sec ∘ w) (fun i ↦ hsec_tr (w i))
  exact LinearMap.congr_fun hlin z

/-- **Lemma 3** (`results/half-spin-oddp-k1-proof.md` §3.3, `919926f`): the norm-wedge map
`Θ : ⋀^n (ZMod m → ZMod p) →ₗ BottomLayer DV_{np} 1` is injective. -/
private theorem k1_lemma3_inj (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ)
    (secV : (ZMod (p ^ (k - 1)) → ZMod p) →ₗ[ZMod p] (ZMod (p ^ k) → ZMod p))
    (hsecV_single : ∀ a : ZMod (p ^ (k - 1)),
      secV (Pi.single a 1) = Pi.single (a.val : ZMod (p ^ k)) 1)
    (hyV : (cycOp (ZMod p) (p ^ k) ^ (p ^ (k - 1))) ^ p = 1) :
    Function.Injective
      ((normWedgeLift p hp_odd (cycOp (ZMod p) (p ^ k) ^ (p ^ (k - 1))) hyV n).comp
        (exteriorPower.map n secV)) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let q := p ^ k
  let m := p ^ (k - 1)
  have hm : 1 ≤ m := pow_pos hp.pos (k - 1)
  have hqm : q = m * p := by dsimp [q, m]; rw [← pow_succ, Nat.sub_add_cancel hk]
  let V := ZMod q → ZMod p
  let Lm := ZMod m → ZMod p
  let yV : Module.End (ZMod p) V := cycOp (ZMod p) q ^ m
  let r := n * p
  let DV_r := extMap r yV - 1
  let Θ : (⋀[ZMod p]^n Lm) →ₗ[ZMod p] BottomLayer DV_r 1 :=
    (normWedgeLift p hp_odd yV hyV n).comp (exteriorPower.map n secV)
  let _ : LinearOrder (ZMod m) := LinearOrder.lift' ZMod.val (ZMod.val_injective m)
  let _ : LinearOrder (ZMod q) := LinearOrder.lift' ZMod.val (ZMod.val_injective q)
  let bm := (Pi.basisFun (ZMod p) (ZMod m)).exteriorPower n
  let bq := (Pi.basisFun (ZMod p) (ZMod q)).exteriorPower r
  let σy : Equiv.Perm (ZMod q) := Equiv.addRight (m : ZMod q)
  have hyV_perm : yV = permOp (ZMod p) σy := by
    refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
    change (cycOp (ZMod p) q ^ m) v g = v (σy.symm g)
    rw [cycOp_pow_apply]
    simp [σy, sub_eq_add_neg]
  have hσy_pow : ∀ (t : ℕ) (g : ZMod q), (σy ^ t) g = g + (t : ZMod q) * (m : ZMod q) := by
    intro t g; induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [σy, Nat.cast_succ, add_mul, add_assoc]
  have hσy_p : σy ^ p = 1 := by
    ext g; rw [hσy_pow, ← Nat.cast_mul, mul_comm, ← hqm, ZMod.natCast_self, add_zero]
    rfl
  let liftMap : ZMod m × Fin p → ZMod q := fun x ↦ ((x.1.val + x.2.1 * m : ℕ) : ZMod q)
  have hlift_lt : ∀ x : ZMod m × Fin p, x.1.val + x.2.1 * m < q := fun ⟨a, j⟩ ↦ by
    dsimp only
    have ha : a.val < m := a.val_lt
    have hj : j.1 + 1 ≤ p := j.2
    have h1 : (j.1 + 1) * m ≤ p * m := Nat.mul_le_mul_right m hj
    rw [add_mul, one_mul] at h1
    rw [hqm, mul_comm m p]; omega
  have hlift_inj : Function.Injective liftMap := by
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ hEq
    have hval := congrArg ZMod.val hEq
    dsimp only [liftMap] at hval
    rw [ZMod.val_natCast_of_lt (hlift_lt (a₁, j₁)),
      ZMod.val_natCast_of_lt (hlift_lt (a₂, j₂))] at hval
    have ha : a₁.val = a₂.val := by
      have hmod := congrArg (· % m) hval
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt a₁.val_lt, Nat.mod_eq_of_lt a₂.val_lt] at hmod
      exact hmod
    have hj : j₁.1 = j₂.1 := by
      have hdiv := congrArg (· / m) hval
      rw [Nat.add_mul_div_right _ _ hm, Nat.add_mul_div_right _ _ hm,
        Nat.div_eq_of_lt a₁.val_lt, Nat.div_eq_of_lt a₂.val_lt, zero_add, zero_add] at hdiv
      exact hdiv
    exact Prod.ext (by rw [← ZMod.natCast_zmod_val a₁, ← ZMod.natCast_zmod_val a₂, ha])
      (Fin.ext hj)
  let liftEmb : ZMod m × Fin p ↪ ZMod q := ⟨liftMap, hlift_inj⟩
  let preimg (A : Set.powersetCard (ZMod m) n) : Set.powersetCard (ZMod q) r :=
    ⟨(A.1 ×ˢ (Finset.univ : Finset (Fin p))).map liftEmb, by
      change ((A.1 ×ˢ (Finset.univ : Finset (Fin p))).map liftEmb).card = n * p
      rw [Finset.card_map, Finset.card_product, A.2, Finset.card_univ, Fintype.card_fin]⟩
  have hpreimg_inj : Function.Injective preimg := by
    intro A₁ A₂ hEq
    apply Subtype.ext
    ext a
    have hiff := iff_of_eq (congrArg (fun S : Set.powersetCard (ZMod q) r ↦
      liftMap (a, ⟨0, hp.pos⟩) ∈ (S : Finset (ZMod q))) hEq)
    simp only [preimg, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
      liftEmb, Function.Embedding.coeFn_mk] at hiff
    constructor
    · intro ha
      obtain ⟨⟨a', j'⟩, ha', hlm⟩ := hiff.mp ⟨(a, ⟨0, hp.pos⟩), ha, rfl⟩
      have := congrArg Prod.fst (hlift_inj hlm)
      dsimp at this; rwa [← this]
    · intro ha
      obtain ⟨⟨a', j'⟩, ha', hlm⟩ := hiff.mpr ⟨(a, ⟨0, hp.pos⟩), ha, rfl⟩
      have := congrArg Prod.fst (hlift_inj hlm)
      dsimp at this; rwa [← this]
  have hlift_step : ∀ (a : ZMod m) (j : Fin p),
      σy (liftMap (a, j)) = liftMap (a, cycPerm p hp.pos j) := by
    intro a j
    change ((a.val + j.1 * m : ℕ) : ZMod q) + (m : ZMod q) =
      ((a.val + ((j.1 + 1) % p) * m : ℕ) : ZMod q)
    rw [← Nat.cast_add]
    by_cases hj : j.1 + 1 = p
    · rw [hj, Nat.mod_self, zero_mul, add_zero]
      have hpm : j.1 * m + m = m * p := by
        have h1 : (j.1 + 1) * m = p * m := congrArg (· * m) hj
        rw [add_mul, one_mul] at h1
        linarith
      have hEq : a.val + j.1 * m + m = a.val + q := by rw [hqm, ← hpm]; omega
      rw [hEq, Nat.cast_add, ZMod.natCast_self, add_zero]
    · have hlt : j.1 + 1 < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      congr 1; rw [add_mul, one_mul]; omega
  have hpreimg_stab : ∀ A, mapSubsetEquiv r σy (preimg A) = preimg A := by
    intro A
    apply Subtype.ext
    ext g
    simp only [mapSubsetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply,
      preimg, Finset.mem_product, Finset.mem_univ, and_true, liftEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨⟨a, j⟩, ha, rfl⟩, rfl⟩
      exact ⟨(a, cycPerm p hp.pos j), ha, (hlift_step a j).symm⟩
    · rintro ⟨⟨a, j⟩, ha, rfl⟩
      refine ⟨liftMap (a, (cycPerm p hp.pos).symm j),
        ⟨(a, (cycPerm p hp.pos).symm j), ha, rfl⟩, ?_⟩
      rw [hlift_step, Equiv.apply_symm_apply]
  -- Coordinate functional `φ_S` vanishes on `range DV_r` for any `σy`-stable `S`.
  have hφ_kill : ∀ S : Set.powersetCard (ZMod q) r, mapSubsetEquiv r σy S = S →
      ∀ z : ⋀[ZMod p]^r V, bq.repr (DV_r z) S = 0 := by
    intro S hS z
    let ψ : (⋀[ZMod p]^r V) →ₗ[ZMod p] ZMod p :=
      ((Finsupp.lapply S).comp bq.repr.toLinearMap).comp DV_r
    suffices hψ : ψ = 0 from LinearMap.congr_fun hψ z
    apply bq.ext
    intro T
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      LinearMap.zero_apply, DV_r, LinearMap.sub_apply, Module.End.one_apply, map_sub, hyV_perm]
    obtain ⟨π, hπ_eq, hπ⟩ := extMap_permOp_basis (K := ZMod p) r σy T
    rw [show extMap r (permOp (ZMod p) σy) (bq T) =
        (Equiv.Perm.sign π : ZMod p) • bq (mapSubsetEquiv r σy T) from hπ,
      map_smul, Finsupp.smul_apply, smul_eq_mul, bq.repr_self, bq.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hTS : T = S
    · subst hTS
      have hπ_eq' : ∀ i, σy (Set.powersetCard.ofFinEmbEquiv.symm T i) =
          Set.powersetCard.ofFinEmbEquiv.symm T (π i) := fun i ↦ by
        rw [hπ_eq i]; congr 2
      rw [hS]
      have hπp : π ^ p = 1 := by
        refine Equiv.ext fun i ↦ ?_
        apply (Set.powersetCard.ofFinEmbEquiv.symm T).injective
        have hiter : ∀ (t : ℕ) (j : Fin r),
            (σy ^ t) (Set.powersetCard.ofFinEmbEquiv.symm T j) =
              Set.powersetCard.ofFinEmbEquiv.symm T ((π ^ t) j) := by
          intro t; induction t with
          | zero => intro j; simp
          | succ t ih =>
            intro j
            rw [pow_succ', Equiv.Perm.mul_apply, ih, hπ_eq', ← Equiv.Perm.mul_apply, ← pow_succ']
        rw [← hiter p i, hσy_p]; simp
      have hsp : (Equiv.Perm.sign π) ^ p = 1 := by rw [← map_pow, hπp, map_one]
      have hs1 : Equiv.Perm.sign π = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
        · exact h
        · rw [h, hp_odd.neg_one_pow] at hsp
          exact absurd (congrArg Units.val hsp) (by decide)
      simp [hs1]
    · have hne : mapSubsetEquiv r σy T ≠ S := by
        intro h; apply hTS; exact (mapSubsetEquiv r σy).injective (h.trans hS.symm)
      simp [hTS, hne]
  -- Descended functional `φBar A : BottomLayer DV_r 1 →ₗ ZMod p` for each `A`.
  let φBar (A : Set.powersetCard (ZMod m) n) : BottomLayer DV_r 1 →ₗ[ZMod p] ZMod p :=
    Submodule.liftQ (layerDen DV_r 1)
      (((Finsupp.lapply (preimg A)).comp bq.repr.toLinearMap).comp (layerNum DV_r 1).subtype)
      (by
        rintro v hv
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
          Finsupp.lapply_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
        obtain ⟨w₀, hw₀⟩ := hv.2
        rw [pow_one] at hw₀
        have hv1 : v.1 = DV_r w₀ := hw₀.symm
        rw [hv1]
        exact hφ_kill (preimg A) (hpreimg_stab A) w₀)
  -- On a basis element `bm B`, `normWedge` evaluates to `± bq (preimg B)`.
  have hΘ_basis : ∀ B : Set.powersetCard (ZMod m) n, ∃ (π : Equiv.Perm (Fin r)),
      normWedge p yV n (secV ∘ (Pi.basisFun (ZMod p) (ZMod m) ∘
        Set.powersetCard.ofFinEmbEquiv.symm B)) =
        (Equiv.Perm.sign π : ZMod p) • bq (preimg B) := by
    intro B
    let fB : Fin n ↪o ZMod m := Set.powersetCard.ofFinEmbEquiv.symm B
    let g_raw : Fin r → ZMod q := fun t ↦
      liftMap (fB ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩,
        ⟨t.1 % p, Nat.mod_lt t.1 hp.pos⟩)
    have hg_raw_inj : Function.Injective g_raw := by
      intro t₁ t₂ hEq
      have hp' := hlift_inj hEq
      have h1 : t₁.1 / p = t₂.1 / p := congrArg Fin.val (fB.injective (congrArg Prod.fst hp'))
      have h2 : t₁.1 % p = t₂.1 % p := congrArg Fin.val (congrArg Prod.snd hp')
      exact fin_mul_eq_of_div_mod h1 h2
    have hg_raw_mem : ∀ t : Fin r, g_raw t ∈ (preimg B : Finset (ZMod q)) := fun t ↦ by
      simp only [preimg, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
        liftEmb, Function.Embedding.coeFn_mk]
      refine ⟨(fB ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩,
        ⟨t.1 % p, Nat.mod_lt t.1 hp.pos⟩), ?_, rfl⟩
      have hfn := congrArg (fun f : Fin n ↪o ZMod m ↦
          f ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩)
        (Set.powersetCard.ofFinEmbEquiv_symm_apply B)
      rw [show fB _ = B.1.orderEmbOfFin B.2 _ from hfn]
      exact Finset.orderEmbOfFin_mem B.1 B.2 _
    let S := preimg B
    let fS : Fin r ↪o ZMod q := Set.powersetCard.ofFinEmbEquiv.symm S
    let fπ : Fin r → Fin r := fun t ↦ (S.1.orderIsoOfFin S.2).symm ⟨g_raw t, hg_raw_mem t⟩
    have hfπ_inj : Function.Injective fπ := fun t₁ t₂ h ↦ by
      have h1 := congrArg (fun k ↦ (S.1.orderIsoOfFin S.2 k).1) h
      simp only [fπ, OrderIso.apply_symm_apply] at h1
      exact hg_raw_inj h1
    let π : Equiv.Perm (Fin r) := Equiv.ofBijective fπ (Finite.injective_iff_bijective.mp hfπ_inj)
    have hπ_eq : ∀ t : Fin r, g_raw t = fS (π t) := fun t ↦ by
      have h1 : fS (π t) = (S.1.orderIsoOfFin S.2 (π t) : ZMod q) := by
        have hfn := congrArg (fun f : Fin r ↪o ZMod q ↦ f (π t))
          (Set.powersetCard.ofFinEmbEquiv_symm_apply S)
        rw [show fS (π t) = S.1.orderEmbOfFin S.2 (π t) from hfn]
        exact (Finset.coe_orderIsoOfFin_apply S.1 S.2 (π t)).symm
      rw [h1]
      change g_raw t =
        (S.1.orderIsoOfFin S.2 ((S.1.orderIsoOfFin S.2).symm ⟨g_raw t, hg_raw_mem t⟩) : ZMod q)
      rw [OrderIso.apply_symm_apply]
    refine ⟨π, ?_⟩
    rw [normWedge]
    have hvec : (fun t : Fin r ↦
        (yV ^ (t.1 % p)) ((secV ∘ (Pi.basisFun (ZMod p) (ZMod m) ∘ fB))
          ⟨t.1 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr t.2⟩)) =
        (Pi.basisFun (ZMod p) (ZMod q) ∘ fS) ∘ π := by
      funext t
      simp only [Function.comp_apply, Pi.basisFun_apply, hsecV_single,
        show yV = cycOp (ZMod p) q ^ m from rfl, ← pow_mul]
      rw [cycOp_pow_single, ← hπ_eq t]
      congr 1
      dsimp only [g_raw, liftMap]
      push_cast; ring
    have hbq_eq : bq (preimg B) =
        exteriorPower.ιMulti (ZMod p) r (Pi.basisFun (ZMod p) (ZMod q) ∘ fS) := by
      dsimp only [bq, fS]
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rw [hvec, (exteriorPower.ιMulti (ZMod p) r).map_perm, Units.smul_def,
      ← Int.cast_smul_eq_zsmul (ZMod p), hbq_eq]
  -- Evaluate `φBar A (Θ (bm B))`.
  have hφΘ : ∀ A B, φBar A (Θ (bm B)) =
      bq.repr (normWedge p yV n (secV ∘ (Pi.basisFun (ZMod p) (ZMod m) ∘
        Set.powersetCard.ofFinEmbEquiv.symm B))) (preimg A) := fun A B ↦ by
    have hbm_eq : bm B = exteriorPower.ιMulti (ZMod p) n
        (Pi.basisFun (ZMod p) (ZMod m) ∘ Set.powersetCard.ofFinEmbEquiv.symm B) := by
      dsimp only [bm]
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    change φBar A (normWedgeLift p hp_odd yV hyV n (exteriorPower.map n secV (bm B))) = _
    rw [hbm_eq, exteriorPower.map_apply_ιMulti, normWedgeLift_ιMulti]
    rfl
  -- Conclude injectivity of `Θ`!
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hz_sum : z = ∑ B : Set.powersetCard (ZMod m) n, bm.repr z B • bm B := (bm.sum_repr z).symm
  have hcoeff : ∀ A, bm.repr z A = 0 := by
    intro A
    have h0 : φBar A (Θ z) = 0 := by rw [hz, map_zero]
    conv_lhs at h0 => rw [hz_sum]
    simp only [map_sum, map_smul, hφΘ] at h0
    rw [Finset.sum_eq_single A] at h0
    · obtain ⟨π, hπ⟩ := hΘ_basis A
      rw [hπ, map_smul, Finsupp.smul_apply, bq.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, smul_eq_mul, mul_one] at h0
      have hsign_ne : (Equiv.Perm.sign π : ZMod p) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> simp
      exact (mul_eq_zero.mp h0).resolve_right hsign_ne
    · intro B _ hBA
      obtain ⟨π, hπ⟩ := hΘ_basis B
      rw [hπ, map_smul, Finsupp.smul_apply, bq.repr_self,
        Finsupp.single_eq_of_ne (fun h ↦ hBA (hpreimg_inj h.symm)), smul_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ A) h
  rw [hz_sum]
  exact Finset.sum_eq_zero fun B _ ↦ by rw [hcoeff B, zero_smul]

/-- **Kouwenhoven `(K1)` over `ZMod p`** (`results/half-spin-oddp-k1-proof.md` §§3.3–3.5, `919926f`,
independently refereed in `results/half-spin-oddp-k1-check.md`, `a60ee1e`). -/
private theorem kouwenhoven_K1_zmod (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    let q := p ^ k
    let m := p ^ (k - 1)
    (∀ s, m < s → s ≠ q → blockCount (extMap (n * p) (augIdealOp (ZMod p) q)) s = 0) ∧
    (∀ s, 1 ≤ s → s ≤ m →
      blockCount (extMap (n * p) (augIdealOp (ZMod p) q)) s =
        blockCount (extMap n (augIdealOp (ZMod p) m)) s) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let q := p ^ k
  let m := p ^ (k - 1)
  have hm : 1 ≤ m := pow_pos hp.pos (k - 1)
  have hqm : q = m * p := by dsimp [q, m]; rw [← pow_succ, Nat.sub_add_cancel hk]
  let V := ZMod q → ZMod p
  let I := augIdeal (ZMod p) q
  let Lm := ZMod m → ZMod p
  let Im := augIdeal (ZMod p) m
  let xV : Module.End (ZMod p) V := cycOp (ZMod p) q
  let yV : Module.End (ZMod p) V := xV ^ m
  let xI : Module.End (ZMod p) I := augIdealOp (ZMod p) q
  let yI : Module.End (ZMod p) I := xI ^ m
  let xm : Module.End (ZMod p) Lm := cycOp (ZMod p) m
  let xIm : Module.End (ZMod p) Im := augIdealOp (ZMod p) m
  have hyV : yV ^ p = 1 := by
    rw [show yV = xV ^ m from rfl, ← pow_mul, ← hqm, cycOp_pow_eq_one q]
  have hxI_val : ∀ (t : ℕ) (u : I), ((xI ^ t) u).1 = (xV ^ t) u.1 := by
    intro t u; induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change xV ((xI ^ t) u).1 = _; rw [ih]
  have hyI : yI ^ p = 1 := by
    refine LinearMap.ext fun u ↦ Subtype.ext ?_
    rw [show yI = xI ^ m from rfl, ← pow_mul, ← hqm, hxI_val q u, cycOp_pow_eq_one q,
      Module.End.one_apply, Module.End.one_apply]
  have hy_sub : ∀ u : I, I.subtype (yI u) = yV (I.subtype u) := fun u ↦ hxI_val m u
  -- Linear section `secV : Lm →ₗ V` sending `e_a ↦ e_{(a.val : ZMod q)}`, restricting to `secI`.
  let secV : Lm →ₗ[ZMod p] V :=
    (Pi.basisFun (ZMod p) (ZMod m)).constr (ZMod p) fun a ↦ Pi.single (a.val : ZMod q) 1
  have hsecV_single : ∀ a : ZMod m, secV (Pi.single a 1) = Pi.single (a.val : ZMod q) 1 := by
    intro a
    rw [← Pi.basisFun_apply (ZMod p) (ZMod m) a]
    exact Basis.constr_basis (Pi.basisFun (ZMod p) (ZMod m)) (ZMod p) _ a
  have hsecV_aug : ∀ w : Lm, augForm (ZMod p) q (secV w) = augForm (ZMod p) m w := by
    intro w
    have hw : w = ∑ a : ZMod m, w a • Pi.single a (1 : ZMod p) := by
      funext x; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    simp [hsecV_single, augForm]
  let secI : Im →ₗ[ZMod p] I :=
    LinearMap.codRestrict I (secV.comp Im.subtype) fun u ↦ by
      change augForm (ZMod p) q (secV u.1) = 0
      rw [hsecV_aug]
      exact u.2
  have hsec_comm : ∀ u : Im, I.subtype (secI u) = secV (Im.subtype u) := fun _ ↦ rfl
  -- Define `Θ : ⋀^n Lm →ₗ BottomLayer DV_{np} 1` and `νBarExt : ⋀^n Im →ₗ BottomLayer DI_{np} 1`.
  let r := n * p
  let DV_r := extMap r yV - 1
  let DI_r := extMap r yI - 1
  let Θ : (⋀[ZMod p]^n Lm) →ₗ[ZMod p] BottomLayer DV_r 1 :=
    (normWedgeLift p hp_odd yV hyV n).comp (exteriorPower.map n secV)
  let νBarExt : (⋀[ZMod p]^n Im) →ₗ[ZMod p] BottomLayer DI_r 1 :=
    (normWedgeLift p hp_odd yI hyI n).comp (exteriorPower.map n secI)
  have hΘ_inj : Function.Injective Θ :=
    k1_lemma3_inj p hp_odd k hk n secV hsecV_single hyV
  -- Lemma 5(a): `ι_* ∘ νBarExt = Θ ∘ j_*`, hence `νBarExt` is injective!
  have hν_inj : Function.Injective νBarExt := by
    have hD : ∀ u, exteriorPower.map r I.subtype (DI_r u) =
        DV_r (exteriorPower.map r I.subtype u) := fun u ↦ by
      have hcomm : (exteriorPower.map r I.subtype).comp (extMap r yI) =
          (extMap r yV).comp (exteriorPower.map r I.subtype) := by
        rw [extMap, extMap, ← exteriorPower.map_comp, ← exteriorPower.map_comp]
        congr 1; exact LinearMap.ext hy_sub
      simp only [DI_r, DV_r, LinearMap.sub_apply, Module.End.one_apply, map_sub]
      congr 1; exact LinearMap.congr_fun hcomm u
    have hcomp : (bottomLayerHom DI_r DV_r (exteriorPower.map r I.subtype) hD 1).comp νBarExt =
        Θ.comp (exteriorPower.map n Im.subtype) := by
      refine LinearMap.ext fun z ↦ ?_
      dsimp only [LinearMap.comp_apply, νBarExt, Θ]
      rw [normWedgeLift_naturality p hp_odd yI hyI yV hyV I.subtype hy_sub n]
      congr 1
      have hmap : (exteriorPower.map n I.subtype).comp (exteriorPower.map n secI) =
          (exteriorPower.map n secV).comp (exteriorPower.map n Im.subtype) := by
        rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
        rfl
      exact LinearMap.congr_fun hmap z
    have hj_inj : Function.Injective (exteriorPower.map n Im.subtype) := by
      obtain ⟨ρ, hρ⟩ := Im.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype Im)
      have hleft : (exteriorPower.map n ρ).comp (exteriorPower.map n Im.subtype) =
          LinearMap.id := by
        rw [← exteriorPower.map_comp, hρ, exteriorPower.map_id]
      exact Function.LeftInverse.injective (g := exteriorPower.map n ρ) fun x ↦
        LinearMap.congr_fun hleft x
    intro z₁ z₂ hEq
    apply hj_inj
    apply hΘ_inj
    have := congrArg (bottomLayerHom DI_r DV_r (exteriorPower.map r I.subtype) hD 1) hEq
    simpa only [← LinearMap.comp_apply, hcomp] using this
  -- Lemma 5(b): `νBarExt` is bijective by Lemma 1 dimension match.
  obtain ⟨hL1_other, hL1_one⟩ := k1_lemma1 (K := ZMod p) p hp_odd k hk n
  have hfin_eq : finrank (ZMod p) (⋀[ZMod p]^n Im) = finrank (ZMod p) (BottomLayer DI_r 1) := by
    have hdimIm : finrank (ZMod p) Im = m - 1 := by
      have h1 := (augIdealEquiv (ZMod p) p (k - 1)).symm.finrank_eq
      simpa [finrank_fin_fun] using h1
    rw [exteriorPower.finrank_eq, hdimIm]
    have hbl := finrank_bottomLayer_eq_blockCount (K := ZMod p) (u := extMap r yI) (c := 1) le_rfl
    rw [hbl, show extMap r yI = extMap r xI ^ m from (extMap_pow r xI m).symm, hL1_one]
  let νEquiv : (⋀[ZMod p]^n Im) ≃ₗ[ZMod p] BottomLayer DI_r 1 :=
    LinearEquiv.ofBijective νBarExt
      ⟨hν_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hν_inj⟩
  -- Lemma 4(a) + (c): `νEquiv` intertwines `extMap n xIm` with `bottomLayerMap DI_r (extMap r xI)`.
  have hDI_eq : extMap r xI ^ m - 1 = DI_r := by
    dsimp only [DI_r, yI]; rw [extMap_pow]
  have hcomm_I : Commute DI_r (extMap r xI) := by
    rw [← hDI_eq]; exact commute_pow_sub_one (extMap r xI) m
  have hsec_x_tr : ∀ u : Im, ∑ j : Fin p, (yI ^ j.1) (secI (xIm u) - xI (secI u)) = 0 := by
    intro u
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    have hterm : ∀ j : Fin p, ((yI ^ j.1) (secI (xIm u) - xI (secI u))).1 =
        (yV ^ j.1) (secV (xm u.1) - xV (secV u.1)) := fun j ↦ by
      rw [show yI = xI ^ m from rfl, ← pow_mul, hxI_val, Submodule.coe_sub,
        show (secI (xIm u)).1 = secV (xm u.1) from rfl,
        show (xI (secI u)).1 = xV (secV u.1) from rfl, pow_mul]
    simp only [hterm]
    -- Check `secV (xm w) - xV (secV w) ∈ range (yV - 1)` for every `w : Lm`!
    have hrange : ∀ w : Lm, ∃ z : V, secV (xm w) - xV (secV w) = (yV - 1) z := by
      intro w
      have hw : w = ∑ a : ZMod m, w a • Pi.single a (1 : ZMod p) := by
        funext x; simp [Finset.sum_apply, Pi.single_apply]
      have hbasis : ∀ a : ZMod m, ∃ z : V,
          secV (xm (Pi.single a 1)) - xV (secV (Pi.single a 1)) = (yV - 1) z := by
        intro a
        rw [cycOp_single, hsecV_single, hsecV_single, cycOp_single]
        have ha_lt : a.val < m := a.val_lt
        by_cases hwrap : a.val + 1 = m
        · have ha1 : (a + 1).val = 0 := by
            have h1 : (a + 1 : ZMod m) = ((a.val + 1 : ℕ) : ZMod m) := by simp
            rw [h1, hwrap, ZMod.natCast_self, ZMod.val_zero]
          have hidx : ((a.val : ZMod q) + 1) = (m : ZMod q) :=
            calc ((a.val : ZMod q) + 1) = ((a.val + 1 : ℕ) : ZMod q) := by
                  rw [Nat.cast_add, Nat.cast_one]
              _ = (m : ZMod q) := by rw [hwrap]
          rw [ha1, Nat.cast_zero, hidx]
          refine ⟨- Pi.single (0 : ZMod q) (1 : ZMod p), ?_⟩
          rw [map_neg, LinearMap.sub_apply, Module.End.one_apply, show yV = xV ^ m from rfl,
            cycOp_pow_single, zero_add, neg_sub]
        · have ha1 : (a + 1).val = a.val + 1 := by
            have h1 : (a + 1 : ZMod m) = ((a.val + 1 : ℕ) : ZMod m) := by simp
            rw [h1, ZMod.val_natCast_of_lt (by omega)]
          rw [ha1, Nat.cast_add, Nat.cast_one, sub_self]
          exact ⟨0, (map_zero _).symm⟩
      choose zs hzs using hbasis
      refine ⟨∑ a : ZMod m, w a • zs a, ?_⟩
      conv_lhs => rw [hw]
      rw [map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, hzs a]
    obtain ⟨z, hz⟩ := hrange u.1
    rw [hz]
    have htr_y : (∑ j : Fin p, yV ^ j.1) = (yV - 1) ^ (p - 1) := by
      have h1 := sum_pow_eq_sub_one_pow_pred (K := ZMod p) p 1 yV
      rw [Fin.sum_univ_eq_sum_range, pow_one] at h1
      rw [Fin.sum_univ_eq_sum_range]
      exact h1
    have hsum_apply : (∑ j : Fin p, (yV ^ j.1) ((yV - 1) z)) =
        (∑ j : Fin p, yV ^ j.1) ((yV - 1) z) := by
      rw [LinearMap.coe_sum, Finset.sum_apply]
    rw [hsum_apply, htr_y, ← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hp.one_le]
    have hy0 : (yV - 1) ^ p = 0 := by
      have h1 := sub_one_pow_prime_pow (K := ZMod p) p yV 1
      rw [pow_one, hyV, sub_self] at h1; exact h1
    rw [hy0, LinearMap.zero_apply]
  have hν_map : ∀ z, νEquiv (extMap n xIm z) =
      bottomLayerMap DI_r (extMap r xI) hcomm_I 1 (νEquiv z) := fun z ↦ by
    have hxyI : ∀ v : I, xI (yI v) = yI (xI v) := fun v ↦ by
      dsimp only [yI]
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
    exact normWedgeLift_comp_equivariant p hp_odd yI xI hyI hxyI xIm secI hsec_x_tr n hcomm_I z
  -- Combine with Lemma 2 (`k1_lemma2`)!
  have hu_pow : (extMap r xI - 1) ^ q = 0 := by
    rw [sub_one_pow_prime_pow p _ k, extMap_pow]
    have hxIq : xI ^ q = 1 := by
      refine LinearMap.ext fun u ↦ Subtype.ext ?_
      rw [hxI_val q u, cycOp_pow_eq_one q, Module.End.one_apply, Module.End.one_apply]
    rw [hxIq, extMap, Module.End.one_eq_id, exteriorPower.map_id, Module.End.one_eq_id, sub_self]
  obtain ⟨hL2_zero, hL2_eq⟩ := k1_lemma2 (K := ZMod p) p hp_odd k hk (extMap r xI) hu_pow hL1_other
  refine ⟨hL2_zero, fun s hs1 hsm ↦ ?_⟩
  rw [hL2_eq s hs1 hsm]
  have hconj := blockCount_conj' (extMap n xIm) (bottomLayerMap DI_r (extMap r xI) hcomm_I 1)
    νEquiv hν_map s
  have hbc_eq : ∀ {D₁ D₂ : Module.End (ZMod p) (⋀[ZMod p]^r I)} (hD : D₁ = D₂)
      (h₁ : Commute D₁ (extMap r xI)) (h₂ : Commute D₂ (extMap r xI)),
      blockCount (bottomLayerMap D₁ (extMap r xI) h₁ 1) s =
        blockCount (bottomLayerMap D₂ (extMap r xI) h₂ 1) s := by
    rintro D₁ _ rfl _ _; rfl
  rw [hbc_eq hDI_eq _ hcomm_I]
  exact hconj.symm

/-- **Kouwenhoven's `(K1)` Theorem** (`results/half-spin-oddp-k1-proof.md` Thm. 1.1, `919926f`,
independently refereed in `results/half-spin-oddp-k1-check.md`, `a60ee1e`):
for every odd prime `p`, every field `K` of characteristic `p`, `k ≥ 1` (`q = p ^ k`,
`m = p ^ (k - 1)`), and every `n : ℕ`:
1. `blockCount (Λ^(np) J_{q - 1}) s = 0` for all `m < s` with `s ≠ q`,
2. `blockCount (Λ^(np) J_{q - 1}) s = blockCount (Λ^n J_{m - 1}) s` for all `1 ≤ s ≤ m`, and
3. `q * blockCount (Λ^(np) J_{q - 1}) q + C(m - 1, n) = C(q - 1, np)`. -/
theorem kouwenhoven_K1 {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    let q := p ^ k
    let m := p ^ (k - 1)
    (∀ s, m < s → s ≠ q →
      blockCount (extMap (n * p) (jordanBlock K (q - 1))) s = 0) ∧
    (∀ s, 1 ≤ s → s ≤ m →
      blockCount (extMap (n * p) (jordanBlock K (q - 1))) s =
        blockCount (extMap n (jordanBlock K (m - 1))) s) ∧
    q * blockCount (extMap (n * p) (jordanBlock K (q - 1))) q + Nat.choose (m - 1) n =
      Nat.choose (q - 1) (n * p) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  let m := p ^ (k - 1)
  have hm : 1 ≤ m := pow_pos hp.pos (k - 1)
  have hqm : q = m * p := by dsimp [q, m]; rw [← pow_succ, Nat.sub_add_cancel hk]
  have hm_lt_q : m < q := by
    rw [hqm]; exact lt_mul_of_one_lt_right hm hp.one_lt
  obtain ⟨hZ_zero, hZ_eq⟩ := kouwenhoven_K1_zmod p hp_odd k hk n
  have h1 : ∀ s, m < s → s ≠ q →
      blockCount (extMap (n * p) (jordanBlock K (q - 1))) s = 0 := fun s hms hsq ↦ by
    rw [blockCount_extMap_jordanBlock_eq_zmod p (q - 1) (n * p) s, ← blockCount_augIdealOp p k]
    exact hZ_zero s hms hsq
  have h2 : ∀ s, 1 ≤ s → s ≤ m →
      blockCount (extMap (n * p) (jordanBlock K (q - 1))) s =
        blockCount (extMap n (jordanBlock K (m - 1))) s := fun s hs1 hsm ↦ by
    rw [blockCount_extMap_jordanBlock_eq_zmod p (q - 1) (n * p) s,
      blockCount_extMap_jordanBlock_eq_zmod p (m - 1) n s,
      ← blockCount_augIdealOp p k, ← blockCount_augIdealOp p (k - 1)]
    exact hZ_eq s hs1 hsm
  refine ⟨h1, h2, ?_⟩
  -- Dimension identity from `rankSeq_eq_sum_blockCount_of_pow_eq_zero` at `k = 0`.
  have hpow_q : (extMap (n * p) (jordanBlock K (q - 1)) - 1) ^ q = 0 := by
    rw [sub_one_pow_prime_pow p _ k, extMap_pow]
    have hJq : jordanBlock K (q - 1) ^ q = 1 := by
      have h1' : (jordanBlock K (q - 1) - 1) ^ q = 0 := by
        rw [jordanBlock_sub_one]
        refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
        rw [shift_pow_apply]; simp [show ¬ i.1 + q < q - 1 by omega]
      rw [sub_one_pow_prime_pow p (jordanBlock K (q - 1)) k, sub_eq_zero] at h1'
      exact h1'
    rw [hJq, extMap, Module.End.one_eq_id, exteriorPower.map_id, Module.End.one_eq_id, sub_self]
  have hpow_m : (extMap n (jordanBlock K (m - 1)) - 1) ^ m = 0 := by
    rw [sub_one_pow_prime_pow p _ (k - 1), extMap_pow]
    have hJm : jordanBlock K (m - 1) ^ m = 1 := by
      have h1' : (jordanBlock K (m - 1) - 1) ^ m = 0 := by
        rw [jordanBlock_sub_one]
        refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
        rw [shift_pow_apply]; simp [show ¬ i.1 + m < m - 1 by omega]
      rw [sub_one_pow_prime_pow p (jordanBlock K (m - 1)) (k - 1), sub_eq_zero] at h1'
      exact h1'
    rw [hJm, extMap, Module.End.one_eq_id, exteriorPower.map_id, Module.End.one_eq_id, sub_self]
  have hdim_q := rankSeq_eq_sum_blockCount_of_pow_eq_zero hpow_q 0 (Nat.zero_le q)
  have hdim_m := rankSeq_eq_sum_blockCount_of_pow_eq_zero hpow_m 0 (Nat.zero_le m)
  rw [rankSeq, pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top,
    exteriorPower.finrank_eq, finrank_fin_fun] at hdim_q hdim_m
  simp only [Nat.sub_zero, zero_add] at hdim_q hdim_m
  change q * blockCount (extMap (n * p) (jordanBlock K (q - 1))) q + Nat.choose (m - 1) n =
    Nat.choose (q - 1) (n * p)
  rw [hdim_q, hdim_m]
  have hq_mem : q ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hq_mem]
  congr 1
  have hsub : Finset.Icc 1 m ⊆ (Finset.Icc 1 q).erase q := by
    intro s hs
    simp only [Finset.mem_Icc, Finset.mem_erase] at hs ⊢
    exact ⟨by omega, hs.1, by omega⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    rw [h2 s hs.1 hs.2]
  · intro s hs hnot
    simp only [Finset.mem_erase, Finset.mem_Icc] at hs hnot
    rw [h1 s (by omega) hs.1, mul_zero]

end K1Proof

/-! ### 5. Unconditional Parity Theorem 1 for `J_{p^k - 1}` and `J_{p^k + 1}` -/

section Theorem1

variable {K : Type*} [Field K]

/-- **Unconditional Theorem 1 (`J_{p^k - 1}`)** (`papers/oddp-parity-note/oddp-parity-note.md`
Thm. 1 / §4, `a392de0`, refereed via `(K1)` in `results/half-spin-oddp-k1-check.md`, `a60ee1e`):
for every odd prime `p`, every field `K` of characteristic `p`, and all `k r : ℕ`,
every non-`p`-divisible Jordan block of `Λ^r(J_{p^k - 1})` has size congruent to `r + 1 (mod 2)`. -/
theorem theorem1_sub_one (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) (k : ℕ) :
    ∀ r : ℕ, HasParity p (extMap r (jordanBlock K (p ^ k - 1))) ((r + 1 : ℕ) : ZMod 2) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    intro r c hndvd hbc
    by_cases hr0 : r = 0
    · subst hr0
      have hdim1 : finrank K (⋀[K]^0 (Fin (p ^ 0 - 1) → K)) = 1 := by
        rw [exteriorPower.finrank_eq]; simp
      rw [extMap_zero, blockCount_one, hdim1] at hbc
      have hc1 : c = 1 := by
        by_contra h; rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)] at hbc; exact hbc rfl
      subst hc1; simp
    · have hdim0 : finrank K (⋀[K]^r (Fin (p ^ 0 - 1) → K)) = 0 := by
        rw [exteriorPower.finrank_eq, finrank_fin_fun]
        simpa [pow_zero] using Nat.choose_eq_zero_of_lt (by omega : 0 < r)
      have _ : Subsingleton (⋀[K]^r (Fin (p ^ 0 - 1) → K)) := Module.finrank_zero_iff.mp hdim0
      exact absurd (blockCount_of_subsingleton _ c) hbc
  | succ k ih =>
    let q := p ^ (k + 1)
    let m := p ^ k
    have hq_odd : Odd q := hp_odd.pow
    have hq_dvd : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero k)
    have hq_pow : ∀ r : ℕ, (extMap r (jordanBlock K (q - 1)) - 1) ^ q = 0 := fun r ↦ by
      rw [sub_one_pow_prime_pow p _ (k + 1), extMap_pow]
      have hJq : jordanBlock K (q - 1) ^ q = 1 := by
        have h1 : (jordanBlock K (q - 1) - 1) ^ q = 0 := by
          rw [jordanBlock_sub_one]
          refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
          rw [shift_pow_apply]; simp [show ¬ i.1 + q < q - 1 by omega]
        rw [sub_one_pow_prime_pow p (jordanBlock K (q - 1)) (k + 1), sub_eq_zero] at h1
        exact h1
      rw [hJq, extMap, Module.End.one_eq_id, exteriorPower.map_id, Module.End.one_eq_id, sub_self]
    -- Inner induction on `a = r % p < p`, for fixed `n = r / p`.
    have hmod_ind : ∀ (n a : ℕ), a < p →
        HasParity p (extMap (n * p + a) (jordanBlock K (q - 1)))
          ((n * p + a + 1 : ℕ) : ZMod 2) := by
      intro n a
      induction a with
      | zero =>
        intro _ c hndvd hbc
        rw [add_zero] at hbc ⊢
        obtain ⟨hK1_zero, hK1_eq, _⟩ := kouwenhoven_K1 (K := K) p hp_odd (k + 1) (by omega) n
        rw [Nat.add_sub_cancel] at hK1_zero hK1_eq
        have hc_pos : 1 ≤ c := by
          by_contra hc0
          have : c = 0 := by omega
          subst this; exact hndvd (dvd_zero p)
        have hc_ne_q : c ≠ q := fun h ↦ hndvd (by rwa [h])
        have hc_le_m : c ≤ m := by
          by_contra hgt
          exact hbc (hK1_zero c (by dsimp [m] at *; omega) hc_ne_q)
        rw [hK1_eq c hc_pos hc_le_m] at hbc
        have hpar := ih n c hndvd hbc
        rw [hpar]
        obtain ⟨t, ht⟩ := hp_odd
        have hparity : (n * p + 1 : ℕ) % 2 = (n + 1 : ℕ) % 2 := by
          rw [ht]
          have hEq : n * (2 * t + 1) + 1 = 2 * (n * t) + (n + 1) := by ring
          rw [hEq, Nat.mul_add_mod]
        rw [← ZMod.natCast_mod (n + 1) 2, ← hparity, ZMod.natCast_mod]
      | succ a iha =>
        intro hap c hndvd hbc
        have hndvd_r : ¬ p ∣ (n * p + (a + 1)) := by
          rw [Nat.dvd_add_right (dvd_mul_left p n)]
          exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos a) hap
        have hc_pos : 1 ≤ c := by
          by_contra hc0
          have : c = 0 := by omega
          subst this; exact hndvd (dvd_zero p)
        have hc_lt_q : c < q := by
          have hc_le : c ≤ q := by
            by_contra hgt
            exact hbc (blockCount_eq_zero_of_sub_one_pow_eq_zero
              (hq_pow (n * p + (a + 1))) (by omega))
          have hc_ne : c ≠ q := fun h ↦ hndvd (by rwa [h])
          omega
        have hshift := heller_shift_extMap_jordanBlock_sub_one (K := K) p (k + 1)
          (n * p + (a + 1)) hndvd_r hc_pos hc_lt_q
        rw [show n * p + (a + 1) - 1 = n * p + a by omega] at hshift
        rw [hshift] at hbc
        have hndvd_qc : ¬ p ∣ (q - c) := by
          intro hdvd
          apply hndvd
          have hadd : (q - c) + c = q := Nat.sub_add_cancel hc_lt_q.le
          exact (Nat.dvd_add_right hdvd).mp (by rwa [hadd])
        have hpar := iha (by omega) (q - c) hndvd_qc hbc
        have hsum : ((q - c : ℕ) : ZMod 2) + (c : ZMod 2) = (q : ZMod 2) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hc_lt_q.le]
        have hq2 : (q : ZMod 2) = 1 := by
          obtain ⟨t, ht⟩ := hq_odd
          have h20 : (2 : ZMod 2) = 0 := rfl
          rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h20, zero_mul, zero_add, Nat.cast_one]
        rw [hpar, hq2] at hsum
        have h1 : (c : ZMod 2) = 1 - ((n * p + a + 1 : ℕ) : ZMod 2) := eq_sub_of_add_eq' hsum
        rw [h1]
        have h2 : ((n * p + (a + 1) + 1 : ℕ) : ZMod 2) =
            ((n * p + a + 1 : ℕ) : ZMod 2) + 1 := by
          rw [show n * p + (a + 1) + 1 = (n * p + a + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
        rw [h2]
        have hneg : ∀ x : ZMod 2, (1 : ZMod 2) - x = x + 1 := by decide
        exact hneg _
    intro r
    have hdiv : (r / p) * p + r % p = r := by rw [mul_comm]; exact Nat.div_add_mod r p
    have h := hmod_ind (r / p) (r % p) (Nat.mod_lt r hp.pos)
    rwa [hdiv] at h

/-- **Unconditional Theorem 1 (`J_{p^k + 1}`)** (`papers/oddp-parity-note/oddp-parity-note.md`
Thm. 1 / §4, `a392de0`, unconditionally via `kouwenhoven_K2` + `theorem1_sub_one`):
for every odd prime `p`, every field `K` of characteristic `p`, and every `k r : ℕ`,
every non-`p`-divisible Jordan block of `Λ^r(J_{p^k + 1})` has size congruent to `r + 1 (mod 2)`. -/
theorem theorem1_add_one (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (k r : ℕ) :
    HasParity p (extMap r (jordanBlock K (p ^ k + 1))) ((r + 1 : ℕ) : ZMod 2) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [pow_zero]
    intro c _ hbc
    rcases r with _ | _ | _ | r
    · have hdim : finrank K (⋀[K]^0 (Fin 2 → K)) = 1 := by
        rw [exteriorPower.finrank_eq]; simp
      rw [extMap_zero, blockCount_one, hdim] at hbc
      have hc1 : c = 1 := by by_contra hne; simp [hne] at hbc
      subst hc1; decide
    · rw [blockCount_conj' (extMap 1 (jordanBlock K 2)) (jordanBlock K 2)
        (exteriorPower.oneEquiv K (Fin 2 → K))
        (fun x ↦ by
          have hlin : (exteriorPower.oneEquiv K (Fin 2 → K)).toLinearMap.comp
              (extMap 1 (jordanBlock K 2)) =
              (jordanBlock K 2).comp (exteriorPower.oneEquiv K (Fin 2 → K)).toLinearMap := by
            apply exteriorPower.linearMap_ext
            ext f
            simp [extMap, exteriorPower.oneEquiv]
          exact LinearMap.congr_fun hlin x) c,
        blockCount_jordanBlock K (by decide : 0 < 2) c] at hbc
      have hc2 : c = 2 := by by_contra hne; simp [hne] at hbc
      subst hc2; decide
    · have hdim : finrank K (⋀[K]^2 (Fin 2 → K)) = 1 := by
        rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
      have hunip : IsUnipotent (extMap 2 (jordanBlock K 2)) :=
        isUnipotent_extMap p (isUnipotent_jordanBlock K 2) 2
      have hpos : 1 ≤ c := by
        by_contra hc0
        have : c = 0 := by omega
        subst this; simp [blockCount] at hbc
      have hle : c ≤ 1 := by
        by_contra hgt
        exact hbc (blockCount_eq_zero_of_isUnipotent hunip (by rw [hdim]; omega))
      have hc1 : c = 1 := by omega
      subst hc1; decide
    · have hdim : finrank K (⋀[K]^(r + 3) (Fin 2 → K)) = 0 := by
        rw [exteriorPower.finrank_eq, Module.finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)]
      have _ : Subsingleton (⋀[K]^(r + 3) (Fin 2 → K)) := Module.finrank_zero_iff.mp hdim
      exact absurd (blockCount_of_subsingleton _ c) hbc
  · let q := p ^ k
    have hq_odd : Odd q := hp_odd.pow
    have hq_dvd : p ∣ q := dvd_pow_self p hk0
    obtain ⟨hgt, hhi, hlo, _⟩ := kouwenhoven_K2 (K := K) p k r
    intro c hndvd hbc
    have hc_pos : 1 ≤ c := by
      by_contra hc0
      have : c = 0 := by omega
      subst this; exact hndvd (dvd_zero p)
    have hc_le : c ≤ 2 * q := by
      by_contra h
      exact hbc (hgt c (by omega))
    have hc_ne_q : c ≠ q := fun h ↦ hndvd (by rwa [h])
    have hc_ne_2q : c ≠ 2 * q := fun h ↦ hndvd (by rw [h]; exact dvd_mul_of_dvd_right hq_dvd 2)
    by_cases hlt : c < q
    · have heq := hlo c hc_pos hlt
      have hne : blockCount (extMap r (jordanBlock K (p ^ k - 1))) c ≠ 0 ∨
          (2 ≤ r ∧ blockCount (extMap (r - 2) (jordanBlock K (p ^ k - 1))) c ≠ 0) := by
        by_cases hr2 : 2 ≤ r
        · simp only [hr2, ↓reduceIte] at heq
          by_contra hnot
          push Not at hnot
          have h1 := hnot.1
          have h2 := hnot.2 hr2
          omega
        · simp only [hr2, ↓reduceIte, add_zero] at heq
          left; omega
      rcases hne with h1 | ⟨hr2, h2⟩
      · exact theorem1_sub_one p hp_odd k r c hndvd h1
      · have hpar := theorem1_sub_one p hp_odd k (r - 2) c hndvd h2
        rw [hpar]
        have hmod : (r - 2 + 1 : ℕ) % 2 = (r + 1 : ℕ) % 2 := by omega
        rw [← ZMod.natCast_mod (r - 2 + 1) 2, hmod, ZMod.natCast_mod]
    · let j := c - q
      have hj1 : 1 ≤ j := by dsimp [j]; omega
      have hjq : j ≤ q := by dsimp [j]; omega
      have hcj : q + j = c := by dsimp [j]; omega
      have hndvd_j : ¬ p ∣ j := by
        intro hdvd
        apply hndvd
        rw [← hcj]
        exact dvd_add hq_dvd hdvd
      have heq := hhi j hj1 hjq
      rw [hcj] at heq
      rw [heq] at hbc
      have hr1 : 1 ≤ r := by
        by_contra h
        simp only [h, ↓reduceIte] at hbc
        exact hbc rfl
      simp only [hr1, ↓reduceIte] at hbc
      have hpar := theorem1_sub_one p hp_odd k (r - 1) j hndvd_j hbc
      rw [← hcj, Nat.cast_add, hpar, Nat.sub_add_cancel hr1]
      have hq2 : (q : ZMod 2) = 1 := by
        obtain ⟨t, ht⟩ := hq_odd
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h20, zero_mul, zero_add, Nat.cast_one]
      rw [hq2, Nat.cast_add, Nat.cast_one, add_comm]

/-- Corollary of Theorem 1: on `J_{p^k - 1}`, `Λ^ev` has purely odd non-`p`-divisible blocks,
`Λ^odd` has purely even non-`p`-divisible blocks, and `Λ^ev ≢ Λ^odd (mod I_p)`. -/
theorem theorem1_sub_one_half_spin_sep (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (k : ℕ) :
    HasParity p (extEven (jordanBlock K (p ^ k - 1))) 1 ∧
    HasParity p (extOdd (jordanBlock K (p ^ k - 1))) 0 ∧
    ¬ SameModIp p (extEven (jordanBlock K (p ^ k - 1)))
      (extOdd (jordanBlock K (p ^ k - 1))) := by
  have hp : p.Prime := Fact.out
  have hEven : HasParity p (extEven (jordanBlock K (p ^ k - 1))) 1 := by
    intro c hndvd hbc
    rw [extEven, blockCount_piMap] at hbc
    obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbc
    have hpar := theorem1_sub_one p hp_odd k r.1.1 c hndvd hr_ne
    rw [hpar]
    obtain ⟨t, ht⟩ := r.2
    rw [ht, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have : ∀ x : ZMod 2, x + x + 1 = 1 := by decide
    exact this _
  have hOdd : HasParity p (extOdd (jordanBlock K (p ^ k - 1))) 0 := by
    intro c hndvd hbc
    rw [extOdd, blockCount_piMap] at hbc
    obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbc
    have hpar := theorem1_sub_one p hp_odd k r.1.1 c hndvd hr_ne
    rw [hpar]
    obtain ⟨t, ht⟩ := r.2
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [ht, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h20,
      zero_mul, zero_add]
    decide
  refine ⟨hEven, hOdd, fun hsame ↦ ?_⟩
  have hndvd1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp
  have hn1_even : blockCount (extEven (jordanBlock K (p ^ k - 1))) 1 ≠ 0 := by
    rw [extEven, blockCount_piMap]
    let r0 : {r : Fin (finrank K (Fin (p ^ k - 1) → K) + 1) // Even r.1} :=
      ⟨⟨0, Nat.zero_lt_succ _⟩, Even.zero⟩
    have h0 : blockCount (extMap 0 (jordanBlock K (p ^ k - 1))) 1 = 1 := by
      have hdim1 : finrank K (⋀[K]^0 (Fin (p ^ k - 1) → K)) = 1 := by
        rw [exteriorPower.finrank_eq]; simp
      rw [extMap_zero, blockCount_one, hdim1]; simp
    have hle : 1 ≤ ∑ r : {r : Fin (finrank K (Fin (p ^ k - 1) → K) + 1) // Even r.1},
        blockCount (extMap r.1.1 (jordanBlock K (p ^ k - 1))) 1 :=
      calc 1 = blockCount (extMap r0.1.1 (jordanBlock K (p ^ k - 1))) 1 := h0.symm
        _ ≤ ∑ r : {r : Fin (finrank K (Fin (p ^ k - 1) → K) + 1) // Even r.1},
              blockCount (extMap r.1.1 (jordanBlock K (p ^ k - 1))) 1 :=
          Finset.single_le_sum
            (f := fun r : {r : Fin (finrank K (Fin (p ^ k - 1) → K) + 1) // Even r.1} ↦
              blockCount (extMap r.1.1 (jordanBlock K (p ^ k - 1))) 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r0)
    omega
  have hn1_odd : blockCount (extOdd (jordanBlock K (p ^ k - 1))) 1 ≠ 0 := by
    rwa [← hsame 1 hndvd1]
  have h10 : (1 : ZMod 2) = 0 := by simpa using hOdd 1 hndvd1 hn1_odd
  exact one_ne_zero h10

/-- Corollary of Theorem 1: on `J_{p^k + 1}` (all `k : ℕ`), `Λ^ev` has purely odd
non-`p`-divisible blocks, `Λ^odd` has purely even non-`p`-divisible blocks, and
`Λ^ev ≢ Λ^odd (mod I_p)`. -/
theorem theorem1_add_one_half_spin_sep (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (k : ℕ) :
    HasParity p (extEven (jordanBlock K (p ^ k + 1))) 1 ∧
    HasParity p (extOdd (jordanBlock K (p ^ k + 1))) 0 ∧
    ¬ SameModIp p (extEven (jordanBlock K (p ^ k + 1)))
      (extOdd (jordanBlock K (p ^ k + 1))) := by
  have hp : p.Prime := Fact.out
  have hEven : HasParity p (extEven (jordanBlock K (p ^ k + 1))) 1 := by
    intro c hndvd hbc
    rw [extEven, blockCount_piMap] at hbc
    obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbc
    have hpar := theorem1_add_one p hp_odd k r.1.1 c hndvd hr_ne
    rw [hpar]
    obtain ⟨t, ht⟩ := r.2
    rw [ht, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have : ∀ x : ZMod 2, x + x + 1 = 1 := by decide
    exact this _
  have hOdd : HasParity p (extOdd (jordanBlock K (p ^ k + 1))) 0 := by
    intro c hndvd hbc
    rw [extOdd, blockCount_piMap] at hbc
    obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbc
    have hpar := theorem1_add_one p hp_odd k r.1.1 c hndvd hr_ne
    rw [hpar]
    obtain ⟨t, ht⟩ := r.2
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [ht, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h20,
      zero_mul, zero_add]
    decide
  refine ⟨hEven, hOdd, fun hsame ↦ ?_⟩
  have hndvd1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp
  have hn1_even : blockCount (extEven (jordanBlock K (p ^ k + 1))) 1 ≠ 0 := by
    rw [extEven, blockCount_piMap]
    let r0 : {r : Fin (finrank K (Fin (p ^ k + 1) → K) + 1) // Even r.1} :=
      ⟨⟨0, Nat.zero_lt_succ _⟩, Even.zero⟩
    have h0 : blockCount (extMap 0 (jordanBlock K (p ^ k + 1))) 1 = 1 := by
      have hdim1 : finrank K (⋀[K]^0 (Fin (p ^ k + 1) → K)) = 1 := by
        rw [exteriorPower.finrank_eq]; simp
      rw [extMap_zero, blockCount_one, hdim1]; simp
    have hle : 1 ≤ ∑ r : {r : Fin (finrank K (Fin (p ^ k + 1) → K) + 1) // Even r.1},
        blockCount (extMap r.1.1 (jordanBlock K (p ^ k + 1))) 1 :=
      calc 1 = blockCount (extMap r0.1.1 (jordanBlock K (p ^ k + 1))) 1 := h0.symm
        _ ≤ ∑ r : {r : Fin (finrank K (Fin (p ^ k + 1) → K) + 1) // Even r.1},
              blockCount (extMap r.1.1 (jordanBlock K (p ^ k + 1))) 1 :=
          Finset.single_le_sum
            (f := fun r : {r : Fin (finrank K (Fin (p ^ k + 1) → K) + 1) // Even r.1} ↦
              blockCount (extMap r.1.1 (jordanBlock K (p ^ k + 1))) 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r0)
    omega
  have hn1_odd : blockCount (extOdd (jordanBlock K (p ^ k + 1))) 1 ≠ 0 := by
    rwa [← hsame 1 hndvd1]
  have h10 : (1 : ZMod 2) = 0 := by simpa using hOdd 1 hndvd1 hn1_odd
  exact one_ne_zero h10

/-- **Characteristic-2 counterexample to `(K1)`** (`results/half-spin-oddp-k1-proof.md` §3.8,
`919926f`): over any field `K` of characteristic `2`, `Λ^2(J_3)` has a single Jordan block of
size `3` (strictly between `m = 2` and `q = 4`), so `(K1)` fails literally at `p = 2, k = 2, n = 1`
(both in block multiplicities and in dimension `3 ≠ 1 + 4 t`). -/
theorem k1_p2_counterexample [CharP K 2] :
    blockCount (extMap 2 (jordanBlock K 3)) 3 = 1 ∧
    (∀ t : ℕ, finrank K (⋀[K]^2 (Fin 3 → K)) ≠
      finrank K (⋀[K]^1 (Fin 1 → K)) + t * 4) := by
  let u := extMap 2 (jordanBlock K 3)
  have hdim : finrank K (⋀[K]^2 (Fin 3 → K)) = 3 := by
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
  have hdim1 : finrank K (⋀[K]^1 (Fin 1 → K)) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]; decide
  have hunip : IsUnipotent u := isUnipotent_extMap 2 (isUnipotent_jordanBlock K 3) 2
  let e0 : Fin 3 → K := Pi.single (M := fun _ : Fin 3 ↦ K) 0 1
  let e1 : Fin 3 → K := Pi.single (M := fun _ : Fin 3 ↦ K) 1 1
  let e2 : Fin 3 → K := Pi.single (M := fun _ : Fin 3 ↦ K) 2 1
  have hJ0 : jordanBlock K 3 e0 = e0 := by
    ext i; fin_cases i <;> simp [e0, jordanBlock, shift]
  have hJ1 : jordanBlock K 3 e1 = e1 + e0 := by
    ext i; fin_cases i <;> simp [e0, e1, jordanBlock, shift]
  have hJ2 : jordanBlock K 3 e2 = e2 + e1 := by
    ext i; fin_cases i <;> simp [e1, e2, jordanBlock, shift]
  let w01 : ⋀[K]^2 (Fin 3 → K) := exteriorPower.ιMulti K 2 ![e0, e1]
  let w02 : ⋀[K]^2 (Fin 3 → K) := exteriorPower.ιMulti K 2 ![e0, e2]
  let w12 : ⋀[K]^2 (Fin 3 → K) := exteriorPower.ιMulti K 2 ![e1, e2]
  have hu01 : (u - 1) w01 = 0 := by
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    have hcomp : jordanBlock K 3 ∘ ![e0, e1] = Function.update ![e0, e1] 1 (e1 + e0) := by
      ext i; fin_cases i <;> simp [hJ0, hJ1]
    have h00 : exteriorPower.ιMulti K 2 (Function.update ![e0, e1] 1 e0) = 0 :=
      (exteriorPower.ιMulti K 2).map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
    change exteriorPower.map 2 (jordanBlock K 3) (exteriorPower.ιMulti K 2 ![e0, e1]) = w01
    rw [exteriorPower.map_apply_ιMulti, hcomp, (exteriorPower.ιMulti K 2).map_update_add, h00,
      add_zero]
    congr 1; ext i; fin_cases i <;> simp
  have hu02 : (u - 1) w02 = w01 := by
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_iff_eq_add]
    have hcomp : jordanBlock K 3 ∘ ![e0, e2] = Function.update ![e0, e2] 1 (e2 + e1) := by
      ext i; fin_cases i <;> simp [hJ0, hJ2]
    change exteriorPower.map 2 (jordanBlock K 3) (exteriorPower.ιMulti K 2 ![e0, e2]) = w01 + w02
    rw [exteriorPower.map_apply_ιMulti, hcomp, (exteriorPower.ιMulti K 2).map_update_add, add_comm]
    exact congrArg₂ (· + ·) (congrArg _ (by ext i; fin_cases i <;> simp))
      (congrArg _ (by ext i; fin_cases i <;> simp))
  have hu12 : (u - 1) w12 = w02 + w01 := by
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_iff_eq_add]
    have hcomp : jordanBlock K 3 ∘ ![e1, e2] = Function.update ![e1 + e0, e2] 1 (e2 + e1) := by
      ext i; fin_cases i <;> simp [hJ1, hJ2]
    change exteriorPower.map 2 (jordanBlock K 3) (exteriorPower.ιMulti K 2 ![e1, e2]) =
      w02 + w01 + w12
    rw [exteriorPower.map_apply_ιMulti, hcomp, (exteriorPower.ιMulti K 2).map_update_add]
    have hL : exteriorPower.ιMulti K 2 (Function.update ![e1 + e0, e2] 1 e2) = w12 + w02 := by
      have hupd : Function.update ![e1 + e0, e2] 1 e2 = Function.update ![e1, e2] 0 (e1 + e0) := by
        ext i; fin_cases i <;> simp
      rw [hupd, (exteriorPower.ιMulti K 2).map_update_add]
      exact congrArg₂ (· + ·) (congrArg _ (by ext i; fin_cases i <;> simp))
        (congrArg _ (by ext i; fin_cases i <;> simp))
    have hR : exteriorPower.ιMulti K 2 (Function.update ![e1 + e0, e2] 1 e1) = w01 := by
      have hupd : Function.update ![e1 + e0, e2] 1 e1 = Function.update ![e1, e1] 0 (e1 + e0) := by
        ext i; fin_cases i <;> simp
      have h11 : exteriorPower.ιMulti K 2 (Function.update ![e1, e1] 0 e1) = 0 :=
        (exteriorPower.ιMulti K 2).map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by decide)
      rw [hupd, (exteriorPower.ιMulti K 2).map_update_add, h11, zero_add]
      congr 1; ext i; fin_cases i <;> simp
    rw [hL, hR]; abel
  have hw01_ne : w01 ≠ 0 := by
    let det01 : AlternatingMap K (Fin 3 → K) K (Fin 2) :=
      { toFun := fun v ↦ v 0 0 * v 1 1 - v 0 1 * v 1 0
        map_update_add' := fun v i x y ↦ by
          fin_cases i <;> simp <;> ring
        map_update_smul' := fun v i c x ↦ by
          fin_cases i <;> simp <;> ring
        map_eq_zero_of_eq' := fun v i j hEq hne ↦ by
          fin_cases i <;> fin_cases j <;> simp_all <;> ring }
    intro hw0
    have h1 := congrArg (exteriorPower.alternatingMapLinearEquiv det01) hw0
    rw [map_zero, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h1
    simp [det01, e0, e1] at h1
  have hu2_ne : ((u - 1 : Module.End K _) ^ 2) w12 ≠ 0 := by
    rw [sq, Module.End.mul_apply, hu12, map_add, hu02, hu01, add_zero]
    exact hw01_ne
  have hbc3_pos : 0 < blockCount u 3 := by
    by_contra h0
    have hbc3 : blockCount u 3 = 0 := by omega
    have hge3 : ∀ c, 3 ≤ c → blockCount u c = 0 := fun c hc3 ↦ by
      by_cases hc : c = 3
      · subst hc; exact hbc3
      · exact blockCount_eq_zero_of_isUnipotent hunip (by rw [hdim]; omega)
    have hpow3 : (u - 1 : Module.End K _) ^ 3 = 0 := by
      have := sub_one_pow_finrank_of_isUnipotent hunip; rwa [hdim] at this
    have hrank2 : rankSeq u 2 = 0 := by
      rw [rankSeq_eq_sum_blockCount_of_pow_eq_zero hpow3 2 (by decide)]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc3 : 3 ≤ c
      · rw [hge3 c hc3, mul_zero]
      · have : c - 2 = 0 := by omega
        rw [this, zero_mul]
    have hker : LinearMap.range ((u - 1 : Module.End K _) ^ 2) = ⊥ :=
      Submodule.finrank_eq_zero.mp hrank2
    have hmem : ((u - 1 : Module.End K _) ^ 2) w12 ∈
        LinearMap.range ((u - 1 : Module.End K _) ^ 2) := ⟨w12, rfl⟩
    rw [hker, Submodule.mem_bot] at hmem
    exact hu2_ne hmem
  have hbc3_le : blockCount u 3 ≤ 1 := by
    have hsum := finrank_eq_sum_blockCount_of_isUnipotent hunip
    have hmem : (3 : ℕ) ∈ Finset.Icc 1 (finrank K (⋀[K]^2 (Fin 3 → K))) :=
      Finset.mem_Icc.mpr ⟨by decide, by rw [hdim]⟩
    have hle := Finset.single_le_sum (f := fun c ↦ c * blockCount u c)
      (fun _ _ ↦ Nat.zero_le _) hmem
    rw [hdim] at hsum hle
    rw [← hsum] at hle
    omega
  have hbc3_eq : blockCount u 3 = 1 := by omega
  exact ⟨hbc3_eq, fun t ↦ by rw [hdim, hdim1]; omega⟩

/-- **Full Nam–Oh Lemma 4.7 for `J_{p^k - 1}`** (`results/half-spin-oddp-k1-proof.md` §3.9,
`919926f`): for every odd prime `p`, field `K` of characteristic `p`, `k ≥ 1`, `q = p^k`,
`m = p^(k - 1)`, `n : ℕ`, and `0 ≤ r < p`, iterating the Heller shift `r` times from
`kouwenhoven_K1` determines every non-free Jordan block of `Λ^(n * p + r)(J_{q - 1})`:
* all blocks of size `> q` vanish, and
* for `1 ≤ c < q`, writing `s = if Even r then c else q - c`,
  `blockCount (extMap (n * p + r) (jordanBlock K (q - 1))) c` equals
  `blockCount (extMap n (jordanBlock K (m - 1))) s` when `s ≤ m` and `0` when `m < s`. -/
theorem nam_oh_lemma47 (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {r : ℕ} (hr : r < p) :
    let q := p ^ k
    let m := p ^ (k - 1)
    (∀ c, q < c → blockCount (extMap (n * p + r) (jordanBlock K (q - 1))) c = 0) ∧
    (∀ c, 1 ≤ c → c < q →
      blockCount (extMap (n * p + r) (jordanBlock K (q - 1))) c =
        let s := if Even r then c else q - c
        if s ≤ m then blockCount (extMap n (jordanBlock K (m - 1))) s else 0) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  let m := p ^ (k - 1)
  have hpow : (extMap (n * p + r) (jordanBlock K (q - 1)) - 1) ^ q = 0 := by
    rw [sub_one_pow_prime_pow p _ k, extMap_pow]
    have hj : (jordanBlock K (q - 1)) ^ q = 1 := by
      rw [← sub_eq_zero, ← sub_one_pow_prime_pow p _ k, jordanBlock_sub_one]
      exact LinearMap.ext fun v ↦ funext fun i ↦ by
        rw [shift_pow_apply]; simp [show ¬ i.1 + p ^ k < q - 1 by dsimp [q]; omega]
    rw [hj, extMap, Module.End.one_eq_id, exteriorPower.map_id, Module.End.one_eq_id, sub_self]
  refine ⟨fun c hc ↦ blockCount_eq_zero_of_sub_one_pow_eq_zero hpow hc, ?_⟩
  have hiter : ∀ a, a < p → ∀ c, 1 ≤ c → c < q →
      blockCount (extMap (n * p + a) (jordanBlock K (q - 1))) c =
        blockCount (extMap (n * p) (jordanBlock K (q - 1))) (if Even a then c else q - c) := by
    intro a
    induction a with
    | zero => intro _ c _ _; simp
    | succ a ih =>
      intro hap c hc1 hcq
      have hndvd : ¬ p ∣ (n * p + (a + 1)) := by
        rw [Nat.dvd_add_right (dvd_mul_left p n)]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos a) hap
      have hsh := heller_shift_extMap_jordanBlock_sub_one (K := K) p k (n * p + (a + 1))
        hndvd hc1 hcq
      rw [show n * p + (a + 1) - 1 = n * p + a by omega] at hsh
      rw [hsh, ih (by omega) (q - c) (by omega) (by omega)]
      by_cases ha : Even a
      · have hnot : ¬ Even (a + 1) := Nat.not_even_iff_odd.mpr ha.add_one
        simp [ha, hnot]
      · have hev : Even (a + 1) := (Nat.not_even_iff_odd.mp ha).add_one
        simp only [ha, hev, ↓reduceIte]
        rw [Nat.sub_sub_self hcq.le]
  obtain ⟨hK1_zero, hK1_eq, _⟩ := kouwenhoven_K1 (K := K) p hp_odd k hk n
  intro c hc1 hcq
  rw [hiter r hr c hc1 hcq]
  dsimp only
  set s := if Even r then c else q - c
  have hs1 : 1 ≤ s := by dsimp [s]; split_ifs <;> omega
  have hsq : s < q := by dsimp [s]; split_ifs <;> omega
  split_ifs with hsm
  · exact hK1_eq s hs1 hsm
  · exact hK1_zero s (by omega) (by omega)

private lemma blockCount_extMap_deg_eq {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {a b : ℕ} (h : a = b) (f : Module.End K M) (c : ℕ) :
    blockCount (extMap a f) c = blockCount (extMap b f) c := by
  subst h; rfl

/-- **Barrier B11 (Corollary 3.2, all odd primes `p`)** (`results/half-spin-oddp-n1-contra.md`
§3.1 Cor. 3.2, `632c10a`, verified in `results/half-spin-oddp-n1-factcheck-contra.md` row 7,
`632c10a`): for every odd prime `p` and every field `K` of characteristic `p`,
`L = J_{p^2 - 1}` (even dimension, `C_{p^2}`-module) violates the Q7 generation conjecture in
degree `p`:
1. `Br_G(⋀^s L) = 0` for all odd `s < p`;
2. `dim_K Br_G(⋀^p L) = 1` (witnessed by the single `J_{p - 1}` block of `⋀^p(J_{p^2 - 1})`);
3. `q7GenSubspace p (jordanBlock K (p ^ 2 - 1)) p < ⊤` (`W_p(L) ⊊ (⋀^p L)^G`), and in fact
   `W_p(L) ⊊ R_p(L) = (⋀^p L)^G ∩ range (extMap p (J_{p^2 - 1}) - 1)`. -/
theorem barrier_B11_cor32_all_odd_p (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p) :
    (∀ s, Odd s → s < p →
      finrank K (BrauerQuot p (extMap s (jordanBlock K (p ^ 2 - 1)))) = 0) ∧
    finrank K (BrauerQuot p (extMap p (jordanBlock K (p ^ 2 - 1)))) = 1 ∧
    q7GenSubspace p (jordanBlock K (p ^ 2 - 1)) p < ⊤ ∧
    q7GenSubspace p (jordanBlock K (p ^ 2 - 1)) p <
      (LinearMap.range (extMap p (jordanBlock K (p ^ 2 - 1)) - 1)).comap
        (LinearMap.ker (extMap p (jordanBlock K (p ^ 2 - 1)) - 1)).subtype := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hp_odd with ⟨k, hk⟩
    omega
  have hlow : ∀ s, Odd s → s < p →
      finrank K (BrauerQuot p (extMap s (jordanBlock K (p ^ 2 - 1)))) = 0 := by
    intro s hs hsp
    rw [finrank_brauerQuot_eq_sum_lt_prime p]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [Finset.mem_Ico] at hc
    have hc_lt : c < p ^ 2 := by nlinarith
    rw [blockCount_extMap_deg_eq (by omega : s = 0 * p + s)]
    have h47 := (nam_oh_lemma47 (K := K) p hp_odd 2 (by decide) 0 hsp).2 c hc.1 hc_lt
    have hnot_ev : ¬ Even s := Nat.not_even_iff_odd.mpr hs
    have h3p : 3 * p ≤ p ^ 2 := by nlinarith
    have hgt : ¬ (p ^ 2 - c ≤ p) := by omega
    rw [h47]
    dsimp only
    rw [ite_eq_right hnot_ev, show 2 - 1 = 1 by decide, pow_one, ite_eq_right hgt]
  have hbc_p : ∀ c, 1 ≤ c → c < p →
      blockCount (extMap p (jordanBlock K (p ^ 2 - 1))) c = if c = p - 1 then 1 else 0 := by
    intro c hc1 hcp
    have hc_lt : c < p ^ 2 := by nlinarith
    rw [blockCount_extMap_deg_eq (by omega : p = 1 * p + 0)]
    have h47 := (nam_oh_lemma47 (K := K) p hp_odd 2 (by decide) 1 hp.pos).2 c hc1 hc_lt
    rw [h47]
    dsimp only
    rw [ite_eq_left Even.zero, show 2 - 1 = 1 by decide, pow_one, ite_eq_left hcp.le,
      blockCount_extMap_one, blockCount_jordanBlock K (by omega : 0 < p - 1) c]
  have hdim_p : finrank K (BrauerQuot p (extMap p (jordanBlock K (p ^ 2 - 1)))) = 1 := by
    rw [finrank_brauerQuot_eq_sum_lt_prime p]
    have hmem : p - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (p - 1)]
    · rw [hbc_p (p - 1) (by omega) (by omega), ite_eq_left rfl]
    · intro c hc hne
      rw [Finset.mem_Ico] at hc
      rw [hbc_p c hc.1 hc.2, ite_eq_right hne]
    · intro hnot; exact absurd hmem hnot
  have hn1 : blockCount (extMap p (jordanBlock K (p ^ 2 - 1))) 1 = 0 := by
    rw [hbc_p 1 le_rfl (by omega), ite_eq_right (by omega)]
  obtain ⟨_, hlt_top, hlt_R⟩ := barrier_B11_of_brauerQuot_vanish p (jordanBlock K (p ^ 2 - 1)) p
    (fun s hs hsp _ ↦ hlow s hs hsp) (by omega)
  exact ⟨hlow, hdim_p, hlt_top, hlt_R hn1⟩

end Theorem1

end OddPJordan
