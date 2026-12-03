module

public import OddPBarrier.ExteriorProd

set_option linter.style.header false

/-!
# Semisimplification & bottom-layer barriers: B1, B10, B13

Formalizes the three accepted and reviewed semisimplification / bottom-layer barriers for COD-338:

* **Barrier B1** (`results/half-spin-oddp-solve.md` §8, `f21407e`, verified in
  `results/half-spin-oddp-check.md` §2.14, `f21407e`):
  exterior powers `Λ^a` for `a ≥ p` do not descend to `A(G)/I_p`.
  - `b1_ext_top_jordanBlock`: for every prime `p`, `J_p ∈ I_p` yet `Λ^p(J_p) ≅ J_1 ∉ I_p`.
  - `b1_parity_failure_char3`: in char `3`, `J_2 ⊕ J_3 ≡ J_2 (mod I_3)` and `Λ^3(J_2) = 0`,
    yet `Λ^3(J_2 ⊕ J_3)` has a `J_1` summand (violating even-block parity in odd degree 3).

* **Barrier B10** (`results/half-spin-oddp-n1-contra.md` §6.4, `632c10a`, verified in
  `results/half-spin-oddp-n1-factcheck-contra.md` row 20, `632c10a`):
  semisimplification blindness in degrees `< p`.
  - `b10_ext_jordanBlock_prime_blockCount` / `b10_ext_jordanBlock_prime_inIp`: for every prime `p`
    in char `p` and `0 < r < p`, `Λ^r(J_p) ≅ J_p^(C(p, r)/p) ∈ I_p`.
  - `b10_blindness_below_p`: for every odd prime `p` in char `p` and any unipotent `f` on `M`,
    `X = f ⊕ J_p` agrees with `f` mod `I_p` and `Λ^r(X) ≡ Λ^r(f) (mod I_p)` for all `r < p`,
    yet `Λ^ev(X)` and `Λ^odd(X)` have identical Jordan block counts (so `D(X) = 0`).

* **Barrier B13** (`results/half-spin-oddp-n1-contra-r2.md` §6, `632c10a`, verified in
  `results/half-spin-oddp-n1-factcheck-contra-r2.md` row 20, `632c10a`):
  the bottom-layer functor `Φ = (F_1, ..., F_{p-1})` does not commute with `Λ^p`.
  - `b13_bottomLayer_jordanBlock_zero`: for `s = p^i`, `n = p * s`, `D = J_n^s - 1`,
    `dim BottomLayer D c = 0` for all `1 ≤ c ≤ p - 1`.
  - `b13_bottomLayer_ext_pos`: for odd prime `p`, `s ≤ dim BottomLayer (Λ^p(J_n)^s - 1) 1`,
    witnessed by the `s` coset `p`-wedges fixed by `g^s`.
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan Set
open scoped TensorProduct

section CyclicExteriorAction

variable {K : Type*} [Field K]

/-- Translate an `r`-subset of `Fin n` by `k : Fin n`. -/
def shiftSubset {n r : ℕ} [NeZero n] (k : Fin n) (s : powersetCard (Fin n) r) :
    powersetCard (Fin n) r :=
  ⟨s.val.image (· + k), by
    change (s.val.image (· + k)).card = r
    rw [Finset.card_image_of_injective _ (add_left_injective k)]
    exact s.prop⟩

lemma shiftSubset_zero {n r : ℕ} [NeZero n] (s : powersetCard (Fin n) r) :
    shiftSubset (0 : Fin n) s = s := by
  ext x
  simp [shiftSubset]

lemma shiftSubset_add {n r : ℕ} [NeZero n] (k₁ k₂ : Fin n) (s : powersetCard (Fin n) r) :
    shiftSubset k₂ (shiftSubset k₁ s) = shiftSubset (k₁ + k₂) s := by
  ext x
  simp [shiftSubset, add_assoc]

/-- Action of `extMap r (cyclicShift K n)` on the exterior basis `b.exteriorPower r`: it sends
the basis vector indexed by `s` to `±1` times the basis vector indexed by `shiftSubset 1 s`. -/
lemma exists_sign_extMap_cyclicShift_basis {n r : ℕ} [NeZero n]
    (s : powersetCard (Fin n) r) :
    let b := Pi.basisFun K (Fin n)
    ∃ ε : ℤˣ, extMap r (cyclicShift K n) (b.exteriorPower r s) =
      ε • b.exteriorPower r (shiftSubset (1 : Fin n) s) := by
  classical
  intro b
  let t := shiftSubset (1 : Fin n) s
  let eS : Fin r ↪o Fin n := s.val.orderEmbOfFin s.prop
  let eT : Fin r ↪o Fin n := t.val.orderEmbOfFin t.prop
  let f₁ : Fin r → t.val := fun j ↦
    ⟨eS j + 1, Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem s.val s.prop j)⟩
  let f₂ : Fin r → t.val := fun j ↦
    ⟨eT j, Finset.orderEmbOfFin_mem t.val t.prop j⟩
  have hf₁_inj : Function.Injective f₁ := fun j₁ j₂ h ↦
    eS.injective (add_right_cancel (congrArg Subtype.val h))
  have hf₂_inj : Function.Injective f₂ := fun j₁ j₂ h ↦
    eT.injective (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin r) = Fintype.card t.val := by
    rw [Fintype.card_fin, Fintype.card_coe, t.prop]
  let eq₁ : Fin r ≃ t.val :=
    Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨hf₁_inj, hcard⟩)
  let eq₂ : Fin r ≃ t.val :=
    Equiv.ofBijective f₂ ((Fintype.bijective_iff_injective_and_card f₂).mpr ⟨hf₂_inj, hcard⟩)
  let σ : Equiv.Perm (Fin r) := eq₁.trans eq₂.symm
  refine ⟨Equiv.Perm.sign σ, ?_⟩
  have hσ : ∀ j : Fin r, eT (σ j) = eS j + 1 := fun j ↦ by
    have h := eq₂.apply_symm_apply (eq₁ j)
    exact congrArg Subtype.val h
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, extMap, exteriorPower.map_apply_ιMulti]
  have hcomp : cyclicShift K n ∘ (b ∘ powersetCard.ofFinEmbEquiv.symm s) =
      (b ∘ powersetCard.ofFinEmbEquiv.symm t) ∘ σ := by
    funext j
    simp only [Function.comp_apply, powersetCard.ofFinEmbEquiv_symm_apply, b, Pi.basisFun_apply]
    rw [cyclicShift_single, hσ j]
  rw [hcomp, AlternatingMap.map_perm]

/-- Iterating `extMap r (cyclicShift K n)` `k` times sends basis vector `s` to `±1` times
`shiftSubset (Fin.ofNat n k) s`. -/
lemma exists_sign_extMap_cyclicShift_pow_basis {n r : ℕ} [NeZero n] (k : ℕ)
    (s : powersetCard (Fin n) r) :
    let b := Pi.basisFun K (Fin n)
    ∃ ε : ℤˣ, ((extMap r (cyclicShift K n)) ^ k) (b.exteriorPower r s) =
      ε • b.exteriorPower r (shiftSubset (Fin.ofNat n k) s) := by
  intro b
  induction k generalizing s with
  | zero =>
    refine ⟨1, ?_⟩
    simp [shiftSubset_zero]
  | succ k ih =>
    obtain ⟨ε₁, hε₁⟩ := exists_sign_extMap_cyclicShift_basis (K := K) s
    obtain ⟨ε₂, hε₂⟩ := ih (shiftSubset (1 : Fin n) s)
    refine ⟨ε₁ * ε₂, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hε₁, Units.smul_def, map_zsmul, ← Units.smul_def, hε₂,
      smul_smul, shiftSubset_add]
    congr 2
    have hadd : (1 : Fin n) + Fin.ofNat n k = Fin.ofNat n (k + 1) := by
      ext
      simp [Fin.val_add, add_comm]
    rw [hadd]

/-- Functoriality of `extMap r` on linear equivalences: conjugate endomorphisms have conjugate
`r`-th exterior powers. -/
private theorem blockCount_extMap_conj {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N)
    (he : ∀ x, e (f x) = g (e x)) (r d : ℕ) :
    blockCount (extMap r f) d = blockCount (extMap r g) d := by
  let extE : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^r N) :=
    LinearEquiv.ofLinearMap (exteriorPower.map r e.toLinearMap)
      (exteriorPower.map r e.symm.toLinearMap)
      (by rw [← exteriorPower.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
      (by rw [← exteriorPower.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
  have hext : ∀ x, extE (extMap r f x) = extMap r g (extE x) := by
    have hcomp : extE.toLinearMap ∘ₗ extMap r f = extMap r g ∘ₗ extE.toLinearMap := by
      change exteriorPower.map r e.toLinearMap ∘ₗ exteriorPower.map r f =
        exteriorPower.map r g ∘ₗ exteriorPower.map r e.toLinearMap
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1
      exact LinearMap.ext he
    intro x
    exact LinearMap.congr_fun hcomp x
  exact blockCount_conj' (extMap r f) (extMap r g) extE hext d

/-- A power of `extMap r f` equals `extMap r (f ^ k)`. -/
private lemma extMap_pow {M : Type*} [AddCommGroup M] [Module K M]
    (f : Module.End K M) (r k : ℕ) :
    (extMap r f) ^ k = extMap r (f ^ k) := by
  induction k with
  | zero =>
    simp [extMap, Module.End.one_eq_id, exteriorPower.map_id]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, extMap, extMap, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← exteriorPower.map_comp]
    rfl

end CyclicExteriorAction

section BarrierB10Core

variable {K : Type*} [Field K]

/-- For a prime `p` and `0 < r < p`, the translation action of `Fin p` on `r`-subsets of `Fin p`
is free: `shiftSubset k s = s → k = 0`. -/
lemma shiftSubset_free_of_prime {p r : ℕ} [NeZero p] (hp : p.Prime) (hr0 : 0 < r) (hrp : r < p)
    {k : Fin p} {s : powersetCard (Fin p) r} (hfix : shiftSubset k s = s) : k = 0 := by
  have hscard : s.val.card = r := s.prop
  by_contra hk0
  have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
  have hcop : Nat.Coprime k.1 p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hkpos k.2)).symm
  have hstep : ∀ x ∈ s.val, x + k ∈ s.val := fun x hx ↦ by
    have : x + k ∈ (shiftSubset k s).val := Finset.mem_image_of_mem _ hx
    rwa [hfix] at this
  have hnonempty : s.val.Nonempty := Finset.card_pos.mp (by rw [hscard]; exact hr0)
  obtain ⟨x₀, hx₀⟩ := hnonempty
  have hiter : ∀ m : ℕ, x₀ + Fin.ofNat p (m * k.1) ∈ s.val := by
    intro m
    induction m with
    | zero => simpa using hx₀
    | succ m ih =>
      have h1 := hstep _ ih
      have hadd : Fin.ofNat p (m * k.1) + k = Fin.ofNat p ((m + 1) * k.1) := by
        ext
        simp only [Fin.val_add, Fin.val_ofNat]
        rw [Nat.add_mul, one_mul, Nat.mod_add_mod]
      rwa [add_assoc, hadd] at h1
  have huniv : s.val = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro y
    let diff := (y - x₀).1
    have hmul : ∃ u : ℕ, (u * k.1) % p = 1 := by
      let u := Nat.gcdA k.1 p
      have hbez : (k.1 : ℤ) * u + (p : ℤ) * Nat.gcdB k.1 p = 1 := by
        have h1 := Nat.gcd_eq_gcd_ab k.1 p
        rw [hcop.gcd_eq_one, Nat.cast_one] at h1
        linarith
      let uNat : ℕ := Int.toNat (u % p)
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hu_nonneg : 0 ≤ u % p := Int.emod_nonneg u (by omega)
      have hu_cast : (uNat : ℤ) = u % p := Int.toNat_of_nonneg hu_nonneg
      refine ⟨uNat, ?_⟩
      have hmod : ((uNat * k.1 : ℕ) : ℤ) % p = 1 % p := by
        push_cast
        rw [hu_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have : u * (k.1 : ℤ) = 1 - (p : ℤ) * Nat.gcdB k.1 p := by linarith
        rw [this]
        simp [Int.sub_emod]
      have h1mod : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp.one_lt
      have : ((uNat * k.1 % p : ℕ) : ℤ) = (1 : ℕ) := by
        rw [Int.natCast_emod, hmod]
        exact_mod_cast h1mod
      exact_mod_cast this
    obtain ⟨u, hu⟩ := hmul
    have hmem := hiter (diff * u)
    have heq : x₀ + Fin.ofNat p (diff * u * k.1) = y := by
      have hval : Fin.ofNat p (diff * u * k.1) = y - x₀ := by
        ext
        simp only [Fin.val_ofNat]
        rw [mul_assoc, Nat.mul_mod, hu, mul_one, Nat.mod_mod,
          Nat.mod_eq_of_lt (y - x₀).2]
      rw [hval, add_sub_cancel]
    rwa [heq] at hmem
  have hcard : r = p := by
    calc r = s.val.card := hscard.symm
      _ = (Finset.univ : Finset (Fin p)).card := by rw [huniv]
      _ = p := Fintype.card_fin p
  omega

/-- **Barrier B10 core** (`results/half-spin-oddp-n1-contra.md` §6.4, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-contra.md` row 20, `632c10a`):
for any prime `p`, field `K` of characteristic `p`, and `0 < r < p`, the `r`-th exterior power
`Λ^r(J_p)` is a direct sum of `C(p, r) / p` copies of `J_p`. -/
theorem b10_ext_jordanBlock_prime_blockCount (p : ℕ) [Fact p.Prime] [CharP K p]
    {r : ℕ} (hr0 : 0 < r) (hrp : r < p) (d : ℕ) :
    blockCount (extMap r (jordanBlock K p)) d = if d = p then p.choose r / p else 0 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  -- Conjugate `jordanBlock K p` to `cyclicShift K p`
  obtain ⟨eJ, heJ⟩ := exists_linearEquiv_jordanBlock_cyclicShift (K := K) p 1 (pow_one p).symm
  rw [blockCount_extMap_conj (jordanBlock K p) (cyclicShift K p) eJ heJ r d]
  set T : Module.End K (⋀[K]^r (Fin p → K)) := extMap r (cyclicShift K p)
  have hTp : T ^ p = 1 := by
    rw [extMap_pow, cyclicShift_pow_self, extMap, Module.End.one_eq_id, exteriorPower.map_id,
      Module.End.one_eq_id]
  let b := Pi.basisFun K (Fin p)
  let B := b.exteriorPower r
  -- Orbit equivalence on `powersetCard (Fin p) r`
  let orbitSetoid : Setoid (powersetCard (Fin p) r) :=
    { r := fun s₁ s₂ ↦ ∃ k : Fin p, shiftSubset k s₁ = s₂
      iseqv :=
        { refl := fun s ↦ ⟨0, shiftSubset_zero s⟩
          symm := fun ⟨k, hk⟩ ↦
            ⟨-k, by rw [← hk, shiftSubset_add, add_neg_cancel, shiftSubset_zero]⟩
          trans := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by rw [← shiftSubset_add, hk₁, hk₂]⟩ } }
  let Q := Quotient orbitSetoid
  let rep : Q → powersetCard (Fin p) r := fun q ↦ Quotient.out q
  -- Bijection `Q × Fin p ≃ powersetCard (Fin p) r`
  let toSub : Q × Fin p → powersetCard (Fin p) r := fun x ↦ shiftSubset x.2 (rep x.1)
  have htoSub_inj : Function.Injective toSub := by
    rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h
    change shiftSubset k₁ (rep q₁) = shiftSubset k₂ (rep q₂) at h
    have hq : q₁ = q₂ := by
      have hrel : orbitSetoid.r (rep q₁) (rep q₂) :=
        ⟨k₁ - k₂, by
          calc shiftSubset (k₁ - k₂) (rep q₁)
              = shiftSubset (-k₂) (shiftSubset k₁ (rep q₁)) := by
                  rw [shiftSubset_add, sub_eq_add_neg]
            _ = shiftSubset (-k₂) (shiftSubset k₂ (rep q₂)) := by rw [h]
            _ = rep q₂ := by rw [shiftSubset_add, add_neg_cancel, shiftSubset_zero]⟩
      have hq1 : Quotient.mk orbitSetoid (rep q₁) = q₁ := Quotient.out_eq q₁
      have hq2 : Quotient.mk orbitSetoid (rep q₂) = q₂ := Quotient.out_eq q₂
      rw [← hq1, ← hq2]
      exact Quotient.sound hrel
    subst hq
    have hk : shiftSubset (k₁ - k₂) (rep q₁) = rep q₁ := by
      calc shiftSubset (k₁ - k₂) (rep q₁)
          = shiftSubset (-k₂) (shiftSubset k₁ (rep q₁)) := by
              rw [shiftSubset_add, sub_eq_add_neg]
        _ = shiftSubset (-k₂) (shiftSubset k₂ (rep q₁)) := by rw [h]
        _ = rep q₁ := by rw [shiftSubset_add, add_neg_cancel, shiftSubset_zero]
    have hdiff : k₁ - k₂ = 0 := shiftSubset_free_of_prime hp hr0 hrp hk
    exact Prod.ext rfl (sub_eq_zero.mp hdiff)
  have htoSub_surj : Function.Surjective toSub := fun s ↦ by
    let q : Q := Quotient.mk orbitSetoid s
    have hrel : orbitSetoid.r (rep q) s := Quotient.exact (Quotient.out_eq q)
    obtain ⟨k, hk⟩ := hrel
    exact ⟨(q, k), hk⟩
  let Φ : Q × Fin p ≃ powersetCard (Fin p) r := Equiv.ofBijective toSub ⟨htoSub_inj, htoSub_surj⟩
  -- Build the orbit basis `w (q, k) = (T ^ k.1) (B (rep q))` by scaling & reindexing `B`
  have hsign : ∀ x : Q × Fin p, ∃ ε : ℤˣ, (T ^ x.2.1) (B (rep x.1)) = ε • B (Φ x) := fun x ↦ by
    obtain ⟨ε, hε⟩ := exists_sign_extMap_cyclicShift_pow_basis (K := K) x.2.1 (rep x.1)
    have hofNat : Fin.ofNat p x.2.1 = x.2 := Fin.ext (Nat.mod_eq_of_lt x.2.2)
    rw [hofNat] at hε
    exact ⟨ε, hε⟩
  choose ε hε using hsign
  let uK : Q × Fin p → Kˣ := fun x ↦ Units.map (Int.castRingHom K).toMonoidHom (ε x)
  let w : Basis (Q × Fin p) K (⋀[K]^r (Fin p → K)) := (B.reindex Φ.symm).unitsSMul uK
  have hw_apply : ∀ x : Q × Fin p, w x = (T ^ x.2.1) (B (rep x.1)) := fun x ↦ by
    rw [hε x]
    simp only [w, Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm, uK]
    rw [Units.smul_def, Units.smul_def, Units.coe_map]
    exact Int.cast_smul_eq_zsmul K (ε x : ℤ) (B (Φ x))
  have hTw : ∀ q : Q, ∀ k : Fin p, T (w (q, k)) = w (q, k + 1) := fun q k ↦ by
    rw [hw_apply (q, k), hw_apply (q, k + 1), ← Module.End.mul_apply, ← pow_succ']
    have h1val : (1 : Fin p).1 = 1 := Nat.mod_eq_of_lt hp.one_lt
    by_cases hlast : k.1 + 1 = p
    · have hk1 : (k + 1 : Fin p).1 = 0 := by
        rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      rw [hlast, hk1, hTp, pow_zero]
    · have hk1 : (k + 1 : Fin p).1 = k.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      rw [hk1]
  -- Conjugate `T` via `w.equivFun` curried to `Q → Fin p → K`
  let eqv : (⋀[K]^r (Fin p → K)) ≃ₗ[K] (Q → Fin p → K) :=
    w.equivFun.trans
      { toFun := fun f q k ↦ f (q, k)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f x ↦ f x.1 x.2
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have heqv : ∀ v, eqv (T v) = LinearMap.piMap (fun _ : Q ↦ cyclicShift K p) (eqv v) := by
    have hlin : eqv.toLinearMap ∘ₗ T =
        LinearMap.piMap (fun _ : Q ↦ cyclicShift K p) ∘ₗ eqv.toLinearMap := by
      apply w.ext
      rintro ⟨q, k⟩
      funext q' k'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hTw q k]
      change w.repr (w (q, k + 1)) (q', k') =
        cyclicShift K p (fun j ↦ w.repr (w (q, k)) (q', j)) k'
      rw [cyclicShift_apply, w.repr_self, w.repr_self]
      by_cases hq' : q = q'
      · subst hq'
        by_cases hk' : k + 1 = k'
        · subst hk'
          simp [Finsupp.single_eq_same]
        · have hk'' : k ≠ k' - 1 := fun h ↦ hk' (by rw [h, sub_add_cancel])
          simp [hk', hk'']
      · have hne1 : (q, k + 1) ≠ (q', k') := fun h ↦ hq' (congrArg Prod.fst h)
        have hne2 : (q, k) ≠ (q', k' - 1) := fun h ↦ hq' (congrArg Prod.fst h)
        rw [Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne2.symm]
    intro v
    exact LinearMap.congr_fun hlin v
  rw [blockCount_conj' T (LinearMap.piMap fun _ : Q ↦ cyclicShift K p) eqv heqv d,
    blockCount_piMap]
  have hbc : blockCount (cyclicShift K p) d = if d = p then 1 else 0 := by
    rw [blockCount_cyclicShift_eq_jordanBlock (K := K) p 1 (pow_one p).symm d,
      blockCount_jordanBlock K hp.pos d]
  rw [hbc]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcardQ : Fintype.card Q = p.choose r / p := by
    have h1 := Fintype.card_congr Φ
    rw [Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : Fintype.card (powersetCard (Fin p) r) = p.choose r := by
      have := exteriorPower.finrank_eq K (Fin p → K) r
      rw [finrank_fin_fun] at this
      rw [← this, Module.finrank_eq_card_basis B]
    rw [h2] at h1
    rw [← h1, Nat.mul_div_cancel _ hp.pos]
  rw [hcardQ]
  split_ifs
  · exact mul_one _
  · exact mul_zero _

/-- In characteristic `p`, `Λ^r(J_p) ∈ I_p` for every `0 < r < p`. -/
theorem b10_ext_jordanBlock_prime_inIp (p : ℕ) [Fact p.Prime] [CharP K p]
    {r : ℕ} (hr0 : 0 < r) (hrp : r < p) :
    InIp p (extMap r (jordanBlock K p)) := by
  intro c hc
  rw [b10_ext_jordanBlock_prime_blockCount p hr0 hrp c]
  have hne : c ≠ p := fun h ↦ hc (h ▸ dvd_refl p)
  simp [hne]

/-- In characteristic `p`, for any unipotent `f` on `M` and `0 < r < p`,
`f ⊗ Λ^r(J_p) ∈ I_p`. -/
theorem inIp_tensor_extMap_jordanBlock_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {f : Module.End K M} (hf : IsUnipotent f) {r : ℕ} (hr0 : 0 < r) (hrp : r < p) :
    InIp p (TensorProduct.map f (extMap r (jordanBlock K p))) := by
  have hp : p.Prime := Fact.out
  let k := p.choose r / p
  let copies : Module.End K (Fin k → Fin p → K) :=
    LinearMap.piMap (fun _ : Fin k ↦ jordanBlock K p)
  have hcopies_unip : IsUnipotent copies := by
    rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
    refine ⟨1, ?_⟩
    have hpow : ∀ n, copies ^ n =
        LinearMap.piMap (fun _ : Fin k ↦ jordanBlock K p ^ n) := fun n ↦ by
      induction n with
      | zero => refine LinearMap.ext fun v ↦ funext fun i ↦ ?_; simp
      | succ n ih =>
        rw [pow_succ, ih]
        refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
        simp [copies, pow_succ, Module.End.mul_apply]
    rw [hpow, pow_one, show jordanBlock K p ^ p = 1 from by
      simpa using jordanBlock_pow_prime_pow (K := K) p (d := p) (e := 1) (by simp)]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_; simp
  have hJ_unip : IsUnipotent (jordanBlock K p) := by
    rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
    exact ⟨1, jordanBlock_pow_prime_pow p (by simp)⟩
  have hbc : ∀ d, blockCount (extMap r (jordanBlock K p)) d = blockCount copies d := fun d ↦ by
    rw [b10_ext_jordanBlock_prime_blockCount p hr0 hrp d, blockCount_piMap]
    simp only [blockCount_jordanBlock K hp.pos d, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, k]
    split_ifs <;> simp
  intro c hc
  rw [blockCount_tensor_congr hf hf (isUnipotent_extMap p hJ_unip r) hcopies_unip
    (fun _ ↦ rfl) hbc c, blockCount_tensor_piMap_right]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  exact inIp_tensor_jordanBlock_prime p hf c hc

end BarrierB10Core

section BarrierB1

variable {K : Type*} [Field K]

/-- **Barrier B1 (Part 1)** (`results/half-spin-oddp-solve.md` §8, `f21407e`, verified in
`results/half-spin-oddp-check.md` §2.14, `f21407e`):
for every prime `p` and field `K`, `J_p ∈ I_p` (with `sdim_p(J_p) = 0`), yet `Λ^p(J_p) ≅ J_1`
has `blockCount = 1` at `d = 1`, `Λ^p(J_p) ∉ I_p`, and `sdim_p(Λ^p(J_p)) = 1 ≠ 0`.
Thus `Λ^p` does not descend to `A(G)/I_p`. -/
theorem b1_ext_top_jordanBlock (p : ℕ) [Fact p.Prime] :
    InIp p (jordanBlock K p) ∧
      ¬ InIp p (extMap p (jordanBlock K p)) ∧
      blockCount (extMap p (jordanBlock K p)) 1 = 1 ∧
      sdim p (jordanBlock K p) = 0 ∧
      sdim p (extMap p (jordanBlock K p)) = 1 := by
  have hp : p.Prime := Fact.out
  have hunip : IsUnipotent (jordanBlock K p) := ⟨p, by
    rw [jordanBlock_sub_one]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [shift_pow_apply]
    have : ¬ i.1 + p < p := by omega
    simp [this]⟩
  have htop : ∀ d, blockCount (extMap p (jordanBlock K p)) d = if d = 1 then 1 else 0 := fun d ↦ by
    have h := blockCount_extMap_finrank hunip d
    rwa [finrank_fin_fun] at h
  have h1 : blockCount (extMap p (jordanBlock K p)) 1 = 1 := by simp [htop 1]
  have hnotdvd : ¬ p ∣ 1 := by
    intro h
    have := Nat.le_of_dvd one_pos h
    have := hp.two_le
    omega
  have hnotIp : ¬ InIp p (extMap p (jordanBlock K p)) := by
    intro hIp
    have := hIp 1 hnotdvd
    omega
  have hInIp : InIp p (jordanBlock K p) := fun c hc ↦ by
    rw [blockCount_jordanBlock K hp.pos c]
    have hne : c ≠ p := fun h ↦ hc (h ▸ dvd_refl p)
    simp [hne]
  have hsdim1 : sdim p (jordanBlock K p) = 0 := sdim_jordanBlock_of_dvd p hp.one_le (dvd_refl p)
  have hsdim2 : sdim p (extMap p (jordanBlock K p)) = 1 := by
    have hfin : finrank K (⋀[K]^p (Fin p → K)) = 1 := by
      rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_self]
    rw [sdim, hfin, Finset.Icc_self, Finset.sum_singleton, h1]
    simp
  exact ⟨hInIp, hnotIp, h1, hsdim1, hsdim2⟩

/-- **Barrier B1 (Part 2, char 3 parity failure)** (`results/half-spin-oddp-solve.md` §8, `f21407e`,
verified in `results/half-spin-oddp-check.md` §2.14, `f21407e`):
over any field `K` of characteristic `3`, `J_2 ⊕ J_3 ≡ J_2 (mod I_3)` and `Λ^3(J_2) = 0`, yet
`Λ^3(J_2 ⊕ J_3)` has `n_1 = 1` (indeed `Λ^3(J_2 ⊕ J_3) ≡ J_1 (mod I_3)`), violating both
congruence mod `I_3` and even-block parity (`ε = 0`) in odd degree 3. -/
theorem b1_parity_failure_char3 [CharP K 3] :
    let f := jordanBlock K 2
    let g := LinearMap.prodMap (jordanBlock K 2) (jordanBlock K 3)
    SameModIp 3 g f ∧
      (∀ d, blockCount (extMap 3 f) d = 0) ∧
      blockCount (extMap 3 g) 1 = 1 ∧
      ¬ SameModIp 3 (extMap 3 g) (extMap 3 f) ∧
      ¬ HasParity 3 (extMap 3 g) 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro f g
  have hsame : SameModIp 3 g f := fun c hc ↦ by
    rw [blockCount_prodMap, blockCount_jordanBlock K (by omega : 0 < 3) c]
    have hne : c ≠ 3 := by intro h; subst h; exact hc (dvd_refl 3)
    simp [hne, f]
  have hzero : ∀ d, blockCount (extMap 3 f) d = 0 := fun d ↦
    blockCount_extMap_of_finrank_lt f (by rw [finrank_fin_fun]; omega) d
  have hJ2 : IsUnipotent (jordanBlock K 2) := ⟨2, by
    rw [jordanBlock_sub_one]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [shift_pow_apply]
    have : ¬ i.1 + 2 < 2 := by omega
    simp [this]⟩
  have hJ3 : IsUnipotent (jordanBlock K 3) := ⟨3, by
    rw [jordanBlock_sub_one]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [shift_pow_apply]
    have : ¬ i.1 + 3 < 3 := by omega
    simp [this]⟩
  have h1K : IsUnipotent (1 : Module.End K K) := ⟨1, by simp⟩
  have h1 : blockCount (extMap 3 g) 1 = 1 := by
    rw [blockCount_extMap_prodMap, Fin.sum_univ_four]
    -- i = 0: Λ^0 J_2 ⊗ Λ^3 J_3 ≅ J_1 ⊗ J_1 ≅ J_1
    have ht0 : blockCount (TensorProduct.map (extMap 0 (jordanBlock K 2))
        (extMap 3 (jordanBlock K 3))) 1 = 1 := by
      have h0 := blockCount_extMap_zero (jordanBlock K 2)
      have h3 : ∀ d, blockCount (extMap 3 (jordanBlock K 3)) d =
          if d = 1 then 1 else 0 := fun d ↦ by
        have h := blockCount_extMap_finrank hJ3 d
        rwa [finrank_fin_fun] at h
      rw [blockCount_tensor_congr (isUnipotent_extMap 3 hJ2 0) h1K
        (isUnipotent_extMap 3 hJ3 3) h1K
        (fun d ↦ by rw [h0 d, blockCount_one, finrank_self])
        (fun d ↦ by rw [h3 d, blockCount_one, finrank_self]) 1,
        blockCount_tensor_one_right, blockCount_one, finrank_self]
      simp
    -- i = 1: Λ^1 J_2 ⊗ Λ^2 J_3 ∈ I_3
    have ht1 : blockCount (TensorProduct.map (extMap 1 (jordanBlock K 2))
        (extMap 2 (jordanBlock K 3))) 1 = 0 :=
      inIp_tensor_extMap_jordanBlock_prime 3 (isUnipotent_extMap 3 hJ2 1) (by omega) (by omega) 1
        (by decide)
    -- i = 2: Λ^2 J_2 ⊗ Λ^1 J_3 ≅ J_1 ⊗ J_3 ∈ I_3
    have ht2 : blockCount (TensorProduct.map (extMap 2 (jordanBlock K 2))
        (extMap 1 (jordanBlock K 3))) 1 = 0 := by
      have h2 : ∀ d, blockCount (extMap 2 (jordanBlock K 2)) d =
          if d = 1 then 1 else 0 := fun d ↦ by
        have h := blockCount_extMap_finrank hJ2 d
        rwa [finrank_fin_fun] at h
      rw [blockCount_tensor_congr (isUnipotent_extMap 3 hJ2 2) h1K
        (isUnipotent_extMap 3 hJ3 1) hJ3
        (fun d ↦ by rw [h2 d, blockCount_one, finrank_self])
        (fun d ↦ blockCount_extMap_one (jordanBlock K 3) d) 1,
        blockCount_tensor_one_left, blockCount_jordanBlock K (by omega : 0 < 3) 1]
      simp
    -- i = 3: Λ^3 J_2 = 0
    have ht3 : blockCount (TensorProduct.map (extMap 3 (jordanBlock K 2))
        (extMap 0 (jordanBlock K 3))) 1 = 0 := by
      have hfin : finrank K ((⋀[K]^3 (Fin 2 → K)) ⊗[K] (⋀[K]^0 (Fin 3 → K))) = 0 := by
        rw [Module.finrank_tensorProduct, exteriorPower.finrank_eq, finrank_fin_fun,
          Nat.choose_eq_zero_of_lt (by omega : 2 < 3), zero_mul]
      have : Subsingleton ((⋀[K]^3 (Fin 2 → K)) ⊗[K] (⋀[K]^0 (Fin 3 → K))) :=
        Module.finrank_zero_iff.mp hfin
      exact blockCount_of_subsingleton _ 1
    change blockCount (TensorProduct.map (extMap 0 (jordanBlock K 2))
        (extMap 3 (jordanBlock K 3))) 1 +
      blockCount (TensorProduct.map (extMap 1 (jordanBlock K 2))
        (extMap 2 (jordanBlock K 3))) 1 +
      blockCount (TensorProduct.map (extMap 2 (jordanBlock K 2))
        (extMap 1 (jordanBlock K 3))) 1 +
      blockCount (TensorProduct.map (extMap 3 (jordanBlock K 2))
        (extMap 0 (jordanBlock K 3))) 1 = 1
    rw [ht0, ht1, ht2, ht3]
  have hnotSame : ¬ SameModIp 3 (extMap 3 g) (extMap 3 f) := by
    intro h
    have := h 1 (by decide)
    rw [h1, hzero 1] at this
    omega
  have hnotPar : ¬ HasParity 3 (extMap 3 g) 0 := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := by
      simpa using h 1 (by decide) (by rw [h1]; omega)
    exact one_ne_zero h0
  exact ⟨hsame, hzero, h1, hnotSame, hnotPar⟩

end BarrierB1

section BarrierB10

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- **Barrier B10** (`results/half-spin-oddp-n1-contra.md` §6.4, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-contra.md` row 20, `632c10a`):
for any odd prime `p`, field `K` of characteristic `p`, and unipotent operator `f` on a
finite-dimensional space `M`, adjoining a `J_p` summand (`X = f ⊕ J_p`) leaves `X ≡ f (mod I_p)`
and `Λ^r(X) ≡ Λ^r(f) (mod I_p)` for all `r < p`, yet completely annihilates the half-spin
difference (`Λ^ev(X)` and `Λ^odd(X)` have identical Jordan block counts, hence `SameModIp` and
equal `sdim`). -/
theorem b10_blindness_below_p (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    [FiniteDimensional K M] {f : Module.End K M} (hf : IsUnipotent f) :
    let X := LinearMap.prodMap f (jordanBlock K p)
    SameModIp p X f ∧
      (∀ r < p, SameModIp p (extMap r X) (extMap r f)) ∧
      (∀ d, blockCount (extEven X) d = blockCount (extOdd X) d) ∧
      SameModIp p (extEven X) (extOdd X) ∧
      sdim p (extEven X) = sdim p (extOdd X) := by
  have hp : p.Prime := Fact.out
  have hJ_unip : IsUnipotent (jordanBlock K p) := by
    rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
    exact ⟨1, jordanBlock_pow_prime_pow p (by simp)⟩
  intro X
  have hsameX : SameModIp p X f := fun c hc ↦ by
    rw [blockCount_prodMap, blockCount_jordanBlock K hp.pos c]
    have hne : c ≠ p := fun h ↦ hc (h ▸ dvd_refl p)
    simp [hne]
  have hbelow : ∀ r < p, SameModIp p (extMap r X) (extMap r f) := by
    intro r hr c hc
    rw [blockCount_extMap_prodMap]
    rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (r + 1))]
    · change blockCount (TensorProduct.map (extMap r f) (extMap (r - r) (jordanBlock K p))) c =
        blockCount (extMap r f) c
      rw [Nat.sub_self]
      have h0 : ∀ d, blockCount (extMap 0 (jordanBlock K p)) d =
          blockCount (1 : Module.End K K) d := fun d ↦ by
        rw [blockCount_extMap_zero, blockCount_one, finrank_self]
      have h1K : IsUnipotent (1 : Module.End K K) := ⟨1, by simp⟩
      rw [blockCount_tensor_congr (isUnipotent_extMap p hf r) (isUnipotent_extMap p hf r)
        (isUnipotent_extMap p hJ_unip 0) h1K (fun _ ↦ rfl) h0 c,
        blockCount_tensor_one_right]
    · intro i _ hi
      have hri0 : 0 < r - i.1 := by
        have hlt : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
        have := i.2
        omega
      have hrip : r - i.1 < p := by omega
      exact inIp_tensor_extMap_jordanBlock_prime p (isUnipotent_extMap p hf i.1) hri0 hrip c hc
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hodd : Odd (finrank K (Fin p → K)) := by
    rw [finrank_fin_fun]
    exact hp.odd_of_ne_two hp2
  have heq_all : ∀ d, blockCount (extEven X) d = blockCount (extOdd X) d :=
    blockCount_extEven_prodMap_eq_extOdd_of_odd_finrank p hf hJ_unip hodd
  have hsame_ev_odd : SameModIp p (extEven X) (extOdd X) := fun c _ ↦ heq_all c
  have hsdim : sdim p (extEven X) = sdim p (extOdd X) := by
    have hX_unip : IsUnipotent X := by
      rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p] at hf hJ_unip ⊢
      obtain ⟨e₁, he₁⟩ := hf
      obtain ⟨e₂, he₂⟩ := hJ_unip
      refine ⟨max e₁ e₂, ?_⟩
      have hpow : ∀ n, X ^ n = LinearMap.prodMap (f ^ n) (jordanBlock K p ^ n) := fun n ↦ by
        induction n with
        | zero => ext x <;> simp
        | succ n ih =>
          rw [pow_succ, ih]
          ext x <;> simp [X, pow_succ, Module.End.mul_apply]
      rw [hpow]
      have hfmax : f ^ (p ^ max e₁ e₂) = 1 := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_left e₁ e₂)
        rw [ht, pow_add, pow_mul, he₁, one_pow]
      have hJmax : jordanBlock K p ^ (p ^ max e₁ e₂) = 1 := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_right e₁ e₂)
        rw [ht, pow_add, pow_mul, he₂, one_pow]
      rw [hfmax, hJmax]
      ext x <;> simp
    exact sdim_eq_of_sameModIp p (isUnipotent_extEven p hX_unip) (isUnipotent_extOdd p hX_unip)
      hsame_ev_odd
  exact ⟨hsameX, hbelow, heq_all, hsame_ev_odd, hsdim⟩

end BarrierB10

section BarrierB13

variable {K : Type*} [Field K]

/-- Conjugacy invariance of `finrank K (BottomLayer D c)`. -/
theorem finrank_bottomLayer_conj {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (D₁ : Module.End K M) (D₂ : Module.End K N) (e : M ≃ₗ[K] N)
    (he : ∀ x, e (D₁ x) = D₂ (e x)) (c : ℕ) :
    finrank K (BottomLayer D₁ c) = finrank K (BottomLayer D₂ c) := by
  have he_pow : ∀ k x, e ((D₁ ^ k) x) = (D₂ ^ k) (e x) := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, he]
  have hmem_num : ∀ x, x ∈ layerNum D₁ c ↔ e x ∈ layerNum D₂ c := fun x ↦ by
    simp only [layerNum, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨h1, ⟨y, rfl⟩⟩
      exact ⟨by rw [← he, h1, map_zero], ⟨e y, (he_pow _ y).symm⟩⟩
    · rintro ⟨h1, ⟨y, hy⟩⟩
      refine ⟨e.injective (by rw [he, h1, map_zero]), ⟨e.symm y, e.injective ?_⟩⟩
      rw [he_pow, e.apply_symm_apply, hy]
  have hmem_den : ∀ x : layerNum D₁ c, x ∈ layerDen D₁ c ↔
      (⟨e x.1, (hmem_num x.1).mp x.2⟩ : layerNum D₂ c) ∈ layerDen D₂ c := fun x ↦ by
    simp only [layerDen, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
      LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨h1, ⟨y, hy⟩⟩
      exact ⟨by rw [← he, h1, map_zero], ⟨e y, by rw [← he_pow, hy]⟩⟩
    · rintro ⟨h1, ⟨y, hy⟩⟩
      refine ⟨e.injective (by rw [he, h1, map_zero]), ⟨e.symm y, e.injective ?_⟩⟩
      rw [he_pow, e.apply_symm_apply, hy]
  let eNum : layerNum D₁ c ≃ₗ[K] layerNum D₂ c :=
    { toFun := fun x ↦ ⟨e x.1, (hmem_num x.1).mp x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      invFun := fun y ↦ ⟨e.symm y.1, (hmem_num (e.symm y.1)).mpr (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  let qEquiv : BottomLayer D₁ c ≃ₗ[K] BottomLayer D₂ c :=
    Submodule.Quotient.equiv _ _ eNum (by
      ext y
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hmem_den x).mp hx
      · intro hy
        refine ⟨eNum.symm y, ?_, eNum.apply_symm_apply y⟩
        have hy' := (hmem_den (eNum.symm y)).mpr
        have hEq : (⟨e (eNum.symm y).1, (hmem_num (eNum.symm y).1).mp (eNum.symm y).2⟩ :
            layerNum D₂ c) = y := Subtype.ext (e.apply_symm_apply y.1)
        rw [hEq] at hy'
        exact hy' hy)
  exact qEquiv.finrank_eq

/-- **Barrier B13 (Part 1)** (`results/half-spin-oddp-n1-contra-r2.md` §6, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-contra-r2.md` row 20, `632c10a`):
for any prime `p`, field `K` of characteristic `p`, `s = p^i`, and `n = p * s`, the bottom-layer
functor `Φ` vanishes on `J_n` with `D = J_n^s - 1`: `BottomLayer D c` has dimension `0` for all
`1 ≤ c ≤ p - 1`. -/
theorem b13_bottomLayer_jordanBlock_zero (p : ℕ) [Fact p.Prime] [CharP K p] (i : ℕ)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c ≤ p - 1) :
    let s := p ^ i
    let D := (jordanBlock K (p * s)) ^ s - 1
    finrank K (BottomLayer D c) = 0 := by
  have hp : p.Prime := Fact.out
  dsimp only
  set s := p ^ i
  set D := (jordanBlock K (p * s)) ^ s - 1
  have hD : D = shift K (p * s) ^ s := by
    have h := sub_one_pow_prime_pow p (jordanBlock K (p * s)) i
    rw [jordanBlock_sub_one] at h
    exact h.symm
  have htop : layerDen D c = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, ⟨hvker, _⟩⟩ _
    refine ⟨hvker, ?_⟩
    change v ∈ LinearMap.range (D ^ c)
    rw [hD, ← pow_mul]
    have hv0 : ∀ k : Fin (p * s), s ≤ k.1 → v k = 0 := fun k hk ↦ by
      have hDv : (shift K (p * s) ^ s) v = 0 := by
        rw [← hD]; exact LinearMap.mem_ker.mp hvker
      have h1 := congr_fun hDv ⟨k.1 - s, by omega⟩
      rw [shift_pow_apply] at h1
      have hlt : k.1 - s + s < p * s := by omega
      simp only [hlt, ↓reduceDIte, Pi.zero_apply] at h1
      have hfin : (⟨k.1 - s + s, hlt⟩ : Fin (p * s)) = k := Fin.ext (by dsimp; omega)
      rwa [hfin] at h1
    let w : Fin (p * s) → K := fun j ↦
      if h : s * c ≤ j.1 then v ⟨j.1 - s * c, by omega⟩ else 0
    refine ⟨w, funext fun j ↦ ?_⟩
    rw [shift_pow_apply]
    by_cases hlt : j.1 + s * c < p * s
    · simp only [hlt, ↓reduceDIte, w, Nat.le_add_left, Nat.add_sub_cancel]
    · simp only [hlt, ↓reduceDIte]
      have hsle : s ≤ j.1 := by
        have hmul : s * c + s ≤ p * s := by
          have : c + 1 ≤ p := by omega
          calc s * c + s = (c + 1) * s := by ring
            _ ≤ p * s := Nat.mul_le_mul_right s this
        omega
      exact (hv0 j hsle).symm
  have : Subsingleton (BottomLayer D c) := by
    dsimp [BottomLayer]
    rw [htop]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  exact finrank_zero_of_subsingleton

/-- An odd power of an element of `ℤˣ` is `1` iff the element is `1`. -/
private lemma units_int_eq_one_of_odd_pow {ε : ℤˣ} {p : ℕ} (hodd : Odd p) (hpow : ε ^ p = 1) :
    ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · exfalso
    have hneg : (((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) = -1 := by
      rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      exact hodd.neg_one_pow
    have h1 : (((-1 : ℤˣ) ^ p : ℤˣ) : ℤ) = 1 := by rw [hpow, Units.val_one]
    omega

/-- **Barrier B13 (Part 2)** (`results/half-spin-oddp-n1-contra-r2.md` §6, `632c10a`, verified in
`results/half-spin-oddp-n1-factcheck-contra-r2.md` row 20, `632c10a`):
for any odd prime `p`, field `K` of characteristic `p`, `s = p^i`, and `n = p * s`,
the bottom layer `F_1(Λ^p(J_n))` has dimension at least `s > 0`, even though `Φ(J_n) = 0`.
Hence the bottom-layer functor `Φ` does not commute with `Λ^p`. -/
theorem b13_bottomLayer_ext_pos (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (i : ℕ) :
    let s := p ^ i
    let D_ext := (extMap p (jordanBlock K (p * s))) ^ s - 1
    s ≤ finrank K (BottomLayer D_ext 1) ∧ 0 < finrank K (BottomLayer D_ext 1) := by
  classical
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  dsimp only
  let s := p ^ i
  let n := p * s
  let D_ext : Module.End K (⋀[K]^p (Fin n → K)) := (extMap p (jordanBlock K n)) ^ s - 1
  have hs_pos : 0 < s := pow_pos hp.pos i
  have hn_eq : n = p ^ (i + 1) := by dsimp [n, s]; rw [pow_succ']
  have : NeZero n := ⟨mul_ne_zero hp.ne_zero hs_pos.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨eJ, heJ⟩ := exists_linearEquiv_jordanBlock_cyclicShift (K := K) p (i + 1) hn_eq
  let extE : (⋀[K]^p (Fin n → K)) ≃ₗ[K] (⋀[K]^p (Fin n → K)) :=
    LinearEquiv.ofLinearMap (exteriorPower.map p eJ.toLinearMap)
      (exteriorPower.map p eJ.symm.toLinearMap)
      (by rw [← exteriorPower.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
      (by rw [← exteriorPower.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, exteriorPower.map_id])
  let D_g : Module.End K (⋀[K]^p (Fin n → K)) := (extMap p (cyclicShift K n)) ^ s - 1
  have hext_step : ∀ x, extE (extMap p (jordanBlock K n) x) =
      extMap p (cyclicShift K n) (extE x) := by
    have hcomp : extE.toLinearMap ∘ₗ extMap p (jordanBlock K n) =
        extMap p (cyclicShift K n) ∘ₗ extE.toLinearMap := by
      change exteriorPower.map p eJ.toLinearMap ∘ₗ exteriorPower.map p (jordanBlock K n) =
        exteriorPower.map p (cyclicShift K n) ∘ₗ exteriorPower.map p eJ.toLinearMap
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 1
      exact LinearMap.ext heJ
    exact fun x ↦ LinearMap.congr_fun hcomp x
  have hext_pow : ∀ k x, extE (((extMap p (jordanBlock K n)) ^ k) x) =
      ((extMap p (cyclicShift K n)) ^ k) (extE x) := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hext_step]
  have hext_D : ∀ x, extE (D_ext x) = D_g (extE x) := fun x ↦ by
    simp only [D_ext, D_g, LinearMap.sub_apply, Module.End.one_apply, map_sub, hext_pow]
  change s ≤ finrank K (BottomLayer D_ext 1) ∧ 0 < finrank K (BottomLayer D_ext 1)
  rw [finrank_bottomLayer_conj D_ext D_g extE hext_D 1]
  -- Define the `s` cosets `C a = {a + j * s | j : Fin p}` inside `Fin n`
  let cosetFun (a : Fin s) : Fin p ↪o Fin n :=
    OrderEmbedding.ofStrictMono
      (fun j : Fin p ↦ ⟨a.1 + j.1 * s, by
        have ha : a.1 < s := a.2
        have hj : j.1 + 1 ≤ p := j.2
        have : (j.1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s hj
        dsimp [n]
        nlinarith⟩)
      (fun j₁ j₂ hlt ↦ by
        change a.1 + j₁.1 * s < a.1 + j₂.1 * s
        have : j₁.1 * s < j₂.1 * s := Nat.mul_lt_mul_of_pos_right hlt hs_pos
        omega)
  let C (a : Fin s) : powersetCard (Fin n) p :=
    ⟨Finset.univ.image (cosetFun a), by
      change (Finset.univ.image (cosetFun a)).card = p
      rw [Finset.card_image_of_injective _ (cosetFun a).injective, Finset.card_univ,
        Fintype.card_fin]⟩
  have hC_emb : ∀ a : Fin s, (C a).val.orderEmbOfFin (C a).prop = cosetFun a := fun a ↦ by
    have h := Finset.orderEmbOfFin_unique (C a).prop
      (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) (cosetFun a).strictMono
    exact (DFunLike.ext' h).symm
  have hcosetVal : ∀ (a : Fin s) (j : Fin p), (cosetFun a j).1 = a.1 + j.1 * s := fun _ _ ↦ rfl
  have hC_inj : Function.Injective C := fun a₁ a₂ h ↦ by
    have hmem : cosetFun a₁ ⟨0, hp.pos⟩ ∈ (C a₂).val := by
      rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hval : a₂.1 + j.1 * s = a₁.1 := by
      have := congrArg Fin.val hj
      rw [hcosetVal, hcosetVal] at this
      simpa using this
    have hj0 : j.1 = 0 := by
      by_contra hnz
      have hle : s ≤ j.1 * s := Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero hnz)
      have ha1 : a₁.1 < s := a₁.2
      omega
    exact Fin.ext (by rw [hj0, zero_mul, add_zero] at hval; exact hval.symm)
  let b := Pi.basisFun K (Fin n)
  let B := b.exteriorPower p
  let sFin : Fin n := Fin.ofNat n s
  have hsFin_val : sFin.1 = s := by
    have hs_lt : s < n := by
      have : 1 < p := hp.one_lt
      dsimp [n]
      nlinarith
    exact Nat.mod_eq_of_lt hs_lt
  have hcoset_step : ∀ (a : Fin s) (j : Fin p), cosetFun a j + sFin = cosetFun a (j + 1) := by
    intro a j
    ext
    have h1val : (1 : Fin p).1 = 1 := Nat.mod_eq_of_lt hp.one_lt
    rw [Fin.val_add, hcosetVal, hsFin_val, hcosetVal]
    by_cases hj : j.1 + 1 = p
    · have hj1 : (j + 1 : Fin p).1 = 0 := by rw [Fin.val_add, h1val, hj, Nat.mod_self]
      rw [hj1, zero_mul, add_zero]
      have heq : a.1 + j.1 * s + s = a.1 + n := by
        have : j.1 * s + s = p * s := by
          calc j.1 * s + s = (j.1 + 1) * s := by ring
            _ = p * s := by rw [hj]
        dsimp [n]; omega
      rw [heq, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by have := a.2; have := hp.one_lt; dsimp [n]; nlinarith)]
    · have hj1 : (j + 1 : Fin p).1 = j.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      rw [hj1]
      have heq : a.1 + j.1 * s + s = a.1 + (j.1 + 1) * s := by ring
      rw [heq, Nat.mod_eq_of_lt]
      have ha : a.1 < s := a.2
      have hjp : j.1 + 1 + 1 ≤ p := by omega
      have : (j.1 + 1 + 1) * s ≤ p * s := Nat.mul_le_mul_right s hjp
      dsimp [n]; nlinarith
  -- Key property 1: `extMap p (cyclicShift K n) ^ s` fixes every `B (C a)`
  have hfix : ∀ a : Fin s, ((extMap p (cyclicShift K n)) ^ s) (B (C a)) = B (C a) := fun a ↦ by
    rw [extMap_pow, exteriorPower.basis_apply, exteriorPower.ιMulti_family, extMap,
      exteriorPower.map_apply_ιMulti]
    have hrot : (cyclicShift K n ^ s) ∘ (b ∘ powersetCard.ofFinEmbEquiv.symm (C a)) =
        (b ∘ powersetCard.ofFinEmbEquiv.symm (C a)) ∘ Equiv.addRight (1 : Fin p) := by
      funext j
      simp only [Function.comp_apply, powersetCard.ofFinEmbEquiv_symm_apply, hC_emb a, b,
        Pi.basisFun_apply, Equiv.coe_addRight]
      have hpow_single : ∀ x : Fin n,
          (cyclicShift K n ^ s) (Pi.single x (1 : K)) = Pi.single (x + sFin) (1 : K) := fun x ↦ by
        ext k
        rw [cyclicShift_pow_apply]
        by_cases hk : k = x + sFin
        · subst hk; simp [sFin]
        · have hk' : k - sFin ≠ x := fun h ↦ hk (eq_add_of_sub_eq h)
          change (Pi.single x (1 : K) : Fin n → K) (k - sFin) =
            (Pi.single (x + sFin) (1 : K) : Fin n → K) k
          rw [Pi.single_eq_of_ne hk', Pi.single_eq_of_ne hk]
      rw [hpow_single, hcoset_step a j]
    rw [hrot, AlternatingMap.map_perm]
    have hord : (Equiv.addRight (1 : Fin p)) ^ p = 1 := by
      ext j
      have hiter : ∀ k : ℕ, ((Equiv.addRight (1 : Fin p)) ^ k) j = j + Fin.ofNat p k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          change (j + Fin.ofNat p k) + 1 = j + Fin.ofNat p (k + 1)
          rw [add_assoc]
          congr 1
          ext; simp [Fin.val_add]
      rw [hiter p]
      have h0 : Fin.ofNat p p = 0 := Fin.ext (by simp)
      rw [h0, add_zero]
      rfl
    have hsign_pow : (Equiv.Perm.sign (Equiv.addRight (1 : Fin p))) ^ p = 1 := by
      rw [← map_pow, hord, map_one]
    rw [units_int_eq_one_of_odd_pow hodd hsign_pow, one_smul]
  -- Key property 2: `shiftSubset sFin (C a) = C a`
  have hshift_coset : ∀ a : Fin s, shiftSubset sFin (C a) = C a := fun a ↦ by
    ext x
    simp only [shiftSubset, C, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j + 1, (hcoset_step a j).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨cosetFun a (j - 1), ⟨j - 1, rfl⟩, ?_⟩
      rw [hcoset_step a (j - 1), sub_add_cancel]
  -- Define `ι : (Fin s → K) →ₗ[K] ⋀^p` and `π : ⋀^p →ₗ[K] (Fin s → K)`
  let ι : (Fin s → K) →ₗ[K] (⋀[K]^p (Fin n → K)) :=
    { toFun := fun v ↦ ∑ a : Fin s, v a • B (C a)
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc] }
  let π : (⋀[K]^p (Fin n → K)) →ₗ[K] (Fin s → K) :=
    { toFun := fun x a ↦ B.repr x (C a)
      map_add' := fun x y ↦ funext fun a ↦ by simp
      map_smul' := fun c x ↦ funext fun a ↦ by simp }
  have hDι : ∀ v, D_g (ι v) = 0 := fun v ↦ by
    simp only [D_g, ι, LinearMap.sub_apply, Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, hfix, sub_self, smul_zero, Finset.sum_const_zero]
  have hπD : ∀ x, π (D_g x) = 0 := by
    have hcomp : π ∘ₗ D_g = 0 := by
      apply B.ext
      intro t
      funext a
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, π, LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases ht : t = C a
      · subst ht
        have h0 : D_g (B (C a)) = 0 := by
          simp only [D_g, LinearMap.sub_apply, Module.End.one_apply, hfix a, sub_self]
        rw [h0, map_zero, Finsupp.zero_apply]
      · obtain ⟨ε, hε⟩ := exists_sign_extMap_cyclicShift_pow_basis (K := K) s t
        have hne : shiftSubset sFin t ≠ C a := by
          intro heq
          apply ht
          have h1 : shiftSubset (-sFin) (shiftSubset sFin t) = shiftSubset (-sFin) (C a) :=
            congrArg (shiftSubset (-sFin)) heq
          rw [shiftSubset_add, add_neg_cancel, shiftSubset_zero] at h1
          have h2 : shiftSubset (-sFin) (C a) = C a := by
            conv_lhs => rw [← hshift_coset a]
            rw [shiftSubset_add, add_neg_cancel, shiftSubset_zero]
          exact h1.trans h2
        simp only [D_g, LinearMap.sub_apply, Module.End.one_apply, map_sub, Finsupp.sub_apply]
        change B.repr (((extMap p (cyclicShift K n)) ^ s) (B t)) (C a) - B.repr (B t) (C a) = 0
        rw [hε, Units.smul_def, map_zsmul, Finsupp.smul_apply, B.repr_self, B.repr_self]
        change (ε : ℤ) • (Finsupp.single (shiftSubset sFin t) (1 : K)) (C a) -
          (Finsupp.single t (1 : K)) (C a) = 0
        rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (Ne.symm ht), smul_zero,
          sub_self]
    exact fun x ↦ LinearMap.congr_fun hcomp x
  have hπι : ∀ v, π (ι v) = v := fun v ↦ funext fun a ↦ by
    simp only [π, ι, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
      B.repr_self]
    rw [Finset.sum_eq_single a]
    · simp [Finsupp.single_eq_same]
    · intro b _ hba
      simp [Finsupp.single_eq_of_ne (fun h ↦ hba (hC_inj h.symm))]
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  -- Descend `π` to a surjective map `BottomLayer D_g 1 →ₗ[K] (Fin s → K)`
  let πNum : layerNum D_g 1 →ₗ[K] (Fin s → K) := π.comp (layerNum D_g 1).subtype
  have hker_le : layerDen D_g 1 ≤ LinearMap.ker πNum := by
    rintro x ⟨_, ⟨y, hy⟩⟩
    rw [LinearMap.mem_ker]
    rw [pow_one] at hy
    change π ((layerNum D_g 1).subtype x) = 0
    rw [← hy]
    exact hπD y
  let πQuot : BottomLayer D_g 1 →ₗ[K] (Fin s → K) :=
    Submodule.liftQ (layerDen D_g 1) πNum hker_le
  have hsurj : Function.Surjective πQuot := fun v ↦ by
    have hmem : ι v ∈ layerNum D_g 1 := by
      refine ⟨LinearMap.mem_ker.mpr (hDι v), ?_⟩
      rw [Nat.sub_self, pow_zero, Module.End.one_eq_id, LinearMap.range_id]
      trivial
    refine ⟨Submodule.Quotient.mk ⟨ι v, hmem⟩, ?_⟩
    exact hπι v
  have hle : s ≤ finrank K (BottomLayer D_g 1) := by
    have hfin := LinearMap.finrank_range_add_finrank_ker πQuot
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_fin_fun] at hfin
    omega
  exact ⟨hle, lt_of_lt_of_le hs_pos hle⟩

end BarrierB13

end OddPBarrier
