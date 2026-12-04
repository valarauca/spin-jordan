module

public import OddPJordan.LayerFunctors

set_option linter.style.header false

/-!
# Kouwenhoven's `(K2)` Module Decomposition (`OddPJordan.K2`)

Self-contained formalization of Theorem 4.3 (`results/half-spin-oddp-n1-extend.md` §4, `632c10a`,
fact-checked in `results/half-spin-oddp-n1-factcheck-extend.md` §2, `632c10a`):
for **every** prime `p` (even or odd), every `k : ℕ` with `q = p ^ k`, every `r : ℕ`, and every
field `K` of characteristic `p`:

1. `extMap_jordanBlock_succ_prime_pow_sub_one_sq`:
   `((extMap r (jordanBlock K (q + 1))) ^ q - 1) ^ 2 = 0`.
2. `blockCount_bottomLayer2_extMap_jordanBlock_succ_prime_pow`:
   `F_2(Λ^r J_{q + 1}) ≅ Λ^(r - 1) J_{q - 1}` (and `0` for `r = 0`).
3. `blockCount_bottomLayer1_extMap_jordanBlock_succ_prime_pow`:
   `F_1(Λ^r J_{q + 1}) ≅ Λ^r J_{q - 1} ⊕ Λ^(r - 2) J_{q - 1}` (with `Λ^(r - 2) = 0` for `r < 2`).
4. `kouwenhoven_K2`: exact Jordan-block multiplicity formulas for `Λ^r(J_{q + 1})` via the
   square-zero layer lemma (`square_zero_layer_readoff`).
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section ExtMapHelpers

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- `extMap r` commutes with powers: `(extMap r f) ^ n = extMap r (f ^ n)`. -/
theorem extMap_pow (r : ℕ) (f : Module.End K M) (n : ℕ) :
    (extMap r f) ^ n = extMap r (f ^ n) := by
  induction n with
  | zero =>
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp [extMap]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, Module.End.mul_apply, extMap,
      exteriorPower.map_apply_ιMulti]
    rfl

/-- `extMap 0 f = 1` for every endomorphism `f`. -/
theorem extMap_zero (f : Module.End K M) : extMap 0 f = 1 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, extMap, exteriorPower.map_apply_ιMulti,
    Module.End.one_apply]
  congr 1
  funext i
  exact Fin.elim0 i

/-- `extMap 2 (jordanBlock K 2) = 1` (since `det(J_2) = 1`). -/
theorem extMap_two_jordanBlock_two : extMap 2 (jordanBlock K 2) = 1 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, extMap, exteriorPower.map_apply_ιMulti,
    Module.End.one_apply]
  let e0 : Fin 2 → K := Pi.single 0 1
  let e1 : Fin 2 → K := Pi.single 1 1
  have hdec : ∀ w : Fin 2 → K, w = w 0 • e0 + w 1 • e1 := fun w ↦ by
    funext i; fin_cases i <;> simp [e0, e1]
  have hJ : ∀ w : Fin 2 → K, jordanBlock K 2 w = w + w 1 • e0 := fun w ↦ by
    funext i; fin_cases i <;> simp [jordanBlock, shift, e0]
  have hv_eq : (jordanBlock K 2 ∘ v) =
      ![v 0 + v 0 1 • e0, v 1 + v 1 1 • e0] := by
    funext i; fin_cases i <;> simp [hJ]
  have hv_orig : v = ![v 0, v 1] := by
    funext i; fin_cases i <;> rfl
  have hadd0 : ∀ (a b c : Fin 2 → K),
      exteriorPower.ιMulti K 2 ![a + b, c] =
        exteriorPower.ιMulti K 2 ![a, c] + exteriorPower.ιMulti K 2 ![b, c] := fun a b c ↦ by
    have h1 : ![a + b, c] = Function.update ![a, c] 0 (a + b) := by funext i; fin_cases i <;> rfl
    have h2 : Function.update ![a, c] 0 a = ![a, c] := by funext i; fin_cases i <;> rfl
    have h3 : Function.update ![a, c] 0 b = ![b, c] := by funext i; fin_cases i <;> rfl
    rw [h1, (exteriorPower.ιMulti K 2).map_update_add, h2, h3]
  have hadd1 : ∀ (a b c : Fin 2 → K),
      exteriorPower.ιMulti K 2 ![a, b + c] =
        exteriorPower.ιMulti K 2 ![a, b] + exteriorPower.ιMulti K 2 ![a, c] := fun a b c ↦ by
    have h1 : ![a, b + c] = Function.update ![a, b] 1 (b + c) := by funext i; fin_cases i <;> rfl
    have h2 : Function.update ![a, b] 1 b = ![a, b] := by funext i; fin_cases i <;> rfl
    have h3 : Function.update ![a, b] 1 c = ![a, c] := by funext i; fin_cases i <;> rfl
    rw [h1, (exteriorPower.ιMulti K 2).map_update_add, h2, h3]
  have hsmul0 : ∀ (s : K) (x y : Fin 2 → K),
      exteriorPower.ιMulti K 2 ![s • x, y] = s • exteriorPower.ιMulti K 2 ![x, y] := fun s x y ↦ by
    have h1 : ![s • x, y] = Function.update ![x, y] 0 (s • x) := by funext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, y] 0 x = ![x, y] := by funext i; fin_cases i <;> rfl
    rw [h1, (exteriorPower.ιMulti K 2).map_update_smul, h2]
  have hsmul1 : ∀ (s : K) (x y : Fin 2 → K),
      exteriorPower.ιMulti K 2 ![x, s • y] = s • exteriorPower.ιMulti K 2 ![x, y] := fun s x y ↦ by
    have h1 : ![x, s • y] = Function.update ![x, y] 1 (s • y) := by funext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, y] 1 y = ![x, y] := by funext i; fin_cases i <;> rfl
    rw [h1, (exteriorPower.ιMulti K 2).map_update_smul, h2]
  have hself : ∀ x : Fin 2 → K, exteriorPower.ιMulti K 2 ![x, x] = 0 := fun x ↦
    (exteriorPower.ιMulti K 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  have hswap : exteriorPower.ιMulti K 2 ![e1, e0] = -exteriorPower.ιMulti K 2 ![e0, e1] := by
    have h1 := (exteriorPower.ιMulti K 2).map_swap ![e0, e1] (by decide : (0 : Fin 2) ≠ 1)
    have h2 : ![e0, e1] ∘ Equiv.swap (0 : Fin 2) 1 = ![e1, e0] := by
      funext i; fin_cases i <;> rfl
    rwa [h2] at h1
  have ht1 : exteriorPower.ιMulti K 2 ![v 0, e0] =
      -(v 0 1) • exteriorPower.ιMulti K 2 ![e0, e1] := by
    conv_lhs => rw [hdec (v 0)]
    rw [hadd0, hsmul0, hsmul0, hself, smul_zero, zero_add, hswap, smul_neg, neg_smul]
  have ht2 : exteriorPower.ιMulti K 2 ![e0, v 1] =
      (v 1 1) • exteriorPower.ιMulti K 2 ![e0, e1] := by
    conv_lhs => rw [hdec (v 1)]
    rw [hadd1, hsmul1, hsmul1, hself, smul_zero, zero_add]
  have hcancel : (v 1 1) • (-(v 0 1) • exteriorPower.ιMulti K 2 ![e0, e1]) +
      (v 0 1) • ((v 1 1) • exteriorPower.ιMulti K 2 ![e0, e1]) = 0 := by
    rw [smul_smul, smul_smul, ← add_smul]
    have : v 1 1 * -(v 0 1) + v 0 1 * v 1 1 = 0 := by ring
    rw [this, zero_smul]
  rw [hv_eq, hadd0, hadd1, hadd1, hsmul1, hsmul0, hsmul0, hsmul1, hself, smul_zero, smul_zero,
    add_zero, ht1, ht2, add_assoc, hcancel, add_zero, ← hv_orig]

/-- Canonical isomorphism `⋀[K]^1 M ≃ₗ[K] M`. -/
noncomputable def extOneEquiv (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    (⋀[K]^1 M) ≃ₗ[K] M :=
  let toF : (⋀[K]^1 M) →ₗ[K] M :=
    exteriorPower.alternatingMapLinearEquiv
      (AlternatingMap.mk
        (MultilinearMap.mk' (fun v : Fin 1 → M ↦ v 0)
          (fun v j x y ↦ by fin_cases j; simp)
          (fun v j c x ↦ by fin_cases j; simp))
        (fun _ i j _ hij ↦ absurd (Subsingleton.elim i j) hij))
  let invF : M →ₗ[K] (⋀[K]^1 M) :=
    { toFun := fun x ↦ exteriorPower.ιMulti K 1 ![x]
      map_add' := fun x y ↦ by
        have h1 : ![x + y] = Function.update ![x] 0 (x + y) := by funext i; fin_cases i; rfl
        have h2 : Function.update ![x] 0 x = ![x] := by funext i; fin_cases i; rfl
        have h3 : Function.update ![x] 0 y = ![y] := by funext i; fin_cases i; rfl
        rw [h1, (exteriorPower.ιMulti K 1).map_update_add, h2, h3]
      map_smul' := fun c x ↦ by
        have h1 : ![c • x] = Function.update ![x] 0 (c • x) := by funext i; fin_cases i; rfl
        have h2 : Function.update ![x] 0 x = ![x] := by funext i; fin_cases i; rfl
        rw [h1, (exteriorPower.ιMulti K 1).map_update_smul, h2]; rfl }
  LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun x ↦ by simp [toF, invF])
    (by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        toF, invF, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, LinearMap.coe_mk,
        AddHom.coe_mk]
      congr 1
      funext i; fin_cases i; rfl)

theorem extOneEquiv_map (f : Module.End K M) (z : ⋀[K]^1 M) :
    extOneEquiv K M (extMap 1 f z) = f (extOneEquiv K M z) := by
  have h : (extOneEquiv K M).toLinearMap.comp (extMap 1 f) =
      f.comp (extOneEquiv K M).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp [extOneEquiv, extMap]
  exact LinearMap.congr_fun h z

/-- `(extMap i (jordanBlock K 2) - 1) ^ 2 = 0` for every `i : ℕ`. -/
theorem extMap_jordanBlock_two_sub_one_sq (i : ℕ) :
    (extMap i (jordanBlock K 2) - 1) ^ 2 = 0 := by
  match i with
  | 0 =>
    rw [extMap_zero, sub_self, zero_pow (by decide)]
  | 1 =>
    refine LinearMap.ext fun z ↦ (extOneEquiv K (Fin 2 → K)).injective ?_
    rw [LinearMap.zero_apply, map_zero]
    have hsub : ∀ w, extOneEquiv K (Fin 2 → K) ((extMap 1 (jordanBlock K 2) - 1) w) =
        (jordanBlock K 2 - 1) (extOneEquiv K (Fin 2 → K) w) := fun w ↦ by
      simp [LinearMap.sub_apply, map_sub, extOneEquiv_map]
    rw [sq, Module.End.mul_apply, hsub, hsub, ← Module.End.mul_apply, ← sq, jordanBlock_sub_one]
    funext j
    rw [shift_pow_apply]
    have : ¬ j.1 + 2 < 2 := by omega
    simp [this]
  | 2 =>
    rw [extMap_two_jordanBlock_two, sub_self, zero_pow (by decide)]
  | n + 3 =>
    have hfin : finrank K (⋀[K]^(n + 3) (Fin 2 → K)) = 0 := by
      rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)]
    have : Subsingleton (⋀[K]^(n + 3) (Fin 2 → K)) := Module.finrank_zero_iff.mp hfin
    exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- Conjugacy of `extMap r` along an equivalence `e : M ≃ₗ[K] N`. -/
noncomputable def extMapEquiv (r : ℕ) (e : M ≃ₗ[K] N) : (⋀[K]^r M) ≃ₗ[K] (⋀[K]^r N) :=
  LinearEquiv.ofLinearMap
    (exteriorPower.map r e.toLinearMap)
    (exteriorPower.map r e.symm.toLinearMap)
    (by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp [exteriorPower.map_apply_ιMulti, Function.comp_def])
    (by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp [exteriorPower.map_apply_ιMulti, Function.comp_def])

theorem extMapEquiv_naturality (r : ℕ) {f : Module.End K M} {g : Module.End K N}
    (e : M ≃ₗ[K] N) (he : ∀ x, e (f x) = g (e x)) (z : ⋀[K]^r M) :
    extMapEquiv r e (extMap r f z) = extMap r g (extMapEquiv r e z) := by
  have h : (extMapEquiv r e).toLinearMap.comp (extMap r f) =
      (extMap r g).comp (extMapEquiv r e).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorPower.map r e.toLinearMap (exteriorPower.map r f (exteriorPower.ιMulti K r v)) =
      exteriorPower.map r g (exteriorPower.map r e.toLinearMap (exteriorPower.ιMulti K r v))
    simp only [exteriorPower.map_apply_ιMulti]
    congr 1
    funext i
    exact he (v i)
  exact LinearMap.congr_fun h z

/-- Projection `⋀^0 (Fin 2 → K) →ₗ[K] K` sending `ιMulti K 0 Fin.elim0 ↦ 1`. -/
noncomputable def k2Proj0 (K : Type*) [Field K] : (⋀[K]^0 (Fin 2 → K)) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.mk (MultilinearMap.mk' (fun _ ↦ (1 : K))
      (fun _ i _ _ ↦ Fin.elim0 i) (fun _ i _ _ ↦ Fin.elim0 i))
      (fun _ i _ _ _ ↦ Fin.elim0 i))

theorem k2Proj0_apply (K : Type*) [Field K] :
    k2Proj0 K (exteriorPower.ιMulti K 0 Fin.elim0) = 1 := by
  simp [k2Proj0]

/-- Determinant projection `⋀^2 (Fin 2 → K) →ₗ[K] K` sending `e_0 ∧ e_1 ↦ 1`. -/
noncomputable def k2Proj2 (K : Type*) [Field K] : (⋀[K]^2 (Fin 2 → K)) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.mk
      (MultilinearMap.mk' (fun v : Fin 2 → (Fin 2 → K) ↦ v 0 0 * v 1 1 - v 0 1 * v 1 0)
        (fun v j x y ↦ by
          rcases j with ⟨j, hj⟩
          by_cases hj0 : j = 0
          · subst hj0
            have h0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
            rw [h0]; simp; ring
          · have hj1 : j = 1 := by omega
            subst hj1
            have h1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
            rw [h1]; simp; ring)
        (fun v j c x ↦ by
          rcases j with ⟨j, hj⟩
          by_cases hj0 : j = 0
          · subst hj0
            have h0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
            rw [h0]; simp; ring
          · have hj1 : j = 1 := by omega
            subst hj1
            have h1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
            rw [h1]; simp; ring))
      (fun v i j hv hij ↦ by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        have hne : i ≠ j := fun h ↦ hij (Fin.ext h)
        by_cases hi0 : i = 0
        · subst hi0
          have hj1 : j = 1 := by omega
          subst hj1
          have h01 : v 0 = v 1 := hv
          change v 0 0 * v 1 1 - v 0 1 * v 1 0 = 0
          rw [h01]; ring
        · have hi1 : i = 1 := by omega
          have hj0 : j = 0 := by omega
          subst hi1; subst hj0
          have h10 : v 1 = v 0 := hv
          change v 0 0 * v 1 1 - v 0 1 * v 1 0 = 0
          rw [h10]; ring))

theorem k2Proj2_apply (K : Type*) [Field K] :
    k2Proj2 K (exteriorPower.ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1]) = 1 := by
  simp [k2Proj2]

end ExtMapHelpers

section KouwenhovenK2

variable {K : Type*} [Field K]

private lemma shift_apply_coord (m : ℕ) (v : Fin m → K) (i : Fin m) :
    shift K m v i = if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0 := by
  simp only [shift, LinearMap.pi_apply]
  split_ifs <;> simp

/-- Vector-space splitting `Fin (q + 1) → K ≃ₗ[K] (Fin 2 → K) × (Fin (q - 1) → K)` separating
coordinates `(0, q)` from `1, ..., q - 1` (for any `1 ≤ q`). -/
def k2SplitEquiv (K : Type*) [Field K] (q : ℕ) (hq : 1 ≤ q) :
    (Fin (q + 1) → K) ≃ₗ[K] (Fin 2 → K) × (Fin (q - 1) → K) where
  toFun v := (![v 0, v ⟨q, Nat.lt_succ_self q⟩], fun j ↦ v ⟨j.1 + 1, by omega⟩)
  map_add' _ _ := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
  map_smul' _ _ := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
  invFun p i :=
    if h0 : i.1 = 0 then p.1 0
    else if hq' : i.1 = q then p.1 1
    else p.2 ⟨i.1 - 1, by omega⟩
  left_inv v := by
    funext i
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte, Matrix.cons_val_zero]
      congr 1; exact Fin.ext h0.symm
    · by_cases hq' : i.1 = q
      · simp only [h0, ↓reduceDIte]
        simp only [hq', ↓reduceDIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        congr 1; exact Fin.ext hq'.symm
      · simp only [h0, hq', ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · fin_cases i
      · simp
      · have hq0 : q ≠ 0 := by omega
        simp [hq0]
    · have h1 : j.1 + 1 ≠ 0 := by omega
      have h2 : j.1 + 1 ≠ q := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1

/-- Under `k2SplitEquiv`, `jordanBlock K (q + 1) ^ q` becomes `prodMap (jordanBlock K 2) 1`
when `q = p ^ k` in characteristic `p`. -/
theorem k2SplitEquiv_pow (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ)
    (v : Fin (p ^ k + 1) → K) :
    let q := p ^ k
    have hq : 1 ≤ q := pow_pos (Fact.out : p.Prime).pos k
    k2SplitEquiv K q hq (((jordanBlock K (q + 1)) ^ q) v) =
      LinearMap.prodMap (jordanBlock K 2) (1 : Module.End K (Fin (q - 1) → K))
        (k2SplitEquiv K q hq v) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  have hpow : (jordanBlock K (q + 1)) ^ q = 1 + shift K (q + 1) ^ q := by
    have h := sub_one_pow_prime_pow p (jordanBlock K (q + 1)) k
    rw [jordanBlock_sub_one] at h
    exact eq_add_of_sub_eq' h.symm
  have hval : ∀ i : Fin (q + 1),
      (((jordanBlock K (q + 1)) ^ q) v) i =
        v i + if i.1 = 0 then v ⟨q, Nat.lt_succ_self q⟩ else 0 := fun i ↦ by
    rw [hpow, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, shift_pow_apply]
    congr 1
    by_cases h0 : i.1 = 0
    · have hlt : 0 + q < q + 1 := by omega
      simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
      exact congrArg v (Fin.ext (by simp))
    · have hlt : ¬ i.1 + q < q + 1 := by omega
      simp [hlt, h0]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · fin_cases i
    · change (((jordanBlock K (q + 1)) ^ q) v) 0 =
        (jordanBlock K 2 ![v 0, v ⟨q, Nat.lt_succ_self q⟩]) 0
      rw [hval 0]
      simp [jordanBlock, shift]
    · change (((jordanBlock K (q + 1)) ^ q) v) ⟨q, Nat.lt_succ_self q⟩ =
        (jordanBlock K 2 ![v 0, v ⟨q, Nat.lt_succ_self q⟩]) 1
      rw [hval ⟨q, Nat.lt_succ_self q⟩]
      have hq0 : q ≠ 0 := by omega
      simp [jordanBlock, shift, hq0]
  · change (((jordanBlock K (q + 1)) ^ q) v) ⟨j.1 + 1, by omega⟩ = v ⟨j.1 + 1, by omega⟩
    rw [hval ⟨j.1 + 1, by omega⟩]
    simp

/-- The full `u^q`-equivariant decomposition of `⋀[K]^r (Fin (q + 1) → K)` into direct summands
indexed by `i : Fin (r + 1)`. -/
noncomputable def k2ExtDecomp (K : Type*) [Field K] (q : ℕ) (hq : 1 ≤ q) (r : ℕ) :
    (⋀[K]^r (Fin (q + 1) → K)) ≃ₗ[K]
      ∀ i : Fin (r + 1), (⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K)) :=
  (extMapEquiv r (k2SplitEquiv K q hq)).trans (extProdEquiv K (Fin 2 → K) (Fin (q - 1) → K) r).symm

theorem k2ExtDecomp_pow (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ)
    (z : ⋀[K]^r (Fin (p ^ k + 1) → K)) :
    let q := p ^ k
    have hq : 1 ≤ q := pow_pos (Fact.out : p.Prime).pos k
    k2ExtDecomp K q hq r (((extMap r (jordanBlock K (q + 1))) ^ q) z) =
      LinearMap.piMap (fun i : Fin (r + 1) ↦
        TensorProduct.map (extMap i.1 (jordanBlock K 2))
          (1 : Module.End K (⋀[K]^(r - i.1) (Fin (q - 1) → K))))
        (k2ExtDecomp K q hq r z) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  have hext1 : ∀ t, extMap t (1 : Module.End K (Fin (q - 1) → K)) = 1 := fun t ↦ by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp [extMap]
  let E := extProdEquiv K (Fin 2 → K) (Fin (q - 1) → K) r
  have hE : ∀ y, E.symm (extMap r (LinearMap.prodMap (jordanBlock K 2) 1) y) =
      LinearMap.piMap (fun i : Fin (r + 1) ↦
        TensorProduct.map (extMap i.1 (jordanBlock K 2))
          (1 : Module.End K (⋀[K]^(r - i.1) (Fin (q - 1) → K)))) (E.symm y) := fun y ↦ by
    apply E.injective
    rw [E.apply_symm_apply]
    have hnat := extProdEquiv_naturality (jordanBlock K 2)
      (1 : Module.End K (Fin (q - 1) → K)) r (E.symm y)
    rw [E.apply_symm_apply] at hnat
    simpa only [hext1] using hnat.symm
  simp only [k2ExtDecomp, LinearEquiv.trans_apply]
  rw [extMap_pow, extMapEquiv_naturality r (k2SplitEquiv K q hq) (k2SplitEquiv_pow p k), hE]

/-- **Square-zero property for `Λ^r(J_{q+1})`** (`results/half-spin-oddp-n1-extend.md` §4.2,
`632c10a`): `((extMap r (jordanBlock K (p^k + 1))) ^ (p^k) - 1) ^ 2 = 0`. -/
theorem extMap_jordanBlock_succ_prime_pow_sub_one_sq (p : ℕ) [Fact p.Prime] [CharP K p]
    (k r : ℕ) :
    ((extMap r (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1) ^ 2 = 0 := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let D := (extMap r (jordanBlock K (q + 1))) ^ q - 1
  let D' : ∀ i : Fin (r + 1),
      Module.End K ((⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K))) :=
    fun i ↦ TensorProduct.map (extMap i.1 (jordanBlock K 2) - 1) 1
  have hD : ∀ z, k2ExtDecomp K q hq r (D z) = LinearMap.piMap D' (k2ExtDecomp K q hq r z) := by
    intro z
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, k2ExtDecomp_pow p k r z]
    ext i
    change TensorProduct.map (extMap i.1 (jordanBlock K 2)) 1 (k2ExtDecomp K q hq r z i) -
        k2ExtDecomp K q hq r z i = D' i (k2ExtDecomp K q hq r z i)
    dsimp [D']
    have hsub : TensorProduct.map (extMap i.1 (jordanBlock K 2) - 1)
        (1 : Module.End K (⋀[K]^(r - i.1) (Fin (q - 1) → K))) =
        TensorProduct.map (extMap i.1 (jordanBlock K 2)) 1 - 1 := by
      apply TensorProduct.ext'
      intro a b
      simp [TensorProduct.sub_tmul]
    rw [hsub]
    rfl
  refine LinearMap.ext fun z ↦ (k2ExtDecomp K q hq r).injective ?_
  rw [LinearMap.zero_apply, map_zero, sq, Module.End.mul_apply, hD, hD]
  ext i
  change D' i (D' i (k2ExtDecomp K q hq r z i)) = 0
  have hsq : D' i * D' i = 0 := by
    dsimp [D']
    change (TensorProduct.map (extMap i.1 (jordanBlock K 2) - 1) 1).comp
      (TensorProduct.map (extMap i.1 (jordanBlock K 2) - 1) 1) = 0
    rw [← TensorProduct.map_comp]
    have h0 : (extMap i.1 (jordanBlock K 2) - 1).comp (extMap i.1 (jordanBlock K 2) - 1) = 0 :=
      by simpa [sq, Module.End.mul_eq_comp] using extMap_jordanBlock_two_sub_one_sq (K := K) i.1
    rw [h0, TensorProduct.map_zero_left]
  exact LinearMap.congr_fun hsq (k2ExtDecomp K q hq r z i)

/-- Helper: `blockCount (f ⊗ 1_N) c = blockCount f c * finrank K N`. -/
theorem blockCount_tensor_id_right {A N : Type*} [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (f : Module.End K A) (c : ℕ) :
    blockCount (TensorProduct.map f (1 : Module.End K N)) c =
      blockCount f c * finrank K N := by
  let b := Module.finBasis K N
  have he1 : ∀ y : N, b.equivFun ((1 : Module.End K N) y) =
      LinearMap.piMap (fun _ : Fin (finrank K N) ↦ (1 : Module.End K K)) (b.equivFun y) :=
    fun _ ↦ rfl
  rw [blockCount_tensor_conj (f := f) (f' := f) (g := (1 : Module.End K N))
      (g' := LinearMap.piMap fun _ : Fin (finrank K N) ↦ (1 : Module.End K K))
      (LinearEquiv.refl K A) b.equivFun (fun _ ↦ rfl) he1 c,
    blockCount_tensor_piMap_right]
  simp only [blockCount_tensor_one_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]

/-- Helper: exact dimension of `BottomLayer (TensorProduct.map (extMap i J_2 - 1) 1) c`. -/
private lemma finrank_bottomLayer_extJ2_tensor (i : ℕ) {N : Type*} [AddCommGroup N] [Module K N]
    [FiniteDimensional K N] (c : ℕ) (hc : c = 1 ∨ c = 2) :
    finrank K (BottomLayer (TensorProduct.map (extMap i (jordanBlock K 2) - 1)
        (1 : Module.End K N)) c) =
      if c = 1 then (if i = 0 ∨ i = 2 then finrank K N else 0)
      else (if i = 1 then finrank K N else 0) := by
  have hD_eq : TensorProduct.map (extMap i (jordanBlock K 2) - 1) (1 : Module.End K N) =
      TensorProduct.map (extMap i (jordanBlock K 2)) 1 - 1 := by
    apply TensorProduct.ext'
    intro a b
    simp [TensorProduct.sub_tmul]
  rw [hD_eq, finrank_bottomLayer_eq_blockCount _ (by rcases hc with rfl | rfl <;> omega),
    blockCount_tensor_id_right]
  match i with
  | 0 =>
    rw [extMap_zero]
    have hdim : finrank K (⋀[K]^0 (Fin 2 → K)) = 1 := by
      rw [exteriorPower.finrank_eq]; simp
    have hbc : blockCount (1 : Module.End K (⋀[K]^0 (Fin 2 → K))) c = if c = 1 then 1 else 0 := by
      let e0 : (⋀[K]^0 (Fin 2 → K)) ≃ₗ[K] (Fin 1 → K) :=
        ((Module.finBasis K _).equivFun).trans (LinearEquiv.funCongrLeft K K (finCongr hdim.symm))
      have he0 : ∀ x, e0 ((1 : Module.End K _) x) = jordanBlock K 1 (e0 x) := fun x ↦ by
        funext j; fin_cases j; simp [jordanBlock, shift]
      rw [blockCount_conj' _ _ e0 he0 c, blockCount_jordanBlock K (by decide : 0 < 1) c]
    rw [hbc]
    rcases hc with rfl | rfl <;> simp
  | 1 =>
    rw [blockCount_conj' (extMap 1 (jordanBlock K 2)) (jordanBlock K 2)
        (extOneEquiv K (Fin 2 → K)) (extOneEquiv_map (jordanBlock K 2)) c,
      blockCount_jordanBlock K (by decide : 0 < 2) c]
    rcases hc with rfl | rfl <;> simp
  | 2 =>
    rw [extMap_two_jordanBlock_two]
    have hdim : finrank K (⋀[K]^2 (Fin 2 → K)) = 1 := by
      rw [exteriorPower.finrank_eq, finrank_fin_fun]; decide
    have hbc : blockCount (1 : Module.End K (⋀[K]^2 (Fin 2 → K))) c = if c = 1 then 1 else 0 := by
      let e2 : (⋀[K]^2 (Fin 2 → K)) ≃ₗ[K] (Fin 1 → K) :=
        ((Module.finBasis K _).equivFun).trans (LinearEquiv.funCongrLeft K K (finCongr hdim.symm))
      have he2 : ∀ x, e2 ((1 : Module.End K _) x) = jordanBlock K 1 (e2 x) := fun x ↦ by
        funext j; fin_cases j; simp [jordanBlock, shift]
      rw [blockCount_conj' _ _ e2 he2 c, blockCount_jordanBlock K (by decide : 0 < 1) c]
    rw [hbc]
    rcases hc with rfl | rfl <;> simp
  | n + 3 =>
    have hfin : finrank K (⋀[K]^(n + 3) (Fin 2 → K)) = 0 := by
      rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_eq_zero_of_lt (by omega)]
    have : Subsingleton (⋀[K]^(n + 3) (Fin 2 → K)) := Module.finrank_zero_iff.mp hfin
    rw [blockCount_of_subsingleton _ c, zero_mul]
    rcases hc with rfl | rfl <;> simp

/-- Exact dimensions of `F_1(Λ^r J_{q+1})` and `F_2(Λ^r J_{q+1})`. -/
theorem finrank_bottomLayer_extMap_jordanBlock_succ_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    (k r : ℕ) :
    let q := p ^ k
    let D := (extMap r (jordanBlock K (q + 1))) ^ q - 1
    finrank K (BottomLayer D 2) = (if 1 ≤ r then (q - 1).choose (r - 1) else 0) ∧
    finrank K (BottomLayer D 1) =
      (q - 1).choose r + (if 2 ≤ r then (q - 1).choose (r - 2) else 0) := by
  classical
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let D := (extMap r (jordanBlock K (q + 1))) ^ q - 1
  let D' : ∀ i : Fin (r + 1),
      Module.End K ((⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K))) :=
    fun i ↦ TensorProduct.map (extMap i.1 (jordanBlock K 2) - 1) 1
  have hD : ∀ z, k2ExtDecomp K q hq r (D z) = LinearMap.piMap D' (k2ExtDecomp K q hq r z) := by
    intro z
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, k2ExtDecomp_pow p k r z]
    ext i
    change TensorProduct.map (extMap i.1 (jordanBlock K 2)) 1 (k2ExtDecomp K q hq r z i) -
        k2ExtDecomp K q hq r z i = D' i (k2ExtDecomp K q hq r z i)
    dsimp [D']
    have hsub : TensorProduct.map (extMap i.1 (jordanBlock K 2) - 1)
        (1 : Module.End K (⋀[K]^(r - i.1) (Fin (q - 1) → K))) =
        TensorProduct.map (extMap i.1 (jordanBlock K 2)) 1 - 1 := by
      apply TensorProduct.ext'
      intro a b
      simp [TensorProduct.sub_tmul]
    rw [hsub]; rfl
  have hfin_c : ∀ c, c = 1 ∨ c = 2 →
      finrank K (BottomLayer D c) =
        ∑ i : Fin (r + 1),
          if c = 1 then (if i.1 = 0 ∨ i.1 = 2 then (q - 1).choose (r - i.1) else 0)
          else (if i.1 = 1 then (q - 1).choose (r - i.1) else 0) := fun c hc ↦ by
    let e := (bottomLayerEquiv D (LinearMap.piMap D') (k2ExtDecomp K q hq r) hD c).trans
      (bottomLayerPiEquiv D' c)
    rw [e.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finrank_bottomLayer_extJ2_tensor i.1 c hc, exteriorPower.finrank_eq, finrank_fin_fun]
  constructor
  · rw [hfin_c 2 (Or.inr rfl)]
    simp only [OfNat.ofNat_ne_one, ↓reduceIte]
    by_cases hr1 : 1 ≤ r
    · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (r + 1))]
      · simp [hr1]; rfl
      · intro i _ hne
        have : i.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hr1, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have : i.1 ≠ 1 := by omega
      simp [this]
  · rw [hfin_c 1 (Or.inl rfl)]
    simp only [↓reduceIte]
    by_cases hr2 : 2 ≤ r
    · have hne : (0 : Fin (r + 1)) ≠ ⟨2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hsub : ({(0 : Fin (r + 1)), ⟨2, by omega⟩} : Finset (Fin (r + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]; simp [hr2]; rfl
      · intro i _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have h0 : i.1 ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
        have h2 : i.1 ≠ 2 := fun h ↦ hnot.2 (Fin.ext h)
        simp [h0, h2]
    · simp only [hr2, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · simp; rfl
      · intro i _ hne
        have h0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        have h2 : i.1 ≠ 2 := by omega
        simp [h0, h2]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Inclusion `ιW̄ : (Fin (q - 1) → K) →ₗ[K] (Fin (q + 1) → K)` at coordinates `1, ..., q - 1`. -/
def k2EmbW (K : Type*) [Field K] (q : ℕ) (hq : 1 ≤ q) :
    (Fin (q - 1) → K) →ₗ[K] (Fin (q + 1) → K) :=
  (k2SplitEquiv K q hq).symm.toLinearMap.comp (LinearMap.inr K (Fin 2 → K) (Fin (q - 1) → K))

/-- Inclusion `ι₂ : (Fin 2 → K) →ₗ[K] (Fin (q + 1) → K)` at coordinates `0, q`. -/
def k2Emb2 (K : Type*) [Field K] (q : ℕ) (hq : 1 ≤ q) :
    (Fin 2 → K) →ₗ[K] (Fin (q + 1) → K) :=
  (k2SplitEquiv K q hq).symm.toLinearMap.comp (LinearMap.inl K (Fin 2 → K) (Fin (q - 1) → K))

/-- Basis vectors `e_0` and `e_q` in `Fin (q + 1) → K`. -/
def k2e0 (K : Type*) [Field K] (q : ℕ) : Fin (q + 1) → K := Pi.single 0 1
def k2eq (K : Type*) [Field K] (q : ℕ) : Fin (q + 1) → K := Pi.single ⟨q, Nat.lt_succ_self q⟩ 1

theorem k2EmbW_apply (q : ℕ) (hq : 1 ≤ q) (w : Fin (q - 1) → K) (i : Fin (q + 1)) :
    k2EmbW K q hq w i =
      if h : 1 ≤ i.1 ∧ i.1 < q then w ⟨i.1 - 1, by omega⟩ else 0 := by
  change (if h0 : i.1 = 0 then (0 : Fin 2 → K) 0 else if hq' : i.1 = q then (0 : Fin 2 → K) 1
    else w ⟨i.1 - 1, by omega⟩) = _
  by_cases h0 : i.1 = 0
  · simp [h0]
  · by_cases hq' : i.1 = q
    · simp [hq']
    · have hy : 1 ≤ i.1 ∧ i.1 < q := by omega
      simp [h0, hq', hy]

theorem k2SplitEquiv_k2e0 (q : ℕ) (hq : 1 ≤ q) :
    k2SplitEquiv K q hq (k2e0 K q) = (Pi.single 0 1, 0) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · fin_cases i
    · simp [k2SplitEquiv, k2e0]
    · have hne : (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [k2SplitEquiv, k2e0, Pi.single_eq_of_ne hne]
  · simp [k2SplitEquiv, k2e0]

theorem k2SplitEquiv_k2eq (q : ℕ) (hq : 1 ≤ q) :
    k2SplitEquiv K q hq (k2eq K q) = (Pi.single 1 1, 0) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · fin_cases i
    · have hne : (0 : Fin (q + 1)) ≠ ⟨q, Nat.lt_succ_self q⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [k2SplitEquiv, k2eq, Pi.single_eq_of_ne hne]
    · simp [k2SplitEquiv, k2eq]
  · have hne : (⟨j.1 + 1, by omega⟩ : Fin (q + 1)) ≠ ⟨q, Nat.lt_succ_self q⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [k2SplitEquiv, k2eq, Pi.single_eq_of_ne hne]

theorem k2SplitEquiv_k2EmbW (q : ℕ) (hq : 1 ≤ q) (w : Fin (q - 1) → K) :
    k2SplitEquiv K q hq (k2EmbW K q hq w) = (0, w) := by
  simp [k2EmbW]

theorem k2SplitEquiv_k2Emb2 (q : ℕ) (hq : 1 ≤ q) (v : Fin 2 → K) :
    k2SplitEquiv K q hq (k2Emb2 K q hq v) = (v, 0) := by
  simp [k2Emb2]

theorem k2Emb2_e0 (q : ℕ) (hq : 1 ≤ q) : k2Emb2 K q hq (Pi.single 0 1) = k2e0 K q := by
  apply (k2SplitEquiv K q hq).injective
  rw [k2SplitEquiv_k2Emb2, k2SplitEquiv_k2e0]

theorem k2Emb2_e1 (q : ℕ) (hq : 1 ≤ q) : k2Emb2 K q hq (Pi.single 1 1) = k2eq K q := by
  apply (k2SplitEquiv K q hq).injective
  rw [k2SplitEquiv_k2Emb2, k2SplitEquiv_k2eq]

/-- Unified coordinate read-off under `k2ExtDecomp`: for any `a ≤ r`, `u ∈ Λ^a(K^2)`,
`x ∈ Λ^(r - a)(W̄)`, the wedged image sits solely in slot `a` as `u ⊗ₜ x`. -/
private lemma k2ExtDecomp_wedge (q : ℕ) (hq : 1 ≤ q) (r a : ℕ) (ha : a ≤ r)
    (u : ⋀[K]^a (Fin 2 → K)) (x : ⋀[K]^(r - a) (Fin (q - 1) → K)) :
    k2ExtDecomp K q hq r
        (LinearEquiv.ofEq _ _
          (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) (Nat.add_sub_of_le ha))
          (exteriorPower.wedge K (Fin (q + 1) → K) a (r - a)
            (exteriorPower.map a (k2Emb2 K q hq) u)
            (exteriorPower.map (r - a) (k2EmbW K q hq) x))) =
      Pi.single (M := fun i : Fin (r + 1) ↦
          (⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K)))
        ⟨a, by omega⟩ (u ⊗ₜ[K] x) := by
  classical
  let castV := LinearEquiv.ofEq _ _
    (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) (Nat.add_sub_of_le ha))
  let LHS : (⋀[K]^a (Fin 2 → K)) →ₗ[K] (⋀[K]^(r - a) (Fin (q - 1) → K)) →ₗ[K]
      (∀ i : Fin (r + 1), (⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K))) :=
    ((exteriorPower.wedge K (Fin (q + 1) → K) a (r - a)).compl₁₂
      (exteriorPower.map a (k2Emb2 K q hq))
      (exteriorPower.map (r - a) (k2EmbW K q hq))).compr₂
      ((k2ExtDecomp K q hq r).toLinearMap.comp castV.toLinearMap)
  let RHS : (⋀[K]^a (Fin 2 → K)) →ₗ[K] (⋀[K]^(r - a) (Fin (q - 1) → K)) →ₗ[K]
      (∀ i : Fin (r + 1), (⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K))) :=
    (TensorProduct.mk K (⋀[K]^a (Fin 2 → K)) (⋀[K]^(r - a) (Fin (q - 1) → K))).compr₂
      (LinearMap.single K
        (fun i : Fin (r + 1) ↦ (⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K)))
        ⟨a, by omega⟩)
  suffices h : LHS = RHS from LinearMap.congr_fun (LinearMap.congr_fun h u) x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  apply (extProdEquiv K (Fin 2 → K) (Fin (q - 1) → K) r).injective
  simp only [LinearMap.compAlternatingMap_apply, LHS, RHS, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.single_apply, TensorProduct.mk_apply,
    k2ExtDecomp, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe]
  change exteriorPower.map r (k2SplitEquiv K q hq).toLinearMap
      (castV (exteriorPower.wedge K (Fin (q + 1) → K) a (r - a)
        (exteriorPower.map a (k2Emb2 K q hq) (exteriorPower.ιMulti K a v))
        (exteriorPower.map (r - a) (k2EmbW K q hq) (exteriorPower.ιMulti K (r - a) w)))) =
    extProdTo K (Fin 2 → K) (Fin (q - 1) → K) r _
  simp only [extProdTo, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single (⟨a, by omega⟩ : Fin (r + 1))]
  · simp only [Pi.single_eq_same, exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti, castV]
    rw [extProdSummand_tmul_ιMulti r ⟨a, by omega⟩ v w]
    have hmap_cast : ∀ {m n : ℕ} (hmn : m = n) (z : ⋀[K]^m (Fin (q + 1) → K)),
        exteriorPower.map n (k2SplitEquiv K q hq).toLinearMap
          (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hmn) z) =
        LinearEquiv.ofEq _ _
          (congrArg (fun d ↦ ⋀[K]^d ((Fin 2 → K) × (Fin (q - 1) → K))) hmn)
          (exteriorPower.map m (k2SplitEquiv K q hq).toLinearMap z) := by
      intro m n hmn z; subst hmn; rfl
    rw [hmap_cast (Nat.add_sub_of_le ha), exteriorPower.map_apply_ιMulti]
    congr 2
    funext t
    refine Fin.addCases (m := a) (n := r - a) ?_ ?_ t
    · intro j; simp [k2SplitEquiv_k2Emb2 q hq]
    · intro j; simp [k2SplitEquiv_k2EmbW q hq]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Action of `jordanBlock K (q + 1)` on `k2e0`, `k2EmbW`, and `k2eq`. -/
theorem jordanBlock_k2e0 (q : ℕ) : jordanBlock K (q + 1) (k2e0 K q) = k2e0 K q := by
  funext i
  simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
    shift_apply_coord, k2e0]
  split_ifs with hlt
  · simp
  · simp

theorem jordanBlock_k2EmbW (q : ℕ) (hq : 1 ≤ q) (w : Fin (q - 1) → K) :
    jordanBlock K (q + 1) (k2EmbW K q hq w) =
      k2EmbW K q hq (jordanBlock K (q - 1) w) +
        (if h : 0 < q - 1 then w ⟨0, h⟩ else 0) • k2e0 K q := by
  funext i
  simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply, Pi.smul_apply,
    shift_apply_coord, k2e0]
  by_cases h0 : i.1 = 0
  · have hi0 : i = 0 := Fin.ext h0
    subst hi0
    have hlt : (0 : Fin (q + 1)).1 + 1 < q + 1 := by simp; omega
    simp only [hlt, ↓reduceDIte, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [k2EmbW_apply, k2EmbW_apply, k2EmbW_apply]
    have hn0 : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) < q) := by omega
    simp only [Fin.val_zero, zero_add, hn0, ↓reduceDIte, zero_add]
    by_cases hq1 : 0 < q - 1
    · have hc : 1 ≤ (1 : ℕ) ∧ (1 : ℕ) < q := by omega
      simp [hq1, hc]
    · have h1q : ¬ (1 : ℕ) < q := by omega
      simp [hq1, h1q]
  · have hne0 : i ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
    rw [Pi.single_eq_of_ne hne0, smul_zero, add_zero]
    by_cases hq' : i.1 = q
    · rw [k2EmbW_apply, k2EmbW_apply]
      simp [hq']
    · have hc : 1 ≤ i.1 ∧ i.1 < q := by omega
      have hlt : i.1 + 1 < q + 1 := by omega
      rw [k2EmbW_apply, k2EmbW_apply]
      simp only [hc, hlt, ↓reduceDIte, Pi.add_apply]
      congr 1
      rw [k2EmbW_apply, shift_apply_coord]
      by_cases hnext : i.1 - 1 + 1 < q - 1
      · have hc2 : 1 ≤ i.1 + 1 ∧ i.1 + 1 < q := by omega
        simp only [hc2, hnext, ↓reduceDIte]
        exact congrArg w (Fin.ext (by dsimp; omega))
      · have hltq : ¬ i.1 + 1 < q := by omega
        simp [hltq, hnext]

theorem jordanBlock_k2eq (q : ℕ) (hq : 1 ≤ q) :
    ∃ v : Fin (q + 1) → K,
      (v = k2e0 K q ∨ ∃ w : Fin (q - 1) → K, v = k2EmbW K q hq w) ∧
      jordanBlock K (q + 1) (k2eq K q) = k2eq K q + v := by
  by_cases hq1 : q = 1
  · refine ⟨k2e0 K q, Or.inl rfl, ?_⟩
    funext i
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
      shift_apply_coord, k2eq, k2e0]
    congr 1
    by_cases h0 : i.1 = 0
    · have hi0 : i = 0 := Fin.ext h0; subst hi0
      have hlt : 0 + 1 < q + 1 := by omega
      have hfin : (⟨0 + 1, hlt⟩ : Fin (q + 1)) = ⟨q, Nat.lt_succ_self q⟩ :=
        Fin.ext (by dsimp; omega)
      simp [hlt, hfin]
    · have hiq : i.1 = 1 := by omega
      have hlt : ¬ i.1 + 1 < q + 1 := by omega
      have hne0 : i ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
      simp [hlt, Pi.single_eq_of_ne hne0]
  · let w : Fin (q - 1) → K := Pi.single ⟨q - 2, by omega⟩ 1
    refine ⟨k2EmbW K q hq w, Or.inr ⟨w, rfl⟩, ?_⟩
    funext i
    simp only [jordanBlock, LinearMap.add_apply, Module.End.one_apply, Pi.add_apply,
      shift_apply_coord, k2eq, k2EmbW_apply]
    congr 1
    by_cases hlt : i.1 + 1 < q + 1
    · simp only [hlt, ↓reduceDIte]
      by_cases hiq : i.1 = q - 1
      · have hfin : (⟨i.1 + 1, hlt⟩ : Fin (q + 1)) = ⟨q, Nat.lt_succ_self q⟩ :=
          Fin.ext (by dsimp; omega)
        have hc : 1 ≤ i.1 ∧ i.1 < q := by omega
        have hfin2 : (⟨i.1 - 1, by omega⟩ : Fin (q - 1)) = ⟨q - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp [hfin, hc, w, hfin2]
      · have hne : (⟨i.1 + 1, hlt⟩ : Fin (q + 1)) ≠ ⟨q, Nat.lt_succ_self q⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne]
        split_ifs with hc
        · have hne2 : (⟨i.1 - 1, by omega⟩ : Fin (q - 1)) ≠ ⟨q - 2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [w, Pi.single_eq_of_ne hne2]
        · rfl
    · have hn : ¬ (1 ≤ i.1 ∧ i.1 < q) := by omega
      simp [hlt, hn]

/-- Helper: `e_0 ∧ ιW̄(x)` lies in `im D` on `Λ^(1 + r)(J_{q+1})`. -/
private lemma k2_e0_wedge_mem_range_D (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ)
    (x : ⋀[K]^r (Fin (p ^ k - 1) → K)) :
    exteriorPower.wedge K (Fin (p ^ k + 1) → K) 1 r
        (exteriorPower.ιMulti K 1 ![k2e0 K (p ^ k)])
        (exteriorPower.map r (k2EmbW K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)) x) ∈
      LinearMap.range ((extMap (1 + r) (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let D := (extMap (1 + r) (jordanBlock K (q + 1))) ^ q - 1
  refine ⟨exteriorPower.wedge K (Fin (q + 1) → K) 1 r
      (exteriorPower.ιMulti K 1 ![k2eq K q])
      (exteriorPower.map r (k2EmbW K q hq) x), ?_⟩
  let L₁ : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^(1 + r) (Fin (q + 1) → K)) :=
    D.comp (((exteriorPower.wedge K (Fin (q + 1) → K) 1 r)
        (exteriorPower.ιMulti K 1 ![k2eq K q])).comp (exteriorPower.map r (k2EmbW K q hq)))
  let L₂ : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^(1 + r) (Fin (q + 1) → K)) :=
    ((exteriorPower.wedge K (Fin (q + 1) → K) 1 r)
        (exteriorPower.ιMulti K 1 ![k2e0 K q])).comp (exteriorPower.map r (k2EmbW K q hq))
  suffices h : L₁ = L₂ from LinearMap.congr_fun h x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  simp only [LinearMap.compAlternatingMap_apply, L₁, L₂, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti, D, LinearMap.sub_apply,
    Module.End.one_apply]
  rw [extMap_pow]
  simp only [extMap, exteriorPower.map_apply_ιMulti]
  have huq_eq : ((jordanBlock K (q + 1)) ^ q) (k2eq K q) = k2eq K q + k2e0 K q := by
    apply (k2SplitEquiv K q hq).injective
    rw [k2SplitEquiv_pow p k, map_add, k2SplitEquiv_k2eq q hq, k2SplitEquiv_k2e0 q hq]
    refine Prod.ext (funext fun i ↦ ?_) (by simp)
    fin_cases i <;> simp [jordanBlock, shift]
  have huq_W : ∀ v, ((jordanBlock K (q + 1)) ^ q) (k2EmbW K q hq v) = k2EmbW K q hq v := fun v ↦ by
    apply (k2SplitEquiv K q hq).injective
    rw [k2SplitEquiv_pow p k, k2SplitEquiv_k2EmbW q hq]
    simp
  have h0eq : Fin.castAdd r (0 : Fin 1) = (0 : Fin (1 + r)) := Fin.ext rfl
  have hcomp : ((jordanBlock K (q + 1)) ^ q) ∘ Fin.append ![k2eq K q] (k2EmbW K q hq ∘ w) =
      Function.update (Fin.append ![k2eq K q] (k2EmbW K q hq ∘ w)) 0 (k2eq K q + k2e0 K q) := by
    funext i
    refine Fin.addCases (m := 1) (n := r) ?_ ?_ i
    · intro j
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      change ((jordanBlock K (q + 1)) ^ q) (k2eq K q) = _
      rw [h0eq, Function.update_self, huq_eq]
    · intro j
      have hne : Fin.natAdd 1 j ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [Fin.append_right, huq_W, Function.update_of_ne hne]
  have h0 : Function.update (Fin.append ![k2eq K q] (k2EmbW K q hq ∘ w)) 0 (k2eq K q) =
      Fin.append ![k2eq K q] (k2EmbW K q hq ∘ w) := by
    funext i
    refine Fin.addCases (m := 1) (n := r) ?_ ?_ i
    · intro j
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      rw [h0eq, Function.update_self]
      change k2eq K q = Fin.append ![k2eq K q] _ (Fin.castAdd r (0 : Fin 1))
      simp
    · intro j
      have hne : Fin.natAdd 1 j ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [Function.update_of_ne hne]
  have h1 : Function.update (Fin.append ![k2eq K q] (k2EmbW K q hq ∘ w)) 0 (k2e0 K q) =
      Fin.append ![k2e0 K q] (k2EmbW K q hq ∘ w) := by
    funext i
    refine Fin.addCases (m := 1) (n := r) ?_ ?_ i
    · intro j
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      rw [h0eq, Function.update_self]
      change k2e0 K q = Fin.append ![k2e0 K q] _ (Fin.castAdd r (0 : Fin 1))
      simp
    · intro j
      have hne : Fin.natAdd 1 j ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [Function.update_of_ne hne]
  rw [hcomp, (exteriorPower.ιMulti K (1 + r)).map_update_add, h0, h1]
  abel

/-- Helper: `e_0 ∧ ιW̄(x)` intertwines `extMap r (J_{q-1})` with `extMap (1 + r) (J_{q+1})`. -/
private lemma k2_e0_wedge_extMap (q : ℕ) (hq : 1 ≤ q) (r : ℕ)
    (x : ⋀[K]^r (Fin (q - 1) → K)) :
    extMap (1 + r) (jordanBlock K (q + 1))
      (exteriorPower.wedge K (Fin (q + 1) → K) 1 r
        (exteriorPower.ιMulti K 1 ![k2e0 K q])
        (exteriorPower.map r (k2EmbW K q hq) x)) =
    exteriorPower.wedge K (Fin (q + 1) → K) 1 r
      (exteriorPower.ιMulti K 1 ![k2e0 K q])
      (exteriorPower.map r (k2EmbW K q hq) (extMap r (jordanBlock K (q - 1)) x)) := by
  let L₁ : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^(1 + r) (Fin (q + 1) → K)) :=
    (extMap (1 + r) (jordanBlock K (q + 1))).comp
      (((exteriorPower.wedge K (Fin (q + 1) → K) 1 r)
          (exteriorPower.ιMulti K 1 ![k2e0 K q])).comp (exteriorPower.map r (k2EmbW K q hq)))
  let L₂ : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^(1 + r) (Fin (q + 1) → K)) :=
    ((exteriorPower.wedge K (Fin (q + 1) → K) 1 r)
        (exteriorPower.ιMulti K 1 ![k2e0 K q])).comp
      ((exteriorPower.map r (k2EmbW K q hq)).comp (extMap r (jordanBlock K (q - 1))))
  suffices h : L₁ = L₂ from LinearMap.congr_fun h x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  simp only [LinearMap.compAlternatingMap_apply, L₁, L₂, LinearMap.comp_apply, extMap,
    exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]
  let c : Fin r → K := fun j ↦ if h : 0 < q - 1 then w j ⟨0, h⟩ else 0
  let f : Fin (1 + r) → (Fin (q + 1) → K) :=
    Fin.append ![k2e0 K q] (fun j ↦ k2EmbW K q hq (jordanBlock K (q - 1) (w j)))
  let g : Fin (1 + r) → (Fin (q + 1) → K) :=
    Fin.append ![0] (fun j ↦ c j • k2e0 K q)
  have hfg : jordanBlock K (q + 1) ∘ Fin.append ![k2e0 K q] (k2EmbW K q hq ∘ w) = f + g := by
    funext i
    refine Fin.addCases (m := 1) (n := r) ?_ ?_ i
    · intro j; fin_cases j
      simp [f, g, jordanBlock_k2e0]
    · intro j
      simp [f, g, c, jordanBlock_k2EmbW]
  rw [hfg]
  have hadd := (exteriorPower.ιMulti K (1 + r) (M := Fin (q + 1) → K)).toMultilinearMap.map_add_univ
    f g
  change (exteriorPower.ιMulti K (1 + r)).toMultilinearMap (f + g) =
    exteriorPower.ιMulti K (1 + r) f
  rw [hadd, Finset.sum_eq_single Finset.univ]
  · change exteriorPower.ιMulti K (1 + r) (Finset.univ.piecewise f g) =
      exteriorPower.ιMulti K (1 + r) f
    congr 1; funext i; simp [Finset.piecewise]
  · intro s _ hs
    obtain ⟨t, ht⟩ : ∃ t : Fin (1 + r), t ∉ s := by
      by_contra hall; push Not at hall
      exact hs (Finset.eq_univ_iff_forall.mpr hall)
    change exteriorPower.ιMulti K (1 + r) (s.piecewise f g) = 0
    revert ht
    refine Fin.addCases (m := 1) (n := r) ?_ ?_ t
    · intro j ht
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      exact (exteriorPower.ιMulti K (1 + r)).map_coord_zero (Fin.castAdd r (0 : Fin 1))
        (by simp [Finset.piecewise, ht, g])
    · intro j ht
      by_cases h0 : (0 : Fin (1 + r)) ∈ s
      · have hne : (0 : Fin (1 + r)) ≠ Fin.natAdd 1 j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hupd : s.piecewise f g =
            Function.update (s.piecewise f g) (Fin.natAdd 1 j) (c j • k2e0 K q) := by
          funext i
          by_cases hi : i = Fin.natAdd 1 j
          · subst hi; simp [Finset.piecewise, ht, g]
          · simp [Function.update_of_ne hi]
        rw [hupd, (exteriorPower.ιMulti K (1 + r)).map_update_smul]
        have hzero : exteriorPower.ιMulti K (1 + r)
            (Function.update (s.piecewise f g) (Fin.natAdd 1 j) (k2e0 K q)) = 0 :=
          (exteriorPower.ιMulti K (1 + r)).map_eq_zero_of_eq _ (i := 0) (j := Fin.natAdd 1 j)
            (by
              rw [Function.update_of_ne hne, Function.update_self]
              simp only [Finset.piecewise, h0, ↓reduceIte, f]
              change Fin.append ![k2e0 K q] _ (Fin.castAdd r 0) = k2e0 K q
              simp) hne
        rw [hzero, smul_zero]
      · exact (exteriorPower.ιMulti K (1 + r)).map_coord_zero (0 : Fin (1 + r))
          (by
            simp only [Finset.piecewise, h0, ↓reduceIte, g]
            change Fin.append ![0] _ (Fin.castAdd r 0) = 0
            simp)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `extMap r (J_{q+1}) (ιW̄ x) - ιW̄ (extMap r J_{q-1} x) ∈ im D`. -/
private lemma k2_W_extMap_sub_mem_range_D (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ)
    (x : ⋀[K]^r (Fin (p ^ k - 1) → K)) :
    extMap r (jordanBlock K (p ^ k + 1))
        (exteriorPower.map r (k2EmbW K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)) x) -
      exteriorPower.map r (k2EmbW K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k))
        (extMap r (jordanBlock K (p ^ k - 1)) x) ∈
      LinearMap.range ((extMap r (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let D := (extMap r (jordanBlock K (q + 1))) ^ q - 1
  let Φ : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^r (Fin (q + 1) → K)) :=
    (extMap r (jordanBlock K (q + 1))).comp (exteriorPower.map r (k2EmbW K q hq)) -
      (exteriorPower.map r (k2EmbW K q hq)).comp (extMap r (jordanBlock K (q - 1)))
  change Φ x ∈ LinearMap.range D
  have hle : LinearMap.range Φ ≤ LinearMap.range D := by
    rw [LinearMap.range_le_iff_comap, eq_top_iff, ← exteriorPower.ιMulti_span, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    change Φ (exteriorPower.ιMulti K r w) ∈ LinearMap.range D
    simp only [Φ, LinearMap.sub_apply, LinearMap.comp_apply, extMap, exteriorPower.map_apply_ιMulti]
    let c : Fin r → K := fun j ↦ if h : 0 < q - 1 then w j ⟨0, h⟩ else 0
    let f : Fin r → (Fin (q + 1) → K) := fun j ↦ k2EmbW K q hq (jordanBlock K (q - 1) (w j))
    let g : Fin r → (Fin (q + 1) → K) := fun j ↦ c j • k2e0 K q
    have hfg : jordanBlock K (q + 1) ∘ (k2EmbW K q hq ∘ w) = f + g := by
      funext j; simp [f, g, c, jordanBlock_k2EmbW]
    rw [hfg]
    have hadd := (exteriorPower.ιMulti K r (M := Fin (q + 1) → K)).toMultilinearMap.map_add_univ f g
    change (exteriorPower.ιMulti K r).toMultilinearMap (f + g) -
      exteriorPower.ιMulti K r f ∈ LinearMap.range D
    rw [hadd]
    have huniv : Finset.univ ∈ (Finset.univ : Finset (Finset (Fin r))) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ huniv]
    have htop : (exteriorPower.ιMulti K r).toMultilinearMap (Finset.univ.piecewise f g) =
        exteriorPower.ιMulti K r f := by
      change exteriorPower.ιMulti K r (Finset.univ.piecewise f g) = exteriorPower.ιMulti K r f
      congr 1; funext i; simp [Finset.piecewise]
    rw [htop, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hsne : s ≠ Finset.univ := (Finset.mem_erase.mp hs).1
    change exteriorPower.ιMulti K r (s.piecewise f g) ∈ LinearMap.range D
    by_cases hcard : sᶜ.card = 1
    · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard
      have hts : t ∉ s := by
        have : t ∈ sᶜ := by rw [ht]; exact Finset.mem_singleton_self t
        exact Finset.mem_compl.mp this
      have hothers : ∀ i, i ≠ t → i ∈ s := fun i hi ↦ by
        by_contra hns
        have : i ∈ sᶜ := Finset.mem_compl.mpr hns
        rw [ht, Finset.mem_singleton] at this
        exact hi this
      have hr1 : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
      let t0 : Fin r := ⟨0, hr1⟩
      let σ : Equiv.Perm (Fin r) := Equiv.swap t0 t
      have hperm := (exteriorPower.ιMulti K r (M := Fin (q + 1) → K)).map_perm (s.piecewise f g) σ
      have hvec : exteriorPower.ιMulti K r (s.piecewise f g) =
          Equiv.Perm.sign σ • exteriorPower.ιMulti K r (s.piecewise f g ∘ σ) := by
        calc exteriorPower.ιMulti K r _
            = (1 : ℤˣ) • exteriorPower.ιMulti K r _ := (one_smul _ _).symm
          _ = (Equiv.Perm.sign σ * Equiv.Perm.sign σ) • exteriorPower.ιMulti K r _ := by
              rw [Int.units_mul_self]
          _ = Equiv.Perm.sign σ • (Equiv.Perm.sign σ • exteriorPower.ιMulti K r _) :=
              mul_smul _ _ _
          _ = _ := by rw [hperm]
      rw [hvec, Units.smul_def]
      refine Submodule.smul_of_tower_mem _ _ ?_
      have hupd : s.piecewise f g ∘ σ =
          Function.update (s.piecewise f g ∘ σ) t0 (c t • k2e0 K q) := by
        funext i
        by_cases hi : i = t0
        · subst hi; simp [σ, Finset.piecewise, hts, g]
        · simp [Function.update_of_ne hi]
      rw [hupd, (exteriorPower.ιMulti K r).map_update_smul]
      refine Submodule.smul_mem _ _ ?_
      let w' : Fin (r - 1) → (Fin (q - 1) → K) :=
        fun j ↦ jordanBlock K (q - 1) (w (σ ⟨j.1 + 1, by omega⟩))
      have hcast_eq : 1 + (r - 1) = r := by omega
      have heq_vec : exteriorPower.ιMulti K r
          (Function.update (s.piecewise f g ∘ σ) t0 (k2e0 K q)) =
          LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hcast_eq)
            (exteriorPower.wedge K (Fin (q + 1) → K) 1 (r - 1)
              (exteriorPower.ιMulti K 1 ![k2e0 K q])
              (exteriorPower.map (r - 1) (k2EmbW K q hq) (exteriorPower.ιMulti K (r - 1) w'))) := by
        rw [exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]
        have hcast_ι : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → (Fin (q + 1) → K)),
            LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hab)
              (exteriorPower.ιMulti K a u) =
            exteriorPower.ιMulti K b (u ∘ Fin.cast hab.symm) := by
          intro a b hab u; subst hab; rfl
        rw [hcast_ι hcast_eq]
        congr 1
        funext i
        by_cases hi0 : i.1 = 0
        · have hit0 : i = t0 := Fin.ext hi0
          subst hit0
          rw [Function.update_self]
          change k2e0 K q = Fin.append ![k2e0 K q] (k2EmbW K q hq ∘ w') (Fin.castAdd (r - 1) 0)
          simp
        · have hne0 : i ≠ t0 := fun h ↦ hi0 (congrArg Fin.val h)
          rw [Function.update_of_ne hne0]
          have hσne : σ i ≠ t := by
            intro h
            have : i = t0 := σ.injective (by simpa [σ] using h)
            exact hne0 this
          simp only [Function.comp_apply, Finset.piecewise, hothers (σ i) hσne, ↓reduceIte, f]
          have hfin : Fin.cast hcast_eq.symm i = Fin.natAdd 1 ⟨i.1 - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin, Fin.append_right]
          simp only [Function.comp_apply, w']
          congr 4
          exact Fin.ext (by dsimp; omega)
      rw [heq_vec]
      obtain ⟨y, hy⟩ := k2_e0_wedge_mem_range_D (K := K) p k (r - 1)
        (exteriorPower.ιMulti K (r - 1) w')
      refine ⟨LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hcast_eq) y, ?_⟩
      have hD_cast : ∀ {a b : ℕ} (hab : a = b) (u : ⋀[K]^a (Fin (q + 1) → K)),
          ((extMap b (jordanBlock K (q + 1))) ^ q - 1)
            (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hab) u) =
          LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hab)
            (((extMap a (jordanBlock K (q + 1))) ^ q - 1) u) := by
        intro a b hab u; subst hab; rfl
      rw [hD_cast hcast_eq, hy]
    · have hne_empty : sᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hsne (by simpa using congrArg Compl.compl h)
      have hgt1 : 1 < sᶜ.card := by
        have hpos := Finset.card_pos.mpr hne_empty
        omega
      obtain ⟨t₁, ht₁, t₂, ht₂, htne⟩ := Finset.one_lt_card.mp hgt1
      have ht₁s : t₁ ∉ s := Finset.mem_compl.mp ht₁
      have ht₂s : t₂ ∉ s := Finset.mem_compl.mp ht₂
      have hzero : exteriorPower.ιMulti K r (s.piecewise f g) = 0 := by
        set v₀ : Fin r → (Fin (q + 1) → K) := s.piecewise f g
        have hu1 : v₀ = Function.update v₀ t₁ (c t₁ • k2e0 K q) := by
          funext i; by_cases h : i = t₁
          · subst h; simp [v₀, ht₁s, g]
          · simp [Function.update_of_ne h]
        rw [hu1, (exteriorPower.ιMulti K r).map_update_smul]
        have hu2 : Function.update v₀ t₁ (k2e0 K q) =
            Function.update (Function.update v₀ t₁ (k2e0 K q)) t₂ (c t₂ • k2e0 K q) := by
          funext i; by_cases h : i = t₂
          · subst h; simp [Function.update_of_ne (Ne.symm htne), v₀, ht₂s, g]
          · simp [Function.update_of_ne h]
        rw [hu2, (exteriorPower.ιMulti K r).map_update_smul]
        have hz : exteriorPower.ιMulti K r
            (Function.update (Function.update v₀ t₁ (k2e0 K q)) t₂ (k2e0 K q)) = 0 :=
          (exteriorPower.ιMulti K r).map_eq_zero_of_eq _ (i := t₁) (j := t₂)
            (by rw [Function.update_of_ne htne, Function.update_self, Function.update_self]) htne
        rw [hz, smul_zero, smul_zero]
      rw [hzero]
      exact Submodule.zero_mem _
  exact hle ⟨x, rfl⟩

/-- Helper: `e_0 ∧ e_q ∧ ιW̄(x)` lies in `ker D`. -/
private lemma k2_e0eq_wedge_mem_ker_D (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ)
    (x : ⋀[K]^r (Fin (p ^ k - 1) → K)) :
    ((extMap (2 + r) (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1)
      (exteriorPower.wedge K (Fin (p ^ k + 1) → K) 2 r
        (exteriorPower.ιMulti K 2 ![k2e0 K (p ^ k), k2eq K (p ^ k)])
        (exteriorPower.map r (k2EmbW K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)) x)) = 0 := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let D := (extMap (2 + r) (jordanBlock K (q + 1))) ^ q - 1
  let Φ : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^(2 + r) (Fin (q + 1) → K)) :=
    D.comp (((exteriorPower.wedge K (Fin (q + 1) → K) 2 r)
      (exteriorPower.ιMulti K 2 ![k2e0 K q, k2eq K q])).comp
      (exteriorPower.map r (k2EmbW K q hq)))
  change Φ x = 0
  suffices h : Φ = 0 from by rw [h]; rfl
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  simp only [LinearMap.compAlternatingMap_apply, Φ, LinearMap.comp_apply, LinearMap.zero_apply,
    D, LinearMap.sub_apply, Module.End.one_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.wedge_ιMulti]
  rw [extMap_pow]
  simp only [extMap, exteriorPower.map_apply_ιMulti]
  have huq_0 : ((jordanBlock K (q + 1)) ^ q) (k2e0 K q) = k2e0 K q := by
    apply (k2SplitEquiv K q hq).injective
    rw [k2SplitEquiv_pow p k, k2SplitEquiv_k2e0 q hq]
    refine Prod.ext (funext fun i ↦ ?_) rfl
    fin_cases i <;> simp [jordanBlock, shift]
  have huq_q : ((jordanBlock K (q + 1)) ^ q) (k2eq K q) = k2eq K q + k2e0 K q := by
    apply (k2SplitEquiv K q hq).injective
    rw [k2SplitEquiv_pow p k, map_add, k2SplitEquiv_k2eq q hq, k2SplitEquiv_k2e0 q hq]
    refine Prod.ext (funext fun i ↦ ?_) (by simp)
    fin_cases i <;> simp [jordanBlock, shift]
  have huq_W : ∀ v, ((jordanBlock K (q + 1)) ^ q) (k2EmbW K q hq v) = k2EmbW K q hq v := fun v ↦ by
    apply (k2SplitEquiv K q hq).injective
    rw [k2SplitEquiv_pow p k, k2SplitEquiv_k2EmbW q hq]
    simp
  let idx1 : Fin (2 + r) := Fin.castAdd r 1
  let base : Fin (2 + r) → (Fin (q + 1) → K) :=
    Fin.append ![k2e0 K q, k2eq K q] (k2EmbW K q hq ∘ w)
  have hcomp : ((jordanBlock K (q + 1)) ^ q) ∘ base =
      Function.update base idx1 (k2eq K q + k2e0 K q) := by
    funext i
    refine Fin.addCases (m := 2) (n := r) ?_ ?_ i
    · intro j; fin_cases j
      · have hne : Fin.castAdd r (0 : Fin 2) ≠ idx1 := by
          intro h; have := congrArg Fin.val h; simp [idx1] at this
        simp [base, Function.update_of_ne hne, huq_0]
      · simp [base, idx1, huq_q]
    · intro j
      have hne : Fin.natAdd 2 j ≠ idx1 := by
        intro h; have := congrArg Fin.val h; simp [idx1] at this; omega
      simp [base, Function.update_of_ne hne, huq_W]
  have hbase : Function.update base idx1 (k2eq K q) = base := by
    funext i
    refine Fin.addCases (m := 2) (n := r) ?_ ?_ i
    · intro j; fin_cases j
      · have hne : Fin.castAdd r (0 : Fin 2) ≠ idx1 := by
          intro h; have := congrArg Fin.val h; simp [idx1] at this
        simp [Function.update_of_ne hne]
      · simp [base, idx1]
    · intro j
      have hne : Fin.natAdd 2 j ≠ idx1 := by
        intro h; have := congrArg Fin.val h; simp [idx1] at this; omega
      simp [Function.update_of_ne hne]
  have hkill : exteriorPower.ιMulti K (2 + r) (Function.update base idx1 (k2e0 K q)) = 0 :=
    (exteriorPower.ιMulti K (2 + r)).map_eq_zero_of_eq _ (i := Fin.castAdd r 0) (j := idx1)
      (by
        have hne : Fin.castAdd r (0 : Fin 2) ≠ idx1 := by
          intro h; have := congrArg Fin.val h; simp [idx1] at this
        rw [Function.update_of_ne hne, Function.update_self]
        simp [base]) (by intro h; have := congrArg Fin.val h; simp [idx1] at this)
  change exteriorPower.ιMulti K (2 + r) (((jordanBlock K (q + 1)) ^ q) ∘ base) -
      exteriorPower.ιMulti K (2 + r) base = 0
  rw [hcomp, (exteriorPower.ιMulti K (2 + r)).map_update_add, hbase, hkill, add_zero, sub_self]

/-- Helper: `extMap (2 + r) (J_{q+1}) (e_0 ∧ e_q ∧ ιW̄ x) -
e_0 ∧ e_q ∧ ιW̄ (extMap r J_{q-1} x) ∈ im D`. -/
private lemma k2_e0eq_wedge_extMap_sub_mem_range_D (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ)
    (x : ⋀[K]^r (Fin (p ^ k - 1) → K)) :
    extMap (2 + r) (jordanBlock K (p ^ k + 1))
        (exteriorPower.wedge K (Fin (p ^ k + 1) → K) 2 r
          (exteriorPower.ιMulti K 2 ![k2e0 K (p ^ k), k2eq K (p ^ k)])
          (exteriorPower.map r (k2EmbW K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)) x)) -
      exteriorPower.wedge K (Fin (p ^ k + 1) → K) 2 r
        (exteriorPower.ιMulti K 2 ![k2e0 K (p ^ k), k2eq K (p ^ k)])
        (exteriorPower.map r (k2EmbW K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k))
          (extMap r (jordanBlock K (p ^ k - 1)) x)) ∈
      LinearMap.range ((extMap (2 + r) (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let D := (extMap (2 + r) (jordanBlock K (q + 1))) ^ q - 1
  let Φ : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^(2 + r) (Fin (q + 1) → K)) :=
    (extMap (2 + r) (jordanBlock K (q + 1))).comp
      (((exteriorPower.wedge K (Fin (q + 1) → K) 2 r)
        (exteriorPower.ιMulti K 2 ![k2e0 K q, k2eq K q])).comp
        (exteriorPower.map r (k2EmbW K q hq))) -
    (((exteriorPower.wedge K (Fin (q + 1) → K) 2 r)
      (exteriorPower.ιMulti K 2 ![k2e0 K q, k2eq K q])).comp
      ((exteriorPower.map r (k2EmbW K q hq)).comp (extMap r (jordanBlock K (q - 1)))))
  change Φ x ∈ LinearMap.range D
  have hle : LinearMap.range Φ ≤ LinearMap.range D := by
    rw [LinearMap.range_le_iff_comap, eq_top_iff, ← exteriorPower.ιMulti_span, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    change Φ (exteriorPower.ιMulti K r w) ∈ LinearMap.range D
    simp only [Φ, LinearMap.sub_apply, LinearMap.comp_apply, extMap, exteriorPower.map_apply_ιMulti,
      exteriorPower.wedge_ιMulti]
    obtain ⟨vstar, hvstar_kind, hvstar_eq⟩ := jordanBlock_k2eq (K := K) q hq
    let c : Fin r → K := fun j ↦ if h : 0 < q - 1 then w j ⟨0, h⟩ else 0
    let f : Fin (2 + r) → (Fin (q + 1) → K) :=
      Fin.append ![k2e0 K q, k2eq K q + vstar] (fun j ↦ k2EmbW K q hq (jordanBlock K (q - 1) (w j)))
    let g : Fin (2 + r) → (Fin (q + 1) → K) :=
      Fin.append ![0, 0] (fun j ↦ c j • k2e0 K q)
    have hfg : jordanBlock K (q + 1) ∘
        Fin.append ![k2e0 K q, k2eq K q] (k2EmbW K q hq ∘ w) = f + g := by
      funext i
      refine Fin.addCases (m := 2) (n := r) ?_ ?_ i
      · intro j; fin_cases j
        · simp [f, g, jordanBlock_k2e0]
        · simp [f, g, hvstar_eq]
      · intro j; simp [f, g, c, jordanBlock_k2EmbW]
    have hkill_g : exteriorPower.ιMulti K (2 + r) (f + g) = exteriorPower.ιMulti K (2 + r) f := by
      have hadd := (exteriorPower.ιMulti K (2 + r)
        (M := Fin (q + 1) → K)).toMultilinearMap.map_add_univ f g
      change (exteriorPower.ιMulti K (2 + r)).toMultilinearMap (f + g) = _
      rw [hadd, Finset.sum_eq_single Finset.univ]
      · change exteriorPower.ιMulti K (2 + r) (Finset.univ.piecewise f g) = _
        congr 1; funext i; simp [Finset.piecewise]
      · intro s _ hs
        obtain ⟨t, ht⟩ : ∃ t : Fin (2 + r), t ∉ s := by
          by_contra hall; push Not at hall
          exact hs (Finset.eq_univ_iff_forall.mpr hall)
        change exteriorPower.ιMulti K (2 + r) (s.piecewise f g) = 0
        revert ht
        refine Fin.addCases (m := 2) (n := r) ?_ ?_ t
        · intro j ht
          rcases j with ⟨j, hj⟩
          by_cases hj0 : j = 0
          · subst hj0
            have ht' : Fin.castAdd r (0 : Fin 2) ∉ s := ht
            exact (exteriorPower.ιMulti K (2 + r)).map_coord_zero (Fin.castAdd r 0)
              (by simp [Finset.piecewise, ht', g])
          · have hj1 : j = 1 := by omega
            subst hj1
            have ht' : Fin.castAdd r (1 : Fin 2) ∉ s := ht
            exact (exteriorPower.ιMulti K (2 + r)).map_coord_zero (Fin.castAdd r 1)
              (by simp [Finset.piecewise, ht', g])
        · intro j ht
          by_cases h0 : (Fin.castAdd r (0 : Fin 2)) ∈ s
          · have hne : Fin.castAdd r (0 : Fin 2) ≠ Fin.natAdd 2 j := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hupd : s.piecewise f g =
                Function.update (s.piecewise f g) (Fin.natAdd 2 j) (c j • k2e0 K q) := by
              funext i
              by_cases hi : i = Fin.natAdd 2 j
              · subst hi; simp [Finset.piecewise, ht, g]
              · simp [Function.update_of_ne hi]
            rw [hupd, (exteriorPower.ιMulti K (2 + r)).map_update_smul]
            have hz : exteriorPower.ιMulti K (2 + r)
                (Function.update (s.piecewise f g) (Fin.natAdd 2 j) (k2e0 K q)) = 0 :=
              (exteriorPower.ιMulti K (2 + r)).map_eq_zero_of_eq _
                (i := Fin.castAdd r 0) (j := Fin.natAdd 2 j)
                (by
                  rw [Function.update_of_ne hne, Function.update_self]
                  simp [Finset.piecewise, h0, f]) hne
            rw [hz, smul_zero]
          · exact (exteriorPower.ιMulti K (2 + r)).map_coord_zero (Fin.castAdd r 0)
              (by simp [Finset.piecewise, h0, g])
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfg, hkill_g]
    let idx1 : Fin (2 + r) := Fin.castAdd r 1
    let f0 : Fin (2 + r) → (Fin (q + 1) → K) :=
      Fin.append ![k2e0 K q, k2eq K q] (fun j ↦ k2EmbW K q hq (jordanBlock K (q - 1) (w j)))
    have hf_upd : f = Function.update f0 idx1 (k2eq K q + vstar) := by
      funext i
      refine Fin.addCases (m := 2) (n := r) ?_ ?_ i
      · intro j; fin_cases j
        · have hne : Fin.castAdd r (0 : Fin 2) ≠ idx1 := by
            intro h; have := congrArg Fin.val h; simp [idx1] at this
          simp [f, f0, Function.update_of_ne hne]
        · simp [f, idx1]
      · intro j
        have hne : Fin.natAdd 2 j ≠ idx1 := by
          intro h; have := congrArg Fin.val h; simp [idx1] at this; omega
        simp [f, f0, Function.update_of_ne hne]
    have hf0_upd : Function.update f0 idx1 (k2eq K q) = f0 := by
      funext i
      refine Fin.addCases (m := 2) (n := r) ?_ ?_ i
      · intro j; fin_cases j
        · have hne : Fin.castAdd r (0 : Fin 2) ≠ idx1 := by
            intro h; have := congrArg Fin.val h; simp [idx1] at this
          simp [Function.update_of_ne hne]
        · simp [f0, idx1]
      · intro j
        have hne : Fin.natAdd 2 j ≠ idx1 := by
          intro h; have := congrArg Fin.val h; simp [idx1] at this; omega
        simp [Function.update_of_ne hne]
    rw [hf_upd, (exteriorPower.ιMulti K (2 + r)).map_update_add, hf0_upd]
    have hsub : exteriorPower.ιMulti K (2 + r) f0 +
        exteriorPower.ιMulti K (2 + r) (Function.update f0 idx1 vstar) -
        exteriorPower.ιMulti K (2 + r) f0 =
        exteriorPower.ιMulti K (2 + r) (Function.update f0 idx1 vstar) := by abel
    change exteriorPower.ιMulti K (2 + r) f0 +
        exteriorPower.ιMulti K (2 + r) (Function.update f0 idx1 vstar) -
        exteriorPower.ιMulti K (2 + r) f0 ∈ LinearMap.range D
    rw [hsub]
    rcases hvstar_kind with rfl | ⟨wstar, rfl⟩
    · have hz : exteriorPower.ιMulti K (2 + r) (Function.update f0 idx1 (k2e0 K q)) = 0 :=
        (exteriorPower.ιMulti K (2 + r)).map_eq_zero_of_eq _ (i := Fin.castAdd r 0) (j := idx1)
          (by
            have hne : Fin.castAdd r (0 : Fin 2) ≠ idx1 := by
              intro h; have := congrArg Fin.val h; simp [idx1] at this
            rw [Function.update_of_ne hne, Function.update_self]; simp [f0])
          (by intro h; have := congrArg Fin.val h; simp [idx1] at this)
      rw [hz]; exact Submodule.zero_mem _
    · let w' : Fin (1 + r) → (Fin (q - 1) → K) :=
        Fin.append ![wstar] (fun j ↦ jordanBlock K (q - 1) (w j))
      have hcast_eq : 1 + (1 + r) = 2 + r := by omega
      have hvec : exteriorPower.ιMulti K (2 + r) (Function.update f0 idx1 (k2EmbW K q hq wstar)) =
          LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hcast_eq)
            (exteriorPower.wedge K (Fin (q + 1) → K) 1 (1 + r)
              (exteriorPower.ιMulti K 1 ![k2e0 K q])
              (exteriorPower.map (1 + r) (k2EmbW K q hq) (exteriorPower.ιMulti K (1 + r) w'))) := by
        rw [exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]
        have hcast_ι : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → (Fin (q + 1) → K)),
            LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hab)
              (exteriorPower.ιMulti K a u) =
            exteriorPower.ιMulti K b (u ∘ Fin.cast hab.symm) := by
          intro a b hab u; subst hab; rfl
        rw [hcast_ι hcast_eq]
        congr 1
        funext i
        refine Fin.addCases (m := 2) (n := r) ?_ ?_ i
        · intro j; fin_cases j
          · dsimp only
            have hne : Fin.castAdd r (0 : Fin 2) ≠ idx1 := by
              intro h; have := congrArg Fin.val h; simp [idx1] at this
            change Function.update f0 idx1 (k2EmbW K q hq wstar) (Fin.castAdd r (0 : Fin 2)) = _
            rw [Function.update_of_ne hne]
            have hfin : Fin.cast hcast_eq.symm (Fin.castAdd r (0 : Fin 2)) =
                Fin.castAdd (1 + r) (0 : Fin 1) := Fin.ext rfl
            simp [Function.comp_apply, hfin, f0]
          · dsimp only
            change Function.update f0 idx1 (k2EmbW K q hq wstar) idx1 =
              Fin.append ![k2e0 K q] (k2EmbW K q hq ∘ w') (Fin.cast hcast_eq.symm idx1)
            rw [Function.update_self]
            have hfin : Fin.cast hcast_eq.symm idx1 =
                Fin.natAdd 1 (Fin.castAdd r (0 : Fin 1)) := Fin.ext rfl
            rw [hfin]
            simp [w']
        · intro j
          have hne : Fin.natAdd 2 j ≠ idx1 := by
            intro h; have := congrArg Fin.val h; simp [idx1] at this; omega
          rw [Function.update_of_ne hne]
          have hfin : Fin.cast hcast_eq.symm (Fin.natAdd 2 j) =
              Fin.natAdd 1 (Fin.natAdd 1 j) := Fin.ext (by dsimp; omega)
          simp [Function.comp_apply, hfin, f0, w']
      rw [hvec]
      obtain ⟨y, hy⟩ := k2_e0_wedge_mem_range_D (K := K) p k (1 + r)
        (exteriorPower.ιMulti K (1 + r) w')
      refine ⟨LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hcast_eq) y, ?_⟩
      have hD_cast : ∀ {a b : ℕ} (hab : a = b) (u : ⋀[K]^a (Fin (q + 1) → K)),
          ((extMap b (jordanBlock K (q + 1))) ^ q - 1)
            (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hab) u) =
          LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hab)
            (((extMap a (jordanBlock K (q + 1))) ^ q - 1) u) := by
        intro a b hab u; subst hab; rfl
      rw [hD_cast hcast_eq, hy]
  exact hle ⟨x, rfl⟩

/-- **Layer `F_2` identification for `(K2)`**:
`F_2(Λ^(r + 1) J_{q + 1}) ≅ Λ^r J_{q - 1}` as `K[G]`-modules (and `F_2(Λ^0 J_{q + 1}) = 0`). -/
theorem blockCount_bottomLayer2_extMap_jordanBlock_succ_prime_pow (p : ℕ) [Fact p.Prime]
    [CharP K p] (k r d : ℕ) :
    let q := p ^ k
    let u := extMap r (jordanBlock K (q + 1))
    blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) 2) d =
      if 1 ≤ r then blockCount (extMap (r - 1) (jordanBlock K (q - 1))) d else 0 := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let u := extMap r (jordanBlock K (q + 1))
  let D := u ^ q - 1
  have hD2 : D ^ 2 = 0 := extMap_jordanBlock_succ_prime_pow_sub_one_sq p k r
  by_cases hr1 : 1 ≤ r
  · simp only [hr1, ↓reduceIte]
    let castE : (⋀[K]^(1 + (r - 1)) (Fin (q + 1) → K)) ≃ₗ[K] (⋀[K]^r (Fin (q + 1) → K)) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) (Nat.add_sub_of_le hr1))
    let rawMap : (⋀[K]^(r - 1) (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^r (Fin (q + 1) → K)) :=
      castE.toLinearMap.comp
        (((exteriorPower.wedge K (Fin (q + 1) → K) 1 (r - 1))
          (exteriorPower.ιMulti K 1 ![k2e0 K q])).comp
          (exteriorPower.map (r - 1) (k2EmbW K q hq)))
    have hmem_range : ∀ x, rawMap x ∈ LinearMap.range D := fun x ↦ by
      obtain ⟨y, hy⟩ := k2_e0_wedge_mem_range_D (K := K) p k (r - 1) x
      refine ⟨castE y, ?_⟩
      have hD_cast : ∀ {a b : ℕ} (hab : a = b) (z : ⋀[K]^a (Fin (q + 1) → K)),
          ((extMap b (jordanBlock K (q + 1))) ^ q - 1)
            (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab) z) =
          LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab)
            (((extMap a (jordanBlock K (q + 1))) ^ q - 1) z) := by
        intro a b hab z; subst hab; rfl
      exact (hD_cast (Nat.add_sub_of_le hr1) y).trans (congrArg castE hy)
    have hmem_num : ∀ x, rawMap x ∈ layerNum D 2 := fun x ↦ by
      obtain ⟨y, hy⟩ := hmem_range x
      refine ⟨?_, ?_⟩
      · change D (rawMap x) = 0
        rw [← hy, ← Module.End.mul_apply, ← sq, hD2, LinearMap.zero_apply]
      · rw [show 2 - 1 = 1 by rfl, pow_one]; exact ⟨y, hy⟩
    let ψ : (⋀[K]^(r - 1) (Fin (q - 1) → K)) →ₗ[K] BottomLayer D 2 :=
      (Submodule.mkQ (layerDen D 2)).comp (rawMap.codRestrict (layerNum D 2) hmem_num)
    have hden_bot : layerDen D 2 = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨v, _⟩ ⟨_, ⟨w, hw⟩⟩
      apply Subtype.ext
      change v = 0
      change (D ^ 2) w = v at hw
      rw [← hw, hD2, LinearMap.zero_apply]
    have hraw_decomp : ∀ x, k2ExtDecomp K q hq r (rawMap x) =
        Pi.single (M := fun i : Fin (r + 1) ↦
            (⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K)))
          ⟨1, by omega⟩ (exteriorPower.ιMulti K 1 ![Pi.single 0 1] ⊗ₜ[K] x) := fun x ↦ by
      have h1 : exteriorPower.map 1 (k2Emb2 K q hq) (exteriorPower.ιMulti K 1 ![Pi.single 0 1]) =
          exteriorPower.ιMulti K 1 ![k2e0 K q] := by
        rw [exteriorPower.map_apply_ιMulti]
        congr 1; funext i; fin_cases i; exact k2Emb2_e0 q hq
      have h := k2ExtDecomp_wedge (K := K) q hq r 1 hr1
        (exteriorPower.ιMulti K 1 ![Pi.single 0 1]) x
      rw [h1] at h
      exact h
    have hraw_inj : Function.Injective rawMap := by
      intro x₁ x₂ h
      have h1 := congrArg (fun v ↦ k2ExtDecomp K q hq r v ⟨1, by omega⟩) h
      rw [hraw_decomp x₁, hraw_decomp x₂, Pi.single_eq_same, Pi.single_eq_same] at h1
      let proj1 : (⋀[K]^1 (Fin 2 → K)) →ₗ[K] K :=
        (LinearMap.proj (R := K) (0 : Fin 2)).comp (extOneEquiv K (Fin 2 → K)).toLinearMap
      have hrec : ∀ x : ⋀[K]^(r - 1) (Fin (q - 1) → K),
          TensorProduct.lid K _ (TensorProduct.map proj1 LinearMap.id
            (exteriorPower.ιMulti K 1 ![Pi.single 0 1] ⊗ₜ[K] x)) = x := fun x ↦ by
        simp [proj1, extOneEquiv]
      simpa only [hrec] using
        congrArg (fun z ↦ TensorProduct.lid K _ (TensorProduct.map proj1 LinearMap.id z)) h1
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hden_bot,
        Submodule.mem_bot] at hx
      exact hraw_inj (by simpa [LinearMap.codRestrict_apply] using congrArg Subtype.val hx)
    have hfin : finrank K (⋀[K]^(r - 1) (Fin (q - 1) → K)) = finrank K (BottomLayer D 2) := by
      rw [exteriorPower.finrank_eq, finrank_fin_fun,
        (finrank_bottomLayer_extMap_jordanBlock_succ_prime_pow (K := K) p k r).1,
        ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h)]
    let eqv : (⋀[K]^(r - 1) (Fin (q - 1) → K)) ≃ₗ[K] BottomLayer D 2 :=
      LinearEquiv.ofBijective ψ
        ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hψ_inj⟩
    have heqv_map : ∀ x, eqv (extMap (r - 1) (jordanBlock K (q - 1)) x) =
        bottomLayerMap D u (commute_pow_sub_one u q) 2 (eqv x) := fun x ↦ by
      change Submodule.Quotient.mk
          (⟨rawMap (extMap (r - 1) (jordanBlock K (q - 1)) x), _⟩ : layerNum D 2) =
        Submodule.Quotient.mk (⟨u (rawMap x), _⟩ : layerNum D 2)
      congr 1
      apply Subtype.ext
      have hu_cast : ∀ {a b : ℕ} (hab : a = b) (z : ⋀[K]^a (Fin (q + 1) → K)),
          extMap b (jordanBlock K (q + 1))
            (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab) z) =
          LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab)
            (extMap a (jordanBlock K (q + 1)) z) := by
        intro a b hab z; subst hab; rfl
      simp only [rawMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
      change castE _ = u (castE _)
      rw [hu_cast (Nat.add_sub_of_le hr1), k2_e0_wedge_extMap q hq (r - 1) x]
    exact (blockCount_conj' _ _ eqv heqv_map d).symm
  · simp only [hr1, ↓reduceIte]
    have hfin : finrank K (BottomLayer D 2) = 0 := by
      rw [(finrank_bottomLayer_extMap_jordanBlock_succ_prime_pow (K := K) p k r).1,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hr1)]
    have : Subsingleton (BottomLayer D 2) := Module.finrank_zero_iff.mp hfin
    exact blockCount_of_subsingleton _ d

/-- Helper: any element of `im D` has `0`-th and `2`-nd `k2ExtDecomp` coordinates equal to `0`. -/
private lemma k2ExtDecomp_D_coord02 (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ)
    (y : ⋀[K]^r (Fin (p ^ k + 1) → K)) (i : Fin (r + 1)) (hi : i.1 = 0 ∨ i.1 = 2) :
    k2ExtDecomp K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k) r
      (((extMap r (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1) y) i = 0 := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, k2ExtDecomp_pow p k r]
  change TensorProduct.map (extMap i.1 (jordanBlock K 2)) 1 (k2ExtDecomp K q hq r y i) -
    k2ExtDecomp K q hq r y i = 0
  rcases hi with hi0 | hi2
  · have h0 : extMap i.1 (jordanBlock K 2) = 1 := by rw [hi0]; exact extMap_zero _
    rw [h0, TensorProduct.map_one, Module.End.one_apply, sub_self]
  · have h2 : extMap i.1 (jordanBlock K 2) = 1 := by rw [hi2]; exact extMap_two_jordanBlock_two
    rw [h2, TensorProduct.map_one, Module.End.one_apply, sub_self]

/-- Helper: `exteriorPower.map r (k2EmbW K q hq)` sits in slot `0` under `k2ExtDecomp`. -/
private lemma k2ExtDecomp_rawA (q : ℕ) (hq : 1 ≤ q) (r : ℕ)
    (x : ⋀[K]^r (Fin (q - 1) → K)) :
    k2ExtDecomp K q hq r (exteriorPower.map r (k2EmbW K q hq) x) =
      Pi.single (M := fun i : Fin (r + 1) ↦
          (⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K)))
        (0 : Fin (r + 1)) (exteriorPower.ιMulti K 0 Fin.elim0 ⊗ₜ[K] x) := by
  have h := k2ExtDecomp_wedge (K := K) q hq r 0 (Nat.zero_le r)
    (exteriorPower.ιMulti K 0 Fin.elim0) x
  have heq : LinearEquiv.ofEq _ _
      (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) (Nat.add_sub_of_le (Nat.zero_le r)))
      (exteriorPower.wedge K (Fin (q + 1) → K) 0 (r - 0)
        (exteriorPower.map 0 (k2Emb2 K q hq) (exteriorPower.ιMulti K 0 Fin.elim0))
        (exteriorPower.map (r - 0) (k2EmbW K q hq) x)) =
      exteriorPower.map r (k2EmbW K q hq) x := by
    let F₁ : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^r (Fin (q + 1) → K)) :=
      (LinearEquiv.ofEq _ _
        (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K))
          (Nat.add_sub_of_le (Nat.zero_le r)))).toLinearMap.comp
        (((exteriorPower.wedge K (Fin (q + 1) → K) 0 r)
          (exteriorPower.map 0 (k2Emb2 K q hq) (exteriorPower.ιMulti K 0 Fin.elim0))).comp
          (exteriorPower.map r (k2EmbW K q hq)))
    suffices hF : F₁ = exteriorPower.map r (k2EmbW K q hq) from LinearMap.congr_fun hF x
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    simp only [LinearMap.compAlternatingMap_apply, F₁, LinearMap.comp_apply,
      exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti, LinearEquiv.coe_coe]
    have hcast_ι : ∀ {a b : ℕ} (hab : a = b) (u : Fin a → (Fin (q + 1) → K)),
        LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K)) hab)
          (exteriorPower.ιMulti K a u) =
        exteriorPower.ιMulti K b (u ∘ Fin.cast hab.symm) := by
      intro a b hab u; subst hab; rfl
    change LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d (Fin (q + 1) → K))
        (Nat.add_sub_of_le (Nat.zero_le r)))
      (exteriorPower.ιMulti K (0 + (r - 0))
        (Fin.append (k2Emb2 K q hq ∘ Fin.elim0) (k2EmbW K q hq ∘ w))) = _
    rw [hcast_ι (Nat.add_sub_of_le (Nat.zero_le r))]
    congr 1
    funext t
    have hfin : Fin.cast (Nat.add_sub_of_le (Nat.zero_le r)).symm t = Fin.natAdd 0 t :=
      Fin.ext (by simp)
    rw [Function.comp_apply, hfin, Fin.append_right, Function.comp_apply]
  rwa [heq] at h

/-- Helper: `exteriorPower.map r (k2EmbW K q hq)` lands in `layerNum D 1`. -/
private lemma k2_rawA_mem_layerNum (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ)
    (x : ⋀[K]^r (Fin (p ^ k - 1) → K)) :
    exteriorPower.map r (k2EmbW K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)) x ∈
      layerNum ((extMap r (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1) 1 := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let D := (extMap r (jordanBlock K (q + 1))) ^ q - 1
  refine ⟨?_, by rw [Nat.sub_self, pow_zero]; exact ⟨_, rfl⟩⟩
  change D (exteriorPower.map r (k2EmbW K q hq) x) = 0
  apply (k2ExtDecomp K q hq r).injective
  rw [map_zero, LinearMap.sub_apply, Module.End.one_apply, map_sub, k2ExtDecomp_pow p k r,
    k2ExtDecomp_rawA q hq r x]
  ext i
  change TensorProduct.map (extMap i.1 (jordanBlock K 2)) 1
      (Pi.single (M := fun j : Fin (r + 1) ↦
        (⋀[K]^j.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - j.1) (Fin (q - 1) → K)))
        (0 : Fin (r + 1)) (exteriorPower.ιMulti K 0 Fin.elim0 ⊗ₜ[K] x) i) -
    Pi.single (M := fun j : Fin (r + 1) ↦
        (⋀[K]^j.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - j.1) (Fin (q - 1) → K)))
        (0 : Fin (r + 1)) (exteriorPower.ιMulti K 0 Fin.elim0 ⊗ₜ[K] x) i = 0
  by_cases hi : i = (0 : Fin (r + 1))
  · subst hi
    rw [Pi.single_eq_same]
    have h0 : TensorProduct.map (extMap 0 (jordanBlock K 2))
          (1 : Module.End K (⋀[K]^r (Fin (q - 1) → K)))
          (exteriorPower.ιMulti K 0 Fin.elim0 ⊗ₜ[K] x) -
        (exteriorPower.ιMulti K 0 Fin.elim0 ⊗ₜ[K] x) = 0 := by
      rw [TensorProduct.map_tmul, extMap_zero, Module.End.one_apply, Module.End.one_apply,
        sub_self]
    exact h0
  · rw [Pi.single_eq_of_ne hi, map_zero, sub_self]

/-- Helper: `(e_0 ∧ e_q) ∧ -` embedding `Λ^(r-2)(J_{q-1}) → Λ^r(J_{q+1})` for `2 ≤ r`. -/
private noncomputable def k2RawB (K : Type*) [Field K] (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (hr2 : 2 ≤ r) :
    (⋀[K]^(r - 2) (Fin (q - 1) → K)) →ₗ[K] (⋀[K]^r (Fin (q + 1) → K)) :=
  (LinearEquiv.ofEq _ _
    (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) (Nat.add_sub_of_le hr2))).toLinearMap.comp
    (((exteriorPower.wedge K (Fin (q + 1) → K) 2 (r - 2))
      (exteriorPower.ιMulti K 2 ![k2e0 K q, k2eq K q])).comp
      (exteriorPower.map (r - 2) (k2EmbW K q hq)))

private lemma k2RawB_mem_layerNum (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ) (hr2 : 2 ≤ r)
    (y : ⋀[K]^(r - 2) (Fin (p ^ k - 1) → K)) :
    k2RawB K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k) r hr2 y ∈
      layerNum ((extMap r (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1) 1 := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  refine ⟨?_, by rw [Nat.sub_self, pow_zero]; exact ⟨_, rfl⟩⟩
  have hker := k2_e0eq_wedge_mem_ker_D (K := K) p k (r - 2) y
  have hD_cast : ∀ {a b : ℕ} (hab : a = b) (z : ⋀[K]^a (Fin (q + 1) → K)),
      ((extMap b (jordanBlock K (q + 1))) ^ q - 1)
        (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab) z) =
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab)
        (((extMap a (jordanBlock K (q + 1))) ^ q - 1) z) := by
    intro a b hab z; subst hab; rfl
  change ((extMap r (jordanBlock K (q + 1))) ^ q - 1) (k2RawB K q hq r hr2 y) = 0
  simp only [k2RawB, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hD_cast (Nat.add_sub_of_le hr2), hker, map_zero]

private lemma k2ExtDecomp_rawB (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (hr2 : 2 ≤ r)
    (y : ⋀[K]^(r - 2) (Fin (q - 1) → K)) :
    k2ExtDecomp K q hq r (k2RawB K q hq r hr2 y) =
      Pi.single (M := fun i : Fin (r + 1) ↦
          (⋀[K]^i.1 (Fin 2 → K)) ⊗[K] (⋀[K]^(r - i.1) (Fin (q - 1) → K)))
        ⟨2, by omega⟩
        (exteriorPower.ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1] ⊗ₜ[K] y) := by
  have h2 : exteriorPower.map 2 (k2Emb2 K q hq)
        (exteriorPower.ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1]) =
      exteriorPower.ιMulti K 2 ![k2e0 K q, k2eq K q] := by
    rw [exteriorPower.map_apply_ιMulti]
    congr 1; funext i; fin_cases i
    · exact k2Emb2_e0 q hq
    · exact k2Emb2_e1 q hq
  have h := k2ExtDecomp_wedge (K := K) q hq r 2 hr2
    (exteriorPower.ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1]) y
  rw [h2] at h
  exact h

private lemma k2RawB_extMap_sub_mem_range_D (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ)
    (hr2 : 2 ≤ r) (y : ⋀[K]^(r - 2) (Fin (p ^ k - 1) → K)) :
    extMap r (jordanBlock K (p ^ k + 1))
        (k2RawB K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k) r hr2 y) -
      k2RawB K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k) r hr2
        (extMap (r - 2) (jordanBlock K (p ^ k - 1)) y) ∈
      LinearMap.range ((extMap r (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1) := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  obtain ⟨z, hz⟩ := k2_e0eq_wedge_extMap_sub_mem_range_D (K := K) p k (r - 2) y
  let castE : (⋀[K]^(2 + (r - 2)) (Fin (q + 1) → K)) ≃ₗ[K] (⋀[K]^r (Fin (q + 1) → K)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) (Nat.add_sub_of_le hr2))
  refine ⟨castE z, ?_⟩
  have hD_cast : ∀ {a b : ℕ} (hab : a = b) (t : ⋀[K]^a (Fin (q + 1) → K)),
      ((extMap b (jordanBlock K (q + 1))) ^ q - 1)
        (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab) t) =
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab)
        (((extMap a (jordanBlock K (q + 1))) ^ q - 1) t) := by
    intro a b hab t; subst hab; rfl
  have hu_cast : ∀ {a b : ℕ} (hab : a = b) (t : ⋀[K]^a (Fin (q + 1) → K)),
      extMap b (jordanBlock K (q + 1))
        (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab) t) =
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[K]^n (Fin (q + 1) → K)) hab)
        (extMap a (jordanBlock K (q + 1)) t) := by
    intro a b hab t; subst hab; rfl
  rw [hD_cast (Nat.add_sub_of_le hr2), hz, map_sub]
  simp only [k2RawB, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change castE _ - castE _ = extMap r (jordanBlock K (q + 1)) (castE _) - castE _
  rw [hu_cast (Nat.add_sub_of_le hr2)]

private lemma tmul_eq_zero_of_proj {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (φ : M →ₗ[K] K) (m : M) (hm : φ m = 1)
    {x : N} (h : m ⊗ₜ[K] x = 0) : x = 0 := by
  have h1 := congrArg (fun t ↦ TensorProduct.lid K N (TensorProduct.map φ LinearMap.id t)) h
  rw [TensorProduct.map_tmul, hm, LinearMap.id_apply, TensorProduct.lid_tmul, one_smul,
    LinearMap.map_zero, map_zero] at h1
  exact h1

private lemma k2_rawA_add_rawB_mem_range_D_imp (p : ℕ) [Fact p.Prime] [CharP K p]
    (k r : ℕ) (hr2 : 2 ≤ r) (x : ⋀[K]^r (Fin (p ^ k - 1) → K))
    (y : ⋀[K]^(r - 2) (Fin (p ^ k - 1) → K))
    (hmem : exteriorPower.map r (k2EmbW K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k)) x +
        k2RawB K (p ^ k) (pow_pos (Fact.out : p.Prime).pos k) r hr2 y ∈
      LinearMap.range ((extMap r (jordanBlock K (p ^ k + 1))) ^ (p ^ k) - 1)) :
    x = 0 ∧ y = 0 := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  obtain ⟨z, hz⟩ := hmem
  have h0 : k2ExtDecomp K q hq r
      (exteriorPower.map r (k2EmbW K q hq) x + k2RawB K q hq r hr2 y) (0 : Fin (r + 1)) = 0 := by
    rw [← hz]; exact k2ExtDecomp_D_coord02 p k r z (0 : Fin (r + 1)) (Or.inl rfl)
  have h2 : k2ExtDecomp K q hq r
      (exteriorPower.map r (k2EmbW K q hq) x + k2RawB K q hq r hr2 y) ⟨2, by omega⟩ = 0 := by
    rw [← hz]; exact k2ExtDecomp_D_coord02 p k r z ⟨2, by omega⟩ (Or.inr rfl)
  have hne02 : (0 : Fin (r + 1)) ≠ ⟨2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [map_add, Pi.add_apply, k2ExtDecomp_rawA q hq r x, k2ExtDecomp_rawB q hq r hr2 y,
    Pi.single_eq_same, Pi.single_eq_of_ne hne02, add_zero] at h0
  rw [map_add, Pi.add_apply, k2ExtDecomp_rawA q hq r x, k2ExtDecomp_rawB q hq r hr2 y,
    Pi.single_eq_of_ne hne02.symm, zero_add, Pi.single_eq_same] at h2
  exact ⟨tmul_eq_zero_of_proj (k2Proj0 K) _ (k2Proj0_apply K) h0,
    tmul_eq_zero_of_proj (k2Proj2 K) _ (k2Proj2_apply K) h2⟩

private lemma blockCount_bottomLayer1_ge_two (p : ℕ) [Fact p.Prime] [CharP K p]
    (k r d : ℕ) (hr2 : 2 ≤ r) :
    let q := p ^ k
    let u := extMap r (jordanBlock K (q + 1))
    blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) 1) d =
      blockCount (extMap r (jordanBlock K (q - 1))) d +
        blockCount (extMap (r - 2) (jordanBlock K (q - 1))) d := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let u := extMap r (jordanBlock K (q + 1))
  let D := u ^ q - 1
  let rawA := exteriorPower.map r (k2EmbW K q hq)
  let rawB := k2RawB K q hq r hr2
  let ψ : (⋀[K]^r (Fin (q - 1) → K)) × (⋀[K]^(r - 2) (Fin (q - 1) → K)) →ₗ[K]
      BottomLayer D 1 :=
    (Submodule.mkQ (layerDen D 1)).comp
      ((rawA.codRestrict (layerNum D 1) (k2_rawA_mem_layerNum p k r)).coprod
        (rawB.codRestrict (layerNum D 1) (k2RawB_mem_layerNum p k r hr2)))
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hxy
    obtain ⟨_, ⟨z, hz⟩⟩ := hxy
    rw [pow_one] at hz
    have hsum : D z = rawA x + rawB y := by
      simpa [LinearMap.coprod_apply, LinearMap.codRestrict_apply] using hz
    obtain ⟨hx0, hy0⟩ := k2_rawA_add_rawB_mem_range_D_imp p k r hr2 x y ⟨z, hsum⟩
    exact Prod.ext hx0 hy0
  have hfin : finrank K ((⋀[K]^r (Fin (q - 1) → K)) × (⋀[K]^(r - 2) (Fin (q - 1) → K))) =
      finrank K (BottomLayer D 1) := by
    rw [Module.finrank_prod, exteriorPower.finrank_eq, exteriorPower.finrank_eq, finrank_fin_fun,
      (finrank_bottomLayer_extMap_jordanBlock_succ_prime_pow (K := K) p k r).2,
      ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h)]
  let eqv : ((⋀[K]^r (Fin (q - 1) → K)) × (⋀[K]^(r - 2) (Fin (q - 1) → K))) ≃ₗ[K]
      BottomLayer D 1 :=
    LinearEquiv.ofBijective ψ
      ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hψ_inj⟩
  have heqv_map : ∀ pxy, eqv (LinearMap.prodMap (extMap r (jordanBlock K (q - 1)))
      (extMap (r - 2) (jordanBlock K (q - 1))) pxy) =
      bottomLayerMap D u (commute_pow_sub_one u q) 1 (eqv pxy) := by
    rintro ⟨x, y⟩
    have heqv_apply : ∀ t, eqv t = ψ t := fun _ ↦ rfl
    rw [heqv_apply, heqv_apply]
    simp only [ψ, LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.coprod_apply,
      bottomLayerMap_mkQ, Submodule.mkQ_apply]
    symm
    rw [Submodule.Quotient.eq]
    change u (rawA x + rawB y) - (rawA (extMap r (jordanBlock K (q - 1)) x) +
        rawB (extMap (r - 2) (jordanBlock K (q - 1)) y)) ∈
      LinearMap.ker D ⊓ LinearMap.range (D ^ 1)
    have hdiff : ∀ (a b c d : ⋀[K]^r (Fin (q + 1) → K)),
        (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ ↦ by abel
    rw [map_add, hdiff, pow_one]
    have hmem : (u (rawA x) - rawA (extMap r (jordanBlock K (q - 1)) x)) +
        (u (rawB y) - rawB (extMap (r - 2) (jordanBlock K (q - 1)) y)) ∈ LinearMap.range D :=
      Submodule.add_mem _ (k2_W_extMap_sub_mem_range_D (K := K) p k r x)
        (k2RawB_extMap_sub_mem_range_D (K := K) p k r hr2 y)
    refine ⟨?_, hmem⟩
    obtain ⟨w, hw⟩ := hmem
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hw, ← Module.End.mul_apply, ← sq,
      extMap_jordanBlock_succ_prime_pow_sub_one_sq p k r, LinearMap.zero_apply]
  exact (blockCount_conj' (LinearMap.prodMap (extMap r (jordanBlock K (q - 1)))
      (extMap (r - 2) (jordanBlock K (q - 1))))
    (bottomLayerMap D u (commute_pow_sub_one u q) 1) eqv heqv_map d).symm.trans
    (blockCount_prodMap _ _ d)

private lemma blockCount_bottomLayer1_lt_two (p : ℕ) [Fact p.Prime] [CharP K p]
    (k r d : ℕ) (hr2 : ¬ 2 ≤ r) :
    let q := p ^ k
    let u := extMap r (jordanBlock K (q + 1))
    blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) 1) d =
      blockCount (extMap r (jordanBlock K (q - 1))) d := by
  have hp : p.Prime := Fact.out
  let q := p ^ k
  have hq : 1 ≤ q := pow_pos hp.pos k
  let u := extMap r (jordanBlock K (q + 1))
  let D := u ^ q - 1
  let rawA := exteriorPower.map r (k2EmbW K q hq)
  let ψ : (⋀[K]^r (Fin (q - 1) → K)) →ₗ[K] BottomLayer D 1 :=
    (Submodule.mkQ (layerDen D 1)).comp
      (rawA.codRestrict (layerNum D 1) (k2_rawA_mem_layerNum p k r))
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨_, ⟨z, hz⟩⟩ := hx
    rw [pow_one] at hz
    have hsum : D z = rawA x := hz
    have h0 : k2ExtDecomp K q hq r (rawA x) (0 : Fin (r + 1)) = 0 := by
      rw [← hsum]; exact k2ExtDecomp_D_coord02 p k r z (0 : Fin (r + 1)) (Or.inl rfl)
    rw [k2ExtDecomp_rawA q hq r x, Pi.single_eq_same] at h0
    have h0' : (exteriorPower.ιMulti K 0 Fin.elim0 ⊗ₜ[K] x :
        (⋀[K]^0 (Fin 2 → K)) ⊗[K] (⋀[K]^r (Fin (q - 1) → K))) = 0 := h0
    have h0_eq := congrArg (fun t ↦ TensorProduct.lid K (⋀[K]^r (Fin (q - 1) → K))
        (TensorProduct.map (k2Proj0 K) LinearMap.id t)) h0'
    rw [TensorProduct.map_tmul, k2Proj0_apply, LinearMap.id_apply, TensorProduct.lid_tmul,
      one_smul, LinearMap.map_zero, map_zero] at h0_eq
    exact h0_eq
  have hfin : finrank K (⋀[K]^r (Fin (q - 1) → K)) = finrank K (BottomLayer D 1) := by
    rw [exteriorPower.finrank_eq, finrank_fin_fun,
      (finrank_bottomLayer_extMap_jordanBlock_succ_prime_pow (K := K) p k r).2,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr2), add_zero]
  let eqv : (⋀[K]^r (Fin (q - 1) → K)) ≃ₗ[K] BottomLayer D 1 :=
    LinearEquiv.ofBijective ψ
      ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hψ_inj⟩
  have heqv_map : ∀ x, eqv (extMap r (jordanBlock K (q - 1)) x) =
      bottomLayerMap D u (commute_pow_sub_one u q) 1 (eqv x) := fun x ↦ by
    have heqv_apply : ∀ t, eqv t = ψ t := fun _ ↦ rfl
    rw [heqv_apply, heqv_apply]
    simp only [ψ, LinearMap.comp_apply, LinearMap.codRestrict_apply, bottomLayerMap_mkQ,
      Submodule.mkQ_apply]
    symm
    rw [Submodule.Quotient.eq]
    change u (rawA x) - rawA (extMap r (jordanBlock K (q - 1)) x) ∈
      LinearMap.ker D ⊓ LinearMap.range (D ^ 1)
    rw [pow_one]
    have hmem : u (rawA x) - rawA (extMap r (jordanBlock K (q - 1)) x) ∈ LinearMap.range D :=
      k2_W_extMap_sub_mem_range_D (K := K) p k r x
    refine ⟨?_, hmem⟩
    obtain ⟨w, hw⟩ := hmem
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hw, ← Module.End.mul_apply, ← sq,
      extMap_jordanBlock_succ_prime_pow_sub_one_sq p k r, LinearMap.zero_apply]
  exact (blockCount_conj' (extMap r (jordanBlock K (q - 1)))
    (bottomLayerMap D u (commute_pow_sub_one u q) 1) eqv heqv_map d).symm

/-- **Layer `F_1` identification for `(K2)`**:
`F_1(Λ^r J_{q + 1}) ≅ Λ^r J_{q - 1} ⊕ Λ^(r - 2) J_{q - 1}` as `K[G]`-modules
(with the second summand absent when `r < 2`). -/
theorem blockCount_bottomLayer1_extMap_jordanBlock_succ_prime_pow (p : ℕ) [Fact p.Prime]
    [CharP K p] (k r d : ℕ) :
    let q := p ^ k
    let u := extMap r (jordanBlock K (q + 1))
    blockCount (bottomLayerMap (u ^ q - 1) u (commute_pow_sub_one u q) 1) d =
      blockCount (extMap r (jordanBlock K (q - 1))) d +
        if 2 ≤ r then blockCount (extMap (r - 2) (jordanBlock K (q - 1))) d else 0 := by
  by_cases hr2 : 2 ≤ r
  · simp only [hr2, ↓reduceIte]
    exact blockCount_bottomLayer1_ge_two p k r d hr2
  · simp only [hr2, ↓reduceIte, add_zero]
    exact blockCount_bottomLayer1_lt_two p k r d hr2

/-- **Kouwenhoven's `(K2)` Module Decomposition** (`results/half-spin-oddp-n1-extend.md` Thm. 4.3,
`632c10a`, fact-checked in `results/half-spin-oddp-n1-factcheck-extend.md` §2, `632c10a`):
for **every** prime `p`, every field `K` of characteristic `p`, every `k : ℕ` (`q = p ^ k`),
and every `r : ℕ`, the Jordan-block multiplicities of `Λ^r(J_{q + 1})` are completely determined
by `Λ^r(J_{q - 1})`, `Λ^(r - 1)(J_{q - 1})`, and `Λ^(r - 2)(J_{q - 1})`:
1. Every block has size `≤ 2 * q`.
2. For `1 ≤ j ≤ q`, `[Λ^r J_{q+1} : J_{q+j}] = [Λ^(r-1) J_{q-1} : J_j]` (0 if `r = 0`).
3. For `1 ≤ j < q`,
   `[Λ^r J_{q+1} : J_j] + [Λ^(r-1) J_{q-1} : J_{q-j}] =`
   `[Λ^r J_{q-1} : J_j] + [Λ^(r-2) J_{q-1} : J_j]`.
4. `[Λ^r J_{q+1} : J_q] = [Λ^r J_{q-1} : J_q] + [Λ^(r-2) J_{q-1} : J_q]`. -/
theorem kouwenhoven_K2 (p : ℕ) [Fact p.Prime] [CharP K p] (k r : ℕ) :
    let q := p ^ k
    (∀ m, 2 * q < m → blockCount (extMap r (jordanBlock K (q + 1))) m = 0) ∧
    (∀ j, 1 ≤ j → j ≤ q →
      blockCount (extMap r (jordanBlock K (q + 1))) (q + j) =
        if 1 ≤ r then blockCount (extMap (r - 1) (jordanBlock K (q - 1))) j else 0) ∧
    (∀ j, 1 ≤ j → j < q →
      blockCount (extMap r (jordanBlock K (q + 1))) j +
        (if 1 ≤ r then blockCount (extMap (r - 1) (jordanBlock K (q - 1))) (q - j) else 0) =
      blockCount (extMap r (jordanBlock K (q - 1))) j +
        (if 2 ≤ r then blockCount (extMap (r - 2) (jordanBlock K (q - 1))) j else 0)) ∧
    (blockCount (extMap r (jordanBlock K (q + 1))) q =
      blockCount (extMap r (jordanBlock K (q - 1))) q +
        if 2 ≤ r then blockCount (extMap (r - 2) (jordanBlock K (q - 1))) q else 0) := by
  have hsq := extMap_jordanBlock_succ_prime_pow_sub_one_sq (K := K) p k r
  obtain ⟨hgt, hhi, hlo, heq⟩ := square_zero_layer_readoff p k hsq
  refine ⟨hgt, ?_, ?_, ?_⟩
  · intro j hj1 hjq
    rw [hhi j hj1 hjq, blockCount_bottomLayer2_extMap_jordanBlock_succ_prime_pow p k r j]
  · intro j hj1 hjq
    have h1 := hlo j hj1 hjq
    rw [blockCount_bottomLayer2_extMap_jordanBlock_succ_prime_pow p k r (p ^ k - j),
      blockCount_bottomLayer1_extMap_jordanBlock_succ_prime_pow p k r j] at h1
    exact h1
  · rw [heq, blockCount_bottomLayer1_extMap_jordanBlock_succ_prime_pow p k r (p ^ k)]

end KouwenhovenK2

end OddPJordan
