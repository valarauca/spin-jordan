module

public import OddPBarrier.ExteriorProd
public import TauCeti.LinearAlgebra.SymmetricPower.Basis

set_option linter.style.header false

/-!
# Barrier B-K: Exact-functor / Koszul barrier

Formalizes **Barrier B-K** (`results/half-spin-oddp-kgen-phi-dossier.md` §4 and
`results/half-spin-oddp-kgen-phi-extend.md` §2, `25a6757`, verified for every odd prime `p` in
`results/half-spin-oddp-kgen-phi-factcheck-extend.md` Q8 and row 2, `25a6757`):

No `ZMod p`-valued invariant `χ` on finite-dimensional unipotent representations over a field `K`
of odd prime characteristic `p` can simultaneously:
1. be conjugacy-invariant, additive on direct sums, and multiplicative on tensor products,
2. be additive on short exact sequences (even just the canonical degree-`n` Koszul sequences for
   `J_2`), and
3. agree with `sdim p` on `J_1`, `J_2`, and `J_p`.

Proof:
* For every `n ≥ 0`, the degree-`n + 2` Koszul sequence
  `0 → Λ^2(J_2) ⊗ S^n(J_2) → J_2 ⊗ S^(n+1)(J_2) → S^(n+2)(J_2) → 0`
  is short exact and `J_2`-equivariant (`koszul_exact_jordanBlock_two`).
* Additivity on these sequences forces `s_n = χ(S^n J_2) = (-1)^n * (n + 1)` in `ZMod p`, so
  `s_p = -1` for odd prime `p`.
* Directly in characteristic `p`, `S^p(J_2) ≅ J_p ⊕ J_1` (`blockCount_symMap_prime_jordanBlock_two`
  and `sdim_symMap_prime_jordanBlock_two`), giving `s_p = χ(J_p) + χ(J_1) = 0 + 1 = 1 ≠ -1`.
-/

@[expose] public section

namespace OddPBarrier

open Module SpinJordan
open scoped TensorProduct

section KoszulSequence

variable {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- Helper linear map `Sym^n M → Sym^(n + 1) M` multiplying by a fixed vector `v : M`. -/
noncomputable def symMulStep (K : Type) [Field K] (M : Type*) [AddCommGroup M] [Module K M]
    (n : ℕ) (v : M) : Sym[K]^n M →ₗ[K] Sym[K]^(n + 1) M :=
  let ml : MultilinearMap K (fun _ : Fin n ↦ M) (Sym[K]^(n + 1) M) :=
    { toFun := fun w ↦ ⨂ₛ[K] i : Fin (n + 1), Fin.cons (α := fun _ ↦ M) v w i
      map_update_add' := fun w i x y ↦ by
        have hcons : Fin.cons (α := fun _ ↦ M) v (Function.update w i (x + y)) =
            Function.update (Fin.cons (α := fun _ ↦ M) v w) i.succ (x + y) := by
          ext j; refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm])
            (fun k ↦ by by_cases hk : k = i <;> simp [hk]) j
        have hcons1 : Fin.cons (α := fun _ ↦ M) v (Function.update w i x) =
            Function.update (Fin.cons (α := fun _ ↦ M) v w) i.succ x := by
          ext j; refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm])
            (fun k ↦ by by_cases hk : k = i <;> simp [hk]) j
        have hcons2 : Fin.cons (α := fun _ ↦ M) v (Function.update w i y) =
            Function.update (Fin.cons (α := fun _ ↦ M) v w) i.succ y := by
          ext j; refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm])
            (fun k ↦ by by_cases hk : k = i <;> simp [hk]) j
        change SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v (Function.update w i (x + y))) =
          SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v (Function.update w i x)) +
          SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v (Function.update w i y))
        rw [hcons, hcons1, hcons2, (SymmetricPower.tprod K).map_update_add]
      map_update_smul' := fun w i c x ↦ by
        have hcons : Fin.cons (α := fun _ ↦ M) v (Function.update w i (c • x)) =
            Function.update (Fin.cons (α := fun _ ↦ M) v w) i.succ (c • x) := by
          ext j; refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm])
            (fun k ↦ by by_cases hk : k = i <;> simp [hk]) j
        have hcons1 : Fin.cons (α := fun _ ↦ M) v (Function.update w i x) =
            Function.update (Fin.cons (α := fun _ ↦ M) v w) i.succ x := by
          ext j; refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm])
            (fun k ↦ by by_cases hk : k = i <;> simp [hk]) j
        change SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v (Function.update w i (c • x))) =
          c • SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v (Function.update w i x))
        rw [hcons, hcons1, (SymmetricPower.tprod K).map_update_smul] }
  SymmetricPower.lift ml fun e ↦ MultilinearMap.ext fun w ↦ by
    let σ : Equiv.Perm (Fin (n + 1)) :=
      { toFun := fun i ↦ Fin.cases 0 (fun j ↦ (e j).succ) i
        invFun := fun i ↦ Fin.cases 0 (fun j ↦ (e.symm j).succ) i
        left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
    have hfun : Fin.cons (α := fun _ ↦ M) v (fun i ↦ w (e i)) =
        (Fin.cons (α := fun _ ↦ M) v w) ∘ σ := by
      funext i
      refine Fin.cases (by simp [σ]) (fun j ↦ by simp [σ]) i
    simp only [MultilinearMap.domDomCongr_apply]
    change SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v (fun i ↦ w (e i))) =
      SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v w)
    rw [hfun]
    exact SymmetricPower.tprod_equiv (R := K) σ (Fin.cons (α := fun _ ↦ M) v w)

lemma symMulStep_tprod (n : ℕ) (v : M) (w : Fin n → M) :
    symMulStep K M n v (⨂ₛ[K] i, w i) =
      ⨂ₛ[K] i : Fin (n + 1), Fin.cons (α := fun _ ↦ M) v w i :=
  SymmetricPower.lift_tprod _ _ w

/-- The canonical symmetric multiplication map `M ⊗ S^n M → S^(n + 1) M`, sending
`v ⊗ (w_0 ⊙ ⋯ ⊙ w_{n-1}) ↦ v ⊙ w_0 ⊙ ⋯ ⊙ w_{n-1}`. -/
noncomputable def symMul (K : Type) [Field K] (M : Type*) [AddCommGroup M] [Module K M] (n : ℕ) :
    M ⊗[K] (Sym[K]^n M) →ₗ[K] Sym[K]^(n + 1) M :=
  TensorProduct.lift <|
    { toFun := symMulStep K M n
      map_add' := fun v₁ v₂ ↦ SymmetricPower.ext fun w ↦ by
        simp only [LinearMap.add_apply, symMulStep_tprod]
        have hcons : Fin.cons (α := fun _ ↦ M) (v₁ + v₂) w =
            Function.update (Fin.cons (α := fun _ ↦ M) v₁ w) 0 (v₁ + v₂) := by
          ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
        have h1 : Fin.cons (α := fun _ ↦ M) v₁ w =
            Function.update (Fin.cons (α := fun _ ↦ M) v₁ w) 0 v₁ := by
          ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
        have h2 : Fin.cons (α := fun _ ↦ M) v₂ w =
            Function.update (Fin.cons (α := fun _ ↦ M) v₁ w) 0 v₂ := by
          ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
        change SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) (v₁ + v₂) w) =
          SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v₁ w) +
          SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v₂ w)
        rw [hcons, h2]
        nth_rw 2 [h1]
        exact (SymmetricPower.tprod K).map_update_add (Fin.cons (α := fun _ ↦ M) v₁ w) 0 v₁ v₂
      map_smul' := fun c v ↦ SymmetricPower.ext fun w ↦ by
        simp only [LinearMap.smul_apply, RingHom.id_apply, symMulStep_tprod]
        have hcons : Fin.cons (α := fun _ ↦ M) (c • v) w =
            Function.update (Fin.cons (α := fun _ ↦ M) v w) 0 (c • v) := by
          ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
        have h1 : Fin.cons (α := fun _ ↦ M) v w =
            Function.update (Fin.cons (α := fun _ ↦ M) v w) 0 v := by
          ext j; refine Fin.cases (by simp) (fun k ↦ by simp) j
        change SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) (c • v) w) =
          c • SymmetricPower.tprod K (Fin.cons (α := fun _ ↦ M) v w)
        rw [hcons]
        nth_rw 2 [h1]
        exact (SymmetricPower.tprod K).map_update_smul (Fin.cons (α := fun _ ↦ M) v w) 0 c v }

@[simp]
lemma symMul_tmul_tprod (n : ℕ) (v : M) (w : Fin n → M) :
    symMul K M n (v ⊗ₜ (⨂ₛ[K] i, w i)) =
      ⨂ₛ[K] i : Fin (n + 1), Fin.cons (α := fun _ ↦ M) v w i :=
  symMulStep_tprod (K := K) n v w

/-- Naturality of `symMul` with respect to any endomorphism `f`. -/
lemma symMul_naturality (f : Module.End K M) (n : ℕ) (z : M ⊗[K] (Sym[K]^n M)) :
    symMul K M n (TensorProduct.map f (symMap n f) z) = symMap (n + 1) f (symMul K M n z) := by
  have hlin : (symMul K M n).comp (TensorProduct.map f (symMap n f)) =
      (symMap (n + 1) f).comp (symMul K M n) := by
    apply TensorProduct.ext'
    intro v x
    have hEq : ((symMul K M n).comp (TensorProduct.map f (symMap n f))).comp
          (TensorProduct.mk K M (Sym[K]^n M) v) =
        ((symMap (n + 1) f).comp (symMul K M n)).comp
          (TensorProduct.mk K M (Sym[K]^n M) v) := by
      apply SymmetricPower.ext
      intro w
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.map_tmul, symMap,
        SymmetricPower.map_tprod, symMul_tmul_tprod]
      congr 1
      funext i
      refine Fin.cases ?_ ?_ i <;> simp
    exact LinearMap.congr_fun hEq x
  exact LinearMap.congr_fun hlin z

/-- The Koszul differential `Λ^2 M ⊗ S^n M → M ⊗ S^(n + 1) M`, sending
`(v_0 ∧ v_1) ⊗ z ↦ v_0 ⊗ (v_1 · z) - v_1 ⊗ (v_0 · z)`. -/
noncomputable def koszulDiff (K : Type) [Field K] (M : Type*) [AddCommGroup M] [Module K M]
    (n : ℕ) : (⋀[K]^2 M) ⊗[K] (Sym[K]^n M) →ₗ[K] M ⊗[K] (Sym[K]^(n + 1) M) :=
  TensorProduct.lift <|
    exteriorPower.alternatingMapLinearEquiv
      { toFun := fun v ↦
          { toFun := fun z ↦
              v 0 ⊗ₜ symMul K M n (v 1 ⊗ₜ z) - v 1 ⊗ₜ symMul K M n (v 0 ⊗ₜ z)
            map_add' := fun z₁ z₂ ↦ by
              simp only [TensorProduct.tmul_add, map_add]
              abel
            map_smul' := fun c z ↦ by
              simp only [TensorProduct.tmul_smul, map_smul, RingHom.id_apply, smul_sub] }
        map_update_add' := fun v i x y ↦ LinearMap.ext fun z ↦ by
          fin_cases i
          · simp only [Fin.zero_eta, Function.update_self,
              Function.update_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0),
              TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, LinearMap.add_apply,
              LinearMap.coe_mk, AddHom.coe_mk]
            abel
          · simp only [Fin.mk_one, Function.update_self,
              Function.update_of_ne Fin.zero_ne_one,
              TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, LinearMap.add_apply,
              LinearMap.coe_mk, AddHom.coe_mk]
            abel
        map_update_smul' := fun v i c x ↦ LinearMap.ext fun z ↦ by
          fin_cases i
          · simp only [Fin.zero_eta, Function.update_self,
              Function.update_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0),
              ← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul,
              LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_sub]
          · simp only [Fin.mk_one, Function.update_self,
              Function.update_of_ne Fin.zero_ne_one,
              ← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul,
              LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_sub]
        map_eq_zero_of_eq' := fun v i j hv hij ↦ LinearMap.ext fun z ↦ by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · simp only [Fin.zero_eta, Fin.mk_one] at hv
            simp [hv]
          · simp only [Fin.zero_eta, Fin.mk_one] at hv
            simp [hv]
          · exact absurd rfl hij }

@[simp]
lemma koszulDiff_tmul_ιMulti (n : ℕ) (v : Fin 2 → M) (z : Sym[K]^n M) :
    koszulDiff K M n (exteriorPower.ιMulti K 2 v ⊗ₜ z) =
      v 0 ⊗ₜ symMul K M n (v 1 ⊗ₜ z) - v 1 ⊗ₜ symMul K M n (v 0 ⊗ₜ z) := by
  simp [koszulDiff]

/-- Naturality of `koszulDiff` with respect to any endomorphism `f`. -/
lemma koszulDiff_naturality (f : Module.End K M) (n : ℕ) (w : (⋀[K]^2 M) ⊗[K] (Sym[K]^n M)) :
    koszulDiff K M n (TensorProduct.map (extMap 2 f) (symMap n f) w) =
      TensorProduct.map f (symMap (n + 1) f) (koszulDiff K M n w) := by
  have hlin : (koszulDiff K M n).comp (TensorProduct.map (extMap 2 f) (symMap n f)) =
      (TensorProduct.map f (symMap (n + 1) f)).comp (koszulDiff K M n) := by
    apply TensorProduct.ext'
    intro a z
    let L₁ : (⋀[K]^2 M) →ₗ[K] M ⊗[K] (Sym[K]^(n + 1) M) :=
      ((koszulDiff K M n).comp (TensorProduct.map (extMap 2 f) (symMap n f))).comp
        ((TensorProduct.mk K (⋀[K]^2 M) (Sym[K]^n M)).flip z)
    let L₂ : (⋀[K]^2 M) →ₗ[K] M ⊗[K] (Sym[K]^(n + 1) M) :=
      ((TensorProduct.map f (symMap (n + 1) f)).comp (koszulDiff K M n)).comp
        ((TensorProduct.mk K (⋀[K]^2 M) (Sym[K]^n M)).flip z)
    have hL : L₁ = L₂ := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp only [L₁, L₂, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.map_tmul, extMap,
        exteriorPower.map_apply_ιMulti, koszulDiff_tmul_ιMulti, map_sub, Function.comp_apply]
      have h0 := symMul_naturality f n (v 0 ⊗ₜ z)
      have h1 := symMul_naturality f n (v 1 ⊗ₜ z)
      simp only [TensorProduct.map_tmul] at h0 h1
      rw [h0, h1]
    exact LinearMap.congr_fun hL a
  exact LinearMap.congr_fun hlin w

/-- `symMul ∘ koszulDiff = 0`: the Koszul sequence is a complex in every degree. -/
lemma symMul_comp_koszulDiff (n : ℕ) (w : (⋀[K]^2 M) ⊗[K] (Sym[K]^n M)) :
    symMul K M (n + 1) (koszulDiff K M n w) = 0 := by
  have hlin : (symMul K M (n + 1)).comp (koszulDiff K M n) = 0 := by
    apply TensorProduct.ext'
    intro a z
    let L : (⋀[K]^2 M) →ₗ[K] (Sym[K]^n M) →ₗ[K] Sym[K]^(n + 2) M :=
      LinearMap.mk₂ K
        (fun x y ↦ symMul K M (n + 1) (koszulDiff K M n (x ⊗ₜ y)))
        (fun x₁ x₂ y ↦ by rw [TensorProduct.add_tmul, map_add, map_add])
        (fun c x y ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul])
        (fun x y₁ y₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add])
        (fun c x y ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul])
    have hL : L = 0 := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      apply SymmetricPower.ext
      intro u
      simp only [L, LinearMap.compAlternatingMap_apply, LinearMap.mk₂_apply,
        koszulDiff_tmul_ιMulti, map_sub, symMul_tmul_tprod, LinearMap.zero_apply, sub_eq_zero]
      let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (0 : Fin (n + 2)) (1 : Fin (n + 2))
      have hfun : Fin.cons (v 0) (Fin.cons (v 1) u) =
          (Fin.cons (v 1) (Fin.cons (v 0) u)) ∘ τ := by
        funext i
        refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
        · simp [τ, Equiv.swap_apply_left]
        · simp [τ, Equiv.swap_apply_right]
        · have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
            intro h
            have := congrArg Fin.val h
            simp at this
          simp [τ, Equiv.swap_apply_of_ne_of_ne h0 h1]
      change SymmetricPower.tprod K (Fin.cons (v 0) (Fin.cons (v 1) u)) =
        SymmetricPower.tprod K (Fin.cons (v 1) (Fin.cons (v 0) u))
      rw [hfun]
      exact SymmetricPower.tprod_equiv (R := K) τ _
    exact LinearMap.congr_fun (LinearMap.congr_fun hL a) z
  exact LinearMap.congr_fun hlin w

end KoszulSequence

section SymTwoAndBarrierBK

variable {K : Type} [Field K]

/-- Standard monomial basis of `Sym[K]^n (Fin 2 → K)` indexed by `k : Fin (n + 1)`, where
`symTwoBasis K n k` is the symmetric product of `n - k` copies of `e_0` and `k` copies of `e_1`. -/
noncomputable def symTwoBasis (K : Type) [Field K] (n : ℕ) :
    Basis (Fin (n + 1)) K (Sym[K]^n (Fin 2 → K)) :=
  ((Pi.basisFun K (Fin 2)).symmetricPower n).reindex
    ((TauCeti.symFinTwoEquiv n).trans Fin.revPerm)

/-- Explicit formula for `symTwoBasis K n k` as a pure symmetric tensor with `k` entries `e_1`
and `n - k` entries `e_0`. -/
lemma symTwoBasis_eq_tprod (n : ℕ) (k : Fin (n + 1)) :
    symTwoBasis K n k =
      ⨂ₛ[K] j : Fin n, Pi.basisFun K (Fin 2) (if j.1 < k.1 then (1 : Fin 2) else 0) := by
  let f : Fin n → Fin 2 := fun j ↦ if j.1 < k.1 then (1 : Fin 2) else 0
  have hofFn : TauCeti.Sym.ofFn f =
      ((TauCeti.symFinTwoEquiv n).trans Fin.revPerm).symm k := by
    apply (TauCeti.symFinTwoEquiv n).injective
    ext
    rw [TauCeti.coe_symFinTwoEquiv_apply, TauCeti.Sym.count_coe_ofFn]
    simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.val_rev]
    have hfil : (Finset.univ.filter fun i : Fin n ↦ f i = 0) =
        Finset.univ.filter fun i : Fin n ↦ k.1 ≤ i.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      split_ifs with h <;> constructor <;> intro h' <;> omega
    rw [hfil]
    have hcompl : (Finset.univ.filter fun i : Fin n ↦ k.1 ≤ i.1).card +
        (Finset.univ.filter fun i : Fin n ↦ i.1 < k.1).card = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ k.1 ≤ i.1)
      simp only [not_le, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hlt : (Finset.univ.filter fun i : Fin n ↦ i.1 < k.1).card = k.1 := by
      have hcard : Fintype.card {i : Fin n // i.1 < k.1} = Fintype.card (Fin k.1) := by
        refine Fintype.card_congr
          { toFun := fun i ↦ ⟨i.1.1, i.2⟩
            invFun := fun i ↦ ⟨⟨i.1, by have := k.2; omega⟩, i.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [Fintype.card_subtype, Fintype.card_fin] at hcard
      exact hcard
    omega
  simp only [symTwoBasis, Basis.reindex_apply, Module.Basis.symmetricPower_apply, ← hofFn,
    SymmetricPower.tprodOfSym_ofFn]
  rfl

/-- Any pure symmetric tensor of `b ∘ g` equals `symTwoBasis K n ⟨count of 1s, _⟩`. -/
lemma tprod_basisFun_eq_symTwoBasis (n : ℕ) (g : Fin n → Fin 2) :
    (⨂ₛ[K] j : Fin n, Pi.basisFun K (Fin 2) (g j)) =
      symTwoBasis K n ⟨(Finset.univ.filter fun j : Fin n ↦ g j = 1).card, by
        have hle := Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ g j = 1)
        simp only [Fintype.card_fin] at hle
        omega⟩ := by
  let c : ℕ := (Finset.univ.filter fun j : Fin n ↦ g j = 1).card
  have hc : c < n + 1 := by
    have hle := Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ g j = 1)
    simp only [Fintype.card_fin] at hle
    omega
  rw [symTwoBasis_eq_tprod n ⟨c, hc⟩]
  let f : Fin n → Fin 2 := fun j ↦ if j.1 < c then (1 : Fin 2) else 0
  have hsym : TauCeti.Sym.ofFn g = TauCeti.Sym.ofFn f := by
    apply (TauCeti.symFinTwoEquiv n).injective
    ext
    rw [TauCeti.coe_symFinTwoEquiv_apply, TauCeti.coe_symFinTwoEquiv_apply,
      TauCeti.Sym.count_coe_ofFn, TauCeti.Sym.count_coe_ofFn]
    have hg0 : (Finset.univ.filter fun i : Fin n ↦ g i = 0).card + c = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ g i = 0)
      have hneg : (Finset.univ.filter fun i : Fin n ↦ ¬ g i = 0) =
          Finset.univ.filter fun i : Fin n ↦ g i = 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hgi : g i with ⟨_ | _ | m, hm⟩
        · simp
        · simp
        · omega
      rw [hneg, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hf0 : (Finset.univ.filter fun i : Fin n ↦ f i = 0).card + c = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ f i = 0)
      have hneg : (Finset.univ.filter fun i : Fin n ↦ ¬ f i = 0) =
          Finset.univ.filter fun i : Fin n ↦ i.1 < c := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        split_ifs with hi <;> simp [hi]
      have hlt : (Finset.univ.filter fun i : Fin n ↦ i.1 < c).card = c := by
        have hcard : Fintype.card {i : Fin n // i.1 < c} = Fintype.card (Fin c) :=
          Fintype.card_congr
            { toFun := fun i ↦ ⟨i.1.1, i.2⟩
              invFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [Fintype.card_subtype, Fintype.card_fin] at hcard
        exact hcard
      rw [hneg, hlt, Finset.card_univ, Fintype.card_fin] at h
      exact h
    omega
  rw [← SymmetricPower.tprodOfSym_ofFn, ← SymmetricPower.tprodOfSym_ofFn, hsym]

/-- Action of `symMul` on the monomial basis of `Sym^n (K^2)`. -/
lemma symMul_symTwoBasis_zero (n : ℕ) (k : Fin (n + 1)) :
    symMul K (Fin 2 → K) n (Pi.basisFun K (Fin 2) 0 ⊗ₜ symTwoBasis K n k) =
      symTwoBasis K (n + 1) ⟨k.1, by omega⟩ := by
  rw [symTwoBasis_eq_tprod, symMul_tmul_tprod]
  let g : Fin (n + 1) → Fin 2 := Fin.cons 0 (fun j : Fin n ↦ if j.1 < k.1 then (1 : Fin 2) else 0)
  have hfun : Fin.cons (Pi.basisFun K (Fin 2) 0)
      (fun j : Fin n ↦ Pi.basisFun K (Fin 2) (if j.1 < k.1 then (1 : Fin 2) else 0)) =
      fun i ↦ Pi.basisFun K (Fin 2) (g i) := by
    funext i; refine Fin.cases rfl (fun j ↦ rfl) i
  change SymmetricPower.tprod K _ = _
  rw [hfun]
  have h := tprod_basisFun_eq_symTwoBasis (K := K) (n + 1) g
  rw [h]
  congr 1
  ext
  dsimp
  have hcard : Fintype.card {i : Fin (n + 1) // g i = 1} = Fintype.card (Fin k.1) :=
    Fintype.card_congr
      { toFun := fun i ↦ ⟨i.1.1 - 1, by
          rcases Fin.eq_zero_or_eq_succ i.1 with h0 | ⟨j, hj⟩
          · have := i.2; rw [h0] at this; simp [g] at this
          · have := i.2; rw [hj] at this; simp only [g, Fin.cons_succ] at this
            split_ifs at this with hjk
            · rw [hj]; exact hjk
            · exact absurd this (by decide)⟩
        invFun := fun i ↦ ⟨⟨i.1 + 1, by have := k.2; omega⟩, by
          have : (⟨i.1 + 1, by have := k.2; omega⟩ : Fin (n + 1)) =
              Fin.succ ⟨i.1, by have := k.2; omega⟩ := rfl
          rw [this]
          simp only [g, Fin.cons_succ, i.2, ↓reduceIte]⟩
        left_inv := fun i ↦ by
          rcases Fin.eq_zero_or_eq_succ i.1 with h0 | ⟨j, hj⟩
          · have := i.2; rw [h0] at this; simp [g] at this
          · apply Subtype.ext; apply Fin.ext; simp [hj]
        right_inv := fun i ↦ Fin.ext (by simp) }
  rw [Fintype.card_subtype, Fintype.card_fin] at hcard
  exact hcard

lemma symMul_symTwoBasis_one (n : ℕ) (k : Fin (n + 1)) :
    symMul K (Fin 2 → K) n (Pi.basisFun K (Fin 2) 1 ⊗ₜ symTwoBasis K n k) =
      symTwoBasis K (n + 1) ⟨k.1 + 1, by omega⟩ := by
  rw [symTwoBasis_eq_tprod, symMul_tmul_tprod]
  let g : Fin (n + 1) → Fin 2 := Fin.cons 1 (fun j : Fin n ↦ if j.1 < k.1 then (1 : Fin 2) else 0)
  have hfun : Fin.cons (Pi.basisFun K (Fin 2) 1)
      (fun j : Fin n ↦ Pi.basisFun K (Fin 2) (if j.1 < k.1 then (1 : Fin 2) else 0)) =
      fun i ↦ Pi.basisFun K (Fin 2) (g i) := by
    funext i; refine Fin.cases rfl (fun j ↦ rfl) i
  change SymmetricPower.tprod K _ = _
  rw [hfun]
  have h := tprod_basisFun_eq_symTwoBasis (K := K) (n + 1) g
  rw [h]
  congr 1
  ext
  dsimp
  have hcard : Fintype.card {i : Fin (n + 1) // g i = 1} = Fintype.card (Fin (k.1 + 1)) :=
    Fintype.card_congr
      { toFun := fun i ↦ ⟨i.1.1, by
          rcases Fin.eq_zero_or_eq_succ i.1 with h0 | ⟨j, hj⟩
          · simp [h0]
          · have := i.2; rw [hj] at this; simp only [g, Fin.cons_succ] at this
            split_ifs at this with hjk
            · simp [hj]; omega
            · exact absurd this (by decide)⟩
        invFun := fun i ↦ ⟨⟨i.1, by have := k.2; omega⟩, by
          rcases i with ⟨_ | m, hm⟩
          · simp [g]
          · have : (⟨m + 1, by have := k.2; omega⟩ : Fin (n + 1)) =
                Fin.succ ⟨m, by have := k.2; omega⟩ := rfl
            rw [this]; simp only [g, Fin.cons_succ, show m < k.1 by omega, ↓reduceIte]⟩
        left_inv := fun i ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun i ↦ Fin.ext rfl }
  rw [Fintype.card_subtype, Fintype.card_fin] at hcard
  exact hcard

/-- **Koszul exactness for `J_2`** (`results/half-spin-oddp-kgen-phi-extend.md` §2, `25a6757`):
for every `n : ℕ` (degree `n + 2`), the `J_2`-equivariant Koszul sequence
`0 → Λ^2(J_2) ⊗ S^n(J_2) → J_2 ⊗ S^(n+1)(J_2) → S^(n+2)(J_2) → 0`
is short exact in every characteristic. -/
theorem koszul_exact_jordanBlock_two (n : ℕ) :
    Function.Injective (koszulDiff K (Fin 2 → K) n) ∧
      Function.Surjective (symMul K (Fin 2 → K) (n + 1)) ∧
      LinearMap.range (koszulDiff K (Fin 2 → K) n) =
        LinearMap.ker (symMul K (Fin 2 → K) (n + 1)) ∧
      (∀ w, koszulDiff K (Fin 2 → K) n
          (TensorProduct.map (extMap 2 (jordanBlock K 2)) (symMap n (jordanBlock K 2)) w) =
        TensorProduct.map (jordanBlock K 2) (symMap (n + 1) (jordanBlock K 2))
          (koszulDiff K (Fin 2 → K) n w)) ∧
      (∀ z, symMul K (Fin 2 → K) (n + 1)
          (TensorProduct.map (jordanBlock K 2) (symMap (n + 1) (jordanBlock K 2)) z) =
        symMap (n + 2) (jordanBlock K 2) (symMul K (Fin 2 → K) (n + 1) z)) := by
  let b := Pi.basisFun K (Fin 2)
  let B0 := symTwoBasis K n
  let B1 := symTwoBasis K (n + 1)
  let B2 := symTwoBasis K (n + 2)
  have hsurj : Function.Surjective (symMul K (Fin 2 → K) (n + 1)) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← B2.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with ⟨_ | m, hm⟩
    · refine ⟨b 0 ⊗ₜ B1 ⟨0, by omega⟩, ?_⟩
      exact symMul_symTwoBasis_zero (n + 1) ⟨0, by omega⟩
    · refine ⟨b 1 ⊗ₜ B1 ⟨m, by omega⟩, ?_⟩
      exact symMul_symTwoBasis_one (n + 1) ⟨m, by omega⟩
  have hinj : Function.Injective (koszulDiff K (Fin 2 → K) n) := by
    -- Basis of `Λ^2 (K^2) ⊗ S^n (K^2)` is `(e_0 ∧ e_1) ⊗ B0 k`
    let ω : ⋀[K]^2 (Fin 2 → K) := exteriorPower.ιMulti K 2 b
    have hω_top : ω = b.exteriorPower 2 ⟨Finset.univ, Fintype.card_fin 2⟩ := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      dsimp only [ω]
      apply congrArg (exteriorPower.ιMulti K 2)
      funext j
      simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      have h := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin 2)))
        (Fintype.card_fin 2) (fun _ ↦ Finset.mem_univ _) strictMono_id
      exact congrArg b (congrFun h j)
    -- Left inverse `(K^2 ⊗ S^(n+1) K^2) → (Fin (n + 1) → K)` reading `-coeff(e_1 ⊗ B1 k)`
    let proj1 : (Fin 2 → K) ⊗[K] (Sym[K]^(n + 1) (Fin 2 → K)) →ₗ[K] (Fin (n + 1) → K) :=
      TensorProduct.lift
        { toFun := fun v ↦
            { toFun := fun z k ↦ -(v 1 * B1.repr z ⟨k.1, by omega⟩)
              map_add' := fun z₁ z₂ ↦ funext fun k ↦ by simp [mul_add]; ring
              map_smul' := fun c z ↦ funext fun k ↦ by simp; ring }
          map_add' := fun v₁ v₂ ↦ LinearMap.ext fun z ↦ funext fun k ↦ by simp [add_mul]; ring
          map_smul' := fun c v ↦ LinearMap.ext fun z ↦ funext fun k ↦ by simp; ring }
    -- Every element of `Λ^2(K^2)` is a scalar multiple of `ω`
    have hω_ne : ω ≠ 0 := by
      rw [hω_top]
      exact (b.exteriorPower 2).ne_zero _
    have hspan_ω : ∀ x : ⋀[K]^2 (Fin 2 → K), ∃ c : K, x = c • ω := fun x ↦ by
      have hfin : finrank K (⋀[K]^2 (Fin 2 → K)) = 1 := by
        rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_self]
      have htop : Submodule.span K {ω} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hω_ne, hfin])
      have hx : x ∈ Submodule.span K {ω} := htop ▸ trivial
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    -- Therefore every element `w` of `Λ^2(K^2) ⊗ S^n(K^2)` has the form `ω ⊗ z`
    have hform : ∀ w : (⋀[K]^2 (Fin 2 → K)) ⊗[K] (Sym[K]^n (Fin 2 → K)),
        ∃ z : Sym[K]^n (Fin 2 → K), w = ω ⊗ₜ z := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul x y =>
        obtain ⟨c, rfl⟩ := hspan_ω x
        exact ⟨c • y, by rw [TensorProduct.smul_tmul]⟩
      | add w₁ w₂ h₁ h₂ =>
        obtain ⟨z₁, rfl⟩ := h₁
        obtain ⟨z₂, rfl⟩ := h₂
        exact ⟨z₁ + z₂, (TensorProduct.tmul_add ω z₁ z₂).symm⟩
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨z, rfl⟩ := hform w
    have hproj : proj1 (koszulDiff K (Fin 2 → K) n (ω ⊗ₜ z)) = 0 := by rw [hw, map_zero]
    have hz : z = 0 := by
      apply B0.repr.injective
      ext k
      have hk := congr_fun hproj k
      rw [← B0.sum_repr z, TensorProduct.tmul_sum, map_sum, map_sum, Finset.sum_apply] at hk
      have hterm : ∀ j : Fin (n + 1),
          proj1 (koszulDiff K (Fin 2 → K) n (ω ⊗ₜ (B0.repr z j • B0 j))) k =
            if j = k then B0.repr z k else 0 := fun j ↦ by
        rw [TensorProduct.tmul_smul, map_smul, map_smul, Pi.smul_apply]
        simp only [ω, koszulDiff_tmul_ιMulti, b, B0]
        rw [symMul_symTwoBasis_zero, symMul_symTwoBasis_one]
        simp only [map_sub, Pi.sub_apply, proj1, TensorProduct.lift.tmul,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply, B1, smul_eq_mul]
        have h01 : ¬ (1 : Fin 2) = 0 := Fin.zero_ne_one.symm
        simp only [h01, ↓reduceIte, zero_mul, neg_zero, zero_sub, one_mul, neg_neg]
        rw [(symTwoBasis K (n + 1)).repr_self]
        by_cases hjk : j = k
        · subst hjk
          simp [Finsupp.single_eq_same]
        · have hne2 : (⟨j.1, by omega⟩ : Fin (n + 2)) ≠ ⟨k.1, by omega⟩ := fun h ↦ by
            have hv : j.1 = k.1 := congrArg (Fin.val (n := n + 2)) h
            exact hjk (Fin.ext hv)
          rw [Finsupp.single_eq_of_ne hne2.symm, mul_zero]
          simp [hjk]
      simp_rw [hterm] at hk
      simpa using hk
    rw [hz, TensorProduct.tmul_zero]
  have hexact : LinearMap.range (koszulDiff K (Fin 2 → K) n) =
      LinearMap.ker (symMul K (Fin 2 → K) (n + 1)) := by
    have hle : LinearMap.range (koszulDiff K (Fin 2 → K) n) ≤
        LinearMap.ker (symMul K (Fin 2 → K) (n + 1)) := by
      rintro _ ⟨w, rfl⟩
      exact symMul_comp_koszulDiff n w
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hr := LinearMap.finrank_range_of_inj hinj
    have hk := LinearMap.finrank_range_add_finrank_ker (symMul K (Fin 2 → K) (n + 1))
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hk
    have hf0 : finrank K (Sym[K]^n (Fin 2 → K)) = n + 1 := by
      rw [Module.finrank_eq_card_basis B0, Fintype.card_fin]
    have hf1 : finrank K (Sym[K]^(n + 1) (Fin 2 → K)) = n + 2 := by
      rw [Module.finrank_eq_card_basis B1, Fintype.card_fin]
    have hf2 : finrank K (Sym[K]^(n + 2) (Fin 2 → K)) = n + 3 := by
      rw [Module.finrank_eq_card_basis B2, Fintype.card_fin]
    have hfext : finrank K (⋀[K]^2 (Fin 2 → K)) = 1 := by
      rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_self]
    rw [hr, Module.finrank_tensorProduct, hfext, hf0, one_mul]
    rw [Module.finrank_tensorProduct, finrank_fin_fun, hf1, hf2] at hk
    omega
  exact ⟨hinj, hsurj, hexact, koszulDiff_naturality (jordanBlock K 2) n,
    symMul_naturality (jordanBlock K 2) (n + 1)⟩

/-- Pascal-triangle action of `symMap n (jordanBlock K 2)` on the monomial basis `symTwoBasis K n`:
`u(m_{n, k}) = ∑_{j : Fin (k + 1)} C(k, j) • m_{n, j}`. -/
theorem symMap_jordanBlock_two_symTwoBasis (n : ℕ) (k : Fin (n + 1)) :
    symMap n (jordanBlock K 2) (symTwoBasis K n k) =
      ∑ j : Fin (k.1 + 1),
        ((k.1.choose j.1 : ℕ) : K) • symTwoBasis K n ⟨j.1, by have := k.2; have := j.2; omega⟩ := by
  classical
  let b := Pi.basisFun K (Fin 2)
  have hu0 : jordanBlock K 2 (b 0) = b 0 := by
    ext i; fin_cases i <;> simp [jordanBlock, shift, b, Pi.basisFun_apply]
  have hu1 : jordanBlock K 2 (b 1) = b 0 + b 1 := by
    ext i; fin_cases i <;> simp [jordanBlock, shift, b, Pi.basisFun_apply]
  rw [symTwoBasis_eq_tprod, symMap, SymmetricPower.map_tprod]
  let f₀ : Fin n → (Fin 2 → K) := fun _ ↦ b 0
  let f₁ : Fin n → (Fin 2 → K) := fun i ↦ if i.1 < k.1 then b 1 else 0
  have hsplit : (fun i : Fin n ↦ jordanBlock K 2 (b (if i.1 < k.1 then (1 : Fin 2) else 0))) =
      f₁ + f₀ := by
    funext i
    simp only [Pi.add_apply, f₀, f₁]
    split_ifs with h
    · rw [hu1, add_comm]
    · rw [hu0, zero_add]
  change SymmetricPower.tprod K _ = _
  rw [hsplit, (SymmetricPower.tprod K).map_add_univ]
  let low : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k.1
  have hlow_card : low.card = k.1 := by
    have hcard : Fintype.card {i : Fin n // i.1 < k.1} = Fintype.card (Fin k.1) :=
      Fintype.card_congr
        { toFun := fun i ↦ ⟨i.1.1, i.2⟩
          invFun := fun i ↦ ⟨⟨i.1, by have := k.2; omega⟩, i.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Fintype.card_subtype, Fintype.card_fin] at hcard
    exact hcard
  have hzero : ∀ s : Finset (Fin n), s ∉ low.powerset →
      SymmetricPower.tprod K (s.piecewise f₁ f₀) = 0 := by
    intro s hs
    rw [Finset.mem_powerset, Finset.not_subset] at hs
    obtain ⟨i, his, hinot⟩ := hs
    have hnotlt : ¬ i.1 < k.1 := by simpa [low] using hinot
    refine (SymmetricPower.tprod K).map_coord_zero i ?_
    simp [Finset.piecewise, his, f₁, hnotlt]
  have hsub : ∑ s : Finset (Fin n), SymmetricPower.tprod K (s.piecewise f₁ f₀) =
      ∑ s ∈ low.powerset, SymmetricPower.tprod K (s.piecewise f₁ f₀) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ hzero s hs
  rw [hsub]
  have hval : ∀ (s : Finset (Fin n)) (hs : s ∈ low.powerset),
      SymmetricPower.tprod K (s.piecewise f₁ f₀) =
        symTwoBasis K n ⟨s.card, by
          have hle : s.card ≤ low.card := Finset.card_le_card (Finset.mem_powerset.mp hs)
          have := k.2
          omega⟩ := by
    intro s hs
    have hs_sub : s ⊆ low := Finset.mem_powerset.mp hs
    let g : Fin n → Fin 2 := fun i ↦ if i ∈ s then 1 else 0
    have hpw : s.piecewise f₁ f₀ = fun i ↦ b (g i) := by
      funext i
      simp only [Finset.piecewise, g]
      split_ifs with his
      · have hlt : i.1 < k.1 := (Finset.mem_filter.mp (hs_sub his)).2
        simp [f₁, hlt]
      · rfl
    rw [hpw]
    have ht := tprod_basisFun_eq_symTwoBasis (K := K) n g
    rw [ht]
    congr 1
    ext
    dsimp
    have hfil : (Finset.univ.filter fun i : Fin n ↦ g i = 1) = s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      split_ifs with his <;> simp [his]
    rw [hfil]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := low.powerset)
    (t := (Finset.univ : Finset (Fin (k.1 + 1))))
    (g := fun s ↦ (⟨min s.card k.1, by omega⟩ : Fin (k.1 + 1)))
    (f := fun s ↦ SymmetricPower.tprod K (s.piecewise f₁ f₀))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfil_eq : (low.powerset.filter fun s ↦ (⟨min s.card k.1, by omega⟩ : Fin (k.1 + 1)) = j) =
      low.powersetCard j.1 := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Fin.ext_iff]
    constructor
    · rintro ⟨hs, hmin⟩
      have hle : s.card ≤ k.1 := by
        calc s.card ≤ low.card := Finset.card_le_card hs
          _ = k.1 := hlow_card
      rw [Nat.min_eq_left hle] at hmin
      exact ⟨hs, hmin⟩
    · rintro ⟨hs, hcard⟩
      refine ⟨hs, ?_⟩
      have hle : s.card ≤ k.1 := by have := j.2; omega
      rw [Nat.min_eq_left hle, hcard]
  rw [hfil_eq]
  have hconst : ∀ s ∈ low.powersetCard j.1,
      SymmetricPower.tprod K (s.piecewise f₁ f₀) =
        symTwoBasis K n ⟨j.1, by have := k.2; have := j.2; omega⟩ := fun s hs ↦ by
    have hsub' : s ∈ low.powerset := Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
    have hcard' : s.card = j.1 := (Finset.mem_powersetCard.mp hs).2
    rw [hval s hsub']
    congr 1
    exact Fin.ext hcard'
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hlow_card,
    ← Nat.cast_smul_eq_nsmul K]

/-- `symMap n` commutes with powers: `(symMap n f) ^ m = symMap n (f ^ m)`. -/
theorem symMap_pow (n : ℕ) (f : Module.End K (Fin 2 → K)) (m : ℕ) :
    (symMap n f) ^ m = symMap n (f ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    apply SymmetricPower.ext; intro w; simp [symMap]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    apply SymmetricPower.ext; intro w; simp [symMap, Module.End.mul_apply]

/-- In prime characteristic `p`, `symMap n (jordanBlock K 2)` is unipotent for every `n : ℕ`. -/
theorem isUnipotent_symMap_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    IsUnipotent (symMap n (jordanBlock K 2)) := by
  have hp : p.Prime := Fact.out
  rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
  refine ⟨1, ?_⟩
  have hj2p : jordanBlock K 2 ^ p = 1 := by
    simpa [pow_one] using
      jordanBlock_pow_prime_pow (K := K) p (d := 2) (e := 1) (by simpa using hp.two_le)
  rw [pow_one, symMap_pow, hj2p]
  apply SymmetricPower.ext; intro w; simp [symMap]

/-- **Jordan decomposition of `S^n(J_2)` for `n < p`**: over a field `K` of prime characteristic
`p`, every symmetric power `S^n(J_2)` with `n < p` is a single Jordan block `J_{n + 1}`. -/
theorem blockCount_symMap_jordanBlock_two_of_lt (p : ℕ) [Fact p.Prime] [CharP K p]
    {n : ℕ} (hn : n < p) (d : ℕ) :
    blockCount (symMap n (jordanBlock K 2)) d = if d = n + 1 then 1 else 0 := by
  have hunip : IsUnipotent (symMap n (jordanBlock K 2)) :=
    isUnipotent_symMap_jordanBlock_two p n
  let B := symTwoBasis K n
  have hfin : finrank K (Sym[K]^n (Fin 2 → K)) = n + 1 := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  have hker : finrank K (LinearMap.ker (symMap n (jordanBlock K 2) - 1)) = 1 := by
    let eKer : K ≃ₗ[K] LinearMap.ker (symMap n (jordanBlock K 2) - 1) :=
      { toFun := fun c ↦ ⟨c • B ⟨0, by omega⟩, by
          rw [LinearMap.mem_ker, map_smul, LinearMap.sub_apply, Module.End.one_apply]
          have h0 : symMap n (jordanBlock K 2) (B ⟨0, by omega⟩) = B ⟨0, by omega⟩ := by
            change symMap n (jordanBlock K 2) (symTwoBasis K n ⟨0, by omega⟩) = _
            rw [symMap_jordanBlock_two_symTwoBasis]
            simp [B]
          rw [h0, sub_self, smul_zero]⟩
        map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
        map_smul' := fun r a ↦ Subtype.ext (mul_smul r a _)
        invFun := fun v ↦ B.repr v.1 ⟨0, by omega⟩
        left_inv := fun c ↦ by simp
        right_inv := fun v ↦ by
          apply Subtype.ext
          apply B.repr.injective
          ext j
          have hv : (symMap n (jordanBlock K 2) - 1) v.1 = 0 := LinearMap.mem_ker.mp v.2
          have hzero : ∀ r : ℕ, (hr : 1 ≤ r) → (hrn : r ≤ n) →
              B.repr v.1 ⟨n + 1 - r, by omega⟩ = 0 := by
            intro r
            induction r using Nat.strong_induction_on with
            | h r ih =>
              intro hr hrn
              have hcoord := congrArg (fun x ↦ B.repr x ⟨n - r, by omega⟩) hv
              rw [map_zero, Finsupp.zero_apply, ← B.sum_repr v.1, map_sum, map_sum,
                Finsupp.coe_finsetSum, Finset.sum_apply] at hcoord
              have hterm : ∀ k : Fin (n + 1),
                  B.repr ((symMap n (jordanBlock K 2) - 1) (B.repr v.1 k • B k))
                      ⟨n - r, by omega⟩ =
                    if k.1 = n + 1 - r then ((k.1 : ℕ) : K) * B.repr v.1 k else 0 := fun k ↦ by
                rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
                have hdiff : (symMap n (jordanBlock K 2) - 1) (B k) =
                    ∑ t : Fin k.1,
                      ((k.1.choose t.1 : ℕ) : K) • B ⟨t.1, by have := k.2; omega⟩ := by
                  change symMap n (jordanBlock K 2) (symTwoBasis K n k) - B k = _
                  rw [symMap_jordanBlock_two_symTwoBasis, Fin.sum_univ_castSucc]
                  simp [B]
                rw [hdiff, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
                by_cases hkeq : k.1 = n + 1 - r
                · simp only [hkeq, ↓reduceIte]
                  rw [Finset.sum_eq_single (⟨n - r, by omega⟩ : Fin k.1)]
                  · have hfin_eq : (⟨n - r, by have := k.2; omega⟩ : Fin (n + 1)) =
                        ⟨n - r, by omega⟩ := Fin.ext rfl
                    rw [map_smul, Finsupp.smul_apply, hfin_eq, B.repr_self, Finsupp.single_eq_same,
                      smul_eq_mul, mul_one, mul_comm]
                    dsimp only
                    have hch : (n + 1 - r).choose (n - r) = n + 1 - r := by
                      rw [show n + 1 - r = (n - r) + 1 by omega, Nat.choose_succ_self_right]
                    rw [hch]
                  · intro t _ htne
                    rw [map_smul, Finsupp.smul_apply, B.repr_self]
                    have hne : (⟨t.1, by have := k.2; omega⟩ : Fin (n + 1)) ≠
                        ⟨n - r, by omega⟩ := fun h ↦ by
                      have := congrArg Fin.val h; dsimp at this; exact htne (Fin.ext this)
                    rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
                  · intro hnot; exact absurd (Finset.mem_univ _) hnot
                · simp only [hkeq, ↓reduceIte]
                  by_cases hkgt : n + 1 - r < k.1
                  · have hk_zero : B.repr v.1 k = 0 := by
                      have hsub : k = ⟨n + 1 - (n + 1 - k.1), by have := k.2; omega⟩ := by
                        apply Fin.ext; dsimp; have := k.2; omega
                      rw [hsub]
                      exact ih (n + 1 - k.1) (by omega) (by have := k.2; omega) (by omega)
                    rw [hk_zero, zero_mul]
                  · have hsum0 : ∑ t : Fin k.1,
                        B.repr (((k.1.choose t.1 : ℕ) : K) • B ⟨t.1, by have := k.2; omega⟩)
                          ⟨n - r, by omega⟩ = 0 := by
                      refine Finset.sum_eq_zero fun t _ ↦ ?_
                      rw [map_smul, Finsupp.smul_apply, B.repr_self]
                      have hne : (⟨t.1, by have := k.2; omega⟩ : Fin (n + 1)) ≠
                          ⟨n - r, by omega⟩ := fun h ↦ by
                        have := congrArg Fin.val h; dsimp at this
                        have := t.2; omega
                      rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
                    rw [hsum0, mul_zero]
              simp_rw [hterm] at hcoord
              rw [Finset.sum_eq_single (⟨n + 1 - r, by omega⟩ : Fin (n + 1))] at hcoord
              · simp only [↓reduceIte] at hcoord
                have hne : ((n + 1 - r : ℕ) : K) ≠ 0 := by
                  intro h0
                  have hdvd : p ∣ n + 1 - r := (CharP.cast_eq_zero_iff K p _).mp h0
                  have hle : p ≤ n + 1 - r := Nat.le_of_dvd (by omega) hdvd
                  omega
                exact (mul_eq_zero.mp hcoord).resolve_left hne
              · intro k _ hkne
                have : k.1 ≠ n + 1 - r := fun h ↦ hkne (Fin.ext h)
                simp [this]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
          by_cases hj0 : j.1 = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hjeq]; simp
          · have hj_zero : B.repr v.1 j = 0 := by
              have hjeq : j = ⟨n + 1 - (n + 1 - j.1), by have := j.2; omega⟩ := by
                apply Fin.ext; dsimp; have := j.2; omega
              rw [hjeq]
              exact hzero (n + 1 - j.1) (by have := j.2; omega) (by omega)
            have hne : (⟨0, by omega⟩ : Fin (n + 1)) ≠ j := fun h ↦
              hj0 (congrArg Fin.val h).symm
            rw [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_eq_of_ne hne.symm,
              smul_zero, hj_zero] }
    rw [← eKer.finrank_eq, finrank_self]
  rw [blockCount_eq_single_of_finrank_ker_eq_one hunip hker d, hfin]

/-- **Jordan decomposition of `S^p(J_2)`** (`results/half-spin-oddp-kgen-phi-extend.md` §2,
`25a6757`): over a field `K` of prime characteristic `p`, `S^p(J_2) ≅ J_p ⊕ J_1`. -/
theorem blockCount_symMap_prime_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) :
    blockCount (symMap p (jordanBlock K 2)) d =
      (if d = p then 1 else 0) + (if d = 1 then 1 else 0) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let B := symTwoBasis K p
  set u := symMap p (jordanBlock K 2)
  set N := u - 1
  -- Compute `N (B k)` explicitly from the Pascal formula
  have hN_apply : ∀ k : Fin (p + 1),
      N (B k) = ∑ j : Fin k.1,
        ((k.1.choose j.1 : ℕ) : K) • B ⟨j.1, by have := k.2; have := j.2; omega⟩ := fun k ↦ by
    simp only [N, LinearMap.sub_apply, Module.End.one_apply, u, B,
      symMap_jordanBlock_two_symTwoBasis, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      Nat.choose_self, Nat.cast_one, one_smul, Fin.eta, add_sub_cancel_right]
  have hNp : N (B ⟨p, by omega⟩) = B ⟨0, by omega⟩ := by
    rw [hN_apply]
    rw [Finset.sum_eq_single (⟨0, hp.pos⟩ : Fin p)]
    · simp
    · intro j _ hj0
      have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hdvd : p ∣ p.choose j.1 := by
        have hjlt : j.1 < p ^ 1 := by rw [pow_one]; exact j.2
        have h := hp.dvd_choose_pow (n := 1) hj0' (ne_of_lt hjlt)
        simpa using h
      have hcast : ((p.choose j.1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd
      rw [hcast, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Split `Sym^p(K^2)` into `W_p ⊕ W_1` via the new basis `e_0, ..., e_{p-1}, (e_p - e_1)`
  let eSplit : Sym[K]^p (Fin 2 → K) ≃ₗ[K] (Fin p → K) × K :=
    B.equivFun.trans
      { toFun := fun c ↦
          (fun i : Fin p ↦ if i.1 = 1 then c ⟨1, by have := hp.one_lt; omega⟩ + c ⟨p, by omega⟩
            else c ⟨i.1, by omega⟩,
           c ⟨p, by omega⟩)
        map_add' := fun a b ↦ Prod.ext (funext fun i ↦ by
          by_cases hi1 : i.1 = 1 <;> simp [hi1]; ring) rfl
        map_smul' := fun r a ↦ Prod.ext (funext fun i ↦ by
          by_cases hi1 : i.1 = 1 <;> simp [hi1, mul_add]) rfl
        invFun := fun q k ↦
          if hk : k.1 = p then q.2
          else if h1 : k.1 = 1 then q.1 ⟨1, hp.one_lt⟩ - q.2
          else q.1 ⟨k.1, by have := k.2; omega⟩
        left_inv := fun c ↦ funext fun k ↦ by
          by_cases hk : k.1 = p
          · have hkeq : (⟨p, by omega⟩ : Fin (p + 1)) = k := Fin.ext hk.symm
            simp [hk, hkeq]
          · by_cases h1 : k.1 = 1
            · have hkeq : (⟨1, by have := hp.one_lt; omega⟩ : Fin (p + 1)) = k := Fin.ext h1.symm
              simp [h1, hkeq, hp.one_lt.ne]
            · simp [hk, h1]
        right_inv := fun ⟨v, s⟩ ↦ Prod.ext (funext fun i ↦ by
          have hip : i.1 ≠ p := ne_of_lt i.2
          by_cases h1 : i.1 = 1
          · have hieq : (⟨1, hp.one_lt⟩ : Fin p) = i := Fin.ext h1.symm
            simp [h1, hieq, hp.one_lt.ne]
          · simp [hip, h1]) (by simp) }
  -- Define the restricted operator `T_p` on `Fin p → K`
  let T_p : Module.End K (Fin p → K) :=
    { toFun := fun v j ↦ ∑ k ∈ (Finset.univ : Finset (Fin p)).filter (fun k ↦ j.1 ≤ k.1),
        ((k.1.choose j.1 : ℕ) : K) * v k
      map_add' := fun v₁ v₂ ↦ funext fun j ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ funext fun j ↦ by
        simp [Finset.mul_sum, mul_left_comm] }
  -- Check `eSplit` intertwines `u` with `prodMap T_p 1`
  have heSplit : ∀ x, eSplit (u x) = LinearMap.prodMap T_p (1 : Module.End K K) (eSplit x) := by
    have hlin : eSplit.toLinearMap ∘ₗ u =
        LinearMap.prodMap T_p (1 : Module.End K K) ∘ₗ eSplit.toLinearMap := by
      apply B.ext
      intro k
      have hcoord : ∀ m : Fin (p + 1), B.repr (u (B k)) m =
          if m.1 ≤ k.1 then ((k.1.choose m.1 : ℕ) : K) else 0 := fun m ↦ by
        change B.repr (symMap p (jordanBlock K 2) (symTwoBasis K p k)) m = _
        rw [symMap_jordanBlock_two_symTwoBasis, map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
          smul_eq_mul]
        by_cases hmk : m.1 ≤ k.1
        · simp only [hmk, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨m.1, by omega⟩ : Fin (k.1 + 1))]
          · have hmeq : (⟨m.1, by have := k.2; omega⟩ : Fin (p + 1)) = m := Fin.ext rfl
            change ((k.1.choose m.1 : ℕ) : K) * B.repr (B ⟨m.1, by have := k.2; omega⟩) m = _
            rw [hmeq, B.repr_self, Finsupp.single_eq_same, mul_one]
          · intro j _ hjm
            have hne : (⟨j.1, by have := k.2; have := j.2; omega⟩ : Fin (p + 1)) ≠ m := fun h ↦ by
              have hv : j.1 = m.1 := congrArg Fin.val h
              exact hjm (Fin.ext hv)
            change ((k.1.choose j.1 : ℕ) : K) *
              B.repr (B ⟨j.1, by have := k.2; have := j.2; omega⟩) m = 0
            rw [B.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · simp only [hmk, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hjlt : j.1 ≤ k.1 := by have := j.2; omega
          have hne : (⟨j.1, by have := k.2; have := j.2; omega⟩ : Fin (p + 1)) ≠ m := fun h ↦ by
            have hv : j.1 = m.1 := congrArg Fin.val h
            omega
          change ((k.1.choose j.1 : ℕ) : K) *
            B.repr (B ⟨j.1, by have := k.2; have := j.2; omega⟩) m = 0
          rw [B.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
      by_cases hkp : k.1 = p
      · have hk_fin : k = ⟨p, by omega⟩ := Fin.ext hkp
        have hcoord_p : ∀ m : Fin (p + 1), B.repr (u (B ⟨p, by omega⟩)) m =
            if m.1 ≤ p then ((p.choose m.1 : ℕ) : K) else 0 := fun m ↦ by
          simpa [hk_fin] using hcoord m
        rw [hk_fin]
        have hu_p : u (B ⟨p, by omega⟩) = B ⟨0, by omega⟩ + B ⟨p, by omega⟩ := by
          have hsub : u (B ⟨p, by omega⟩) - B ⟨p, by omega⟩ = B ⟨0, by omega⟩ := hNp
          exact eq_add_of_sub_eq hsub
        refine Prod.ext (funext fun j ↦ ?_) ?_
        · have hL : (eSplit (u (B ⟨p, by omega⟩))).1 j =
              if j.1 = 0 then 1 else if j.1 = 1 then 1 else 0 := by
            rw [hu_p]
            change (if j.1 = 1 then
                B.repr (B ⟨0, by omega⟩ + B ⟨p, by omega⟩) ⟨1, by have := hp.one_lt; omega⟩ +
                B.repr (B ⟨0, by omega⟩ + B ⟨p, by omega⟩) ⟨p, by omega⟩
              else B.repr (B ⟨0, by omega⟩ + B ⟨p, by omega⟩) ⟨j.1, by omega⟩) = _
            have hp0 : (0 : ℕ) ≠ p := hp.ne_zero.symm
            have hp1 : (1 : ℕ) ≠ p := hp.one_lt.ne
            simp only [map_add, Finsupp.add_apply, B.repr_self, Finsupp.single_apply, Fin.ext_iff]
            by_cases hj0 : j.1 = 0
            · simp [hj0, hp0.symm]
            · by_cases hj1 : j.1 = 1
              · simp [hj1, hp0, hp1.symm]
              · have hjp : p ≠ j.1 := (ne_of_lt j.2).symm
                simp [hj0, hj1, Ne.symm hj0, hjp]
          have hR : (T_p (eSplit (B ⟨p, by omega⟩)).1) j =
              if j.1 = 0 then 1 else if j.1 = 1 then 1 else 0 := by
            have heBp : (eSplit (B ⟨p, by omega⟩)).1 = Pi.single ⟨1, hp.one_lt⟩ (1 : K) := by
              funext i
              change (if i.1 = 1 then
                  B.repr (B ⟨p, by omega⟩) ⟨1, by have := hp.one_lt; omega⟩ +
                  B.repr (B ⟨p, by omega⟩) ⟨p, by omega⟩
                else B.repr (B ⟨p, by omega⟩) ⟨i.1, by omega⟩) = _
              rw [B.repr_self]
              by_cases hi1 : i.1 = 1
              · have hieq : i = ⟨1, hp.one_lt⟩ := Fin.ext hi1
                simp [hieq, Fin.ext_iff, hp.one_lt.ne.symm]
              · have hpi : p ≠ i.1 := (ne_of_lt i.2).symm
                simp [hi1, Fin.ext_iff, hpi]
            rw [heBp]
            dsimp [T_p]
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceIte]
              rw [Finset.sum_eq_single ⟨1, hp.one_lt⟩]
              · simp
              · intro m _ hm; simp [Pi.single_eq_of_ne hm]
              · intro hnot; exfalso; apply hnot; simp
            · by_cases hj1 : j.1 = 1
              · simp only [hj1, ↓reduceIte]
                rw [Finset.sum_eq_single ⟨1, hp.one_lt⟩]
                · simp
                · intro m _ hm; simp [Pi.single_eq_of_ne hm]
                · intro hnot; exfalso; apply hnot; simp
              · simp only [hj0, hj1, ↓reduceIte]
                refine Finset.sum_eq_zero fun m hm ↦ ?_
                have hjm : j.1 ≤ m.1 := (Finset.mem_filter.mp hm).2
                have hm1 : m ≠ ⟨1, hp.one_lt⟩ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [Pi.single_eq_of_ne hm1]
          exact hL.trans hR.symm
        · change B.repr (u (B ⟨p, by omega⟩)) ⟨p, by omega⟩ =
            B.repr (B ⟨p, by omega⟩) ⟨p, by omega⟩
          rw [hcoord_p, B.repr_self]
          simp
      · have hk_lt : k.1 < p := by have := k.2; omega
        let k' : Fin p := ⟨k.1, hk_lt⟩
        have hBp_zero : B.repr (u (B k)) ⟨p, by omega⟩ = 0 := by
          rw [hcoord]
          simp [not_le_of_gt hk_lt]
        have heBk : (eSplit (B k)).1 = Pi.single k' (1 : K) := by
          funext i
          change (if i.1 = 1 then
              B.repr (B k) ⟨1, by have := hp.one_lt; omega⟩ + B.repr (B k) ⟨p, by omega⟩
            else B.repr (B k) ⟨i.1, by omega⟩) = _
          rw [B.repr_self]
          have hkp' : (⟨p, by omega⟩ : Fin (p + 1)) ≠ k := fun h ↦
            hkp (congrArg Fin.val h).symm
          by_cases hi1 : i.1 = 1
          · simp only [hi1, ↓reduceIte]
            rw [Finsupp.single_eq_of_ne hkp', add_zero]
            by_cases hik : i = k'
            · subst hik
              have hk1 : (⟨1, by have := hp.one_lt; omega⟩ : Fin (p + 1)) = k :=
                Fin.ext hi1.symm
              simp [hk1]
            · have hk1 : (⟨1, by have := hp.one_lt; omega⟩ : Fin (p + 1)) ≠ k := fun h ↦
                hik (Fin.ext (by rw [hi1]; exact congrArg Fin.val h))
              rw [Pi.single_eq_of_ne hik, Finsupp.single_eq_of_ne hk1]
          · simp only [hi1, ↓reduceIte]
            by_cases hik : i = k'
            · subst hik
              have hkeq : (⟨k'.1, by omega⟩ : Fin (p + 1)) = k := Fin.ext rfl
              simp [hkeq]
            · have hkne : (⟨i.1, by omega⟩ : Fin (p + 1)) ≠ k := fun h ↦ by
                have hv : i.1 = k.1 := congrArg Fin.val h
                exact hik (Fin.ext hv)
              rw [Pi.single_eq_of_ne hik, Finsupp.single_eq_of_ne hkne]
        refine Prod.ext (funext fun j ↦ ?_) ?_
        · change (if j.1 = 1 then
              B.repr (u (B k)) ⟨1, by have := hp.one_lt; omega⟩ + B.repr (u (B k)) ⟨p, by omega⟩
            else B.repr (u (B k)) ⟨j.1, by omega⟩) = T_p (eSplit (B k)).1 j
          rw [hBp_zero, add_zero, heBk]
          have hL : (if j.1 = 1 then B.repr (u (B k)) ⟨1, by have := hp.one_lt; omega⟩
              else B.repr (u (B k)) ⟨j.1, by omega⟩) =
              if j.1 ≤ k.1 then ((k.1.choose j.1 : ℕ) : K) else 0 := by
            by_cases hj1 : j.1 = 1
            · simp only [hj1, ↓reduceIte, hcoord]
            · simp only [hj1, ↓reduceIte, hcoord]
          rw [hL]
          dsimp [T_p]
          by_cases hjk : j.1 ≤ k.1
          · simp only [hjk, ↓reduceIte]
            rw [Finset.sum_eq_single k']
            · simp [k']
            · intro m _ hm; simp [Pi.single_eq_of_ne hm]
            · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hjk⟩) hnot
          · simp only [hjk, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hne : m ≠ k' := fun h ↦ hjk (by
              have hm2 := (Finset.mem_filter.mp hm).2
              rw [h] at hm2
              exact hm2)
            simp [Pi.single_eq_of_ne hne]
        · change B.repr (u (B k)) ⟨p, by omega⟩ = B.repr (B k) ⟨p, by omega⟩
          rw [hBp_zero, B.repr_self]
          have hkp' : (⟨p, by omega⟩ : Fin (p + 1)) ≠ k := fun h ↦
            hkp (congrArg Fin.val h).symm
          rw [Finsupp.single_eq_of_ne hkp']
    exact fun x ↦ LinearMap.congr_fun hlin x
  -- Show `T_p` on `Fin p → K` is unipotent with 1-dimensional `ker (T_p - 1)`, hence a single `J_p`
  have hTp_strict : ∀ (v : Fin p → K) (j : Fin p),
      (T_p - 1) v j = ∑ k ∈ (Finset.univ : Finset (Fin p)).filter (fun k ↦ j.1 < k.1),
        ((k.1.choose j.1 : ℕ) : K) * v k := fun v j ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, T_p, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hsplit : ((Finset.univ : Finset (Fin p)).filter (fun k ↦ j.1 ≤ k.1)) =
        insert j ((Finset.univ : Finset (Fin p)).filter (fun k ↦ j.1 < k.1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hle
        rcases eq_or_lt_of_le hle with h | h
        · left; exact (Fin.ext h).symm
        · right; exact h
      · rintro (rfl | hlt)
        · exact le_rfl
        · exact le_of_lt hlt
    have hjnot : j ∉ (Finset.univ : Finset (Fin p)).filter (fun k ↦ j.1 < k.1) := by simp
    rw [hsplit, Finset.sum_insert hjnot, Nat.choose_self, Nat.cast_one, one_mul,
      add_sub_cancel_left]
  have hTp_unip : IsUnipotent T_p := by
    refine ⟨p, ?_⟩
    have hkill : ∀ m (v : Fin p → K) (j : Fin p), p ≤ j.1 + m → ((T_p - 1) ^ m) v j = 0 := by
      intro m
      induction m with
      | zero => intro v j hj; omega
      | succ m ih =>
        intro v j hj
        rw [pow_succ', Module.End.mul_apply, hTp_strict]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hjk : j.1 < k.1 := (Finset.mem_filter.mp hk).2
        rw [ih v k (by omega), mul_zero]
    refine LinearMap.ext fun v ↦ funext fun j ↦ hkill p v j (by omega)
  have hTp_ker : finrank K (LinearMap.ker (T_p - 1)) = 1 := by
    let e0 : K ≃ₗ[K] LinearMap.ker (T_p - 1) :=
      { toFun := fun c ↦ ⟨Pi.single (0 : Fin p) c, by
          rw [LinearMap.mem_ker]
          ext j
          rw [hTp_strict]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hjk : j.1 < k.1 := (Finset.mem_filter.mp hk).2
          have hk0 : k ≠ (0 : Fin p) := fun h ↦ by
            have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
          rw [Pi.single_eq_of_ne hk0, mul_zero]⟩
        map_add' := fun a b ↦ Subtype.ext (funext fun j ↦ by
          by_cases hj : j = (0 : Fin p) <;> simp [hj])
        map_smul' := fun r a ↦ Subtype.ext (funext fun j ↦ by
          by_cases hj : j = (0 : Fin p) <;> simp [hj])
        invFun := fun v ↦ v.1 (0 : Fin p)
        left_inv := fun c ↦ by simp
        right_inv := fun v ↦ by
          refine Subtype.ext (funext fun i ↦ ?_)
          have hv : ∀ j : Fin p,
              ∑ k ∈ (Finset.univ : Finset (Fin p)).filter (fun k ↦ j.1 < k.1),
                ((k.1.choose j.1 : ℕ) : K) * v.1 k = 0 := fun j ↦ by
            have := congr_fun (LinearMap.mem_ker.mp v.2) j
            rwa [hTp_strict] at this
          have hzero_pos : ∀ t : ℕ, ∀ k : Fin p, 0 < k.1 → p - k.1 ≤ t → v.1 k = 0 := by
            intro t
            induction t with
            | zero => intro k _ ht; omega
            | succ t ih =>
              intro k hk0 hle
              let j : Fin p := ⟨k.1 - 1, by omega⟩
              have hjv := hv j
              rw [Finset.sum_eq_single k] at hjv
              · have hchoose : k.1.choose j.1 = k.1 := by
                  have : j.1 = k.1 - 1 := rfl
                  rw [this, Nat.choose_symm_of_eq_add (by omega : k.1 = k.1 - 1 + 1),
                    Nat.choose_one_right]
                rw [hchoose] at hjv
                have hkne : (k.1 : K) ≠ 0 := by
                  intro h0
                  have hdvd := (CharP.cast_eq_zero_iff K p k.1).mp h0
                  exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt k.2)
                exact (mul_eq_zero.mp hjv).resolve_left hkne
              · intro m hm hmk
                have hjm : j.1 < m.1 := (Finset.mem_filter.mp hm).2
                have hkm : k.1 < m.1 := by
                  have hne : m.1 ≠ k.1 := fun h ↦ hmk (Fin.ext h)
                  dsimp [j] at hjm
                  omega
                rw [ih m (by omega) (by omega), mul_zero]
              · intro hnot
                exfalso; apply hnot
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by dsimp [j]; omega⟩
          by_cases hi0 : i = (0 : Fin p)
          · subst hi0; simp
          · have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
            simp [Pi.single_eq_of_ne hi0, hzero_pos p i hipos (by omega)] }
    rw [← e0.finrank_eq, finrank_self]
  rw [blockCount_conj' u (LinearMap.prodMap T_p (1 : Module.End K K)) eSplit heSplit d,
    blockCount_prodMap, blockCount_eq_single_of_finrank_ker_eq_one hTp_unip hTp_ker d,
    blockCount_one, finrank_fin_fun, finrank_self]

/-- In characteristic `p`, `sdim p (S^p(J_2)) = 1` in `ZMod p`. -/
theorem sdim_symMap_prime_jordanBlock_two (p : ℕ) [Fact p.Prime] [CharP K p] :
    sdim p (symMap p (jordanBlock K 2)) = 1 := by
  have hp : p.Prime := Fact.out
  have hfin : finrank K (Sym[K]^p (Fin 2 → K)) = p + 1 := by
    rw [Module.finrank_eq_card_basis (symTwoBasis K p), Fintype.card_fin]
  rw [sdim, hfin]
  have hsub : ({1, p} : Finset ℕ) ⊆ Finset.Icc 1 (p + 1) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [Finset.mem_Icc]
    have := hp.two_le
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hp.one_lt.ne, blockCount_symMap_prime_jordanBlock_two p 1,
      blockCount_symMap_prime_jordanBlock_two p p]
    simp only [hp.one_lt.ne, hp.one_lt.ne', ↓reduceIte, zero_add, add_zero, Nat.cast_one, one_mul,
      ZMod.natCast_self, mul_zero]
    ring
  · intro c hc hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [blockCount_symMap_prime_jordanBlock_two p c]
    simp [hnot.1, hnot.2]

/-- **Barrier B-K (Exact-functor / Koszul barrier)**
(`results/half-spin-oddp-kgen-phi-dossier.md` §4, `results/half-spin-oddp-kgen-phi-extend.md` §2,
`25a6757`, verified in `results/half-spin-oddp-kgen-phi-factcheck-extend.md` Q8 and row 2,
`25a6757`):
over a field `K` of odd prime characteristic `p`, no `ZMod p`-valued invariant `χ` on
finite-dimensional unipotent representations can simultaneously be conjugacy-invariant, additive
on direct sums, multiplicative on tensor products, additive on the canonical Koszul short exact
sequences, and agree with `sdim p` on `J_1`, `J_2`, and `J_p`. -/
theorem barrier_BK (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    (χ : ∀ (M : Type) [AddCommGroup M] [Module K M] [FiniteDimensional K M],
      Module.End K M → ZMod p)
    (hconj : ∀ {M N : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      [AddCommGroup N] [Module K N] [FiniteDimensional K N]
      (f : Module.End K M) (g : Module.End K N) (e : M ≃ₗ[K] N),
      (∀ x, e (f x) = g (e x)) → χ M f = χ N g)
    (hadd : ∀ {M N : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      [AddCommGroup N] [Module K N] [FiniteDimensional K N]
      (f : Module.End K M) (g : Module.End K N),
      χ (M × N) (LinearMap.prodMap f g) = χ M f + χ N g)
    (hmul : ∀ {M N : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      [AddCommGroup N] [Module K N] [FiniteDimensional K N]
      (f : Module.End K M) (g : Module.End K N),
      χ (M ⊗[K] N) (TensorProduct.map f g) = χ M f * χ N g)
    (hses : ∀ {A B C : Type}
      [AddCommGroup A] [Module K A] [FiniteDimensional K A]
      [AddCommGroup B] [Module K B] [FiniteDimensional K B]
      [AddCommGroup C] [Module K C] [FiniteDimensional K C]
      (fA : Module.End K A) (fB : Module.End K B) (fC : Module.End K C)
      (α : A →ₗ[K] B) (β : B →ₗ[K] C),
      Function.Injective α → Function.Surjective β → LinearMap.range α = LinearMap.ker β →
      (∀ a, α (fA a) = fB (α a)) → (∀ b, β (fB b) = fC (β b)) →
      χ B fB = χ A fA + χ C fC)
    (hJ1 : χ (Fin 1 → K) (jordanBlock K 1) = sdim p (jordanBlock K 1))
    (hJ2 : χ (Fin 2 → K) (jordanBlock K 2) = sdim p (jordanBlock K 2))
    (hJp : χ (Fin p → K) (jordanBlock K p) = sdim p (jordanBlock K p)) :
    False := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  -- Evaluate `χ` on `J_1`, `J_2`, `J_p`
  have hvJ1 : χ (Fin 1 → K) (jordanBlock K 1) = 1 := by
    rw [hJ1, sdim_jordanBlock p le_rfl]; norm_num
  have hvJ2 : χ (Fin 2 → K) (jordanBlock K 2) = -2 := by
    rw [hJ2, sdim_jordanBlock p (by omega)]; norm_num
  have hvJp : χ (Fin p → K) (jordanBlock K p) = 0 := by
    rw [hJp, sdim_jordanBlock_of_dvd p hp.one_le (dvd_refl p)]
  -- Unipotency helpers
  have hJ1_unip : IsUnipotent (jordanBlock K 1) := ⟨1, by
    rw [jordanBlock_sub_one]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change ((shift K 1 ^ 1) v) i = 0
    rw [shift_pow_apply]
    simp⟩
  have hJ2_unip : IsUnipotent (jordanBlock K 2) := ⟨2, by
    rw [jordanBlock_sub_one]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change ((shift K 2 ^ 2) v) i = 0
    rw [shift_pow_apply]
    simp [show ¬ i.1 + 2 < 2 by omega]⟩
  have hJp_unip : IsUnipotent (jordanBlock K p) := ⟨p, by
    rw [jordanBlock_sub_one]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change ((shift K p ^ p) v) i = 0
    rw [shift_pow_apply]
    simp [show ¬ i.1 + p < p by omega]⟩
  -- `χ (Λ^2 J_2) = 1`
  have hvExt2 : χ (⋀[K]^2 (Fin 2 → K)) (extMap 2 (jordanBlock K 2)) = 1 := by
    have hbc : ∀ d, blockCount (extMap 2 (jordanBlock K 2)) d = blockCount (jordanBlock K 1) d :=
      fun d ↦ by
        have h := blockCount_extMap_finrank hJ2_unip d
        rw [finrank_fin_fun] at h
        rw [h, blockCount_jordanBlock K one_pos d]
    obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq (isUnipotent_extMap p hJ2_unip 2)
      hJ1_unip hbc
    rw [hconj _ _ e he, hvJ1]
  -- `S^0 J_2 ≅ J_1` and `S^1 J_2 ≅ J_2`
  let s : ℕ → ZMod p := fun n ↦ χ (Sym[K]^n (Fin 2 → K)) (symMap n (jordanBlock K 2))
  have hs0 : s 0 = 1 := by
    let e0 : Sym[K]^0 (Fin 2 → K) ≃ₗ[K] (Fin 1 → K) := (symTwoBasis K 0).equivFun
    have he0 : ∀ x, e0 (symMap 0 (jordanBlock K 2) x) = jordanBlock K 1 (e0 x) := by
      have hlin : e0.toLinearMap ∘ₗ symMap 0 (jordanBlock K 2) =
          jordanBlock K 1 ∘ₗ e0.toLinearMap := by
        apply (symTwoBasis K 0).ext
        intro k
        have hk : k = 0 := Fin.ext (by omega)
        subst hk
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        change (symTwoBasis K 0).repr (symMap 0 (jordanBlock K 2) (symTwoBasis K 0 0)) 0 =
          jordanBlock K 1 (fun j ↦ (symTwoBasis K 0).repr (symTwoBasis K 0 0) j) 0
        rw [symMap_jordanBlock_two_symTwoBasis]
        simp [jordanBlock, shift]
      exact fun x ↦ LinearMap.congr_fun hlin x
    rw [show s 0 = χ (Sym[K]^0 (Fin 2 → K)) (symMap 0 (jordanBlock K 2)) from rfl,
      hconj _ _ e0 he0, hvJ1]
  have hs1 : s 1 = -2 := by
    let e1 : Sym[K]^1 (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := (symTwoBasis K 1).equivFun
    have he1 : ∀ x, e1 (symMap 1 (jordanBlock K 2) x) = jordanBlock K 2 (e1 x) := by
      have hlin : e1.toLinearMap ∘ₗ symMap 1 (jordanBlock K 2) =
          jordanBlock K 2 ∘ₗ e1.toLinearMap := by
        apply (symTwoBasis K 1).ext
        intro k
        funext i
        change (symTwoBasis K 1).repr (symMap 1 (jordanBlock K 2) (symTwoBasis K 1 k)) i =
          jordanBlock K 2 (fun j ↦ (symTwoBasis K 1).repr (symTwoBasis K 1 k) j) i
        rw [symMap_jordanBlock_two_symTwoBasis]
        fin_cases k <;> fin_cases i <;>
          simp [jordanBlock, shift, Fin.sum_univ_two]
      exact fun x ↦ LinearMap.congr_fun hlin x
    rw [show s 1 = χ (Sym[K]^1 (Fin 2 → K)) (symMap 1 (jordanBlock K 2)) from rfl,
      hconj _ _ e1 he1, hvJ2]
  -- Koszul recurrence: `s (n + 2) = -2 * s (n + 1) - s n`
  have hrec : ∀ n, s (n + 2) = -2 * s (n + 1) - s n := fun n ↦ by
    obtain ⟨hinj, hsurj, hexact, hnat1, hnat2⟩ := koszul_exact_jordanBlock_two (K := K) n
    have hEq := hses
      (TensorProduct.map (extMap 2 (jordanBlock K 2)) (symMap n (jordanBlock K 2)))
      (TensorProduct.map (jordanBlock K 2) (symMap (n + 1) (jordanBlock K 2)))
      (symMap (n + 2) (jordanBlock K 2))
      (koszulDiff K (Fin 2 → K) n) (symMul K (Fin 2 → K) (n + 1))
      hinj hsurj hexact hnat1 hnat2
    rw [hmul, hmul, hvJ2, hvExt2, one_mul] at hEq
    change (-2 : ZMod p) * s (n + 1) = s n + s (n + 2) at hEq
    linear_combination -hEq
  -- Closed form: `s n = (-1)^n * (n + 1)`
  have hs_formula : ∀ n, s n = (-1 : ZMod p) ^ n * ((n + 1 : ℕ) : ZMod p) := by
    have hpair : ∀ n, s n = (-1 : ZMod p) ^ n * ((n + 1 : ℕ) : ZMod p) ∧
        s (n + 1) = (-1 : ZMod p) ^ (n + 1) * ((n + 2 : ℕ) : ZMod p) := by
      intro n
      induction n with
      | zero => exact ⟨by simpa using hs0, by simpa using hs1⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [hrec n, ih.1, ih.2]
        push_cast
        ring
    exact fun n ↦ (hpair n).1
  -- Evaluate `s p` via the Koszul formula: `s p = -1`
  have hsp_koszul : s p = -1 := by
    rw [hs_formula p, hodd.neg_one_pow, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add,
      mul_one]
  -- Evaluate `s p` directly from `S^p(J_2) ≅ J_p ⊕ J_1`: `s p = 1`
  have hsp_direct : s p = 1 := by
    have hsym_unip : IsUnipotent (symMap p (jordanBlock K 2)) := by
      rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
      refine ⟨1, ?_⟩
      have hpow : ∀ k, (symMap p (jordanBlock K 2)) ^ k = symMap p (jordanBlock K 2 ^ k) :=
        fun k ↦ by
          induction k with
          | zero => simp [symMap, Module.End.one_eq_id, SymmetricPower.map_id]
          | succ k ih =>
            rw [pow_succ, pow_succ, ih, symMap, symMap, Module.End.mul_eq_comp,
              Module.End.mul_eq_comp, ← SymmetricPower.map_comp]
            rfl
      rw [hpow, jordanBlock_pow_prime_pow p (by simp [hp.two_le]), symMap, Module.End.one_eq_id,
        SymmetricPower.map_id, Module.End.one_eq_id]
    have hprod_unip : IsUnipotent (LinearMap.prodMap (jordanBlock K p) (jordanBlock K 1)) := by
      rw [isUnipotent_iff_exists_pow_prime_pow_eq_one p]
      refine ⟨1, ?_⟩
      have hpow : ∀ k, (LinearMap.prodMap (jordanBlock K p) (jordanBlock K 1)) ^ k =
          LinearMap.prodMap (jordanBlock K p ^ k) (jordanBlock K 1 ^ k) := fun k ↦ by
        induction k with
        | zero => ext x <;> simp
        | succ k ih =>
          rw [pow_succ, ih]
          ext x <;> simp [pow_succ, Module.End.mul_apply]
      rw [hpow, jordanBlock_pow_prime_pow p (by simp),
        jordanBlock_pow_prime_pow p (by simp [hp.one_le])]
      ext x <;> simp
    have hbc : ∀ d, blockCount (symMap p (jordanBlock K 2)) d =
        blockCount (LinearMap.prodMap (jordanBlock K p) (jordanBlock K 1)) d := fun d ↦ by
      rw [blockCount_symMap_prime_jordanBlock_two p d, blockCount_prodMap,
        blockCount_jordanBlock K hp.pos d, blockCount_jordanBlock K one_pos d]
    obtain ⟨e, he⟩ := exists_linearEquiv_of_blockCount_eq hsym_unip hprod_unip hbc
    rw [show s p = χ (Sym[K]^p (Fin 2 → K)) (symMap p (jordanBlock K 2)) from rfl,
      hconj _ _ e he, hadd, hvJp, hvJ1, zero_add]
  -- Contradiction: `-1 = 1` in `ZMod p` implies `p ∣ 2`
  have h2 : (2 : ZMod p) = 0 := by
    have : (-1 : ZMod p) = 1 := hsp_koszul.symm.trans hsp_direct
    linear_combination -this
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hge : 2 ≤ p := hp.two_le
  omega

end SymTwoAndBarrierBK

end OddPBarrier

