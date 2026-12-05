module

public import OddPJordan.BCoreFamilies

set_option linter.style.header false

/-!
# All-Level Tower Lifting for Odd-`p` Exterior Parity (`OddPJordan.TowerLifting`)

Extends `OddPJordan.BCoreFamilies` beyond the `d < 2 * p ^ 2` ceiling by combining:
1. **Simultaneous equivariant exterior retraction** (`wedge_retract_of_choose_ne_zero_forall`) and
   **Lucas closure on `HasLayerParity`** (`hasLayerParity_extMap_of_choose_not_dvd`,
   `hasLayerParity_extMap_all_of_mul_lt_two_sq`): whenever `w * c < 2 * p ^ 2` (`c ≤ p`),
   degree-`p` `HasLayerParity` on `J_w ⊠ J_c^P` implies `HasLayerParity` in **every** degree
   `a : ℕ`.
2. **All-degree `c = p` layer parity** (`hasLayerParity_extMap_tensor_c_prime_all`): full parity on
   `J_w` implies `HasLayerParity` on `Λ^n(J_w ⊠ J_p^P)` in every degree `n : ℕ`.
3. **Odd-and-even full parity below `2 * p ^ 2`** (`fullParity_of_degP_lt_two_sq`): removes the
   `Even d` restriction from `hasParity_extMap_jordanBlock_of_degP_lt_two_sq`, allowing both even
   and odd settled blocks to feed inductively into higher levels.
4. **All-level upper- and lower-band tower lifting**:
   * `fullParity_prime_pow_sub_le_prime`: full `P(p ^ N - w)` for all odd `p`, `N ≥ 1`, `w ≤ p`.
   * `fullParity_prime_pow_sub_le_add_two`: full `P(p ^ N - w)` for all odd `p`, `N ≥ 2`,
     `w ≤ p + 2`.
   * `fullParity_prime_pow_sub_of_settled_sq`: full `P(p ^ N - w)` for all odd `p`, `N ≥ 2`, and
     every `w ≤ p ^ 2` with `w * (p - 1) < 2 * p ^ 2` whose `p ^ 2 - w` has degree-`p` parity.
   * `fullParity_prime_pow_add`: full `P(p ^ N + w)` for all odd `p`, `N ≥ 1`, `w < p`.
   * `fullParity_char3_pow_sub`, `fullParity_char3_pow_add`, `fullParity_char3_lt_36`: full
     `P(3 ^ N ± w)` for all `N ≥ 1`, `w ≤ 8`, and full `P(d)` for **all** `d < 36` in
     characteristic `3` directly from the `p`-uniform tower step (note that
     `OddPJordan.Char3Complete` independently settles characteristic `3` for all `d : ℕ`).
5. **Upgraded multi-block `solve_thm69_tower` and `hasLambdaSdim_tower`**: unconditional
   `S⁺ ≇ S⁻` and `(Λ-sdim)` for all very even Lagrangians built from `p ^ k * e` with `e` in any
   tower-settled family.
-/

@[expose] public section

namespace OddPJordan

open Module SpinJordan OddPBarrier
open scoped TensorProduct

section EquivariantLucasLayerParity

variable {K M N : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Simultaneous functorial exterior direct-summand retract: if `b ≤ a` and
`(a.choose b : K) ≠ 0`, then there exist `K`-linear maps `ι, π` with `π ∘ ι = id` intertwining
`extMap a f` and `extMap b f ⊗ extMap (a - b) f` for **every** `f : Module.End K M`
simultaneously. -/
theorem wedge_retract_of_choose_ne_zero_forall
    {a b : ℕ} (hba : b ≤ a) (hch : (a.choose b : K) ≠ 0) :
    ∃ (ι : (⋀[K]^a M) →ₗ[K] (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M))
      (π : (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) →ₗ[K] (⋀[K]^a M)),
      (∀ x, π (ι x) = x) ∧
      (∀ (f : Module.End K M) x,
        ι (extMap a f x) = TensorProduct.map (extMap b f) (extMap (a - b) f) (ι x)) ∧
      (∀ (f : Module.End K M) y,
        π (TensorProduct.map (extMap b f) (extMap (a - b) f) y) = extMap a f (π y)) := by
  classical
  have hsum : b + (a - b) = a := Nat.add_sub_of_le hba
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
  have hμ_nat : ∀ (f : Module.End K M) z,
      μ (TensorProduct.map (extMap b f) (extMap (a - b) f) z) = extMap a f (μ z) := by
    intro f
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
  let term : SubB → (Fin a → M) → (⋀[K]^b M) ⊗[K] (⋀[K]^(a - b) M) := fun s v ↦
    (Equiv.Perm.sign (σ s)) •
      (exteriorPower.ιMulti K b (fun j ↦ v (e₁ s j).1) ⊗ₜ[K]
        exteriorPower.ιMulti K (a - b) (fun j ↦ v (e₂ s j).1))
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
          apply Subtype.ext; ext k; simp [sw, swPerm]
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
            dsimp only [τ₁, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]; rfl
          have hτ₂_val : ∀ k : Fin (a - b), (e₂ (sw s) (τ₂ k)).1 = swPerm (e₂ s k).1 := fun k ↦ by
            dsimp only [τ₂, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]; rfl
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
            have hconj : Equiv.Perm.sign τ = Equiv.Perm.sign (Equiv.sumCongr τ₁ τ₂) := by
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
  have hΔ_nat : ∀ (f : Module.End K M) x, Δ (extMap a f x) =
      TensorProduct.map (extMap b f) (extMap (a - b) f) (Δ x) := by
    intro f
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
  refine ⟨(a.choose b : K)⁻¹ • Δ, μ, ?_, ?_, hμ_nat⟩
  · intro x
    simp only [LinearMap.smul_apply, map_smul, hμΔ, smul_smul, inv_mul_cancel₀ hch, one_smul]
  · intro f x
    simp only [LinearMap.smul_apply, map_smul, hΔ_nat]

/-- Helper: `(D, x)`-equivariant retraction bounds `BottomLayer` block counts from above. -/
private lemma blockCount_bottomLayerMap_of_retract' [FiniteDimensional K M] [FiniteDimensional K N]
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
    congr 1; apply Subtype.ext; exact LinearMap.congr_fun hπι v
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

/-- **Equivariant Lucas Closure Step on `HasLayerParity`**: if `b ≤ a`, `¬ p ∣ a.choose b`, and
both `⋀^b M` and `⋀^(a - b) M` satisfy `HasLayerParity` with common slope `σ`, then `⋀^a M`
satisfies `HasLayerParity` with slope `σ`. -/
theorem hasLayerParity_extMap_of_choose_not_dvd [FiniteDimensional K M]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {DM xM : Module.End K M} (hDM : DM ^ p = 0) (hM : Commute DM xM) (hxM : IsUnipotent xM)
    (σ : ZMod 2) {a b : ℕ} (hba : b ≤ a) (hch : ¬ p ∣ a.choose b)
    (hb : HasLayerParity p (extMap b (1 + DM) - 1) (extMap b xM)
      (commute_extMap_diff hM b) ((b : ZMod 2) * σ + 1))
    (hab : HasLayerParity p (extMap (a - b) (1 + DM) - 1) (extMap (a - b) xM)
      (commute_extMap_diff hM (a - b)) (((a - b : ℕ) : ZMod 2) * σ + 1)) :
    HasLayerParity p (extMap a (1 + DM) - 1) (extMap a xM)
      (commute_extMap_diff hM a) ((a : ZMod 2) * σ + 1) := by
  have hch_K : (a.choose b : K) ≠ 0 := fun h0 ↦ hch ((CharP.cast_eq_zero_iff K p _).mp h0)
  obtain ⟨ι, π, hπι, hι_nat, hπ_nat⟩ :=
    wedge_retract_of_choose_ne_zero_forall (K := K) (M := M) hba hch_K
  have hten := hasLayerParity_tensor p hp_odd
    (extMap_one_add_sub_one_pow_prime p hDM b)
    (extMap_one_add_sub_one_pow_prime p hDM (a - b))
    (commute_extMap_diff hM b) (commute_extMap_diff hM (a - b))
    (isUnipotent_extMap p hxM b) (isUnipotent_extMap p hxM (a - b))
    hb hab
  have hpar : ((b : ZMod 2) * σ + 1) + (((a - b : ℕ) : ZMod 2) * σ + 1) + 1 =
      (a : ZMod 2) * σ + 1 := by
    have hsum : (b : ZMod 2) + ((a - b : ℕ) : ZMod 2) = (a : ZMod 2) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hba]
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    calc ((b : ZMod 2) * σ + 1) + (((a - b : ℕ) : ZMod 2) * σ + 1) + 1
        = ((b : ZMod 2) + ((a - b : ℕ) : ZMod 2)) * σ + 1 + (1 + 1) := by ring
      _ = (a : ZMod 2) * σ + 1 := by rw [hsum, h2, add_zero]
  rw [hpar] at hten
  have hιD : ∀ v, ι ((extMap a (1 + DM) - 1) v) =
      tensorDiff (extMap b (1 + DM) - 1) (extMap (a - b) (1 + DM) - 1) (ι v) := fun v ↦ by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, hι_nat (1 + DM), tensorDiff,
      add_sub_cancel]
  have hπD : ∀ w, π (tensorDiff (extMap b (1 + DM) - 1) (extMap (a - b) (1 + DM) - 1) w) =
      (extMap a (1 + DM) - 1) (π w) := fun w ↦ by
    simp only [tensorDiff, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel, map_sub,
      hπ_nat (1 + DM)]
  intro c' hc1 hcp d hd hne
  refine hten c' hc1 hcp d hd ?_
  have hle := blockCount_bottomLayerMap_of_retract'
    (commute_extMap_diff hM a)
    (commute_tensorDiff_tensorMap (commute_extMap_diff hM b) (commute_extMap_diff hM (a - b)))
    ι π (LinearMap.ext hπι) hιD hπD (hι_nat xM) (hπ_nat xM) c' d
  omega

/-- **Full-Degree `HasLayerParity` on `J_w ⊠ J_c^P` when `w * c < 2 * p ^ 2`**:
for every odd prime `p`, `c ≤ p`, `w * c < 2 * p ^ 2`, degree-`p` `HasLayerParity` on
`Λ^p(J_w ⊠ J_c^P)` implies `HasLayerParity` in **every** degree `a : ℕ`. -/
theorem hasLayerParity_extMap_all_of_mul_lt_two_sq (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w c : ℕ} (hcp : c ≤ p) (hmul : w * c < 2 * p ^ 2)
    (hdegP : HasLayerParity p
      (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap p (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w c) p)
      ((p : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1)) :
    ∀ a : ℕ, HasLayerParity p
      (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
      (extMap a (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w c) a)
      ((a : ZMod 2) * ((w + c : ℕ) : ZMod 2) + 1) := by
  have hp : p.Prime := Fact.out
  let σ : ZMod 2 := ((w + c : ℕ) : ZMod 2)
  let 𝒜 : Set ℕ := {a | HasLayerParity p
    (extMap a (1 + LinearMap.lTensor (Fin w → K) (shift K c)) - 1)
    (extMap a (LinearMap.rTensor (Fin c → K) (jordanBlock K w)))
    (commute_extMap_diff (commute_tensor_jordanBlock w c) a)
    ((a : ZMod 2) * σ + 1)}
  have hle_wc : ∀ a, a ≤ w * c → a ∈ 𝒜 := by
    refine lucas_parity_closure p (w * c) 𝒜
      (fun a ha _ ↦ hasLayerParity_extMap_tensor_lt_prime p hp_odd w c a hcp ha)
      (fun a ha hmem ↦ ?_)
      (fun a b hba _ hb hab hch ↦
        hasLayerParity_extMap_of_choose_not_dvd p hp_odd
          (lTensor_shift_pow_prime p w c hcp)
          (commute_tensor_jordanBlock w c)
          (IsUnipotent.tensorMap (isUnipotent_jordanBlock K w) (isUnipotent_one (K := K)))
          σ hba hch hb hab)
      (fun j hj h2pj ↦ ?_)
    · obtain ⟨e, heD, hex⟩ := extMap_tensor_jordanBlock_dual_equiv (K := K) w c a ha
      have hpar : (((w * c - a : ℕ) : ZMod 2) * σ + 1) = (a : ZMod 2) * σ + 1 := by
        dsimp only [σ]
        rw [Nat.cast_sub ha, Nat.cast_mul, Nat.cast_add]
        have hwc : ((w : ZMod 2) * (c : ZMod 2)) * ((w : ZMod 2) + (c : ZMod 2)) = 0 := by
          generalize (w : ZMod 2) = x; generalize (c : ZMod 2) = y
          fin_cases x <;> fin_cases y <;> rfl
        have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
        rw [sub_mul, hwc, zero_sub, hneg]
      change HasLayerParity p _ _ _ (((w * c - a : ℕ) : ZMod 2) * σ + 1)
      rw [hpar]
      refine hasLayerParity_conj _ _ e.symm (fun z ↦ ?_) (fun z ↦ ?_) hmem
      · apply e.injective
        rw [LinearEquiv.apply_symm_apply, LinearMap.sub_apply, LinearMap.sub_apply,
          Module.End.one_apply, Module.End.one_apply, map_sub, heD,
          LinearEquiv.apply_symm_apply]
      · apply e.injective
        rw [LinearEquiv.apply_symm_apply, hex, LinearEquiv.apply_symm_apply]
    · have hj1 : j = 1 := by
        by_contra hne
        have hj2 : 2 ≤ j := by omega
        have hpow : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
        omega
      subst hj1; simpa [pow_one, 𝒜, σ] using hdegP
  intro a
  by_cases ha : a ≤ w * c
  · exact hle_wc a ha
  · exact hasLayerParity_extMap_tensor_of_gt p w c a (by omega) _

end EquivariantLucasLayerParity

/-! ### 2. General `FullParity`, All-Degree `c = p`, and Odd-or-Even `d < 2 * p ^ 2` -/

section FullParityAndTower

variable {K : Type*} [Field K]

/-- Full exterior-power parity law `P(d)` for any `d : ℕ` (even, odd, or zero):
for every `n : ℕ`, every non-`p`-divisible Jordan block of `Λ^n(J_d)` has size parity
`n * (d + 1) + 1` mod `2` (equivalently `n * (d - 1) + 1` for `d ≥ 1`, and `n + 1` for even `d`). -/
def FullParity (K : Type*) [Field K] (p d : ℕ) : Prop :=
  ∀ n : ℕ, HasParity p (extMap n (jordanBlock K d))
    ((n : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1)

/-- `FullParity K p d` for even `d` equals the standard target `((n + 1 : ℕ) : ZMod 2)`. -/
lemma fullParity_even_iff (p : ℕ) {d : ℕ} (hd : Even d) :
    FullParity K p d ↔
      ∀ n : ℕ, HasParity p (extMap n (jordanBlock K d)) ((n + 1 : ℕ) : ZMod 2) := by
  have hd1 : ((d + 1 : ℕ) : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hd
    rw [ht]; push_cast
    have htt : (t : ZMod 2) + (t : ZMod 2) = 0 := by
      generalize (t : ZMod 2) = x; fin_cases x <;> rfl
    rw [htt, zero_add]
  constructor <;> intro h n <;> simpa [FullParity, hd1, Nat.cast_add, Nat.cast_one] using h n

/-- `FullParity K p d` implies the `d - 1` form `((n * (d - 1) + 1 : ℕ) : ZMod 2)` for `1 ≤ d`. -/
lemma fullParity_sub_one {p d : ℕ} (hd : 1 ≤ d) (hP : FullParity K p d) (n : ℕ) :
    HasParity p (extMap n (jordanBlock K d)) ((n * (d - 1) + 1 : ℕ) : ZMod 2) := by
  have hEq : ((n * (d - 1) + 1 : ℕ) : ZMod 2) = (n : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
    rw [hneg]
  rw [hEq]; exact hP n

/-- `FullParity` implies `HasLambdaSdim` for every `d : ℕ` (even, odd, or zero). -/
theorem hasLambdaSdim_of_fullParity (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    (hP : FullParity K p d) : HasLambdaSdim p (jordanBlock K d) := by
  by_cases hd0 : d = 0
  · subst hd0
    apply hasLambdaSdim_of_hasParity p
    intro r
    cases r with
    | zero => simpa [FullParity] using hP 0
    | succ r =>
      exact hasParity_of_inIp (fun c _ ↦
        blockCount_extMap_of_finrank_lt (jordanBlock K 0) (by simp) c) _
  · exact hasLambdaSdim_of_hasParity p (fullParity_sub_one (by omega) hP)

/-- `FullParity` holds for `d = 0`. -/
lemma fullParity_zero (p : ℕ) : FullParity K p 0 := fun n ↦ by
  cases n with
  | zero =>
    intro c _ hne; rw [blockCount_extMap_zero] at hne
    have hc1 : c = 1 := by by_contra h; simp [h] at hne
    rw [hc1]; simp
  | succ n =>
    exact hasParity_of_inIp (fun c _ ↦
      blockCount_extMap_of_finrank_lt (jordanBlock K 0) (by simp) c) _

/-- `FullParity` is closed under multiplication by `p ^ k` (Theorem 6, both even and odd `e`). -/
theorem fullParity_mul_prime_pow (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {e : ℕ} (k : ℕ) (hPe : FullParity K p e) : FullParity K p (p ^ k * e) := by
  by_cases he0 : e = 0
  · subst he0; rw [mul_zero]; exact fullParity_zero p
  · have hpos : 1 ≤ p ^ k * e := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos k) (by omega)
    have hres := theorem6_mul_prime_pow p hp_odd (by omega : 1 ≤ e) k
      (fullParity_sub_one (by omega) hPe)
    intro n
    have hEq : ((n * (p ^ k * e - 1) + 1 : ℕ) : ZMod 2) =
        (n : ZMod 2) * ((p ^ k * e + 1 : ℕ) : ZMod 2) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_add, Nat.cast_one]
      have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
      rw [hneg]
    simpa [hEq] using hres n

/-- **All-Degree `c = p` `HasLayerParity`**: if `FullParity K p w`, then `J_w ⊠ J_p^P` satisfies
`HasLayerParity` in **every** degree `n : ℕ`. -/
theorem hasLayerParity_extMap_tensor_c_prime_all (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp_odd : Odd p) {w : ℕ} (hPw : FullParity K p w) (n : ℕ) :
    HasLayerParity p
      (extMap n (1 + LinearMap.lTensor (Fin w → K) (shift K p)) - 1)
      (extMap n (LinearMap.rTensor (Fin p → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w p) n)
      ((n : ZMod 2) * ((w + p : ℕ) : ZMod 2) + 1) := by
  have hp_zmod : (p : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hp_odd; rw [ht]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  intro c' hc1 hcp d hd hne
  rw [blockCount_bottomLayer_extMap_jordanBlock_prime p hp_odd w n
    (commute_tensor_jordanBlock w p) hc1 hcp d] at hne
  by_cases hcond : c' = 1 ∧ p ∣ n
  · rcases hcond with ⟨rfl, hpn⟩
    simp only [hpn, and_self, ↓reduceIte] at hne
    have hpar := hPw (n / p) d hd hne
    have hnp : ((n / p : ℕ) : ZMod 2) = (n : ZMod 2) := by
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
      have := congrArg (Nat.cast (R := ZMod 2)) hmul
      rw [Nat.cast_mul, hp_zmod, one_mul] at this
      exact this
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [hpar, hnp, Nat.cast_add, Nat.cast_add, hp_zmod, Nat.cast_one]
    calc (n : ZMod 2) * ((w : ZMod 2) + 1) + 1
        = (n : ZMod 2) * ((w : ZMod 2) + 1) + 1 + (1 + 1) := by rw [h2, add_zero]
      _ = (n : ZMod 2) * ((w : ZMod 2) + 1) + 1 + 1 + 1 := by ring
  · simp [hcond] at hne

/-- **General Odd-and-Even Full `P(d)` for `d < 2 * p ^ 2`**: for any odd prime `p` and any
`d < 2 * p ^ 2` (even OR odd), degree-`p` `(B_core)` implies `FullParity K p d`. -/
theorem fullParity_of_degP_lt_two_sq (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {d : ℕ} (hd_lt : d < 2 * p ^ 2)
    (hb : HasParity p (extMap p (jordanBlock K d))
      ((p : ZMod 2) * ((d + 1 : ℕ) : ZMod 2) + 1)) :
    FullParity K p d := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
  by_cases hd0 : d = 0
  · subst hd0; exact fullParity_zero p
  · let σ : ZMod 2 := ((d + 1 : ℕ) : ZMod 2)
    let 𝒜 : Set ℕ := {a | HasParity p (extMap a (jordanBlock K d)) ((a : ZMod 2) * σ + 1)}
    have hle : ∀ a, a ≤ d → a ∈ 𝒜 := by
      refine lucas_parity_closure p d 𝒜 ?_ ?_ ?_ ?_
      · intro a ha _
        have h64 := solve_prop64 (K := K) p hp_odd (by omega : 1 ≤ d) ha
        have hEq : ((a * (d - 1) + 1 : ℕ) : ZMod 2) = (a : ZMod 2) * σ + 1 := by
          dsimp only [σ]
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_add,
            Nat.cast_one]
          have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
          rw [hneg]
        rwa [hEq] at h64
      · intro a ha hmem c hc hne
        have hcompl := blockCount_extMap_compl (isUnipotent_jordanBlock K d)
          (by rw [finrank_fin_fun]; exact Nat.sub_add_cancel ha) c
        rw [hcompl] at hne
        rw [hmem c hc hne]
        dsimp only [σ]
        rw [Nat.cast_sub ha, Nat.cast_add, Nat.cast_one]
        have hd_mul : (d : ZMod 2) * ((d : ZMod 2) + 1) = 0 := by
          generalize (d : ZMod 2) = x; fin_cases x <;> rfl
        have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
        rw [sub_mul, hd_mul, zero_sub, hneg]
      · intro a b hba _ hmb hmab hch c hc hne
        have hch_K : (a.choose b : K) ≠ 0 := fun h0 ↦ hch ((CharP.cast_eq_zero_iff K p _).mp h0)
        have hle_bc := wedge_summand_of_choose_ne_zero (jordanBlock K d) hba hch_K c
        have hten_ne : blockCount (TensorProduct.map (extMap b (jordanBlock K d))
            (extMap (a - b) (jordanBlock K d))) c ≠ 0 := by omega
        have hten := hasParity_tensor_unconditional p hp2
          (isUnipotent_extMap p (isUnipotent_jordanBlock K d) b)
          (isUnipotent_extMap p (isUnipotent_jordanBlock K d) (a - b))
          hmb hmab c hc hten_ne
        rw [hten]
        have hsum : (b : ZMod 2) + ((a - b : ℕ) : ZMod 2) = (a : ZMod 2) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hba]
        have h2 : (1 + 1 : ZMod 2) = 0 := by decide
        calc ((b : ZMod 2) * σ + 1) + (((a - b : ℕ) : ZMod 2) * σ + 1) + 1
            = ((b : ZMod 2) + ((a - b : ℕ) : ZMod 2)) * σ + 1 + (1 + 1) := by ring
          _ = (a : ZMod 2) * σ + 1 := by rw [hsum, h2, add_zero]
      · intro j hj h2pj
        have hj1 : j = 1 := by
          by_contra hne
          have hj2 : 2 ≤ j := by omega
          have hpow : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
          omega
        subst hj1; simpa [pow_one, 𝒜, σ] using hb
    intro n
    by_cases hn : n ≤ d
    · exact hle n hn
    · exact hasParity_of_inIp (fun c _ ↦
        blockCount_extMap_of_finrank_lt (jordanBlock K d) (by rw [finrank_fin_fun]; omega) c) _

/-- `FullParity` holds for EVERY `d < 2 * p` (even or odd). -/
theorem fullParity_of_lt_two_mul (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {d : ℕ} (hd : d < 2 * p) : FullParity K p d := by
  have hp : p.Prime := Fact.out
  have hlt : d < 2 * p ^ 2 := by nlinarith [hp.two_le]
  refine fullParity_of_degP_lt_two_sq p hp_odd hlt ?_
  by_cases hdp : d < p
  · exact hasParity_of_inIp (fun c _ ↦
      blockCount_extMap_of_finrank_lt (jordanBlock K d) (by rw [finrank_fin_fun]; exact hdp) c) _
  · have hsub_lt : d - p < p := by omega
    intro c hc hne
    have hcompl := blockCount_extMap_compl (isUnipotent_jordanBlock K d)
      (by rw [finrank_fin_fun]; omega : p + (d - p) = finrank K (Fin d → K)) c
    rw [hcompl] at hne
    have h64 := solve_prop64 (K := K) p hp_odd (by omega : 1 ≤ d) hsub_lt c hc hne
    rw [h64, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : p ≤ d),
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_add, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by fin_cases z <;> rfl
    have hsub1 : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
    have hdd : (d : ZMod 2) * ((d : ZMod 2) + 1) = 0 := by
      generalize (d : ZMod 2) = x; fin_cases x <;> rfl
    rw [hsub1, sub_mul, hdd, zero_sub, hneg]

/-- `FullParity` holds for EVERY settled Level-2 split `k * p + r` (even or odd). -/
theorem fullParity_of_level2_settled (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k r : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) (hrp : r ≤ p)
    (hL : IsSettledDegPPair p (p - r) k) (hR : IsSettledDegPPair p r (k + 1)) :
    FullParity K p (k * p + r) := by
  have hp : p.Prime := Fact.out
  have hlt : k * p + r < 2 * p ^ 2 := by
    have h1 : k * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hkp
    have h2 : (p - 1) * p + p = p ^ 2 := by
      rw [sq, ← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have h3 : 0 < p ^ 2 := pow_pos hp.pos 2
    omega
  exact fullParity_of_degP_lt_two_sq p hp_odd hlt (bCore_degP_of_split p hp_odd hk1 hkp hrp hL hR)

/-- **Upper-Band Tower Lifting Step**: if `N ≥ 2`, `w ≤ p ^ (N - 1)`, `w * (p - 1) < 2 * p ^ 2`,
`J_w ⊠ J_{p - 1}^P` has degree-`p` `HasLayerParity`, and `FullParity K p (p ^ (N - 1) - w)`,
then `FullParity K p (p ^ N - w)` holds in **all** exterior degrees. -/
theorem fullParity_tower_sub_step (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 2 ≤ N) (hws : w ≤ p ^ (N - 1)) (hmul : w * (p - 1) < 2 * p ^ 2)
    (hdegP : HasLayerParity p
      (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1)
      (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w (p - 1)) p)
      ((p : ZMod 2) * ((w + (p - 1) : ℕ) : ZMod 2) + 1))
    (hPrev : FullParity K p (p ^ (N - 1) - w)) :
    FullParity K p (p ^ N - w) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  set s := p ^ (N - 1)
  have hs_pos : 0 < s := pow_pos hp.pos (N - 1)
  have hps : p * s = p ^ N := by
    have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ N)).symm
    conv_rhs => rw [hN1, pow_succ']
  have hd_eq : (p - 1) * s + (s - w) = p ^ N - w := by
    have h1 : (p - 1) * s + s = p * s := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
  have hLeft_all := hasLayerParity_extMap_all_of_mul_lt_two_sq p hp_odd (Nat.sub_le p 1) hmul hdegP
  have hRight_all := hasLayerParity_extMap_tensor_c_prime_all p hp_odd hPrev
  have hLeft_tr : ∀ a : ℕ, HasLayerParity p
      (extMap a (1 + LinearMap.lTensor (Fin (p ^ (N - 1) - (s - w)) → K) (shift K (p - 1))) - 1)
      (extMap a (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K (p ^ (N - 1) - (s - w)))))
      (commute_extMap_diff (commute_tensor_jordanBlock (p ^ (N - 1) - (s - w)) (p - 1)) a)
      ((a : ZMod 2) * (((p ^ (N - 1) - (s - w)) + (p - 1) : ℕ) : ZMod 2) + 1) := by
    have hss : p ^ (N - 1) - (s - w) = w := Nat.sub_sub_self hws
    rw [hss]; exact hLeft_all
  have hRight_tr : ∀ b : ℕ, HasLayerParity p
      (extMap b (1 + LinearMap.lTensor (Fin (s - w) → K) (shift K (p - 1 + 1))) - 1)
      (extMap b (LinearMap.rTensor (Fin (p - 1 + 1) → K) (jordanBlock K (s - w))))
      (commute_extMap_diff (commute_tensor_jordanBlock (s - w) (p - 1 + 1)) b)
      ((b : ZMod 2) * (((s - w) + (p - 1 + 1) : ℕ) : ZMod 2) + 1) := by
    have hkp : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
    rw [hkp]; exact hRight_all
  intro n
  have hres := hasParity_extMap_jordanBlock_of_layerSplit (K := K) p hp_odd
    (i := N - 1) (k := p - 1) (r := s - w) (n := n)
    (by omega) (by omega) le_rfl (Nat.sub_le s w)
    (fun a _ ↦ hLeft_tr a) (fun b _ ↦ hRight_tr b)
  rw [hd_eq] at hres
  have hd_pos : 1 ≤ p ^ N - w := by
    have : 2 * s ≤ p * s := Nat.mul_le_mul_right s (by omega)
    omega
  have hpar : ((n * (p ^ N - w - 1) + 1 : ℕ) : ZMod 2) =
      (n : ZMod 2) * ((p ^ N - w + 1 : ℕ) : ZMod 2) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hd_pos, Nat.cast_add, Nat.cast_one]
    have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
    rw [hneg]
  rwa [hpar] at hres

/-- **All-Level Upper-Band Theorem (`w ≤ p`)**: for every odd prime `p`, every `N ≥ 1`, and
every `w ≤ p`, full exterior parity `FullParity K p (p ^ N - w)` holds unconditionally. -/
theorem fullParity_prime_pow_sub_le_prime (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 1 ≤ N) (hwp : w ≤ p) : FullParity K p (p ^ N - w) := by
  have hp : p.Prime := Fact.out
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact fullParity_of_lt_two_mul p hp_odd (by have := hp.pos; rw [pow_one]; omega)
    · have hws : w ≤ p ^ m := le_trans hwp (by
        have := Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ m); simpa using this)
      have hmul : w * (p - 1) < 2 * p ^ 2 := by
        have h1 : w * (p - 1) ≤ p * p := Nat.mul_le_mul hwp (Nat.sub_le p 1)
        have h2 : 0 < p ^ 2 := pow_pos hp.pos 2
        nlinarith [sq p]
      exact fullParity_tower_sub_step p hp_odd (N := m + 1) (by omega) hws hmul
        (hasLayerParity_extMap_tensor_c_p_sub_one_le_prime p hp_odd hwp) (ih (by omega))

/-- **General Settled-Square Upper-Band Theorem**: for every odd prime `p`, every `N ≥ 2`, and
every `w ≤ p ^ 2` with `w * (p - 1) < 2 * p ^ 2` such that `Λ^p(J_{p ^ 2 - w})` satisfies
degree-`p` parity, `FullParity K p (p ^ N - w)` holds unconditionally for ALL `N ≥ 2`. -/
theorem fullParity_prime_pow_sub_of_settled_sq (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 2 ≤ N) (hw_sq : w ≤ p ^ 2) (hmul : w * (p - 1) < 2 * p ^ 2)
    (hsq : HasParity p (extMap p (jordanBlock K (p ^ 2 - w)))
      ((p : ZMod 2) * ((p ^ 2 - w + 1 : ℕ) : ZMod 2) + 1)) :
    FullParity K p (p ^ N - w) := by
  have hp : p.Prime := Fact.out
  by_cases hwp : w ≤ p
  · exact fullParity_prime_pow_sub_le_prime p hp_odd (by omega) hwp
  · have hw_gt : p < w := by omega
    have hdegP : HasLayerParity p
        (extMap p (1 + LinearMap.lTensor (Fin w → K) (shift K (p - 1))) - 1)
        (extMap p (LinearMap.rTensor (Fin (p - 1) → K) (jordanBlock K w)))
        (commute_extMap_diff (commute_tensor_jordanBlock w (p - 1)) p)
        ((p : ZMod 2) * ((w + (p - 1) : ℕ) : ZMod 2) + 1) := by
      refine hasLayerParity_extMap_tensor_c_p_sub_one p hp_odd (N := 2) (by omega) ?_ hw_sq hsq
      rw [sq, Nat.mul_div_cancel _ hp.pos]; exact hw_gt
    induction N with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1
        have hlt : p ^ 2 - w < 2 * p ^ 2 := by have := pow_pos hp.pos 2; omega
        exact fullParity_of_degP_lt_two_sq p hp_odd hlt hsq
      · have hm2 : 2 ≤ m := by omega
        have hws : w ≤ p ^ m := le_trans hw_sq (Nat.pow_le_pow_right hp.pos hm2)
        exact fullParity_tower_sub_step p hp_odd (N := m + 1) (by omega) hws hmul hdegP (ih hm2)

/-- **All-Level Upper-Band Theorem (`w ≤ p + 2`)**: for every odd prime `p`, every `N ≥ 2`, and
every `w ≤ p + 2`, full exterior parity `FullParity K p (p ^ N - w)` holds unconditionally. -/
theorem fullParity_prime_pow_sub_le_add_two (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 2 ≤ N) (hw : w ≤ p + 2) : FullParity K p (p ^ N - w) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  by_cases hwp : w ≤ p
  · exact fullParity_prime_pow_sub_le_prime p hp_odd (by omega) hwp
  · have hw_sq : w ≤ p ^ 2 := by nlinarith
    have hmul : w * (p - 1) < 2 * p ^ 2 := by
      have h1 : w * (p - 1) ≤ (p + 2) * p := Nat.mul_le_mul hw (Nat.sub_le p 1)
      nlinarith
    refine fullParity_prime_pow_sub_of_settled_sq p hp_odd hN hw_sq hmul ?_
    have hw_cases : w = p + 1 ∨ w = p + 2 := by omega
    rcases hw_cases with rfl | rfl
    · have hd_eq : (p - 2) * p + (p - 1) = p ^ 2 - (p + 1) := by
        have h1 : (p - 2) * p + 2 * p = p ^ 2 := by
          nlinarith [Nat.sub_add_cancel (by omega : 2 ≤ p)]
        omega
      rw [← hd_eq]
      refine bCore_degP_of_split p hp_odd (k := p - 2) (r := p - 1) (by omega) (by omega)
        (Nat.sub_le p 1) ?_ ?_
      · left; have : p - (p - 1) = 1 := by omega
        rw [this, one_mul]; omega
      · right; right; right; right
        exact ⟨by omega, Nat.sub_le p 1⟩
    · have hd_eq : (p - 2) * p + (p - 2) = p ^ 2 - (p + 2) := by
        have h1 : (p - 2) * p + 2 * p = p ^ 2 := by
          nlinarith [Nat.sub_add_cancel (by omega : 2 ≤ p)]
        omega
      rw [← hd_eq]
      refine bCore_degP_of_split p hp_odd (k := p - 2) (r := p - 2) (by omega) (by omega)
        (Nat.sub_le p 2) ?_ ?_
      · left; have : p - (p - 2) = 2 := by omega
        rw [this]; omega
      · right; right; right; right
        exact ⟨by omega, Nat.sub_le p 2⟩

/-- **Lower-Band Tower Lifting Step**: if `N ≥ 1`, `w ≤ p ^ N`, `FullParity K p (p ^ N - w)`, and
`J_w ⊠ J_2^P` satisfies `HasLayerParity` in all degrees, then `FullParity K p (p ^ N + w)` holds
in all degrees. -/
theorem fullParity_tower_add_step (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 1 ≤ N) (hws : w ≤ p ^ N)
    (hSub : FullParity K p (p ^ N - w))
    (hRight : ∀ b : ℕ, HasLayerParity p
      (extMap b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
      (extMap b (LinearMap.rTensor (Fin 2 → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w 2) b)
      ((b : ZMod 2) * ((w + 2 : ℕ) : ZMod 2) + 1)) :
    FullParity K p (p ^ N + w) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  intro n
  have hres := hasParity_extMap_jordanBlock_of_layerSplit (K := K) p hp_odd
    (i := N) (k := 1) (r := w) (n := n) hN le_rfl (by omega) hws
    (fun a _ ↦ hasLayerParity_extMap_tensor_c_one p (p ^ N - w) a (hSub a))
    (fun b _ ↦ hRight b)
  rw [one_mul] at hres
  have hd_pos : 1 ≤ p ^ N + w := by have := pow_pos hp.pos N; omega
  have hpar : ((n * (p ^ N + w - 1) + 1 : ℕ) : ZMod 2) =
      (n : ZMod 2) * ((p ^ N + w + 1 : ℕ) : ZMod 2) + 1 := by
    have hneg : ∀ z : ZMod 2, z - 1 = z + 1 := fun z ↦ by fin_cases z <;> rfl
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hd_pos, Nat.cast_one, hneg]
    push_cast; rfl
  rwa [hpar] at hres

/-- **All-Level Lower-Band Theorem (`w < p`)**: for every odd prime `p`, every `N ≥ 1`, and
every `w < p`, full exterior parity `FullParity K p (p ^ N + w)` holds unconditionally. -/
theorem fullParity_prime_pow_add (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {N w : ℕ} (hN : 1 ≤ N) (hwp : w < p) : FullParity K p (p ^ N + w) := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hws : w ≤ p ^ N := le_trans (le_of_lt hwp) (by
    have := Nat.pow_le_pow_right hp.pos hN; simpa using this)
  have hRight : ∀ b : ℕ, HasLayerParity p
      (extMap b (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
      (extMap b (LinearMap.rTensor (Fin 2 → K) (jordanBlock K w)))
      (commute_extMap_diff (commute_tensor_jordanBlock w 2) b)
      ((b : ZMod 2) * ((w + 2 : ℕ) : ZMod 2) + 1) := by
    refine hasLayerParity_extMap_all_of_mul_lt_two_sq p hp_odd (by omega)
      (by nlinarith) ?_
    exact hasLayerParity_extMap_tensor_prime_of_mul_lt p hp_odd w 2 (by omega) (by omega)
  exact fullParity_tower_add_step p hp_odd hN hws
    (fullParity_prime_pow_sub_le_prime p hp_odd hN (le_of_lt hwp)) hRight

/-- **Characteristic-3 All-Level Upper Band (`3 ^ N - w`, `w ≤ 8`)**: holds unconditionally for
every `N ≥ 1` and every `w ≤ 8`. -/
theorem fullParity_char3_pow_sub [CharP K 3] {N w : ℕ} (hN : 1 ≤ N) (hw : w ≤ 8) :
    FullParity K 3 (3 ^ N - w) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  by_cases hN1 : N = 1
  · subst hN1
    exact fullParity_of_lt_two_mul 3 hodd3 (by omega)
  · exact fullParity_prime_pow_sub_of_settled_sq 3 hodd3 (by omega) (by omega) (by omega)
      (bCore_deg3_all_d (3 ^ 2 - w))

/-- **Characteristic-3 All-Level Lower Band (`3 ^ N + w`, `w ≤ 8`)**: holds unconditionally for
every `N ≥ 1` and every `w ≤ 8`. -/
theorem fullParity_char3_pow_add [CharP K 3] {N w : ℕ} (hN : 1 ≤ N) (hw : w ≤ 8) :
    FullParity K 3 (3 ^ N + w) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  by_cases hN1 : N = 1
  · subst hN1
    exact fullParity_of_degP_lt_two_sq 3 hodd3 (by omega) (bCore_deg3_all_d (3 ^ 1 + w))
  · have hws : w ≤ 3 ^ N := by
      have h9 : 9 ≤ 3 ^ N := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ N)
        simpa using this
      omega
    have hdeg3 : HasLayerParity 3
        (extMap 3 (1 + LinearMap.lTensor (Fin w → K) (shift K 2)) - 1)
        (extMap 3 (LinearMap.rTensor (Fin 2 → K) (jordanBlock K w)))
        (commute_extMap_diff (commute_tensor_jordanBlock w 2) 3)
        ((3 : ZMod 2) * ((w + 2 : ℕ) : ZMod 2) + 1) := by
      by_cases hw3 : w ≤ 3
      · exact hasLayerParity_extMap_tensor_c_p_sub_one_le_prime 3 hodd3 hw3
      · exact hasLayerParity_extMap_tensor_c_p_sub_one 3 hodd3 (N := 2) (by omega)
          (by omega) (by omega) (bCore_deg3_all_d (3 ^ 2 - w))
    have hRight := hasLayerParity_extMap_all_of_mul_lt_two_sq 3 hodd3 (by omega) (by omega) hdeg3
    exact fullParity_tower_add_step 3 hodd3 hN hws (fullParity_char3_pow_sub hN hw) hRight

/-- **Characteristic-3 Full `P(d)` for ALL `d < 36`** (both even and odd `d`, proved directly
from the `p`-uniform tower-lifting step without `TruncSym`). -/
theorem fullParity_char3_lt_36 [CharP K 3] {d : ℕ} (hd : d < 36) : FullParity K 3 d := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  by_cases h18 : d < 18
  · exact fullParity_of_degP_lt_two_sq 3 hodd3 (by omega) (bCore_deg3_all_d d)
  · by_cases h18eq : d = 18
    · subst h18eq
      simpa using fullParity_mul_prime_pow 3 hodd3 (e := 2) 2
        (fullParity_of_lt_two_mul 3 hodd3 (by omega))
    · by_cases h27 : d ≤ 27
      · have hEq : 3 ^ 3 - (27 - d) = d := by omega
        rw [← hEq]
        exact fullParity_char3_pow_sub (N := 3) (w := 27 - d) (by omega) (by omega)
      · have hEq : 3 ^ 3 + (d - 27) = d := by omega
        rw [← hEq]
        exact fullParity_char3_pow_add (N := 3) (w := d - 27) (by omega) (by omega)

/-- **Concrete characteristic-3 even-block specializations (`d = 20, 22, 32, 34`)**
from `fullParity_char3_lt_36` (see `OddPJordan.Char3Complete` for all `d : ℕ`). -/
theorem hasParity_char3_20 [CharP K 3] (n : ℕ) :
    HasParity 3 (extMap n (jordanBlock K 20)) ((n + 1 : ℕ) : ZMod 2) :=
  (fullParity_even_iff 3 ⟨10, rfl⟩).mp (fullParity_char3_lt_36 (by omega)) n

theorem hasParity_char3_22 [CharP K 3] (n : ℕ) :
    HasParity 3 (extMap n (jordanBlock K 22)) ((n + 1 : ℕ) : ZMod 2) :=
  (fullParity_even_iff 3 ⟨11, rfl⟩).mp (fullParity_char3_lt_36 (by omega)) n

theorem hasParity_char3_32 [CharP K 3] (n : ℕ) :
    HasParity 3 (extMap n (jordanBlock K 32)) ((n + 1 : ℕ) : ZMod 2) :=
  (fullParity_even_iff 3 ⟨16, rfl⟩).mp (fullParity_char3_lt_36 (by omega)) n

theorem hasParity_char3_34 [CharP K 3] (n : ℕ) :
    HasParity 3 (extMap n (jordanBlock K 34)) ((n + 1 : ℕ) : ZMod 2) :=
  (fullParity_even_iff 3 ⟨17, rfl⟩).mp (fullParity_char3_lt_36 (by omega)) n

/-- **Concrete newly settled Level-3 characteristic-5 even blocks (`d = 118, 122, 128`)**. -/
theorem hasParity_char5_118 [CharP K 5] (n : ℕ) :
    HasParity 5 (extMap n (jordanBlock K 118)) ((n + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (fullParity_even_iff 5 ⟨59, rfl⟩).mp
    (fullParity_prime_pow_sub_le_add_two 5 ⟨2, rfl⟩ (N := 3) (w := 7) (by omega) (by omega)) n

theorem hasParity_char5_122 [CharP K 5] (n : ℕ) :
    HasParity 5 (extMap n (jordanBlock K 122)) ((n + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (fullParity_even_iff 5 ⟨61, rfl⟩).mp
    (fullParity_prime_pow_sub_le_prime 5 ⟨2, rfl⟩ (N := 3) (w := 3) (by omega) (by omega)) n

theorem hasParity_char5_128 [CharP K 5] (n : ℕ) :
    HasParity 5 (extMap n (jordanBlock K 128)) ((n + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (fullParity_even_iff 5 ⟨64, rfl⟩).mp
    (fullParity_prime_pow_add 5 ⟨2, rfl⟩ (N := 3) (w := 3) (by omega) (by omega)) n

/-- **Concrete newly settled Level-3 characteristic-7 even blocks (`d = 334, 338, 346`)**. -/
theorem hasParity_char7_334 [CharP K 7] (n : ℕ) :
    HasParity 7 (extMap n (jordanBlock K 334)) ((n + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (fullParity_even_iff 7 ⟨167, rfl⟩).mp
    (fullParity_prime_pow_sub_le_add_two 7 ⟨3, rfl⟩ (N := 3) (w := 9) (by omega) (by omega)) n

theorem hasParity_char7_338 [CharP K 7] (n : ℕ) :
    HasParity 7 (extMap n (jordanBlock K 338)) ((n + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (fullParity_even_iff 7 ⟨169, rfl⟩).mp
    (fullParity_prime_pow_sub_le_prime 7 ⟨3, rfl⟩ (N := 3) (w := 5) (by omega) (by omega)) n

theorem hasParity_char7_346 [CharP K 7] (n : ℕ) :
    HasParity 7 (extMap n (jordanBlock K 346)) ((n + 1 : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (fullParity_even_iff 7 ⟨173, rfl⟩).mp
    (fullParity_prime_pow_add 7 ⟨3, rfl⟩ (N := 3) (w := 3) (by omega) (by omega)) n

/-- Expanded predicate of all unconditionally settled base block sizes `e` (even or odd) after
all-level tower lifting. -/
def IsTowerSettledBlock (p e : ℕ) : Prop :=
  IsSettledEvenBlock p e ∨
  (∃ N w, 1 ≤ N ∧ w ≤ p ∧ e = p ^ N - w) ∨
  (∃ N w, 2 ≤ N ∧ w ≤ p + 2 ∧ e = p ^ N - w) ∨
  (∃ N w, 1 ≤ N ∧ w < p ∧ e = p ^ N + w) ∨
  (p = 3 ∧ ∃ N w, 1 ≤ N ∧ w ≤ 8 ∧ (e = 3 ^ N - w ∨ e = 3 ^ N + w))

/-- Every `IsTowerSettledBlock p e` with `Even e` satisfies `FullParity K p e`. -/
theorem fullParity_of_isTowerSettledBlock_even (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {e : ℕ} (heven : Even e) (hset : IsTowerSettledBlock p e) : FullParity K p e := by
  rcases hset with hbase | ⟨N, w, hN, hwp, rfl⟩ | ⟨N, w, hN, hw, rfl⟩ | ⟨N, w, hN, hwp, rfl⟩ |
    ⟨rfl, N, w, hN, hw, rfl | rfl⟩
  · rw [fullParity_even_iff p heven]
    intro b
    rcases hbase with hlt | ⟨j₀, rfl⟩ | ⟨j₀, rfl⟩ | ⟨rfl, hlt18⟩ |
      ⟨w, hwp, rfl⟩ | ⟨w, hwp, rfl⟩ | ⟨k₀, r₀, hk1, hkp, hrp, rfl, hL, hR⟩
    · exact hasParity_extMap_jordanBlock_lt_two_mul p hp_odd heven hlt b
    · exact theorem1_sub_one p hp_odd j₀ b
    · exact theorem1_add_one p hp_odd j₀ b
    · exact hasParity_extMap_jordanBlock_char3_lt_18 heven hlt18 b
    · exact hasParity_extMap_jordanBlock_sq_sub p hp_odd hwp heven b
    · exact hasParity_extMap_jordanBlock_sq_add p hp_odd hwp heven b
    · exact hasParity_extMap_jordanBlock_level2_settled p hp_odd hk1 hkp hrp heven hL hR b
  · exact fullParity_prime_pow_sub_le_prime p hp_odd hN hwp
  · exact fullParity_prime_pow_sub_le_add_two p hp_odd hN hw
  · exact fullParity_prime_pow_add p hp_odd hN hwp
  · exact fullParity_char3_pow_sub hN hw
  · exact fullParity_char3_pow_add hN hw

/-- **Tower-Upgraded Unconditional Multi-Block `solve_thm69`**: for any odd prime `p`, field `K`
of characteristic `p`, and very even Lagrangian `L = ⨁ J_{p^{k_i} * e_i}` (`2 ≤ ∑ d_i`) with
each even `e_i` satisfying `IsTowerSettledBlock p e_i`, all four conclusions of `solve_thm69`
hold unconditionally (full parity `(B)`, `n_1(Λ^odd L) = 0`, `2 ≤ n_1(Λ^ev L)`, and `S⁺ ≇ S⁻`). -/
theorem solve_thm69_tower (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k : ℕ} (d : Fin k → ℕ) (hdim2 : 2 ≤ ∑ i : Fin k, d i)
    (hform : ∀ i, ∃ (ki ei : ℕ), Even ei ∧ d i = p ^ ki * ei ∧ IsTowerSettledBlock p ei) :
    let u : Module.End K (∀ i : Fin k, Fin (d i) → K) :=
      LinearMap.piMap fun i ↦ jordanBlock K (d i)
    (∀ r, HasParity p (extMap r u) ((r + 1 : ℕ) : ZMod 2)) ∧
    n1 (extOdd u) = 0 ∧
    2 ≤ n1 (extEven u) ∧
    ¬ ∃ e : ExtEven K (∀ i : Fin k, Fin (d i) → K) ≃ₗ[K] ExtOdd K (∀ i : Fin k, Fin (d i) → K),
      ∀ x, e (extEven u x) = extOdd u (e x) := by
  have hd_even : ∀ i, Even (d i) := fun i ↦ by
    obtain ⟨ki, ei, hei, hdi, _⟩ := hform i
    rw [hdi]; exact hei.mul_left _
  refine solve_thm69 p hp_odd d hd_even hdim2 fun i j hj _ ↦ ?_
  obtain ⟨ki, ei, hei, hdi, hset⟩ := hform i
  have hP := fullParity_mul_prime_pow p hp_odd ki
    (fullParity_of_isTowerSettledBlock_even (K := K) p hp_odd hei hset)
  rw [← hdi] at hP
  have hpar := (fullParity_even_iff p (hd_even i)).mp hP (p ^ j)
  have h0 : ((p ^ j + 1 : ℕ) : ZMod 2) = 0 := by
    obtain ⟨s, hs⟩ := hp_odd.pow (n := j)
    rw [hs, show 2 * s + 1 + 1 = 2 * (s + 1) by omega, Nat.cast_mul,
      show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
  rwa [h0] at hpar

/-- **Tower-Upgraded Unconditional `(Λ-sdim)`**: holds for every `d = p ^ k * e` with `e` even
and `IsTowerSettledBlock p e`. -/
theorem hasLambdaSdim_tower (p : ℕ) [Fact p.Prime] [CharP K p] (hp_odd : Odd p)
    {k e : ℕ} (heven : Even e) (hset : IsTowerSettledBlock p e) :
    HasLambdaSdim p (jordanBlock K (p ^ k * e)) :=
  hasLambdaSdim_of_fullParity (K := K) p
    (fullParity_mul_prime_pow p hp_odd k
      (fullParity_of_isTowerSettledBlock_even (K := K) p hp_odd heven hset))

end FullParityAndTower

end OddPJordan
