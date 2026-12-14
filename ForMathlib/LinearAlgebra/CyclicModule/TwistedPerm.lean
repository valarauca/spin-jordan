/-
Copyright (c) 2026 Spin-Jordan Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ForMathlib.LinearAlgebra.CyclicModule.CyclicInd

/-!
# Twisted-Permutation Endomorphisms and Orbit Decomposition

Universal `[Semiring R]` and `[Ring R]` orbit decomposition and fixed-point `BottomLayer` collapse
for `Module.End.twistedPerm σ φ` on `⨁ x : ι, G x` (arbitrary `ι`), plus
`twistedPerm_component_intertwine` and `twistedPerm_component_bottomLayer_bijective`.
-/

open LinearMap
open scoped DirectSum

section DirectSumCongr

variable {R α β : Type*} [Semiring R]
  {M : α → Type*} [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
  {N : β → Type*} [∀ b, AddCommMonoid (N b)] [∀ b, Module R (N b)]

/-- Collapse a direct sum whose summands off `P` are `Subsingleton` to `⨁ i : { i // P i }, M i.1`,
for an arbitrary index type `α`. -/
noncomputable def DirectSum.equivSubtypeOfSubsingleton (P : α → Prop)
    (hsub : ∀ i, ¬ P i → Subsingleton (M i)) :
    (⨁ i, M i) ≃ₗ[R] ⨁ i : { i // P i }, M i.1 := by
  classical
  exact LinearEquiv.ofLinearMap
    (DirectSum.toModule R α _ fun i =>
      if h : P i then DirectSum.lof R { j // P j } (fun j => M j.1) ⟨i, h⟩ else 0)
    (DirectSum.toModule R { j // P j } _ fun j => DirectSum.lof R α M j.1)
    (DirectSum.linearMap_ext R fun ⟨i, hi⟩ => LinearMap.ext fun v => by simp [hi])
    (DirectSum.linearMap_ext R fun i => LinearMap.ext fun v => by
      by_cases hi : P i
      · simp [hi]
      · simp [(hsub i hi).elim v 0])

theorem DirectSum.equivSubtypeOfSubsingleton_symm_lof [DecidableEq α] (P : α → Prop)
    (hsub : ∀ i, ¬ P i → Subsingleton (M i)) (i : { i // P i }) (w : M i.1) :
    (DirectSum.equivSubtypeOfSubsingleton (R := R) P hsub).symm (DirectSum.lof R _ _ i w) =
      DirectSum.lof R α M i.1 w := by
  cases Subsingleton.elim (Classical.decEq α) ‹_›
  classical
  unfold DirectSum.equivSubtypeOfSubsingleton
  exact DirectSum.toModule_lof (M := fun j : { j // P j } => M j.1) R i w

/-- Reindex a direct sum along an index equivalence `e : α ≃ β` and fiberwise linear equivalences
`f : ∀ a, M a ≃ₗ[R] N (e a)`. -/
noncomputable def DirectSum.equivCongr (e : α ≃ β) (f : ∀ a, M a ≃ₗ[R] N (e a)) :
    (⨁ a, M a) ≃ₗ[R] ⨁ b, N b := by
  classical
  let fwd : (⨁ a, M a) →ₗ[R] ⨁ b, N b :=
    DirectSum.toModule R α _ fun a => DirectSum.lof R β N (e a) ∘ₗ (f a).toLinearMap
  have heval : ∀ z a, fwd z (e a) = f a (z a) := fun z a =>
    DirectSum.induction_on z (by simp) (fun a' v => by
      rw [← DirectSum.lof_eq_of R]
      simp only [fwd, DirectSum.toModule_lof, comp_apply, LinearEquiv.coe_toLinearMap]
      by_cases ha : a' = a
      · subst ha
        simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm ha),
          DirectSum.of_eq_of_ne _ _ _ fun h => ha (e.injective h.symm)])
      (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
  exact LinearEquiv.ofBijective fwd
    ⟨fun z₁ z₂ h => DFinsupp.ext fun a => (f a).injective (by rw [← heval, ← heval, h]),
     fun y => DirectSum.induction_on y ⟨0, map_zero _⟩ (fun b v => by
       obtain ⟨a, rfl⟩ := e.surjective b
       refine ⟨DirectSum.lof R α M a ((f a).symm v), by
         rw [show fwd _ = _ from DirectSum.toModule_lof R a _]; simp [DirectSum.lof_eq_of]⟩)
       (fun _ _ ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => ⟨z₁ + z₂, by rw [map_add, h₁, h₂]⟩)⟩

theorem DirectSum.equivCongr_symm_lof [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (f : ∀ a, M a ≃ₗ[R] N (e a)) (a : α) (w : N (e a)) :
    (DirectSum.equivCongr e f).symm (DirectSum.lof R β N (e a) w) =
      DirectSum.lof R α M a ((f a).symm w) :=
  (DirectSum.equivCongr e f).symm_apply_eq.mpr <| by
    cases Subsingleton.elim (Classical.decEq α) ‹_›
    cases Subsingleton.elim (Classical.decEq β) ‹_›
    classical
    unfold DirectSum.equivCongr
    exact (by simp [DirectSum.toModule_lof] : DirectSum.lof R β N (e a) w =
      DirectSum.toModule R α (⨁ b, N b) (fun a => DirectSum.lof R β N (e a) ∘ₗ (f a).toLinearMap)
        (DirectSum.lof R α M a ((f a).symm w)))

end DirectSumCongr

namespace Module.End

section TwistedPermSemiring

variable {R ι : Type*} [Semiring R] {G : ι → Type*}
  [∀ x, AddCommMonoid (G x)] [∀ x, Module R (G x)]

/-- Transport equivalence `G a ≃ₗ[R] G b` along an index equality `a = b`. -/
def castLinearEquiv {a b : ι} (h : a = b) : G a ≃ₗ[R] G b :=
  h ▸ LinearEquiv.refl R (G a)

/-- Transport a map `G a →ₗ[R] G b` to `Module.End R (G a)` along `h : b = a`. -/
def castEnd {a b : ι} (h : b = a) (f : G a →ₗ[R] G b) : Module.End R (G a) :=
  (castLinearEquiv h).toLinearMap ∘ₗ f

@[simp]
theorem castLinearEquiv_rfl (a : ι) :
    castLinearEquiv (R := R) (G := G) (rfl : a = a) = LinearEquiv.refl R (G a) := rfl

@[simp]
theorem castLinearEquiv_trans {a b c : ι} (h₁ : a = b) (h₂ : b = c) :
    (castLinearEquiv (R := R) (G := G) h₁).trans (castLinearEquiv h₂) =
      castLinearEquiv (h₁.trans h₂) := by
  subst h₁
  subst h₂
  rfl

@[simp]
theorem castLinearEquiv_apply_castLinearEquiv {a b c : ι} (h₁ : a = b) (h₂ : b = c) (v : G a) :
    castLinearEquiv (R := R) (G := G) h₂ (castLinearEquiv (R := R) (G := G) h₁ v) =
      castLinearEquiv (R := R) (G := G) (h₁.trans h₂) v := by
  subst h₁
  subst h₂
  rfl

@[simp]
theorem castLinearEquiv_comp_self {a b : ι} (h₁ : a = b) (h₂ : b = a) (v : G a) :
    castLinearEquiv (R := R) (G := G) h₂ (castLinearEquiv (R := R) (G := G) h₁ v) = v := by
  subst h₁
  rfl

@[simp]
theorem lof_castLinearEquiv [DecidableEq ι] {a b : ι} (h : a = b) (v : G a) :
    DirectSum.lof R ι G b (castLinearEquiv (R := R) h v) = DirectSum.lof R ι G a v := by
  subst h
  rfl

/-- Collapse a direct sum indexed by a `Unique` type to its single fiber at `default`. -/
noncomputable def _root_.DirectSum.equivUnique [Unique ι] : (⨁ x : ι, G x) ≃ₗ[R] G default := by
  classical
  exact LinearEquiv.ofLinearMap
    (DirectSum.toModule R ι (G default) fun x =>
      (castLinearEquiv (R := R) (G := G) (Unique.eq_default x)).toLinearMap)
    (DirectSum.lof R ι G default)
    (LinearMap.ext fun v => by simp [DirectSum.toModule_lof])
    (DirectSum.linearMap_ext R fun x => LinearMap.ext fun v => by
      cases Unique.eq_default x
      simp [DirectSum.toModule_lof])

/-- Twisted permutation endomorphism on `⨁ x : ι, G x` sending `lof x v ↦ lof (σ x) (φ x v)`. -/
noncomputable def twistedPerm [DecidableEq ι] (σ : Equiv.Perm ι)
    (φ : ∀ x : ι, G x →ₗ[R] G (σ x)) : Module.End R (⨁ x : ι, G x) :=
  DirectSum.toModule R ι _ fun x => DirectSum.lof R ι G (σ x) ∘ₗ φ x

@[simp]
theorem twistedPerm_lof [DecidableEq ι] (σ : Equiv.Perm ι)
    (φ : ∀ x : ι, G x →ₗ[R] G (σ x)) (x : ι) (v : G x) :
    twistedPerm σ φ (DirectSum.lof R ι G x v) = DirectSum.lof R ι G (σ x) (φ x v) := by
  simp [twistedPerm]

/-- `k`-fold composition of `φ` along the `σ`-orbit starting at `x₀`. -/
def twistedPermIter (σ : Equiv.Perm ι) (φ : ∀ x : ι, G x →ₗ[R] G (σ x)) (x₀ : ι) :
    ∀ k : ℕ, G x₀ →ₗ[R] G ((σ ^ k) x₀)
  | 0 => LinearMap.id
  | k + 1 =>
    (castLinearEquiv (by rw [pow_succ', Equiv.Perm.mul_apply])).toLinearMap ∘ₗ
      φ ((σ ^ k) x₀) ∘ₗ twistedPermIter σ φ x₀ k

theorem twistedPermIter_bijective (σ : Equiv.Perm ι) (φ : ∀ x : ι, G x →ₗ[R] G (σ x))
    (hbij : ∀ x, σ x ≠ x → Function.Bijective (φ x)) (x₀ : ι) :
    ∀ k : ℕ, k < Function.minimalPeriod σ x₀ → Function.Bijective (twistedPermIter σ φ x₀ k)
  | 0, _ => Function.bijective_id
  | k + 1, hk => by
    have hne : σ ((σ ^ k) x₀) ≠ (σ ^ k) x₀ := fun hfix => by
      have h1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
      have hsame : Function.minimalPeriod σ ((σ ^ k) x₀) = Function.minimalPeriod σ x₀ :=
        (minimalPeriod_eq_of_sameCycle ⟨(k : ℤ), by simp⟩).symm
      omega
    exact (castLinearEquiv _).bijective.comp
      ((hbij _ hne).comp (twistedPermIter_bijective σ φ hbij x₀ k (by omega)))

/-- Orbit monodromy endomorphism on the orbit representative fiber `G (Quotient.out c)`. -/
noncomputable def orbitMonodromy (σ : Equiv.Perm ι) (φ : ∀ x : ι, G x →ₗ[R] G (σ x))
    (c : Quotient (sameCycleSetoid σ)) : Module.End R (G (Quotient.out c)) :=
  castEnd (by simp [orbitSize, Equiv.Perm.coe_pow])
    (twistedPermIter σ φ (Quotient.out c) (orbitSize σ c))

section OrbitDecomp

variable [DecidableEq ι] (σ : Equiv.Perm ι) (φ : ∀ x : ι, G x →ₗ[R] G (σ x))
  (hper : ∀ x, 0 < Function.minimalPeriod σ x)
  (hbij : ∀ x, σ x ≠ x → Function.Bijective (φ x))

/-- Orbit-by-orbit cyclic-induction decomposition of `twistedPerm σ φ` over `[Semiring R]`. -/
noncomputable def twistedPermOrbitEquiv :
    (⨁ x : ι, G x) ≃ₗ[R]
      ⨁ c : Quotient (sameCycleSetoid σ), (Fin (orbitSize σ c) → G (Quotient.out c)) := by
  classical
  have : ∀ c, NeZero (orbitSize σ c) := fun c => ⟨Nat.ne_of_gt (hper (Quotient.out c))⟩
  let eFin : (Σ c : Quotient (sameCycleSetoid σ), Fin (orbitSize σ c)) ≃ ι :=
    (Equiv.sigmaCongrRight fun c =>
      { toFun := fun j => (j.1 : ZMod (orbitSize σ c))
        invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.2)
        right_inv := fun z => ZMod.natCast_zmod_val z }).trans (orbitSigmaEquiv hper)
  have heFin : ∀ c (j : Fin (orbitSize σ c)), eFin ⟨c, j⟩ = (σ ^ j.1) (Quotient.out c) :=
    fun c j => by
      change (σ ^ ((j.1 : ZMod (orbitSize σ c)).val)) (Quotient.out c) = _
      rw [ZMod.val_natCast_of_lt j.2]
  let invMap : (⨁ c, (Fin (orbitSize σ c) → G (Quotient.out c))) →ₗ[R] ⨁ x : ι, G x :=
    DirectSum.toModule R _ _ fun c =>
      ∑ j : Fin (orbitSize σ c),
        DirectSum.lof R ι G ((σ ^ j.1) (Quotient.out c)) ∘ₗ
          twistedPermIter σ φ (Quotient.out c) j.1 ∘ₗ LinearMap.proj j
  have hinv_eval : ∀ z c (j : Fin (orbitSize σ c)),
      invMap z ((σ ^ j.1) (Quotient.out c)) = twistedPermIter σ φ (Quotient.out c) j.1 (z c j) :=
    fun z c j => DirectSum.induction_on z (by simp) (fun c' f => by
      rw [← DirectSum.lof_eq_of R]
      simp only [invMap, DirectSum.toModule_lof, LinearMap.sum_apply, comp_apply, proj_apply]
      rw [DFinsupp.finsetSum_apply]
      by_cases hcc : c' = c
      · subst hcc
        rw [Finset.sum_eq_single j]
        · simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · intro j' _ hne
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
          intro heq
          have hsig : (⟨c', j⟩ : Σ c, Fin (orbitSize σ c)) = ⟨c', j'⟩ :=
            eFin.injective (by rw [heFin, heFin, heq])
          exact hne (by simpa using hsig.symm)
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hcc)]
        simp only [Pi.zero_apply, map_zero]
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
        intro heq
        have hsig : (⟨c, j⟩ : Σ c, Fin (orbitSize σ c)) = ⟨c', j'⟩ :=
          eFin.injective (by rw [heFin, heFin, heq])
        exact hcc (congrArg Sigma.fst hsig).symm)
      (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
  refine (LinearEquiv.ofBijective invMap ⟨fun z₁ z₂ h => DFinsupp.ext fun c => funext fun j => ?_,
    fun y => DirectSum.induction_on y ⟨0, map_zero _⟩ (fun x v => ?_)
      (fun _ _ ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => ⟨z₁ + z₂, by rw [map_add, h₁, h₂]⟩)⟩).symm
  · exact (twistedPermIter_bijective σ φ hbij (Quotient.out c) j.1 j.2).1
      (by rw [← hinv_eval, ← hinv_eval, h])
  · obtain ⟨⟨c, j⟩, hcj⟩ := eFin.surjective x
    rw [heFin] at hcj
    obtain ⟨w, hw⟩ := (twistedPermIter_bijective σ φ hbij (Quotient.out c) j.1 j.2).2
      (castLinearEquiv (R := R) hcj.symm v)
    refine ⟨DirectSum.lof R _ _ c (Pi.single j w), ?_⟩
    simp only [invMap, DirectSum.toModule_lof, LinearMap.sum_apply, comp_apply, proj_apply]
    rw [Finset.sum_eq_single j (fun _ _ h => by simp [Pi.single_eq_of_ne h])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, hw, lof_castLinearEquiv,
      DirectSum.lof_eq_of]

theorem twistedPermOrbitEquiv_intertwine :
    (twistedPermOrbitEquiv σ φ hper hbij).toLinearMap ∘ₗ twistedPerm σ φ =
      DirectSum.lmap (fun c => cyclicInd (orbitSize σ c) (orbitMonodromy σ φ c)) ∘ₗ
        (twistedPermOrbitEquiv σ φ hper hbij).toLinearMap := by
  classical
  suffices hsymm :
      (twistedPermOrbitEquiv σ φ hper hbij).symm.toLinearMap ∘ₗ
          DirectSum.lmap (fun c => cyclicInd (orbitSize σ c) (orbitMonodromy σ φ c)) =
        twistedPerm σ φ ∘ₗ (twistedPermOrbitEquiv σ φ hper hbij).symm.toLinearMap from
    symm_comp_eq_comp_symm hsymm
  have hinv_single : ∀ c (j : Fin (orbitSize σ c)) (v : G (Quotient.out c)),
      (twistedPermOrbitEquiv σ φ hper hbij).symm (DirectSum.lof R _ _ c (Pi.single j v)) =
        DirectSum.lof R ι G ((σ ^ j.1) (Quotient.out c))
          (twistedPermIter σ φ (Quotient.out c) j.1 v) := fun c j v => by
    change DirectSum.toModule R _ _ _
      (DirectSum.lof R _ (fun c => Fin (orbitSize σ c) → G (Quotient.out c)) c (Pi.single j v)) = _
    simp only [DirectSum.toModule_lof, LinearMap.sum_apply, comp_apply, proj_apply]
    rw [Finset.sum_eq_single j (fun _ _ h => by simp [Pi.single_eq_of_ne h])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  refine DirectSum.linearMap_ext R fun c => LinearMap.ext fun f => ?_
  have hf : f = ∑ j : Fin (orbitSize σ c), Pi.single j (f j) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [comp_apply, DirectSum.lmap_lof, LinearEquiv.coe_toLinearMap, cyclicInd_single,
    hinv_single, twistedPerm_lof]
  let rhs := DirectSum.lof R ι G (σ ((σ ^ j.1) (Quotient.out c)))
    (φ ((σ ^ j.1) (Quotient.out c)) (twistedPermIter σ φ (Quotient.out c) j.1 (f j)))
  have hsucc : DirectSum.lof R ι G ((σ ^ (j.1 + 1)) (Quotient.out c))
      (twistedPermIter σ φ (Quotient.out c) (j.1 + 1) (f j)) = rhs :=
    lof_castLinearEquiv (G := G) (by rw [pow_succ', Equiv.Perm.mul_apply]) _
  split_ifs with hj
  · rw [hinv_single]
    exact hsucc
  · rw [hinv_single]
    have hlen : orbitSize σ c = j.1 + 1 := by have := j.2; omega
    have hstep : ∀ d, d = j.1 + 1 →
        DirectSum.lof R ι G ((σ ^ d) (Quotient.out c))
          (twistedPermIter σ φ (Quotient.out c) d (f j)) = rhs := by
      rintro _ rfl
      exact hsucc
    change DirectSum.lof R ι G (Quotient.out c)
        (castLinearEquiv (R := R) _ (twistedPermIter σ φ (Quotient.out c) (orbitSize σ c) (f j))) =
      rhs
    rw [lof_castLinearEquiv]
    exact hstep (orbitSize σ c) hlen

end OrbitDecomp

end TwistedPermSemiring

section TwistedPermRing

variable {R ι : Type*} [Ring R] {G : ι → Type*}
  [∀ x, AddCommGroup (G x)] [∀ x, Module R (G x)]

/-- Equivalence between fixed orbits (`orbitSize σ c = 1`) and fixed points (`σ x = x`). -/
noncomputable def fixedOrbitEquiv (σ : Equiv.Perm ι) :
    { c : Quotient (sameCycleSetoid σ) // orbitSize σ c = 1 } ≃ { x : ι // σ x = x } where
  toFun c := ⟨Quotient.out c.1, Function.minimalPeriod_eq_one_iff_isFixedPt.mp c.2⟩
  invFun x := ⟨Quotient.mk _ x.1,
    orbitSize_mk σ x.1 ▸ Function.minimalPeriod_eq_one_iff_isFixedPt.mpr x.2⟩
  left_inv c := Subtype.ext (Quotient.out_eq c.1)
  right_inv x := Subtype.ext <| by
    obtain ⟨z, hz⟩ : σ.SameCycle x.1 _ := (Quotient.mk_out (s := sameCycleSetoid σ) x.1).symm
    have hfix (n : ℕ) : (σ ^ n) x.1 = x.1 := by
      simpa [Equiv.Perm.coe_pow] using (Function.IsFixedPt.iterate (f := (σ : ι → ι)) x.2 n).eq
    cases z with
    | ofNat n => exact hz.symm.trans (hfix n)
    | negSucc n =>
      exact hz.symm.trans (by
        rw [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq]
        exact (hfix (n + 1)).symm)

/-- At `σ x₀ = x₀`, `component x₀` intertwines `twistedPerm - 1` with `castEnd - 1`. -/
theorem twistedPerm_component_intertwine [DecidableEq ι] (σ : Equiv.Perm ι)
    (φ : ∀ x : ι, G x →ₗ[R] G (σ x)) (x₀ : ι) (hfix : σ x₀ = x₀) :
    DirectSum.component R ι G x₀ ∘ₗ (twistedPerm σ φ - 1) =
      (castEnd hfix (φ x₀) - 1) ∘ₗ DirectSum.component R ι G x₀ :=
  intertwine_sub_one_iff.mpr <| DirectSum.linearMap_ext R fun x => LinearMap.ext fun v => by
    simp only [comp_apply, twistedPerm_lof]
    by_cases hx : x = x₀
    · subst x
      rw [DirectSum.component.of, DirectSum.component.lof_self, dite_eq_left hfix]
      exact (show ∀ y (hy : y = x₀) (w : G y), hy ▸ w = castLinearEquiv hy w from
        fun _ hy _ => by subst hy; rfl) _ hfix _
    · have hne : σ x ≠ x₀ := fun h => hx (σ.injective (h.trans hfix.symm))
      simp [DirectSum.component.of, hx, hne]

section BottomLayerCollapse

variable [DecidableEq ι] (σ : Equiv.Perm ι) (φ : ∀ x : ι, G x →ₗ[R] G (σ x))
  (hreg : IsRegularPeriodic R σ) (hbij : ∀ x, σ x ≠ x → Function.Bijective (φ x))
  {k : ℕ} (hndvd : ∀ x, σ x ≠ x → ¬ Function.minimalPeriod σ x ∣ (k + 1))

/-- Fixed-point collapse of `BottomLayer (twistedPerm σ φ - 1) k` under regular periods. -/
noncomputable def twistedPerm_sub_one_bottomLayerEquiv :
    BottomLayer (twistedPerm σ φ - 1) k ≃ₗ[R]
      ⨁ x : { x : ι // σ x = x }, BottomLayer (castEnd x.2 (φ x.1) - 1) k := by
  classical
  let eOrb := twistedPermOrbitEquiv σ φ hreg.pos_minimalPeriod hbij
  have hint : eOrb.toLinearMap ∘ₗ (twistedPerm σ φ - 1) =
      DirectSum.lmap (fun c => cyclicInd (orbitSize σ c) (orbitMonodromy σ φ c) - 1) ∘ₗ
        eOrb.toLinearMap := by
    rw [show DirectSum.lmap (fun c => cyclicInd (orbitSize σ c) (orbitMonodromy σ φ c) - 1) =
        DirectSum.lmap (fun c => cyclicInd (orbitSize σ c) (orbitMonodromy σ φ c)) - 1 from
      DirectSum.linearMap_ext R fun _ => LinearMap.ext fun _ => by simp, comp_sub, sub_comp,
      show eOrb.toLinearMap ∘ₗ twistedPerm σ φ = _ from twistedPermOrbitEquiv_intertwine σ φ _ hbij]
    simp only [Module.End.one_eq_id, comp_id, id_comp, eOrb]
  have hsub : ∀ c : Quotient (sameCycleSetoid σ), ¬ orbitSize σ c = 1 →
      Subsingleton (BottomLayer (cyclicInd (orbitSize σ c) (orbitMonodromy σ φ c) - 1) k) :=
    fun c hne => cyclicInd_sub_one_subsingleton_bottomLayer (n := orbitSize σ c)
      (hreg.pos_minimalPeriod _) (hreg.choose_eq_zero _) (orbitMonodromy σ φ c)
      (hndvd _ fun hfix => hne (Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix))
  let fixEquiv (c : { c : Quotient (sameCycleSetoid σ) // orbitSize σ c = 1 }) :
      BottomLayer (cyclicInd (orbitSize σ c.1) (orbitMonodromy σ φ c.1) - 1) k ≃ₗ[R]
        BottomLayer (castEnd (fixedOrbitEquiv σ c).2 (φ (fixedOrbitEquiv σ c).1) - 1) k := by
    have hx₀ : σ (Quotient.out c.1) = Quotient.out c.1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mp c.2
    have hmono : orbitMonodromy σ φ c.1 = castEnd hx₀ (φ (Quotient.out c.1)) :=
      LinearMap.ext fun v => (show ∀ d (_ : d = 1) (hp : (σ ^ d) (Quotient.out c.1) = _),
          castLinearEquiv (R := R) hp (twistedPermIter σ φ (Quotient.out c.1) d v) =
            castLinearEquiv (R := R) hx₀ (φ (Quotient.out c.1) v) from by
        rintro _ rfl hp
        exact castLinearEquiv_apply_castLinearEquiv (by simp) hp (φ (Quotient.out c.1) v))
        (orbitSize σ c.1) c.2 _
    let e0 : (Fin (orbitSize σ c.1) → G (Quotient.out c.1)) ≃ₗ[R] G (fixedOrbitEquiv σ c).1 :=
      ((LinearEquiv.funCongrLeft R (G (Quotient.out c.1)) (finCongr c.2.symm)).trans
        (LinearEquiv.funUnique (Fin 1) R (G (Quotient.out c.1)))).trans
        (castLinearEquiv (R := R) (G := G) (rfl : Quotient.out c.1 = (fixedOrbitEquiv σ c).1))
    refine BottomLayer.equiv e0 (LinearMap.ext fun f => ?_) k
    change cyclicInd (orbitSize σ c.1) (orbitMonodromy σ φ c.1) f (finCongr c.2.symm 0) -
        f (finCongr c.2.symm 0) =
      castEnd hx₀ (φ (Quotient.out c.1)) (f (finCongr c.2.symm 0)) - f (finCongr c.2.symm 0)
    rw [cyclicInd_apply_val, hmono, dite_eq_left (by rfl : ((finCongr c.2.symm) (0 : Fin 1)).1 = 0),
      show (⟨orbitSize σ c.1 - 1, by omega⟩ : Fin (orbitSize σ c.1)) =
        (finCongr c.2.symm) (0 : Fin 1) from Fin.ext (by dsimp; omega)]
  exact ((BottomLayer.equiv eOrb hint k).trans (BottomLayer.directSumEquiv _ k)).trans
    ((DirectSum.equivSubtypeOfSubsingleton (fun c => orbitSize σ c = 1) hsub).trans
      (DirectSum.equivCongr (fixedOrbitEquiv σ) fixEquiv))

include hreg hbij hndvd in
/-- Unique-fixed-point projection onto `x₀` is a bijection on `BottomLayer (twistedPerm - 1) k`. -/
theorem twistedPerm_component_bottomLayer_bijective (x₀ : ι) (hfix : σ x₀ = x₀)
    (huniq : ∀ x, σ x = x → x = x₀) :
    Function.Bijective (BottomLayer.map (twistedPerm_component_intertwine σ φ x₀ hfix) k) := by
  have hlof (x : { x : ι // σ x = x }) :
      DirectSum.lof R ι G x.1 ∘ₗ (castEnd x.2 (φ x.1) - 1) =
        (twistedPerm σ φ - 1) ∘ₗ DirectSum.lof R ι G x.1 :=
    intertwine_sub_one_iff.mpr <| LinearMap.ext fun v => by
      simp [comp_apply, twistedPerm_lof, castEnd, lof_castLinearEquiv]
  have hcl (y) : BottomLayer.map (twistedPerm_component_intertwine σ φ x₀ hfix) k
      (BottomLayer.map (hlof ⟨x₀, hfix⟩) k y) = y :=
    y.induction_on fun u => congrArg Submodule.Quotient.mk (Subtype.ext <|
      DirectSum.component.lof_self R x₀ u.1)
  have hsymm_lof (x : { x : ι // σ x = x }) (y : BottomLayer (castEnd x.2 (φ x.1) - 1) k) :
      (twistedPerm_sub_one_bottomLayerEquiv σ φ hreg hbij hndvd).symm
        (DirectSum.lof R _ _ x y) = BottomLayer.map (hlof x) k y := by
    classical
    obtain ⟨c, rfl⟩ := (fixedOrbitEquiv σ).surjective x
    unfold twistedPerm_sub_one_bottomLayerEquiv
    simp only [LinearEquiv.symm_trans_apply, DirectSum.equivCongr_symm_lof,
      DirectSum.equivSubtypeOfSubsingleton_symm_lof]
    induction y using Submodule.Quotient.induction_on with | _ v =>
    simp only [BottomLayer.directSumEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm]
    have hmr (w) : (DFinsupp.mapRange.linearEquiv fun i => Layer.equivBottomLayer
          (cyclicInd (orbitSize σ i) (orbitMonodromy σ φ i) - 1) k).symm
          (DirectSum.lof R _ _ c.1 w) =
        DirectSum.lof R _ _ c.1 ((Layer.equivBottomLayer _ k).symm w) := by
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
    rw [hmr, Layer.directSumEquiv_symm_lof]
    let F := fun i => Fin (orbitSize σ i) → G (Quotient.out i)
    have hinv (f : F c.1) : (twistedPermOrbitEquiv σ φ hreg.pos_minimalPeriod hbij).symm
        (DirectSum.lof R _ F c.1 f) = DirectSum.lof R ι G c.1.out (f (finCongr c.2.symm 0)) := by
      change DirectSum.toModule R _ _ _ (DirectSum.lof R _ F c.1 f) = _
      simp only [DirectSum.toModule_lof, LinearMap.sum_apply, comp_apply]
      rw [Finset.sum_eq_single (finCongr c.2.symm 0) (fun j _ hne =>
        absurd (Fin.ext (by have := j.2; have := c.2; change j.1 = 0; omega)) hne) (by simp)]
      rfl
    exact congrArg Submodule.Quotient.mk (Subtype.ext <| (hinv _).trans <|
      congrArg (DirectSum.lof R ι G c.1.out)
        ((((LinearEquiv.funCongrLeft R (G c.1.out) (finCongr c.2.symm)).trans
          (LinearEquiv.funUnique (Fin 1) R (G c.1.out))).trans
          (castLinearEquiv (rfl : c.1.out = (fixedOrbitEquiv σ c).1))).apply_symm_apply v.1))
  have hsurj : Function.Surjective (BottomLayer.map (hlof ⟨x₀, hfix⟩) k) := fun w => by
    let eTP := twistedPerm_sub_one_bottomLayerEquiv (k := k) σ φ hreg hbij hndvd
    refine ⟨eTP w ⟨x₀, hfix⟩, ((eTP.symm_apply_apply w).symm.trans <|
      (congrArg (fun u => eTP.symm u) (DFinsupp.ext fun x => by
        have hx : x = ⟨x₀, hfix⟩ := Subtype.ext (huniq x.1 x.2)
        subst hx
        simp [DirectSum.lof_eq_of])).trans (hsymm_lof ⟨x₀, hfix⟩ (eTP w ⟨x₀, hfix⟩))).symm⟩
  exact ⟨Function.LeftInverse.injective (g := BottomLayer.map (hlof ⟨x₀, hfix⟩) k) fun x =>
      let ⟨u, hu⟩ := hsurj x; hu ▸ congrArg (BottomLayer.map (hlof ⟨x₀, hfix⟩) k) (hcl u),
    fun y => ⟨BottomLayer.map (hlof ⟨x₀, hfix⟩) k y, hcl y⟩⟩

end BottomLayerCollapse

/-- Vanishing of `BottomLayer (twistedPerm σ φ - 1) k` for fixed-point-free regular `σ`. -/
theorem twistedPerm_sub_one_subsingleton_bottomLayer [DecidableEq ι] (σ : Equiv.Perm ι)
    (φ : ∀ x : ι, G x →ₗ[R] G (σ x)) (hreg : IsRegularPeriodic R σ)
    (hfree : ∀ x, σ x ≠ x) (hbij : ∀ x, Function.Bijective (φ x))
    {k : ℕ} (hndvd : ∀ x, ¬ Function.minimalPeriod σ x ∣ (k + 1)) :
    Subsingleton (BottomLayer (twistedPerm σ φ - 1) k) :=
  have : IsEmpty { x : ι // σ x = x } := ⟨fun x => hfree x.1 x.2⟩
  (twistedPerm_sub_one_bottomLayerEquiv σ φ hreg (fun x _ => hbij x)
    (fun x _ => hndvd x)).toEquiv.subsingleton_congr.mpr inferInstance

end TwistedPermRing

/-- Any unit endomorphism `g : Module.End R M` is bijective. -/
theorem bijective_of_isUnit {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {g : Module.End R M} (hg : IsUnit g) : Function.Bijective g :=
  let ⟨u, hu⟩ := hg
  hu ▸ Function.bijective_iff_has_inverse.mpr ⟨(↑u⁻¹ : Module.End R M),
    fun _ => by simp [← Module.End.mul_apply], fun _ => by simp [← Module.End.mul_apply]⟩

/-- Conjugating a unit endomorphism by a linear equivalence yields a unit endomorphism. -/
theorem isUnit_conj {R A B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (e : A ≃ₗ[R] B) {g : Module.End R A} (hg : IsUnit g) :
    IsUnit (e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap) := by
  rcases hg with ⟨u, rfl⟩
  exact ⟨⟨e.toLinearMap ∘ₗ (u : Module.End R A) ∘ₗ e.symm.toLinearMap,
    e.toLinearMap ∘ₗ (↑u⁻¹ : Module.End R A) ∘ₗ e.symm.toLinearMap,
    LinearMap.ext fun _ => by
      simp [Module.End.mul_apply, ← Module.End.mul_apply (u : Module.End R A)],
    LinearMap.ext fun _ => by
      simp [Module.End.mul_apply, ← Module.End.mul_apply (↑u⁻¹ : Module.End R A)]⟩, rfl⟩

/-- Scaling a bijective linear map by a unit scalar in `[CommSemiring R]` preserves bijectivity. -/
theorem bijective_smul_of_isUnit {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] {c : R} (hc : IsUnit c) {f : A →ₗ[R] B}
    (hf : Function.Bijective f) : Function.Bijective (c • f) :=
  let ⟨u, hu⟩ := hc; hu ▸ (MulAction.toPerm u).bijective.comp hf

/-- If `(σ ^ (p ^ e)) x = x` (`p` prime) and `σ x ≠ x`, then `¬ minimalPeriod σ x ∣ m`. -/
theorem not_minimalPeriod_dvd_of_pow_prime_pow {ι : Type*} {σ : Equiv.Perm ι} {p e m : ℕ}
    (hp : p.Prime) {x : ι} (hpow : (σ ^ (p ^ e)) x = x) (hne : σ x ≠ x) (hm : ¬ p ∣ m) :
    ¬ Function.minimalPeriod σ x ∣ m := fun hdvd => by
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp (minimalPeriod_dvd_of_pow_apply_eq hpow)
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 =>
    hne (Function.minimalPeriod_eq_one_iff_isFixedPt.mp (by rw [ht, h0, pow_zero]))
  exact hm ((dvd_pow_self p (Nat.ne_of_gt ht1)).trans (ht ▸ hdvd))

end Module.End
